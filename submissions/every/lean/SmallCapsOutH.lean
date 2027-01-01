-- New for every H(0) (Δ6 step 6): the output's templates over its blocks and copies (`emitLeftChildWith`,
-- `childCopiesAt`, `layeredOutWith`; the leader's `emitLeftChild`, `childCopies`, `layeredOut` are their instances),
-- the H(0) data (`blocksDH`, `childCopiesH`, `layeredOutH`), the H(0) data record `XH` and the H(0) IR `irH`.
import SmallCapsFillH
import SmallCapsChildOut
import SmallCapsExtractProgram
import SmallCapsWordMapH
import SmallCapsResourceFrontSize

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Q

/-! ## The output's templates -/

/-- **The raw child proof's segment** over the length blocks `bs` (`rawChildProof` at `bs`): the seed's message,
then the blocks' pieces. -/
def rawChildProofOf (bs : List (ℕ × List (ℕ × ℕ))) : Seg := pSegB leafLsD 856 bs

/-- **The answers' segment** over the blocks `bs` (`answerSegment` at `bs`): `q₀`'s answer, the seed's, then one
4-word answer per entry. -/
def answerSegmentOf (bs : List (ℕ × List (ℕ × ℕ))) : Seg :=
  .cat (.cp 2 4) (.cat (answerPiece 6 856) (blksF answerPiece (6+5+856/8) bs))

/-- **The child proof's segment** over the blocks `bs` (`proofSegment` at `bs`): its byte length, the raw proof,
the answers. -/
def proofSegmentOf (bs : List (ℕ × List (ℕ × ℕ))) : Seg :=
  .cat (.wd (toWord (8*(segLen false (rawChildProofOf bs) + segLen false (answerSegmentOf bs)))))
    (.cat (rawChildProofOf bs) (answerSegmentOf bs))

/-- **The child trace's segment** over the blocks `bs` (`traceSegment` at `bs`): the trace of the blocks with the
three openings' leaf layers merged (`layerBlock`). -/
def layerBlockH (block : Nat × List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  match block with
  | (27, [(1, 208), (24, 64)]) => (1, [(27, 208), (648, 64)])
  | (20, [(1, 256), (23, 64)]) => (1, [(20, 256), (460, 64)])
  | (15, [(1, 512), (22, 64)]) => (1, [(15, 512), (330, 64)])
  | block => block

def traceSegmentOf (bs : List (ℕ × List (ℕ × ℕ))) : Seg := trSegB 856 (bs.map layerBlockH)

/-- **The row-major copies of a signed child stream** of `stream` words whose three openings `o₀ o₁ o₂` have their
word groups at `base oᵢ` (`childCopies` at `base`): the words outside the groups unchanged, each group row by
row. -/
def childCopiesAt (base : Open6Q → Nat) (o₀ o₁ o₂ : Open6Q) (stream : Nat) : List CopySpan :=
  [unchanged 0 (base o₀)] ++ groupSpans (base o₀) o₀.t (o₀.row/8) o₀.path ++
  [unchanged (base o₀ + o₀.t * rowStride o₀) (base o₁)] ++ groupSpans (base o₁) o₁.t (o₁.row/8) o₁.path ++
  [unchanged (base o₁ + o₁.t * rowStride o₁) (base o₂)] ++ groupSpans (base o₂) o₂.t (o₂.row/8) o₂.path ++
  [unchanged (base o₂ + o₂.t * rowStride o₂) stream]

/-- **The left child's output** over the blocks `bs` and the copies `copies` (`emitLeftChild` at `bs`, `copies`):
reorder the child's stream, emit its proof and its trace, copy its signature. -/
def emitLeftChildWith (bs : List (ℕ × List (ℕ × ℕ))) (copies : List CopySpan) : XIR :=
  .seq (copySpans copies) (.seq (emitSegment canonicalBase (proofSegmentOf bs))
    (.seq (emitSegment tB6 (traceSegmentOf bs)) (outCpIR sB6 597)))

/-- **The witness output** around the left child's output `emit` (`layeredOut` at `emit`): a node's statement, the
left child, the right child; a leaf's output. -/
def layeredOutWith (emit : XIR) : XIR :=
  .seq (readAt rB6 6) (.ite rB6
    (.seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
      (.seq emit (rightOutIR nD treeColB6 treeStride6 sLB6)))))
    (leafOutIR nD treeColB6 treeStride6))

/-! ## The H(0) data -/

/-- **The H(0) plan's lengths as blocks** (`blocksD` at H(0)): the leader's with the tree's first layer kept and
its other 23 layers ending in six `88`-byte and four `72`-byte entries instead of twelve `88`-byte ones, so two
entries and `240` bytes shorter each (`blocksDH_lens`). -/
def blocksDH : List (ℕ × List (ℕ × ℕ)) := [
    (1, [(1, 96), (1, 40), (21, 32), (1, 88), (16, 32), (1, 168), (1, 376), (4, 32), (32, 40), (1, 440), (7, 32), (1, 56), (16, 40), (18, 72), (1, 40), (8, 88), (1, 104), (3, 88), (18, 72)]),
    (4, [(1, 40), (7, 88), (21, 72)]),
    (1, [(1, 40), (3, 88), (1, 40), (5, 88)]),
    (3, [(21, 72), (1, 40), (7, 88)]),
    (1, [(21, 72), (1, 40), (5, 88), (1, 40), (3, 88)]),
    (4, [(21, 72), (1, 40), (7, 88)]),
    (1, [(22, 72)]),
    (3, [(1, 40), (7, 88), (21, 72)]),
    (1, [(1, 40), (3, 88), (1, 40), (5, 88), (21, 72), (1, 40), (4, 88), (1, 104), (1, 88), (22, 72), (1, 40), (7, 88), (21, 72), (1, 40), (6, 88), (1, 136)]),
    (2, [(21, 72), (1, 40), (7, 88)]),
    (1, [(21, 72), (1, 40), (6, 88), (1, 56), (3, 72), (1, 168), (1, 40), (1, 744), (5, 72), (1, 40), (6, 56), (1, 32), (1, 40)]),
    (5, [(1, 104), (1, 32)]),
    (1, [(1, 112), (1, 96), (1, 40), (16, 32), (1, 56), (6, 32)]),
    (27, [(1, 208), (24, 64)]),
    (4, [(1, 104), (1, 32)]),
    (1, [(2, 96), (1, 40), (12, 32), (1, 56), (4, 32)]),
    (20, [(1, 256), (23, 64)]),
    (5, [(1, 104), (1, 32)]),
    (1, [(1, 4208), (1, 40), (2, 32)]),
    (15, [(1, 512), (22, 64)]),
    (1, [(8, 72)])
  ]

/-- **`blocksDH` is the H(0) plan's lengths** past `q₀` (through the memo `planOfH_P17H_eq`). -/
theorem blocksDH_lens : ((planOfH P17H).drop 1).map PE6.len = 856 :: blkLens blocksDH := by
  rw [planOfH_P17H_eq]
  decide +kernel

/-- **The H(0) child stream's words** (`streamWords` at H(0), `hashedLen6 signedPlanH / 8`). -/
def streamWordsH : Nat := 34457

/-- **The H(0) child's row-major copies** (`childCopiesAt` at `groupBaseH`, the H(0) openings, `streamWordsH`). -/
def childCopiesH : List CopySpan := childCopiesAt groupBaseH o0H o1H o2H streamWordsH

/-- **The H(0) left child's output** (`emitLeftChildWith` at `blocksDH`, `childCopiesH`). -/
def emitLeftChildH : XIR := emitLeftChildWith blocksDH childCopiesH

/-- **The H(0) witness output** (`layeredOutWith` at `emitLeftChildH`). -/
def layeredOutH : XIR := layeredOutWith emitLeftChildH

/-- **The H(0) extractor's data**: the H(0) sizes, fronts, fill and output. -/
def XH : XData :=
  ⟨layoutH.packed, layoutH.fallbackBytes, compactFrontH, fallbackFrontH, layeredFillH, layeredOutH⟩

/-- **The H(0) extractor IR** (`layeredIRWith` at `XH` and the leader's descent). -/
def irH : XIR := layeredIRWith XH descentBody

end Multiproof.SmallCaps
