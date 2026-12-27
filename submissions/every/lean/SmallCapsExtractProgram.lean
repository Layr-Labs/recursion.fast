import SmallCapsExtractLayout
import SmallCapsChildOut
import SmallCapsFallback
import SmallCapsDense
import Lvm6XFrontIn
import ShortFrontDenseShape
import SmallCapsCheckpointSeed

set_option autoImplicit false
set_option maxRecDepth 22000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open ShortFrontAligned (denseChain denseChainK denseBase rDensePos rDenseTmp rDenseAux)

def relocatedSource (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true,denseBase+localOffset (8*(e.2.1-5))/8,e.2.2)

def layeredFillTab : List (Bool × Nat × Nat) := fillTab.map relocatedSource

def layeredFill : XIR := cpsIR layeredFillTab

def compactCapBase (i : Nat) : Nat :=
  let j := localOffset (8*(capW6 i-5))/8
  5+(frontSlots.getD j (0,0)).1/8

def capsKept (i : Nat) : Bool :=
  let j := localOffset (8*(capW6 i-5))/8
  (List.range (4 * 2 ^ lv6 i)).all fun k =>
    let f := frontSlots.getD (j+k) (0,0)
    f.2 == 8 && f.1 == 8*(compactCapBase i-5+k)

private def checkRun8 : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | off, f :: fs => f.2 == 8 && f.1 == off && checkRun8 (off + 8) fs

private theorem checkRun8_getD : ∀ (off : Nat) (xs : List (Nat × Nat)),
    checkRun8 off xs = true → ∀ k < xs.length,
      (xs.getD k (0, 0)).2 = 8 ∧ (xs.getD k (0, 0)).1 = off + 8 * k
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | off, f :: fs, h, 0, _ => by
    simp only [checkRun8, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, by simpa using h.1.2⟩
  | off, f :: fs, h, k + 1, hk => by
    simp only [checkRun8, Bool.and_eq_true, beq_iff_eq] at h
    have ih := checkRun8_getD (off + 8) fs h.2 k (by simpa using hk)
    exact ⟨ih.1, by simp only [List.getD_cons_succ]; rw [ih.2]; omega⟩

private def capsKeptFast (i : Nat) : Bool :=
  let j := localOffset (8*(capW6 i-5))/8
  let n := 4 * 2 ^ lv6 i
  let sl := (frontSlots.drop j).take n
  sl.length == n && checkRun8 (8*(compactCapBase i-5)) sl

private theorem capsKept_of_fast (i : Nat) (h : capsKeptFast i = true) : capsKept i = true := by
  simp only [capsKeptFast, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hrun⟩ := h
  unfold capsKept
  rw [List.all_eq_true]
  intro k hk
  have hk' : k < 4 * 2 ^ lv6 i := List.mem_range.mp hk
  have h1 := checkRun8_getD _ _ hrun k (by rw [hlen]; exact hk')
  have hget : ((frontSlots.drop (localOffset (8*(capW6 i-5))/8)).take (4 * 2 ^ lv6 i)).getD k (0, 0) =
      frontSlots.getD (localOffset (8*(capW6 i-5))/8 + k) (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos hk', List.getElem?_drop]
  rw [hget] at h1
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨h1.1, by rw [h1.2, Nat.mul_add]⟩

private theorem caps_kept_fast : (List.range 3).all capsKeptFast = true := by decide +kernel

theorem caps_kept : (List.range 3).all capsKept = true := by
  rw [List.all_eq_true]
  intro i hi
  exact capsKept_of_fast i (List.all_eq_true.mp caps_kept_fast i hi)

def layeredReads (pos : Nat) (cap : Nat → Nat) : XIR :=
  .seq (read6IR 0 bX6 pos (cap 0) (wB6 0))
    (.seq (read6IR 1 bX6 pos (cap 1) (wB6 1)) (read6IR 2 bX6 pos (cap 2) (wB6 2)))

def resetDense : XIR :=
  .blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]

/-- The front of the extractor: the log's index, the proof's front words to the dense region
(`recover`), the chain's answers (`chain`), the caps' rows. -/
def layeredFront (pos : Nat) (recover chain : XIR) (caps : Nat → Nat) : XIR :=
  .seq (idxIR4 bX6 pos)
    (.seq recover (.seq resetDense (.seq chain (layeredReads pos caps))))

/-- Length word of the chain query after the checkpoint (`chainEntry (ckChain+1)`'s first word). -/
def ckTl : Nat := 32+(compactMsg (ckChain+1)).2

/-- Virtual-tape offset of that query's message (`chainEntry (ckChain+1)`'s second word). -/
def ckOff : Nat := 5+(compactMsg (ckChain+1)).1/8

/-- The chain position in front of which a compact proof's chain scan stops: the positions from
`chainCut` on are the nine tail rounds, whose messages are derived words (front bytes from `tailLo`
on, not on the wire). -/
def chainCut : Nat := 1111

/-- The table of a compact proof's chain scan: the entries of the positions `0 … chainCut`
(`chainTable` without the tail's entries). -/
def compactTable : List Word := (List.range (chainCut+1)).flatMap chainEntry

theorem chainTable_prefix_length (n : Nat) : ((List.range n).flatMap chainEntry).length = 4*n := by
  have each : ∀ p, (chainEntry p).length = 4 := fun p => by unfold chainEntry; split <;> rfl
  rw [List.length_flatMap]
  simp only [each, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

theorem compactTable_length : compactTable.length = 4*(chainCut+1) :=
  chainTable_prefix_length _

theorem chainCut_lt : chainCut < nCh6 P17 := by
  rw [nCh6_P17]
  decide

/-- The compact scan's table is no longer than the full table. -/
theorem compactTable_le : compactTable.length ≤ chainTable.length := by
  rw [compactTable_length, chainTable, chainTable_prefix_length]
  exact Nat.mul_le_mul_left 4 (Nat.succ_le_succ chainCut_lt.le)

/-- **The chain scan of a compact proof**: from position `ckChain+1`, with the checkpoint as the
state, up to position `chainCut-1`. The positions up to `ckChain` are not replayed (their messages
include derived words), nor are those from `chainCut` on (the tail: derived words only). -/
def compactChain : XIR :=
  denseChainK (posL packedBytes) chainCut compactTable sdCk (ckChain+1) ckTl ckOff

/-- The chain scan of a fallback proof: from the seed (the proof carries every word). -/
def fallbackChain : XIR := denseChain (posL answerFallbackBytes) (nCh6 P17) chainTable sd6

def compactFront : XIR := layeredFront (posL packedBytes) recoverPacked compactChain compactCapBase

def fallbackFront : XIR := layeredFront (posL answerFallbackBytes) recoverFallback fallbackChain capW6

def layeredNodeOut : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
    (.seq emitLeftChild (rightOutIR nD treeColB6 treeStride6 sLB6))))

def layeredOut : XIR :=
  .seq (readAt rB6 6) (.ite rB6 layeredNodeOut (leafOutIR nD treeColB6 treeStride6))

def layeredDec (desc : XIR) : XIR :=
  .seq (.ite rIsSz compactFront fallbackFront) (.seq layeredFill (.seq desc layeredOut))

def checkFallbackSize : XIR :=
  .blk [.const rK (toWord answerFallbackBytes), .op .eq rK rLen rK,
    .op .or rB0 rIsSz rK]

/-- The header starts with the same bytes in both encodings. A separate
size test selects their input tape offsets before the shared descent. -/
def layeredIR (desc : XIR) : XIR :=
  .seq (parseIR packedBytes) (.ite rIsK
    (.seq checkFallbackSize (.ite rB0 (layeredDec desc) (.blk [])))
    wIR)

def layeredExt (desc : XIR) : XProg := toProg mem6 mpwX (layeredIR desc)

def layeredE (desc : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then Eden mem6 mpwX (layeredIR desc) c π L else RecursionFast.WitnessSending.decode π

end Multiproof.SmallCaps
