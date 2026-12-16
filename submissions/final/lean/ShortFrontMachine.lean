import ShortFrontAligned
import Lvm6XTop

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

/-- Temporary dense proof prefix, between the transcript table and the fill destinations. -/
abbrev denseBase : Nat := 33488896
abbrev denseWords : Nat := logicalFront / 8

def rDensePos : Nat := 212
def rDenseTmp : Nat := 213
def rDenseAux : Nat := 214

def maskWord (count dst : Nat) : XIR :=
  .blk [.const rDenseTmp (toWord (256 ^ count - 1)), .op .and dst dst rDenseTmp]

def alignPair (dst off : Nat) : XIR :=
  .blk [.const rDenseTmp (toWord (8 * off)), .op .shr dst dst rDenseTmp,
    .const rDenseTmp (toWord (64 - 8 * off)), .op .shl rDenseAux rDenseAux rDenseTmp,
    .op .add dst dst rDenseAux]

def joinedWord (off tape dst : Nat) : XIR :=
  let first := readAt dst tape
  if off = 0 then first
  else .seq first (.seq (readAt rDenseAux (tape + 1)) (alignPair dst off))

/-- Read a packed value spanning at most two physical words, and clear unused bytes. -/
def recoverWord (physical count dst : Nat) : XIR :=
  let joined := joinedWord (physical % 8) (5 + physical / 8) dst
  if count = 8 then joined else .seq joined (maskWord count dst)

def recoverSlot (logical : Nat) (item : Nat × Nat) : XIR :=
  .seq (recoverWord item.1 item.2 rE)
    (.seq (.blk [.const rDensePos (toWord (denseBase + logical))]) (.store rDensePos rE))

def recoverList (fields : List ((Nat × Nat) × Nat)) : XIR :=
  fields.foldr (fun (item, i) k => .seq (recoverSlot i item) k) (.blk [])

/-- The writes go to a dedicated region. The original tape and log stay at their
physical addresses. -/
def recoverPrefix : XIR := recoverList layout.zipIdx

/-- For addresses in the dense proof prefix, use the restored word. On all
other addresses the extractor keeps the original physical tape behavior. -/
def denseInput (dst addr : Nat) : XIR :=
  .seq (.blk [.const rDenseTmp 5, .op .sub rDensePos addr rDenseTmp,
      .const rDenseTmp (toWord denseWords), .op .ltu rDenseTmp rDensePos rDenseTmp])
    (.seq (.ite rDenseTmp
      (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
        (.load dst rDensePos))
      (.input dst addr))
      (.blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]))

/-- Instantiate only the chain's proof-word read over the dense prefix. -/
def denseQuery : XIR :=
  .seq (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh])
    (.seq (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4))
        (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) (denseInput rE rAd4)))
      (.blk [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]))

def denseWord (N : Nat) : XIR :=
  .seq (denseInput rWd rWp) (.seq (.blk [.const rKd 0, .op .eq rZ rEo rKd])
    (.seq (.ite rZ lenIR (.seq (.blk [.op .ltu rZ rQw rEo]) (.ite rZ (ansIR N) denseQuery)))
      (.blk [.op .add rWp rWp cOne])))

def denseReadAt (d pos : Nat) : XIR :=
  .seq (.blk [.const rA (toWord pos)]) (denseInput d rA)

def denseCntBody : XIR :=
  .seq (denseInput rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
    .op .add rP rP rKc]))

def denseCnt (pL : Nat) : XIR :=
  .seq (.seq (.seq (.blk [.const rP (toWord (pL + 1))]) (denseReadAt rN pL))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody))
    (.blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd])

def denseChain (pL N : Nat) (tab : List Word) (sd : XIR) : XIR :=
  .seq (.seq (denseCnt pL) (.seq (storesIR chB tab) (.seq sd (.blk (startPs pL)))))
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))

def denseCopy (entry : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if entry.1 then entry else (true, denseBase + (entry.2.1 - 5), entry.2.2)

theorem recoverWord_wf (p width d : Nat) (hd : 4 ≤ d) : WF (recoverWord p width d) := by
  unfold recoverWord joinedWord
  dsimp only
  split <;> split <;>
    simp +decide [readAt, alignPair, maskWord, WF, Prim.dst, rDenseTmp, rDenseAux, rA, hd]

theorem recoverSlot_wf (w : Nat) (item : Nat × Nat) : WF (recoverSlot w item) := by
  refine ⟨recoverWord_wf _ _ _ (by decide), ?_⟩
  simp +decide [WF, Prim.dst, rDensePos, cTmp]

theorem prefix_fold_wf (xs : List ((Nat × Nat) × Nat)) :
    WF (xs.foldr (fun (item, i) k => .seq (recoverSlot i item) k) (.blk [])) := by
  induction xs with
  | nil => simp [WF]
  | cons x xs ih => exact ⟨recoverSlot_wf x.2 x.1, ih⟩

theorem recoverPrefix_wf : WF recoverPrefix := by
  unfold recoverPrefix recoverList
  exact prefix_fold_wf layout.zipIdx

theorem recoverWord_noLoop (p width d : Nat) : NoLoopT (recoverWord p width d) := by
  unfold recoverWord joinedWord
  dsimp only
  split <;> split <;> simp [readAt, alignPair, maskWord, NoLoopT]

theorem recoverSlot_noLoop (w : Nat) (item : Nat × Nat) : NoLoopT (recoverSlot w item) :=
  ⟨recoverWord_noLoop .., trivial, trivial⟩

theorem recoverWord_cost (p width d t : Nat) : cost (recoverWord p width d) t ≤ 31 := by
  unfold recoverWord joinedWord
  dsimp only
  split <;> split <;> norm_num [readAt, alignPair, maskWord, cost, blkSteps]

theorem recoverSlot_cost (w : Nat) (item : Nat × Nat) (t : Nat) : cost (recoverSlot w item) t ≤ 40 := by
  have bound := recoverWord_cost item.1 item.2 rE t
  norm_num [recoverSlot, cost, blkSteps]
  omega

theorem prefix_fold_cost (xs : List ((Nat × Nat) × Nat)) (t : Nat) :
    cost (xs.foldr (fun (item, i) k => .seq (recoverSlot i item) k) (.blk [])) t ≤ 41 * xs.length + 1 := by
  induction xs with
  | nil => norm_num [cost, blkSteps]
  | cons x xs ih =>
    rcases x with ⟨item, index⟩
    have bound := recoverSlot_cost index item t
    rw [List.length_cons, Nat.mul_succ]
    change cost (recoverSlot index item) t +
      cost (xs.foldr (fun (item, i) k => .seq (recoverSlot i item) k) (.blk [])) t + 1 ≤ _
    omega

end ShortFrontAligned
