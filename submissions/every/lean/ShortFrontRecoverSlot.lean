import ShortFrontRecoverValue

namespace ShortFrontAligned
set_option maxHeartbeats 1500000
open RecursionFast Lvm.X

theorem recoverWord_lo (pos width : Nat) : LoK (recoverWord pos width rE) := by
  unfold recoverWord joinedWord
  dsimp only
  split <;> split <;>
    simp +decide [LoK, readAt, alignPair, maskWord, Prim.dst, rA, rE, rDenseAux, rDenseTmp, regs]

def saveRecovered (read : XIR) (j : Nat) : XIR :=
  .seq read (.seq (.blk [.const rDensePos (toWord (denseBase + j))]) (.store rDensePos rE))

theorem saveRecovered_heap (I : Array Word) (s : St) (j : Nat) (read : XIR) (word : Word)
    (inv : Inv s.M) (readWf : WF read) (readLo : LoK read)
    (readValue : Lvm.X.rd (semXIR I read s).M rE = word)
    (addressFit : denseBase + j < 2^64) (memFit : denseBase + j < s.M.size)
    (i : Nat) (heap : regs ≤ i) :
    Lvm.X.rd (semXIR I (saveRecovered read j) s).M i =
      if i = denseBase + j then word else Lvm.X.rd s.M i := by
  let x := denseBase + j
  let pre := semXIR I read s
  let setAddr : XIR := .blk [.const rDensePos (toWord x)]
  let addr := semXIR I setAddr pre
  have inv0 : Inv pre.M := inv_sem _ readWf inv
  have inv1 : Inv addr.M := inv_sem _ (by simp +decide [setAddr, WF, Prim.dst, rDensePos]) inv0
  have posFit : rDensePos < pre.M.size := lt_of_lt_of_le (by decide) inv0.1
  have ptr : Lvm.X.rd addr.M rDensePos = toWord x := by
    simp [addr, setAddr, semXIR, runPrims, Prim.run, rd_set_self posFit]
  have val : Lvm.X.rd addr.M rE = word := by
    simpa [addr, pre, setAddr, semXIR, runPrims, Prim.run, rd_set_ne (show rDensePos ≠ rE by decide)]
      using readValue
  have old : Lvm.X.rd addr.M i = Lvm.X.rd s.M i :=
    (hframeK I setAddr pre (by simp +decide [setAddr, LoK, Prim.dst, rDensePos, regs]) i heap).trans
      (hframeK I read s readLo i heap)
  have lo : regs ≤ x := by unfold x denseBase regs; omega
  have hi : x < addr.M.size := by simpa [addr, pre, x] using memFit
  have iTmp : i ≠ cTmp := by simp only [regs, cTmp] at *; omega
  unfold saveRecovered
  rw [semXIR_seq, semXIR_seq]
  change Lvm.X.rd (storeM addr.M rDensePos rE) i = _
  rw [rd_storeM inv1 ptr lo addressFit hi (by decide) (by decide) iTmp, val, old]

theorem recoverSlot_heap (I : Array Word) (s : St) (j : Nat) (item : Nat × Nat)
    (inv : Inv s.M) (fit : 5 + item.1 / 64 + 1 < 2^64)
    (addressFit : denseBase + j < 2^64) (memFit : denseBase + j < s.M.size)
    (i : Nat) (heap : regs ≤ i) :
    Lvm.X.rd (semXIR I (recoverSlot j item) s).M i =
      if i = denseBase + j then restoredValue I item.1 item.2 else Lvm.X.rd s.M i :=
  saveRecovered_heap I s j _ _ inv (recoverWord_wf _ _ _ (by decide)) (recoverWord_lo ..)
    (recoverWord_reads I s _ _ inv fit) addressFit memFit i heap

end ShortFrontAligned
