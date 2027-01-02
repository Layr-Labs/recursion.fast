import Subfield32Machine
import Lvm6FDSemLane
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Machine
open Lvm.X RecursionFast Lvm6.FD

theorem basis_frame (d q : Nat) (hd : 8 < d) (hd' : d < regs) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ d)
    (gs : List Shear) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode d gs) s).M q = rd s.M q := by
  by_cases h : q < regs
  · exact basis_get d q hd h hqd (by omega) (by omega) gs I s hM
  · exact hframe I _ s (basis_low d hd' gs) q (by omega)

def copyPoint (d b : Nat) : XIR := .seq (.blk [.op .or d b b]) (basisCode d gates)

theorem copyPoint_wf (d b : Nat) (hd : 8 < d) : WF (copyPoint d b) :=
  ⟨by simp [WF, Prim.dst]; omega, basis_wf d hd gates⟩

theorem copyPoint_eq (d b : Nat) (hd : 8 < d) (hd' : d < regs) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (copyPoint d b) s).M d = toWord (encode (rd s.M b).toNat) := by
  rw [copyPoint, semXIR_seq, basis_sem d hd hd' gates gates_bounded I _
    (inv_sem I (copyPoint_wf d b hd).1 hM), semBlk]
  simp only [runPrims, List.foldl, Prim.run, rd_set_self (hd'.trans_le hM.1), XOp.eval, BitVec.or_self]
  rfl

theorem copyPoint_frame (d b q : Nat) (hd : 8 < d) (hd' : d < regs) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ d)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (copyPoint d b) s).M q = rd s.M q := by
  rw [copyPoint, semXIR_seq, basis_frame d q hd hd' hq hqd gates I _ (inv_sem I (copyPoint_wf d b hd).1 hM), semBlk]
  simp only [runPrims, List.foldl, Prim.run, rd_set_ne hqd.symm]

theorem copyPoint_heap (d b q : Nat) (hd : 8 < d) (hd' : d < regs) (hq : regs ≤ q)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (copyPoint d b) s).M q = rd s.M q :=
  copyPoint_frame d b q hd hd' (Or.inr (by unfold regs at hq; omega))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le hd' hq)) I s hM

def mulPoint : XIR := .seq (copyPoint zU zI) (mulK zU zW zU)

theorem mulPoint_wf : WF mulPoint := ⟨copyPoint_wf _ _ (by decide), wf_mulK _ _ _ (by decide)⟩

theorem mulPoint_eq (I : Array Word) (s : St) (hM : Inv s.M) :
    rdK (semXIR I mulPoint s).M zU = rdK s.M zW * point (rd s.M zI).toNat := by
  have v : rdK (semXIR I (copyPoint zU zI) s).M zU = point (rd s.M zI).toNat :=
    congrArg wK (copyPoint_eq zU zI (by decide) (by decide) I s hM)
  rw [mulPoint, semXIR_seq, mulK_sem (inv_sem I mulPoint_wf.1 hM) (by decide) (by decide) (by decide) (by decide),
    rdK_eq (copyPoint_frame zU zI zW (by decide) (by decide) (by decide) (by decide) I s hM),
    v]

theorem mulPoint_frame (q : Nat) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ zU)
    (I : Array Word) (s : St) (hM : Inv s.M) : rd (semXIR I mulPoint s).M q = rd s.M q := by
  rw [mulPoint, semXIR_seq, mulK, sem_blk, mulKC_frame _ _ _ hq hqd]
  exact copyPoint_frame zU zI q (by decide) (by decide) hq hqd I s hM

def mulIndex : XIR := .seq (mulK zU zS1 zW) (basisCode zU gates.reverse)
theorem mulIndex_wf : WF mulIndex := ⟨wf_mulK _ _ _ (by decide), basis_wf _ (by decide) _⟩

theorem rdK_word (M : Mem) (r : Nat) : (rdK M r).toBitVec.toNat = (rd M r).toNat := by
  simp only [rdK, wK, BF64.toBitVec_ofBitVec]

theorem mulIndex_eq (I : Array Word) (s : St) (hM : Inv s.M) :
    (rd (semXIR I mulIndex s).M zU).toNat =
      decode (rdK s.M zS1 * rdK s.M zW).toBitVec.toNat := by
  have h := mulK_sem (I := I) (s := s) hM (d := zU) (a := zS1) (b := zW)
    (by decide) (by decide) (by decide) (by decide)
  rw [mulIndex, semXIR_seq, basis_sem zU (by decide) (by decide) gates.reverse
    (fun g hg => gates_bounded g (List.mem_reverse.mp hg)) I _ (inv_sem I mulIndex_wf.1 hM)]
  rw [toNat_toWord (change_bounded (fun g hg => (gates_bounded g (List.mem_reverse.mp hg)).1) (rd _ _).isLt)]
  change decode _ = decode _
  apply congrArg decode
  rw [← h, rdK_word]

theorem mulIndex_frame (q : Nat) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ zU)
    (I : Array Word) (s : St) (hM : Inv s.M) : rd (semXIR I mulIndex s).M q = rd s.M q := by
  rw [mulIndex, semXIR_seq, basis_frame zU q (by decide) (by decide) hq hqd _ I _ (inv_sem I mulIndex_wf.1 hM),
    mulK, sem_blk, mulKC_frame _ _ _ hq hqd]

end Lvm6.Subfield32.Machine
