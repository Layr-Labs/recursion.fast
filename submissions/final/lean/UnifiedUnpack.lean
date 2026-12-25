import TerminalHeader
import UnifiedEmitBudget
import Lvm6XBOut
import Batteries.Tactic.OpenPrivate

namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
open private Lvm6.XB.unpackRd_eq_stW_unpack from Lvm6XBOut
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

def unpack : XIR := .seq (XB.unpackIR XB.tBA tB6)
  (XB.unpackIR XB.tBB (tB6 + XB.halfStrideB))

attribute [local irreducible] semXIR XB.unpackIR child packet

theorem unpack_sem (I : Array Word) (s : St) (inv : Inv s.M)
    (room : XB.mem6B ≤ s.M.size) (q : Stack) (heap : XB.HeapHoldsB s.M q) :
    let z := semXIR I unpack s
    Inv z.M ∧ z.o = s.o ∧ child z.M tB6 (tB6+34875) = packet q := by
  let a := semXIR I (XB.unpackIR XB.tBA tB6) s
  let z := semXIR I (XB.unpackIR XB.tBB (tB6 + XB.halfStrideB)) a
  obtain ⟨lo,frame,invA,outA⟩ := XB.unpackIR_sem I s inv (src := XB.tBA) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide) (le_trans (by decide) room) (Or.inr (by decide))
  have roomA : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact room
  obtain ⟨hi,keep,invZ,outZ⟩ := XB.unpackIR_sem I a invA (src := XB.tBB) (dst := tB6 + XB.halfStrideB)
    (by decide) (by decide) (by decide) (by decide) (le_trans (by decide) roomA) (Or.inr (by decide))
  have low (j : Nat) (hj : j < XB.halfStrideB) : rd z.M (tB6+j) = lane q j := by
    unfold z
    rw [keep _ (by unfold regs tB6; omega) (Or.inl (by omega))]
    unfold a
    rw [lo j hj]
    exact Lvm6.XB.unpackRd_eq_stW_unpack heap (Or.inl rfl) XB.tBA_eq hj
  have high (j : Nat) (hj : j < XB.halfStrideB) :
      rd z.M (tB6 + XB.halfStrideB + j) = lane q (XB.halfStrideB + j) := by
    have stay (k : Nat) (hk : k < 2 * XB.halfStrideB) :
        rd a.M (XB.tBB + k) = rd s.M (XB.tBB + k) :=
      frame _ (by unfold XB.tBB regs; omega) (Or.inl (by unfold XB.halfStrideB XB.tBB tB6 at *; omega))
    unfold z
    rw [hi j hj,stay _ (by omega),Nat.add_assoc,stay _ (by omega),← Nat.add_assoc]
    unfold lane
    rw [show 29 * XB.halfStrideB + (XB.halfStrideB + j) = 30 * XB.halfStrideB + j by omega]
    exact Lvm6.XB.unpackRd_eq_stW_unpack heap (Or.inr rfl) XB.tBB_eq hj
  have read (j : Nat) (hj : j < 65536) : rd z.M (tB6+j) = lane q j := by
    by_cases h : j < XB.halfStrideB
    · exact low j h
    · have r := high (j-XB.halfStrideB) (by unfold XB.halfStrideB at *; omega)
      rwa [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt h)] at r
  rw [unpack,semXIR_seq]
  refine ⟨invZ,outZ.trans outA,?_⟩
  have tr := readTrace6_congr (blkLens spec.trBlks) (W := fun j => rd z.M (tB6+j)) (W' := lane q)
    (fun j hj => read j (by
      have total : 6 + lanesOf (blkLens spec.trBlks) = 34875 :=
        (plan4OutFacts_of_ok geometry.2.2.2).hTot
      omega))
  have sig : sigOf (rd z.M) (tB6+34875) = sigOf (lane q) 34875 := by
    apply sigOf_congr
    intro j hj
    rw [Nat.add_assoc]
    exact read _ (by omega)
  change child z.M _ _ = _
  unfold child packet
  rw [tr,sig]

end Packed674.Unified.Emit
