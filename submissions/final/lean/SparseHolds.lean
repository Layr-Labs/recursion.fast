import SparsePack021
import SparseStack

namespace Packed674.Machine.Sparse
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters SparsePages Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

/-- Bijection of logical bit addresses onto physical opening addresses. -/
def limbEquiv : Fin (2^21) ≃ Fin (2^21) where
  toFun i := ⟨move dst 8192 i,by
    have h : dst (i.val / 8192) < 256 := (pages ⟨i.val/8192,by omega⟩).1
    unfold move; omega⟩
  invFun i := ⟨move src 8192 i,by
    have h : src (i.val / 8192) < 256 := (pages ⟨i.val/8192,by omega⟩).2.1
    unfold move; omega⟩
  left_inv i := Fin.ext (SparsePages.restore 8192 i (by decide) i.isLt)
  right_inv i := by
    have h : dst (src (i.val / 8192)) = i.val / 8192 := (pages ⟨i.val/8192,by omega⟩).2.2.2.1
    apply Fin.ext
    change move dst 8192 (move src 8192 i) = i.val
    unfold move
    rw [show (src (i.val/8192)*8192 + i.val%8192)/8192 = src (i.val/8192) by omega,h]
    omega

theorem logical_holds (c : FClaim) (q : Stack) :
    (physical c).dec.Holds 21 q ↔ c.dec.Holds 21 (logical q) := by
  unfold StackClaim6.Holds
  rw [← limbEquiv.sum_comp]
  have e (i : Fin (2^21)) :
      (physical c).dec.1 (boolPt 21 (limbEquiv i)) = c.dec.1 (boolPt 21 i) := by
    rw [physical_cube _ _ (limbEquiv i).isLt]
    exact congrArg (fun j => c.dec.1 (boolPt 21 j)) (SparsePages.restore 8192 i (by decide) i.isLt)
  simp only [e]
  rfl

end Packed674.Machine.Sparse
