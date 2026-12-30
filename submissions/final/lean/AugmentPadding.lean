import ColumnProjection

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset BEEP Machine
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- Only the six short live lanes may change. -/
def checkSlot (j : Idx) : Prop :=
  8 ≤ j.val%16 ∧ j.val%16 < 14 ∧ 24576 ≤ j.val/16 ∧ j.val/16 < 24582

def addChecks (z t : Idx → E2) (j : Idx) : E2 :=
  if checkSlot j then t j else z j

theorem check_dual (cl : FClaim) (i : Idx) (k : Fin 4) (h : checkSlot i) :
    column (dualWord cl) i k = 0 := by
  apply sum_eq_zero
  intro u _
  have bound : i.val < 524288 := i.isLt
  unfold checkSlot at h
  rw [dualWord,Equiv.symm_apply_apply,physical_cube _ _ (layout (i,u)).isLt,
    show (layout (i,u)).val = addr (i.val%16) (i.val/16) u.val from rfl,
    padding _ (by omega) (by omega) u.isLt (by omega),map_zero,zero_mul]

theorem check_product (cl : FClaim) (i : Idx) (k : Fin 4) (z t : Idx → E2) :
    column (dualWord cl) i k * addChecks z t i = column (dualWord cl) i k * z i := by
  by_cases h : checkSlot i
  · rw [check_dual cl i k h,zero_mul,zero_mul]
  · simp [addChecks,h]

theorem check_unused (p : Idx × Fin 4) (hu : used ((layout p).val/1024)) :
    ¬ checkSlot p.1 := by
  intro h
  rcases p with ⟨i,u⟩
  change checkSlot i at h
  unfold checkSlot at h
  have bound : i.val < 524288 := i.isLt
  have hz : place (fun _ => (1:ℕ)) (layout (i,u)).val = 0 :=
    padding _ (l:=i.val%16) (r:=i.val/16) (by omega) (by omega) u.isLt (by omega)
  rw [place,ite_eq_left hu] at hz
  contradiction

theorem recover_checks (z t : Idx → E2) (i : Nat) (hi : i < 2^21) :
    recover (addChecks z t) i = recover z i := by
  by_cases h : live i
  · obtain ⟨hb,hu,_⟩ := target_spec hi h
    let a : Addr := ⟨target i,hb⟩
    have hn : ¬ checkSlot (layout.symm a).1 :=
      check_unused _ (by rw [Equiv.apply_symm_apply]; exact hu)
    simp only [recover,restore,ite_eq_left h,expand,dite_eq_left
      (show target i < 2097152 from hb),decode,Equiv.symm_apply_apply]
    rw [addChecks,ite_eq_right hn]
  · simp [recover,restore,h]

theorem check_roundtrip (q : Stack) (hs : Supported q)
    (low : ∀ i < 2^21, q i ∈ Lvm6.Subfield32.low) (t : Idx → E2) (i : Nat) (hi : i < 2^21) :
    recover (addChecks (encode q) t) i = q i :=
  (recover_checks _ _ i hi).trans (recover_encode q hs low i hi)
#print axioms check_roundtrip
#print axioms check_product
end
end Packed674.Columns14
