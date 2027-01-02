import Sponge76Wiring
import TypedView76
namespace Trial.Entry.Capture.Sponge
open LeanVM.Parameters Lvm Lvm.Typed Lvm.E2V Lvm6 Lvm6.Tower32 Packed674
open Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Placement (isBit bits page trY sigY pubY xsY ysY mdY)
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2) (f : ByteArray)
private theorem offsets : trY = 1048576 ∧ sigY = 1114112 ∧ xsY = 1117184 ∧ mdY = 1127936 ∧
    publicStart = 1116160 ∧ oneAt = 1127940 := by decide
theorem scalar_bounds {y : Nat} (h : scalarAddress y) : 2^20 ≤ y ∧ y < 2^21 := by
  unfold scalarAddress at h; have := offsets
  omega
theorem view_scalar {y : Nat} (h : scalarAddress y) :
    view z f y = scalarView z spans y := by
  have b : ¬ isBit y := by
    have := scalar_bounds h
    unfold isBit page
    omega
  have empty : fixed f y = 0 := by
    unfold scalarAddress at h; have := offsets
    unfold fixed atom
    rw [window_read,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),add_zero,add_zero,add_zero]
  rw [view,bits,ite_eq_right b,empty,add_zero,add_zero]
theorem reads_of_view {u : Nat → FK}
    (read : ∀ i, 2^20 ≤ i → i < 2^21 → u i = FK.ofBF64 (view z f i)) :
    readsScalar z u := by
  intro i hi
  obtain ⟨lo,up⟩ := scalar_bounds hi
  rw [read i lo up,view_scalar z f hi]
theorem cells_of_view {ly : Lay} {u : Nat → FK}
    (ok : aliases ly = true)
    (read : ∀ i, 2^20 ≤ i → i < 2^21 → u i = FK.ofBF64 (view z f i)) :
    Cells76 z (memOf ly u) :=
  cells_of z ok (reads_of_view z f read)
end
end Trial.Entry.Capture.Sponge
