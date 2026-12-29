import BipartiteMerkle
import BitLabels

namespace Packed674.BitGrade
open Lvm.Bip

/-- Sub-byte widths use codes 0 through 22 (`225..247` bits). Code 31 retains 248 bits. -/
def grade (t r : Nat) : Nat :=
  if t < 3 ∧ r < 16 then
    mchgBwOfDrop (256 - (BitLabels.widthsCapped.getD t []).getD r 248)
  else 31

theorem range (t r : Nat) :
    (0 ≤ grade t r ∧ grade t r < 23) ∨ grade t r = 31 := by
  by_cases h : t < 3 ∧ r < 16
  · have all : ∀ i : Fin 3, ∀ j : Fin 16,
        (0 ≤ grade i j ∧ grade i j < 23) ∨ grade i j = 31 := by decide +kernel
    exact all ⟨t,h.1⟩ ⟨r,h.2⟩
  · simp [grade,h]

theorem actual : ∀ t : Fin 3, ∀ r : Fin 24,
    mchgBitWidth (grade t r) =
      (BitLabels.widthsCapped.getD t []).getD r 248 := by decide +kernel

theorem limits {w : Nat} (h : (0 ≤ w ∧ w < 23) ∨ w = 31 ∨ w = 32) :
    w ≤ 32 ∧ 225 ≤ mchgBitWidth w ∧ mchgBitWidth w ≤ 256 := by
  unfold mchgBitWidth
  split <;> omega

theorem top (t r : Nat) (h : grade t r = 31) : grade t (r+1) = 31 := by
  by_cases inTable : t < 3 ∧ r < 16
  · have all : ∀ i : Fin 3, ∀ j : Fin 16, grade i j = 31 → grade i (j.val+1) = 31 := by decide +kernel
    exact all ⟨t,inTable.1⟩ ⟨r,inTable.2⟩ h
  · rw [grade,ite_eq_right (by omega)]

end Packed674.BitGrade
