import Lvm6XDescSb
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXDescBuild
import Subfield32GlueXDescSbL
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

theorem TabOk.of_heap {N B ℓ : ℕ} {M M' : Mem} (h : Lvm6.Subfield32.X.TabOk N B ℓ M) (hB : regs ≤ B)
    (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : Lvm6.Subfield32.X.TabOk N B ℓ M' := fun v hv i hi ↦ by
  have := h v hv i hi
  simp only [rdK] at this ⊢
  rw [hh _ (le_trans hB (by simp only [tbA', yA]; omega)), this]

theorem FlagInv.of_heap {M₀ M M' : Mem} {N ℓ B colB str d tS r q : ℕ} (h : Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q M)
    (hB : regs ≤ B) (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q M' :=
  fun j hj ↦ by rw [hh _ (le_trans hB (by simp only [flA, yA]; omega))]; exact h j hj

open Classical in

theorem sbSpec_eq (M₀ : Mem) (N ℓ colB str d tS r : ℕ) :
    Lvm6.Subfield32.X.sbSpec M₀ N ℓ colB str d tS r =
      ((List.range (2 ^ ℓ)).filter fun j ↦ decide (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j)).take (d + 3) := by
  unfold Lvm6.Subfield32.X.sbSpec
  exact congrArg (List.take (d + 3)) (List.filter_congr fun j _ ↦ decide_eq_decide.2 Iff.rfl)

end Lvm6.Subfield32.X
