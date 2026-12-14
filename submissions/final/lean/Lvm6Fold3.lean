-- New for H6 (shape B): the three-claim accumulator check (SPEC-B §3.3). `no-fold`: `κ` (2 × G(1)) only; the line
-- folds are gone (`one-fold` dropped fold 2, this drops fold 1: `h₁`, `t₁`). `acc_A = (a, y_A)` (header), `p_B`
-- (body, first item), the own claim at `b = κ ‖ r_xy` scaled by the copy factor `F`. V checks `Φ_Q(a) = y_A` and the
-- own claim `F·Φ_Q(κ ‖ r_xy) = y_own(κ)` directly, and returns `y_B := Φ_Q(p_B)`, computed (three `Φ_Q` evaluations).
import Lvm6TySpecP
import Lvm6Q2Factor

/-!
# Three `Φ_Q` claims checked directly (`accProgB`, `accSpecB`)

* `accProgB Q lay F yA a pB rxy vs`: the program; returns `y_B = Φ_Q(p_B)`.
* `deltaB`: the own matrices' errors against `F · M̃_o(r_xy)` (`F` the copy factor of `Q2`, `Lvm6Q2Factor`);
  `GoodB`: `Φ_Q(a) = y_A` and every `deltaB = 0`.
* **`ownFold`**: `y_own(κ) − F·Φ_Q(κ ++ r_xy) = Σ_w eq(κ, w)·deltaB w`.
* **`accBadSpecB`**: outside `GoodB` the program never returns (the escape: `κ` by the zero test).
* **`accSpecB`**: from `¬GoodB ∨ M (Φ_Q p_B)` to `M y_B`, for a family `M` of stable history predicates: the
  returned `y_B` is `Φ_Q(p_B)` by construction. So copy B's accumulator input `(p_B, y_B)` is a true `Φ_Q` claim.
-/

set_option autoImplicit false

namespace Lvm6.Fold3

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm.Acc (unitC stable_unitC ncard_unitC doomed_unitC)
open Lvm6.Ty (yOwnE PhiQE selBitsE gKappa matMleE phiQE_fold yOwnE_eq)
open Polynomial Finset
open scoped ENNReal

variable (Q : Program) (lay : Lay) (F yA : E2) (a pB rxy vs : List E2)

/-! ## The program -/

/-- The checks after `κ`: `acc_A` and the own claim, both directly. -/
def passB (κ : List E2) : Prop :=
  PhiQE Q lay a = yA ∧ F * PhiQE Q lay (κ ++ rxy) = yOwnE vs κ

instance (κ : List E2) : Decidable (passB Q lay F yA a rxy vs κ) := by
  unfold passB; infer_instance

/-- **The three-claim check** (SPEC-B §3.3, `no-fold`): `κ`, the checks, `y_B = Φ_Q(p_B)`. -/
def accProgB : VerifierProgram E2 :=
  e2Samples gKappa selBitsE >>= fun κ ↦
    VerifierProgram.require (passB Q lay F yA a rxy vs κ) >>= fun _ ↦ pure (PhiQE Q lay pB)

/-- The own matrices' errors against `F·M̃_o(r_xy)`. -/
def deltaB (w : ℕ) : E2 := vs.getD w 0 - F * matMleE Q lay w rxy

/-- **Nothing to fold away**: `acc_A` is true and every own matrix value is `F·M̃_o`. -/
def GoodB : Prop := PhiQE Q lay a = yA ∧ ∀ w < 2 ^ selBitsE, deltaB Q lay F rxy vs w = 0

/-! ## The own claim -/

/-- **The selector split with the copy factor**. -/
theorem ownFold (hvs : vs.length = 4) (κ : List E2) (hκ : κ.length = selBitsE) :
    yOwnE vs κ - F * PhiQE Q lay (κ ++ rxy) =
      ∑ w ∈ range (2 ^ selBitsE), eqAtF κ w * deltaB Q lay F rxy vs w := by
  set vs0 : List E2 := (List.range 4).map fun w ↦ matMleE Q lay w rxy with hvs0
  have hl0 : vs0.length = 4 := by simp [hvs0]
  have h0 := phiQE_fold Q lay rxy vs0 hl0 κ hκ
  have hz : ∑ w ∈ range (2 ^ selBitsE), eqAtF κ w * Lvm6.Ty.deltaE Q lay vs0 rxy w = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw' : w < 4 := by simpa [selBitsE] using hw
    simp [Lvm6.Ty.deltaE, hvs0, List.getD_eq_getElem?_getD, hw']
  rw [hz, sub_eq_zero, yOwnE_eq vs0 κ hl0 hκ] at h0
  rw [← h0, yOwnE_eq vs κ hvs hκ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' : w < 4 := by simpa [selBitsE] using hw
  simp only [deltaB, hvs0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw',
    Option.map_some, Option.getD_some]
  ring

variable {Q lay F yA a pB rxy vs}

/-- The checks pass only where the zero test of the own errors passes and `acc_A` is true. -/
theorem alive_of_passB (hvs : vs.length = 4) (κ : List E2) (hκ : κ.length = selBitsE)
    (hc : passB Q lay F yA a rxy vs κ) :
    ZeroOnF (deltaB Q lay F rxy vs) κ selBitsE ∧ PhiQE Q lay a = yA := by
  refine ⟨(zeroOnF_full _ hκ).mpr ?_, hc.1⟩
  rw [← ownFold Q lay F rxy vs hvs κ hκ, hc.2, sub_self]

/-! ## The program never returns outside `GoodB` -/

variable {εmax : ℝ≥0∞}

/-- **Outside `GoodB` the program never returns in doom**: `κ` escapes by the zero test (`errG gKappa 1` each);
lead `0`. -/
noncomputable def accBadSpecB (hvs : vs.length = 4) (hκ : errG gKappa 1 ≤ εmax) :
    Spec (accProgB Q lay F yA a pB rxy vs) (fun _ ↦ ¬ GoodB Q lay F yA a rxy vs) (fun _ _ ↦ False)
      εmax 0 0 :=
  ((zeroSpecE2 (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := gKappa)
      (by norm_num) (fun _ ↦ deltaB Q lay F rxy vs) (fun _ ↦ PhiQE Q lay a = yA)
      (n := selBitsE) (m := 1) le_rfl (by rw [Nat.cast_one, one_mul, add_zero]; exact hκ)).mono
    (fun _ hg ↦ by
      rw [doomed_unitC]
      rintro ⟨hz, hΦ⟩
      exact hg ⟨hΦ, (zeroOnF_nil _ _).mp hz⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun κ ↦
  (Spec.require (Pre := fun h ↦ κ.length = selBitsE ∧
      Doomed unitC (fun _ ↦ ZeroOnF (deltaB Q lay F rxy vs) κ selBitsE ∧ PhiQE Q lay a = yA) h)
    (Post := fun _ _ ↦ False) (c := passB Q lay F yA a rxy vs κ)
    fun _ hp hc ↦ doomed_unitC.mp hp.2 (alive_of_passB hvs κ hp.1 hc)).bind' fun _ ↦
  Spec.dead.mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Carrying a stable predicate (the good case) -/

/-- The program's `κ` carries a stable predicate and has length 2. -/
noncomputable def kappaCarry (J : List Ev → Prop) (hJ : ∀ h₀ l, J h₀ → J (h₀ ++ l))
    (hκ : errG gKappa 1 ≤ εmax) :
    Spec (e2Samples gKappa selBitsE) J (fun κ h ↦ κ.length = selBitsE ∧ J h) εmax 0 0 :=
  ((zeroSpecE2 (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := gKappa)
      (by norm_num) (fun _ _ ↦ (0 : E2)) (fun _ ↦ False) (n := selBitsE) (m := 1) le_rfl
      (by rw [Nat.cast_one, one_mul, add_zero]; exact hκ)).frame J (fun h₀ l _ hj ↦ hJ h₀ l hj)).mono
    (fun _ hj ↦ ⟨doomed_unitC.mpr fun h ↦ h.2, hj⟩) (fun _ _ h ↦ ⟨h.1.1, h.2⟩) le_rfl le_rfl le_rfl

open Classical in
/-- **The three-claim check's specification**: from `¬GoodB ∨ M (Φ_Q p_B)` to `M y_B` (the returned `y_B` is
`Φ_Q(p_B)`), for a family of stable predicates `M`. Escapes `errG gKappa 1` per `κ_j`; lead `0`. -/
noncomputable def accSpecB (hvs : vs.length = 4) (M : E2 → List Ev → Prop)
    (hM : ∀ y h₀ l, M y h₀ → M y (h₀ ++ l)) (hκ : errG gKappa 1 ≤ εmax) :
    Spec (accProgB Q lay F yA a pB rxy vs) (fun h ↦ ¬ GoodB Q lay F yA a rxy vs ∨ M (PhiQE Q lay pB) h)
      (fun y h ↦ M y h) εmax 0 0 :=
  if hg : GoodB Q lay F yA a rxy vs then
    ((kappaCarry (M (PhiQE Q lay pB)) (hM _) hκ).bind' fun κ ↦
      (Spec.require (Pre := fun h ↦ κ.length = selBitsE ∧ M (PhiQE Q lay pB) h)
        (Post := fun _ h ↦ M (PhiQE Q lay pB) h) (c := passB Q lay F yA a rxy vs κ) fun _ h _ ↦ h.2).bind' fun _ ↦
      Spec.ret (Post := fun y h ↦ M y h) (PhiQE Q lay pB)).mono
      (fun _ hp ↦ hp.resolve_left (not_not.mpr hg)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else
    (accBadSpecB hvs hκ).mono (fun _ _ ↦ hg) (fun _ _ h ↦ h.elim) le_rfl le_rfl le_rfl

end Lvm6.Fold3
