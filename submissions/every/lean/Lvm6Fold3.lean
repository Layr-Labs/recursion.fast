-- New for H6 (shape B): the three-claim accumulator fold (SPEC-B §3.3): `κ` (2 × G(1)), fold 1 `h₁` (44 E), `t₁`
-- (G(6)), fold 2 `h₂` (44 E), `t₂` (G(6)). `acc_A = (a, y_A)` (header), `p_B` (body, first item), the own claim at
-- `b = κ ‖ r_xy` scaled by the copy factor `F`. V checks `h₁(0) = y_A`, `h₂(0) = h₁(t₁)`, `F·h₂(1) = y_own(κ)`,
-- `Φ_Q(ℓ₂(t₂)) = h₂(t₂)` (`ℓ₁(t) = a + t(a + p_B)`, `ℓ₂(t) = ℓ₁(t₁) + t(ℓ₁(t₁) + b)`), and returns `y_B := h₁(1)`.
import Lvm6TySpecP
import Lvm6Q2Factor

/-!
# Two line folds of three `Φ_Q` claims (`accProgB`, `accSpecB`)

* `accProgB Q lay F yA a pB rxy vs`: the fold program; returns `y_B = h₁(1)`.
* `deltaB`: the own matrices' errors against `F · M̃_o(r_xy)` (`F` the copy factor of `Q2`, `Lvm6Q2Factor`);
  `GoodB`: `Φ_Q(a) = y_A` and every `deltaB = 0`.
* **`ownFold`**: `y_own(κ) − F·Φ_Q(κ ++ r_xy) = Σ_w eq(κ, w)·deltaB w`.
* **`accBadSpecB`**: outside `GoodB` the program never returns (escapes: `κ` by the zero test, `t₁`, `t₂` by the
  line degree 43). **`restBadSpecB`**: after `h₁`, if `Φ_Q(p_B) ≠ h₁(1)` (or the own claim or `acc_A` is false), the
  rest never returns.
* **`accSpecB`**: from `¬GoodB ∨ M (Φ_Q p_B)` to `M y_B`, for a family `M` of stable history predicates: the
  returned `y_B` is `Φ_Q(p_B)` whenever the program returns outside doom. So copy B's accumulator input
  `(p_B, y_B)` is a true `Φ_Q` claim.
-/

set_option autoImplicit false

namespace Lvm6.Fold3

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm.Acc (unitC stable_unitC ncard_unitC doomed_unitC)
open Lvm6.Ty (lineE hEvalE yOwnE PhiQE phiVarsE selBitsE gKappa gT matMleE hPolyE eval_hPolyE natDegree_hPolyE
  lineE_zero lineE_one lineDegE phiQE_fold yOwnE_eq)
open Polynomial Finset
open scoped ENNReal

variable (Q : Program) (lay : Lay) (F yA : E2) (a pB rxy vs : List E2)

/-! ## The program -/

/-- The final checks, at `t₂`. -/
def passB (κ h1 : List E2) (t1 : E2) (h2 : List E2) (t2 : E2) : Prop :=
  hEvalE h1 0 = yA ∧ hEvalE h2 0 = hEvalE h1 t1 ∧ F * hEvalE h2 1 = yOwnE vs κ ∧
    PhiQE Q lay (lineE (lineE a pB t1) (κ ++ rxy) t2) = hEvalE h2 t2

instance (κ h1 : List E2) (t1 : E2) (h2 : List E2) (t2 : E2) :
    Decidable (passB Q lay F yA a pB rxy vs κ h1 t1 h2 t2) := by
  unfold passB; infer_instance

/-- After `κ` and `h₁`: `t₁`, `h₂`, `t₂`, the checks, `y_B = h₁(1)`. -/
def restB (κ h1 : List E2) : VerifierProgram E2 :=
  e2Sample gT >>= fun t1 ↦ e2Reads (phiVarsE + 1) >>= fun h2 ↦ e2Sample gT >>= fun t2 ↦
    VerifierProgram.require (passB Q lay F yA a pB rxy vs κ h1 t1 h2 t2) >>= fun _ ↦ pure (hEvalE h1 1)

/-- **The three-claim fold** (SPEC-B §3.3): `κ`, `h₁`, then `restB`. -/
def accProgB : VerifierProgram E2 :=
  e2Samples gKappa selBitsE >>= fun κ ↦ e2Reads (phiVarsE + 1) >>= fun h1 ↦ restB Q lay F yA a pB rxy vs κ h1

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

/-! ## The escapes -/

/-- After `κ`, `h₁`: `acc_A`, the own claim, and `Φ_Q(p_B) = h₁(1)`. -/
def Alive1 (κ h1 : List E2) : Prop :=
  PhiQE Q lay a = yA ∧ F * PhiQE Q lay (κ ++ rxy) = yOwnE vs κ ∧ PhiQE Q lay pB = hEvalE h1 1

/-- After `t₁`: the fold-1 checks that do not wait for `h₂`, `acc_AB`, the own claim. -/
def Alive2 (κ h1 : List E2) (t1 : E2) : Prop :=
  hEvalE h1 0 = yA ∧ hEvalE h1 t1 = PhiQE Q lay (lineE a pB t1) ∧ F * PhiQE Q lay (κ ++ rxy) = yOwnE vs κ

theorem lineE_length (u v : List E2) (t : E2) : (lineE u v t).length = min u.length v.length := by
  simp [lineE]

variable {Q lay F yA a pB rxy vs}

theorem escape_t1 (ha : a.length = phiVarsE) (hpB : pB.length = phiVarsE) (κ h1 : List E2)
    (hh1 : h1.length = phiVarsE + 1) (hq : ¬ Alive1 Q lay F yA a pB rxy vs κ h1) :
    avgE (fun c ↦ indE (powOK gT c ∧ Alive2 Q lay F yA a pB rxy vs κ h1 (e2OfE c))) ≤ errG gT phiVarsE := by
  by_cases hp : hEvalE h1 0 = yA ∧ F * PhiQE Q lay (κ ++ rxy) = yOwnE vs κ
  · obtain ⟨g, hg, hgv⟩ := lineDegE Q lay a pB ha
    have hlen : a.length = pB.length := by rw [ha, hpB]
    have hne : hPolyE h1 ≠ g := by
      intro he
      have e0 := hgv 0
      have e1 := hgv 1
      rw [← he, eval_hPolyE, lineE_zero _ _ hlen] at e0
      rw [← he, eval_hPolyE, lineE_one _ _ hlen] at e1
      exact hq ⟨by rw [← e0, hp.1], hp.2, e1.symm⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape (by norm_num) hne (natDegree_hPolyE h1 phiVarsE hh1.le) hg)
    rw [eval_hPolyE, hgv]
    exact hc.2.2.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun hc ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    exact hp ⟨hc.2.1, hc.2.2.2⟩

theorem escape_t2 (ha : a.length = phiVarsE) (hpB : pB.length = phiVarsE) (κ h1 : List E2) (t1 : E2)
    (hb : (κ ++ rxy).length = phiVarsE) (h2 : List E2) (hh2 : h2.length = phiVarsE + 1)
    (hq : ¬ Alive2 Q lay F yA a pB rxy vs κ h1 t1) :
    avgE (fun c ↦ indE (powOK gT c ∧ passB Q lay F yA a pB rxy vs κ h1 t1 h2 (e2OfE c))) ≤
      errG gT phiVarsE := by
  by_cases hp : hEvalE h1 0 = yA ∧ hEvalE h2 0 = hEvalE h1 t1 ∧ F * hEvalE h2 1 = yOwnE vs κ
  · have hl1 : (lineE a pB t1).length = phiVarsE := by rw [lineE_length, ha, hpB, min_self]
    obtain ⟨g, hg, hgv⟩ := lineDegE Q lay (lineE a pB t1) (κ ++ rxy) hl1
    have hlen : (lineE a pB t1).length = (κ ++ rxy).length := by rw [hl1, hb]
    have hne : hPolyE h2 ≠ g := by
      intro he
      have e0 := hgv 0
      have e1 := hgv 1
      rw [← he, eval_hPolyE, lineE_zero _ _ hlen] at e0
      rw [← he, eval_hPolyE, lineE_one _ _ hlen] at e1
      exact hq ⟨hp.1, by rw [← hp.2.1, e0], by rw [← e1, hp.2.2]⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape (by norm_num) hne (natDegree_hPolyE h2 phiVarsE hh2.le) hg)
    rw [eval_hPolyE, hgv]
    exact hc.2.2.2.2.symm
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun hc ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    exact hp ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

/-! ## The rest after `h₁` never returns outside `Alive1` -/

/-- `Alive2` after `h₂` (its length carried inside). -/
def AliveH2 (κ h1 : List E2) (t1 : E2) (h2 : List E2) (_ : Unit) : Prop :=
  h2.length = phiVarsE + 1 → Alive2 Q lay F yA a pB rxy vs κ h1 t1

variable {εmax T : ℝ≥0∞}

/-- **After `h₁`, outside `Alive1`, the rest never returns in doom**: `t₁` and `t₂` escape with `errG gT 43`
each. -/
noncomputable def restBadSpecB (ha : a.length = phiVarsE) (hpB : pB.length = phiVarsE) (κ h1 : List E2)
    (hb : (κ ++ rxy).length = phiVarsE) (hh1 : h1.length = phiVarsE + 1)
    (ht : errG gT phiVarsE + T ≤ εmax) (ht0 : errG gT phiVarsE ≤ εmax) :
    Spec (restB Q lay F yA a pB rxy vs κ h1) (fun _ ↦ ¬ Alive1 Q lay F yA a pB rxy vs κ h1)
      (fun _ _ ↦ False) εmax 0 T :=
  ((doomE2SampleSpec (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := gT)
      (fun _ ↦ Alive1 Q lay F yA a pB rxy vs κ h1) (fun t _ ↦ Alive2 Q lay F yA a pB rxy vs κ h1 t)
      (errG gT phiVarsE) (fun _ hq ↦ escape_t1 ha hpB κ h1 hh1 hq)
      (by rw [Nat.cast_one, one_mul, add_zero]; exact ht0)).mono
    (fun _ hq ↦ doomed_unitC.mpr hq) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t1 ↦
  ((e2ReadsSpec (T := 0) (εmax := εmax) stable_unitC (fun _ ↦ Alive2 Q lay F yA a pB rxy vs κ h1 t1) zero_le
      phiVarsE).mono (fun _ h ↦ h)
    (fun h2 _ ⟨hl, hd⟩ ↦ Doomed.mono hd fun _ hk ↦ (show AliveH2 (Q := Q) (lay := lay) (F := F) (yA := yA)
      (a := a) (pB := pB) (rxy := rxy) (vs := vs) κ h1 t1 h2 () from hk) hl) le_rfl le_rfl le_rfl).bind'
    fun h2 ↦
  ((doomE2SampleSpec (C := unitC) (L₀ := 1) (T := T) (εmax := εmax) stable_unitC ncard_unitC (g := gT)
      (AliveH2 (Q := Q) (lay := lay) (F := F) (yA := yA) (a := a) (pB := pB) (rxy := rxy) (vs := vs) κ h1 t1 h2)
      (fun t _ ↦ passB Q lay F yA a pB rxy vs κ h1 t1 h2 t) (errG gT phiVarsE)
      (fun _ hq ↦ by
        have hl : h2.length = phiVarsE + 1 := (not_imp.mp hq).1
        exact escape_t2 ha hpB κ h1 t1 hb h2 hl (not_imp.mp hq).2)
      (by rw [Nat.cast_one, one_mul]; exact ht)).mono
    (fun _ hd ↦ hd) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t2 ↦
  (Spec.require (Pre := Doomed unitC fun _ ↦ passB Q lay F yA a pB rxy vs κ h1 t1 h2 t2)
      (Post := fun _ _ ↦ False) fun _ hd hc ↦ doomed_unitC.mp hd hc).bind' fun _ ↦
  Spec.dead.mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The whole fold never returns outside `GoodB` -/

/-- After `κ` (its length carried inside): the zero test of the own errors and `acc_A`. -/
def AliveKB (κ : List E2) (_ : Unit) : Prop :=
  κ.length = selBitsE → ZeroOnF (deltaB Q lay F rxy vs) κ selBitsE ∧ PhiQE Q lay a = yA

/-- `AliveKB` after `h₁` (its length carried inside). -/
def AliveH1B (κ h1 : List E2) (_ : Unit) : Prop :=
  h1.length = phiVarsE + 1 → AliveKB (Q := Q) (lay := lay) (F := F) (yA := yA) (a := a) (rxy := rxy) (vs := vs) κ ()

/-- From a failed zero test or a false `acc_A`, the claims after `h₁` are not all true. -/
theorem not_alive1 (hr : rxy.length = xVars + yVars) (hvs : vs.length = 4) (κ h1 : List E2)
    (hκ : κ.length = selBitsE)
    (hn : ¬ (ZeroOnF (deltaB Q lay F rxy vs) κ selBitsE ∧ PhiQE Q lay a = yA)) :
    ¬ Alive1 Q lay F yA a pB rxy vs κ h1 := by
  rintro ⟨hA, hown, -⟩
  refine hn ⟨(zeroOnF_full _ hκ).mpr ?_, hA⟩
  rw [← ownFold Q lay F rxy vs hvs κ hκ, hown, sub_self]

/-- **Outside `GoodB` the fold never returns in doom**: `κ` escapes by the zero test (`errG gKappa 1` each),
`t₁`, `t₂` with `errG gT 43`; lead `0`. -/
noncomputable def accBadSpecB (ha : a.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hr : rxy.length = xVars + yVars) (hvs : vs.length = 4) (hκ : errG gKappa 1 ≤ εmax)
    (ht : errG gT phiVarsE + T ≤ εmax) (ht0 : errG gT phiVarsE ≤ εmax) :
    Spec (accProgB Q lay F yA a pB rxy vs) (fun _ ↦ ¬ GoodB Q lay F yA a rxy vs) (fun _ _ ↦ False)
      εmax 0 T :=
  ((zeroSpecE2 (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := gKappa)
      (by norm_num) (fun _ ↦ deltaB Q lay F rxy vs) (fun _ ↦ PhiQE Q lay a = yA)
      (n := selBitsE) (m := 1) le_rfl (by rw [Nat.cast_one, one_mul, add_zero]; exact hκ)).mono
    (fun _ hg ↦ by
      rw [doomed_unitC]
      rintro ⟨hz, hΦ⟩
      exact hg ⟨hΦ, (zeroOnF_nil _ _).mp hz⟩)
    (fun κ _ ⟨hl, hd⟩ ↦ Doomed.mono hd fun _ hk ↦
      (show AliveKB (Q := Q) (lay := lay) (F := F) (yA := yA) (a := a) (rxy := rxy) (vs := vs) κ () from hk) hl)
    le_rfl le_rfl le_rfl).bind' fun κ ↦
  ((e2ReadsSpec (T := 0) (εmax := εmax) stable_unitC
      (AliveKB (Q := Q) (lay := lay) (F := F) (yA := yA) (a := a) (rxy := rxy) (vs := vs) κ) zero_le
      phiVarsE).mono (fun _ h ↦ h)
    (fun h1 _ ⟨hl, hd⟩ ↦ Doomed.mono hd fun _ hk ↦
      (show AliveH1B (Q := Q) (lay := lay) (F := F) (yA := yA) (a := a) (rxy := rxy) (vs := vs) κ h1 () from hk) hl)
    le_rfl le_rfl le_rfl).bind' fun h1 ↦
  if hl : κ.length = selBitsE ∧ h1.length = phiVarsE + 1 then
    (restBadSpecB (T := T) ha hpB κ h1 (by rw [List.length_append, hl.1, hr]; rfl) hl.2 ht ht0).mono
      (fun _ hd ↦ by
        rw [doomed_unitC] at hd
        exact not_alive1 hr hvs κ h1 hl.1 fun hz ↦ hd fun _ _ ↦ hz)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else
    Spec.dead.mono (fun _ hd ↦ by
      rw [doomed_unitC] at hd
      exact hl ⟨(not_imp.mp (not_imp.mp hd).2).1, (not_imp.mp hd).1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Carrying a stable predicate (the good case) -/

/-- A ground sample carries a stable predicate. -/
noncomputable def sampleCarry {g : ℕ} (hg : g ≤ 64) (J : List Ev → Prop)
    (hJ : ∀ h₀ l, J h₀ → J (h₀ ++ l)) : Spec (e2Sample g) J (fun _ h ↦ J h) εmax 0 0 :=
  ((doomE2SampleSpec (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := g)
      (fun _ ↦ False) (fun _ _ ↦ False) 0
      (fun _ _ ↦ avgE_le_of_le fun _ ↦ (indE_of_not fun h ↦ h.2).le) (by simp)).frame J
      (fun h₀ l _ hj ↦ hJ h₀ l hj)).mono
    (fun _ hj ↦ ⟨doomed_unitC.mpr not_false, hj⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

/-- The fold's `κ` carries a stable predicate and has length 2. -/
noncomputable def kappaCarry (J : List Ev → Prop) (hJ : ∀ h₀ l, J h₀ → J (h₀ ++ l))
    (hκ : errG gKappa 1 ≤ εmax) :
    Spec (e2Samples gKappa selBitsE) J (fun κ h ↦ κ.length = selBitsE ∧ J h) εmax 0 0 :=
  ((zeroSpecE2 (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := gKappa)
      (by norm_num) (fun _ _ ↦ (0 : E2)) (fun _ ↦ False) (n := selBitsE) (m := 1) le_rfl
      (by rw [Nat.cast_one, one_mul, add_zero]; exact hκ)).frame J (fun h₀ l _ hj ↦ hJ h₀ l hj)).mono
    (fun _ hj ↦ ⟨doomed_unitC.mpr fun h ↦ h.2, hj⟩) (fun _ _ h ↦ ⟨h.1.1, h.2⟩) le_rfl le_rfl le_rfl

/-- `n + 1` reads carry a stable predicate and have length `n + 1`. -/
noncomputable def readsCarry (n : ℕ) (J : List Ev → Prop) (hJ : ∀ h₀ l, J h₀ → J (h₀ ++ l)) :
    Spec (e2Reads (n + 1)) J (fun xs h ↦ xs.length = n + 1 ∧ J h) εmax 0 0 :=
  ((e2ReadsSpec (C := unitC) (T := 0) (εmax := εmax) stable_unitC (fun _ ↦ False) zero_le n).frame J
      (fun h₀ l _ hj ↦ hJ h₀ l hj)).mono
    (fun _ hj ↦ ⟨doomed_unitC.mpr not_false, hj⟩) (fun _ _ h ↦ ⟨h.1.1, h.2⟩) le_rfl le_rfl le_rfl

open Classical in
/-- **The three-claim fold's specification**: from `¬GoodB ∨ M (Φ_Q p_B)` to `M y_B` (the returned `y_B = h₁(1)`
is `Φ_Q(p_B)` outside doom), for a family of stable predicates `M`. Escapes `errG gKappa 1` per `κ_j`,
`errG gT 43` at `t₁` and at `t₂`; lead `0`. -/
noncomputable def accSpecB (ha : a.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hr : rxy.length = xVars + yVars) (hvs : vs.length = 4) (M : E2 → List Ev → Prop)
    (hM : ∀ y h₀ l, M y h₀ → M y (h₀ ++ l)) (hκ : errG gKappa 1 ≤ εmax) (ht : errG gT phiVarsE ≤ εmax) :
    Spec (accProgB Q lay F yA a pB rxy vs) (fun h ↦ ¬ GoodB Q lay F yA a rxy vs ∨ M (PhiQE Q lay pB) h)
      (fun y h ↦ M y h) εmax 0 0 :=
  if hg : GoodB Q lay F yA a rxy vs then
    ((kappaCarry (M (PhiQE Q lay pB)) (hM _) hκ).bind' fun κ ↦
      (readsCarry phiVarsE (fun h ↦ κ.length = selBitsE ∧ M (PhiQE Q lay pB) h)
        (fun h₀ l hj ↦ ⟨hj.1, hM _ h₀ l hj.2⟩)).bind' fun h1 ↦
      if hl : κ.length = selBitsE ∧ h1.length = phiVarsE + 1 then
      if heq : PhiQE Q lay pB = hEvalE h1 1 then
        (sampleCarry (g := gT) (by norm_num) (M (PhiQE Q lay pB)) (hM _)).mono (fun _ h ↦ h.2.2)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun t1 ↦
        (readsCarry phiVarsE (M (PhiQE Q lay pB)) (hM _)).bind' fun h2 ↦
        (sampleCarry (g := gT) (by norm_num) (M (PhiQE Q lay pB)) (hM _)).mono (fun _ h ↦ h.2)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun t2 ↦
        (Spec.require (Pre := M (PhiQE Q lay pB)) (Post := fun _ h ↦ M (PhiQE Q lay pB) h)
          (c := passB Q lay F yA a pB rxy vs κ h1 t1 h2 t2) fun _ h _ ↦ h).bind' fun _ ↦
        (Spec.ret (Post := fun y h ↦ M y h) (hEvalE h1 1)).mono (fun _ h ↦ heq ▸ h) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl
      else
        (restBadSpecB (T := 0) ha hpB κ h1 (by rw [List.length_append, hl.1, hr]; rfl) hl.2
          (by rw [add_zero]; exact ht) ht).mono
          (fun _ _ hA ↦ heq hA.2.2) (fun _ _ h ↦ h.elim) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hl ⟨hp.2.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ hp ↦ hp.resolve_left (not_not.mpr hg)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else
    (accBadSpecB (T := 0) ha hpB hr hvs hκ (by rw [add_zero]; exact ht) ht).mono (fun _ _ ↦ hg)
      (fun _ _ h ↦ h.elim) le_rfl le_rfl le_rfl

end Lvm6.Fold3
