-- New for H6 (shape B): the zerocheck over `Q2 = Q ⊕ Q` (SPEC-B §2 row 6: `21 × G(1)` τ, 21 eq rounds, `E(3)`). Route
-- (logged in LOG-L1): Q2 is not a `Program`, and the typed specs are keyed to `(Q, lay)` at `xVars = 20`; instead of
-- re-keying `Lvm6TySpecP`, the Q2 phase's tables are the two copies' Q-level tables (`colE`, `deltaZE`) side by side
-- on 21 slot bits (copy bit = slot bit 20, `Lvm6Q2Factor.copyB`), and the Q-level algebra is reused.
import Lvm6TySpecP

/-!
# The zerocheck over `Q2`

For the two copies' word functions `zz 0`, `zz 1`:
* `colQ2 j x'`, `deltaQ2 x'`: copy `x' / 2^20`'s column / relation table at slot `x' % 2^20`;
* `vals3Q2`, `zeroGQ2`: the columns' extensions at a point of 21 coordinates, `A·B + C`;
* **`wiringRel_of_zeroOnQ2`**: the table vanishing on the 21-bit cube is `WiringRelE` of **both** copies;
* **`zeroSpecQ2`**: `zeroProgQ2` (= `zeroProgE` at 21 coordinates) from doom of the table on the cube to doom of
  "the three values are the doubled columns' extensions at `r_x`" (lead 0, `errG gTau 1`, `errG gZero 2`).
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gTau gZero colE deltaZE zfinE mleXE polyLEF_mleXE wiringRelE_of_zeroOn WiringRelE)
open Finset
open scoped ENNReal

/-- Slot variables of `Q2`: one more than `Q`'s. -/
abbrev xVars2 : ℕ := xVars + 1

/-- Copy `x' / 2^20`'s column `j` at slot `x' % 2^20`. -/
def colQ2 (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (j x' : ℕ) : E2 :=
  colE Q lay (zz (x' / 2 ^ xVars)) j (x' % 2 ^ xVars)

/-- Copy `x' / 2^20`'s relation at slot `x' % 2^20`. -/
def deltaQ2 (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (x' : ℕ) : E2 :=
  deltaZE Q lay (zz (x' / 2 ^ xVars)) (x' % 2 ^ xVars)

/-- The doubled columns' extensions. -/
def vals3Q2 (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (pt : List E2) : List E2 :=
  [mleXE pt (colQ2 Q lay zz 0), mleXE pt (colQ2 Q lay zz 1), mleXE pt (colQ2 Q lay zz 2)]

/-- The doubled zerocheck's summand. -/
def zeroGQ2 (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (pt : List E2) : E2 := zfinE (vals3Q2 Q lay zz pt)

/-- `abc2`: the three values from the two sent and the round's final value, `C = fin + A·B` (characteristic 2). -/
def abc3 (fin : E2) (v2 : List E2) : List E2 := [v2.getD 0 0, v2.getD 1 0, fin + v2.getD 0 0 * v2.getD 1 0]

/-- **The zerocheck over `Q2`** (21 coordinates `τ`, 21 eq rounds, `A, B` sent, `C` derived: `abc2`). -/
def zeroProgQ2 : VerifierProgram (List E2 × List E2) :=
  e2Samples gTau xVars2 >>= fun τ ↦ sumcheckE2 gZero 0 3 (τ.map some) >>= fun rf ↦ e2Reads 2 >>= fun v2 ↦
    VerifierProgram.require (rf.2 = (abc3 rf.2 v2).getD 0 0 * (abc3 rf.2 v2).getD 1 0 + (abc3 rf.2 v2).getD 2 0)
      >>= fun _ ↦ pure (rf.1, abc3 rf.2 v2)

theorem polyLEF_zeroGQ2 (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (pre post : List E2) :
    PolyLEF 2 fun x ↦ zeroGQ2 Q lay zz (pre ++ x :: post) :=
  PolyLEF.add (PolyLEF.mul (polyLEF_mleXE pre post _) (polyLEF_mleXE pre post _))
    ((polyLEF_mleXE pre post _).mono (by norm_num))

theorem mleXE_bitsN {n u : ℕ} (hu : u < 2 ^ n) (f : ℕ → E2) : mleXE (bitsF u n) f = f u := by
  rw [mleXE, bitsF_length]
  exact sum_eqAtF_bitsF hu f

theorem zeroGQ2_bits (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) {u : ℕ} (hu : u < 2 ^ xVars2) :
    zeroGQ2 Q lay zz (bitsF u xVars2) = deltaQ2 Q lay zz u := by
  simp only [zeroGQ2, zfinE, vals3Q2, List.getD_cons_zero, List.getD_cons_succ, mleXE_bitsN hu, colQ2, colE,
    deltaQ2, deltaZE, Lvm6.Ty.relE, FE2.toE2_add, FE2.fe2_mul_eq]
  simp

theorem zeroGQ2_cube (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) {τ : List E2} (hτ : τ.length = xVars2) :
    eqCubeSumF τ xVars2 (zeroGQ2 Q lay zz) [] = foldTF (deltaQ2 Q lay zz) τ 0 := by
  rw [eqCubeSumF_nil, foldTF, hτ]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [zeroGQ2_bits Q lay zz (Finset.mem_range.mp hu), mul_zero, add_zero]

/-- **The doubled table vanishing on the cube is both copies' wiring relation.** -/
theorem wiringRel_of_zeroOnQ2 (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK)
    (h : ZeroOnF (deltaQ2 Q lay zz) [] xVars2) (t : ℕ) (ht : t < 2) : WiringRelE Q lay (zz t) := by
  refine wiringRelE_of_zeroOn Q lay hlay (zz t) ?_
  rw [zeroOnF_nil] at h ⊢
  intro x hx
  have hx' : x + 2 ^ xVars * t < 2 ^ xVars2 := by
    have e2 : 2 ^ xVars2 = 2 ^ xVars + 2 ^ xVars := by rw [xVars2, pow_succ, mul_two]
    rw [e2]
    generalize 2 ^ xVars = a at hx ⊢
    interval_cases t <;> omega
  have e := h _ hx'
  rwa [deltaQ2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx, zero_add] at e

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- **The zerocheck over `Q2`**: from doom of the doubled table on the cube to doom of "the three values are the
doubled columns' extensions at `r_x`"; lead `0`. -/
noncomputable def zeroSpecQ2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hτ : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax) (hz : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax) (hT : T ≤ εmax) :
    Spec zeroProgQ2 (Doomed C (fun q ↦ ZeroOnF (deltaQ2 Q lay (zq q)) [] xVars2 ∧ R q))
      (fun r h ↦ r.1.length = xVars2 ∧ r.2.length = 3 ∧
        Doomed C (fun q ↦ r.2 = vals3Q2 Q lay (zq q) r.1 ∧ R q) h) εmax 0 T := by
  unfold zeroProgQ2
  refine (zeroSpecE2 (T := 0) hst hcard (g := gTau) (by norm_num) (fun q ↦ deltaQ2 Q lay (zq q)) R
    (n := xVars2) (m := xVars2 - 1) (by norm_num) hτ).bind' fun τ ↦ ?_
  exact if hτl : τ.length = xVars2 then
    ((eqSumcheckGSpec (T := 0) hst hcard R (Fm := fun q acc ↦ eqCubeSumF τ xVars2 (zeroGQ2 Q lay (zq q)) acc)
        (eqCubeSumF_eqFamily τ xVars2 2 hτl _ fun q pre post ↦ polyLEF_zeroGQ2 Q lay (zq q) pre post)
        (count := 3) (by norm_num) (by norm_num) (g := gZero) (by norm_num) hz τ [] 0 (by simp)).mono
      (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦ ⟨fun v hv ↦ by
          rw [hτl, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hv
          rw [hv, ← zeroGQ2_cube Q lay (zq q) hτl]
          exact hq.1.symm, hq.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl zero_le).bind' fun rf ↦
    if hrf : rf.1.length = xVars2 then
      ((e2ReadsSpec hst (fun q ↦ rf.2 = eqCubeSumF τ xVars2 (zeroGQ2 Q lay (zq q)) ([] ++ rf.1) ∧ R q)
          hT 1).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind' fun v2 ↦
        (Spec.require (Pre := fun h ↦ v2.length = 2 ∧ Doomed C (fun q ↦
            rf.2 = eqCubeSumF τ xVars2 (zeroGQ2 Q lay (zq q)) ([] ++ rf.1) ∧ R q) h)
          (Post := fun _ h ↦ (abc3 rf.2 v2).length = 3 ∧
            Doomed C (fun q ↦ abc3 rf.2 v2 = vals3Q2 Q lay (zq q) rf.1 ∧ R q) h)
          fun _ hp hc ↦ ⟨rfl, Doomed.mono hp.2 fun q hq ↦ ⟨by
            rw [List.nil_append, eqCubeSumF_full _ _ _ hrf hτl, hc, zeroGQ2, hq.1]; rfl, hq.2⟩⟩).bind' fun _ ↦
          (Spec.ret (Post := fun r h ↦ r.1.length = xVars2 ∧ r.2.length = 3 ∧
              Doomed C (fun q ↦ r.2 = vals3Q2 Q lay (zq q) r.1 ∧ R q) h) (rf.1, abc3 rf.2 v2)).mono
            (fun _ hp ↦ ⟨hrf, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hrf (hp.1.trans (by simp [hτl]))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hτl (hp.1.trans (by norm_num))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Phase

end Lvm6.PhB
