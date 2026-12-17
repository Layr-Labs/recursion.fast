-- Folded 21-round wiring sumcheck over `Q0 ⊕ Q1` (eliminating `t_y`, `vs`, `κ`) and 44-var `Φ_both`
-- deterministic accumulator check for Step-16 `1-SP` (`T0-3L-S6D4`), keeping `Lvm6PhBTyWire`/`Check` untouched.
import Lvm6PhBTyCheck
import Lvm6Inner4Ty2Sound

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire)
open Lvm6.Inner4Ary.Ty2 (phiBothE phiVarsBoth)
open Finset
open scoped ENNReal

/-! ## Folded 21-round wiring over `Q0 ⊕ Q1` -/

/-- **Folded 21-variable wiring summand**:
`eq([t_x], 0) · wireGES(Q0, rx, pt) + eq([t_x], 1) · wireGES(Q1, rx, pt)` on `pt ∈ E2^21`. -/
def wireGTwo21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 pt : List E2) : E2 :=
  eqAtF [rx2.getD xVars 0] 0 * wireGES (Ty.entsE Q0 lay0) xVars (Ty.zwE (zz 0)) γ (rx2.take xVars) pt +
  eqAtF [rx2.getD xVars 0] 1 * wireGES (Ty.entsE Q1 lay1) xVars (Ty.zwE (zz 1)) γ (rx2.take xVars) pt

theorem polyLEF_wireGTwo21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2 (pre ++ x :: post) :=
  PolyLEF.add
    (PolyLEF.const_mul (polyLEF_wireGES _ _ _ _ _ pre post) _)
    (PolyLEF.const_mul (polyLEF_wireGES _ _ _ _ _ pre post) _)

theorem valsES_split21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx2 : List E2) (hrx : rx2.length = xVars2) :
    Ty.mleXE rx2 (colQ2 Q0 lay0 Q1 lay1 zz k) =
      eqAtF [rx2.getD xVars 0] 0 * valsES (Ty.entsE Q0 lay0) (Ty.zwE (zz 0)) (rx2.take xVars) k +
      eqAtF [rx2.getD xVars 0] 1 * valsES (Ty.entsE Q1 lay1) (Ty.zwE (zz 1)) (rx2.take xVars) k := by
  have hfit0 := Ty.entsE_fit Q0 lay0 h0
  have hfit1 := Ty.entsE_fit Q1 lay1 h1
  have hpx : 0 < 2 ^ xVars := Nat.two_pow_pos _
  have htl : (rx2.take xVars).length = xVars := by simp [hrx, xVars2]
  have hsp : rx2 = rx2.take xVars ++ [rx2.getD xVars 0] := by
    rw [List.getD_eq_getElem _ _ (by rw [hrx, xVars2]; omega)]
    conv_lhs => rw [← List.take_append_drop xVars rx2]
    congr 1
    rw [List.drop_eq_getElem_cons (by rw [hrx, xVars2]; omega), List.drop_eq_nil_of_le (by rw [hrx, xVars2])]
  have heq0 : ∀ x < 2 ^ xVars, eqAtF rx2 x = eqAtF (rx2.take xVars) x * eqAtF [rx2.getD xVars 0] 0 := fun x hx ↦ by
    conv_lhs => rw [hsp]
    rw [eqAtF_append, eqAtF_mod (rx2.take xVars), htl, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
  have heq1 : ∀ x < 2 ^ xVars, eqAtF rx2 (x + 2 ^ xVars) = eqAtF (rx2.take xVars) x * eqAtF [rx2.getD xVars 0] 1 :=
    fun x hx ↦ by
      conv_lhs => rw [hsp]
      rw [eqAtF_append, eqAtF_mod (rx2.take xVars), htl, Nat.add_mod_right, Nat.mod_eq_of_lt hx,
        Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx, zero_add]
  have hR : Ty.mleXE rx2 (colQ2 Q0 lay0 Q1 lay1 zz k) =
      eqAtF [rx2.getD xVars 0] 0 * (∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q0 lay0 (zz 0) k x) +
      eqAtF [rx2.getD xVars 0] 1 * (∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q1 lay1 (zz 1) k x) := by
    rw [Ty.mleXE, hrx, xVars2, pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx', heq0 x hx']
      simp only [qAt, layAt, ↓reduceIte]; ring
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, add_comm (2 ^ xVars) x, Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx', zero_add,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx', heq1 x hx']
      simp only [qAt, layAt, one_ne_zero, ↓reduceIte]; ring
  have hcol0 : ∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q0 lay0 (zz 0) k x =
      valsES (Ty.entsE Q0 lay0) (Ty.zwE (zz 0)) (rx2.take xVars) k := by
    rw [valsES, ← Ty.sum_slot_collapseE (Ty.entsE Q0 lay0) (2 ^ xVars) (fun e he ↦ (hfit0 e he).2.1)
      (fun e ↦ Ty.inOE k e.o) (fun x ↦ eqAtF (rx2.take xVars) x)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Ty.colE_sum Q0 lay0 (zz 0) hk x]; rfl
  have hcol1 : ∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q1 lay1 (zz 1) k x =
      valsES (Ty.entsE Q1 lay1) (Ty.zwE (zz 1)) (rx2.take xVars) k := by
    rw [valsES, ← Ty.sum_slot_collapseE (Ty.entsE Q1 lay1) (2 ^ xVars) (fun e he ↦ (hfit1 e he).2.1)
      (fun e ↦ Ty.inOE k e.o) (fun x ↦ eqAtF (rx2.take xVars) x)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Ty.colE_sum Q1 lay1 (zz 1) hk x]; rfl
  rw [hR, hcol0, hcol1]

/-- **Start identity of the 21-round folded wiring sumcheck**: the `2^21` cube sum equals `wBatchE γ (vals3Q2 ...)`. -/
theorem wire_nil_Two21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (γ : E2)
    {rx2 : List E2} (hrx : rx2.length = xVars2) :
    tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2) [] =
      Ty.wBatchE γ (vals3Q2 Q0 lay0 Q1 lay1 zz rx2) := by
  have htl : (rx2.take xVars).length = xVars := by simp [hrx, xVars2]
  rw [tCubeSumF_nil]
  simp only [wireGTwo21, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← tCubeSumF_nil yVars (wireGES (Ty.entsE Q0 lay0) xVars (Ty.zwE (zz 0)) γ (rx2.take xVars)),
      ← tCubeSumF_nil yVars (wireGES (Ty.entsE Q1 lay1) xVars (Ty.zwE (zz 1)) γ (rx2.take xVars)),
      wire_nil_ES _ _ _ _ _ (Ty.entsE_fit Q0 lay0 h0) htl,
      wire_nil_ES _ _ _ _ _ (Ty.entsE_fit Q1 lay1 h1) htl]
  simp only [Ty.wBatchE_eq, vals3Q2, vals3ES, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 0 < 3) rx2 hrx,
      valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 1 < 3) rx2 hrx,
      valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 2 < 3) rx2 hrx]
  simp only [List.getD_eq_getElem?_getD]
  ring

/-- **Single-circuit `wireMES` equals `phiG4E`** directly at `(rx, ry)`. -/
theorem wireMES_single_eq_phiG4E (Q : Program) (lay : Lay) (γ : E2) (rx ry : List E2) :
    wireMES (Ty.entsE Q lay) xVars γ rx ry = phiG4E Q lay γ (rx ++ ry) := by
  have hvs := wireMES_vs (Ty.entsE Q lay) xVars (Ty.entsE_o Q lay) γ rx ry
    ((List.range 4).map fun o ↦ matMleES (Ty.entsE Q lay) xVars o (rx ++ ry))
    (fun o ho ↦ by simp [List.getD_eq_getElem?_getD, ho])
  rw [hvs, Ty.wGE_eq, ← sum_matMleE_eq_phiG4E Q lay γ (rx ++ ry)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' : w < 4 := by simpa [Ty.selBitsE] using Finset.mem_range.mp hw
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw',
    Option.map_some, Option.getD_some, matMleES, Ty.matMleE, cE]

/-- **Folded 21-round deferred wiring check algebra** (no `t_y`, no `vs`/`κ`, no `d⁻¹`). -/
theorem wireCheckTwo21_phiG4E (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 ry : List E2) :
    wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2 ry =
      (eqAtF [rx2.getD xVars 0] 0 * phiG4E Q0 lay0 γ (rx2.take xVars ++ ry)) * Ty.mleYE ry (Ty.zwE (zz 0)) +
      (eqAtF [rx2.getD xVars 0] 1 * phiG4E Q1 lay1 γ (rx2.take xVars ++ ry)) * Ty.mleYE ry (Ty.zwE (zz 1)) := by
  unfold wireGTwo21 wireGES
  rw [wireMES_single_eq_phiG4E Q0 lay0, wireMES_single_eq_phiG4E Q1 lay1]
  ring

/-! ## The 21-round wiring sumcheck program and spec -/

/-- **The folded 21-round wiring over `Q0 ⊕ Q1` without its final check**: `γ`, 21 plain rounds,
and `E(1)` merged `W` scalar claim `wEval`. Returns `(γ, (r_y, end value), wEval)`. -/
def wireSumQ2B (v : List E2) : VerifierProgram (E2 × (List E2 × E2) × E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (Ty.wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Read >>= fun wEval ↦ pure (γ, rf, wEval)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- The end claim of the 21-round folded wiring sumcheck over `Q0 ⊕ Q1` for a candidate. -/
def WireEndQ2B (γ : E2) (rx2 ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2 ry

/-- **The 21-round folded wiring sumcheck over `Q0 ⊕ Q1`**: from doom of "the three values are true at `r_x ‖ t_x`"
to doom of "the end value is the folded summand at `(r_x ‖ t_x, r_y)`"; lead `0`. -/
noncomputable def wireSumSpecQ2B (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx2 v : List E2) :
    Spec (wireSumQ2B v)
      (fun h ↦ rx2.length = xVars2 ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars ∧
        Doomed C (fun q ↦ WireEndQ2B Q0 lay0 Q1 lay1 zq w.1 rx2 w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx2.length = xVars2 ∧ v.length = 3 then by
    unfold wireSumQ2B
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 ∧ R q)
      (fun γ q ↦ Ty.wBatchE γ v =
        tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (Ty.gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
          rw [h.2.1, wire_nil_Two21 Q0 lay0 Q1 lay1 h0 h1 _ _ hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2) acc)
      (tCubeSumF_plainFamily yVars 2 _ fun q pre post ↦ polyLEF_wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2 pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw yVars [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars then
      ((e2ReadSpec hst (fun q ↦ rf.2 = tCubeSumF yVars
          (wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2) ([] ++ rf.1) ∧ R q)
          hT).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun wEval ↦
      (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars ∧
          Doomed C (fun q ↦ WireEndQ2B Q0 lay0 Q1 lay1 zq w.1 rx2 w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, wEval)).mono
        (fun _ hp ↦ ⟨hry, Doomed.mono hp fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Phase

/-! ## Direct 44-var `Φ_both` accumulator check (zero bytes, zero soundness error) -/

/-- **Direct 44-var `Φ_both` accumulator check**: requires `phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2`. -/
def accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    VerifierProgram Unit :=
  VerifierProgram.require (phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2) >>= fun _ ↦ pure ()

/-- **Accumulator claim holds** for the 44-var combined circuit polynomial `Φ_both`. -/
def AccOkBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) : Prop :=
  phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2

open Classical in
/-- **Deterministic specification of `accProgBoth`**: zero challenges, zero error. -/
noncomputable def accSpecBoth {Q0 : Program} {lay0 : Lay} {Q1 : Program} {lay1 : Lay}
    {acc : List E2 × E2} {εmax : ℝ≥0∞} (M : List Ev → Prop) :
    Spec (accProgBoth Q0 lay0 Q1 lay1 acc)
      (fun h ↦ ¬ AccOkBoth Q0 lay0 Q1 lay1 acc ∨ M h)
      (fun _ h ↦ M h) εmax 0 0 :=
  (Spec.require (Pre := fun h ↦ ¬ AccOkBoth Q0 lay0 Q1 lay1 acc ∨ M h) (Post := fun _ h ↦ M h)
    (c := phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2) fun _ hp hc ↦ hp.resolve_left (not_not.mpr hc)).bind'
    fun _ ↦ Spec.ret (Post := fun _ h ↦ M h) ()

end Lvm6.PhB
