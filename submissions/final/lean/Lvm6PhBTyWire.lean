-- New for H6 (shape B): the wiring over `Q2` (SPEC-B §2 row 6: `G(2)` γ, 22 plain rounds, `E(4)` matrix values,
-- `E(4)` region values). The final check `rf.2 = wGE γ vs · (Σ rv + virt)` is deferred (SPEC-B §3.3: copy B's PUB
-- holds `y_B = Φ_Q(p_B)`, known after the fold), so `wireSumQ2` stops after the reads and leaves the sumcheck's end
-- claim in doom. The wiring algebra is restated for an entry list (`entsQ2 (entsE Q lay)` at 21/22 variables).
import Lvm6PhBTyZero
import Lvm6Q2Factor
import Lvm6PhBHotProg
import Lvm6HwSumM

/-!
# The wiring over `Q2`

* Generic in an entry list `es` with `o < 4`, slots `< 2^xv`, words `< 2^n`: `valsES`, `vals3ES`, `matMleES`, `wireMES`,
  `wireGES`; `polyLEF_wireGES`, **`wire_nil_ES`** (the cube sum is the batch of the three values), **`wireMES_vs`**.
* At `Q2`: `z2 zz` (word `y'` of copy `y' / 2^21`), `entsQ2_fit`, **`vals3ES_Q2`** (the entry-sum values are the
  zerocheck's `vals3Q2`).
* **`wireSumQ2`**, **`wireSumSpecQ2`**: from doom of "the three values are true at `r_x`" to doom of "the
  sumcheck's end value is `wireGES` at `(r_x, r_y)`" (lead 0, `errG gGamma 2`, `errG gWire 2`).
* With the Hotwire lookup (C12 H+): **`wireSumQ2H`** draws `(γ, ρ)` in one ground group, starts the rounds at
  `wBatch_γ(v) + ρ·S` and reads the seed value `m` after the regions (refv `verify_typed_b`); the summand is
  `wireGH = wireGES + hotTerm` (`polyLEF_wireGH`, **`wire_nil_H`**). **`wireSumSpecQ2H`**: from doom of "the three
  values are true, the lookup's frame holds at `[]` and its read-sum deficit is `0`" to doom of
  **`WireEndQ2H`** and the frame at `r_y` (the rounds by `sumcheckGSpecML` with `rmB_step`).
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire wBatchE wGE wBatchE_eq wGE_eq kE inOE colE colE_sum mleXE mleYE
  sum_slot_collapseE sum_k_collapseE sum_pos_collapseE sum_sel_filterE polyLEF_listSumE polyLEF_mleYE gamma_escapeE
  entsE entsE_fit selBitsE)
open Lvm6.Q2 (entsQ2 copyB)
open Finset
open scoped ENNReal

/-! ## The wiring algebra for an entry list -/

section ES

variable (es : List EntT) (xv : ℕ)

/-- An entry's coefficient in `E2`. -/
def cE (e : EntT) : E2 := FE2.toE2 e.c

/-- Value `k` (`A`, `B`, `C = D + W`) at `r_x`, as an entry sum. -/
def valsES (zw : ℕ → E2) (rx : List E2) (k : ℕ) : E2 :=
  (es.map fun e ↦ if inOE k e.o then eqAtF rx e.x * (cE e * zw e.y) else 0).sum

/-- The three values `A`, `B`, `C = D + W` at `r_x`, as entry sums. -/
def vals3ES (zw : ℕ → E2) (rx : List E2) : List E2 := [valsES es zw rx 0, valsES es zw rx 1, valsES es zw rx 2]

/-- Matrix `o`'s extension at `(r_x, r_y)`. -/
def matMleES (o : ℕ) (rxy : List E2) : E2 :=
  ((es.filter fun e ↦ e.o == o).map fun e ↦ cE e * eqAtF rxy (e.x + 2 ^ xv * e.y)).sum

/-- The four matrices batched by `γ` at `(r_x, pt)`. -/
def wireMES (γ : E2) (rx pt : List E2) : E2 :=
  (es.map fun e ↦ γ ^ kE e.o * (cE e * eqAtF (rx ++ pt) (e.x + 2 ^ xv * e.y))).sum

/-- The wiring's summand. -/
def wireGES (zw : ℕ → E2) (γ : E2) (rx pt : List E2) : E2 := wireMES es xv γ rx pt * mleYE pt zw

theorem polyLEF_wireGES (zw : ℕ → E2) (γ : E2) (rx pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGES es xv zw γ rx (pre ++ x :: post) := by
  refine PolyLEF.mul ?_ (polyLEF_mleYE pre post zw)
  refine polyLEF_listSumE 1 _ _ fun e _ ↦ PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _
  have := polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xv * e.y)
  simpa only [List.append_assoc] using this

/-- **The wiring's start**: the cube sum of the summand is the batch of the three values. -/
theorem wire_nil_ES (zw : ℕ → E2) (γ : E2) (n : ℕ)
    (hfit : ∀ e ∈ es, e.o < 4 ∧ e.x < 2 ^ xv ∧ e.y < 2 ^ n) {rx : List E2} (hrx : rx.length = xv) :
    tCubeSumF n (wireGES es xv zw γ rx) [] = wBatchE γ (vals3ES es zw rx) := by
  have hy : ∀ e ∈ es, e.y < 2 ^ n := fun e he ↦ (hfit e he).2.2
  have hb : wBatchE γ (vals3ES es zw rx) =
      (es.map fun e ↦ γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y))).sum := by
    rw [wBatchE_eq, ← sum_k_collapseE es (fun e he ↦ (hfit e he).1) γ]
    simp [vals3ES, valsES, Finset.sum_range_succ]
  rw [tCubeSumF_nil, hb]
  have hpt : ∀ u < 2 ^ n, ∀ e ∈ es,
      eqAtF (rx ++ bitsF u n) (e.x + 2 ^ xv * e.y) = eqAtF rx e.x * (if e.y = u then 1 else 0) :=
    fun u hu e he ↦ by
      have hx := (hfit e he).2.1
      rw [eqAtF_append, eqAtF_mod rx, hrx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, eqAtF_bitsF_lt hu (hy e he)]
  have hmle : ∀ u < 2 ^ n, mleYE (bitsF u n) zw = zw u := fun u hu ↦ by
    rw [mleYE, bitsF_length]
    exact sum_eqAtF_bitsF hu _
  have hu : ∀ u ∈ range (2 ^ n), wireGES es xv zw γ rx (bitsF u n) =
      (es.map fun e ↦ if e.y = u then γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y)) else 0).sum := fun u hu ↦ by
    have hu' := Finset.mem_range.mp hu
    rw [wireGES, wireMES, hmle u hu', ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [hpt u hu' e he]
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [Finset.sum_congr rfl hu]
  exact sum_pos_collapseE es EntT.y (2 ^ n) hy _

/-- **The batched matrices are the four matrix values batched**, when they are true. -/
theorem wireMES_vs (hes : ∀ e ∈ es, e.o < 4) (γ : E2) (rx ry vs : List E2)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES es xv o (rx ++ ry)) : wireMES es xv γ rx ry = wGE γ vs := by
  rw [wGE_eq, Finset.sum_congr rfl fun o ho ↦ by
    rw [hV o (by simpa [selBitsE] using Finset.mem_range.mp ho)]]
  simp only [matMleES]
  rw [sum_sel_filterE (fun o ↦ γ ^ kE o) _ _ hes]
  rfl

end ES

/-! ## At `Q2` -/

/-- **The doubled word function**: word `y'` of copy `y' / 2^21`. -/
def z2 (zz : ℕ → ℕ → FK) (y : ℕ) : FK := zz (y / 2 ^ yVars) (y % 2 ^ yVars)

theorem entsQ2_fit (Q : Program) (lay : Lay) (hlay : lay.Ok Q) :
    ∀ e ∈ entsQ2 (entsE Q lay), e.o < 4 ∧ e.x < 2 ^ xVars2 ∧ e.y < 2 ^ (yVars + 1) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · have := entsE_fit Q lay hlay e he
    refine ⟨this.1, ?_, ?_⟩
    · have := this.2.1; rw [xVars2, pow_succ]; omega
    · have := this.2.2; rw [pow_succ]; omega
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have := entsE_fit Q lay hlay e₀ he₀
    refine ⟨this.1, ?_, ?_⟩
    · have hx := this.2.1
      show e₀.x + 2 ^ xVars < 2 ^ (xVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hx _) (by rw [← mul_two, ← pow_succ])
    · have hy := this.2.2
      show e₀.y + 2 ^ yVars < 2 ^ (yVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hy _) (by rw [← mul_two, ← pow_succ])

/-- **The entry-sum values at `Q2` are the zerocheck's** (`vals3Q2`). -/
theorem valsES_Q2 (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx : List E2) (hrx : rx.length = xVars2) :
    valsES (entsQ2 (entsE Q lay)) (Ty.zwE (z2 zz)) rx k = mleXE rx (colQ2 Q lay zz k) := by
  have hfit := entsE_fit Q lay hlay
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  have hpx : 0 < 2 ^ xVars := Nat.two_pow_pos _
  -- the right side split at the copy bit
  have hR : mleXE rx (colQ2 Q lay zz k) =
      (∑ x ∈ range (2 ^ xVars), eqAtF rx x * colE Q lay (zz 0) k x) +
        ∑ x ∈ range (2 ^ xVars), eqAtF rx (x + 2 ^ xVars) * colE Q lay (zz 1) k x := by
    rw [mleXE, hrx, xVars2, pow_succ, mul_two, Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx']
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, add_comm (2 ^ xVars) x, Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx', zero_add,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx']
  have hcol : ∀ (t : ℕ) (w : ℕ → E2), ∑ x ∈ range (2 ^ xVars), w x * colE Q lay (zz t) k x =
      ((entsE Q lay).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz t) e.y) else 0).sum := by
    intro t w
    rw [← sum_slot_collapseE (entsE Q lay) (2 ^ xVars) (fun e he ↦ (hfit e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q lay (zz t) hk x]; rfl
  rw [hR, hcol 0 (fun x ↦ eqAtF rx x), hcol 1 (fun x ↦ eqAtF rx (x + 2 ^ xVars))]
  unfold valsES entsQ2
  rw [List.map_append, List.sum_append, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit e he).2.2
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit e he).2.2
    simp only [Function.comp_apply, copyB, cE, Ty.zwE, z2]
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hy, zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    try rfl

theorem vals3ES_Q2 (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK) (rx : List E2)
    (hrx : rx.length = xVars2) :
    vals3ES (entsQ2 (entsE Q lay)) (Ty.zwE (z2 zz)) rx = vals3Q2 Q lay zz rx := by
  simp only [vals3ES, vals3Q2, valsES_Q2 Q lay hlay zz (by norm_num : 0 < 3) rx hrx,
    valsES_Q2 Q lay hlay zz (by norm_num : 1 < 3) rx hrx, valsES_Q2 Q lay hlay zz (by norm_num : 2 < 3) rx hrx]

/-! ## The wiring sumcheck over `Q2` -/

/-- **The wiring over `Q2` without its final check**: `γ`, 22 plain rounds, the four matrix values, the four
region values. Returns `(γ, (r_y, end value), vs, rv)`. -/
def wireSumQ2 (v : List E2) : VerifierProgram (E2 × (List E2 × E2) × List E2 × List E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate (yVars + 1) none) >>= fun rf ↦
    e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦ pure (γ, rf, vs, rv)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- The end claim of the wiring sumcheck over `Q2` for a candidate. -/
def WireEndQ2 (γ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 (zq q))) γ rx ry

/-- **The wiring sumcheck over `Q2`**: from doom of "the three values are true at `r_x`" to doom of "the end
value is the summand at `(r_x, r_y)`"; lead `0`; groups `γ` (`errG gGamma 2`) and the rounds (`errG gWire 2`). -/
noncomputable def wireSumSpecQ2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (hlay : lay.Ok Q)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx v : List E2) :
    Spec (wireSumQ2 v)
      (fun h ↦ rx.length = xVars2 ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q lay (zq q) rx ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.length = 4 ∧
        Doomed C (fun q ↦ WireEndQ2 Q lay zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx.length = xVars2 ∧ v.length = 3 then by
    unfold wireSumQ2
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3Q2 Q lay (zq q) rx ∧ R q)
      (fun γ q ↦ wBatchE γ v =
        tCubeSumF (yVars + 1) (wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 (zq q))) γ rx) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3Q2 Q lay (zq q) rx := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
          rw [h.2.1, wire_nil_ES _ _ _ _ _ (entsQ2_fit Q lay hlay) hz.1, vals3ES_Q2 Q lay hlay _ rx hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF (yVars + 1) (wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 (zq q))) γ rx) acc)
      (tCubeSumF_plainFamily (yVars + 1) 2 _ fun q pre post ↦ polyLEF_wireGES _ _ _ γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw (yVars + 1) [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars + 1 then
      ((e2ReadsSpec hst (fun q ↦ rf.2 = tCubeSumF (yVars + 1)
          (wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 (zq q))) γ rx) ([] ++ rf.1) ∧ R q) zero_le 3).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vs ↦
      if hvs : vs.length = 4 then
        ((e2ReadsSpec hst (fun q ↦ rf.2 = tCubeSumF (yVars + 1)
            (wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 (zq q))) γ rx) ([] ++ rf.1) ∧ R q) hT 3).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rv ↦
        (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.length = 4 ∧
            Doomed C (fun q ↦ WireEndQ2 Q lay zq w.1 rx w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, vs, rv)).mono
          (fun _ hp ↦ ⟨hry, hvs, hp.1, Doomed.mono hp.2 fun q ⟨hE, hR⟩ ↦
            ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hvs hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Phase

/-! ## The wiring with the lookup's hot term -/

open Lvm6.PhBTab (hotTerm readSumDef rowGamma RmB hotAcc mGamma hot_nil rmB_step polyLEF_hotTerm getD_ofFn
  exists_ne_zero_one)

/-- **The wiring's output** with the lookup's term (refv `verify_typed_b`, before the relay):
`((γ, ρ), (r_y, end value), vs, rv, m)` — the batching challenge `γ` and the hot term's `ρ` (one ground group), the
wiring point `r_y` (22 coordinates) and the rounds' end value, the four matrix values at `(r_x, r_y)`, the four
region values, and the prover's seed value `m = M(r_y lo)` (checked on the stack by the seed claim). -/
abbrev WireOutH : Type := (E2 × E2) × (List E2 × E2) × List E2 × List E2 × E2

/-- **The wiring over `Q2` with the hot term, without its final check**: `(γ, ρ)` in one ground group, 22 plain
rounds from `wBatch_γ(v) + ρ·S` (`S` the read sum), the four matrix values, the four region values and the seed
value `m`. -/
def wireSumQ2H (v : List E2) (S : E2) : VerifierProgram WireOutH :=
  Lvm6.Mb.e2SampleN gGamma 2 >>= fun gr ↦
    sumcheckE2 gWire (wBatchE (gr.getD 0 0) v + gr.getD 1 0 * S) 3 (List.replicate (yVars + 1) none) >>= fun rf ↦
      e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦ e2Reads 1 >>= fun m ↦
        pure ((gr.getD 0 0, gr.getD 1 0), rf, vs, rv, m.getD 0 0)

/-- **The wiring's summand with the hot term**: `wireGES + hotTerm` at a point of the 22 wiring coordinates. -/
def wireGH (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (s : Lvm6.Stack) (τ : List E2) (γh γ2 γ ρ : E2)
    (rx : List E2) (y : List E2) : E2 :=
  wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 zz)) γ rx y + hotTerm s τ γh γ2 ρ y

theorem polyLEF_wireGH (Q : Program) (lay : Lay) (zz : ℕ → ℕ → FK) (s : Lvm6.Stack) (τ : List E2)
    (γh γ2 γ ρ : E2) (rx pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGH Q lay zz s τ γh γ2 γ ρ rx (pre ++ x :: post) :=
  (polyLEF_wireGES _ _ _ γ rx pre post).add (polyLEF_hotTerm s τ γh γ2 ρ pre post)

/-- **The start with the hot term**: the summand's cube sum is the batch of the zerocheck's three values plus
`ρ·Σ_j acc_q(τ, j)·M_γ(j)`. -/
theorem wire_nil_H (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK) (s : Lvm6.Stack) (τ : List E2)
    (γh γ2 γ ρ : E2) {rx : List E2} (hrx : rx.length = xVars2) :
    tCubeSumF (yVars + 1) (wireGH Q lay zz s τ γh γ2 γ ρ rx) [] = wBatchE γ (vals3Q2 Q lay zz rx) +
      ρ * ∑ j ∈ range (2 ^ Lvm6.PhBTab.hotW), hotAcc s τ (bitsF j Lvm6.PhBTab.hotW) *
        mGamma s γh γ2 (bitsF j Lvm6.PhBTab.hotW) := by
  have h1 := wire_nil_ES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 zz)) γ (yVars + 1) (entsQ2_fit Q lay hlay) hrx
  rw [vals3ES_Q2 Q lay hlay zz rx hrx] at h1
  rw [← h1, ← hot_nil s τ γh γ2 ρ, tCubeSumF_nil, tCubeSumF_nil, tCubeSumF_nil, ← sum_add_distrib]
  rfl

/-- The `(γ, ρ)` group's polynomial `d₀ + γ·d₁ + γ²·d₂ + ρ·c`: nonzero unless all four coefficients are `0`. -/
theorem wire_gamma_poly (d0 d1 d2 c : E2) (h : ¬ (d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ c = 0)) :
    ∃ P : MvPolynomial (Fin (1 + 1)) E2, P ≠ 0 ∧ P.totalDegree ≤ 2 ∧
      ∀ y, MvPolynomial.eval y P = d0 + y 0 * d1 + y 0 ^ 2 * d2 + y 1 * c := by
  have hev : ∀ y : Fin (1 + 1) → E2, MvPolynomial.eval y (MvPolynomial.C d0 +
      MvPolynomial.X 0 * MvPolynomial.C d1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.C d2 +
      MvPolynomial.X 1 * MvPolynomial.C c) = d0 + y 0 * d1 + y 0 ^ 2 * d2 + y 1 * c := fun y ↦ by simp
  refine ⟨_, fun h0 ↦ h ?_, ?_, hev⟩
  · have e : ∀ y : Fin (1 + 1) → E2, d0 + y 0 * d1 + y 0 ^ 2 * d2 + y 1 * c = 0 := fun y ↦ by
      rw [← hev, h0, map_zero]
    obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_one
    have e00 := e ![0, 0]
    have e01 := e ![0, 1]
    have e10 := e ![1, 0]
    have ea := e ![a, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_pow two_ne_zero, one_mul,
      one_pow, add_zero] at e00 e01 e10 ea
    have h2 : a * (1 - a) * d2 = 0 := by linear_combination a * e10 - ea - (a - 1) * e00
    have hd2 : d2 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (mul_ne_zero ha0 (sub_ne_zero.mpr (Ne.symm ha1)))
      · exact h
    exact ⟨e00, by linear_combination e10 - e00 - hd2, hd2, by linear_combination e01 - e00⟩
  · have hm : ∀ (i : Fin (1 + 1)) (n : ℕ) (a : E2), n ≤ 2 →
        (MvPolynomial.X i ^ n * MvPolynomial.C a : MvPolynomial (Fin (1 + 1)) E2).totalDegree ≤ 2 :=
      fun i n a hn ↦ (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_C, add_zero]; exact hn)
    have h1 := hm 0 1 d1 (by norm_num)
    have h2 := hm 0 2 d2 le_rfl
    have h3 := hm 1 1 c (by norm_num)
    rw [pow_one] at h1 h3
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h1)) h2)) h3)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

section PhaseH

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → ℕ → FK) (st : β → Lvm6.Stack) (R : β → Prop)

/-- **The end claim of the wiring with the hot term** for a candidate: the end value `e` is the summand
`wireGES + hotTerm` at `(r_x, r_y)`, for the lookup's link draws `(τ, γ_h, γ₂)` and the wiring's `(γ, ρ)`. -/
def WireEndQ2H (τ : List E2) (γh γ2 γ ρ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGH Q lay (zq q) (st q) τ γh γ2 γ ρ rx ry

/-- **The wiring sumcheck over `Q2` with the hot term**: from doom of "the three values are true at `r_x`, the
lookup's frame holds at `[]` and its read-sum deficit is `0`" (with `S` the candidate's read sum under `R`) to doom
of "the end value is the summand at `(r_x, r_y)` and the frame holds at `r_y`"; lead `0`; groups `(γ, ρ)`
(`errG gGamma 2`) and the rounds (`errG gWire 2`, the frame's escape `rmB_step` at degree `2`). -/
noncomputable def wireSumSpecQ2H (hst : Stable C) (hfin : ∀ h, (C h).Finite) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hlay : lay.Ok Q) (τ : List E2) (γh γ2 S : E2)
    (hS : ∀ q, R q → S = ∑ u ∈ range (2 ^ Lvm6.PhBTab.hotM), eqAtF τ u * rowGamma (st q) γh γ2 u)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hε : εmax < 1)
    (hT : T ≤ εmax) (rx v : List E2) :
    Spec (wireSumQ2H v S)
      (fun h ↦ rx.length = xVars2 ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q lay (zq q) rx ∧
        RmB (st q) τ [] ∧ readSumDef (st q) τ γh γ2 = 0 ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4 ∧
        Doomed C (fun q ↦ WireEndQ2H Q lay zq st τ γh γ2 w.1.1 w.1.2 rx w.2.1.1 w.2.1.2 q ∧
          RmB (st q) τ w.2.1.1 ∧ R q) h)
      εmax 0 T := by
  exact if hz : rx.length = xVars2 ∧ v.length = 3 then by
    unfold wireSumQ2H
    refine ((Lvm6.Mb.e2SampleNSpecPoly (n := 1) (d := 2) (T := 0) hst hfin hcard (by norm_num) _
      (fun gr q ↦ wBatchE (gr.getD 0 0) v + gr.getD 1 0 * S =
        tCubeSumF (yVars + 1) (wireGH Q lay (zq q) (st q) τ γh γ2 (gr.getD 0 0) (gr.getD 1 0) rx) [] ∧
          RmB (st q) τ [] ∧ R q) (fun q hq ↦ ?_) hγ hε).mono (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl).bind' fun gr ↦ ?_
    · by_cases hR : RmB (st q) τ [] ∧ R q
      · have hv3 : v = [v.getD 0 0, v.getD 1 0, v.getD 2 0] := by
          match v, hz.2 with
          | [_, _, _], _ => rfl
        obtain ⟨P, hP, hd, hev⟩ := wire_gamma_poly (v.getD 0 0 + (vals3Q2 Q lay (zq q) rx).getD 0 0)
          (v.getD 1 0 + (vals3Q2 Q lay (zq q) rx).getD 1 0) (v.getD 2 0 + (vals3Q2 Q lay (zq q) rx).getD 2 0)
          (readSumDef (st q) τ γh γ2) fun ⟨h0, h1, h2, hc⟩ ↦ hq ⟨by
            rw [hv3, CharTwo.add_eq_zero.mp h0, CharTwo.add_eq_zero.mp h1, CharTwo.add_eq_zero.mp h2]; rfl,
            hR.1, hc, hR.2⟩
        refine ⟨P, hP, hd, fun y hy ↦ ?_⟩
        have e0 : (List.ofFn y).getD 0 0 = y 0 := getD_ofFn y 0
        have e1 : (List.ofFn y).getD 1 0 = y 1 := getD_ofFn y 1
        have hy1 := hy.1
        rw [e0, e1, wire_nil_H Q lay hlay _ _ _ _ _ _ _ hz.1, hS q hR.2] at hy1
        rw [hev, readSumDef]
        have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
        simp only [wBatchE] at hy1
        linear_combination hy1 + ((vals3Q2 Q lay (zq q) rx).getD 0 0 + y 0 * (vals3Q2 Q lay (zq q) rx).getD 1 0 +
          y 0 ^ 2 * (vals3Q2 Q lay (zq q) rx).getD 2 0 + y 1 * ∑ j ∈ range (2 ^ Lvm6.PhBTab.hotW),
            hotAcc (st q) τ (bitsF j Lvm6.PhBTab.hotW) * mGamma (st q) γh γ2 (bitsF j Lvm6.PhBTab.hotW)) * h2
      · exact ⟨1, one_ne_zero, by simp, fun y hy ↦ absurd hy.2 hR⟩
    refine ((sumcheckGSpecML (T := 0) hst hcard (fun q acc ↦ RmB (st q) τ acc ∧ R q) (fun q acc hacc hn ↦ ?_)
      (Fm := fun q acc ↦ tCubeSumF (yVars + 1) (wireGH Q lay (zq q) (st q) τ γh γ2 (gr.getD 0 0) (gr.getD 1 0) rx)
        acc)
      (tCubeSumF_plainFamily (yVars + 1) 2 _ fun q pre post ↦ polyLEF_wireGH Q lay _ _ τ γh γ2 _ _ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw (yVars + 1) [] _ (by simp)).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rf ↦ ?_
    · by_cases hR : R q
      · obtain ⟨P, hP, hd, hz⟩ := rmB_step (st q) τ acc hacc fun h ↦ hn ⟨h, hR⟩
        exact ⟨P, hP, hd, fun x hx ↦ hz x hx.1⟩
      · exact ⟨1, one_ne_zero, by simp, fun x hx ↦ absurd hx.2 hR⟩
    let E : β → Prop := fun q ↦ rf.2 = tCubeSumF (yVars + 1)
      (wireGH Q lay (zq q) (st q) τ γh γ2 (gr.getD 0 0) (gr.getD 1 0) rx) ([] ++ rf.1) ∧
        RmB (st q) τ ([] ++ rf.1) ∧ R q
    by_cases hry : rf.1.length = yVars + 1
    · refine ((e2ReadsSpec hst E zero_le 3).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vs ↦ ?_
      by_cases hvs : vs.length = 4
      · refine ((e2ReadsSpec hst E zero_le 3).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rv ↦ ?_
        by_cases hrv : rv.length = 4
        · refine ((e2ReadsSpec hst E hT 0).mono
            (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun m ↦ ?_
          refine (Spec.ret (Post := fun (w : WireOutH) h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧
            w.2.2.2.1.length = 4 ∧ Doomed C (fun q ↦ WireEndQ2H Q lay zq st τ γh γ2 w.1.1 w.1.2 rx w.2.1.1 w.2.1.2 q ∧
              RmB (st q) τ w.2.1.1 ∧ R q) h) _).mono ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          intro h hp
          refine ⟨hry, hvs, hrv, Doomed.mono hp.2 fun q ⟨hE, hF, hR⟩ ↦ ⟨?_, hF, hR⟩⟩
          rw [List.nil_append, tCubeSumF_full _ _ hry]
          exact hE
        · exact Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
      · exact Spec.dead.mono (fun _ hp ↦ hvs hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
    · exact Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end PhaseH

end Lvm6.PhB
