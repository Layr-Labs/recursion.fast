-- Shape B wiring over `Q2 = Q ⊕ Q` (`M = 22`, zero Hotwire, zero mini-bus, direct `S_flat` region total).
import Lvm6PhBTyZero
import Lvm6Q2Factor

/-!
# The wiring over `Q2` (zero Hotwire)

* Generic in an entry list `es` with `o < 4`, slots `< 2^xv`, words `< 2^n`: `valsES`, `vals3ES`, `matMleES`, `wireMES`,
  `wireGES`; `polyLEF_wireGES`, **`wire_nil_ES`**, **`wireMES_vs`**.
* At `Q2`: `z2 zz` (word `y'` of copy `y' / 2^21`), `entsQ2_fit`, **`vals3ES_Q2`**.
* **`wireSumQ2`**, **`wireSumSpecQ2`**: `γ`, 22 plain rounds, `E(4)` matrix values, `E(1)` region total (Idea 024);
  from doom of "the three values are true at `r_x`" to doom of "the end value is `wireGES` at `(r_x, r_y)`"
  (lead 0, `errG gGamma 2`, `errG gWire 2`).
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

/-- **Combined copy word function at `t_x`**: `eq([t_x], 0) · z_0(y) + eq([t_x], 1) · z_1(y)`. -/
def zComb (zz : ℕ → ℕ → FK) (tx : E2) (y : ℕ) : E2 :=
  eqAtF [tx] 0 * Ty.zwE (zz 0) y + eqAtF [tx] 1 * Ty.zwE (zz 1) y

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → E2) :
    (l.map fun e ↦ f e + g e).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Analytical `t_y := t_x` reduction**: evaluating `valsES` on `Q` with combined words `zComb zz tx` at `rx`
equals evaluating `valsES` on `Q2` with `z2 zz` at `rx ++ [tx]`. -/
theorem valsES_Q2_comb (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx : List E2) (tx : E2) (hrx : rx.length = xVars) :
    valsES (entsE Q lay) (zComb zz tx) rx k = mleXE (rx ++ [tx]) (colQ2 Q lay zz k) := by
  rw [← valsES_Q2 Q lay hlay zz hk (rx ++ [tx]) (by simp [hrx, xVars2])]
  have hfit := entsE_fit Q lay hlay
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  unfold valsES entsQ2
  rw [List.map_append, List.sum_append, List.map_map, ← list_sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
  have hf := hfit e he
  have h0 : eqAtF (rx ++ [tx]) e.x = eqAtF rx e.x * eqAtF [tx] 0 := by
    have h := Lvm6.Q2.eqAtF_split2 rx [tx] (by rw [hrx]; exact hf.2.1) 0
    simpa only [mul_zero, add_zero] using h
  have h1 : eqAtF (rx ++ [tx]) (e.x + 2 ^ xVars) = eqAtF rx e.x * eqAtF [tx] 1 := by
    have h := Lvm6.Q2.eqAtF_split2 rx [tx] (by rw [hrx]; exact hf.2.1) 1
    simpa only [hrx, mul_one] using h
  have hz0 : Ty.zwE (z2 zz) e.y = Ty.zwE (zz 0) e.y := by
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hf.2.2, Nat.mod_eq_of_lt hf.2.2]
  have hz1 : Ty.zwE (z2 zz) (e.y + 2 ^ yVars) = Ty.zwE (zz 1) e.y := by
    simp only [Ty.zwE, z2, Nat.add_div_right _ hp, Nat.div_eq_of_lt hf.2.2, zero_add,
      Nat.add_mod_right, Nat.mod_eq_of_lt hf.2.2]
  simp only [Function.comp_apply, copyB, cE, zComb]
  by_cases ho : inOE k e.o
  · simp only [ho, ↓reduceIte, h0, h1, hz0, hz1]; ring
  · simp only [ho, ↓reduceIte, add_zero]

theorem vals3ES_Q2_comb (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK)
    (rx : List E2) (tx : E2) (hrx : rx.length = xVars) :
    vals3ES (entsE Q lay) (zComb zz tx) rx = vals3Q2 Q lay zz (rx ++ [tx]) := by
  simp only [vals3ES, vals3Q2, valsES_Q2_comb Q lay hlay zz (by norm_num : 0 < 3) rx tx hrx,
    valsES_Q2_comb Q lay hlay zz (by norm_num : 1 < 3) rx tx hrx,
    valsES_Q2_comb Q lay hlay zz (by norm_num : 2 < 3) rx tx hrx]

/-! ## The wiring sumcheck over `Q2` (21 rounds, analytical `t_y := t_x`, no `vs`) -/

/-- **The wiring over `Q2` without its final check**: `γ`, 21 plain rounds (`t_y := t_x` analytically),
and the `W = h42` planes' claimed contribution `v_W` to the wiring equation (`E(1)`; `rf6`: the 16 plane values are
not sent, `v_W` is a bit-linear claim of the Frobenius switch). Returns `(γ, (r_y, end value), v_W)`. -/
def wireSumQ2 (v : List E2) : VerifierProgram (E2 × (List E2 × E2) × E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Read >>= fun vW ↦ pure (γ, rf, vW)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q : Program) (lay : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- The end claim of the 21-round wiring sumcheck over `Q2` for a candidate (`t_y := t_x`). -/
def WireEndQ2 (γ : E2) (rx : List E2) (tx : E2) (ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGES (entsE Q lay) xVars (zComb (zq q) tx) γ rx ry

/-- **The 21-round wiring sumcheck over `Q2`**: from doom of "the three values are true at `r_x ‖ t_x`"
to doom of "the end value is `wireGES` at `(r_x, t_x, r_y)`"; lead `0`; groups `γ` (`errG gGamma 2`)
and the 21 rounds (`errG gWire 2`). -/
noncomputable def wireSumSpecQ2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (hlay : lay.Ok Q)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx : List E2) (tx : E2) (v : List E2) :
    Spec (wireSumQ2 v)
      (fun h ↦ rx.length = xVars ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q lay (zq q) (rx ++ [tx]) ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars ∧
        Doomed C (fun q ↦ WireEndQ2 Q lay zq w.1 rx tx w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx.length = xVars ∧ v.length = 3 then by
    unfold wireSumQ2
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3Q2 Q lay (zq q) (rx ++ [tx]) ∧ R q)
      (fun γ q ↦ wBatchE γ v =
        tCubeSumF yVars (wireGES (entsE Q lay) xVars (zComb (zq q) tx) γ rx) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3Q2 Q lay (zq q) (rx ++ [tx]) := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
          rw [h.2.1, wire_nil_ES _ _ _ _ _ (entsE_fit Q lay hlay) hz.1, vals3ES_Q2_comb Q lay hlay _ rx tx hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF yVars (wireGES (entsE Q lay) xVars (zComb (zq q) tx) γ rx) acc)
      (tCubeSumF_plainFamily yVars 2 _ fun q pre post ↦ polyLEF_wireGES _ _ _ γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw yVars [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars then
      ((e2ReadSpec hst (fun q ↦ rf.2 = tCubeSumF yVars
          (wireGES (entsE Q lay) xVars (zComb (zq q) tx) γ rx) ([] ++ rf.1) ∧ R q) hT).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vW ↦
      (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars ∧
          Doomed C (fun q ↦ WireEndQ2 Q lay zq w.1 rx tx w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, vW)).mono
        (fun _ hp ↦ ⟨hry, Doomed.mono hp fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Phase

end Lvm6.PhB
