-- Shape B wiring over `Q_two = Q0 ⊕ Q1` (`M = 21` `K`-words / `M_32 = 22` `GF(2^32)`-words, `W = h31` `E(13)`).
import Lvm6PhBTyZero
import Lvm6Q2Factor

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire wBatchE wGE wBatchE_eq wGE_eq kE inOE colE colE_sum mleXE mleYE
  sum_slot_collapseE sum_k_collapseE sum_pos_collapseE sum_sel_filterE polyLEF_listSumE polyLEF_mleYE gamma_escapeE
  entsE entsE_fit selBitsE)
open Lvm6.Q2 (entsTwo copyB)
open Finset
open scoped ENNReal

/-- Number of `W = h31` scalar claims in `wireSumQ2` (`1` merged scalar `wEval`, replacing `E(13)`). -/
abbrev nWPlanes : ℕ := 1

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

/-! ## At `Q_two = Q0 ⊕ Q1` -/

/-- **The combined word function**: word `y'` of copy `y' / 2^21`. -/
def z2 (zz : ℕ → ℕ → FK) (y : ℕ) : FK := zz (y / 2 ^ yVars) (y % 2 ^ yVars)

theorem entsTwo_fit (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) :
    ∀ e ∈ entsTwo (entsE Q0 lay0) (entsE Q1 lay1), e.o < 4 ∧ e.x < 2 ^ xVars2 ∧ e.y < 2 ^ (yVars + 1) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · have := entsE_fit Q0 lay0 h0 e he
    refine ⟨this.1, ?_, ?_⟩
    · have := this.2.1; rw [xVars2, pow_succ]; omega
    · have := this.2.2; rw [pow_succ]; omega
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have := entsE_fit Q1 lay1 h1 e₀ he₀
    refine ⟨this.1, ?_, ?_⟩
    · have hx := this.2.1
      show e₀.x + 2 ^ xVars < 2 ^ (xVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hx _) (by rw [← mul_two, ← pow_succ])
    · have hy := this.2.2
      show e₀.y + 2 ^ yVars < 2 ^ (yVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hy _) (by rw [← mul_two, ← pow_succ])

/-- **The entry-sum values at `Q_two` are the zerocheck's** (`vals3Q2`). -/
theorem valsES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx : List E2) (hrx : rx.length = xVars2) :
    valsES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) (Ty.zwE (z2 zz)) rx k = mleXE rx (colQ2 Q0 lay0 Q1 lay1 zz k) := by
  have hfit0 := entsE_fit Q0 lay0 h0
  have hfit1 := entsE_fit Q1 lay1 h1
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  have hpx : 0 < 2 ^ xVars := Nat.two_pow_pos _
  have hR : mleXE rx (colQ2 Q0 lay0 Q1 lay1 zz k) =
      (∑ x ∈ range (2 ^ xVars), eqAtF rx x * colE Q0 lay0 (zz 0) k x) +
        ∑ x ∈ range (2 ^ xVars), eqAtF rx (x + 2 ^ xVars) * colE Q1 lay1 (zz 1) k x := by
    rw [mleXE, hrx, xVars2, pow_succ, mul_two, Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx']; rfl
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, add_comm (2 ^ xVars) x, Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx', zero_add,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx']; rfl
  have hcol0 : ∀ w : ℕ → E2, ∑ x ∈ range (2 ^ xVars), w x * colE Q0 lay0 (zz 0) k x =
      ((entsE Q0 lay0).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz 0) e.y) else 0).sum := fun w ↦ by
    rw [← sum_slot_collapseE (entsE Q0 lay0) (2 ^ xVars) (fun e he ↦ (hfit0 e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q0 lay0 (zz 0) hk x]; rfl
  have hcol1 : ∀ w : ℕ → E2, ∑ x ∈ range (2 ^ xVars), w x * colE Q1 lay1 (zz 1) k x =
      ((entsE Q1 lay1).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz 1) e.y) else 0).sum := fun w ↦ by
    rw [← sum_slot_collapseE (entsE Q1 lay1) (2 ^ xVars) (fun e he ↦ (hfit1 e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q1 lay1 (zz 1) hk x]; rfl
  rw [hR, hcol0 (fun x ↦ eqAtF rx x), hcol1 (fun x ↦ eqAtF rx (x + 2 ^ xVars))]
  unfold valsES entsTwo
  rw [List.map_append, List.sum_append, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit0 e he).2.2
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit1 e he).2.2
    simp only [Function.comp_apply, copyB, cE, Ty.zwE, z2]
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hy, zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    rfl

theorem vals3ES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (rx : List E2)
    (hrx : rx.length = xVars2) :
    vals3ES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) (Ty.zwE (z2 zz)) rx = vals3Q2 Q0 lay0 Q1 lay1 zz rx := by
  simp only [vals3ES, vals3Q2, valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 0 < 3) rx hrx,
    valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 1 < 3) rx hrx,
    valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 2 < 3) rx hrx]

/-! ## Folded 21-round wiring over `Q0 ⊕ Q1` (eliminates the 22nd copy-bit round `t_y`) -/

/-- **Folded 21-variable wiring summand**:
`eq([t_x], 0) · wireGES(Q0, rx, pt) + eq([t_x], 1) · wireGES(Q1, rx, pt)` on `pt ∈ E2^21`. -/
def wireGTwo21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 pt : List E2) : E2 :=
  eqAtF [rx2.getD xVars 0] 0 * wireGES (entsE Q0 lay0) xVars (Ty.zwE (zz 0)) γ (rx2.take xVars) pt +
  eqAtF [rx2.getD xVars 0] 1 * wireGES (entsE Q1 lay1) xVars (Ty.zwE (zz 1)) γ (rx2.take xVars) pt

theorem polyLEF_wireGTwo21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2 (pre ++ x :: post) :=
  PolyLEF.add
    (PolyLEF.const_mul (polyLEF_wireGES _ _ _ _ _ pre post) _)
    (PolyLEF.const_mul (polyLEF_wireGES _ _ _ _ _ pre post) _)

theorem valsES_split21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx2 : List E2) (hrx : rx2.length = xVars2) :
    mleXE rx2 (colQ2 Q0 lay0 Q1 lay1 zz k) =
      eqAtF [rx2.getD xVars 0] 0 * valsES (entsE Q0 lay0) (Ty.zwE (zz 0)) (rx2.take xVars) k +
      eqAtF [rx2.getD xVars 0] 1 * valsES (entsE Q1 lay1) (Ty.zwE (zz 1)) (rx2.take xVars) k := by
  have hfit0 := entsE_fit Q0 lay0 h0
  have hfit1 := entsE_fit Q1 lay1 h1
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
  have hR : mleXE rx2 (colQ2 Q0 lay0 Q1 lay1 zz k) =
      eqAtF [rx2.getD xVars 0] 0 * (∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * colE Q0 lay0 (zz 0) k x) +
      eqAtF [rx2.getD xVars 0] 1 * (∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * colE Q1 lay1 (zz 1) k x) := by
    rw [mleXE, hrx, xVars2, pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx', heq0 x hx']
      simp only [qAt, layAt, ↓reduceIte]; ring
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, add_comm (2 ^ xVars) x, Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx', zero_add,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx', heq1 x hx']
      simp only [qAt, layAt, one_ne_zero, ↓reduceIte]; ring
  have hcol0 : ∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * colE Q0 lay0 (zz 0) k x =
      valsES (entsE Q0 lay0) (Ty.zwE (zz 0)) (rx2.take xVars) k := by
    rw [valsES, ← sum_slot_collapseE (entsE Q0 lay0) (2 ^ xVars) (fun e he ↦ (hfit0 e he).2.1) (fun e ↦ inOE k e.o)
      (fun x ↦ eqAtF (rx2.take xVars) x)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q0 lay0 (zz 0) hk x]; rfl
  have hcol1 : ∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * colE Q1 lay1 (zz 1) k x =
      valsES (entsE Q1 lay1) (Ty.zwE (zz 1)) (rx2.take xVars) k := by
    rw [valsES, ← sum_slot_collapseE (entsE Q1 lay1) (2 ^ xVars) (fun e he ↦ (hfit1 e he).2.1) (fun e ↦ inOE k e.o)
      (fun x ↦ eqAtF (rx2.take xVars) x)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q1 lay1 (zz 1) hk x]; rfl
  rw [hR, hcol0, hcol1]

/-- **Start identity of the 21-round folded wiring sumcheck**: the `2^21` cube sum equals `wBatchE γ (vals3Q2 ...)`. -/
theorem wire_nil_Two21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (γ : E2)
    {rx2 : List E2} (hrx : rx2.length = xVars2) :
    tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2) [] =
      wBatchE γ (vals3Q2 Q0 lay0 Q1 lay1 zz rx2) := by
  have htl : (rx2.take xVars).length = xVars := by simp [hrx, xVars2]
  rw [tCubeSumF_nil]
  simp only [wireGTwo21, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← tCubeSumF_nil yVars (wireGES (entsE Q0 lay0) xVars (Ty.zwE (zz 0)) γ (rx2.take xVars)),
      ← tCubeSumF_nil yVars (wireGES (entsE Q1 lay1) xVars (Ty.zwE (zz 1)) γ (rx2.take xVars)),
      wire_nil_ES _ _ _ _ _ (entsE_fit Q0 lay0 h0) htl,
      wire_nil_ES _ _ _ _ _ (entsE_fit Q1 lay1 h1) htl]
  simp only [wBatchE_eq, vals3Q2, vals3ES, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 0 < 3) rx2 hrx,
      valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 1 < 3) rx2 hrx,
      valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 2 < 3) rx2 hrx]
  simp only [List.getD_eq_getElem?_getD]
  ring

/-! ## The 21-round wiring sumcheck over `Q0 ⊕ Q1` -/

/-- **The folded 21-round wiring over `Q0 ⊕ Q1` without its final check**: `γ`, 21 plain rounds,
and `E(1)` merged `W = h31` scalar claim `wEval`. Returns `(γ, (r_y, end value), wEval)`. -/
def wireSumQ2 (v : List E2) : VerifierProgram (E2 × (List E2 × E2) × E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Read >>= fun wEval ↦ pure (γ, rf, wEval)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- The end claim of the 21-round folded wiring sumcheck over `Q0 ⊕ Q1` for a candidate. -/
def WireEndQ2 (γ : E2) (rx2 ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2 ry

/-- **The 21-round folded wiring sumcheck over `Q0 ⊕ Q1`**: from doom of "the three values are true at `r_x ‖ t_x`"
to doom of "the end value is the folded summand at `(r_x ‖ t_x, r_y)`"; lead `0`. -/
noncomputable def wireSumSpecQ2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx2 v : List E2) :
    Spec (wireSumQ2 v)
      (fun h ↦ rx2.length = xVars2 ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars ∧
        Doomed C (fun q ↦ WireEndQ2 Q0 lay0 Q1 lay1 zq w.1 rx2 w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx2.length = xVars2 ∧ v.length = 3 then by
    unfold wireSumQ2
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 ∧ R q)
      (fun γ q ↦ wBatchE γ v =
        tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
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
          Doomed C (fun q ↦ WireEndQ2 Q0 lay0 Q1 lay1 zq w.1 rx2 w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, wEval)).mono
        (fun _ hp ↦ ⟨hry, Doomed.mono hp fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Phase

end Lvm6.PhB
