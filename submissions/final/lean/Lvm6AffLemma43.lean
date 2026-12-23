import Lvm6AffReducedFactor
import Lvm6AffFactor
import Lvm6AffIncid
import Lvm6AffFold
import Lvm6AffPacking
import Lvm6AffParams
import Lvm6AffInterpolation
import Mathlib.RingTheory.Polynomial.UniqueFactorization

section
-- Lvm6AffExcluded
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerExcluded.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerExcluded

  [CWYZ26], Lemma 4.3, the excluded pairs of one factor: at most `h (h - 1)` lines carry a
  common root of `R` and `∂_Z R`. Candidate for ArkLib.
-/



/-!
# The excluded pairs of one factor

`card_excludedLines_le`: for an irreducible `R ∈ L[X, Y, Z]` with `∂_Z R ≠ 0` and `h = yzDeg R`,
at most `h (h - 1)` pairs `(α, β) ∈ F²` have `e`-th roots `α'`, `β'` and a root `P(X^e)` of
`R(X, α' + β' X, Z)` at which `∂_Z R(X, α' + β' X, Z)` also vanishes. The resultant
`Res_Z(R, ∂_Z R) ∈ L[X][Y]` is nonzero, vanishes at `Y = α' + β' X` for each such pair, and has
`Y`-degree at most `(2b - 1) h - b² ≤ h (h - 1)`, `b = deg_Z R ≤ h`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {L : Type*} [Field L]

/-- The `Z`-coefficients of the nested form sit below the `(Y, Z)`-degree. -/
theorem add_natDegree_coeff_le (R : MvPolynomial (Fin 3) L) (i : ℕ)
    (hi : (trivEquiv L R).coeff i ≠ 0) :
    i + ((trivEquiv L R).coeff i).natDegree ≤ yzDeg R := by
  set j := ((trivEquiv L R).coeff i).natDegree
  obtain ⟨k, hk⟩ : ∃ k, (((trivEquiv L R).coeff i).coeff j).coeff k ≠ 0 := by
    by_contra h; push Not at h
    exact (leadingCoeff_ne_zero.mpr hi) (Polynomial.ext h)
  have hmem : tri k j i ∈ R.support := by
    rw [MvPolynomial.mem_support_iff, ← coeff_trivEquiv]; simpa using hk
  have := le_yzDeg hmem
  simp only [tri_one, tri_two] at this
  omega

open Classical in
/-- **The excluded pairs of one factor** ([CWYZ26, Lemma 4.3]). -/
theorem card_excludedLines_le {F : Type*} [Field F] [Fintype F] [Algebra F L]
    (R : MvPolynomial (Fin 3) L) (hR : Irreducible R) (hd : MvPolynomial.pderiv 2 R ≠ 0)
    (e : ℕ) :
    (univ.filter fun ab : F × F ↦ ∃ (P : L[X]) (α' β' : L),
      α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)]
        (MvPolynomial.pderiv 2 R) = 0).card ≤ yzDeg R * (yzDeg R - 1) := by
  classical
  set Rt := trivEquiv L R with hRt
  set b := Rt.natDegree
  set h := yzDeg R
  have hirr : Irreducible Rt := (MulEquiv.irreducible_iff (trivEquiv L).toMulEquiv).mpr hR
  have hder : derivative Rt ≠ 0 := by
    rw [hRt, ← trivEquiv_pderiv]
    exact (map_ne_zero_iff _ (trivEquiv L).injective).mpr hd
  have hb : b ≠ 0 := fun h0 ↦ hder (derivative_of_natDegree_zero h0)
  have hRt0 : Rt ≠ 0 := fun h0 ↦ hder (by rw [h0, derivative_zero])
  have hbh : b ≤ h := by
    have := add_natDegree_coeff_le R b (leadingCoeff_ne_zero.mpr hRt0)
    omega
  have htri : ∀ i ≤ b, i + (Rt.coeff i).natDegree ≤ h := by
    intro i hi
    by_cases hc : Rt.coeff i = 0
    · rw [hc, natDegree_zero]; omega
    · exact add_natDegree_coeff_le R i hc
  set Res := resultant Rt (derivative Rt) b (b - 1)
  have hRes : Res ≠ 0 := resultant_derivative_ne_zero_of_irreducible Rt hirr hder
  have hResdeg : Res.natDegree ≤ h * (h - 1) := by
    refine (natDegree_resultant_derivative_padded_le_of_coeff_add_le Rt b h htri).trans ?_
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    rw [Nat.sub_le_iff_le_add]
    zify [(by omega : 1 ≤ 2 * b), (by omega : 1 ≤ h)]
    linear_combination sq_nonneg ((h : ℤ) - b)
  -- Each excluded pair puts its line among the roots of `Res`.
  set S := univ.filter fun ab : F × F ↦ ∃ (P : L[X]) (α' β' : L),
    α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] (MvPolynomial.pderiv 2 R) = 0
  have hex : ∀ ab ∈ S, ∃ (P : L[X]) (α' β' : L),
      α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)]
        (MvPolynomial.pderiv 2 R) = 0 := fun ab hab ↦ (mem_filter.mp hab).2
  choose! P α' β' hα hβ h1 h2 using hex
  let line : F × F → L[X] := fun ab ↦ C (α' ab) + C (β' ab) * X
  have hroot : ∀ ab ∈ S, line ab ∈ Res.roots.toFinset := by
    intro ab hab
    rw [Multiset.mem_toFinset, mem_roots hRes, IsRoot.def, ← coe_evalRingHom]
    refine map_resultant_eq_zero_of_common_root (evalRingHom (line ab)) Rt (derivative Rt)
      le_rfl (natDegree_derivative_le Rt) (Or.inl hb) ((P ab).comp (X ^ e)) ?_ ?_
    · rw [← trivEval_X_eq, hRt, trivEval_trivEquiv]; exact h1 ab hab
    · rw [← trivEval_X_eq, hRt, ← trivEquiv_pderiv, trivEval_trivEquiv]; exact h2 ab hab
  have hinj : Set.InjOn line S := by
    intro ab hab ab' hab' heq
    have c0 := congrArg (AddMonoidAlgebra.coeff · 0) heq
    have c1 := congrArg (AddMonoidAlgebra.coeff · 1) heq
    simp only [line, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one,
      mul_zero, add_zero, mul_one, coeff_C, one_ne_zero, ↓reduceIte, zero_add] at c0 c1
    refine Prod.ext ((algebraMap F L).injective ?_) ((algebraMap F L).injective ?_)
    · rw [← hα ab hab, ← hα ab' hab', c0]
    · rw [← hβ ab hab, ← hβ ab' hab', c1]
  calc S.card ≤ Res.roots.toFinset.card := card_le_card_of_injOn line hroot hinj
    _ ≤ Res.roots.card := Multiset.toFinset_card_le _
    _ ≤ Res.natDegree := card_roots' Res
    _ ≤ h * (h - 1) := hResdeg

end

end LeanVM.Protocol.Whir.AffineCombiner

end

section
-- Lvm6AffReduction
section
-- Lvm6AffFactorCount
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFactorCount.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; imports `Lvm6AffIncid`; new section `Surface` (`chartA_zero_eq_aeval`,
-- `chartA_zero_one_eq_pderiv`, `chartA_zero_zero_support`); in the proof of `card_factorPairs_le` (statement
-- unchanged) the incidence step uses `Incid.card_le_of_cuts_of_rigid`, with two-point rigidity from
-- `persistent_of_two_points`, instead of ArkLib's `MvPolynomial.card_le_of_agreement_off_excluded_of_hypersurface`
-- and `finite_principalOpen_iff_natDegree_affineHilbertPolynomial_eq_zero`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerFactorCount

  The count of non-persistent pairs on one factor of the interpolant, `[CWYZ26]`,
  Claims 4.8 and 4.9: at most `4 d² e² h³ (n / (A - B))²`. Candidate for ArkLib.
-/



/-!
# Counting the non-persistent pairs of one factor

See `AffineCombinerFactor` for the setting. This file adds:

* `aeval_chartCut_chartPoint`: at the chart point of a counted triple, the cut at `x` is
  `S^(2ed-1) (P(x) - f(x) - (α + β x) g(x))`, so it vanishes exactly at the agreement points.
* `persistent_of_two_points`: if two distinct points off the separant satisfy the same
  `B + 1` cuts, and one of them is the chart point of a counted triple, that triple is
  persistent. The second point gives a nonzero solution over `k` of the linear system of the
  `B + 1` agreement equations in `(a, b, P̂)`, hence one over `L`, whose difference
  `H(x) = (Δa + Δb x) g(x)` is the persistence certificate.
* `card_factorPairs_le`: the count.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial Polynomial.UniversalHenselNumerator

section

section Persist

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*}
  (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
  {k : Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k] [IsScalarTower L (RatFunc L) k]

/-! ## The cuts at a counted triple -/

/-- **Cuts at a counted triple**: `cut_x(y) = S(y)^(2ed-1) (P(x) - f(x) - (α + β x) g(x))`. -/
theorem aeval_chartCut_chartPoint {p κ : ℕ} [Fact p.Prime] [CharP k p] (he : e = p ^ κ)
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hh : 1 ≤ h) {α β : F} {α' β' : L} {P : L[X]}
    (hP : P.natDegree ≤ d) (hα : α' ^ e = algebraMap F L α) (hβ : β' ^ e = algebraMap F L β)
    (hroot : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0)
    (hs : MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ≠ 0) (x : ι) :
    MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartCut dom f g R e d h x) =
      MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ^ (2 * e * d - 1) *
        algebraMap L k (P.eval (pt dom x) - f x - (linL α β).eval (pt dom x) * g x) := by
  have he1 : 1 ≤ e := by
    rw [he]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [aeval_chartCut dom f g R e d h _ hs he1, hatP_eq R e d h he hR hh hP hroot hs]
  congr 1
  have ha : (chartPoint (k := k) e α' β' P 0 - chartPoint (k := k) e α' β' P 1 *
      algebraMap (RatFunc L) k RatFunc.X) ^ e = algebraMap L k (algebraMap F L α) := by
    have h0 : chartPoint (k := k) e α' β' P 0 - chartPoint (k := k) e α' β' P 1 *
        algebraMap (RatFunc L) k RatFunc.X = algebraMap L k α' := by simp only [chartPoint,
            eval_map_algebraMap, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            add_sub_cancel_right]
    rw [h0, ← map_pow, hα]
  have hb : chartPoint (k := k) e α' β' P 1 ^ e = algebraMap L k (algebraMap F L β) := by
    rw [show chartPoint (k := k) e α' β' P 1 = algebraMap L k β' by simp only [chartPoint,
        eval_map_algebraMap, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero], ← map_pow,
      hβ]
  rw [ha, hb]
  simp only [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, eval_linL, map_sub,
      map_mul, map_add, Polynomial.eval_map_algebraMap]

/-! ## Persistence on rich components -/

omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
/-- `P̂_z` has degree at most `d`. -/
theorem natDegree_hatP_le (z : Fin 3 → k) : (hatP R e d h z).natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  rw [natDegree_X_sub_C, mul_one]
  exact (mem_Icc.mp hj).2

omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
/-- `P̂_z(T₀^e) = z₂`. -/
theorem eval_hatP_center (z : Fin 3 → k) :
    (hatP R e d h z).eval (algebraMap (RatFunc L) k RatFunc.X ^ e) = z 2 := by
  rw [hatP, eval_add, eval_C, eval_finsetSum, add_eq_left]
  refine sum_eq_zero fun j hj ↦ ?_
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self]
  rw [zero_pow (by have := (mem_Icc.mp hj).1; omega), mul_zero]

/-- **Persistence from a second point**: if two distinct points off the separant satisfy the same
`B + 1` cuts, and one is the chart point of a counted triple, that triple is persistent
([CWYZ26, Claim 4.8], case `c > B`). -/
theorem persistent_of_two_points [Fintype ι] [DecidableEq ι] {p κ : ℕ} [Fact p.Prime] [CharP k p]
    (he : e = p ^ κ) (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hh : 1 ≤ h) {B : ℕ} (hdB : d + 1 < B)
    {α β : F} {α' β' : L} {P : L[X]} (hP : P.natDegree ≤ d)
    (hα : α' ^ e = algebraMap F L α) (hβ : β' ^ e = algebraMap F L β)
    (hroot : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0)
    (hs0 : MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ≠ 0)
    (z₁ : Fin 3 → k) (hs1 : MvPolynomial.aeval z₁ (chartA R 0 1) ≠ 0)
    (hne : z₁ ≠ chartPoint (k := k) e α' β' P) (Cs : Finset ι) (hC : B + 1 ≤ Cs.card)
    (hcut0 : ∀ x ∈ Cs, MvPolynomial.aeval (chartPoint (k := k) e α' β' P)
      (chartCut dom f g R e d h x) = 0)
    (hcut1 : ∀ x ∈ Cs, MvPolynomial.aeval z₁ (chartCut dom f g R e d h x) = 0) :
    IsPersistent dom f g d B α β P := by
  classical
  set z₀ := chartPoint (k := k) e α' β' P with hz₀
  set T := algebraMap (RatFunc L) k RatFunc.X
  have he1 : 1 ≤ e := by rw [he]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  -- The agreement equations of `Φ(z) = ((z₀ - z₁ T)^e, z₁^e, P̂_z)` on `Cs`.
  have hΦ : ∀ z : Fin 3 → k, MvPolynomial.aeval z (chartA R 0 1) ≠ 0 →
      (∀ x ∈ Cs, MvPolynomial.aeval z (chartCut dom f g R e d h x) = 0) →
      ∀ x ∈ Cs, (hatP R e d h z).eval (algebraMap L k (pt dom x)) =
        algebraMap L k (f x) + ((z 0 - z 1 * T) ^ e + z 1 ^ e * algebraMap L k (pt dom x)) *
          algebraMap L k (g x) := by
    intro z hz hcut x hx
    have := hcut x hx
    rw [aeval_chartCut dom f g R e d h z hz he1] at this
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hz)
    linear_combination this
  have h0 := hΦ z₀ hs0 hcut0
  have h1 := hΦ z₁ hs1 hcut1
  -- The triple agrees on `Cs`.
  have hagree : Cs ⊆ agreeL dom f g P α β := by
    intro x hx
    have := hcut0 x hx
    rw [aeval_chartCut_chartPoint dom f g R e d h he hR hh hP hα hβ hroot hs0] at this
    have := (map_eq_zero_iff _ (algebraMap L k).injective).mp
      ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs0))
    rw [mem_agreeL]
    linear_combination this
  -- `Φ(z₁) ≠ Φ(z₀)`.
  have hfrob : ∀ u v : k, u ^ e = v ^ e → u = v := by
    intro u v huv
    have : (u - v) ^ e = 0 := by rw [he, sub_pow_char_pow, ← he, huv, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp this)
  set Δa := (z₁ 0 - z₁ 1 * T) ^ e - (z₀ 0 - z₀ 1 * T) ^ e
  set Δb := z₁ 1 ^ e - z₀ 1 ^ e
  set ΔP := hatP R e d h z₁ - hatP R e d h z₀
  have hΔ : ¬ (Δa = 0 ∧ Δb = 0 ∧ ΔP = 0) := by
    rintro ⟨ha, hb, hP'⟩
    apply hne
    have e1 : z₁ 1 = z₀ 1 := hfrob _ _ (sub_eq_zero.mp hb)
    have e0 : z₁ 0 = z₀ 0 := by
      have := hfrob _ _ (sub_eq_zero.mp ha)
      rw [e1] at this
      exact sub_left_injective this
    have e2 : z₁ 2 = z₀ 2 := by
      rw [← eval_hatP_center R e d h z₁, ← eval_hatP_center R e d h z₀, sub_eq_zero.mp hP']
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hΔdeg : ΔP.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_hatP_le R e d h _) (natDegree_hatP_le R e d h _))
  have hΔeq : ∀ x ∈ Cs, ΔP.eval (algebraMap L k (pt dom x)) =
      (Δa + Δb * algebraMap L k (pt dom x)) * algebraMap L k (g x) := by
    intro x hx
    simp only [ΔP, eval_sub, h0 x hx, h1 x hx, Δa, Δb]
    ring
  -- The linear system over `L`, with a nonzero solution over `k`.
  let M : Matrix Cs (Fin 2 ⊕ Fin (d + 1)) L := Matrix.of fun x ↦
    Sum.elim ![-g x, -(g x * pt dom x)] fun i ↦ pt dom x ^ (i : ℕ)
  let v : Fin 2 ⊕ Fin (d + 1) → k := Sum.elim ![Δa, Δb] fun i ↦ ΔP.coeff i
  have hevalΔ : ∀ y : k, ΔP.eval y = ∑ i : Fin (d + 1), ΔP.coeff i * y ^ (i : ℕ) := by
    intro y
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hΔdeg), Fin.sum_univ_eq_sum_range
      (fun i ↦ ΔP.coeff i * y ^ i)]
  have hMv : (M.map (algebraMap L k)).mulVec v = 0 := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, M, v, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, map_mul, map_pow, Pi.zero_apply]
    have := hΔeq x x.2
    rw [hevalΔ] at this
    have hsum : ∑ i : Fin (d + 1), algebraMap L k (pt dom x) ^ (i : ℕ) * ΔP.coeff i =
        ∑ i : Fin (d + 1), ΔP.coeff i * algebraMap L k (pt dom x) ^ (i : ℕ) :=
      sum_congr rfl fun i _ ↦ mul_comm _ _
    linear_combination this + hsum
  have hv : v ≠ 0 := by
    intro hv0
    apply hΔ
    have ha : Δa = 0 := by simpa only [Fin.isValue, Sum.elim_inl, Matrix.cons_val_zero,
        Pi.zero_apply, v] using congrFun hv0 (Sum.inl 0)
    have hb : Δb = 0 := by simpa only [Fin.isValue, Sum.elim_inl, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply, v] using congrFun hv0 (Sum.inl 1)
    refine ⟨ha, hb, Polynomial.ext fun i ↦ ?_⟩
    rw [coeff_zero]
    by_cases hi : i ≤ d
    · simpa only [Sum.elim_inr, Pi.zero_apply, v] using congrFun hv0 (Sum.inr ⟨i,
        Nat.lt_succ_of_le hi⟩)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨w, hw, hMw⟩ := exists_ne_zero_mulVec_of_map M v hv hMv
  -- The persistence certificate.
  set Lp : L[X] := C (w (Sum.inl 0)) + C (w (Sum.inl 1)) * X
  set H : L[X] := ∑ i : Fin (d + 1), C (w (Sum.inr i)) * X ^ (i : ℕ)
  have hHdeg : H.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (by simpa only [natDegree_pow, natDegree_X,
        mul_one] using Nat.lt_succ_iff.mp i.2)
  have hLdeg : Lp.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hHeq : ∀ x ∈ Cs, H.eval (pt dom x) = g x * Lp.eval (pt dom x) := by
    intro x hx
    have := congrFun hMw ⟨x, hx⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, M,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at this
    simp only [H, Lp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add]
    have hsum : ∑ i : Fin (d + 1), w (Sum.inr i) * pt dom x ^ (i : ℕ) =
        ∑ i : Fin (d + 1), pt dom x ^ (i : ℕ) * w (Sum.inr i) :=
      sum_congr rfl fun i _ ↦ mul_comm _ _
    linear_combination this + hsum
  have hLp : Lp ≠ 0 := by
    intro hL0
    apply hw
    have hw0 : w (Sum.inl 0) = 0 := by
      simpa only [Fin.isValue, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero,
        add_zero, coeff_zero, Lp] using congrArg (AddMonoidAlgebra.coeff · 0) hL0
    have hw1 : w (Sum.inl 1) = 0 := by
      simpa only [Fin.isValue, coeff_add, coeff_C_succ, coeff_mul_X, coeff_C_zero, zero_add,
        coeff_zero, Lp] using congrArg (AddMonoidAlgebra.coeff · 1) hL0
    have hH0 : H = 0 := by
      by_contra hH
      have := card_le_natDegree_of_eval_eq_zero (pt_injective dom) hH Cs fun x hx ↦ by
        rw [hHeq x hx, hL0, eval_zero, mul_zero]
      omega
    funext c
    rcases c with c | i
    · fin_cases c
      · exact hw0
      · exact hw1
    · have := congrArg (AddMonoidAlgebra.coeff · (i : ℕ)) hH0
      simp only [H, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [sum_eq_single i (fun j _ hji ↦ by
        simp only [ite_eq_right_iff]
        exact fun h ↦ absurd (Fin.ext h.symm) hji) (by simp)] at this
      simpa only [Pi.zero_apply, ↓reduceIte] using this
  -- `I`: the points of `Cs` off the root of `Lp`.
  refine ⟨Cs.filter fun x ↦ Lp.eval (pt dom x) ≠ 0, H, Lp, (filter_subset _ _).trans hagree, ?_,
    hHdeg, hLp, hLdeg, fun x hx ↦ ?_⟩
  · have hroots := card_le_natDegree_of_eval_eq_zero (pt_injective dom) hLp
      (Cs.filter fun x ↦ Lp.eval (pt dom x) = 0) fun x hx ↦ (mem_filter.mp hx).2
    have hsplit : (Cs.filter fun x ↦ Lp.eval (pt dom x) = 0).card +
        (Cs.filter fun x ↦ Lp.eval (pt dom x) ≠ 0).card = Cs.card :=
      card_filter_add_card_filter_not _
    omega
  · obtain ⟨hxC, hx0⟩ := mem_filter.mp hx
    exact ⟨hx0, hHeq x hxC⟩

end Persist

/-! ## The surface of the chart (lvm2)

Added for lvm2: the facts that `card_factorPairs_le` needs to apply `Incid.card_le_of_cuts_of_rigid`
in place of ArkLib's `card_le_of_agreement_off_excluded_of_hypersurface`. The surface
`A_{0,0} = R(T₀, Y, Z)` does not involve `V`, and the separant is its `Z`-derivative. -/

section Surface

variable {L : Type*} [Field L]

/-- `A_{0,0} = R(T₀, Y, Z)` and `A_{0,1} = ∂_Z R(T₀, Y, Z)`, as polynomials of the chart ring. -/
theorem chartA_zero_eq_aeval (R : MvPolynomial (Fin 3) L) :
    chartA R 0 0 = MvPolynomial.aeval
        ![MvPolynomial.C RatFunc.X, MvPolynomial.X 0, MvPolynomial.X 2] R ∧
      chartA R 0 1 = MvPolynomial.aeval
        ![MvPolynomial.C RatFunc.X, MvPolynomial.X 0, MvPolynomial.X 2] (MvPolynomial.pderiv 2 R) := by
  set c : Fin 3 → ChartRing L :=
    ![MvPolynomial.C RatFunc.X, MvPolynomial.X 0, MvPolynomial.X 2]
  have hW : (chartRs R).map (evalRingHom 0) = MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R := by
    rw [chartRs, ← coe_mapRingHom]
    refine map_aeval_eq (S := (ChartRing L)[X][X]) (S' := (ChartRing L)[X])
      (mapRingHom (evalRingHom (0 : ChartRing L))) (fun a ↦ ?_) _ _ (fun i ↦ ?_) R
    · simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_apply,
        RatFunc.algebraMap_eq_C, coe_mapRingHom, map_C, coe_evalRingHom, eval_C]
    · fin_cases i <;> simp only [chartSubst, RingHom.map_add, Fin.isValue, RingHom.map_mul,
        Fin.zero_eta,
        Matrix.cons_val_zero, coe_mapRingHom, map_C, coe_evalRingHom, eval_C,
        eval_X, RingHom.map_zero, add_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one,
        Matrix.cons_val, c, Fin.mk_one, mul_zero, Fin.reduceFinMk, map_X]
  have hcoeff (b : ℕ) : ((chartRs R).map (evalRingHom 0)).coeff b = chartA R 0 b := by
    simp only [coeff_map, coe_evalRingHom, ← coeff_zero_eq_eval_zero, chartA]
  have hc := coeff_aeval_add_X R c
  rw [← hW, hcoeff, hcoeff] at hc
  exact hc

/-- The separant is the `Z`-derivative of the surface: `A_{0,1} = ∂_Z A_{0,0}`. -/
theorem chartA_zero_one_eq_pderiv (R : MvPolynomial (Fin 3) L) :
    chartA R 0 1 = MvPolynomial.pderiv 2 (chartA R 0 0) := by
  rw [(chartA_zero_eq_aeval R).1, (chartA_zero_eq_aeval R).2]
  induction R using MvPolynomial.induction_on with
  | C a => simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, MvPolynomial.derivation_C,
      map_zero, MvPolynomial.algHom_C, MvPolynomial.algebraMap_apply, RatFunc.algebraMap_eq_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, ← hp]
    fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta,
        MvPolynomial.pderiv_X, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, map_zero,
        mul_zero, Matrix.cons_val_zero, zero_add, MvPolynomial.derivation_C, Fin.mk_one,
        Matrix.cons_val_one, Fin.reduceFinMk, Pi.single_eq_same, map_one, mul_one, Matrix.cons_val]

/-- The surface `A_{0,0}` does not involve `V` (coordinate `1`). -/
theorem chartA_zero_zero_support (R : MvPolynomial (Fin 3) L) :
    ∀ m ∈ (chartA R 0 0).support, m 1 = 0 := by
  classical
  rw [(chartA_zero_eq_aeval R).1]
  set P : ChartRing L → Prop := fun q ↦ ∀ m ∈ q.support, m 1 = 0
  have hmul : ∀ p q : ChartRing L, P p → P q → P (p * q) := by
    intro p q hp hq m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
    simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, hp a ha, hq b hb, add_zero]
  have hX : ∀ j : Fin 3, j ≠ 1 → P (MvPolynomial.X j) := by
    intro j hj m hm
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
    simp only [hm, Fin.isValue, ne_eq, hj, not_false_eq_true, Finsupp.single_eq_of_ne']
  have hC : ∀ a, P (MvPolynomial.C a) := by
    intro a m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    split_ifs at hm with h0
    · rw [← h0, Finsupp.zero_apply]
    · exact absurd rfl hm
  induction R using MvPolynomial.induction_on with
  | C a => simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_apply, RatFunc.algebraMap_eq_C, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_C, ne_eq, ite_eq_right_iff, map_eq_zero, not_imp, and_imp, forall_eq',
      Finsupp.coe_zero, Pi.zero_apply, implies_true]
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine hmul _ _ hp ?_
    fin_cases i
    · exact hC _
    · exact hX 0 (by decide)
    · exact hX 2 (by decide)

end Surface

/-! ## The count -/

section Count

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)

open Classical in
/-- **The pairs counted for one factor `R`**: some `P` of degree at most `d` agrees with
`f + (α + β x) g` on at least `A` points, is not persistent, and `P(X^e)` is a simple root of
`R(X, α' + β' X, Z)` for `e`-th roots `α'`, `β'` of `α`, `β`. -/
noncomputable def factorPairs (A B : ℕ) : Finset (F × F) :=
  univ.filter fun ab ↦ ∃ (P : L[X]) (α' β' : L), P.natDegree ≤ d ∧
    A ≤ (agreeL dom f g P ab.1 ab.2).card ∧ ¬ IsPersistent dom f g d B ab.1 ab.2 P ∧
    α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] (MvPolynomial.pderiv 2 R) ≠ 0

/-- **The non-persistent pairs of one factor** ([CWYZ26, Claims 4.8 and 4.9]): for a factor `R`
whose monomials `X^i Y^t Z^j` have `t + j ≤ h` and a Frobenius power `e = p^κ`, at most
`h (n · 2edh / (A - B))² = 4 d² e² h³ (n / (A - B))²` pairs, if `d + 1 < B < A ≤ n`. -/
theorem card_factorPairs_le {A B p κ : ℕ} [Fact p.Prime] [CharP L p] (he : e = p ^ κ)
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hd : 1 ≤ d) (hh : 1 ≤ h) (hdB : d + 1 < B)
    (hBA : B < A) (hAn : A ≤ Fintype.card ι) :
    ((factorPairs dom f g R e d A B).card : ℚ) ≤
      h * (((Fintype.card ι * (2 * e * d * h) : ℕ) : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
  classical
  set K := AlgebraicClosure (RatFunc L)
  have : CharP (RatFunc L) p :=
    charP_of_injective_algebraMap (algebraMap L (RatFunc L)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc L) K).injective p
  have he1 : 1 ≤ e := by rw [he]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  set S := factorPairs dom f g R e d A B
  have hex : ∀ ab ∈ S, ∃ (P : L[X]) (α' β' : L), P.natDegree ≤ d ∧
      A ≤ (agreeL dom f g P ab.1 ab.2).card ∧ ¬ IsPersistent dom f g d B ab.1 ab.2 P ∧
      α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] (MvPolynomial.pderiv 2 R) ≠ 0 :=
    fun ab hab ↦ (mem_filter.mp hab).2
  choose! P α' β' hPd hPA hPnp hα hβ hroot hsimple using hex
  let pt0 : F × F → (Fin 3 → K) := fun ab ↦ chartPoint (k := K) e (α' ab) (β' ab) (P ab)
  -- Distinct pairs have distinct chart points.
  have hinj : Set.InjOn pt0 S := by
    intro ab hab ab' hab' heq
    have h1 : algebraMap L K (β' ab) = algebraMap L K (β' ab') := by
      exact congrFun heq 1
    have h0 := congrFun heq 0
    simp only [pt0, chartPoint, Matrix.cons_val_zero] at h0
    rw [h1] at h0
    have hβ' := (algebraMap L K).injective h1
    have hα' := (algebraMap L K).injective (add_right_cancel h0)
    have e2 : ab.2 = ab'.2 := (algebraMap F L).injective (by rw [← hβ ab hab, ← hβ ab' hab', hβ'])
    have e1 : ab.1 = ab'.1 := (algebraMap F L).injective (by rw [← hα ab hab, ← hα ab' hab', hα'])
    exact Prod.ext e1 e2
  have hcard : S.card = (S.image pt0).card := (card_image_of_injOn hinj).symm
  rcases S.eq_empty_or_nonempty with hS0 | ⟨ab₀, hab₀⟩
  · rw [hS0, card_empty, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hs00 : MvPolynomial.aeval (pt0 ab₀) (chartA R 0 1) ≠ 0 :=
    aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab₀ hab₀)
  have hsep : chartA R 0 1 ≠ 0 := fun h0 ↦ hs00 (by rw [h0, map_zero])
  have hg0 : chartA R 0 0 ≠ 0 := fun h0 ↦ hsep (chartA_zero_one_eq_zero R h0)
  -- The surface, the separant and the cuts over `K`.
  set ι' := algebraMap (RatFunc L) K
  set gk := MvPolynomial.map ι' (chartA R 0 0)
  set sk := MvPolynomial.map ι' (chartA R 0 1)
  let cutk : ι → MvPolynomial (Fin 3) K := fun x ↦ MvPolynomial.map ι' (chartCut dom f g R e d h x)
  have hmapinj : Function.Injective (MvPolynomial.map (σ := Fin 3) ι') :=
    MvPolynomial.map_injective _ ι'.injective
  have hgk : gk ≠ 0 := fun h0 ↦ hg0 (hmapinj (by rw [map_zero]; exact h0))
  have hdegmap (q : ChartRing L) : (MvPolynomial.map ι' q).totalDegree ≤ q.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have hv : gk.totalDegree ≤ h :=
    (hdegmap _).trans (by have := chartA_totalDegree_le R hR 0 0 (Nat.zero_le h); omega)
  have hdeg : ∀ x, (cutk x).totalDegree ≤ 2 * e * d * h := fun x ↦
    (hdegmap _).trans (totalDegree_chartCut_le dom f g e d hR hd he1 hh x)
  have haeval (z : Fin 3 → K) (q : ChartRing L) :
      MvPolynomial.aeval z (MvPolynomial.map ι' q) = MvPolynomial.aeval z q :=
    MvPolynomial.aeval_map_algebraMap K z q
  -- Counted points: on the surface, off the separant, on the cuts of their agreements.
  have hon : ∀ ab ∈ S, MvPolynomial.aeval (pt0 ab) gk = 0 ∧ MvPolynomial.aeval (pt0 ab) sk ≠ 0 := by
    intro ab hab
    rw [haeval, haeval]
    exact ⟨aeval_chartA_zero_chartPoint R e (hroot ab hab),
      aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab hab)⟩
  have hcut0 : ∀ ab ∈ S, ∀ x ∈ agreeL dom f g (P ab) ab.1 ab.2,
      MvPolynomial.aeval (pt0 ab) (cutk x) = 0 := by
    intro ab hab x hx
    simp only [cutk]
    rw [haeval, aeval_chartCut_chartPoint dom f g R e d h he hR hh (hPd ab hab) (hα ab hab)
      (hβ ab hab) (hroot ab hab) (aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab hab))]
    rw [(mem_agreeL dom f g _ _ _ x).mp hx, eval_linL]
    simp only [add_sub_cancel_left, sub_self, map_zero, mul_zero]
  -- The surface does not involve `V`, and its `Z`-derivative is the separant.
  have hV : ∀ m ∈ gk.support, m 1 = 0 := fun m hm ↦
    chartA_zero_zero_support R m (MvPolynomial.support_map_subset _ _ hm)
  have hgs : MvPolynomial.pderiv 2 gk = sk := by
    rw [MvPolynomial.pderiv_map, ← chartA_zero_one_eq_pderiv]
  -- lvm2: the incidence count of `Lvm6AffIncid`, with two-point rigidity from
  -- `persistent_of_two_points` (in place of ArkLib's prime-component hypothesis).
  have key := Incid.card_le_of_cuts_of_rigid (K := K) gk hgk hV cutk (A := A) (B := B) hv hdeg hBA
    (S.image pt0) ?_ ?_
  · rw [hcard]; exact key
  · intro z hz
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hz
    refine ⟨(hon ab hab).1, hgs ▸ (hon ab hab).2, (hPA ab hab).trans ?_⟩
    exact card_le_card fun x hx ↦ mem_filter.mpr ⟨mem_univ _, hcut0 ab hab x hx⟩
  · -- A second point on `B + 1` common cuts makes the counted triple persistent.
    intro z hz y hne hy hys Cs hCs hcuts
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hz
    rw [hgs] at hys
    apply hPnp ab hab
    refine persistent_of_two_points dom f g R e d h he hR hh hdB (hPd ab hab) (hα ab hab)
      (hβ ab hab) (hroot ab hab) ?_ y ?_ hne Cs hCs (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [← haeval]; exact (hon ab hab).2
    · rw [← haeval]; exact hys
    · rw [← haeval]; exact (hcuts x hx).1
    · rw [← haeval]; exact (hcuts x hx).2

end Count

end

end LeanVM.Protocol.Whir.AffineCombiner

end

section
-- Lvm6AffMca
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerMca.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerMca

  The affine MCA count for interleaved words and the escape count of one affine fold round, at
  admissible interpolation parameters. Candidate for ArkLib.
-/



/-!
# Affine MCA and the fold round, assembled

Annex B of the leanVM specification, `thm:mca-affine` and `lem:fold-list`, in
counting form, over a finite field `F` with `q = |F|`, a domain of `n` points, and words with any
finite number of lanes.

* `card_excSet_le_persistent_add`: the exceptional pairs of the lanes number at most the
  persistent term `jl n B (d + 1) max(q, C(n, 2))` plus the non-persistent exceptional pairs of the
  packed word over any packing field ([CWYZ26], Lemmas 4.4 and 4.5, and the proof of Theorem 5.2).
* `NonpersistentCount L dom d A m D B`: every word pair over `L` has at most
  `D² + 4 d² M² D³ (n/(A - B))²` non-persistent exceptional pairs ([CWYZ26, Lemmas 4.2, 4.3 and
  4.7]); `nonpersistentCount_of_interpolant` derives it, through Lemma 4.2
  (`exists_interpolant`), from `InterpolantCount`, the statement of Lemmas 4.3 and 4.7 for the
  interpolant, proved as `lemma43` (`AffineCombinerLemma43.lean`).
* `card_excSet_le_nAff` (`thm:mca-affine`): under `InterpolantCount` over the algebraic closure,
  at most `nAff q n d A m D B = q² ε_aff` exceptional pairs.
* `card_foldBad_le_nAff` (`lem:fold-list`): the escapes `(α, β)` of a fold round number at most
  `nAff + 2 L q`, that is the Annex's `ε_aff + 2L/|E|` times `q²`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **The exceptional pairs, persistent part proved**: for any packing `b`, `π` into `L`, at most
`jl n B (d + 1) max(q, C(n, 2))` plus the non-persistent exceptional pairs of the packed word. -/
theorem card_excSet_le_persistent_add {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    (b : ρ → L) (π : L →ₗ[F] (ρ → F))
    (hπ : ∀ c : ρ → F, π (∑ r, algebraMap F L (c r) * b r) = c)
    (f g : ρ → ι → F) {d A B : ℕ} (hgap : Fintype.card ι * (d + 1) < B * B) :
    (excSet dom f g d A).card ≤ nAffPersistent (Fintype.card F) (Fintype.card ι) d B +
      (nonpersSet dom (packW b f) (packW b g) d A B).card := by
  refine (card_le_card (excSet_subset_excSetL dom b π hπ f g d A)).trans
    ((card_excSetL_le dom _ _ d A B).trans ?_)
  exact Nat.add_le_add_right (card_persSet_le dom _ _ hgap) _

/-- **The non-persistent count** ([CWYZ26, Lemmas 4.2, 4.3 and 4.7]) over a field `L` of words:
every pair of words `f g : ι → L` has at most `D² + 4 d² M² D³ (n / (A - B))²` pairs `(α, β)` with
a non-persistent exceptional triple. -/
def NonpersistentCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ f g : ι → L, ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B

/-- **The excluded and non-persistent counts** ([CWYZ26, Lemmas 4.3 and 4.7]) over a field `L` of
words: for every pair of words `f g : ι → L` and every nonzero `Q ∈ L[X, Y, Z]` with
`deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` that vanishes along every exceptional triple
(`Q(X, α + β X, P(X)) = 0`), at most `D² + 4 d² M² D³ (n / (A - B))²` pairs `(α, β)` have a
non-persistent exceptional triple. Lemma 4.2 (`exists_interpolant`) supplies `Q`, so this implies
`NonpersistentCount` (`nonpersistentCount_of_interpolant`). -/
def InterpolantCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ (f g : ι → L) (Q : MvPolynomial (Fin 3) L), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D) →
    (∀ α β P, IsExcTriple dom f g d A α β P → MvPolynomial.aeval ![X, linL α β, P] Q = 0) →
    ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B

omit [DecidableEq ι] in
/-- Lemma 4.2 reduces the non-persistent count to `InterpolantCount`. -/
theorem nonpersistentCount_of_interpolant {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (hQ : InterpolantCount L dom d A m D B) : NonpersistentCount L dom d A m D B := by
  intro f g
  obtain ⟨Q, hQ0, hsupp, hvan⟩ := exists_interpolant dom f g hadm.2.2.1 hadm.2.2.2.2.1
  refine hQ f g Q hQ0 (fun s hs ↦ ⟨(hsupp s hs).1, (hsupp s hs).2.1⟩) fun α β P hP ↦ ?_
  exact hvan (linL α β) P (natDegree_linL_le α β) hP.1 _ hP.2.1 fun x hx ↦
    (mem_agreeL dom f g P α β x).mp hx

/-- **Affine MCA, counting form** (Annex B, `thm:mca-affine`; [CWYZ26, Thm. 4.10 and the proof of
Thm. 5.2]): at admissible `(m, D, B)`, and given Lemmas 4.3 and 4.7 (`InterpolantCount`) over the
algebraic closure of `F`, every pair of interleaved words has at most `nAff q n d A m D B` exceptional
pairs. -/
theorem card_excSet_le_nAff (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (hN : InterpolantCount (AlgebraicClosure F) dom d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  obtain ⟨b, π, hπ⟩ := exists_packing (F := F) (ρ := ρ)
  have hN := nonpersistentCount_of_interpolant dom hadm hN
  have h := card_excSet_le_persistent_add dom b π hπ f g (d := d) (A := A) hadm.2.2.2.2.2.2.2
  unfold nAff
  calc ((excSet dom f g d A).card : ℚ)
      ≤ (nAffPersistent (Fintype.card F) (Fintype.card ι) d B : ℚ) +
          ((nonpersSet dom (packW b f) (packW b g) d A B).card : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr; exact hN _ _

/-- **One affine fold round** (Annex B, `lem:fold-list`, counting form). Let `(A - 1)² > n d`,
`(m, D, B)` admissible for `(n, d, A)`, and `InterpolantCount` hold over the algebraic closure.
If every pair of `lst(f, g; A - 1, d)` violates `Λ₀ F + Λ₁ G = c`, then for every table at most `nAff + 2 jl n (A - 1) d q` challenges `(α, β)` let a tuple of
`lst(fold; A, d)` satisfy the new claim: probability `ε_aff + 2 L / q`. -/
theorem card_foldBad_le_nAff [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (hN : InterpolantCount (AlgebraicClosure F) dom d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have h := card_foldBad_le dom f g hgap Λ₀ Λ₁ c hviol u₀ v c₀ c₁
  have hmca := card_excSet_le_nAff dom hadm hN g f
  calc ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ)
      ≤ ((excSet dom g f d A).card : ℚ) +
          2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr

end
end LeanVM.Protocol.Whir.AffineCombiner

end

-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerReduction.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerReduction

  [CWYZ26], Lemma 4.7 from Lemma 4.3: the non-persistent count of the interpolant from
  a factorization of it with bounded excluded pairs. Candidate for ArkLib.
-/



/-!
# The non-persistent count from a factorization

[CWYZ26], proof of Lemma 4.7, with Lemma 4.3 as its input. A
`ExcludedFactorization Q p D M` records what the paper's Lemma 4.3 and (4.6) extract from the
interpolant `Q ∈ L[X, Y, Z]`, `L` of characteristic `p`:

* a polynomial `C(X, Y)` (`cpoly`, the product of the factors without `Z`) and Frobenius-reduced
  factors `R_i` with exponents `e_i = p^κ_i` and `(Y, Z)`-degrees `h_i ≥ 1` (`R_i` is the
  paper's `R_i`, with `Q_i(X^e, Y^e, Z) = R_i^e`);
* `deg_Y C + Σ h_i ≤ D` and `e_i ≤ M` ((4.6));
* every root `P` of `Q(X, α + β X, Z)` has `C(X, α + β X) = 0` or is a root `P(X^e_i)` of some
  `R_i(X, α' + β' X, Z)`, `α'^e_i = α`, `β'^e_i = β` ((4.7));
* at most `deg_Y C` pairs of `F²` have `C(X, α + β X) = 0`, and for each `i` at most
  `h_i (h_i - 1)` pairs have a root `P(X^e_i)` of `R_i` along the line at which `∂_Z R_i` also
  vanishes (the two halves of `|E| ≤ D²`, Lemma 4.3).

`card_nonpersSet_le_of_factorization`: such a factorization of an interpolant that vanishes on
every exceptional triple bounds the non-persistent pairs by `D² + 4 d² M² D³ (n / (A - B))²`:
each such pair lies on `C`, in an excluded set, or in `factorPairs` of some `R_i`
(`card_factorPairs_le`, Claims 4.8 and 4.9), and
`deg_Y C + Σ h_i (h_i - 1) ≤ D²`, `Σ e_i² h_i³ ≤ M² D³`.

`interpolantCount_of_factorization`: if every interpolant admits such a factorization (Lemma 4.3),
`InterpolantCount` holds.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

open Classical in
/-- **A factorization of the interpolant with bounded excluded pairs** ([CWYZ26, Lemma 4.3 and
(4.6), (4.7)]), over a field `L` of characteristic `p`, with the challenges in `F`. -/
structure ExcludedFactorization (Q : MvPolynomial (Fin 3) L) (p D M : ℕ) where
  /-- The number of factors with positive `Z`-degree. -/
  r : ℕ
  /-- The Frobenius-reduced factors. -/
  R : Fin r → MvPolynomial (Fin 3) L
  /-- Their Frobenius exponents `e_i = p^κ_i`. -/
  κ : Fin r → ℕ
  /-- Their `(Y, Z)`-degrees. -/
  h : Fin r → ℕ
  /-- The factor without `Z`, in `X` and `Y`. -/
  cpoly : MvPolynomial (Fin 2) L
  /-- Its `Y`-degree bound. -/
  cY : ℕ
  deg_R : ∀ i, ∀ m ∈ (R i).support, m 1 + m 2 ≤ h i
  one_le_h : ∀ i, 1 ≤ h i
  e_le : ∀ i, p ^ κ i ≤ M
  deg_sum : cY + ∑ i, h i ≤ D
  cover : ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] Q = 0 →
    MvPolynomial.aeval ![X, C α + C β * X] cpoly = 0 ∨
      ∃ i, ∃ α' β' : L, α' ^ p ^ κ i = α ∧ β' ^ p ^ κ i = β ∧
        MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)] (R i) = 0
  card_line : (univ.filter fun ab : F × F ↦ MvPolynomial.aeval
    ![X, C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] cpoly = 0).card ≤ cY
  card_excluded : ∀ i, (univ.filter fun ab : F × F ↦ ∃ (P : L[X]) (α' β' : L),
    α' ^ p ^ κ i = algebraMap F L ab.1 ∧ β' ^ p ^ κ i = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)] (R i) = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)]
      (MvPolynomial.pderiv 2 (R i)) = 0).card ≤ h i * (h i - 1)

theorem sum_cube_le_cube_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i ^ 3 ≤ (∑ i ∈ s, a i) ^ 3 := by
  calc ∑ i ∈ s, a i ^ 3 ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) ^ 2 := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (single_le_sum (fun _ _ ↦ Nat.zero_le _)
          hi) 2)
    _ = (∑ i ∈ s, a i) ^ 3 := by rw [← sum_mul]; ring

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  calc ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [sq]
        exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    _ = (∑ i ∈ s, a i) ^ 2 := by rw [← sum_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.7 from Lemma 4.3**: an interpolant vanishing on every exceptional triple, with an
excluded factorization, leaves at most `D² + 4 d² M² D³ (n / (A - B))²` non-persistent pairs. -/
theorem card_nonpersSet_le_of_factorization {p : ℕ} [Fact p.Prime] [CharP L p] (dom : ι ↪ F)
    (f g : ι → L) {d A m D B : ℕ} (hd : 1 ≤ d) (hdB : d + 1 < B) (hBA : B < A)
    (hAn : A ≤ Fintype.card ι) (Q : MvPolynomial (Fin 3) L)
    (hvan : ∀ α β P, IsExcTriple dom f g d A α β P →
      MvPolynomial.aeval ![X, linL α β, P] Q = 0)
    (fac : ExcludedFactorization (F := F) Q p D (bigM d A m D)) :
    ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B := by
  classical
  set n := Fintype.card ι
  set M := bigM d A m D
  set Cs := univ.filter fun ab : F × F ↦ MvPolynomial.aeval
    ![X, C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] fac.cpoly = 0
  set Es : Fin fac.r → Finset (F × F) := fun i ↦ univ.filter fun ab : F × F ↦
    ∃ (P : L[X]) (α' β' : L), α' ^ p ^ fac.κ i = algebraMap F L ab.1 ∧
      β' ^ p ^ fac.κ i = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)] (fac.R i) = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)]
        (MvPolynomial.pderiv 2 (fac.R i)) = 0
  set Fs : Fin fac.r → Finset (F × F) := fun i ↦
    factorPairs dom f g (fac.R i) (p ^ fac.κ i) d A B
  have hsub : nonpersSet dom f g d A B ⊆
      Cs ∪ (univ.biUnion Es ∪ univ.biUnion Fs) := by
    intro ab hab
    obtain ⟨P, hexc, hnp⟩ := (mem_filter.mp hab).2
    have hQ := hvan ab.1 ab.2 P hexc
    rcases fac.cover _ _ P (by simpa [linL] using hQ) with hC | ⟨i, α', β', hα, hβ, hR⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hC⟩)
    · refine mem_union_right _ ?_
      by_cases hZ : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)]
          (MvPolynomial.pderiv 2 (fac.R i)) = 0
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _,
          mem_filter.mpr ⟨mem_univ _, P, α', β', hα, hβ, hR, hZ⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _,
          mem_filter.mpr ⟨mem_univ _, P, α', β', hexc.1, hexc.2.1, hnp, hα, hβ, hR, hZ⟩⟩)
  -- Each factor's count.
  have hF : ∀ i, ((Fs i).card : ℚ) ≤
      4 * d ^ 2 * (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    intro i
    have := card_factorPairs_le dom f g (fac.R i) (p ^ fac.κ i) d (fac.h i) (κ := fac.κ i) rfl
      (fac.deg_R i) hd (fac.one_le_h i) hdB hBA hAn
    refine this.trans (le_of_eq ?_)
    push_cast
    ring
  -- Totals.
  have hcard : ((nonpersSet dom f g d A B).card : ℚ) ≤
      (fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ) +
        ∑ i, 4 * d ^ 2 * (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 *
          ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    have h1 := card_le_card hsub
    have h2 := card_union_le Cs (univ.biUnion Es ∪ univ.biUnion Fs)
    have h3 := card_union_le (univ.biUnion Es) (univ.biUnion Fs)
    have h4 : (univ.biUnion Es).card ≤ ∑ i, fac.h i * (fac.h i - 1) :=
      card_biUnion_le.trans (sum_le_sum fun i _ ↦ fac.card_excluded i)
    have h5 : ((univ.biUnion Fs).card : ℚ) ≤ ∑ i, ((Fs i).card : ℚ) := by
      exact_mod_cast card_biUnion_le
    have h6 : ((nonpersSet dom f g d A B).card : ℚ) ≤
        (Cs.card + (univ.biUnion Es).card : ℕ) + ((univ.biUnion Fs).card : ℚ) := by
      exact_mod_cast (h1.trans (h2.trans (by omega)))
    have h7 : (Cs.card + (univ.biUnion Es).card : ℕ) ≤ fac.cY + ∑ i, fac.h i * (fac.h i - 1) :=
      add_le_add fac.card_line h4
    calc _ ≤ _ := h6
      _ ≤ _ := add_le_add (by exact_mod_cast h7) (h5.trans (sum_le_sum fun i _ ↦ hF i))
  refine hcard.trans ?_
  unfold nAffRest
  -- `deg_Y C + Σ h_i (h_i - 1) ≤ D²`.
  have hE : (fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ) ≤ D ^ 2 := by
    have hsq := sum_sq_le_sq_sum univ fac.h
    have hle : ∑ i, fac.h i * (fac.h i - 1) ≤ ∑ i, fac.h i ^ 2 :=
      sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcY : fac.cY ≤ fac.cY ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    calc fac.cY + ∑ i, fac.h i * (fac.h i - 1) ≤ fac.cY ^ 2 + (∑ i, fac.h i) ^ 2 :=
          add_le_add hcY (hle.trans hsq)
      _ ≤ (fac.cY + ∑ i, fac.h i) ^ 2 := by rw [add_sq]; omega
      _ ≤ D ^ 2 := Nat.pow_le_pow_left fac.deg_sum 2
  -- `Σ e_i² h_i³ ≤ M² D³`.
  have hN : (∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) ≤ M ^ 2 * D ^ 3 := by
    calc ∑ i, (p ^ fac.κ i) ^ 2 * fac.h i ^ 3 ≤ ∑ i, M ^ 2 * fac.h i ^ 3 :=
          sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (fac.e_le i) 2)
      _ = M ^ 2 * ∑ i, fac.h i ^ 3 := by rw [mul_sum]
      _ ≤ M ^ 2 * (∑ i, fac.h i) ^ 3 := Nat.mul_le_mul_left _ (sum_cube_le_cube_sum _ _)
      _ ≤ M ^ 2 * D ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (le_trans (Nat.le_add_left _ _) fac.deg_sum) 3)
  have hEq : (((fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ)) : ℚ) ≤ (D : ℚ) ^ 2 := by
    exact_mod_cast hE
  have hNq : ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) ≤
      (M : ℚ) ^ 2 * (D : ℚ) ^ 3 := by exact_mod_cast hN
  have hv : (0 : ℚ) ≤ ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := sq_nonneg _
  have hsumq : ∑ i, 4 * (d : ℚ) ^ 2 * ((p ^ fac.κ i : ℕ) : ℚ) ^ 2 * (fac.h i : ℚ) ^ 3 *
      ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 = 4 * (d : ℚ) ^ 2 *
        ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    push_cast
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsumq]
  have : 4 * (d : ℚ) ^ 2 * ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) *
      ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 ≤
      4 * (d : ℚ) ^ 2 * ((M : ℚ) ^ 2 * (D : ℚ) ^ 3) * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNq (by positivity)) hv
  exact (add_le_add hEq this).trans_eq (by ring)

/-- **The non-persistent count from Lemma 4.3**: if every nonzero interpolant over `L` (degree
bounds `deg_{Y,Z} ≤ D`, `deg_Z ≤ M`) has an excluded factorization, then `InterpolantCount`
holds at admissible parameters. -/
theorem interpolantCount_of_factorization {p : ℕ} [Fact p.Prime] [CharP L p] (dom : ι ↪ F)
    {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (hfac : ∀ Q : MvPolynomial (Fin 3) L, Q ≠ 0 →
      (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D) →
      Nonempty (ExcludedFactorization (F := F) Q p D (bigM d A m D))) :
    InterpolantCount L dom d A m D B := by
  intro f g Q hQ hsupp hvan
  obtain ⟨fac⟩ := hfac Q hQ hsupp
  obtain ⟨hd, hAn, -, -, -, hdB, hBA, -⟩ := hadm
  exact card_nonpersSet_le_of_factorization dom f g hd hdB hBA hAn Q hvan fac

/-- **Lemma 4.3 for the interpolants over the algebraic closure** ([CWYZ26, Lemma 4.3] with (4.6)
and (4.7)): every nonzero `Q ∈ F̄[X, Y, Z]` with `deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` has an
excluded factorization. The affine MCA count below takes it as a hypothesis, which `lemma43`
(`AffineCombinerLemma43.lean`) discharges. -/
def Lemma43 (F : Type*) [Field F] [Fintype F] (p D M : ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin 3) (AlgebraicClosure F), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ M) →
    Nonempty (ExcludedFactorization (F := F) Q p D M)

/-- **Affine MCA, counting form, from Lemma 4.3** (Annex B, `thm:mca-affine`): at admissible
`(m, D, B)`, every pair of interleaved words has at most `nAff q n d A m D B = q² ε_aff`
exceptional pairs. -/
theorem card_excSet_le_nAff_of_lemma43 {p : ℕ} [Fact p.Prime] [CharP F p] {ρ : Type*}
    [Fintype ρ] (dom : ι ↪ F) {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (h43 : Lemma43 F p D (bigM d A m D)) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_excSet_le_nAff dom hadm (interpolantCount_of_factorization dom hadm h43) f g

/-- **One affine fold round from Lemma 4.3** (Annex B, `lem:fold-list`, counting form): the
escapes `(α, β)` number at most `nAff + 2 jl n (A - 1) d q`, the Annex's `ε_aff + 2L/|E|` times
`q²`. -/
theorem card_foldBad_le_nAff_of_lemma43 [DecidableEq F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {ρ : Type*} [Fintype ρ] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B) (h43 : Lemma43 F p D (bigM d A m D))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_foldBad_le_nAff dom f g hgap hadm (interpolantCount_of_factorization dom hadm h43)
    Λ₀ Λ₁ c hviol u₀ v c₀ c₁

end

end LeanVM.Protocol.Whir.AffineCombiner

end

-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerLemma43

  [CWYZ26], Lemma 4.3 with (4.6) and (4.7): every interpolant over the algebraic closure
  of a finite field has an excluded factorization, so the affine MCA and fold-round bounds hold
  unconditionally. Candidate for ArkLib.
-/



/-!
# Lemma 4.3

`lemma43`: for a finite field `F` of characteristic `p`, every nonzero `Q ∈ F̄[X, Y, Z]` with
`deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` has an `ExcludedFactorization`. Factor `Q` into irreducibles;
the factors without `Z` multiply to `C`, and each factor with `Z` is replaced by its Frobenius
reduction (`exists_reducedFactor`). The `(Y, Z)`-degrees add up to at most `yzDeg Q ≤ D`
(`yzDeg_prod`, `yzDeg_le_of_dvd`), the Frobenius exponents are at most `deg_Z Q ≤ M`, `C` vanishes
on at most `deg_Y C` lines, and each reduced factor has at most `h (h - 1)` excluded lines
(`card_excludedLines_le`).

`card_excSet_le_nAff'` and `card_foldBad_le_nAff'`: the affine MCA count and the fold round's
escape count, with no hypothesis beyond admissibility.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

section

section L43

open Classical in
/-- The lines on which a nonzero `c(X, Y) ∈ L[X][Y]` vanishes: at most `deg_Y c`. -/
theorem card_lines_le {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {c : L[X][X]} (hc : c ≠ 0) :
    (univ.filter fun ab : F × F ↦
      c.eval (C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X) = 0).card ≤ c.natDegree := by
  classical
  let line : F × F → L[X] := fun ab ↦ C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X
  calc _ ≤ c.roots.toFinset.card := by
        refine card_le_card_of_injOn line (fun ab hab ↦ ?_) fun ab _ ab' _ heq ↦ ?_
        · rw [mem_coe, Multiset.mem_toFinset, mem_roots hc]
          exact (mem_filter.mp hab).2
        · have c0 := congrArg (AddMonoidAlgebra.coeff · 0) heq
          have c1 := congrArg (AddMonoidAlgebra.coeff · 1) heq
          simp only [line, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, mul_zero, add_zero,
            mul_one, coeff_C, one_ne_zero, ↓reduceIte, zero_add] at c0 c1
          exact Prod.ext ((algebraMap F L).injective c0) ((algebraMap F L).injective c1)
    _ ≤ c.roots.card := Multiset.toFinset_card_le _
    _ ≤ c.natDegree := card_roots' c

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **[CWYZ26, Lemma 4.3]** over the algebraic closure of a finite field. -/
theorem lemma43 (D M : ℕ) : Lemma43 F p D M := by
  classical
  intro Q hQ hsupp
  set L := AlgebraicClosure F
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  -- Factors.
  set nf := UniqueFactorizationMonoid.factors Q
  set s := nf.toFinset
  have hirr : ∀ q ∈ s, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
  have hne : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ (hirr q hq).ne_zero
  have hassoc := UniqueFactorizationMonoid.factors_prod hQ
  have hsdvd : ∏ q ∈ s, q ∣ Q := by
    have h1 : ∏ q ∈ s, q ∣ nf.prod := by
      rw [prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.map_id']
      exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le nf)
    exact h1.trans hassoc.dvd
  set sZ := s.filter fun q ↦ MvPolynomial.degreeOf 2 q = 0
  set sP := s.filter fun q ↦ ¬ MvPolynomial.degreeOf 2 q = 0
  have hred : ∀ q ∈ sP, ∃ (R : MvPolynomial (Fin 3) L) (κ : ℕ), Irreducible R ∧
      MvPolynomial.pderiv 2 R ≠ 0 ∧ 1 ≤ yzDeg R ∧ yzDeg R ≤ yzDeg q ∧
      p ^ κ ≤ MvPolynomial.degreeOf 2 q ∧
      ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] q = 0 →
        ∀ α' β' : L, α' ^ p ^ κ = α → β' ^ p ^ κ = β →
          MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ)] R = 0 := by
    intro q hq
    obtain ⟨hqs, hq0⟩ := mem_filter.mp hq
    exact exists_reducedFactor q (hirr q hqs) (Nat.pos_of_ne_zero hq0)
  choose! Rf κf hRirr hRd hR1 hRle hκ hcov using hred
  set r := sP.card
  set eq := sP.equivFin
  -- The `Z`-free part.
  set Cf := ∏ q ∈ sZ, q
  have hCf0 : Cf ≠ 0 := prod_ne_zero_iff.mpr fun q hq ↦ hne q (mem_filter.mp hq).1
  have hCfZ : MvPolynomial.degreeOf 2 Cf = 0 := by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le 2 _ _).trans ?_)
    exact (sum_eq_zero fun q hq ↦ (mem_filter.mp hq).2).le
  set c0 := (trivEquiv L Cf).coeff 0
  have hCt : trivEquiv L Cf = C c0 := by
    refine eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr ?_)
    refine degree_le_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
    ext j k
    have h := coeff_trivEquiv Cf (tri k j i)
    simp only [tri_zero, tri_one, tri_two] at h
    rw [h]
    simp only [coeff_zero]
    by_contra hc
    have := MvPolynomial.monomial_le_degreeOf 2 (MvPolynomial.mem_support_iff.mpr hc)
    simp only [tri_two] at this
    have : 0 < i := hi
    omega
  have hc0 : c0 ≠ 0 := fun h ↦ hCf0 ((trivEquiv L).injective (by rw [hCt, h, C_0, map_zero]))
  have hCeval (y z : L[X]) : MvPolynomial.aeval ![X, y, z] Cf = c0.eval y := by
    rw [← trivEval_trivEquiv, hCt, trivEval_X_eq]; simp only [map_C, coe_evalRingHom, eval_C]
  set cpoly : MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] Cf
  have hcpoly (y : L[X]) : MvPolynomial.aeval ![X, y] cpoly = c0.eval y := by
    have : MvPolynomial.aeval ![X, y] cpoly = MvPolynomial.aeval ![X, y, 0] Cf := by
      have hf : (fun i ↦ MvPolynomial.aeval ![X, y]
          (![MvPolynomial.X 0, MvPolynomial.X 1, 0] i : MvPolynomial (Fin 2) L)) = ![X, y, 0] := by
        funext i; fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
            Fin.zero_eta, Matrix.cons_val_zero, MvPolynomial.aeval_X, Fin.mk_one,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceFinMk, Matrix.cons_val,
            map_zero]
      rw [show cpoly = MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] Cf from rfl,
        ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
    rw [this, hCeval]
  have hcY : c0.natDegree ≤ yzDeg Cf := by
    have := add_natDegree_coeff_le Cf 0 (by rw [hCt, coeff_C_zero]; exact hc0)
    simpa only [ge_iff_le, zero_add, c0] using this
  -- Degree bookkeeping.
  have hQD : yzDeg Q ≤ D := yzDeg_le_iff.mpr fun m hm ↦ (hsupp m hm).1
  have hQM : MvPolynomial.degreeOf 2 Q ≤ M := by
    rw [MvPolynomial.degreeOf_le_iff]; exact fun m hm ↦ (hsupp m hm).2
  have hdegZ : ∀ q ∈ s, MvPolynomial.degreeOf 2 q ≤ MvPolynomial.degreeOf 2 Q := by
    intro q hq
    obtain ⟨c, hc⟩ := (dvd_prod_of_mem (fun q ↦ q) hq).trans hsdvd
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hQ hc
    rw [hc, MvPolynomial.degreeOf_mul_eq (hne q hq) hc0]
    omega
  have hsum : yzDeg Cf + ∑ q ∈ sP, yzDeg q ≤ D := by
    rw [yzDeg_prod _ _ fun q hq ↦ hne q (mem_filter.mp hq).1, sum_filter_add_sum_filter_not,
      ← yzDeg_prod _ _ hne]
    exact (yzDeg_le_of_dvd hsdvd hQ).trans hQD
  refine ⟨{
    r := r
    R := fun i ↦ Rf (eq.symm i)
    κ := fun i ↦ κf (eq.symm i)
    h := fun i ↦ yzDeg (Rf (eq.symm i))
    cpoly := cpoly
    cY := c0.natDegree
    deg_R := fun i m hm ↦ le_yzDeg hm
    one_le_h := fun i ↦ hR1 _ (eq.symm i).2
    e_le := fun i ↦ ((hκ _ (eq.symm i).2).trans (hdegZ _ (mem_filter.mp (eq.symm i).2).1)).trans
      hQM
    deg_sum := ?_
    cover := ?_
    card_line := ?_
    card_excluded := fun i ↦ card_excludedLines_le _ (hRirr _ (eq.symm i).2)
      (hRd _ (eq.symm i).2) _ }⟩
  · calc c0.natDegree + ∑ i, yzDeg (Rf (eq.symm i))
        ≤ yzDeg Cf + ∑ q ∈ sP, yzDeg q := by
          refine add_le_add hcY ?_
          rw [Equiv.sum_comp eq.symm (fun x ↦ yzDeg (Rf x)), ← sum_coe_sort sP]
          exact sum_le_sum fun x _ ↦ hRle _ x.2
      _ ≤ D := hsum
  · intro α β P hQP
    -- Some factor vanishes along the line.
    obtain ⟨u, hu⟩ := hassoc
    have hprod : MvPolynomial.aeval ![X, C α + C β * X, P] nf.prod = 0 := by
      have := congrArg (MvPolynomial.aeval ![X, C α + C β * X, P]) hu
      rw [map_mul, hQP] at this
      exact (mul_eq_zero.mp this).resolve_right (u.isUnit.map _).ne_zero
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨q, hqnf, hq0⟩ := hprod
    have hqs : q ∈ s := Multiset.mem_toFinset.mpr hqnf
    by_cases hZq : MvPolynomial.degreeOf 2 q = 0
    · left
      rw [hcpoly, ← hCeval _ P, map_prod]
      exact prod_eq_zero (mem_filter.mpr ⟨hqs, hZq⟩) hq0
    · right
      have hqP : q ∈ sP := mem_filter.mpr ⟨hqs, hZq⟩
      refine ⟨eq ⟨q, hqP⟩, (iterateFrobeniusEquiv L p (κf q)).symm α,
        (iterateFrobeniusEquiv L p (κf q)).symm β, ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β
      · simp only [Equiv.symm_apply_apply]
        exact hcov q hqP α β P hq0 _ _ ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α)
          ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β)
  · simp only [hcpoly]
    exact card_lines_le hc0

end L43

section Final

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **Affine MCA, counting form, unconditional** (Annex B, `thm:mca-affine`). -/
theorem card_excSet_le_nAff' (p : ℕ) [Fact p.Prime] [CharP F p] (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B :=
  card_excSet_le_nAff_of_lemma43 dom hadm (lemma43 (p := p) D _) f g

/-- **One affine fold round, unconditional** (Annex B, `lem:fold-list`, counting form). -/
theorem card_foldBad_le_nAff' [DecidableEq F] (p : ℕ) [Fact p.Prime] [CharP F p] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) :=
  card_foldBad_le_nAff_of_lemma43 dom f g hgap hadm (lemma43 (p := p) D _) Λ₀ Λ₁ c hviol
    u₀ v c₀ c₁

end Final

end

end LeanVM.Protocol.Whir.AffineCombiner
