import Lvm6AffPolyHensel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import PackedBundle0054
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Tower

section ScopeLvm6AffHensel
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerHensel.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`, ArkLib `Data.Polynomial.*` -> `Lvm6AffPoly*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerHensel

  Hensel lifting with cleared denominators ([CWYZ26], Lemma 3.11): ArkLib's universal
  numerators are the Taylor coefficients of every simple root, and have degree at most
  `1 + (2n - 1)(h - 1)`. Candidate for ArkLib.
-/














/-!
# Hensel numerators

Let `Rs : A[W][U]` be a polynomial in a root increment `U` (outer variable) with coefficients in
`A[W]`, `W` a parameter increment, and write `A_{a,b}` for the coefficient of `W^a U^b` and
`s = A_{0,1}` for the separant. ArkLib's `Polynomial.UniversalHenselNumerator.numerators Rs s d`
(`N_n`) is the recurrence `N_n = -Σ_{a ≤ n, b ≤ d} A_{a,b} s^(2a+b-2) [w^(n-a)] (Σ_{1 ≤ i < n} N_i w^i)^b`.
It is [CWYZ26], Lemma 3.11, after the substitution `W = s² w`, `U = s ε(w)`, which
clears every denominator: a root `E(W) = Σ e_i W^i` of `Rs(W, E(W)) = 0` gives
`ε(w) = E(s² w)/s`, `ε_i = e_i s^(2i-1)`.

* `eq_numerators_of_root` (correctness, over a field): if `s ≠ 0`, `deg_U Rs ≤ d`, `1 ≤ d`,
  `ε(0) = 0` and `Rs(s² w, s ε(w)) = 0`, then `ε_n = N_n` for every `n ≥ 1`.
* `totalDegree_numerators_le` (degrees, coefficients in `MvPolynomial σ K`): if
  `deg A_{a,b} + b ≤ h` for `b ≤ d`, `deg s ≤ h - 1`, `d ≤ h` and `1 ≤ h`, then
  `deg N_n ≤ 1 + (2n - 1)(h - 1)`, the bound of Lemma 3.11.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial Polynomial.UniversalHenselNumerator

section

/-! ## Correctness -/

section Correctness

variable {K : Type*} [Field K]

/-- Scaling the variable scales the coefficients: `(p (c X))_a = c^a p_a`. -/
theorem coeff_comp_C_mul_X (p : K[X]) (c : K) (a : ℕ) :
    (p.comp (C c * X)).coeff a = c ^ a * p.coeff a := by
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (by simp_all only [mem_range, Order.lt_add_one_iff, not_le]),
      mul_zero]

/-- Two polynomials without constant term that agree below `n` have equal `b`-th powers below
`n + b - 1`. -/
theorem coeff_pow_eq_of_agree {ε π : K[X]} (hε : ε.coeff 0 = 0) (hπ : π.coeff 0 = 0) {n : ℕ}
    (hagree : ∀ i < n, ε.coeff i = π.coeff i) {b m : ℕ} (hb : 1 ≤ b) (hm : m + 1 < n + b) :
    (ε ^ b).coeff m = (π ^ b).coeff m := by
  have hX : X ∣ ε := X_dvd_iff.mpr hε
  have hX' : X ∣ π := X_dvd_iff.mpr hπ
  have hdiff : X ^ n ∣ ε - π := X_pow_dvd_iff.mpr fun i hi ↦ by
    rw [coeff_sub, hagree i hi, sub_self]
  have hgeom : X ^ (b - 1) ∣ ∑ i ∈ range b, ε ^ i * π ^ (b - 1 - i) := dvd_sum fun i hi ↦ by
    have hi := mem_range.mp hi
    have hsplit : (X : K[X]) ^ (b - 1) = X ^ i * X ^ (b - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hX i) (pow_dvd_pow_of_dvd hX' _)
  have hdvd : X ^ (n + (b - 1)) ∣ ε ^ b - π ^ b := by
    have := mul_dvd_mul hgeom hdiff
    rwa [← pow_add, add_comm (b - 1), geom_sum₂_mul] at this
  have := (X_pow_dvd_iff.mp hdvd) m (by omega)
  rwa [coeff_sub, sub_eq_zero] at this

/-- The coefficients of `Rs(s² w, s ε(w))`. -/
theorem coeff_eval_scaled (Rs : Polynomial K[X]) (s : K) {d : ℕ} (hd : Rs.natDegree ≤ d)
    (ε : K[X]) (n : ℕ) :
    ((Rs.map (compRingHom (C (s ^ 2) * X))).eval (C s * ε)).coeff n =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (d + 1),
        (Rs.coeff b).coeff a * s ^ (2 * a + b) * (ε ^ b).coeff (n - a) := by
  rw [eval_eq_sum_range' (n := d + 1) (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_of_le hd)),
    finsetSum_coeff, sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [coeff_map, coe_compRingHom, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [coeff_comp_C_mul_X, mul_pow, ← C_pow, coeff_C_mul]
  ring

/-- **Correctness of the Hensel numerators** ([CWYZ26, Lemma 3.11], uniqueness): if
`s = A_{0,1} ≠ 0` and `ε` without constant term satisfies `Rs(s² w, s ε(w)) = 0`, then
`ε_n = N_n` for every `n ≥ 1`. -/
theorem eq_numerators_of_root (Rs : Polynomial K[X]) (s : K) (hs : s ≠ 0)
    (h01 : (Rs.coeff 1).coeff 0 = s) {d : ℕ} (hd : Rs.natDegree ≤ d) (hd1 : 1 ≤ d)
    (ε : K[X]) (hε0 : ε.coeff 0 = 0)
    (hroot : (Rs.map (compRingHom (C (s ^ 2) * X))).eval (C s * ε) = 0) :
    ∀ n, 1 ≤ n → ε.coeff n = numerators Rs s d n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  set prior : ℕ → K := fun i ↦ if i ≤ t then numerators Rs s d i else 0
  set π := positivePrefix prior (t + 1)
  have hπ0 : π.coeff 0 = 0 := by simp only [positivePrefix_coeff, lt_self_iff_false,
      lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, and_true, ↓reduceIte, π]
  have hagree : ∀ i < t + 1, ε.coeff i = π.coeff i := by
    intro i hi
    rw [positivePrefix_coeff]
    by_cases hi0 : i = 0
    · simp only [hi0, hε0, lt_self_iff_false, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le,
        and_true, ↓reduceIte]
    · have hc : 0 < i ∧ i < t + 1 := ⟨by omega, hi⟩
      have hit : i ≤ t := by omega
      simp only [hc, hit, prior, and_self, ↓reduceIte]
      exact ih i hi (by omega)
  -- Termwise: `A s^(2a+b) (ε^b)_(n-a) = s² (A s^(2a+b-2) (π^b)_(n-a)) + [a = 0, b = 1] s² ε_n`.
  have hterm : ∀ a ∈ range (t + 1 + 1), ∀ b ∈ range (d + 1),
      (Rs.coeff b).coeff a * s ^ (2 * a + b) * (ε ^ b).coeff (t + 1 - a) =
        s ^ 2 * residualTerm Rs s (t + 1) a b prior +
          if a = 0 ∧ b = 1 then s ^ 2 * ε.coeff (t + 1) else 0 := by
    intro a _ b _
    simp only [residualTerm]
    by_cases h0 : a = 0 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [and_self, ↓reduceIte, Nat.sub_zero, pow_one, h01, positivePrefix_coeff_self]
      ring
    · simp only [h0, ↓reduceIte, add_zero]
      by_cases hab : 2 ≤ 2 * a + b
      · have hcoeff : (ε ^ b).coeff (t + 1 - a) = (π ^ b).coeff (t + 1 - a) := by
          rcases Nat.eq_zero_or_pos b with hb | hb
          · subst hb; simp only [pow_zero]
          · exact coeff_pow_eq_of_agree hε0 hπ0 hagree hb (by omega)
        have hp : s ^ (2 * a + b) = s ^ 2 * s ^ (2 * a + b - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hcoeff, hp]
        ring
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha hb
        simp only [mul_zero, add_zero, pow_zero, mul_one, tsub_zero, coeff_one, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, zero_tsub]
  have hsum := coeff_eval_scaled Rs s hd ε (t + 1)
  rw [hroot, coeff_zero, sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hterm a ha b hb] at hsum
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hite : ∑ a ∈ range (t + 1 + 1), ∑ b ∈ range (d + 1),
      (if a = 0 ∧ b = 1 then s ^ 2 * ε.coeff (t + 1) else 0) = s ^ 2 * ε.coeff (t + 1) := by
    rw [sum_eq_single 0 (fun a _ ha ↦ sum_eq_zero fun b _ ↦ by simp only [ha, false_and,
        ↓reduceIte]) (by simp),
      sum_eq_single 1 (fun b _ hb ↦ by simp only [hb, and_false,
          ↓reduceIte]) (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
    simp only [and_self, ↓reduceIte]
  rw [hite] at hsum
  have hN : numerators Rs s d (t + 1) =
      -∑ a ∈ range (t + 1 + 1), ∑ b ∈ range (d + 1), residualTerm Rs s (t + 1) a b prior := by
    rw [numerators_succ, numeratorStep]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [hN]
  have : s ^ 2 * (ε.coeff (t + 1) + ∑ a ∈ range (t + 1 + 1), ∑ b ∈ range (d + 1),
      residualTerm Rs s (t + 1) a b prior) = 0 := by linear_combination -hsum
  have := (mul_eq_zero.mp this).resolve_left hs2
  linear_combination this

end Correctness

/-! ## Degrees -/

section Degrees

variable {σ K : Type*} [Field K]

/-- The coefficients of a power of a prefix without constant term: a nonzero coefficient at `m`
of `π^b` has `b ≤ m` and degree at most `b + (2m - b)(h - 1)`, when every nonzero coefficient
`π_i` has `1 ≤ i` and degree at most `1 + (2i - 1)(h - 1)`. -/
theorem totalDegree_coeff_pow_le (π : Polynomial (MvPolynomial σ K)) (h : ℕ)
    (hπ : ∀ i, π.coeff i ≠ 0 → 1 ≤ i ∧ (π.coeff i).totalDegree ≤ 1 + (2 * i - 1) * (h - 1))
    (b : ℕ) : ∀ m, (π ^ b).coeff m ≠ 0 →
      b ≤ m ∧ ((π ^ b).coeff m).totalDegree ≤ b + (2 * m - b) * (h - 1) := by
  induction b with
  | zero =>
    intro m hm
    rw [pow_zero, coeff_one] at hm ⊢
    split_ifs at hm with h0
    · subst h0; simp only [Std.le_refl, ↓reduceIte, MvPolynomial.totalDegree_one, mul_zero,
        tsub_self, zero_mul, add_zero, and_self]
    · exact absurd rfl hm
  | succ b ih =>
    intro m hm
    rw [pow_succ, coeff_mul] at hm ⊢
    -- Every nonzero term `(π^b)_i π_j` has `b ≤ i`, `1 ≤ j` and the degree bound.
    have hterm : ∀ x ∈ antidiagonal m, (π ^ b).coeff x.1 * π.coeff x.2 ≠ 0 →
        b + 1 ≤ m ∧ ((π ^ b).coeff x.1 * π.coeff x.2).totalDegree ≤
          b + 1 + (2 * m - (b + 1)) * (h - 1) := by
      intro x hx hne
      have hx := mem_antidiagonal.mp hx
      obtain ⟨hb, hdb⟩ := ih x.1 (left_ne_zero_of_mul hne)
      obtain ⟨hj, hdj⟩ := hπ x.2 (right_ne_zero_of_mul hne)
      refine ⟨by omega, (MvPolynomial.totalDegree_mul _ _).trans ?_⟩
      have harith : (2 * x.1 - b) + (2 * x.2 - 1) = 2 * m - (b + 1) := by clear hdb hdj; omega
      calc _ ≤ b + (2 * x.1 - b) * (h - 1) + (1 + (2 * x.2 - 1) * (h - 1)) := add_le_add hdb hdj
        _ = b + 1 + ((2 * x.1 - b) + (2 * x.2 - 1)) * (h - 1) := by ring
        _ = _ := by rw [harith]
    obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hm
    refine ⟨(hterm x hx hne).1, (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun y hy ↦ ?_)⟩
    by_cases hy0 : (π ^ b).coeff y.1 * π.coeff y.2 = 0
    · rw [hy0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · exact (hterm y hy hy0).2

/-- **Degree of the Hensel numerators** ([CWYZ26, Lemma 3.11]): if `deg A_{a,b} + b ≤ h` for
`b ≤ d`,
`deg s ≤ h - 1`, `d ≤ h` and `1 ≤ h`, then `deg N_n ≤ 1 + (2n - 1)(h - 1)` for `n ≥ 1`. -/
theorem totalDegree_numerators_le (Rs : Polynomial (Polynomial (MvPolynomial σ K)))
    (s : MvPolynomial σ K) {d h : ℕ} (hdh : d ≤ h)
    (hA : ∀ a b, b ≤ d → ((Rs.coeff b).coeff a).totalDegree + b ≤ h)
    (hs : s.totalDegree ≤ h - 1) :
    ∀ n, 1 ≤ n → (numerators Rs s d n).totalDegree ≤ 1 + (2 * n - 1) * (h - 1) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  set prior : ℕ → MvPolynomial σ K := fun i ↦ if i ≤ t then numerators Rs s d i else 0
  set π := positivePrefix prior (t + 1)
  have hπ : ∀ i, π.coeff i ≠ 0 → 1 ≤ i ∧ (π.coeff i).totalDegree ≤ 1 + (2 * i - 1) * (h - 1) := by
    intro i hi
    rw [positivePrefix_coeff] at hi ⊢
    split_ifs at hi ⊢ with hc
    · simp only [prior, show i ≤ t by omega, ↓reduceIte] at hi ⊢
      exact ⟨hc.1, ih i (by omega) hc.1⟩
    · exact absurd rfl hi
  rw [numerators_succ, numeratorStep, MvPolynomial.totalDegree_neg]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb ↦ ?_)
  have ha := mem_range.mp ha
  have hb := mem_range.mp hb
  simp only [residualTerm]
  by_cases hz : (π ^ b).coeff (t + 1 - a) = 0
  · rw [hz, mul_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  obtain ⟨hbm, hdeg⟩ := totalDegree_coeff_pow_le π h hπ b _ hz
  -- `2a + b ≥ 2`: the terms `(0, 0)` and `(0, 1)` vanish.
  have hab : 2 ≤ 2 * a + b := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      rcases Nat.lt_or_ge b 2 with hb2 | hb2
      · interval_cases b
        · simp only [pow_zero, tsub_zero, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, not_true_eq_false] at hz
        · exact absurd (by simp only [pow_one, tsub_zero, positivePrefix_coeff_self, π]) hz
      · omega
    · omega
  have hAb := hA a b (by omega)
  calc ((Rs.coeff b).coeff a * s ^ (2 * a + b - 2) * (π ^ b).coeff (t + 1 - a)).totalDegree
      ≤ (h - b) + (2 * a + b - 2) * (h - 1) + (b + (2 * (t + 1 - a) - b) * (h - 1)) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ hdeg)
        refine (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (show ((Rs.coeff b).coeff a).totalDegree ≤ h - b by omega) ?_)
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hs)
    _ = h + ((2 * a + b - 2) + (2 * (t + 1 - a) - b)) * (h - 1) := by
        have : h - b + b = h := by omega
        rw [add_mul]; omega
    _ ≤ 1 + (2 * (t + 1) - 1) * (h - 1) := by
        rw [show (2 * a + b - 2) + (2 * (t + 1 - a) - b) = 2 * (t + 1) - 2 by omega]
        rcases Nat.eq_zero_or_pos (h - 1) with h1 | h1
        · rw [h1]; simp only [mul_zero, add_zero]; omega
        · have : h = (h - 1) + 1 := by omega
          rw [show 2 * (t + 1) - 1 = (2 * (t + 1) - 2) + 1 by omega, add_mul, one_mul]
          omega

end Degrees

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffHensel

section ScopeLvm6AffChart
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerChart.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerChart

  The Taylor chart of a factor `R(X, Y, Z)` at the transcendental center `T₀`: the shifted
  polynomial `R(T₀ + W, Y + V W, Z + U)` over `L(T₀)[Y, V, Z]`, its coefficient degrees, and its
  specializations. Candidate for ArkLib.
-/






/-!
# The chart of a factor

[CWYZ26], Claim 4.9, in the coordinates of its proof: for `R ∈ L[X, Y, Z]`, the center
is the indeterminate `T₀` of `K₀ = L(T₀)`, and the chart ring is `K₀[Y, V, Z]` (`ChartRing L`,
variables `0, 1, 2`). The shifted polynomial `chartRs R = R(T₀ + W, Y + V W, Z + U)` lies in
`ChartRing[W][U]`, with `U` outer; `chartA R a b` is its coefficient of `W^a U^b`.

* `goodDeg_chartRs`: if every monomial `X^i Y^t Z^j` of `R` has `t + j ≤ h`, a nonzero
  `A_{a,b}` has `deg A_{a,b} + b ≤ h` (degrees in `Y, V, Z`), so the hypotheses of
  `totalDegree_numerators_le` hold with `d = h`.
* `map_chartRs`: at a point `y`, `chartRs R` specializes to `R(T₀ + W, y₀ + y₁ W, y₂ + U)`.
* `coeff_aeval_add_X`: the coefficients of `U⁰` and `U¹` in `R(c₀, c₁, c₂ + U)` are `R(c)` and
  `∂_Z R(c)`, so the separant `A_{0,1}` is `∂_Z R(T₀, Y, Z)`.
* `chartA_zero_one_eq_zero`: if the hypersurface `A_{0,0} = R(T₀, Y, Z)` vanishes identically,
  so does the separant.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

-- The affine chart uses only the canonical maps from constants and from polynomials.
namespace RatFunc

variable {K : Type*} [Field K]

noncomputable def C : K →+* RatFunc K := algebraMap K (RatFunc K)
noncomputable def X : RatFunc K := algebraMap K[X] (RatFunc K) Polynomial.X

theorem algebraMap_eq_C : algebraMap K (RatFunc K) = C := rfl
theorem algebraMap_C (a : K) : algebraMap K[X] (RatFunc K) (Polynomial.C a) = C a := rfl
theorem algebraMap_X : algebraMap K[X] (RatFunc K) Polynomial.X = X := rfl

end RatFunc

section

variable {L : Type*} [Field L]

/-- The chart ring `L(T₀)[Y, V, Z]`. -/
abbrev ChartRing (L : Type*) [Field L] := MvPolynomial (Fin 3) (RatFunc L)

/-- The substitution `X ↦ T₀ + W`, `Y ↦ Y + V W`, `Z ↦ Z + U`. -/
noncomputable def chartSubst : Fin 3 → Polynomial (Polynomial (ChartRing L)) :=
  ![C (C (MvPolynomial.C RatFunc.X) + X), C (C (MvPolynomial.X 0) + C (MvPolynomial.X 1) * X),
    C (C (MvPolynomial.X 2)) + X]

/-- **The shifted polynomial** `R(T₀ + W, Y + V W, Z + U)`. -/
noncomputable def chartRs (R : MvPolynomial (Fin 3) L) : Polynomial (Polynomial (ChartRing L)) :=
  MvPolynomial.aeval chartSubst R

/-- The coefficient `A_{a,b}` of `W^a U^b`. -/
noncomputable def chartA (R : MvPolynomial (Fin 3) L) (a b : ℕ) : ChartRing L :=
  ((chartRs R).coeff b).coeff a

/-! ## A ring hom through `aeval` -/

/-- A ring hom compatible with the structure maps from `L` commutes with `aeval`. -/
theorem map_aeval_of_comm {S S' : Type*} [CommRing S] [CommRing S'] [Algebra L S]
    [Algebra L S'] (φ : S →+* S') (hφ : ∀ c : L, φ (algebraMap L S c) = algebraMap L S' c)
    {σ : Type*} (f : σ → S) (R : MvPolynomial σ L) :
    φ (MvPolynomial.aeval f R) = MvPolynomial.aeval (fun i ↦ φ (f i)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [hφ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- `map_aeval_of_comm` with the image of the substitution given. -/
theorem map_aeval_eq {S S' : Type*} [CommRing S] [CommRing S'] [Algebra L S] [Algebra L S']
    (φ : S →+* S') (hφ : ∀ c : L, φ (algebraMap L S c) = algebraMap L S' c) {σ : Type*}
    (f : σ → S) (g : σ → S') (hfg : ∀ i, φ (f i) = g i) (R : MvPolynomial σ L) :
    φ (MvPolynomial.aeval f R) = MvPolynomial.aeval g R := by
  rw [map_aeval_of_comm φ hφ, show (fun i ↦ φ (f i)) = g from funext hfg]

/-! ## Degrees -/

section Degrees

/-- Every coefficient of `p ∈ ChartRing[W]` has degree at most `w`. -/
def InnerDeg (p : Polynomial (ChartRing L)) (w : ℕ) : Prop := ∀ a, (p.coeff a).totalDegree ≤ w

/-- A nonzero coefficient `A_{a,b}` of `Φ` has `deg A_{a,b} + b ≤ w`. -/
def GoodDeg (Φ : Polynomial (Polynomial (ChartRing L))) (w : ℕ) : Prop :=
  ∀ a b, (Φ.coeff b).coeff a ≠ 0 → ((Φ.coeff b).coeff a).totalDegree + b ≤ w

/-- The degree of a nonzero sum, plus `b`, from its nonzero terms. -/
theorem totalDegree_sum_add_le {ι σ R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {b w : ℕ} (hne : ∑ i ∈ s, f i ≠ 0)
    (hf : ∀ i ∈ s, f i ≠ 0 → (f i).totalDegree + b ≤ w) :
    (∑ i ∈ s, f i).totalDegree + b ≤ w := by
  obtain ⟨i₀, hi₀, h₀⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hbw : b ≤ w := le_trans (Nat.le_add_left _ _) (hf i₀ hi₀ h₀)
  have : (∑ i ∈ s, f i).totalDegree ≤ w - b := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    by_cases hz : f i = 0
    · rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · have := hf i hi hz; omega
  omega

theorem InnerDeg.add {p q : Polynomial (ChartRing L)} {w : ℕ} (hp : InnerDeg p w)
    (hq : InnerDeg q w) : InnerDeg (p + q) w := fun a ↦ by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp a) (hq a))

theorem innerDeg_C {x : ChartRing L} {w : ℕ} (hx : x.totalDegree ≤ w) : InnerDeg (C x) w :=
  fun a ↦ by
    rw [coeff_C]; split_ifs
    · exact hx
    · simp

theorem innerDeg_C_mul_X {x : ChartRing L} {w : ℕ} (hx : x.totalDegree ≤ w) :
    InnerDeg (C x * X) w := fun a ↦ by
  rw [coeff_C_mul_X]; split_ifs
  · exact hx
  · simp

theorem innerDeg_X : InnerDeg (X : Polynomial (ChartRing L)) 0 := fun a ↦ by
  rw [coeff_X]; split_ifs <;> simp

theorem GoodDeg.mono {Φ : Polynomial (Polynomial (ChartRing L))} {w w' : ℕ} (h : GoodDeg Φ w)
    (hw : w ≤ w') : GoodDeg Φ w' := fun a b hne ↦ (h a b hne).trans hw

theorem GoodDeg.add {Φ Ψ : Polynomial (Polynomial (ChartRing L))} {w : ℕ} (hΦ : GoodDeg Φ w)
    (hΨ : GoodDeg Ψ w) : GoodDeg (Φ + Ψ) w := by
  intro a b hne
  rw [coeff_add, coeff_add] at hne ⊢
  by_cases h1 : (Φ.coeff b).coeff a = 0
  · rw [h1, zero_add] at hne ⊢; exact hΨ a b hne
  by_cases h2 : (Ψ.coeff b).coeff a = 0
  · rw [h2, add_zero] at hne ⊢; exact hΦ a b hne
  have e1 := hΦ a b h1
  have e2 := hΨ a b h2
  have e3 := MvPolynomial.totalDegree_add ((Φ.coeff b).coeff a) ((Ψ.coeff b).coeff a)
  omega

theorem goodDeg_C {p : Polynomial (ChartRing L)} {w : ℕ} (hp : InnerDeg p w) :
    GoodDeg (C p) w := by
  intro a b hne
  rw [coeff_C] at hne ⊢
  split_ifs at hne ⊢ with hb
  · subst hb; simpa using hp a
  · simp at hne

theorem goodDeg_X : GoodDeg (X : Polynomial (Polynomial (ChartRing L))) 1 := by
  intro a b hne
  rw [coeff_X] at hne ⊢
  split_ifs at hne ⊢ with hb
  · subst hb
    rw [coeff_one] at hne ⊢
    split_ifs at hne ⊢ <;> simp_all
  · simp at hne

theorem GoodDeg.mul {Φ Ψ : Polynomial (Polynomial (ChartRing L))} {w₁ w₂ : ℕ}
    (hΦ : GoodDeg Φ w₁) (hΨ : GoodDeg Ψ w₂) : GoodDeg (Φ * Ψ) (w₁ + w₂) := by
  intro a b hne
  rw [coeff_mul, finsetSum_coeff] at hne ⊢
  refine totalDegree_sum_add_le _ _ hne fun x hx hxne ↦ ?_
  have hx := mem_antidiagonal.mp hx
  rw [coeff_mul] at hxne ⊢
  have : b = x.1 + x.2 := hx.symm
  rw [this]
  refine totalDegree_sum_add_le _ _ hxne fun y _ hyne ↦ ?_
  have h1 := hΦ y.1 x.1 (left_ne_zero_of_mul hyne)
  have h2 := hΨ y.2 x.2 (right_ne_zero_of_mul hyne)
  have := MvPolynomial.totalDegree_mul ((Φ.coeff x.1).coeff y.1) ((Ψ.coeff x.2).coeff y.2)
  omega

theorem goodDeg_one : GoodDeg (1 : Polynomial (Polynomial (ChartRing L))) 0 :=
  goodDeg_C (innerDeg_C (by simp))

theorem GoodDeg.pow {Φ : Polynomial (Polynomial (ChartRing L))} {w : ℕ} (hΦ : GoodDeg Φ w)
    (n : ℕ) : GoodDeg (Φ ^ n) (n * w) := by
  induction n with
  | zero => simpa using goodDeg_one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hΦ

theorem goodDeg_chartSubst_zero : GoodDeg (chartSubst (L := L) 0) 0 :=
  goodDeg_C ((innerDeg_C (by simp)).add (by simpa using innerDeg_X))

theorem goodDeg_chartSubst_one : GoodDeg (chartSubst (L := L) 1) 1 :=
  goodDeg_C ((innerDeg_C (by simp)).add (innerDeg_C_mul_X (by simp)))

theorem goodDeg_chartSubst_two : GoodDeg (chartSubst (L := L) 2) 1 :=
  (goodDeg_C (innerDeg_C (by simp))).add goodDeg_X

/-- **Coefficient degrees of the chart**: if every monomial `X^i Y^t Z^j` of `R` has
`t + j ≤ h`, then `deg A_{a,b} + b ≤ h` for every nonzero `A_{a,b}`. -/
theorem goodDeg_chartRs (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) : GoodDeg (chartRs R) h := by
  classical
  rw [chartRs, R.as_sum, map_sum]
  intro a b hne
  rw [finsetSum_coeff, finsetSum_coeff] at hne ⊢
  refine totalDegree_sum_add_le _ _ hne fun m hm hmne ↦ ?_
  have hterm : GoodDeg (MvPolynomial.aeval (chartSubst (L := L)) (MvPolynomial.monomial m (R.coeff m)))
      (m 1 + m 2) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    have hc : GoodDeg (algebraMap L (Polynomial (Polynomial (ChartRing L))) (R.coeff m)) 0 := by
      rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_apply]
      exact goodDeg_C (innerDeg_C (by simp))
    have := ((hc.mul (goodDeg_chartSubst_zero.pow (m 0))).mul
      (goodDeg_chartSubst_one.pow (m 1))).mul (goodDeg_chartSubst_two.pow (m 2))
    simpa only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, RatFunc.algebraMap_eq_C,
        Fin.isValue, mul_assoc, mul_zero, add_zero, mul_one, zero_add] using this
  exact (hterm.mono (hR m hm)) a b hmne

/-- The outer degree of the chart is at most `h`. -/
theorem natDegree_chartRs_le (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) : (chartRs R).natDegree ≤ h := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb ↦ ?_
  apply Polynomial.ext
  intro a
  by_contra hne
  have := goodDeg_chartRs R hR a b hne
  have hbh : b ≤ h := by omega
  exact absurd hb (not_lt.mpr (by exact_mod_cast hbh))

/-- The Hensel hypotheses: `deg A_{a,b} + b ≤ h` for `b ≤ h`. -/
theorem chartA_totalDegree_le (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (a b : ℕ) (hb : b ≤ h) :
    (chartA R a b).totalDegree + b ≤ h := by
  by_cases hz : chartA R a b = 0
  · rw [hz, MvPolynomial.totalDegree_zero]; omega
  · exact goodDeg_chartRs R hR a b hz

end Degrees

/-! ## Specialization -/

section Specialization

variable {K' : Type*} [Field K'] [Algebra (RatFunc L) K'] [Algebra L K']
  [IsScalarTower L (RatFunc L) K']

/-- **The chart at a point** `y`: `R(T₀ + W, y₀ + y₁ W, y₂ + U)`. -/
theorem map_chartRs (R : MvPolynomial (Fin 3) L) (y : Fin 3 → K') :
    (chartRs R).map (mapRingHom (MvPolynomial.aeval y).toRingHom) =
      MvPolynomial.aeval ![C (C (algebraMap (RatFunc L) K' RatFunc.X) + X),
        C (C (y 0) + C (y 1) * X), C (C (y 2)) + X] R := by
  rw [chartRs, ← coe_mapRingHom]
  refine map_aeval_eq (S := (ChartRing L)[X][X]) (S' := K'[X][X])
    (mapRingHom (mapRingHom (MvPolynomial.aeval (R := RatFunc L) y).toRingHom)) (fun c ↦ ?_) _ _
    (fun i ↦ ?_) R
  · simp only [AlgHom.toRingHom_eq_coe, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_apply,
      RatFunc.algebraMap_eq_C, coe_mapRingHom, map_C, RingHom.coe_coe, MvPolynomial.algHom_C,
      IsScalarTower.algebraMap_apply L (RatFunc L) K']
  · fin_cases i <;> simp only [AlgHom.toRingHom_eq_coe, chartSubst, RingHom.map_add, Fin.isValue,
      RingHom.map_mul,
      Fin.zero_eta, Matrix.cons_val_zero, coe_mapRingHom, map_C,
      RingHom.coe_coe, MvPolynomial.algHom_C, map_X, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one,
      Matrix.cons_val_one, MvPolynomial.aeval_X, Fin.reduceFinMk,
      Matrix.cons_val]

/-- **The coefficients of `R(c₀, c₁, c₂ + U)`**: `U⁰` gives `R(c)`, `U¹` gives `∂_Z R(c)`. -/
theorem coeff_aeval_add_X {S : Type*} [CommRing S] [Algebra L S] (R : MvPolynomial (Fin 3) L)
    (c : Fin 3 → S) :
    (MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R).coeff 0 = MvPolynomial.aeval c R ∧
      (MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R).coeff 1 =
        MvPolynomial.aeval c (MvPolynomial.pderiv 2 R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply, coeff_C]
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
  | mul_X p i hp =>
    refine ⟨?_, ?_⟩
    · rw [map_mul, MvPolynomial.aeval_X, mul_coeff_zero, hp.1, map_mul, MvPolynomial.aeval_X]
      fin_cases i <;> simp
    · rw [map_mul, MvPolynomial.aeval_X, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self]
      rw [hp.1, hp.2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        MvPolynomial.aeval_X]
      fin_cases i <;> simp [MvPolynomial.pderiv_X, coeff_C, coeff_X] <;> ring

/-- At a point, the separant `A_{0,1}` is `∂_Z R(T₀, y₀, y₂)` and `A_{0,0}` is `R(T₀, y₀, y₂)`. -/
theorem aeval_chartA_zero (R : MvPolynomial (Fin 3) L) (y : Fin 3 → K') :
    MvPolynomial.aeval y (chartA R 0 0) =
        MvPolynomial.aeval ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2] R ∧
      MvPolynomial.aeval y (chartA R 0 1) =
        MvPolynomial.aeval ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2]
          (MvPolynomial.pderiv 2 R) := by
  set c : Fin 3 → K' := ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2]
  -- Setting `W = 0` in the chart at `y` leaves `R(T₀, y₀, y₂ + U)`.
  have hW : ((chartRs R).map (mapRingHom (MvPolynomial.aeval y).toRingHom)).map
      (evalRingHom 0) = MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R := by
    rw [map_chartRs, ← coe_mapRingHom]
    refine map_aeval_eq (S := K'[X][X]) (S' := K'[X]) (mapRingHom (evalRingHom (0 : K')))
      (fun a ↦ ?_) _ _ (fun i ↦ ?_) R
    · simp only [Polynomial.algebraMap_apply, coe_mapRingHom, map_C, coe_evalRingHom, eval_C]
    · fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, RingHom.map_add, Fin.isValue,
        RingHom.map_mul,
        Fin.zero_eta, Matrix.cons_val_zero, coe_mapRingHom, map_C,
        coe_evalRingHom, eval_C, eval_X, RingHom.map_zero, add_zero, Matrix.cons_val_one,
            Matrix.cons_val,
        c, Fin.mk_one, mul_zero, Fin.reduceFinMk, map_X]
  have hcoeff (b : ℕ) : (((chartRs R).map (mapRingHom (MvPolynomial.aeval y).toRingHom)).map
      (evalRingHom 0)).coeff b = MvPolynomial.aeval y (chartA R 0 b) := by
    simp only [AlgHom.toRingHom_eq_coe, coeff_map, coe_mapRingHom, coe_evalRingHom,
        ← coeff_zero_eq_eval_zero, RingHom.coe_coe, chartA]
  have hc := coeff_aeval_add_X R c
  rw [← hW, hcoeff, hcoeff] at hc
  exact hc

/-- If the hypersurface `A_{0,0} = R(T₀, Y, Z)` vanishes identically, so does the separant. -/
theorem chartA_zero_one_eq_zero (R : MvPolynomial (Fin 3) L) (h : chartA R 0 0 = 0) :
    chartA R 0 1 = 0 := by
  set c : Fin 3 → ChartRing L :=
    ![MvPolynomial.C RatFunc.X, MvPolynomial.X 0, MvPolynomial.X 2]
  -- `R(T₀, Y, Z + U)`, the chart at `W = 0`.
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
  -- `Z ↦ Z + U` sends `R(T₀, Y, Z)` to `R(T₀, Y, Z + U)`.
  let σU : ChartRing L →+* Polynomial (ChartRing L) := (MvPolynomial.aeval
    ![C (MvPolynomial.X 0), C (MvPolynomial.X 1), C (MvPolynomial.X 2) + X]).toRingHom
  have hσ : σU (MvPolynomial.aeval c R) = MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R := by
    refine map_aeval_eq (S := ChartRing L) (S' := (ChartRing L)[X]) σU (fun a ↦ ?_) _ _
      (fun i ↦ ?_) R
    · simp only [AlgHom.toRingHom_eq_coe, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        MvPolynomial.algebraMap_apply, RatFunc.algebraMap_eq_C, RingHom.coe_coe,
        MvPolynomial.algHom_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, σU]
    · fin_cases i <;> simp only [AlgHom.toRingHom_eq_coe, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, RingHom.coe_coe, MvPolynomial.algHom_C,
        Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_one,
        Matrix.cons_val, σU, c, Fin.mk_one, MvPolynomial.aeval_X, Fin.reduceFinMk]
  rw [← hW, ← hc.1, h, map_zero] at hσ
  rw [← hcoeff, ← hσ, coeff_zero]

end Specialization

end
end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffChart

section ScopeLvm6AffFactor
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFactor.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; the imports
-- `ArkLib.ToMathlib.RingTheory.Nullstellensatz.{AgreementIncidence,PrincipalOpen}` dropped (nothing here uses them;
-- the incidence count they fed now comes from `Lvm6AffIncid`, imported by `Lvm6AffFactorCount`); nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerFactor

  The non-persistent pairs whose candidate is a simple root of one factor `R` of the
  interpolant: at most `4 d² e² h³ (n / (A - B))²` of them ([CWYZ26], Claims 4.8 and
  4.9). Candidate for ArkLib.
-/









/-!
# One factor of the interpolant

[CWYZ26], Claims 4.8 and 4.9, for one factor `R ∈ L[X, Y, Z]` whose monomials
`X^i Y^t Z^j` have `t + j ≤ h`, and a Frobenius power `e = p^κ` (`p` the characteristic of `L`).
A pair `(α, β) ∈ F²` is counted (`factorPairs`) when some `P` of degree at most `d` agrees with
`f + (α + β x) g` on at least `A` points, is not persistent, and is a simple root of `R` along
the line: `R(X, α' + β' X, P(X^e)) = 0 ≠ ∂_Z R(X, α' + β' X, P(X^e))` for `e`-th roots `α'`, `β'`
of `α`, `β` in `L` ([CWYZ26], (4.7)).

`card_factorPairs_le`: at most `h (2 e d h n / (A - B))² = 4 d² e² h³ (n / (A - B))²` such pairs,
if `d + 1 < B < A ≤ n`.

The proof is the paper's, in the coordinates `(Y, V, Z)` of its Claim 4.9, over
`k = AlgebraicClosure L(T₀)`:

* A counted triple gives the point `y = (α' + β' T₀, β', P(T₀^e))` of the surface
  `R(T₀, Y, Z) = 0` (`chartA R 0 0`), off the separant `S = ∂_Z R(T₀, Y, Z)` (`chartA R 0 1`).
* Hensel's numerators `N_n` (`AffineCombinerHensel`) give the Taylor coefficients of `P` at
  `T₀^e`: `N_{e j}(y) = S(y)^(2 e j - 1) τ_j` (`hatP_eq`), because
  `P((T₀ + W)^e) = P(T₀^e + W^e)` in characteristic `p`.
* The agreement cut at `x` (`chartCut`, degree at most `2 e d h`) vanishes at `y` exactly when
  `P` agrees at `x`; at any point `z` off `S` it vanishes exactly when the polynomial `P̂_z`
  read off the chart agrees with `f + (a + b x) g` for `a = (z₀ - z₁ T₀)^e`, `b = z₁^e`
  (`aeval_chartCut`).
* A positive-dimensional component containing more than `B` cuts has a second point, so the
  linear system of its `B + 1` agreement equations has a nonzero solution over `k`, hence over `L`
  (`exists_ne_zero_mulVec_of_map`), which makes every counted triple on it persistent
  (`persistent_of_two_points`).
* ArkLib's `MvPolynomial.card_le_of_agreement_off_excluded_of_hypersurface` (the induction of
  Claim 4.8 with Bézout for the cuts) bounds the remaining points by
  `deg(surface) · (n · deg(cut) / (A - B))²`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial Polynomial.UniversalHenselNumerator

section

/-! ## Linear algebra over an extension -/

/-- A linear system over `L` with a nonzero solution over an extension has one over `L`. -/
theorem exists_ne_zero_mulVec_of_map {L k : Type*} [Field L] [Field k] [Algebra L k]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m] (M : Matrix m n L)
    (v : n → k) (hv : v ≠ 0) (hMv : (M.map (algebraMap L k)).mulVec v = 0) :
    ∃ w : n → L, w ≠ 0 ∧ M.mulVec w = 0 := by
  by_contra hno
  push Not at hno
  have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    exact hno w hne hw
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  set N := LinearMap.toMatrix' g
  have hNM : N * M = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id,
      show LinearMap.toMatrix' (Matrix.mulVecLin M) = M from LinearMap.toMatrix'_toLin' M] at h1
    exact h1
  apply hv
  have := congrArg (fun A ↦ (A.map (algebraMap L k)).mulVec v) hNM
  simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero] at this
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at this
  exact this.symm


/-! ## The agreement cuts -/

section Cut

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*}
  (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)

/-- Hensel's numerators of the chart, with outer-degree cap `h`. -/
noncomputable def chartN (n : ℕ) : ChartRing L :=
  numerators (chartRs R) (chartA R 0 1) h n

/-- **The agreement cut at `x`**: `S^(2ed-1)` times `P̂(x) - f(x) - ((Y - V T₀)^e + V^e x) g(x)`,
with `P̂ = Z + Σ_{1 ≤ j ≤ d} (N_{ej} / S^(2ej-1)) (X - T₀^e)^j`. -/
noncomputable def chartCut (x : ι) : ChartRing L :=
  chartA R 0 1 ^ (2 * e * d - 1) * MvPolynomial.X 2 +
    ∑ j ∈ Icc 1 d, chartN R h (e * j) * chartA R 0 1 ^ (2 * e * (d - j)) *
      MvPolynomial.C (algebraMap L (RatFunc L) (pt dom x) - RatFunc.X ^ e) ^ j -
    chartA R 0 1 ^ (2 * e * d - 1) * (MvPolynomial.C (algebraMap L (RatFunc L) (f x)) +
      ((MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.C RatFunc.X) ^ e +
        MvPolynomial.X 1 ^ e * MvPolynomial.C (algebraMap L (RatFunc L) (pt dom x))) *
      MvPolynomial.C (algebraMap L (RatFunc L) (g x)))

/-- **Degree of the cuts**: at most `2 e d h`. -/
theorem totalDegree_chartCut_le {R : MvPolynomial (Fin 3) L} {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) (x : ι) :
    (chartCut dom f g R e d h x).totalDegree ≤ 2 * e * d * h := by
  have hs : (chartA R 0 1).totalDegree ≤ h - 1 := by
    have := chartA_totalDegree_le R hR 0 1 hh; omega
  set s := chartA R 0 1
  have hN : ∀ n, 1 ≤ n → (chartN R h n).totalDegree ≤ 1 + (2 * n - 1) * (h - 1) :=
    totalDegree_numerators_le (chartRs R) s le_rfl
      (fun a b hb ↦ chartA_totalDegree_le R hR a b hb) hs
  set M := 2 * e * d - 1
  have hspow (k : ℕ) : (s ^ k).totalDegree ≤ k * (h - 1) :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hs)
  have hE : 2 ≤ 2 * e * d := Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) hd
  -- Every term has degree at most `M (h - 1) + e`.
  have hbound : M * (h - 1) + e ≤ 2 * e * d * h := by
    have h1 : M * (h - 1) ≤ 2 * e * d * (h - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : 2 * e * d * (h - 1) + 2 * e * d = 2 * e * d * h := by
      rw [← Nat.mul_succ]; congr 1; omega
    have h3 : e ≤ 2 * e * d := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_right e (by decide : 1 ≤ 2)) hd; omega
    omega
  have hT1 : (s ^ M * MvPolynomial.X 2 : ChartRing L).totalDegree ≤ M * (h - 1) + e :=
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hspow M)
      ((MvPolynomial.totalDegree_X _).le.trans he))
  have hT2 : (∑ j ∈ Icc 1 d, chartN R h (e * j) * s ^ (2 * e * (d - j)) *
      MvPolynomial.C (algebraMap L (RatFunc L) (pt dom x) - RatFunc.X ^ e) ^ j :
        ChartRing L).totalDegree ≤ M * (h - 1) + e := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    obtain ⟨hj1, hjd⟩ := mem_Icc.mp hj
    have hej : 1 ≤ e * j := Nat.mul_pos he hj1
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [← MvPolynomial.C_pow, MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsplit : (2 * (e * j) - 1) + 2 * e * (d - j) = M := by
      have h2 : 1 ≤ e * j := Nat.mul_pos he hj1
      simp only [M]
      zify [hjd, (by omega : 1 ≤ 2 * (e * j)), (by omega : 1 ≤ 2 * e * d)]
      ring
    calc _ ≤ 1 + (2 * (e * j) - 1) * (h - 1) + 2 * e * (d - j) * (h - 1) :=
          add_le_add (hN _ hej) (hspow _)
      _ = 1 + M * (h - 1) := by rw [← hsplit, add_mul]; ring
      _ ≤ M * (h - 1) + e := by omega
  have hT3 : (s ^ M * (MvPolynomial.C (algebraMap L (RatFunc L) (f x)) +
      ((MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.C RatFunc.X) ^ e +
        MvPolynomial.X 1 ^ e * MvPolynomial.C (algebraMap L (RatFunc L) (pt dom x))) *
      MvPolynomial.C (algebraMap L (RatFunc L) (g x))) : ChartRing L).totalDegree ≤
        M * (h - 1) + e := by
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hspow M) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp only [RatFunc.algebraMap_eq_C,
        MvPolynomial.totalDegree_C, zero_le]) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have : (MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.C RatFunc.X :
          ChartRing L).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
          (MvPolynomial.totalDegree_X _).le ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, add_zero]
        exact (MvPolynomial.totalDegree_X _).le
      calc _ ≤ e * 1 := Nat.mul_le_mul_left _ this
        _ = e := mul_one e
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, add_zero]
      exact (MvPolynomial.totalDegree_pow _ _).trans
        (by rw [MvPolynomial.totalDegree_X, mul_one])
  refine le_trans ?_ hbound
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hT3)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hT1 hT2)

variable {k : Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k]
  [IsScalarTower L (RatFunc L) k]

/-- The polynomial read off the chart at `z`:
`P̂_z = z₂ + Σ_{1 ≤ j ≤ d} (N_{ej}(z) / S(z)^(2ej-1)) (X - T₀^e)^j`. -/
noncomputable def hatP (z : Fin 3 → k) : k[X] :=
  C (z 2) + ∑ j ∈ Icc 1 d, C (MvPolynomial.aeval z (chartN R h (e * j)) /
    MvPolynomial.aeval z (chartA R 0 1) ^ (2 * e * j - 1)) *
      (X - C (algebraMap (RatFunc L) k RatFunc.X ^ e)) ^ j

/-- **The cut at a point off the separant**:
`cut_x(z) = S(z)^(2ed-1) (P̂_z(x) - f(x) - ((z₀ - z₁ T₀)^e + z₁^e x) g(x))`. -/
theorem aeval_chartCut (z : Fin 3 → k) (hs : MvPolynomial.aeval z (chartA R 0 1) ≠ 0)
    (he : 1 ≤ e) (x : ι) :
    MvPolynomial.aeval z (chartCut dom f g R e d h x) =
      MvPolynomial.aeval z (chartA R 0 1) ^ (2 * e * d - 1) *
        ((hatP R e d h z).eval (algebraMap L k (pt dom x)) - algebraMap L k (f x) -
          ((z 0 - z 1 * algebraMap (RatFunc L) k RatFunc.X) ^ e +
            z 1 ^ e * algebraMap L k (pt dom x)) * algebraMap L k (g x)) := by
  have hc (c : L) : algebraMap (RatFunc L) k (algebraMap L (RatFunc L) c) = algebraMap L k c :=
    (IsScalarTower.algebraMap_apply L (RatFunc L) k c).symm
  simp only [↓RingHom.map_sub, ↓RingHom.map_pow,
    chartCut, hatP, map_sub, map_add, map_mul, map_pow, map_sum, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, hc, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_sub,
    eval_X]
  generalize MvPolynomial.aeval z (chartA R 0 1) = sz at hs ⊢
  have hsum : ∑ j ∈ Icc 1 d, MvPolynomial.aeval z (chartN R h (e * j)) * sz ^ (2 * e * (d - j)) *
      (algebraMap L k (pt dom x) - algebraMap (RatFunc L) k RatFunc.X ^ e) ^ j =
      sz ^ (2 * e * d - 1) * ∑ j ∈ Icc 1 d, MvPolynomial.aeval z (chartN R h (e * j)) /
        sz ^ (2 * e * j - 1) *
        (algebraMap L k (pt dom x) - algebraMap (RatFunc L) k RatFunc.X ^ e) ^ j := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjd⟩ := mem_Icc.mp hj
    have hsplit : sz ^ (2 * e * d - 1) = sz ^ (2 * e * (d - j)) * sz ^ (2 * e * j - 1) := by
      rw [← pow_add]
      congr 1
      have h2 : 1 ≤ e * j := Nat.mul_pos he hj1
      zify [hjd, (by rw [Nat.mul_assoc]; omega : 1 ≤ 2 * e * j),
        (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) (hj1.trans hjd)) :
          1 ≤ 2 * e * d)]
      ring
    rw [hsplit]
    field_simp
  rw [hsum]
  ring

end Cut

/-! ## Points of counted triples -/

section Genuine

variable {L : Type*} [Field L] (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
  {k : Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k] [IsScalarTower L (RatFunc L) k]

/-- **The chart point of a triple**: `(α' + β' T₀, β', P(T₀^e))`. -/
noncomputable def chartPoint (α' β' : L) (P : L[X]) : Fin 3 → k :=
  ![algebraMap L k α' + algebraMap L k β' * algebraMap (RatFunc L) k RatFunc.X,
    algebraMap L k β', (P.map (algebraMap L k)).eval (algebraMap (RatFunc L) k RatFunc.X ^ e)]

/-- Evaluating at `T₀`: `L[X] → k` is injective. -/
theorem eval₂_T₀_eq (Q : L[X]) :
    Q.eval₂ (algebraMap L k) (algebraMap (RatFunc L) k RatFunc.X) =
      algebraMap (RatFunc L) k (algebraMap L[X] (RatFunc L) Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, hp, hq, RingHom.map_add]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, RingHom.map_mul, RingHom.map_pow,
        RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RingHom.map_mul, RingHom.map_pow,
          IsScalarTower.algebraMap_apply L (RatFunc L) k]
    rfl

theorem eval₂_T₀_ne_zero {Q : L[X]} (hQ : Q ≠ 0) :
    Q.eval₂ (algebraMap L k) (algebraMap (RatFunc L) k RatFunc.X) ≠ 0 := by
  rw [eval₂_T₀_eq]
  exact (map_ne_zero_iff _ (algebraMap (RatFunc L) k).injective).mpr
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hQ)

omit [IsScalarTower L (RatFunc L) k] in
/-- **A polynomial identity along the line, at `T₀`**: `Q(T₀, z₀, z₂)` is
`Q(X, α' + β' X, P(X^e))` evaluated at `T₀`. -/
theorem aeval_chartPoint_line (Q : MvPolynomial (Fin 3) L) (α' β' : L) (P : L[X]) :
    MvPolynomial.aeval ![algebraMap (RatFunc L) k RatFunc.X, chartPoint e α' β' P 0,
        chartPoint e α' β' P 2] Q =
      (MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] Q).eval₂ (algebraMap L k)
        (algebraMap (RatFunc L) k RatFunc.X) := by
  symm
  refine map_aeval_eq (S := L[X]) (S' := k)
    (eval₂RingHom (algebraMap L k) (algebraMap (RatFunc L) k RatFunc.X)) (fun c ↦ ?_) _ _
    (fun i ↦ ?_) Q
  · simp only [algebraMap_eq, coe_eval₂RingHom, eval₂_C]
  · fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, coe_eval₂RingHom, eval₂_X, chartPoint, eval_map, Matrix.cons_val,
      Fin.mk_one, Matrix.cons_val_one, eval₂_add, eval₂_C, eval₂_mul, Fin.reduceFinMk, eval₂_comp,
      eval₂_X_pow]

/-- On a counted triple, the chart point lies on the surface `R(T₀, Y, Z) = 0`. -/
theorem aeval_chartA_zero_chartPoint {α' β' : L} {P : L[X]}
    (hroot : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0) :
    MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 0) = 0 := by
  rw [(aeval_chartA_zero R _).1]
  simp only [aeval_chartPoint_line, hroot, eval₂_zero]

/-- On a simple root, the chart point is off the separant. -/
theorem aeval_chartA_one_chartPoint_ne_zero {α' β' : L} {P : L[X]}
    (hsimple : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)]
      (MvPolynomial.pderiv 2 R) ≠ 0) :
    MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ≠ 0 := by
  rw [(aeval_chartA_zero R _).2]
  simp only [aeval_chartPoint_line]
  exact eval₂_T₀_ne_zero hsimple

end Genuine

/-! ## The Taylor coefficients of a counted triple -/

section Taylor

/-- Composition commutes with evaluation of a polynomial over polynomials. -/
theorem eval_map_compRingHom {K : Type*} [CommRing K] (Φ : Polynomial K[X]) (E q : K[X]) :
    (Φ.map (compRingHom q)).eval (E.comp q) = (Φ.eval E).comp q := by
  rw [eval_map, ← coe_compRingHom_apply, eval₂_hom, coe_compRingHom_apply]

theorem sum_Icc_one_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d : ℕ) :
    ∑ j ∈ Icc 1 d, f j = ∑ i ∈ range d, f (i + 1) := by
  induction d with
  | zero => simp only [Order.lt_one_iff, Icc_eq_empty_of_lt, sum_empty, range_zero]
  | succ d ih => rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ]

variable {L : Type*} [Field L] (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
  {k : Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k] [IsScalarTower L (RatFunc L) k]

/-- **The chart reconstructs the candidate** ([CWYZ26, Claim 4.9]): at the chart point of a simple
root `P(X^e)` of `R` along the line, `P̂ = P`. Hensel's numerators are the coefficients of
`P((T₀ + W)^e) - P(T₀^e) = P(T₀^e + W^e) - P(T₀^e)`, whose coefficient of `W^(ej)` is the
`j`-th Taylor coefficient of `P` at `T₀^e`. -/
theorem hatP_eq {p κ : ℕ} [hp : Fact p.Prime] [CharP k p] (he : e = p ^ κ)
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hh : 1 ≤ h) {α' β' : L} {P : L[X]}
    (hP : P.natDegree ≤ d)
    (hroot : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0)
    (hs : MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ≠ 0) :
    hatP R e d h (chartPoint (k := k) e α' β' P) = P.map (algebraMap L k) := by
  set z := chartPoint (k := k) e α' β' P with hz
  set sz := MvPolynomial.aeval z (chartA R 0 1)
  set T := algebraMap (RatFunc L) k RatFunc.X
  set r := T ^ e
  set Pk := P.map (algebraMap L k)
  set τ := taylor r Pk with hτ
  set Rsz := (chartRs R).map (mapRingHom (MvPolynomial.aeval z).toRingHom) with hRsz
  have he0 : 0 < e := he ▸ pow_pos hp.out.pos κ
  set E : k[X] := expand k e (τ - C (τ.coeff 0))
  set q : k[X] := C (sz ^ 2) * X
  set ε : k[X] := C sz⁻¹ * E.comp q
  have hz2 : z 2 = τ.coeff 0 := by simp only [chartPoint, eval_map_algebraMap, Fin.isValue,
      Matrix.cons_val, taylor_coeff_zero, z, τ, r, T, Pk]
  -- `R(T₀ + W, z₀ + z₁ W, z₂ + E(W)) = 0`.
  have hRE : Rsz.eval E = 0 := by
    have h1 : Rsz.eval E =
        MvPolynomial.aeval ![C T + X, C (z 0) + C (z 1) * X, C (z 2) + E] R := by
      rw [hRsz, map_chartRs, ← coe_evalRingHom]
      exact map_aeval_eq (S := k[X][X]) (S' := k[X]) (evalRingHom E)
        (fun c ↦ by simp [Polynomial.algebraMap_apply]) _ _ (fun i ↦ by fin_cases i <;> simp only [
            Nat.succ_eq_add_one, Nat.reduceAdd, RingHom.map_add, Fin.isValue, RingHom.map_mul,
                Fin.zero_eta,
            Matrix.cons_val_zero, coe_evalRingHom, eval_C, T, Fin.mk_one,
            Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, eval_X]) R
    have hfrob : (C T + X : k[X]) ^ e = C r + X ^ e := by
      rw [he, add_pow_char_pow, ← C_pow]
      simp only [map_pow, he, r]
    have hPk : (Pk.comp (X ^ e)).comp (C T + X) = C (z 2) + E := by
      have hL : (Pk.comp (X ^ e)).comp (C T + X) = Pk.comp (C r + X ^ e) := by
        rw [comp_assoc, X_pow_comp, hfrob]
      have hRt : C (z 2) + E = Pk.comp (C r + X ^ e) := by
        rw [hz2]
        simp only [E, map_sub, expand_C]
        rw [add_sub_cancel, expand_eq_comp_X_pow, hτ, taylor_apply, comp_assoc, add_comp, X_comp,
          C_comp, add_comm]
      rw [hL, hRt]
    have h2 : ((compRingHom (C T + X)).comp (mapRingHom (algebraMap L k)))
        (MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R) =
        MvPolynomial.aeval ![C T + X, C (z 0) + C (z 1) * X, C (z 2) + E] R := by
      refine map_aeval_eq (S := L[X]) (S' := k[X]) _
        (fun c ↦ by simp only [algebraMap_eq, RingHom.coe_comp, coe_compRingHom, coe_mapRingHom,
            Function.comp_apply, map_C, C_comp, Polynomial.algebraMap_apply]) _ _ (fun i ↦ ?_) R
      fin_cases i
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, RingHom.coe_comp, coe_compRingHom, coe_mapRingHom,
          Function.comp_apply, map_X, X_comp]
      · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, coe_compRingHom_apply,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_C, map_X, C_comp, X_comp, z,
          chartPoint, T, RingHom.map_add, RingHom.map_mul]
        ring
      · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, coe_compRingHom_apply,
          Fin.reduceFinMk, Matrix.cons_val, map_comp, Polynomial.map_pow, map_X]
        exact hPk
    rw [h1, ← h2, hroot, map_zero]
  -- Hensel's numerators at `z` are the coefficients of `ε(w) = E(s² w) / s`.
  have h01 : (Rsz.coeff 1).coeff 0 = sz := by simp only [AlgHom.toRingHom_eq_coe, coeff_map,
      coe_mapRingHom, RingHom.coe_coe, chartA, Rsz, sz]
  have hdeg : Rsz.natDegree ≤ h := natDegree_map_le.trans (natDegree_chartRs_le R hR)
  have hE0 : E.coeff 0 = 0 := by
    rw [show (0 : ℕ) = 0 * e from (zero_mul e).symm, coeff_expand_mul he0, coeff_sub,
      coeff_C_zero, sub_self]
  have hε0 : ε.coeff 0 = 0 := by
    simp only [ε, q, coeff_C_mul, coeff_comp_C_mul_X, hE0, mul_zero]
  have hroot' : (Rsz.map (compRingHom q)).eval (C sz * ε) = 0 := by
    have : C sz * ε = E.comp q := by
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hs, C_1, one_mul]
    rw [this, eval_map_compRingHom, hRE, zero_comp]
  have hN := eq_numerators_of_root Rsz sz hs h01 hdeg hh ε hε0 hroot'
  -- `N_{ej}(z) / s^(2ej-1) = τ_j`.
  have hcoeff : ∀ j ∈ Icc 1 d,
      MvPolynomial.aeval z (chartN R h (e * j)) / sz ^ (2 * e * j - 1) = τ.coeff j := by
    intro j hj
    obtain ⟨hj1, -⟩ := mem_Icc.mp hj
    have hej : 1 ≤ e * j := Nat.mul_pos he0 hj1
    have hmap : MvPolynomial.aeval z (chartN R h (e * j)) = numerators Rsz sz h (e * j) :=
      numerators_map (MvPolynomial.aeval z).toRingHom (chartRs R) (chartA R 0 1) h (e * j)
    rw [hmap, ← hN _ hej]
    have hE : E.coeff (e * j) = τ.coeff j := by
      rw [mul_comm, coeff_expand_mul he0, coeff_sub, coeff_C_of_ne_zero (by omega), sub_zero]
    simp only [ε, q, coeff_C_mul, coeff_comp_C_mul_X, hE]
    have hpow : (sz ^ 2) ^ (e * j) = sz * sz ^ (2 * e * j - 1) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      rw [Nat.mul_assoc]; omega
    rw [hpow]
    field_simp
  -- Taylor: `P = Σ_j τ_j (X - T₀^e)^j`.
  have hτdeg : τ.natDegree < d + 1 := by
    rw [natDegree_taylor]; exact Nat.lt_succ_of_le (natDegree_map_le.trans hP)
  rw [hatP, sum_congr rfl fun j hj ↦ by rw [hcoeff j hj], hz2]
  conv_rhs => rw [← sum_taylor_eq Pk r, ← hτ, sum_over_range' τ (fun n ↦ by simp only [map_zero,
      zero_mul]) (d + 1) hτdeg,
    sum_range_succ']
  rw [sum_Icc_one_eq, add_comm]
  simp only [map_pow, pow_zero, mul_one, r, T]

end Taylor
end

end LeanVM.Protocol.Whir.AffineCombiner

end ScopeLvm6AffFactor
