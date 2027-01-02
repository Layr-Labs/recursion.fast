import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Coeff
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
import PackedBundle0054
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Lvm6AffHF
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
section
namespace LeanVM.Protocol.Whir.AffineCombiner.Incid
open MvPolynomial Finset
variable {K : Type*} [Field K]
section Jet
variable {σ : Type*} {R : Type*} [CommRing R] [Algebra K R]
theorem aeval_sub_algebraMap_mem (I : Ideal R) (x : σ → K) (f : σ → R)
    (hf : ∀ j, f j - algebraMap K R (x j) ∈ I) (q : MvPolynomial σ K) :
    aeval f q - algebraMap K R (eval x q) ∈ I := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, eval_C, sub_self, zero_mem]
  | add p q hp hq =>
    have h := add_mem hp hq
    simp only [map_add]
    convert h using 1
    ring
  | mul_X p j hp =>
    have h := add_mem (Ideal.mul_mem_right (f j) _ hp)
      (Ideal.mul_mem_left _ (algebraMap K R (eval x p)) (hf j))
    simp only [map_mul, aeval_X, eval_X]
    convert h using 1
    ring
variable [DecidableEq σ]
theorem aeval_update_add (p : MvPolynomial σ K) (f : σ → R) (i : σ) (δ : R) :
    ∃ q : R, aeval (Function.update f i (f i + δ)) p =
      aeval f p + δ * aeval f (pderiv i p) + δ ^ 2 * q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp only [aeval_C, pderiv_C, map_zero]; ring⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by simp only [map_add, ha, hb]; ring⟩
  | mul_X p j hp =>
    obtain ⟨a, ha⟩ := hp
    by_cases hj : j = i
    · subst hj
      refine ⟨aeval f (pderiv j p) + a * f j + a * δ, ?_⟩
      simp only [map_mul, map_add, aeval_X, Function.update_self, pderiv_mul, pderiv_X,
        Pi.single_eq_same, map_one, ha]
      ring
    · refine ⟨a * f j, ?_⟩
      simp only [map_mul, map_add, aeval_X, Function.update_of_ne hj, pderiv_mul, pderiv_X,
        Pi.single_eq_of_ne hj, map_zero, ha]
      ring
theorem exists_jet (I : Ideal R) (x : σ → K) (f : σ → R)
    (hf : ∀ j, f j - algebraMap K R (x j) ∈ I) (p : MvPolynomial σ K) (i : σ)
    (hp : eval x p = 0) (hd : eval x (pderiv i p) ≠ 0) (n : ℕ) :
    ∃ ζ, ζ - f i ∈ I ∧ aeval (Function.update f i ζ) p ∈ I ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨f i, by simp only [sub_self, zero_mem], ?_⟩
    rw [Function.update_eq_self, zero_add, pow_one]
    simpa only [hp, map_zero, sub_zero] using aeval_sub_algebraMap_mem I x f hf p
  | succ n ih =>
    obtain ⟨ζ, hζ, hρ⟩ := ih
    set f' := Function.update f i ζ with hf'def
    have hf' : ∀ j, f' j - algebraMap K R (x j) ∈ I := by
      intro j
      by_cases hj : j = i
      · subst hj
        have h := add_mem hζ (hf j)
        rw [sub_add_sub_cancel] at h
        simpa only [f', Function.update_self] using h
      · simpa only [f', Function.update_of_ne hj] using hf j
    set ρ := aeval f' p with hρdef
    set c := algebraMap K R (eval x (pderiv i p))⁻¹ with hcdef
    set d := aeval f' (pderiv i p) with hddef
    obtain ⟨q, hq⟩ := aeval_update_add p f' i (-(c * ρ))
    have hρI : ρ ∈ I := Ideal.pow_le_self (Nat.succ_ne_zero n) hρ
    refine ⟨ζ + -(c * ρ), ?_, ?_⟩
    · have h := add_mem hζ (neg_mem (Ideal.mul_mem_left I c hρI))
      convert h using 1
      ring
    · have hupd : Function.update f i (ζ + -(c * ρ)) = Function.update f' i (f' i + -(c * ρ)) := by
        simp only [f', Function.update_idem, Function.update_self]
      rw [hupd, hq]
      have hcd : 1 - c * d ∈ I := by
        have h1 := Ideal.mul_mem_left I (-c) (aeval_sub_algebraMap_mem I x f' hf' (pderiv i p))
        have h2 : c * algebraMap K R (eval x (pderiv i p)) = 1 := by
          rw [hcdef, ← map_mul, inv_mul_cancel₀ hd, map_one]
        convert h1 using 1
        linear_combination -h2
      have h := add_mem (Ideal.mul_mem_mul hρ hcd)
        (Ideal.mul_mem_mul hρ (Ideal.mul_mem_right (c ^ 2 * q) I hρI))
      rw [← pow_succ] at h
      convert h using 1
      ring
end Jet
theorem coeff_zero_eq_mul_of_X_pow_dvd {D : Type*} [CommRing D] [IsDomain D]
    {u b g : Polynomial D} {N : ℕ} (hg : g.coeff 0 ≠ 0)
    (h : Polynomial.X ^ (N + 1) ∣ Polynomial.X ^ N * u - b * g) :
    ∃ e : D, u.coeff 0 = e * g.coeff 0 := by
  have hc := Polynomial.X_pow_dvd_iff.mp h
  have key : ∀ k ≤ N, Polynomial.X ^ k ∣ b := by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero]; exact one_dvd b
    | succ k ih =>
      intro hk
      obtain ⟨b', hb'⟩ := ih (by omega)
      have hk' := hc k (by omega)
      rw [hb', Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega),
        mul_assoc, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.mul_coeff_zero, zero_sub, neg_eq_zero] at hk'
      have h0 : b'.coeff 0 = 0 := (mul_eq_zero.mp hk').resolve_right hg
      rw [hb', pow_succ]
      exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.mpr h0)
  obtain ⟨b', hb'⟩ := key N le_rfl
  have hN := hc N (by omega)
  rw [hb', mul_assoc, ← mul_sub, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    Polynomial.coeff_sub, Polynomial.mul_coeff_zero, sub_eq_zero] at hN
  exact ⟨b'.coeff 0, hN⟩
theorem map_aeval_of_algebraMap {σ : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (π : A →+* B) (hπ : ∀ a : K, π (algebraMap K A a) = algebraMap K B a)
    (g : σ → A) (q : MvPolynomial σ K) : π (aeval g q) = aeval (fun i ↦ π (g i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, hπ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X]
theorem aeval_eq_of_vfree {A : Type*} [CommRing A] [Algebra K A] {p : MvPolynomial (Fin 3) K}
    (hV : ∀ m ∈ p.support, m 1 = 0) {g g' : Fin 3 → A} (h : ∀ i, i ≠ 1 → g i = g' i) :
    aeval g p = aeval g' p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  refine eval₂Hom_congr' rfl (fun i hi _ ↦ h i ?_) rfl
  rintro rfl
  obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support 1).mp hi
  exact Finsupp.mem_support_iff.mp him (hV m hm)
theorem exists_ne_of_isolated [IsAlgClosed K] (r G H : MvPolynomial (Fin 3) K)
    (hV : ∀ m ∈ r.support, m 1 = 0) (x : Fin 3 → K) (hr : eval x r = 0)
    (hrZ : eval x (pderiv 2 r) ≠ 0) (hG : eval x G = 0) (hH : eval x H ≠ 0) :
    ∃ y : Fin 3 → K, y ≠ x ∧ eval y r = 0 ∧ eval y G = 0 ∧ eval y H ≠ 0 := by
  by_contra hne
  push Not at hne
  have hnull : ∀ j : Fin 3, ∃ N : ℕ, ((X j - C (x j)) * H) ^ N ∈ Ideal.span {r, G} := by
    intro j
    have hmem : (X j - C (x j)) * H ∈ vanishingIdeal K (zeroLocus K (Ideal.span {r, G})) := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [mem_zeroLocus_iff] at hy
      have hyr := hy r (Ideal.subset_span (Set.mem_insert r {G}))
      have hyG := hy G (Ideal.subset_span (Set.mem_insert_of_mem r rfl))
      rw [aeval_eq_eval] at hyr hyG ⊢
      by_cases hyx : y = x
      · subst hyx
        simp only [map_mul, map_sub, eval_X, eval_C, sub_self, zero_mul]
      · simp only [map_mul, hne y hyx hyr hyG, mul_zero]
    rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
    exact Ideal.mem_radical_iff.mp hmem
  obtain ⟨N, hN⟩ := hnull 0
  obtain ⟨N', hN'⟩ := hnull 1
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hN
  obtain ⟨c', d', hcd'⟩ := Ideal.mem_span_pair.mp hN'
  let f : Fin 3 → Polynomial (Polynomial K) :=
    ![Polynomial.C (Polynomial.C (x 0)) + Polynomial.X, Polynomial.C (Polynomial.C (x 1)),
      Polynomial.C (Polynomial.C (x 2))]
  have hf : ∀ j, f j - algebraMap K _ (x j) ∈
      Ideal.span {(Polynomial.X : Polynomial (Polynomial K))} := by
    intro j
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_eq, add_sub_cancel_left, sub_self, Submodule.mem_span_singleton_self,
      zero_mem, f]
  obtain ⟨ζ, hζ, hjet⟩ := exists_jet _ x f hf r 2 hr hrZ N
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hjet
  have hζ0 : ζ.coeff 0 = Polynomial.C (x 2) := by
    have := (Polynomial.X_dvd_iff (R := Polynomial K)).mp (Ideal.mem_span_singleton.mp hζ)
    simpa only [Fin.isValue, Matrix.cons_val, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      sub_eq_zero, f] using this
  let φ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial (Polynomial K) :=
    aeval ![Polynomial.C (Polynomial.C (x 0)) + Polynomial.X,
      Polynomial.C (Polynomial.C (x 1) + Polynomial.X), ζ]
  let ψ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    aeval ![Polynomial.C (x 0), Polynomial.C (x 1) + Polynomial.X, Polynomial.C (x 2)]
  have hφψ : ∀ q, (φ q).coeff 0 = ψ q := by
    intro q
    have h := map_aeval_of_algebraMap (K := K) Polynomial.constantCoeff
      (fun a ↦ by simp only [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq,
        Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero])
      (![Polynomial.C (Polynomial.C (x 0)) + Polynomial.X,
        Polynomial.C (Polynomial.C (x 1) + Polynomial.X), ζ] : Fin 3 → Polynomial (Polynomial K)) q
    rw [← Polynomial.constantCoeff_apply]
    refine h.trans (congrArg (aeval · q) ?_)
    funext i
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add,
      Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, add_zero,
      hζ0]
  have hψx : ∀ q, (ψ q).eval 0 = eval x q := by
    intro q
    have h := map_aeval_of_algebraMap (K := K) (Polynomial.evalRingHom 0)
      (fun a ↦ by simp only [Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Algebra.algebraMap_self, RingHom.id_apply])
      (![Polynomial.C (x 0), Polynomial.C (x 1) + Polynomial.X,
        Polynomial.C (x 2)] : Fin 3 → Polynomial K) q
    rw [← Polynomial.coe_evalRingHom, h, aeval_eq_eval]
    refine congrArg (fun v ↦ eval v q) (funext fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]
  have hφr : Polynomial.X ^ (N + 1) ∣ φ r := by
    have h : φ r = aeval (Function.update f 2 ζ) r := by
      refine aeval_eq_of_vfree hV (fun i hi ↦ ?_)
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, ne_eq, Fin.reduceEq,
          not_false_eq_true, Function.update_of_ne, f]
      · exact absurd rfl hi
      · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Function.update_self]
    rw [h]
    exact hjet
  have hψr : ψ r = 0 := by
    rw [← hφψ]
    exact Polynomial.X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero N)).trans hφr)
  have hψH : ψ H ≠ 0 := fun h ↦ hH (by rw [← hψx, h, Polynomial.eval_zero])
  have hψG : ψ G ≠ 0 := by
    intro h0
    have hX : ψ (X 1 - C (x 1)) = Polynomial.X := by
      simp only [Fin.isValue, map_sub, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, algHom_C,
        Polynomial.algebraMap_eq, add_sub_cancel_left, ψ]
    have h := congrArg ψ hcd'
    rw [map_add, map_mul, map_mul, hψr, h0, mul_zero, mul_zero, add_zero, map_pow, map_mul,
      hX] at h
    exact pow_ne_zero N' (mul_ne_zero Polynomial.X_ne_zero hψH) h.symm
  have hX0 : φ (X 0 - C (x 0)) = Polynomial.X := by
    simp only [Fin.isValue, map_add, map_sub, aeval_X, Matrix.cons_val_zero, algHom_C,
      Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, add_sub_cancel_left, φ]
  have hdiv : Polynomial.X ^ (N + 1) ∣ Polynomial.X ^ N * (φ H) ^ N - φ d * φ G := by
    have h := congrArg φ hcd
    rw [map_add, map_mul, map_mul, map_pow, map_mul, hX0, mul_pow] at h
    rw [← h, add_sub_cancel_right]
    exact dvd_mul_of_dvd_right hφr _
  obtain ⟨e, he⟩ := coeff_zero_eq_mul_of_X_pow_dvd (by rw [hφψ]; exact hψG) hdiv
  rw [← map_pow, hφψ, hφψ] at he
  have h := congrArg (Polynomial.eval 0) he
  rw [hψx, Polynomial.eval_mul, hψx, hG, mul_zero, map_pow] at h
  exact pow_ne_zero N hH h
end LeanVM.Protocol.Whir.AffineCombiner.Incid
end
section
section
namespace Polynomial.UniversalHenselNumerator
variable {A B : Type*} [CommRing A] [CommRing B]
noncomputable def positivePrefix (prior : ℕ → A) (n : ℕ) : Polynomial A :=
  ∑ i ∈ Finset.Ico 1 n, monomial i (prior i)
theorem positivePrefix_coeff (prior : ℕ → A) (n i : ℕ) :
    (positivePrefix prior n).coeff i = if 0 < i ∧ i < n then prior i else 0 := by
  classical
  simp only [positivePrefix, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq',
    Finset.mem_Ico, Nat.succ_le_iff]
@[simp] theorem positivePrefix_coeff_self (prior : ℕ → A) (n : ℕ) :
    (positivePrefix prior n).coeff n = 0 := by
  simp [positivePrefix_coeff]
noncomputable def residualTerm (Rshift : Polynomial (Polynomial A)) (s : A)
    (n a b : ℕ) (prior : ℕ → A) : A :=
  ((Rshift.coeff b).coeff a) * s ^ (2 * a + b - 2) *
    ((positivePrefix prior n) ^ b).coeff (n - a)
noncomputable def numeratorStep (Rshift : Polynomial (Polynomial A)) (s : A)
    (d n : ℕ) (prior : ℕ → A) : A :=
  -∑ a ∈ Finset.range (n + 1),
    ∑ b ∈ Finset.range (d + 1), residualTerm Rshift s n a b prior
noncomputable def numerators (Rshift : Polynomial (Polynomial A)) (s : A) (d : ℕ) : ℕ → A
  | 0 => 0
  | t + 1 => numeratorStep Rshift s d (t + 1)
      (fun i ↦ if i ≤ t then numerators Rshift s d i else 0)
termination_by n => n
decreasing_by omega
@[simp] theorem numerators_zero (Rshift : Polynomial (Polynomial A)) (s : A) (d : ℕ) :
    numerators Rshift s d 0 = 0 := by
  rw [numerators]
theorem numerators_succ (Rshift : Polynomial (Polynomial A)) (s : A) (d t : ℕ) :
    numerators Rshift s d (t + 1) = numeratorStep Rshift s d (t + 1)
      (fun i ↦ if i ≤ t then numerators Rshift s d i else 0) := by
  rw [numerators]
theorem positivePrefix_map (f : A →+* B) (prior : ℕ → A) (n : ℕ) :
    (positivePrefix prior n).map f = positivePrefix (fun i ↦ f (prior i)) n := by
  classical
  simp [positivePrefix, Polynomial.map_sum]
theorem residualTerm_map (f : A →+* B) (Rshift : Polynomial (Polynomial A)) (s : A)
    (n a b : ℕ) (prior : ℕ → A) :
    f (residualTerm Rshift s n a b prior) =
      residualTerm (Rshift.map (mapRingHom f)) (f s) n a b (fun i ↦ f (prior i)) := by
  have hPcoeff : f (((positivePrefix prior n) ^ b).coeff (n - a)) =
      ((positivePrefix (fun i ↦ f (prior i)) n) ^ b).coeff (n - a) := by
    rw [← coeff_map, Polynomial.map_pow, positivePrefix_map]
  have hRcoeff : f ((Rshift.coeff b).coeff a) =
      ((Rshift.map (mapRingHom f)).coeff b).coeff a := by simp
  simp only [residualTerm, map_mul, map_pow, hPcoeff, hRcoeff]
theorem numeratorStep_map (f : A →+* B) (Rshift : Polynomial (Polynomial A)) (s : A)
    (d n : ℕ) (prior : ℕ → A) :
    f (numeratorStep Rshift s d n prior) =
      numeratorStep (Rshift.map (mapRingHom f)) (f s) d n (fun i ↦ f (prior i)) := by
  classical
  simp only [numeratorStep, map_neg, map_sum, residualTerm_map]
theorem numerators_map (f : A →+* B) (Rshift : Polynomial (Polynomial A)) (s : A) (d : ℕ)
    (n : ℕ) :
    f (numerators Rshift s d n) = numerators (Rshift.map (mapRingHom f)) (f s) d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ t =>
      rw [numerators_succ, numerators_succ, numeratorStep_map]
      congr 2
      funext i
      by_cases hi : i ≤ t
      · simp only [hi, ite_true]
        exact ih i (by omega)
      · simp [hi]
end Polynomial.UniversalHenselNumerator
end
section
section ScopeLvm6AffHensel
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial Polynomial.UniversalHenselNumerator
section
section Correctness
variable {K : Type*} [Field K]
theorem coeff_comp_C_mul_X (p : K[X]) (c : K) (a : ℕ) :
    (p.comp (C c * X)).coeff a = c ^ a * p.coeff a := by
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (by simp_all only [mem_range, Order.lt_add_one_iff, not_le]),
      mul_zero]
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
section Degrees
variable {σ K : Type*} [Field K]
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
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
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
abbrev ChartRing (L : Type*) [Field L] := MvPolynomial (Fin 3) (RatFunc L)
noncomputable def chartSubst : Fin 3 → Polynomial (Polynomial (ChartRing L)) :=
  ![C (C (MvPolynomial.C RatFunc.X) + X), C (C (MvPolynomial.X 0) + C (MvPolynomial.X 1) * X),
    C (C (MvPolynomial.X 2)) + X]
noncomputable def chartRs (R : MvPolynomial (Fin 3) L) : Polynomial (Polynomial (ChartRing L)) :=
  MvPolynomial.aeval chartSubst R
noncomputable def chartA (R : MvPolynomial (Fin 3) L) (a b : ℕ) : ChartRing L :=
  ((chartRs R).coeff b).coeff a
theorem map_aeval_of_comm {S S' : Type*} [CommRing S] [CommRing S'] [Algebra L S]
    [Algebra L S'] (φ : S →+* S') (hφ : ∀ c : L, φ (algebraMap L S c) = algebraMap L S' c)
    {σ : Type*} (f : σ → S) (R : MvPolynomial σ L) :
    φ (MvPolynomial.aeval f R) = MvPolynomial.aeval (fun i ↦ φ (f i)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [hφ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem map_aeval_eq {S S' : Type*} [CommRing S] [CommRing S'] [Algebra L S] [Algebra L S']
    (φ : S →+* S') (hφ : ∀ c : L, φ (algebraMap L S c) = algebraMap L S' c) {σ : Type*}
    (f : σ → S) (g : σ → S') (hfg : ∀ i, φ (f i) = g i) (R : MvPolynomial σ L) :
    φ (MvPolynomial.aeval f R) = MvPolynomial.aeval g R := by
  rw [map_aeval_of_comm φ hφ, show (fun i ↦ φ (f i)) = g from funext hfg]
section Degrees
def InnerDeg (p : Polynomial (ChartRing L)) (w : ℕ) : Prop := ∀ a, (p.coeff a).totalDegree ≤ w
def GoodDeg (Φ : Polynomial (Polynomial (ChartRing L))) (w : ℕ) : Prop :=
  ∀ a b, (Φ.coeff b).coeff a ≠ 0 → ((Φ.coeff b).coeff a).totalDegree + b ≤ w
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
theorem natDegree_chartRs_le (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) : (chartRs R).natDegree ≤ h := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb ↦ ?_
  apply Polynomial.ext
  intro a
  by_contra hne
  have := goodDeg_chartRs R hR a b hne
  have hbh : b ≤ h := by omega
  exact absurd hb (not_lt.mpr (by exact_mod_cast hbh))
theorem chartA_totalDegree_le (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (a b : ℕ) (hb : b ≤ h) :
    (chartA R a b).totalDegree + b ≤ h := by
  by_cases hz : chartA R a b = 0
  · rw [hz, MvPolynomial.totalDegree_zero]; omega
  · exact goodDeg_chartRs R hR a b hz
end Degrees
section Specialization
variable {K' : Type*} [Field K'] [Algebra (RatFunc L) K'] [Algebra L K']
  [IsScalarTower L (RatFunc L) K']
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
theorem aeval_chartA_zero (R : MvPolynomial (Fin 3) L) (y : Fin 3 → K') :
    MvPolynomial.aeval y (chartA R 0 0) =
        MvPolynomial.aeval ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2] R ∧
      MvPolynomial.aeval y (chartA R 0 1) =
        MvPolynomial.aeval ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2]
          (MvPolynomial.pderiv 2 R) := by
  set c : Fin 3 → K' := ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2]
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
theorem chartA_zero_one_eq_zero (R : MvPolynomial (Fin 3) L) (h : chartA R 0 0 = 0) :
    chartA R 0 1 = 0 := by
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
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial Polynomial.UniversalHenselNumerator
section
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
section Cut
variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*}
  (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
noncomputable def chartN (n : ℕ) : ChartRing L :=
  numerators (chartRs R) (chartA R 0 1) h n
noncomputable def chartCut (x : ι) : ChartRing L :=
  chartA R 0 1 ^ (2 * e * d - 1) * MvPolynomial.X 2 +
    ∑ j ∈ Icc 1 d, chartN R h (e * j) * chartA R 0 1 ^ (2 * e * (d - j)) *
      MvPolynomial.C (algebraMap L (RatFunc L) (pt dom x) - RatFunc.X ^ e) ^ j -
    chartA R 0 1 ^ (2 * e * d - 1) * (MvPolynomial.C (algebraMap L (RatFunc L) (f x)) +
      ((MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.C RatFunc.X) ^ e +
        MvPolynomial.X 1 ^ e * MvPolynomial.C (algebraMap L (RatFunc L) (pt dom x))) *
      MvPolynomial.C (algebraMap L (RatFunc L) (g x)))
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
noncomputable def hatP (z : Fin 3 → k) : k[X] :=
  C (z 2) + ∑ j ∈ Icc 1 d, C (MvPolynomial.aeval z (chartN R h (e * j)) /
    MvPolynomial.aeval z (chartA R 0 1) ^ (2 * e * j - 1)) *
      (X - C (algebraMap (RatFunc L) k RatFunc.X ^ e)) ^ j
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
section Genuine
variable {L : Type*} [Field L] (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
  {k : Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k] [IsScalarTower L (RatFunc L) k]
noncomputable def chartPoint (α' β' : L) (P : L[X]) : Fin 3 → k :=
  ![algebraMap L k α' + algebraMap L k β' * algebraMap (RatFunc L) k RatFunc.X,
    algebraMap L k β', (P.map (algebraMap L k)).eval (algebraMap (RatFunc L) k RatFunc.X ^ e)]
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
theorem aeval_chartA_zero_chartPoint {α' β' : L} {P : L[X]}
    (hroot : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0) :
    MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 0) = 0 := by
  rw [(aeval_chartA_zero R _).1]
  simp only [aeval_chartPoint_line, hroot, eval₂_zero]
theorem aeval_chartA_one_chartPoint_ne_zero {α' β' : L} {P : L[X]}
    (hsimple : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)]
      (MvPolynomial.pderiv 2 R) ≠ 0) :
    MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ≠ 0 := by
  rw [(aeval_chartA_zero R _).2]
  simp only [aeval_chartPoint_line]
  exact eval₂_T₀_ne_zero hsimple
end Genuine
section Taylor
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
end
section
section ScopeLvm6AffIncidSat
namespace LeanVM.Protocol.Whir.AffineCombiner.Incid
open MvPolynomial Finset
variable {K : Type*} [Field K]
theorem six_mul_finrank_restrictTotalDegree (t : ℕ) :
    6 * Module.finrank K (restrictTotalDegree (Fin 3) K t) = (t + 1) * (t + 2) * (t + 3) := by
  classical
  have hcard : Module.finrank K (restrictTotalDegree (Fin 3) K t) =
      Nat.card {n : Fin 3 →₀ ℕ | (n.sum fun _ e => e) ≤ t} :=
    Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
  have hset : {n : Fin 3 →₀ ℕ | (n.sum fun _ e => e) ≤ t} =
      ↑((range (t + 1)).biUnion fun u => (univ : Finset (Fin 3)).finsuppAntidiag u) := by
    ext n
    simp only [Set.mem_ofPred_eq, coe_biUnion, coe_range, Set.mem_iUnion, Set.mem_Iio, mem_coe,
      mem_finsuppAntidiag, subset_univ, and_true, exists_prop, exists_eq_right',
      Finsupp.sum_fintype n (fun _ e => e) (fun _ => rfl), Nat.lt_succ_iff]
  have hsum : Module.finrank K (restrictTotalDegree (Fin 3) K t) =
      ∑ u ∈ range (t + 1), (u + 2).choose u := by
    rw [hcard, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_biUnion]
    · refine sum_congr rfl fun u _ => ?_
      rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin, Nat.add_comm 3 u]
      rfl
    · intro u _ v _ huv
      refine disjoint_left.2 fun f hu hv => huv ?_
      rw [mem_finsuppAntidiag] at hu hv
      exact hu.1.symm.trans hv.1
  rw [hsum]
  clear hcard hset hsum
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sum_range_succ, Nat.mul_add, ih, Nat.choose_symm_add]
    have h := Nat.add_one_mul_choose_eq (t + 2) 1
    rw [Nat.choose_one_right] at h
    have h6 : 6 * (t + 1 + 2).choose 2 = 3 * ((t + 2 + 1) * (t + 2)) := by
      rw [h]; ring_nf
    rw [h6]
    ring
theorem finrank_restrictTotalDegree_second_diff {a b s : ℕ} (h : a + b ≤ s) :
    Module.finrank K (restrictTotalDegree (Fin 3) K s) +
        Module.finrank K (restrictTotalDegree (Fin 3) K (s - b - a)) ≤
      Module.finrank K (restrictTotalDegree (Fin 3) K (s - a)) +
        Module.finrank K (restrictTotalDegree (Fin 3) K (s - b)) + a * b * (s + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e3 : a + b + k - b = a + k := by rw [Nat.add_right_comm, Nat.add_sub_cancel]
  have e1 : a + b + k - b - a = k := by rw [e3, Nat.add_sub_cancel_left]
  have e2 : a + b + k - a = b + k := by rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [e1, e2, e3]
  have h0 := six_mul_finrank_restrictTotalDegree (K := K) (a + b + k)
  have h1 := six_mul_finrank_restrictTotalDegree (K := K) k
  have h2 := six_mul_finrank_restrictTotalDegree (K := K) (b + k)
  have h3 := six_mul_finrank_restrictTotalDegree (K := K) (a + k)
  have key : (a + b + k + 1) * (a + b + k + 2) * (a + b + k + 3) + (k + 1) * (k + 2) * (k + 3) +
      3 * (a * b * (a + b)) = (b + k + 1) * (b + k + 2) * (b + k + 3) +
      (a + k + 1) * (a + k + 2) * (a + k + 3) + 6 * (a * b * (a + b + k + 2)) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 5)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, h0, h1, h2, h3, ← key]
  exact Nat.le_add_right _ _
theorem card_le_of_sat (r G G' : MvPolynomial (Fin 3) K) (hr : Irreducible r) (hrG : ¬ r ∣ G)
    {a b b' : ℕ} (ha : r.totalDegree ≤ a) (hb : G.totalDegree ≤ b) (hb' : G'.totalDegree ≤ b')
    (S : Finset (Fin 3 → K))
    (hS : ∀ x ∈ S, eval x G' = 0 ∧
      ∀ y : MvPolynomial (Fin 3) K, (∃ N : ℕ, G' ^ N * y ∈ Ideal.span {r, G}) → eval x y = 0) :
    S.card ≤ a * b * b' := by
  classical
  by_cases hG'0 : G' = 0
  · have hS0 : S = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := (hS x hx).2 1 ⟨1, by rw [hG'0, pow_one, zero_mul]; exact Ideal.zero_mem _⟩
      rw [RingHom.map_one] at this
      exact one_ne_zero this
    rw [hS0, card_empty]
    exact Nat.zero_le _
  have hr0 : r ≠ 0 := hr.ne_zero
  have hG0 : G ≠ 0 := fun h => hrG (h ▸ dvd_zero r)
  have hrp : Prime r := hr.prime
  have hregG : ∀ y, G * y ∈ Ideal.span {r} → y ∈ Ideal.span {r} := by
    intro y hy
    rw [Ideal.mem_span_singleton] at hy ⊢
    exact (hrp.dvd_or_dvd hy).resolve_left hrG
  have hregG' :
      ∀ y, G' * y ∈ HF.sat (Ideal.span {r, G}) G' → y ∈ HF.sat (Ideal.span {r, G}) G' := by
    rintro y ⟨N, hN⟩
    exact ⟨N + 1, by rw [pow_succ, mul_assoc]; exact hN⟩
  have hIJ : Ideal.span {r, G} ≤ HF.sat (Ideal.span {r, G}) G' := fun y hy =>
    ⟨0, by rw [pow_zero, one_mul]; exact hy⟩
  refine HF.card_le_of_hilbert (s₁ := r.totalDegree + b)
    (fun t => Module.finrank K (restrictTotalDegree (Fin 3) K t))
    (fun t => Module.finrank K (HF.low (HF.sat (Ideal.span {r, G}) G') t))
    (fun t => Module.finrank K (HF.low (HF.sat (Ideal.span {r, G}) G' ⊔ Ideal.span {G'}) t))
    (fun t => HF.finrank_low_le _ t)
    (fun t ht => HF.finrank_low_sup_span _ hG'0 hb' ht hregG') (fun s hs => ?_) (fun s hs => ?_)
  ·
    have h1 := HF.finrank_low_sup_span (Ideal.span {r}) hG0 hb (s := s)
      ((Nat.le_add_left b _).trans hs) hregG
    rw [← Ideal.span_insert,
      HF.finrank_low_span_singleton hr0 (t := s) ((Nat.le_add_right _ b).trans hs),
      HF.finrank_low_span_singleton hr0 (t := s - b) (Nat.le_sub_of_add_le hs)] at h1
    have h2 := HF.finrank_low_mono hIJ s
    have h3 := finrank_restrictTotalDegree_second_diff (K := K) (a := r.totalDegree) (b := b) hs
    have h4 : r.totalDegree * b * (s + 2) ≤ a * b * (s + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    exact Nat.le_of_add_le_add_right (h3.trans ((Nat.add_le_add_right h1 _).trans
      ((Nat.add_le_add (Nat.add_le_add_right h2 _) h4).trans_eq (Nat.add_right_comm _ _ _))))
  ·
    refine HF.card_add_finrank_low_le _ S (fun x hx y hy => ?_) hs
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy₂
    rw [eval_add, eval_mul, (hS x hx).1, mul_zero, add_zero]
    exact (hS x hx).2 y₁ hy₁
end LeanVM.Protocol.Whir.AffineCombiner.Incid
end ScopeLvm6AffIncidSat
section ScopeLvm6AffIncid
namespace LeanVM.Protocol.Whir.AffineCombiner.Incid
open MvPolynomial Finset
variable {K : Type*} [Field K]
theorem mul_card_le_sum_card_filter {α β : Type*} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] {c : ℕ} (h : ∀ a ∈ s, c ≤ (t.filter (R a)).card) :
    c * s.card ≤ ∑ b ∈ t, (s.filter (R · b)).card := by
  calc c * s.card = ∑ _a ∈ s, c := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ s, (t.filter (R a)).card := sum_le_sum h
    _ = ∑ b ∈ t, (s.filter (R · b)).card := by simp only [card_filter]; exact sum_comm
theorem totalDegree_multiset_prod_eq {σ : Type*} (s : Multiset (MvPolynomial σ K))
    (h : (0 : MvPolynomial σ K) ∉ s) : s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.prod_zero, totalDegree_one, Multiset.map_zero, Multiset.sum_zero]
  | cons a s ih =>
    have ha : a ≠ 0 := fun h0 ↦ h (h0 ▸ Multiset.mem_cons_self 0 s)
    have hs : (0 : MvPolynomial σ K) ∉ s := fun h0 ↦ h (Multiset.mem_cons_of_mem h0)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain ha (Multiset.prod_ne_zero hs), ih hs]
theorem vfree_of_dvd {g r : MvPolynomial (Fin 3) K} (hg : g ≠ 0) (hV : ∀ m ∈ g.support, m 1 = 0)
    (h : r ∣ g) : ∀ m ∈ r.support, m 1 = 0 := by
  obtain ⟨q, rfl⟩ := h
  have h0 : degreeOf 1 (r * q) ≤ 0 := degreeOf_le_iff.mpr fun m hm ↦ (hV m hm).le
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at h0
  intro m hm
  exact Nat.le_zero.mp (degreeOf_le_iff.mp (by omega : degreeOf 1 r ≤ 0) m hm)
theorem eval_eq_zero_of_dvd {r p : MvPolynomial (Fin 3) K} (h : r ∣ p) {x : Fin 3 → K}
    (hx : eval x r = 0) : eval x p = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [RingHom.map_mul, hx, zero_mul]
theorem eval_pderiv_ne_zero_of_dvd {g r : MvPolynomial (Fin 3) K} (h : r ∣ g) {x : Fin 3 → K}
    (hx : eval x r = 0) (hg : eval x (pderiv 2 g) ≠ 0) : eval x (pderiv 2 r) ≠ 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [pderiv_mul, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, hx, zero_mul, add_zero] at hg
  exact left_ne_zero_of_mul hg
def OnSat (r G G' : MvPolynomial (Fin 3) K) (x : Fin 3 → K) : Prop :=
  ∀ y : MvPolynomial (Fin 3) K, (∃ N : ℕ, G' ^ N * y ∈ Ideal.span {r, G}) → eval x y = 0
open Classical in
theorem card_le_of_cuts_of_rigid [IsAlgClosed K] {ι : Type*} [Fintype ι]
    (g : MvPolynomial (Fin 3) K) (hg : g ≠ 0) (hV : ∀ m ∈ g.support, m 1 = 0)
    (cuts : ι → MvPolynomial (Fin 3) K) {v b A B : ℕ} (hv : g.totalDegree ≤ v)
    (hb : ∀ i, (cuts i).totalDegree ≤ b) (hBA : B < A) (S : Finset (Fin 3 → K))
    (hS : ∀ x ∈ S, eval x g = 0 ∧ eval x (pderiv 2 g) ≠ 0 ∧
      A ≤ (univ.filter fun i ↦ eval x (cuts i) = 0).card)
    (hrig : ∀ x ∈ S, ∀ y : Fin 3 → K, y ≠ x → eval y g = 0 → eval y (pderiv 2 g) ≠ 0 →
      ∀ C : Finset ι, B < C.card → (∀ i ∈ C, eval x (cuts i) = 0 ∧ eval y (cuts i) = 0) → False) :
    (S.card : ℚ) ≤ v * (((Fintype.card ι * b : ℕ) : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
  have hfac : ∀ r : MvPolynomial (Fin 3) K, Irreducible r → r ∣ g →
      (A - B) * ((A - B) * (S.filter fun x ↦ eval x r = 0).card) ≤
        Fintype.card ι * (Fintype.card ι * (r.totalDegree * b * b)) := by
    intro r hr hrg
    have hVr := vfree_of_dvd hg hV hrg
    have hsurf : ∀ x ∈ S.filter (fun x ↦ eval x r = 0),
        A - B ≤ (univ.filter fun i ↦ eval x (cuts i) = 0 ∧ ¬ r ∣ cuts i).card := by
      intro x hx
      obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
      obtain ⟨-, hxgZ, hxA⟩ := hS x hxS
      have hrZ := eval_pderiv_ne_zero_of_dvd hrg hxr hxgZ
      have hdiv : (univ.filter fun i ↦ r ∣ cuts i).card ≤ B := by
        by_contra hlt
        obtain ⟨z, hzx, hzr, -, hzH⟩ :=
          exists_ne_of_isolated r 0 (pderiv 2 g) hVr x hxr hrZ (map_zero _) hxgZ
        exact hrig x hxS z hzx (eval_eq_zero_of_dvd hrg hzr) hzH _ (not_le.mp hlt) fun i hi ↦
          ⟨eval_eq_zero_of_dvd (mem_filter.mp hi).2 hxr,
            eval_eq_zero_of_dvd (mem_filter.mp hi).2 hzr⟩
      have hsub : (univ.filter fun i ↦ eval x (cuts i) = 0) ⊆
          (univ.filter fun i ↦ eval x (cuts i) = 0 ∧ ¬ r ∣ cuts i) ∪
            (univ.filter fun i ↦ r ∣ cuts i) := by
        intro i hi
        simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢
        by_cases h : r ∣ cuts i
        · exact Or.inr h
        · exact Or.inl ⟨hi, h⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hcurve : ∀ x ∈ S.filter (fun x ↦ eval x r = 0), ∀ i, eval x (cuts i) = 0 →
        A - B ≤ (univ.filter fun j ↦ eval x (cuts j) = 0 ∧ OnSat r (cuts i) (cuts j) x).card := by
      intro x hx i hxi
      obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
      obtain ⟨-, hxgZ, hxA⟩ := hS x hxS
      have hrZ := eval_pderiv_ne_zero_of_dvd hrg hxr hxgZ
      have hbad : (univ.filter fun j ↦ eval x (cuts j) = 0 ∧ ¬ OnSat r (cuts i) (cuts j) x).card
          ≤ B := by
        by_contra hlt
        have hw : ∀ j ∈ univ.filter (fun j ↦ eval x (cuts j) = 0 ∧ ¬ OnSat r (cuts i) (cuts j) x),
            ∃ y, (∃ N : ℕ, cuts j ^ N * y ∈ Ideal.span {r, cuts i}) ∧ eval x y ≠ 0 := by
          intro j hj
          have h := (mem_filter.mp hj).2.2
          simp only [OnSat, not_forall, exists_prop] at h
          exact h
        choose! w hwN hwx using hw
        obtain ⟨z, hzx, hzr, hzi, hzH⟩ := exists_ne_of_isolated r (cuts i)
          ((∏ j ∈ univ.filter (fun j ↦ eval x (cuts j) = 0 ∧ ¬ OnSat r (cuts i) (cuts j) x), w j) *
            pderiv 2 g) hVr x hxr hrZ hxi
          (by rw [RingHom.map_mul, map_prod]; exact mul_ne_zero (prod_ne_zero_iff.mpr hwx) hxgZ)
        rw [RingHom.map_mul, map_prod] at hzH
        have hzw := prod_ne_zero_iff.mp (left_ne_zero_of_mul hzH)
        refine hrig x hxS z hzx (eval_eq_zero_of_dvd hrg hzr) (right_ne_zero_of_mul hzH) _
          (not_le.mp hlt) fun j hj ↦ ⟨(mem_filter.mp hj).2.1, ?_⟩
        obtain ⟨N, hN⟩ := hwN j hj
        obtain ⟨a, a', ha⟩ := Ideal.mem_span_pair.mp hN
        have h := congrArg (eval z) ha
        rw [RingHom.map_add, RingHom.map_mul, RingHom.map_mul, hzr, hzi, mul_zero, mul_zero,
          add_zero, RingHom.map_mul, RingHom.map_pow] at h
        by_contra hne
        exact mul_ne_zero (pow_ne_zero N hne) (hzw j hj) h.symm
      have hsub : (univ.filter fun j ↦ eval x (cuts j) = 0) ⊆
          (univ.filter fun j ↦ eval x (cuts j) = 0 ∧ OnSat r (cuts i) (cuts j) x) ∪
            (univ.filter fun j ↦ eval x (cuts j) = 0 ∧ ¬ OnSat r (cuts i) (cuts j) x) := by
        intro j hj
        simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
        by_cases h : OnSat r (cuts i) (cuts j) x
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr ⟨hj, h⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hi : ∀ i, (A - B) * ((S.filter fun x ↦ eval x r = 0).filter
        fun x ↦ eval x (cuts i) = 0 ∧ ¬ r ∣ cuts i).card ≤
          Fintype.card ι * (r.totalDegree * b * b) := by
      intro i
      by_cases hri : r ∣ cuts i
      · simp only [hri, not_true_eq_false, and_false, filter_false, card_empty, mul_zero,
          zero_le]
      calc (A - B) * ((S.filter fun x ↦ eval x r = 0).filter
            fun x ↦ eval x (cuts i) = 0 ∧ ¬ r ∣ cuts i).card
          ≤ ∑ j, (((S.filter fun x ↦ eval x r = 0).filter
              fun x ↦ eval x (cuts i) = 0 ∧ ¬ r ∣ cuts i).filter
                fun x ↦ eval x (cuts j) = 0 ∧ OnSat r (cuts i) (cuts j) x).card :=
            mul_card_le_sum_card_filter _ _ _ fun x hx ↦
              hcurve x (mem_filter.mp hx).1 i (mem_filter.mp hx).2.1
        _ ≤ ∑ _j : ι, r.totalDegree * b * b := sum_le_sum fun j _ ↦
            card_le_of_sat r (cuts i) (cuts j) hr hri le_rfl (hb i) (hb j) _ fun x hx ↦
              (mem_filter.mp hx).2
        _ = Fintype.card ι * (r.totalDegree * b * b) := by rw [sum_const, card_univ, smul_eq_mul]
    calc (A - B) * ((A - B) * (S.filter fun x ↦ eval x r = 0).card)
        ≤ (A - B) * ∑ i, ((S.filter fun x ↦ eval x r = 0).filter
            fun x ↦ eval x (cuts i) = 0 ∧ ¬ r ∣ cuts i).card :=
          Nat.mul_le_mul_left _ (mul_card_le_sum_card_filter _ _ _ hsurf)
      _ = ∑ i, (A - B) * ((S.filter fun x ↦ eval x r = 0).filter
            fun x ↦ eval x (cuts i) = 0 ∧ ¬ r ∣ cuts i).card := mul_sum _ _ _
      _ ≤ ∑ _i : ι, Fintype.card ι * (r.totalDegree * b * b) := sum_le_sum fun i _ ↦ hi i
      _ = Fintype.card ι * (Fintype.card ι * (r.totalDegree * b * b)) := by
        rw [sum_const, card_univ, smul_eq_mul]
  have hcover : S ⊆ (UniqueFactorizationMonoid.factors g).toFinset.biUnion
      fun r ↦ S.filter fun x ↦ eval x r = 0 := by
    intro x hx
    rw [mem_biUnion]
    have hprod : eval x (UniqueFactorizationMonoid.factors g).prod = 0 := by
      obtain ⟨w, hw⟩ := (UniqueFactorizationMonoid.factors_prod hg).symm.dvd
      rw [hw, RingHom.map_mul, (hS x hx).1, zero_mul]
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨r, hr, hr0⟩ := hprod
    exact ⟨r, Multiset.mem_toFinset.mpr hr, mem_filter.mpr ⟨hx, hr0⟩⟩
  have hdeg : ∑ r ∈ (UniqueFactorizationMonoid.factors g).toFinset, r.totalDegree ≤ v := by
    have hne : (0 : MvPolynomial (Fin 3) K) ∉ UniqueFactorizationMonoid.factors g := fun h ↦
      (UniqueFactorizationMonoid.irreducible_of_factor _ h).ne_zero rfl
    calc ∑ r ∈ (UniqueFactorizationMonoid.factors g).toFinset, r.totalDegree
        ≤ ((UniqueFactorizationMonoid.factors g).map totalDegree).sum := by
          rw [Finset.sum_multiset_map_count]
          exact sum_le_sum fun r hr ↦ by
            rw [smul_eq_mul]
            exact Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))
      _ = (UniqueFactorizationMonoid.factors g).prod.totalDegree :=
          (totalDegree_multiset_prod_eq _ hne).symm
      _ ≤ g.totalDegree :=
          totalDegree_le_of_dvd_of_isDomain (UniqueFactorizationMonoid.factors_prod hg).dvd hg
      _ ≤ v := hv
  have hmain : S.card * (A - B) ^ 2 ≤ v * (Fintype.card ι * b) ^ 2 := by
    calc S.card * (A - B) ^ 2 = (A - B) * ((A - B) * S.card) := by ring
      _ ≤ (A - B) * ((A - B) * ∑ r ∈ (UniqueFactorizationMonoid.factors g).toFinset,
            (S.filter fun x ↦ eval x r = 0).card) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le))
      _ = ∑ r ∈ (UniqueFactorizationMonoid.factors g).toFinset,
            (A - B) * ((A - B) * (S.filter fun x ↦ eval x r = 0).card) := by
          rw [mul_sum, mul_sum]
      _ ≤ ∑ r ∈ (UniqueFactorizationMonoid.factors g).toFinset,
            Fintype.card ι * (Fintype.card ι * (r.totalDegree * b * b)) := sum_le_sum fun r hr ↦
          hfac r (UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toFinset.mp hr))
            (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hr))
      _ = (∑ r ∈ (UniqueFactorizationMonoid.factors g).toFinset, r.totalDegree) *
            (Fintype.card ι * b) ^ 2 := by
          rw [sum_mul]
          exact sum_congr rfl fun r _ ↦ by ring
      _ ≤ v * (Fintype.card ι * b) ^ 2 := Nat.mul_le_mul_right _ hdeg
  have hAB : (0 : ℚ) < ((A - B : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hBA
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hAB 2)]
  exact_mod_cast hmain
end LeanVM.Protocol.Whir.AffineCombiner.Incid
end ScopeLvm6AffIncid
section ScopeLvm6AffFactorCount
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial Polynomial.UniversalHenselNumerator
section
section Persist
variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*}
  (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
  {k : Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k] [IsScalarTower L (RatFunc L) k]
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
omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
theorem natDegree_hatP_le (z : Fin 3 → k) : (hatP R e d h z).natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  rw [natDegree_X_sub_C, mul_one]
  exact (mem_Icc.mp hj).2
omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
theorem eval_hatP_center (z : Fin 3 → k) :
    (hatP R e d h z).eval (algebraMap (RatFunc L) k RatFunc.X ^ e) = z 2 := by
  rw [hatP, eval_add, eval_C, eval_finsetSum, add_eq_left]
  refine sum_eq_zero fun j hj ↦ ?_
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self]
  rw [zero_pow (by have := (mem_Icc.mp hj).1; omega), mul_zero]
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
  have hagree : Cs ⊆ agreeL dom f g P α β := by
    intro x hx
    have := hcut0 x hx
    rw [aeval_chartCut_chartPoint dom f g R e d h he hR hh hP hα hβ hroot hs0] at this
    have := (map_eq_zero_iff _ (algebraMap L k).injective).mp
      ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs0))
    rw [mem_agreeL]
    linear_combination this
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
section Surface
variable {L : Type*} [Field L]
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
section Count
variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
open Classical in
noncomputable def factorPairs (A B : ℕ) : Finset (F × F) :=
  univ.filter fun ab ↦ ∃ (P : L[X]) (α' β' : L), P.natDegree ≤ d ∧
    A ≤ (agreeL dom f g P ab.1 ab.2).card ∧ ¬ IsPersistent dom f g d B ab.1 ab.2 P ∧
    α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] (MvPolynomial.pderiv 2 R) ≠ 0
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
  have hV : ∀ m ∈ gk.support, m 1 = 0 := fun m hm ↦
    chartA_zero_zero_support R m (MvPolynomial.support_map_subset _ _ hm)
  have hgs : MvPolynomial.pderiv 2 gk = sk := by
    rw [MvPolynomial.pderiv_map, ← chartA_zero_one_eq_pderiv]
  have key := Incid.card_le_of_cuts_of_rigid (K := K) gk hgk hV cutk (A := A) (B := B) hv hdeg hBA
    (S.image pt0) ?_ ?_
  · rw [hcard]; exact key
  · intro z hz
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hz
    refine ⟨(hon ab hab).1, hgs ▸ (hon ab hab).2, (hPA ab hab).trans ?_⟩
    exact card_le_card fun x hx ↦ mem_filter.mpr ⟨mem_univ _, hcut0 ab hab x hx⟩
  ·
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
end ScopeLvm6AffFactorCount
end
