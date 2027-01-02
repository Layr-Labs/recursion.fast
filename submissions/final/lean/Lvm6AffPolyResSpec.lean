import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.BigOperators
import PackedBundle0054
import Mathlib.FieldTheory.Perfect
import Lvm6AffInterpolation
import Lvm6AffIncidIso
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import PackedBundle0046
import LvmMPXNtt
section
section
namespace Polynomial
variable {R S K : Type*} [CommRing R] [CommRing S] [Field K] {m n : ℕ}
theorem map_resultant_eq_zero_of_common_root (φ : R →+* S) (f g : R[X])
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) (u : S)
    (hfu : (f.map φ).eval u = 0) (hgu : (g.map φ).eval u = 0) :
    φ (resultant f g m n) = 0 := by
  obtain ⟨p, q, -, -, hbezout⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg hmn
  have heval := congrArg (fun r : R[X] ↦ (r.map φ).eval u) hbezout
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul, eval_C, hfu, hgu,
    zero_mul, add_zero] at heval
  exact heval.symm
end Polynomial
end
section
section ScopeLvm6AffPolyFracRes
section
namespace Polynomial
variable {R K : Type*} [CommRing R]
theorem resultant_derivative_ne_zero_of_separable [IsDomain R] (f : R[X]) (hsep : f.Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
  have hf : f ≠ 0 := hsep.ne_zero
  have hdegree := natDegree_derivative_le f
  rw [← Nat.add_sub_of_le hdegree,
    resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (resultant_ne_zero f f.derivative hsep)
variable [Field K]
variable [Algebra R K] [IsFractionRing R K]
theorem resultant_derivative_ne_zero_of_separable_map_fractionField (f : R[X])
    (hsep : (f.map (algebraMap R K)).Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
  have hdeg : (f.map (algebraMap R K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective R K) f
  have hne := resultant_derivative_ne_zero_of_separable _ hsep
  rw [hdeg, derivative_map, resultant_map_map] at hne
  exact fun hz => hne (by rw [hz, map_zero])
theorem separable_map_of_irreducible_of_derivative_ne_zero [IsGCDMonoid R]
    (f : R[X]) (hirr : Irreducible f) (hder : f.derivative ≠ 0) :
    (f.map (algebraMap R K)).Separable := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  have hdeg : f.natDegree ≠ 0 := fun h ↦ hder (by
    rw [eq_C_of_natDegree_eq_zero h, derivative_C])
  have hmap : Irreducible (f.map (algebraMap R K)) :=
    ((hirr.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map).mp hirr
  refine (separable_iff_derivative_ne_zero hmap).mpr ?_
  rw [derivative_map]
  exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hder
theorem resultant_derivative_ne_zero_of_irreducible [IsDomain R] [IsGCDMonoid R]
    (f : R[X]) (hirr : Irreducible f) (hder : f.derivative ≠ 0) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 :=
  resultant_derivative_ne_zero_of_separable_map_fractionField (K := FractionRing R) f
    (separable_map_of_irreducible_of_derivative_ne_zero f hirr hder)
end Polynomial
end
end ScopeLvm6AffPolyFracRes
section ScopeLvm6AffPolyFrob
section
namespace Polynomial
section NoZeroDivisors
variable {R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [CharP R p]
theorem exists_frobeniusContraction (P : R[X]) (hP : 0 < P.natDegree) :
    ∃ e : ℕ, ∃ G : R[X],
      derivative G ≠ 0 ∧
      expand R (p ^ e) G = P ∧
      G.natDegree * p ^ e = P.natDegree ∧
      0 < G.natDegree := by
  induction hN : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind N ih =>
      by_cases hder : derivative P = 0
      · have : Nontrivial R := ⟨⟨P.leadingCoeff, 0, leadingCoeff_ne_zero.mpr
          (ne_zero_of_natDegree_gt hP)⟩⟩
        rcases eq_or_ne p 0 with rfl | hp
        · have : CharZero R := CharP.charP_to_charZero R
          exact absurd (derivative_eq_zero.mp hder) hP.ne'
        have hp1 : 1 < p := by
          have := CharP.char_ne_one R p
          omega
        let Q := contract p P
        have hQP : expand R p Q = P := expand_contract p hder hp
        have hdeg : Q.natDegree * p = P.natDegree := by
          rw [← natDegree_expand p Q, hQP]
        have hQpos : 0 < Q.natDegree := by
          by_contra hQ
          rw [Nat.eq_zero_of_not_pos hQ, zero_mul] at hdeg
          omega
        have hQlt : Q.natDegree < P.natDegree := by
          rw [← hdeg]
          exact lt_mul_of_one_lt_right hQpos hp1
        obtain ⟨e, G, hGder, hGQ, hGdeg, hGpos⟩ :=
          ih Q.natDegree (by omega) Q hQpos rfl
        refine ⟨e + 1, G, hGder, ?_, ?_, hGpos⟩
        · rw [pow_succ', ← expand_expand, hGQ, hQP]
        · rw [pow_succ, ← mul_assoc, hGdeg, hdeg, hN]
      · exact ⟨0, P, hder, by simp, by simpa using hN, hP⟩
theorem exists_irreducible_frobeniusContraction {P : R[X]}
    (hPpos : 0 < P.natDegree) (hP : Irreducible P) :
    ∃ e : ℕ, ∃ G : R[X],
      derivative G ≠ 0 ∧
      expand R (p ^ e) G = P ∧
      G.natDegree * p ^ e = P.natDegree ∧
      0 < G.natDegree ∧
      Irreducible G := by
  obtain ⟨e, G, hGder, hGP, hGdeg, hGpos⟩ := exists_frobeniusContraction p P hPpos
  refine ⟨e, G, hGder, hGP, hGdeg, hGpos, ?_⟩
  have : Nontrivial R := ⟨⟨P.leadingCoeff, 0, leadingCoeff_ne_zero.mpr hP.ne_zero⟩⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hpe : p ^ e ≠ 0 := by
    intro h
    rw [h, mul_zero] at hGdeg
    omega
  apply of_irreducible_expand hpe
  rwa [hGP]
end NoZeroDivisors
section ExpChar
variable {R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [ExpChar R p]
theorem exists_irreducible_frobeniusContraction_expChar {P : R[X]}
    (hPpos : 0 < P.natDegree) (hP : Irreducible P) :
    ∃ e : ℕ, ∃ G : R[X],
      derivative G ≠ 0 ∧
      expand R (p ^ e) G = P ∧
      G.natDegree * p ^ e = P.natDegree ∧
      0 < G.natDegree ∧
      Irreducible G := by
  rcases ‹ExpChar R p› with _ | hp
  · refine ⟨0, P, ?_, by simp, by simp, hPpos, hP⟩
    rw [ne_eq, derivative_eq_zero]
    exact hPpos.ne'
  · exact exists_irreducible_frobeniusContraction _ hPpos hP
end ExpChar
section FractionRing
variable {R K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
  [Field K] [Algebra R K] [IsFractionRing R K] (p : ℕ) [CharP R p]
end FractionRing
end Polynomial
end
end ScopeLvm6AffPolyFrob
end
section
section ScopeLvm6AffPolyResDeg
section
namespace Polynomial
variable {R : Type*} [CommRing R]
theorem coeff_derivative_natDegree_le (P : Polynomial (Polynomial R)) (j : ℕ) :
    (P.derivative.coeff j).natDegree ≤ (P.coeff (j + 1)).natDegree := by
  rw [coeff_derivative]
  rw [show (j : Polynomial R) + 1 = C ((j : R) + 1) by simp only [map_add, map_natCast, map_one]]
  exact natDegree_mul_C_le _ _
theorem natDegree_resultant_add_mul_le_of_coeff_add_le
    (P Q : Polynomial (Polynomial R)) (m n dP dQ : ℕ)
    (hP : ∀ i ≤ m, i + (P.coeff i).natDegree ≤ dP)
    (hQ : ∀ i ≤ n, i + (Q.coeff i).natDegree ≤ dQ) :
    (resultant P Q m n).natDegree + m * n ≤ n * dP + m * dQ := by
  classical
  let M := sylvester P Q m n
  let w : Fin (m + n) → ℕ :=
    Fin.addCases (fun c : Fin m ↦ dQ + c) (fun c : Fin n ↦ dP + c)
  have hentry (σ : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) (hne : M (σ i) i ≠ 0) :
      (M (σ i) i).natDegree + σ i ≤ w i := by
    cases i using Fin.addCases with
    | left j =>
      have hM : M (σ (.castAdd n j)) (.castAdd n j) =
          if (σ (.castAdd n j) : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + n) then
            Q.coeff ((σ (.castAdd n j) : ℕ) - j) else 0 := by
        simp only [sylvester, Set.mem_Icc, Matrix.of_apply, Fin.addCases_left, M]
      rw [hM] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hb := hQ ((σ (.castAdd n j) : ℕ) - j) (by have := h.2; omega)
        have hl := h.1
        simp only [w, Fin.addCases_left]
        omega
      · exact absurd rfl hne
    | right j =>
      have hM : M (σ (.natAdd m j)) (.natAdd m j) =
          if (σ (.natAdd m j) : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + m) then
            P.coeff ((σ (.natAdd m j) : ℕ) - j) else 0 := by
        simp only [sylvester, Set.mem_Icc, Matrix.of_apply, Fin.addCases_right, M]
      rw [hM] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hb := hP ((σ (.natAdd m j) : ℕ) - j) (by have := h.2; omega)
        have hl := h.1
        simp only [w, Fin.addCases_right]
        omega
      · exact absurd rfl hne
  set S := (∑ c : Fin m, (c : ℕ)) + ∑ c : Fin n, (c : ℕ)
  have hw : ∑ i, w i = m * dQ + n * dP + S := by
    simp only [w, S, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hidx : ∑ i : Fin (m + n), (i : ℕ) = m * n + S := by
    simp only [S, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hmn : m * n ≤ n * dP := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left n ((Nat.le_add_right m _).trans (hP m le_rfl))
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + n)))),
      (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree ≤ n * dP + m * dQ - m * n := by
    intro σ _
    refine (natDegree_smul_le _ _).trans ?_
    by_cases hz : ∃ i, M (σ i) i = 0
    · obtain ⟨i, hi⟩ := hz
      have hprod : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod, natDegree_zero]
      exact Nat.zero_le _
    · simp only [not_exists] at hz
      have h1 := natDegree_prod_le Finset.univ (fun i ↦ M (σ i) i)
      have h2 : ∑ i, ((M (σ i) i).natDegree + σ i) ≤ ∑ i, w i :=
        Finset.sum_le_sum fun i _ ↦ hentry σ i (hz i)
      have h3 : ∑ i, ((σ i : Fin (m + n)) : ℕ) = ∑ i : Fin (m + n), (i : ℕ) :=
        Equiv.sum_comp σ (fun i ↦ (i : ℕ))
      rw [Finset.sum_add_distrib, h3, hw, hidx] at h2
      omega
  have hdet := natDegree_sum_le_of_forall_le _ _ hterm
  rw [← Matrix.det_apply] at hdet
  change M.det.natDegree + m * n ≤ _
  omega
theorem natDegree_resultant_derivative_padded_add_sq_le
    (A : Polynomial (Polynomial R)) (b j : ℕ)
    (hA : ∀ i ≤ b, i + (A.coeff i).natDegree ≤ j) :
    (resultant A A.derivative b (b - 1)).natDegree + b ^ 2 ≤ (2 * b - 1) * j := by
  rcases b with _ | k
  · simp only [zero_tsub, resultant_zero_right_deg, pow_zero, natDegree_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero, zero_mul, Std.le_refl]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := hA (k + 1) le_rfl; omega⟩
  have hQ : ∀ i ≤ k, i + (A.derivative.coeff i).natDegree ≤ j' := fun i hi ↦ by
    have h1 := coeff_derivative_natDegree_le A i
    have h2 := hA (i + 1) (by omega)
    omega
  have h := natDegree_resultant_add_mul_le_of_coeff_add_le A A.derivative (k + 1) k (j' + 1) j'
    hA hQ
  rw [Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have e : k * (j' + 1) + (k + 1) * j' + (k + 1) ^ 2 = (2 * k + 1) * (j' + 1) + (k + 1) * k := by
    ring
  omega
theorem natDegree_resultant_derivative_padded_le_of_coeff_add_le
    (A : Polynomial (Polynomial R)) (b j : ℕ)
    (hA : ∀ i ≤ b, i + (A.coeff i).natDegree ≤ j) :
    (resultant A A.derivative b (b - 1)).natDegree ≤ (2 * b - 1) * j - b ^ 2 :=
  Nat.le_sub_of_add_le (natDegree_resultant_derivative_padded_add_sq_le A b j hA)
end Polynomial
end
end ScopeLvm6AffPolyResDeg
section ScopeLvm6AffReducedFactor
namespace LeanVM.Protocol.Whir.AffineCombiner
open Polynomial
section
variable {L : Type*} [Field L]
theorem nested_ringHom_ext {S : Type*} [Semiring S] {f g : L[X][X][X] →+* S}
    (h0 : ∀ c : L, f (C (C (C c))) = g (C (C (C c)))) (h1 : f (C (C X)) = g (C (C X)))
    (h2 : f (C X) = g (C X)) (h3 : f X = g X) : f = g := by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) h3
  have hC : f.comp C = g.comp C := by
    refine Polynomial.ringHom_ext (fun b ↦ ?_) h2
    have : (f.comp C).comp C = (g.comp C).comp C :=
      Polynomial.ringHom_ext (fun c ↦ h0 c) h1
    exact congrArg (fun φ : L[X] →+* S ↦ φ b) this
  exact congrArg (fun φ : L[X][X] →+* S ↦ φ a) hC
theorem trivEval_X_eq (y z : L[X]) (A : L[X][X][X]) :
    trivEval X y z A = (A.map (evalRingHom y)).eval z := by
  rw [eval_map]
  have : eval₂RingHom (eval₂RingHom (C : L →+* L[X]) X) y = evalRingHom y := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) (by simp only [coe_eval₂RingHom, eval₂_X,
        coe_evalRingHom, eval_X])
    simp only [coe_eval₂RingHom, eval₂_C, eval₂_C_X, coe_evalRingHom, eval_C]
  simp only [trivEval, coe_eval₂RingHom, this]
theorem map_trivEval (φ : L[X] →+* L[X]) (hφ : ∀ c, φ (C c) = C c) (x y z : L[X])
    (A : L[X][X][X]) : φ (trivEval x y z A) = trivEval (φ x) (φ y) (φ z) A := by
  have : φ.comp (trivEval x y z) = trivEval (φ x) (φ y) (φ z) :=
    nested_ringHom_ext (fun c ↦ by simp only [trivEval, RingHom.coe_comp, coe_eval₂RingHom,
        Function.comp_apply, eval₂_C, hφ]) (by simp [trivEval])
      (by simp only [trivEval, RingHom.coe_comp, coe_eval₂RingHom, Function.comp_apply, eval₂_C,
          eval₂_X]) (by simp [trivEval])
  exact congrArg (fun ψ : L[X][X][X] →+* L[X] ↦ ψ A) this
theorem trivEval_expand (x y z : L[X]) (e : ℕ) (A : L[X][X][X]) :
    trivEval x y z (expand _ e A) = trivEval x y (z ^ e) A := by
  simp only [trivEval, coe_eval₂RingHom, expand_eq_comp_X_pow, eval₂_comp, eval₂_X_pow]
variable {p : ℕ} [Fact p.Prime] [CharP L p] [PerfectRing L p]
theorem exists_reducedFactor (q : MvPolynomial (Fin 3) L) (hq : Irreducible q)
    (hZ : 0 < MvPolynomial.degreeOf 2 q) :
    ∃ (R : MvPolynomial (Fin 3) L) (κ : ℕ), Irreducible R ∧ MvPolynomial.pderiv 2 R ≠ 0 ∧
      1 ≤ yzDeg R ∧ yzDeg R ≤ yzDeg q ∧ p ^ κ ≤ MvPolynomial.degreeOf 2 q ∧
      ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] q = 0 →
        ∀ α' β' : L, α' ^ p ^ κ = α → β' ^ p ^ κ = β →
          MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ)] R = 0 := by
  classical
  set A := trivEquiv L q with hA
  have hAirr : Irreducible A := (MulEquiv.irreducible_iff (trivEquiv L).toMulEquiv).mpr hq
  have hApos : 0 < A.natDegree := by
    obtain ⟨m, hm, hm2⟩ : ∃ m ∈ q.support, 0 < m 2 := by
      by_contra h
      push Not at h
      have : MvPolynomial.degreeOf 2 q ≤ 0 := by
        rw [MvPolynomial.degreeOf_le_iff]; intro m hm; exact h m hm
      omega
    have hc : ((A.coeff (m 2)).coeff (m 1)).coeff (m 0) ≠ 0 := by
      rw [hA, coeff_trivEquiv]; exact MvPolynomial.mem_support_iff.mp hm
    exact lt_of_lt_of_le hm2 (le_natDegree_of_ne_zero (fun h ↦ hc (by rw [h]; simp only [
        Fin.isValue, coeff_zero])))
  obtain ⟨κ, G, hGd, hGA, -, hGpos, hGirr⟩ :=
    exists_irreducible_frobeniusContraction_expChar p hApos hAirr
  set e := p ^ κ with he
  have he0 : 0 < e := pow_pos (Fact.out : p.Prime).pos κ
  set σ : L ≃+* L := (iterateFrobeniusEquiv L p κ).symm
  set Ψ : L[X][X][X] ≃+* L[X][X][X] := mapEquiv (mapEquiv (mapEquiv σ))
  set R := (trivEquiv L).symm (Ψ G) with hRdef
  have hRt : trivEquiv L R = Ψ G := by simp only [hRdef, AlgEquiv.apply_symm_apply]
  have hcoeffR : ∀ m, R.coeff m = σ (((G.coeff (m 2)).coeff (m 1)).coeff (m 0)) := by
    intro m
    rw [← coeff_trivEquiv, hRt]
    simp only [mapEquiv_apply, Fin.isValue, coeff_map, RingHom.coe_coe, Ψ]
  have hcoeffq : ∀ i j k, q.coeff (tri k j (e * i)) = ((G.coeff i).coeff j).coeff k := by
    intro i j k
    rw [← coeff_trivEquiv, tri_two, tri_one, tri_zero, ← hA, ← hGA, coeff_expand_mul' he0]
  have hσ : ∀ c, σ c = 0 ↔ c = 0 := fun c ↦ map_eq_zero_iff σ σ.injective
  refine ⟨R, κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRdef]
    exact (MulEquiv.irreducible_iff (trivEquiv L).symm.toMulEquiv).mpr
      ((MulEquiv.irreducible_iff Ψ.toMulEquiv).mpr hGirr)
  · intro h0
    apply hGd
    have := congrArg (trivEquiv L) h0
    rw [trivEquiv_pderiv, hRt, map_zero] at this
    have hΨd : derivative (Ψ G) = Ψ (derivative G) := by
      simp only [mapEquiv_apply, derivative_map, Ψ]
    rw [hΨd] at this
    exact (map_eq_zero_iff Ψ Ψ.injective).mp this
  ·
    obtain ⟨j, hj⟩ : ∃ j, (G.coeff G.natDegree).coeff j ≠ 0 := by
      by_contra h; push Not at h
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hGpos)) (Polynomial.ext h)
    obtain ⟨k, hk⟩ : ∃ k, ((G.coeff G.natDegree).coeff j).coeff k ≠ 0 := by
      by_contra h; push Not at h
      exact hj (Polynomial.ext h)
    have hmem : tri k j G.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, hcoeffR]
      simpa only [Fin.isValue, tri_two, coeff_natDegree, tri_one, tri_zero, ne_eq, hσ] using hk
    have := le_yzDeg hmem
    simp only [tri_one, tri_two] at this
    omega
  · rw [yzDeg_le_iff]
    intro m hm
    have hc : ((G.coeff (m 2)).coeff (m 1)).coeff (m 0) ≠ 0 := by
      have := MvPolynomial.mem_support_iff.mp hm
      rwa [hcoeffR, Ne, hσ] at this
    have hmq : tri (m 0) (m 1) (e * m 2) ∈ q.support := by
      rw [MvPolynomial.mem_support_iff, hcoeffq]; exact hc
    have := le_yzDeg hmq
    simp only [tri_one, tri_two] at this
    have : m 2 ≤ e * m 2 := Nat.le_mul_of_pos_left _ he0
    omega
  · obtain ⟨j, hj⟩ : ∃ j, (G.coeff G.natDegree).coeff j ≠ 0 := by
      by_contra h; push Not at h
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hGpos)) (Polynomial.ext h)
    obtain ⟨k, hk⟩ : ∃ k, ((G.coeff G.natDegree).coeff j).coeff k ≠ 0 := by
      by_contra h; push Not at h
      exact hj (Polynomial.ext h)
    have hmq : tri k j (e * G.natDegree) ∈ q.support := by
      rw [MvPolynomial.mem_support_iff, hcoeffq]; exact hk
    have := MvPolynomial.monomial_le_degreeOf 2 hmq
    simp only [tri_two] at this
    exact le_trans (Nat.le_mul_of_pos_right _ hGpos) this
  ·
    intro α β P hqP α' β' hα hβ
    set frob : L[X] →+* L[X] := iterateFrobenius L[X] p κ
    have hfrob (x : L[X]) : frob x = x ^ e := rfl
    set cmp : L[X] →+* L[X] := compRingHom (X ^ e)
    have hRfrob : frob (MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R) =
        trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) G := by
      rw [← trivEval_trivEquiv, hRt]
      have : frob.comp ((trivEval X (C α' + C β' * X) (P.comp (X ^ e))).comp Ψ.toRingHom) =
          trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) := by
        refine nested_ringHom_ext (fun c ↦ ?_) ?_ ?_ ?_
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ψ,
            mapEquiv_apply, map_C, trivEval, coe_eval₂RingHom, eval₂_C, hfrob]
          rw [← C_pow, show σ c ^ e = c from (iterateFrobeniusEquiv L p κ).apply_symm_apply c]
        · simp only [trivEval, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, coe_eval₂RingHom,
            RingHom.coe_coe, Function.comp_apply, mapEquiv_apply, map_C, map_X, eval₂_C, eval₂_X,
            hfrob, Ψ]
        · simp only [trivEval, he, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, coe_eval₂RingHom,
            RingHom.coe_coe, Function.comp_apply, mapEquiv_apply, map_C, map_X, eval₂_C, eval₂_X,
            hfrob, add_pow_char_pow, ← C_pow, hα, mul_pow, hβ, Ψ]
        · simp only [trivEval, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, coe_eval₂RingHom,
            RingHom.coe_coe, Function.comp_apply, mapEquiv_apply, map_X, eval₂_X, hfrob, Ψ]
      exact congrArg (fun φ : L[X][X][X] →+* L[X] ↦ φ G) this
    have hqfrob : cmp (MvPolynomial.aeval ![X, C α + C β * X, P] q) =
        trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) G := by
      rw [← trivEval_trivEquiv, ← hA, ← hGA, trivEval_expand, map_trivEval cmp
        (fun c ↦ by simp only [coe_compRingHom, C_comp, cmp])]
      simp only [coe_compRingHom, X_comp, add_comp, C_comp, mul_comp, pow_comp, cmp]
    rw [hqP, map_zero, ← hRfrob, hfrob] at hqfrob
    exact pow_eq_zero_iff he0.ne' |>.mp hqfrob.symm
end
end LeanVM.Protocol.Whir.AffineCombiner
end ScopeLvm6AffReducedFactor
section ScopeLvm6AffExcluded
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {L : Type*} [Field L]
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
end ScopeLvm6AffExcluded
end
section
section ScopeLvm6AffMca
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
theorem card_excSet_le_persistent_add {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    (b : ρ → L) (π : L →ₗ[F] (ρ → F))
    (hπ : ∀ c : ρ → F, π (∑ r, algebraMap F L (c r) * b r) = c)
    (f g : ρ → ι → F) {d A B : ℕ} (hgap : Fintype.card ι * (d + 1) < B * B) :
    (excSet dom f g d A).card ≤ nAffPersistent (Fintype.card F) (Fintype.card ι) d B +
      (nonpersSet dom (packW b f) (packW b g) d A B).card := by
  refine (card_le_card (excSet_subset_excSetL dom b π hπ f g d A)).trans
    ((card_excSetL_le dom _ _ d A B).trans ?_)
  exact Nat.add_le_add_right (card_persSet_le dom _ _ hgap) _
def NonpersistentCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ f g : ι → L, ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B
def InterpolantCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ (f g : ι → L) (Q : MvPolynomial (Fin 3) L), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D) →
    (∀ α β P, IsExcTriple dom f g d A α β P → MvPolynomial.aeval ![X, linL α β, P] Q = 0) →
    ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B
omit [DecidableEq ι] in
theorem nonpersistentCount_of_interpolant {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (hQ : InterpolantCount L dom d A m D B) : NonpersistentCount L dom d A m D B := by
  intro f g
  obtain ⟨Q, hQ0, hsupp, hvan⟩ := exists_interpolant dom f g hadm.2.2.1 hadm.2.2.2.2.1
  refine hQ f g Q hQ0 (fun s hs ↦ ⟨(hsupp s hs).1, (hsupp s hs).2.1⟩) fun α β P hP ↦ ?_
  exact hvan (linL α β) P (natDegree_linL_le α β) hP.1 _ hP.2.1 fun x hx ↦
    (mem_agreeL dom f g P α β x).mp hx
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
end
end LeanVM.Protocol.Whir.AffineCombiner
end ScopeLvm6AffMca
section ScopeLvm6AffReduction
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
open Classical in
structure ExcludedFactorization (Q : MvPolynomial (Fin 3) L) (p D M : ℕ) where
  r : ℕ
  R : Fin r → MvPolynomial (Fin 3) L
  κ : Fin r → ℕ
  h : Fin r → ℕ
  cpoly : MvPolynomial (Fin 2) L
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
  have hF : ∀ i, ((Fs i).card : ℚ) ≤
      4 * d ^ 2 * (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    intro i
    have := card_factorPairs_le dom f g (fac.R i) (p ^ fac.κ i) d (fac.h i) (κ := fac.κ i) rfl
      (fac.deg_R i) hd (fac.one_le_h i) hdB hBA hAn
    refine this.trans (le_of_eq ?_)
    push_cast
    ring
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
  have hE : (fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ) ≤ D ^ 2 := by
    have hsq := sum_sq_le_sq_sum univ fac.h
    have hle : ∑ i, fac.h i * (fac.h i - 1) ≤ ∑ i, fac.h i ^ 2 :=
      sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcY : fac.cY ≤ fac.cY ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    calc fac.cY + ∑ i, fac.h i * (fac.h i - 1) ≤ fac.cY ^ 2 + (∑ i, fac.h i) ^ 2 :=
          add_le_add hcY (hle.trans hsq)
      _ ≤ (fac.cY + ∑ i, fac.h i) ^ 2 := by rw [add_sq]; omega
      _ ≤ D ^ 2 := Nat.pow_le_pow_left fac.deg_sum 2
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
def Lemma43 (F : Type*) [Field F] [Fintype F] (p D M : ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin 3) (AlgebraicClosure F), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ M) →
    Nonempty (ExcludedFactorization (F := F) Q p D M)
theorem card_excSet_le_nAff_of_lemma43 {p : ℕ} [Fact p.Prime] [CharP F p] {ρ : Type*}
    [Fintype ρ] (dom : ι ↪ F) {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (h43 : Lemma43 F p D (bigM d A m D)) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_excSet_le_nAff dom hadm (interpolantCount_of_factorization dom hadm h43) f g
end
end LeanVM.Protocol.Whir.AffineCombiner
end ScopeLvm6AffReduction
section ScopeLvm6AffLemma43
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
section L43
open Classical in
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
theorem lemma43 (D M : ℕ) : Lemma43 F p D M := by
  classical
  intro Q hQ hsupp
  set L := AlgebraicClosure F
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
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
theorem card_excSet_le_nAff' (p : ℕ) [Fact p.Prime] [CharP F p] (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B :=
  card_excSet_le_nAff_of_lemma43 dom hadm (lemma43 (p := p) D _) f g
end Final
end
end LeanVM.Protocol.Whir.AffineCombiner
end ScopeLvm6AffLemma43
section ScopeLvm6AffFoldRel
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
open Classical in
def NearPair (dom : ι ↪ F) (f g : ρ → ι → F) (d : ℕ) (S : Finset ι)
    (p : (ρ → F[X]) × (ρ → F[X])) : Prop :=
  DegLE d p.1 ∧ DegLE d p.2 ∧
    (S.filter fun x ↦ ∃ r, (p.1 r).eval (dom x) ≠ f r x ∨ (p.2 r).eval (dom x) ≠ g r x).card ≤ 1
open Classical in
noncomputable def foldBadR (dom : ι ↪ F) (f g : ρ → ι → F) (A d : ℕ)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c u₀ v c₀ c₁ : F)
    (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop) : Finset (F × F) :=
  univ.filter fun t ↦ ∃ P ∈ tupleList dom (foldW dom f g t.1 t.2) A d,
    (∀ p, NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p → Bp p) ∧
      ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ P
variable [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}
theorem card_foldBadR_le (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F := by
  classical
  set pairs := (pairList dom f g (A - 1) d).filter Bp
  let B2 : (ρ → F[X]) × (ρ → F[X]) → Finset (F × F) := fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p ∈ pairs, (B2 p).card ≤ 2 * Fintype.card F := by
    intro p hp
    obtain ⟨hp, hBp⟩ := mem_filter.mp hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht := (mem_filter.mp ht).2
      simp only [ClaimHolds, map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _, by linear_combination ht⟩
    · rintro ⟨ha₀, ha₁, -, -, -⟩
      apply hviol p hp hBp
      linear_combination ha₁ + ha₀
  have hsub : foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆
      excSet dom g f d A ∪ pairs.biUnion B2 := by
    intro t ht
    obtain ⟨P, hP, hpull, hclaim⟩ := (mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE : IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U, V, hU, hV, hPUV, hloss⟩ : ∃ U V, IsWitness dom g f d t.1 t.2 P U V := by
      by_contra hw
      exact hE ⟨P, hP.1, hP.2, hw⟩
    let p : (ρ → F[X]) × (ρ → F[X]) := (V, U)
    set S := agree dom P (comb dom g f t.1 t.2) with hS
    have hagr : S.filter (fun x ↦ ¬ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x) ⊆ agree dom p.1 f ∩ agree dom p.2 g := by
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.mp hx
      simp only [not_exists, not_or, not_not] at hx
      exact mem_inter.mpr ⟨(mem_agree _ _ _ _).mpr fun r ↦ (hx r).2,
        (mem_agree _ _ _ _).mpr fun r ↦ (hx r).1⟩
    have hcardS : A ≤ S.card := hP.2
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x ↦ ∃ r,
      (U r).eval (dom x) ≠ g r x ∨ (V r).eval (dom x) ≠ f r x)
    have hloss' : (S.filter fun x ↦ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x).card ≤ 1 := by
      convert hloss
    have hA1 : A - 1 ≤ (agree dom p.1 f ∩ agree dom p.2 g).card :=
      le_trans (by omega) (card_le_card hagr)
    have hdV : DegLE d V := fun r ↦ (hV r).trans (Nat.sub_le _ _)
    have hnear : NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p := by
      refine ⟨hdV, hU, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss'⟩
      ext x
      simp only [mem_filter, hS, foldW]
      exact and_congr_right fun _ ↦ exists_congr fun r ↦ or_comm
    have hp : p ∈ pairs :=
      mem_filter.mpr ⟨(mem_pairList _ _ _ _ _ _).mpr ⟨hdV, hU, hA1⟩, hpull p hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    have hPeq : (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) = P := by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (excSet dom g f d A).card + pairs.card * (2 * Fintype.card F) := by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _ ≤ (excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F) := by
        gcongr
        exact (card_filter_le _ _).trans (card_pairList_le_jl dom f g (A - 1) d hgap)
    _ = _ := by ring
theorem card_foldBadR_le_nAff' (p : ℕ) [Fact p.Prime] [CharP F p] {m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Bp q → Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have h := card_foldBadR_le dom f g hgap Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
  have hmca := card_excSet_le_nAff' p dom hadm g f
  calc ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ)
      ≤ ((excSet dom g f d A).card : ℚ) +
          2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr
end
end LeanVM.Protocol.Whir.AffineCombiner
end ScopeLvm6AffFoldRel
section ScopeLvm6Aff
namespace Lvm6.Aff
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner
variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
theorem card_excSet_le_nAff (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  have := ringChar.charP F
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_excSet_le_nAff' (ringChar F) dom hadm f g
theorem card_foldBadR_le_nAff [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {d A m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Bp q → Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have := ringChar.charP F
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_foldBadR_le_nAff' dom f g (ringChar F) hgap hadm Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
end Lvm6.Aff
end ScopeLvm6Aff
end
section
section ScopeLvmXCopy
namespace Lvm.X
open RecursionFast
attribute [local irreducible] entryK storeM
  def ySr : ℕ := 64
  def yDs : ℕ := 65
  def yStr : ℕ := 66
  def yV : ℕ := 67
  def yC : ℕ := 68
  def yN : ℕ := 69
def mcpBody : XIR :=
  .seq (.load yV ySr) (.seq (.store yDs yV) (.blk [.op .add ySr ySr yStr, .op .add yDs yDs cOne]))
def mcpLoop (n : ℕ) : XIR := .seq (.blk [.const yN (toWord n)]) (.loopK yC yN (toWord n) mcpBody)
def mcpIR (n src str dst : ℕ) : XIR :=
  .seq (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)])
    (mcpLoop n)
def zeroBody : XIR := .seq (.store yDs yV) (.blk [.op .add yDs yDs cOne])
def zeroIR (n dst : ℕ) : XIR :=
  .seq (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)])
    (.loopK yC yN (toWord n) zeroBody)
theorem wf_mcpIR (n src str dst : ℕ) : WF (mcpIR n src str dst) := by
  simp +decide [mcpIR, mcpLoop, mcpBody, WF, Writes, Prim.dst, ySr, yDs, yStr, yV, yC, yN, cTmp,
    regs]
theorem wf_zeroIR (n dst : ℕ) : WF (zeroIR n dst) := by
  simp +decide [zeroIR, zeroBody, WF, Writes, Prim.dst, yDs, yV, yC, yN, cTmp, regs]
theorem noLoopT_mcpIR (n src str dst : ℕ) : NoLoopT (mcpIR n src str dst) := by
  simp [mcpIR, mcpLoop, mcpBody, NoLoopT]
theorem noLoopT_zeroIR (n dst : ℕ) : NoLoopT (zeroIR n dst) := by
  simp [zeroIR, zeroBody, NoLoopT]
theorem outs_mcpIR (n src str dst t : ℕ) : outs (mcpIR n src str dst) t = 0 := by
  simp [mcpIR, mcpLoop, mcpBody, outs]
theorem outs_zeroIR (n dst t : ℕ) : outs (zeroIR n dst) t = 0 := by
  simp [zeroIR, zeroBody, outs]
theorem cost_mcpIR (n src str dst t : ℕ) (hn : n < 2 ^ 64) :
    cost (mcpIR n src str dst) t = 16 + 13 * n := by
  simp only [mcpIR, mcpLoop, mcpBody, cost, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn]
  norm_num; ring
theorem cost_zeroIR (n dst t : ℕ) (hn : n < 2 ^ 64) : cost (zeroIR n dst) t = 14 + 9 * n := by
  simp only [zeroIR, zeroBody, cost, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hn]
  norm_num; ring
theorem mcpBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a d k : ℕ} (ha2 : a + k < 2 ^ 64)
    (hd : regs ≤ d) (hd2 : d + 1 < 2 ^ 64) (hds : d < s.M.size)
    (hS : rd s.M ySr = toWord a) (hD : rd s.M yDs = toWord d) (hK : rd s.M yStr = toWord k) :
    rd (semXIR I mcpBody s).M d = rd s.M a ∧
    rd (semXIR I mcpBody s).M ySr = toWord (a + k) ∧
    rd (semXIR I mcpBody s).M yDs = toWord (d + 1) ∧
    (∀ r, r ≠ yV → r ≠ ySr → r ≠ yDs → r ≠ cTmp → r ≠ d → rd (semXIR I mcpBody s).M r = rd s.M r) ∧
    Inv (semXIR I mcpBody s).M := by
  have hs := hM.1
  simp only [regs] at hs hd
  rw [mcpBody, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := yV) (p := ySr) (by decide) (by decide) hS
    (by (clear * - ha2; omega))
  have z1 := size_sem I (.load yV ySr) s
  generalize semXIR I (.load yV ySr) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := yDs) (v := yV) (x := d) (by decide) (by decide)
    (by rw [l2 _ (by decide), hD]) (by simp only [regs]; (clear * - hd; omega)) (by (clear * - hd hd2; omega)) (by (clear * - hds z1; omega))
  have z2 := size_sem I (.store yDs yV) s1
  generalize semXIR I (.store yDs yV) s1 = s2 at c1 c2 hM2 z2
  have hdr : ∀ r, r < regs → r ≠ d := fun r hr => by simp only [regs] at hr; (clear * - hd hd2 hr; omega)
  have e2 : ∀ r, r ≠ yV → r ≠ cTmp → r ≠ d → rd s2.M r = rd s.M r := fun r h1 h2 h3 =>
    (c2 r h3 h2).trans (l2 r h1)
  have h1 : rd s2.M cOne = 1 := hM2.2 0 (by decide)
  refine ⟨?_, ?_, ?_, fun r r1 r2 r3 r4 r5 => ?_, inv_sem I (P := .blk [.op .add ySr ySr yStr,
    .op .add yDs yDs cOne]) (by simp +decide [WF, Prim.dst, ySr, yDs]) hM2⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, ySr, yDs]; (clear * - hd hd2; omega)), c1, l1]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [ySr]; (clear * - hs z1 z2; omega)),
      e2 _ (by decide) (by decide) (hdr _ (by decide)), e2 _ (by decide) (by decide)
        (hdr _ (by decide)), hS, hK, add_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, yDs]; (clear * - hs z1 z2; omega)), rd_set_ne (by decide),
      rd_set_ne (by decide), e2 _ (by decide) (by decide) (hdr _ (by decide)), hD, h1,
      add_one_toWord]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst]; exact ⟨Ne.symm r2, Ne.symm r3⟩),
      e2 r r1 r4 r5]
def KeepC (r : ℕ) : Prop := r ≠ yV ∧ r ≠ ySr ∧ r ≠ yDs ∧ r ≠ yC ∧ r ≠ yN ∧ r ≠ cTmp
theorem keepC_of_regs {r : ℕ} (h : regs ≤ r) : KeepC r := by
  simp only [KeepC, regs, yV, ySr, yDs, yC, yN, cTmp] at *; (clear * - r h; omega)
theorem mcpLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ}
    (hn : n < 2 ^ 64) (hsrc2 : src + str * n < 2 ^ 64) (hdst : regs ≤ dst)
    (hdst2 : dst + n < 2 ^ 64) (hdsts : dst + n ≤ s.M.size)
    (hdisj : ∀ i < n, src + str * i < dst ∨ dst + n ≤ src + str * i)
    (hsrcR : ∀ i < n, regs ≤ src + str * i)
    (hS : rd s.M ySr = toWord src) (hD : rd s.M yDs = toWord dst) (hK : rd s.M yStr = toWord str) :
    (∀ i < n, rd (semXIR I (mcpLoop n) s).M (dst + i) = rd s.M (src + str * i)) ∧
    (∀ r, KeepC r → (r < dst ∨ dst + n ≤ r) → rd (semXIR I (mcpLoop n) s).M r = rd s.M r) ∧
    Inv (semXIR I (mcpLoop n) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst
  rw [mcpLoop, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const yN (toWord n)]) (by simp +decide [WF, Prim.dst, yN]) hM
  have n0 : rd (semXIR I (.blk [.const yN (toWord n)]) s).M yN = toWord n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [yN]; (clear * - hs; omega))]
  have k0 : ∀ r, r ≠ yN → rd (semXIR I (.blk [.const yN (toWord n)]) s).M r = rd s.M r :=
    fun r hr => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z0 := size_sem I (.blk [.const yN (toWord n)]) s
  generalize semXIR I (.blk [.const yN (toWord n)]) s = s0 at hM0 n0 k0 z0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M ySr = toWord (src + str * j) ∧ rd s'.M yDs = toWord (dst + j) ∧
    rd s'.M yStr = toWord str ∧ (∀ i < j, rd s'.M (dst + i) = rd s.M (src + str * i)) ∧
    (∀ r, KeepC r → (r < dst ∨ dst + j ≤ r) → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ yC → i ≠ cTmp → rd (entryK yC yN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK yC yN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun r hr _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hS, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hD, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hK]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hE _ r4 r6, k0 _ r5]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS yC (semXIR I mcpBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hsj : src + str * j + str ≤ src + str * n := by
      have := Nat.mul_le_mul_left str (show j + 1 ≤ n by (clear * - hj; omega)); rw [Nat.mul_succ] at this; (clear * - this; omega)
    obtain ⟨b1, b2, b3, b4, hM'⟩ := mcpBody_sem I s' i1 (a := src + str * j) (d := dst + j)
      (k := str) (by (clear * - hsrc2 hsj; omega)) (by simp only [regs]; (clear * - hdst; omega)) (by (clear * - hdst2 hj; omega)) (by (clear * - hdsts z0 h0 hj i2; omega)) i3 i4 i5
    have hd : ∀ x, x ≠ yC → rd (decS yC (semXIR I mcpBody s')).M x =
        rd (semXIR I mcpBody s').M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS hM' (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_,
      fun i hi => ?_, fun r hr hr2 => ?_⟩
    · rw [hd _ (by decide), b2, Nat.mul_succ, Nat.add_assoc]
    · rw [hd _ (by decide), b3, Nat.add_assoc]
    · rw [hd _ (by decide), b4 _ (by decide) (by decide) (by decide) (by decide)
        (by simp only [yStr, regs] at *; (clear * - hdst; omega)), i5]
    · have hdx : ∀ x, regs ≤ x → x ≠ yC := fun x hx => by simp only [yC, regs] at *; (clear * - hx; omega)
      rw [hd _ (hdx _ (by simp only [regs]; (clear * - hdst; omega)))]
      by_cases hij : i = j
      · subst hij
        rw [b1, i7 _ (keepC_of_regs (hsrcR i (by (clear * - hj; omega))))
          ((hdisj i hj).imp_right (fun h => by (clear * - hj h; omega)))]
      · have hk := keepC_of_regs (show regs ≤ dst + i by simp only [regs]; (clear * - hdst; omega))
        rw [b4 _ hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.2 (by (clear * - hij; omega)), i6 i (by (clear * - hi hij; omega))]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hd _ r4, b4 r r1 r2 r3 r6 (by (clear * - hn hj hr2 r1 r2 r3 r4 r5 r6; omega)), i7 r ⟨r1, r2, r3, r4, r5, r6⟩ (by (clear * - hr2 r1 r2 r3 r4 r5 r6; omega))]
  have hfin := loopK_run I mcpBody P s0 hM0 (c := yC) (n := yN) (K := n) (by decide) (by decide)
    (by decide) n0 hn h0 hstep
  exact ⟨hfin.2.2.2.2.2.1, fun r hr hr2 => hfin.2.2.2.2.2.2 r hr hr2, hfin.1⟩
theorem mcpIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ}
    (hn : n < 2 ^ 64) (hsrc2 : src + str * n < 2 ^ 64) (hstr : str < 2 ^ 64) (hdst : regs ≤ dst)
    (hdst2 : dst + n < 2 ^ 64) (hdsts : dst + n ≤ s.M.size)
    (hdisj : ∀ i < n, src + str * i < dst ∨ dst + n ≤ src + str * i)
    (hsrcR : ∀ i < n, regs ≤ src + str * i) :
    (∀ i < n, rd (semXIR I (mcpIR n src str dst) s).M (dst + i) = rd s.M (src + str * i)) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + n ≤ r) → rd (semXIR I (mcpIR n src str dst) s).M r = rd s.M r) ∧
    Inv (semXIR I (mcpIR n src str dst) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst
  rw [mcpIR, semXIR_seq]
  have w0 : WF (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)]) :=
    by simp +decide [WF, Prim.dst, ySr, yStr, yDs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s
  have r0 : rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M ySr = toWord src ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yDs = toWord dst ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yStr = toWord str := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, ySr, yStr, yDs]; (clear * - s I n src str dst hs z0; omega))) only [rd_set_self, rd_set_ne]
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
      .const yDs (toWord dst)]) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, ySr, yStr, yDs] <;> (clear * - hr; omega)
  generalize semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s = s0 at hM0 z0 r0 k0
  obtain ⟨a1, a2, a3⟩ := mcpLoop_sem I s0 hM0 hn hsrc2 (by simp only [regs]; (clear * - hdst; omega)) hdst2 (by (clear * - hdsts z0; omega))
    hdisj hsrcR r0.1 r0.2.1 r0.2.2
  refine ⟨fun i hi => ?_, fun r hr hr2 => ?_, a3⟩
  · rw [a1 i hi, k0 _ (hsrcR i hi)]
  · rw [a2 r (keepC_of_regs hr) hr2, k0 r hr]
theorem zeroIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {n dst : ℕ} (hn : n < 2 ^ 64)
    (hdst : regs ≤ dst) (hdst2 : dst + n < 2 ^ 64) (hdsts : dst + n ≤ s.M.size) :
    (∀ i < n, rd (semXIR I (zeroIR n dst) s).M (dst + i) = 0) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + n ≤ r) → rd (semXIR I (zeroIR n dst) s).M r = rd s.M r) ∧
    Inv (semXIR I (zeroIR n dst) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst
  rw [zeroIR, semXIR_seq]
  have w0 : WF (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) := by
    simp +decide [WF, Prim.dst, yV, yDs, yN]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s
  have r0 : rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s).M
        yV = 0 ∧
      rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s).M yDs =
        toWord dst ∧
      rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s).M yN =
        toWord n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, yV, yDs, yN]; (clear * - s I n dst hs z0; omega))) only [rd_set_self, rd_set_ne]
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk [.const yV 0, .const yDs (toWord dst),
      .const yN (toWord n)]) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, yV, yDs, yN] <;> (clear * - hr; omega)
  generalize semXIR I (.blk [.const yV 0, .const yDs (toWord dst), .const yN (toWord n)]) s = s0
    at hM0 z0 r0 k0
  obtain ⟨v0, d0, n0⟩ := r0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M yV = 0 ∧ rd s'.M yDs = toWord (dst + j) ∧ (∀ i < j, rd s'.M (dst + i) = 0) ∧
    (∀ r, regs ≤ r → (r < dst ∨ dst + j ≤ r) → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ yC → i ≠ cTmp → rd (entryK yC yN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK yC yN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun r hr _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), v0]
    · rw [hE _ (by decide) (by decide), d0, Nat.add_zero]
    · simp only [regs] at hr
      rw [hE _ (by simp only [yC]; (clear * - hr; omega)) (by simp only [cTmp]; (clear * - hr; omega)), k0 r (by simp only [regs]; omega)]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS yC (semXIR I zeroBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    rw [zeroBody, semXIR_seq]
    obtain ⟨c1, c2, hM1⟩ := store_sem I s' i1 (p := yDs) (v := yV) (x := dst + j) (by decide)
      (by decide) i4 (by simp only [regs]; (clear * - hdst; omega)) (by (clear * - hdst2 hj; omega)) (by (clear * - hdsts z0 h0 hj i2; omega))
    have z1 := size_sem I (.store yDs yV) s'
    generalize semXIR I (.store yDs yV) s' = s1 at c1 c2 hM1 z1
    have hs1 := hM1.1
    simp only [regs] at hs1
    have hdr : ∀ r, r < regs → r ≠ dst + j := fun r hr => by simp only [regs] at hr; (clear * - hn hdst hdst2 hj hr; omega)
    have b2 : ∀ r, r ≠ yDs → rd (semXIR I (.blk [.op .add yDs yDs cOne]) s1).M r = rd s1.M r :=
      fun r hr => rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; exact Ne.symm hr)
    have hM2 := inv_sem I (P := .blk [.op .add yDs yDs cOne]) (by simp +decide [WF, Prim.dst, yDs]) hM1
    have hd : ∀ x, x ≠ yC → rd (decS yC (semXIR I (.blk [.op .add yDs yDs cOne]) s1)).M x =
        rd (semXIR I (.blk [.op .add yDs yDs cOne]) s1).M x := fun x hx => rd_decS (Ne.symm hx) _
    have hx : ∀ x, regs ≤ x → x ≠ yC ∧ x ≠ yDs ∧ x ≠ cTmp := fun x hx => by
      simp only [regs, yC, yDs, cTmp] at *; (clear * - hx; omega)
    refine ⟨inv_decS hM2 (by decide), by rw [size_decS, size_sem, z1, i2], ?_, ?_,
      fun i hi => ?_, fun r hr hr2 => ?_⟩
    · rw [hd _ (by decide), b2 _ (by decide), c2 _ (hdr _ (by decide)) (by decide), i3]
    · rw [hd _ (by decide), sem_blk']; simp only [runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by simp only [yDs]; (clear * - hs z0 h0 i2 z1; omega)), c2 _ (hdr _ (by decide)) (by decide), i4,
        c2 _ (hdr _ (by decide)) (by decide), show rd s'.M cOne = 1 from i1.2 0 (by decide),
        add_one_toWord, Nat.add_assoc]
    · obtain ⟨x1, x2, x3⟩ := hx (dst + i) (by simp only [regs]; (clear * - hdst; omega))
      rw [hd _ x1, b2 _ x2]
      by_cases hij : i = j
      · subst hij; rw [c1, i3]
      · rw [c2 _ (by (clear * - hij; omega)) x3, i5 i (by (clear * - hi hij; omega))]
    · obtain ⟨x1, x2, x3⟩ := hx r hr
      rw [hd _ x1, b2 _ x2, c2 _ (by (clear * - hn hj hr2 x1 x2 x3; omega)) x3, i6 r hr (by (clear * - hr2 x1 x2 x3; omega))]
  have hfin := loopK_run I zeroBody P s0 hM0 (c := yC) (n := yN) (K := n) (by decide) (by decide)
    (by decide) n0 hn h0 hstep
  exact ⟨hfin.2.2.2.2.1, hfin.2.2.2.2.2, hfin.1⟩
end Lvm.X
end ScopeLvmXCopy
section ScopeLvmXNtt2
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
attribute [local irreducible] entryK storeM
theorem rdK_eq {M M' : Mem} {a b : ℕ} (h : rd M a = rd M' b) : rdK M a = rdK M' b := by
  rw [rdK, rdK, h]
theorem rdK_decS {c a : ℕ} (s : St) (h0 : c ≠ a) : rdK (decS c s).M a = rdK s.M a :=
  rdK_eq (rd_decS h0 s)
theorem addK_frame (I : Array Word) (s : St) {d a b i : ℕ} (h : i ≠ d) :
    rd (semXIR I (addK d a b) s).M i = rd s.M i := xorC_frame d a b h s.M
theorem mulK_frame (I : Array Word) (s : St) {d a b i : ℕ} (h0 : 9 ≤ i) (h1 : i ≠ d) :
    rd (semXIR I (mulK d a b) s).M i = rd s.M i := by
  rw [mulK, sem_blk]; exact mulKC_frame _ _ _ (.inr h0) h1 _
theorem wK_acc (a g : Word) (p : Prop) [Decidable p] :
    wK (a ^^^ (if p then g else 0)) = wK a + if p then wK g else 0 := by
  by_cases h : p
  · simp only [if_pos h]; rfl
  · simp only [if_neg h, add_zero, xor_zero']
theorem lo_arithIR : Lo arithIR := by
  simp +decide only [arithIR, addK, Lo, Prim.dst, fU, fW, fH, fT, fN, mulK_lo_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]
theorem arith_sem (I : Array Word) (s : St) (hM : Inv s.M) {a b : ℕ}
    (ha2 : a < 2 ^ 64) (hb : regs ≤ b) (hb2 : b < 2 ^ 64)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I arithIR s).M fN = rdK s.M a + rdK s.M fAl * (rdK s.M b + rdK s.M a) ∧
    rdK (semXIR I arithIR s).M fH = rdK s.M b + rdK s.M a := by
  have hs := hM.1
  simp only [regs] at hs hb
  rw [arithIR, semXIR_seq]
  obtain ⟨u1, u3, hM1⟩ := load_sem I s hM (d := fU) (p := rAL) (by decide) (by decide) hAL ha2
  generalize semXIR I (.load fU rAL) s = s1 at u1 u3 hM1
  have hAH1 : rd s1.M rAH = toWord b := (u3 _ (by decide)).trans hAH
  have hal1 : rdK s1.M fAl = rdK s.M fAl := rdK_eq (u3 _ (by decide))
  have hb1 : rdK s1.M b = rdK s.M b := rdK_eq (u3 _ (by simp only [fU]; omega))
  rw [semXIR_seq]
  obtain ⟨w1, w3, hM2⟩ := load_sem I s1 hM1 (d := fW) (p := rAH) (by decide) (by decide) hAH1 hb2
  generalize semXIR I (.load fW rAH) s1 = s2 at w1 w3 hM2
  have hu2 : rdK s2.M fU = rdK s.M a := (rdK_eq (w3 _ (by decide))).trans (rdK_eq u1)
  have hal2 : rdK s2.M fAl = rdK s.M fAl := (rdK_eq (w3 _ (by decide))).trans hal1
  have hw2 : rdK s2.M fW = rdK s.M b := (rdK_eq w1).trans hb1
  rw [semXIR_seq]
  have h3 := addK_sem (I := I) (s := s2) hM2 (d := fH) (a := fW) (b := fU) (by decide)
  have f3 : ∀ i, i ≠ fH → rd (semXIR I (addK fH fW fU) s2).M i = rd s2.M i :=
    fun i h => addK_frame I s2 h
  have hM3 := inv_sem I (wf_addK fH fW fU (by decide)) hM2
  generalize semXIR I (addK fH fW fU) s2 = s3 at h3 f3 hM3
  rw [semXIR_seq]
  have h4 := mulK_sem (I := I) (s := s3) hM3 (d := fT) (a := fAl) (b := fH) (by decide) (by decide)
    (by decide) (by decide)
  have f4 : ∀ i, 9 ≤ i → i ≠ fT → rd (semXIR I (mulK fT fAl fH) s3).M i = rd s3.M i :=
    fun i h0 h1 => mulK_frame I s3 h0 h1
  have hM4 := inv_sem I (wf_mulK fT fAl fH (by decide)) hM3
  have hu3 : rdK s3.M fU = rdK s.M a := (rdK_eq (f3 _ (by decide))).trans hu2
  have hal3 : rdK s3.M fAl = rdK s.M fAl := (rdK_eq (f3 _ (by decide))).trans hal2
  generalize semXIR I (mulK fT fAl fH) s3 = s4 at h4 f4 hM4
  have h5 := addK_sem (I := I) (s := s4) hM4 (d := fN) (a := fU) (b := fT) (by decide)
  have hu4 : rdK s4.M fU = rdK s.M a := (rdK_eq (f4 _ (by decide) (by decide))).trans hu3
  have hh4 : rdK s4.M fH = rdK s.M b + rdK s.M a := by
    rw [rdK_eq (f4 _ (by decide) (by decide)), h3, hw2, hu2]
  refine ⟨?_, ?_⟩
  · rw [h5, h4, hu4, hal3, h3, hw2, hu2]
  · rw [← hh4]; exact rdK_eq (addK_frame I s4 (by decide))
theorem pairPs_sem (I : Array Word) (s : St) (hM : Inv s.M) {A l q : ℕ} (hq : q < 2 ^ 64)
    (hP : 2 ^ l < 2 ^ 64) (hQ : rd s.M rQ = toWord q) (hP2 : rd s.M rP2 = toWord (2 ^ l))
    (hA0 : rd s.M rA0 = toWord A) :
    rd (semXIR I (.blk pairPs) s).M rBs = toWord (baseP l q) ∧
    rd (semXIR I (.blk pairPs) s).M rAL = toWord (A + loP l q) ∧
    rd (semXIR I (.blk pairPs) s).M rAH = toWord (A + hiP l q) := by
  have hs := hM.1
  simp only [regs] at hs
  have e : q / 2 ^ l * (2 ^ l + 2 ^ l) = baseP l q := by rw [baseP, two_pow_succ_eq]
  simp only [semXIR, runPrims, pairPs, List.foldl, Prim.run]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp (disch := first | decide | (simp only [size_set, uT1, uX, uT2, rBs, rAL, rAH]; omega)) only
    [rd_set_self, rd_set_ne] <;>
  simp only [hQ, hP2, hA0, divu_toWord hq hP, remu_toWord hq hP, add_toWord, mul_toWord, e]
  all_goals first | rfl | (congr 1; simp only [hiP, loP]; ring)
end Lvm.X
end ScopeLvmXNtt2
section ScopeLvmXNtt3
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
attribute [local irreducible] entryK storeM
theorem wK_add_one (a : Word) : wK (a ^^^ 1) = wK a + 1 := wK_xor a 1
theorem wf_row0Body : WF row0Body := by
  simp +decide only [row0Body, WF, Prim.dst, fG, rTa, uI, cTmp, and_true]
theorem plusOne_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    rdK (semXIR I (.blk [.op .xor fW fU cOne]) s).M fW = rdK s.M fU + 1 ∧
    ∀ x, x ≠ fW → rd (semXIR I (.blk [.op .xor fW fU cOne]) s).M x = rd s.M x := by
  have hs := hM.1
  simp only [regs] at hs
  refine ⟨?_, fun x h1 => rd_runPrims_of_not_writes (by
    simp [Prim.dst]; exact Ne.symm h1) _⟩
  simp only [semXIR, runPrims, List.foldl, Prim.run, rdK]
  simp (disch := first | decide | (simp only [size_set, fW]; omega)) only [rd_set_self, rd_set_ne]
  rw [show rd s.M cOne = 1 from hM.2 0 (by decide), eval_xor]
  exact wK_add_one _
theorem wf_plusOne : WF (.blk [.op .xor fW fU cOne]) := by
  simp +decide only [WF, Prim.dst, fW]
end Lvm.X
end ScopeLvmXNtt3
section ScopeLvmXNtt4
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
attribute [local irreducible] entryK storeM runPrims
theorem lo_farithIR : Lo farithIR := by
  simp +decide only [farithIR, addK, Lo, Prim.dst, fU, fW, fH, fT, fN, mulK_lo_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]
theorem farith_sem (I : Array Word) (s : St) (hM : Inv s.M) {a b : ℕ}
    (ha2 : a < 2 ^ 64) (hb : regs ≤ b) (hb2 : b < 2 ^ 64)
    (hAL : rd s.M rAL = toWord a) (hAH : rd s.M rAH = toWord b) :
    rdK (semXIR I farithIR s).M fN = rdK s.M a + rdK s.M fAl * rdK s.M b ∧
    rdK (semXIR I farithIR s).M fH = rdK s.M a + rdK s.M fAl * rdK s.M b + rdK s.M b := by
  have hs := hM.1
  simp only [regs] at hs hb
  rw [farithIR, semXIR_seq]
  obtain ⟨u1, u3, hM1⟩ := load_sem I s hM (d := fU) (p := rAL) (by decide) (by decide) hAL ha2
  generalize semXIR I (.load fU rAL) s = s1 at u1 u3 hM1
  have hAH1 : rd s1.M rAH = toWord b := (u3 _ (by decide)).trans hAH
  have hal1 : rdK s1.M fAl = rdK s.M fAl := rdK_eq (u3 _ (by decide))
  have hb1 : rdK s1.M b = rdK s.M b := rdK_eq (u3 _ (by simp only [fU]; omega))
  rw [semXIR_seq]
  obtain ⟨w1, w3, hM2⟩ := load_sem I s1 hM1 (d := fW) (p := rAH) (by decide) (by decide) hAH1 hb2
  generalize semXIR I (.load fW rAH) s1 = s2 at w1 w3 hM2
  have hu2 : rdK s2.M fU = rdK s.M a := (rdK_eq (w3 _ (by decide))).trans (rdK_eq u1)
  have hal2 : rdK s2.M fAl = rdK s.M fAl := (rdK_eq (w3 _ (by decide))).trans hal1
  have hw2 : rdK s2.M fW = rdK s.M b := (rdK_eq w1).trans hb1
  rw [semXIR_seq]
  have h3 := mulK_sem (I := I) (s := s2) hM2 (d := fT) (a := fAl) (b := fW) (by decide) (by decide)
    (by decide) (by decide)
  have f3 : ∀ i, 9 ≤ i → i ≠ fT → rd (semXIR I (mulK fT fAl fW) s2).M i = rd s2.M i :=
    fun i h0 h1 => mulK_frame I s2 h0 h1
  have hM3 := inv_sem I (wf_mulK fT fAl fW (by decide)) hM2
  generalize semXIR I (mulK fT fAl fW) s2 = s3 at h3 f3 hM3
  have hu3 : rdK s3.M fU = rdK s.M a := (rdK_eq (f3 _ (by decide) (by decide))).trans hu2
  have hw3 : rdK s3.M fW = rdK s.M b := (rdK_eq (f3 _ (by decide) (by decide))).trans hw2
  rw [semXIR_seq]
  have h4 := addK_sem (I := I) (s := s3) hM3 (d := fN) (a := fU) (b := fT) (by decide)
  have f4 : ∀ i, i ≠ fN → rd (semXIR I (addK fN fU fT) s3).M i = rd s3.M i :=
    fun i h => addK_frame I s3 h
  have hM4 := inv_sem I (wf_addK fN fU fT (by decide)) hM3
  generalize semXIR I (addK fN fU fT) s3 = s4 at h4 f4 hM4
  have hw4 : rdK s4.M fW = rdK s.M b := (rdK_eq (f4 _ (by decide))).trans hw3
  have hn4 : rdK s4.M fN = rdK s.M a + rdK s.M fAl * rdK s.M b := by rw [h4, hu3, h3, hal2, hw2]
  have h5 := addK_sem (I := I) (s := s4) hM4 (d := fH) (a := fN) (b := fW) (by decide)
  refine ⟨?_, ?_⟩
  · rw [← hn4]; exact rdK_eq (addK_frame I s4 (by decide))
  · rw [h5, hn4, hw4]
end Lvm.X
end ScopeLvmXNtt4
end
