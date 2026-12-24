import Lvm6AffPolyResSpec
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Expand

section ScopeLvm6AffPolyFracRes
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from Verified-zkEVM/ArkLib `ArkLib/Data/Polynomial/FractionFieldResultant.lean` @
-- 31ff7dd (Apache License 2.0, see `LICENSE-ArkLib`). Changed: module system stripped (`module`, `public import`,
-- `@[expose] public section`); imports renamed ArkLib `Data.Polynomial.*` -> `Lvm6AffPoly*`; nothing else.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/







/-!
# Separability resultants over a fraction field

The derivative resultant padded to degrees `d` and `d - 1` is nonzero whenever the
polynomial becomes separable over its fraction field. The derivative may have degree
strictly below `d - 1`, as happens for `Y^p - Y` in characteristic `p`.
The actual-degree resultant also provides a Bezout certificate after arbitrary coefficient
maps, including maps that lower polynomial degrees. These two specialization statements are the
case `m = f.natDegree`, `n = g.natDegree` of the declared-degree statements in
`ArkLib.Data.Polynomial.ResultantSpecialization`.

This generalizes the large-characteristic argument in Remco Bloemen's BCHKS formalization,
`ProximityPrize/SubmissionLower/BCHKSConcreteGoodSpecialization.lean`, lines 272–316, at
https://github.com/proximity-prize/proximity-prize/commit/19bc7d3e21b2261257e1961acd720b2c395d87e1.
The proof uses Mathlib's padding identity instead of requiring that differentiation retain
the leading term. No donor proof is copied.

## Irreducible polynomials

`resultant_derivative_ne_zero_of_irreducible`: over a GCD domain `R`, an irreducible `f : R[X]`
with `f.derivative ≠ 0` has `resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0`. The
intermediate `separable_map_of_irreducible_of_derivative_ne_zero` gives separability over the
fraction field by Gauss's lemma. This is ported from ArkLib revision
`a5aa2677fee4e3a79d6bb05136631cce4a08587d`,
`ArkLib/ToMathlib/Polynomial/SeparableResultant.lean`,
`separableResultant_ne_zero_of_irreducible`, which is stated for `A : F[X][X]` over a field `F`,
with an explicit fraction field and the hypotheses `A.natDegree = b` and `0 < b`. Here the
coefficient ring is any GCD domain, the fraction field is `FractionRing R`, and `0 < b` is
dropped because it follows from `f.derivative ≠ 0`. The source's
`separableResultant A b = resultant A.derivative A (b - 1) b` equals the resultant here by
`resultant_comm_sub_one`.

## References

* [Ben-Sasson, E., Carmon, D., Haböck, U., Kopparty, S., Saraf, S.,
  *On Proximity Gaps for Reed--Solomon Codes*][BCHKS25], Section 3.2.
-/

section

namespace Polynomial

variable {R K : Type*} [CommRing R]

/-- Padding the derivative degree preserves the nonzero resultant of a separable polynomial.
This also covers nonzero constant polynomials, where both dimensions are zero. -/
theorem resultant_derivative_ne_zero_of_separable [IsDomain R] (f : R[X]) (hsep : f.Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
  have hf : f ≠ 0 := hsep.ne_zero
  have hdegree := natDegree_derivative_le f
  rw [← Nat.add_sub_of_le hdegree,
    resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (resultant_ne_zero f f.derivative hsep)

variable [Field K]

/-- The original resultant provides a coprimality certificate after any coefficient map to a
field where its value remains nonzero. No preservation of degrees under the map is required. -/
theorem isCoprime_map_of_resultant_ne_zero (φ : R →+* K) (f g : R[X])
    (hdegree : 0 < f.natDegree + g.natDegree) (hres : φ (resultant f g) ≠ 0) :
    IsCoprime (f.map φ) (g.map φ) :=
  isCoprime_map_of_resultant_padded_ne_zero φ f g le_rfl le_rfl (by omega) hres

/-- Nonvanishing of the original derivative resultant after specialization is sufficient for
separability, including specializations where the outer polynomial degree drops. -/
theorem separable_map_of_resultant_derivative_ne_zero (φ : R →+* K) (f : R[X])
    (hdegree : 0 < f.natDegree) (hres : φ (resultant f f.derivative) ≠ 0) :
    (f.map φ).Separable := by
  rw [separable_def, derivative_map]
  exact isCoprime_map_of_resultant_ne_zero φ f f.derivative
    (hdegree.trans_le (Nat.le_add_right _ _)) hres

/-- Separability over the fraction field gives a nonzero actual-degree derivative resultant
in the coefficient domain. This does not assert a Bezout identity equal to one over that domain. -/
theorem resultant_derivative_ne_zero_of_fractionField_separable
    [Algebra R K] [IsFractionRing R K] (f : R[X])
    (hf : (f.map (algebraMap R K)).Separable) : resultant f f.derivative ≠ 0 := by
  have hres := resultant_ne_zero (f.map (algebraMap R K))
    (f.map (algebraMap R K)).derivative hf
  rw [derivative_map] at hres
  simp only [natDegree_map_eq_of_injective (IsFractionRing.injective R K),
    resultant_map_map] at hres
  exact fun h ↦ hres (by simp [h])

variable [Algebra R K] [IsFractionRing R K]

/-- Fraction-field separability gives a nonzero derivative resultant in the original domain.
No ring-level Bezout identity or restriction on the characteristic is assumed. -/
theorem resultant_derivative_ne_zero_of_separable_map_fractionField (f : R[X])
    (hsep : (f.map (algebraMap R K)).Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
  have hdeg : (f.map (algebraMap R K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective R K) f
  have hne := resultant_derivative_ne_zero_of_separable _ hsep
  rw [hdeg, derivative_map, resultant_map_map] at hne
  exact fun hz => hne (by rw [hz, map_zero])

/-- Over a GCD ring `R` with fraction field `K`, an irreducible polynomial `f : R[X]` with
nonzero derivative becomes separable over `K`. The embedding into `K` makes `R` a domain.

A nonzero derivative forces `0 < f.natDegree`, so `f` is primitive (`Irreducible.isPrimitive`),
and Gauss's lemma (`IsPrimitive.irreducible_iff_irreducible_map_fraction_map`) makes `f`
irreducible over `K`. An irreducible polynomial over a field is separable exactly when its
derivative is nonzero. The hypothesis `hder` is needed: over `𝔽₂[t]`, `Y ^ 2 - t` is
irreducible and has derivative `0`. `IsGCDMonoid R` is the hypothesis of Mathlib's Gauss lemma
for primitive, not necessarily monic, polynomials. -/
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

/-- Over a GCD domain `R`, an irreducible polynomial `f : R[X]` with nonzero derivative has a
nonzero padded derivative resultant: `resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0`.

This combines `separable_map_of_irreducible_of_derivative_ne_zero` over `FractionRing R` with
`resultant_derivative_ne_zero_of_separable_map_fractionField`. Both hypotheses are needed.
Irreducibility: `Y ^ 2` over `ℚ[t]` has nonzero derivative `2 * Y` and a common root `0` with
it. Nonzero derivative: `Y ^ 2 - t` over `𝔽₂[t]` is irreducible and its derivative is `0`, so the
resultant vanishes. The degree `0 < f.natDegree` is not a separate hypothesis, because a constant
has derivative `0`. The derivative may have degree below `f.natDegree - 1`. The theorem applies
with `R = F[X]` for a field `F`, which is the bivariate case. -/
theorem resultant_derivative_ne_zero_of_irreducible [IsDomain R] [IsGCDMonoid R]
    (f : R[X]) (hirr : Irreducible f) (hder : f.derivative ≠ 0) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 :=
  resultant_derivative_ne_zero_of_separable_map_fractionField (K := FractionRing R) f
    (separable_map_of_irreducible_of_derivative_ne_zero f hirr hder)

end Polynomial

end
end ScopeLvm6AffPolyFracRes

section ScopeLvm6AffPolyFrob
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from Verified-zkEVM/ArkLib `ArkLib/Data/Polynomial/FrobeniusContraction.lean` @
-- 31ff7dd (Apache License 2.0, see `LICENSE-ArkLib`). Changed: module system stripped (`module`, `public import`,
-- `@[expose] public section`); imports renamed ArkLib `Data.Polynomial.*` -> `Lvm6AffPoly*`; nothing else.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/




/-!
# Frobenius contraction over a coefficient ring without zero divisors

Let `R` be a commutative ring without zero divisors of characteristic `p`. A polynomial
`P : R[X]` of positive degree whose derivative vanishes has `p ≠ 0`, is `expand R p Q` for
`Q = contract p P`, and `Q` has smaller positive degree. Iterating, `P = expand R (p ^ e) G` for a
polynomial `G` over `R` with nonzero derivative, and `G.natDegree * p ^ e = P.natDegree`. The
coefficients of `G` are coefficients of `P`: no fraction field is introduced. Irreducibility of
`P` descends to `G`. A polynomial with nonzero derivative is not the expansion of any polynomial
by `p`, so the exponent `e` is maximal. In characteristic zero the derivative of a
positive-degree polynomial is nonzero, and `e = 0`. The irreducible form also holds in
exponential characteristic `p`, where `p = 1` in characteristic zero.

Over a GCD domain, an irreducible `G` with nonzero derivative stays irreducible over the
fraction field by Gauss's lemma, and is separable there.

## Main statements

* `Polynomial.exists_frobeniusContraction`: the terminal contraction and its degree identity.
* `Polynomial.exists_irreducible_frobeniusContraction`: the same for an irreducible polynomial,
  with an irreducible terminal polynomial.
* `Polynomial.exists_irreducible_frobeniusContraction_expChar`: the irreducible form in
  exponential characteristic `p`.
* `Polynomial.exists_frobeniusContraction_fractionRing`: over a GCD domain, the terminal
  polynomial is irreducible and separable over the fraction field.
* `Polynomial.not_exists_expand_of_derivative_ne_zero`: maximality of the contraction.
-/

section

namespace Polynomial

section NoZeroDivisors

variable {R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [CharP R p]

/-- In characteristic `p` without zero divisors, a positive-degree polynomial `P` is the
expansion `expand R (p ^ e) G` of a polynomial `G` over the same ring with nonzero derivative and
positive degree, and `G.natDegree * p ^ e = P.natDegree`. -/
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

/-- If `P` is irreducible of positive degree, the terminal polynomial `G` of
`exists_frobeniusContraction` is irreducible as well. -/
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

omit [NoZeroDivisors R] in
/-- In characteristic `p`, a polynomial with nonzero derivative is not the expansion of any
polynomial by `p`. -/
theorem not_exists_expand_of_derivative_ne_zero {G : R[X]} (hG : derivative G ≠ 0) :
    ¬∃ H : R[X], expand R p H = G := by
  rintro ⟨H, rfl⟩
  apply hG
  rw [derivative_expand, CharP.cast_eq_zero, zero_mul, mul_zero]

end NoZeroDivisors

section ExpChar

variable {R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [ExpChar R p]

/-- In exponential characteristic `p` without zero divisors, an irreducible positive-degree
polynomial `P` is the expansion `expand R (p ^ e) G` of an irreducible polynomial `G` over the
same ring with nonzero derivative and positive degree, and `G.natDegree * p ^ e = P.natDegree`.
In characteristic zero, `p = 1` and `G = P`. -/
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

/-- Over a GCD domain of characteristic `p`, the terminal polynomial `G` of the Frobenius
contraction of an irreducible positive-degree polynomial is irreducible over `R`, and its image
over the fraction field `K` is irreducible and separable. -/
theorem exists_frobeniusContraction_fractionRing {P : R[X]}
    (hPpos : 0 < P.natDegree) (hP : Irreducible P) :
    ∃ e : ℕ, ∃ G : R[X],
      derivative G ≠ 0 ∧
      expand R (p ^ e) G = P ∧
      G.natDegree * p ^ e = P.natDegree ∧
      0 < G.natDegree ∧
      Irreducible G ∧
      Irreducible (G.map (algebraMap R K)) ∧
      (G.map (algebraMap R K)).Separable := by
  obtain ⟨e, G, hGder, hGP, hGdeg, hGpos, hGirr⟩ :=
    exists_irreducible_frobeniusContraction p hPpos hP
  refine ⟨e, G, hGder, hGP, hGdeg, hGpos, hGirr, ?_,
    separable_map_of_irreducible_of_derivative_ne_zero G hGirr hGder⟩
  exact ((hGirr.isPrimitive hGpos.ne').irreducible_iff_irreducible_map_fraction_map).mp hGirr

end FractionRing

end Polynomial

end
end ScopeLvm6AffPolyFrob
