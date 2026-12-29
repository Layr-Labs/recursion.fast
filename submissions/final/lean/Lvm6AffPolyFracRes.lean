import Lvm6AffPolyResSpec
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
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
variable {R K:Type*} [CommRing R]
theorem resultant_derivative_ne_zero_of_separable [IsDomain R] (f:R[X]) (hsep:f.Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1)≠0:=by
  have hf:f≠0:=hsep.ne_zero
  have hdegree:=natDegree_derivative_le f
  rw [← Nat.add_sub_of_le hdegree,
    resultant_add_right_deg _ _ _ _ _ le_rfl,coeff_natDegree]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (resultant_ne_zero f f.derivative hsep)
variable [Field K]
theorem isCoprime_map_of_resultant_ne_zero (φ:R →+* K) (f g:R[X])
    (hdegree:0 < f.natDegree + g.natDegree) (hres:φ (resultant f g)≠0) :
    IsCoprime (f.map φ) (g.map φ) :=
  isCoprime_map_of_resultant_padded_ne_zero φ f g le_rfl le_rfl (by omega) hres
theorem separable_map_of_resultant_derivative_ne_zero (φ:R →+* K) (f:R[X])
    (hdegree:0 < f.natDegree) (hres:φ (resultant f f.derivative)≠0) :
    (f.map φ).Separable:=by
  rw [separable_def,derivative_map]
  exact isCoprime_map_of_resultant_ne_zero φ f f.derivative
    (hdegree.trans_le (Nat.le_add_right _ _)) hres
theorem resultant_derivative_ne_zero_of_fractionField_separable
    [Algebra R K] [IsFractionRing R K] (f:R[X])
    (hf:(f.map (algebraMap R K)).Separable):resultant f f.derivative≠0:=by
  have hres:=resultant_ne_zero (f.map (algebraMap R K))
    (f.map (algebraMap R K)).derivative hf
  rw [derivative_map] at hres
  simp only [natDegree_map_eq_of_injective (IsFractionRing.injective R K),
    resultant_map_map] at hres
  exact fun h ↦ hres (by simp [h])
variable [Algebra R K] [IsFractionRing R K]
theorem resultant_derivative_ne_zero_of_separable_map_fractionField (f:R[X])
    (hsep:(f.map (algebraMap R K)).Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1)≠0:=by
  have hdeg:(f.map (algebraMap R K)).natDegree=f.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective R K) f
  have hne:=resultant_derivative_ne_zero_of_separable _ hsep
  rw [hdeg,derivative_map,resultant_map_map] at hne
  exact fun hz => hne (by rw [hz,map_zero])
theorem separable_map_of_irreducible_of_derivative_ne_zero [IsGCDMonoid R]
    (f:R[X]) (hirr:Irreducible f) (hder:f.derivative≠0) :
    (f.map (algebraMap R K)).Separable:=by
  have:IsDomain R:=(IsFractionRing.injective R K).isDomain (algebraMap R K)
  have hdeg:f.natDegree≠0:=fun h ↦ hder (by
    rw [eq_C_of_natDegree_eq_zero h,derivative_C])
  have hmap:Irreducible (f.map (algebraMap R K)) :=
    ((hirr.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map).mp hirr
  refine (separable_iff_derivative_ne_zero hmap).mpr ?_
  rw [derivative_map]
  exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hder
theorem resultant_derivative_ne_zero_of_irreducible [IsDomain R] [IsGCDMonoid R]
    (f:R[X]) (hirr:Irreducible f) (hder:f.derivative≠0) :
    resultant f f.derivative f.natDegree (f.natDegree - 1)≠0 :=
  resultant_derivative_ne_zero_of_separable_map_fractionField (K:=FractionRing R) f
    (separable_map_of_irreducible_of_derivative_ne_zero f hirr hder)
end Polynomial
