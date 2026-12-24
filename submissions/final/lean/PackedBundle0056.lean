import Lvm6AffPolyBivDeg
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import PackedBundle0054
import PackedBundle0055
import Lvm6AffPolyResSpec
import Mathlib.FieldTheory.Perfect

section ScopeLvm6AffPolyResDeg
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from Verified-zkEVM/ArkLib `ArkLib/Data/Polynomial/ResultantDegree.lean` @ 31ff7dd
-- (Apache License 2.0, see `LICENSE-ArkLib`). Changed: module system stripped (`module`, `public import`, `@[expose]
-- public section`); imports renamed ArkLib `Data.Polynomial.*` -> `Lvm6AffPoly*`, CompPoly `BivariateDegree` ->
-- `Lvm6AffPolyBivDeg`; nothing else.
/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Aleph, Quang Dao
-/





/-!
# Coefficient-variable degree bounds for resultants

The Sylvester matrix has one column budget per shifted input polynomial. Summing those budgets
bounds the degree of every determinant term. Adapted from Alexander Hicks and Aleph's
field-only result in ArkLib (Apache-2.0), generalizing the
`ps_nat_degree_resultant_le` argument to commutative coefficient rings and explicit coefficient
budgets, including padded resultants. For `R = F[Z]`, the resulting bound is in the middle `X`
axis of `F[Z][X][Y]`.

Source and adaptation: the original ArkLib theorem is at lines 43-98 of
`ArkLib/Data/CodingTheory/PolishchukSpielman/Resultant.lean` at ArkLib commit 66f3d089a417.
The explicit coefficient budgets and derivative corollaries below extend that argument.
No donor compatibility modules are imported.

## Total-degree bounds

Suppose `P, Q : R[X][X]` have declared outer degrees `m`, `n` and satisfy the coefficient
triangles `i + deg_X (P.coeff i) ≤ dP` for `i ≤ m` and `i + deg_X (Q.coeff i) ≤ dQ` for `i ≤ n`;
for `m` and `n` the actual outer degrees, these say that `P` and `Q` have total degree at most
`dP` and `dQ`. Then `deg_X (resultant P Q m n) + m * n ≤ n * dP + m * dQ`. The proof bounds each
nonzero Sylvester determinant term by column weights and uses that a permutation preserves the
sum of the row indices. For the derivative, `dQ = dP - 1`, which gives the bound
`(2 * b - 1) * j - b ^ 2` of the source.

## Main statements

* `natDegree_resultant_le_of_coeff_natDegree_le`: the column-budget bound `n * A + m * B`.
* `Bivariate.degreeX_derivative_le`: differentiation in the outer variable does not increase
  `degreeX`.
* `natDegree_resultant_derivative_le` and `natDegree_resultant_derivative_padded_le`: the
  `(2 * d - 1) * degreeX P` bound for the derivative resultant.
* `natDegree_resultant_add_mul_le_of_coeff_add_le` and
  `natDegree_resultant_le_of_coeff_add_le`: the total-degree bound
  `n * dP + m * dQ - m * n`.
* `natDegree_resultant_le_mul_of_coeff_add_le`: the Bezout bound `dP * dQ`.
* `natDegree_resultant_derivative_padded_add_sq_le` and
  `natDegree_resultant_derivative_padded_le_of_coeff_add_le`: the derivative case
  `deg_X (resultant A A.derivative b (b - 1)) ≤ (2 * b - 1) * j - b ^ 2`.

The total-degree bounds are ported from ArkLib revision
`a5aa2677fee4e3a79d6bb05136631cce4a08587d`,
`ArkLib/ToMathlib/Polynomial/DerivativeResultantDegree.lean`:
`natDegree_separableResultant_add_sq_le_of_le`, `natDegree_separableResultant_add_sq_le`,
`natDegree_separableResultant_le_totalDegree_of_le` and
`natDegree_separableResultant_le_totalDegree`. The source proves only the derivative case, for
`separableResultant A b = resultant A.derivative A (b - 1) b`, and assumes `0 < b` and
`A.natDegree = b`. Here the proof is done once for two arbitrary polynomials with declared
degrees, and the derivative case is a corollary stated in main's argument order
`resultant A A.derivative b (b - 1)`, which has the same value
(`resultant_comm_sub_one` in `ArkLib.Data.Polynomial.ResultantSpecialization`). Neither `0 < b`
nor `A.natDegree = b` is needed: only coefficients of index at most `b` enter the Sylvester
matrix, and for `b = 0` both sides are `0`. The source's forms with the triangle at every index
are the special case of the `i ≤ b` forms and are not restated.

## References

* [Ben-Sasson, E., Carmon, D., Haböck, U., Kopparty, S., Saraf, S.,
  *On Proximity Gaps for Reed--Solomon Codes*][BCHKS25], Section 3.2.
-/

section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- A padded resultant's coefficient-variable degree is bounded by the Sylvester column count
times each input's coefficient-degree budget. No degree or nonzero assumptions are necessary. -/
theorem natDegree_resultant_le_of_coeff_natDegree_le
    (P Q : Polynomial (Polynomial R)) (m n A B : ℕ)
    (hP : ∀ j, (P.coeff j).natDegree ≤ A) (hQ : ∀ j, (Q.coeff j).natDegree ≤ B) :
    (resultant P Q m n).natDegree ≤ n * A + m * B := by
  classical
  let M := sylvester P Q m n
  let cb : Fin (m + n) → ℕ :=
    Fin.addCases (fun _ : Fin m ↦ B) (fun _ : Fin n ↦ A)
  have hentry (σ : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) :
      (M (σ i) i).natDegree ≤ cb i := by
    cases i using Fin.addCases with
    | left j =>
      simp only [cb, Fin.addCases_left]
      have hM : M (σ (.castAdd n j)) (.castAdd n j) =
          if (σ (.castAdd n j) : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + n) then
            Q.coeff ((σ (.castAdd n j) : ℕ) - j) else 0 := by
        simp only [sylvester, Set.mem_Icc, Matrix.of_apply, Fin.addCases_left, M]
      rw [hM]
      split_ifs
      · exact hQ _
      · simp only [natDegree_zero, zero_le]
    | right j =>
      simp only [cb, Fin.addCases_right]
      have hM : M (σ (.natAdd m j)) (.natAdd m j) =
          if (σ (.natAdd m j) : ℕ) ∈ Set.Icc (j : ℕ) ((j : ℕ) + m) then
            P.coeff ((σ (.natAdd m j) : ℕ) - j) else 0 := by
        simp only [sylvester, Set.mem_Icc, Matrix.of_apply, Fin.addCases_right, M]
      rw [hM]
      split_ifs
      · exact hP _
      · simp only [natDegree_zero, zero_le]
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le Finset.univ (fun i ↦ M (σ i) i)).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ hentry σ i)).trans ?_
  simp only [Fin.sum_univ_add, Fin.addCases_left, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Fin.addCases_right, Nat.add_comm, Std.le_refl, cb]

/-- The resultant degree bound in terms of each input's inner-variable degree. -/
theorem natDegree_resultant_le_degreeX (P Q : Polynomial (Polynomial R)) (m n : ℕ) :
    (resultant P Q m n).natDegree ≤ n * Bivariate.degreeX P + m * Bivariate.degreeX Q :=
  natDegree_resultant_le_of_coeff_natDegree_le P Q m n _ _
    (Bivariate.coeff_natDegree_le_degreeX P) (Bivariate.coeff_natDegree_le_degreeX Q)

/-- Differentiating in the outer variable does not increase any coefficient-variable degree. -/
theorem coeff_derivative_natDegree_le (P : Polynomial (Polynomial R)) (j : ℕ) :
    (P.derivative.coeff j).natDegree ≤ (P.coeff (j + 1)).natDegree := by
  rw [coeff_derivative]
  rw [show (j : Polynomial R) + 1 = C ((j : R) + 1) by simp only [map_add, map_natCast, map_one]]
  exact natDegree_mul_C_le _ _

/-- Differentiating in the outer variable does not increase the coefficient-variable degree:
`degreeX P.derivative ≤ degreeX P`. -/
theorem Bivariate.degreeX_derivative_le (P : Polynomial (Polynomial R)) :
    Bivariate.degreeX P.derivative ≤ Bivariate.degreeX P :=
  Finset.sup_le fun j _ ↦
    (coeff_derivative_natDegree_le P j).trans (Bivariate.coeff_natDegree_le_degreeX P (j + 1))

/-- The actual-degree derivative resultant obeys the usual `(2d-1)D` coefficient-variable
bound, also in small characteristic where the derivative degree may drop. -/
theorem natDegree_resultant_derivative_le (P : Polynomial (Polynomial R)) :
    (resultant P P.derivative).natDegree ≤ (2 * P.natDegree - 1) * Bivariate.degreeX P := by
  have h := natDegree_resultant_le_of_coeff_natDegree_le P P.derivative
    P.natDegree P.derivative.natDegree (Bivariate.degreeX P) (Bivariate.degreeX P)
    (Bivariate.coeff_natDegree_le_degreeX P)
    (fun j ↦ (coeff_derivative_natDegree_le P j).trans
      (Bivariate.coeff_natDegree_le_degreeX P (j + 1)))
  calc
    _ ≤ (P.derivative.natDegree + P.natDegree) * Bivariate.degreeX P := by
      simpa only [add_mul] using h
    _ ≤ (2 * P.natDegree - 1) * Bivariate.degreeX P := by
      apply Nat.mul_le_mul_right
      have hd := natDegree_derivative_le P
      omega

/-- Padding the derivative to degree `d - 1` obeys the same coefficient-variable bound.
The derivative may have smaller actual degree, including in positive characteristic. -/
theorem natDegree_resultant_derivative_padded_le (P : Polynomial (Polynomial R)) :
    (resultant P P.derivative P.natDegree (P.natDegree - 1)).natDegree ≤
      (2 * P.natDegree - 1) * Bivariate.degreeX P := by
  have h := natDegree_resultant_le_of_coeff_natDegree_le P P.derivative
    P.natDegree (P.natDegree - 1) (Bivariate.degreeX P) (Bivariate.degreeX P)
    (Bivariate.coeff_natDegree_le_degreeX P)
    (fun j ↦ (coeff_derivative_natDegree_le P j).trans
      (Bivariate.coeff_natDegree_le_degreeX P (j + 1)))
  have hn : P.natDegree - 1 + P.natDegree = 2 * P.natDegree - 1 := by omega
  simpa only [← add_mul, hn] using h

/-! ### Total-degree bounds -/

/-- The weighted Sylvester-determinant bound. Let `P, Q : R[X][X]` be written in an outer
variable `Y`, with declared degrees `m` and `n`, and suppose that the coefficients satisfy the
total-degree conditions `i + deg_X (P.coeff i) ≤ dP` for `i ≤ m` and
`i + deg_X (Q.coeff i) ≤ dQ` for `i ≤ n`. Then
`deg_X (resultant P Q m n) + m * n ≤ n * dP + m * dQ`.

Every nonzero term of the Sylvester determinant takes, in each column, a coefficient whose
`Y`-index is the row minus the column offset. Summing over a permutation, the rows and the
offsets cancel except for `m * n`, which is subtracted from the column budgets `n * dP + m * dQ`.
With the budgets `A := dP` and `B := dQ`, `natDegree_resultant_le_of_coeff_natDegree_le` gives
`n * dP + m * dQ` without the subtraction. With the budgets `A`, `B` set to the largest
coefficient degrees instead, the two bounds are incomparable.

Only the coefficients with index at most the declared degree occur in the Sylvester matrix, so
`P` and `Q` may have actual degree below `m` and `n`; coefficients above the declared degrees
are ignored. The hypothesis at `i = m` gives `m ≤ dP`, which covers the determinant terms that
vanish. No condition on `R` beyond commutativity is needed. -/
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

/-- The weighted Sylvester-determinant bound of
`natDegree_resultant_add_mul_le_of_coeff_add_le`, written with truncated subtraction:
`deg_X (resultant P Q m n) ≤ n * dP + m * dQ - m * n`. The subtraction does not truncate, since
the hypotheses give `m ≤ dP`. -/
theorem natDegree_resultant_le_of_coeff_add_le
    (P Q : Polynomial (Polynomial R)) (m n dP dQ : ℕ)
    (hP : ∀ i ≤ m, i + (P.coeff i).natDegree ≤ dP)
    (hQ : ∀ i ≤ n, i + (Q.coeff i).natDegree ≤ dQ) :
    (resultant P Q m n).natDegree ≤ n * dP + m * dQ - m * n :=
  Nat.le_sub_of_add_le (natDegree_resultant_add_mul_le_of_coeff_add_le P Q m n dP dQ hP hQ)

/-- The Bezout bound for resultants: under the total-degree conditions of
`natDegree_resultant_add_mul_le_of_coeff_add_le`, `deg_X (resultant P Q m n) ≤ dP * dQ`.
It follows from `n * dP + m * dQ - m * n = dP * dQ - (dP - m) * (dQ - n)`, using `m ≤ dP` and
`n ≤ dQ`, which the hypotheses at `i = m` and `i = n` supply. The bound is weaker than the
weighted one whenever `m < dP` and `n < dQ`. -/
theorem natDegree_resultant_le_mul_of_coeff_add_le
    (P Q : Polynomial (Polynomial R)) (m n dP dQ : ℕ)
    (hP : ∀ i ≤ m, i + (P.coeff i).natDegree ≤ dP)
    (hQ : ∀ i ≤ n, i + (Q.coeff i).natDegree ≤ dQ) :
    (resultant P Q m n).natDegree ≤ dP * dQ := by
  have h := natDegree_resultant_add_mul_le_of_coeff_add_le P Q m n dP dQ hP hQ
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right m _).trans (hP m le_rfl))
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right n _).trans (hQ n le_rfl))
  have e : n * (m + a) + m * (n + c) + a * c = (m + a) * (n + c) + m * n := by ring
  omega

/-- The total-degree bound for the padded derivative resultant. If `A : R[X][X]` satisfies
`i + deg_X (A.coeff i) ≤ j` for every `i ≤ b`, then
`deg_X (resultant A A.derivative b (b - 1)) + b ^ 2 ≤ (2 * b - 1) * j`.

This is `natDegree_resultant_add_mul_le_of_coeff_add_le` with `P := A`, `Q := A.derivative`,
`dP := j` and `dQ := j - 1`: differentiation lowers the `Y`-index by one and does not raise the
coefficient degree (`coeff_derivative_natDegree_le`). The bound is sharp: for
`A = Y ^ 2 - X ^ 2` over `ℚ` both sides of the truncated form equal `2`, while
`natDegree_resultant_derivative_padded_le` gives `(2 * 2 - 1) * degreeX A = 6`. The two bounds
are incomparable: for `A = Y ^ 2` this one gives `2` and the `degreeX` bound gives `0`.

`b` is a declared degree. `A` may have actual degree below `b`, and the derivative may have
degree below `b - 1`, as in positive characteristic. For `b = 0` both sides are `0`. -/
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

/-- `natDegree_resultant_derivative_padded_add_sq_le` with truncated subtraction:
`deg_X (resultant A A.derivative b (b - 1)) ≤ (2 * b - 1) * j - b ^ 2`. The subtraction does not
truncate, because the hypothesis at `i = b` gives `b ≤ j`. -/
theorem natDegree_resultant_derivative_padded_le_of_coeff_add_le
    (A : Polynomial (Polynomial R)) (b j : ℕ)
    (hA : ∀ i ≤ b, i + (A.coeff i).natDegree ≤ j) :
    (resultant A A.derivative b (b - 1)).natDegree ≤ (2 * b - 1) * j - b ^ 2 :=
  Nat.le_sub_of_add_le (natDegree_resultant_derivative_padded_add_sq_le A b j hA)

end Polynomial

end
end ScopeLvm6AffPolyResDeg

section ScopeLvm6AffReducedFactor
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerReducedFactor.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`, ArkLib `Data.Polynomial.*` -> `Lvm6AffPoly*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerReducedFactor

  [CWYZ26], Lemma 4.3 for one irreducible factor: its Frobenius reduction `R` (the
  paper's `R_i`, `Q_i(X^e, Y^e, Z) = R_i^e`), and the bound `h (h - 1)` on the lines along which
  `R` and `∂_Z R` have a common root. Candidate for ArkLib.
-/









/-!
# The Frobenius reduction of a factor

Let `L` be a perfect field of characteristic `p` and `q ∈ L[X, Y, Z]` irreducible with positive
`Z`-degree. In the nested form `L[X][Y][Z]`, ArkLib's Frobenius contraction writes
`q = G(X, Y, Z^e)`, `e = p^κ`, with `G` irreducible and `∂_Z G ≠ 0`. The reduced factor `R` is
`G` with every coefficient replaced by its `e`-th root (`exists_reducedFactor`):

* `R` is irreducible, `∂_Z R ≠ 0`, `1 ≤ yzDeg R ≤ yzDeg q` and `e ≤ deg_Z q`;
* if `q(X, α + β X, P) = 0` and `α'^e = α`, `β'^e = β`, then `R(X, α' + β' X, P(X^e)) = 0`, as
  `R(X, α' + β' X, P(X^e))^e = q(X, α + β X, P)(X^e)`.

`card_excludedLines_le`: for an irreducible `R` with `∂_Z R ≠ 0`, at most `h (h - 1)` pairs
`(α, β) ∈ F²` (`h = yzDeg R`) have a root `P(X^e)` of `R(X, α' + β' X, Z)` at which
`∂_Z R(X, α' + β' X, Z)` also vanishes: the resultant `Res_Z(R, ∂_Z R) ∈ L[X][Y]` is nonzero
(ArkLib's `resultant_derivative_ne_zero_of_irreducible`), vanishes at `Y = α' + β' X` there
(`map_resultant_eq_zero_of_common_root`), and has `Y`-degree at most `(2b - 1)h - b² ≤ h (h - 1)`
(`natDegree_resultant_derivative_padded_le_of_coeff_add_le`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Polynomial

section

variable {L : Type*} [Field L]

/-! ## Ring homs out of `L[X][Y][Z]` -/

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

/-- `trivEval` commutes with every ring endomorphism of `L[X]` fixing `L`. -/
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

/-! ## The reduction -/

variable {p : ℕ} [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- **The Frobenius reduction of an irreducible factor** ([CWYZ26, Lemma 4.3, (4.6), (4.7)]). -/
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
  -- `A` has positive degree in `Z`.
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
  -- Coefficients.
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
  · -- The top `Z`-coefficient of `G` gives a monomial of `R` with `Z`-exponent at least `1`.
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
  · -- `R(X, α' + β' X, P(X^e))^e = q(X, α + β X, P)(X^e)`.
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

end ScopeLvm6AffExcluded
