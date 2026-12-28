-- Vendored from `CompPoly/CompPoly/Multilinear/Basic.lean` (the contract's pin of the package) as `LvmMlBasic` for lvm (WP-2).
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Aristotle (Harmonic), Elias Judin
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import CompPoly.Data.Nat.Bitwise
import Batteries.Data.Vector.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.List.Fold
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Cases
-- (GOLF2 import pruning: dropped LvmMlListLemmas: unused by this module.)

-- (GOLF2: 48 declarations that `certified` does not use moved verbatim to `LvmTypedVEqPhasesXOff`, outside its import closure.)

-- ===== merged from `LvmMlVector` (GOLF module merge: `LvmMlVector.lean` is now a stub importing `LvmMlBasic`) =====
section
-- Vendored from `CompPoly/CompPoly/Data/Vector/Basic.lean` (the contract's pin of the package) as `LvmMlVector` for lvm (WP-2).
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen
-/

/-!
# Definitions and lemmas for `Vector`

`accumulateProducts` separates product accumulation from reduction. Its reduction theorem
recovers `dotProduct` whenever reduction preserves zero, addition, and the chosen products.
-/

section
universe u

namespace Vector

-- TODO this is also defined in VCV-io, so is awkward as an Arklib dependency
-- added _temp as a temporary fix
@[elab_as_elim]
def induction₂_temp {α β} {motive : {n : ℕ} → Vector α n → Vector β n → Sort*}
    (v_empty : motive #v[] #v[])
  (v_insert : {n : ℕ} → (hd : α) → (tl : Vector α n) → (hd' : β) → (tl' : Vector β n) →
      motive tl tl' → motive (tl.insertIdx 0 hd) (tl'.insertIdx 0 hd')) {m : ℕ} :
    (v : Vector α m) → (v' : Vector β m) → motive v v' := by induction m with
  | zero => exact fun v v' => match v, v' with | ⟨⟨[]⟩, rfl⟩, ⟨⟨[]⟩, rfl⟩ => v_empty
  | succ n ih => exact fun v v' => match hv : v, hv' : v' with
    | ⟨⟨hd :: tl⟩, hSize⟩, ⟨⟨hd' :: tl'⟩, hSize'⟩ => by
      simpa [Vector.insertIdx] using
        v_insert hd ⟨⟨tl⟩, by simpa using hSize⟩ hd' ⟨⟨tl'⟩, by simpa using hSize'⟩
        (ih ⟨⟨tl⟩, by simpa using hSize⟩ ⟨⟨tl'⟩, by simpa using hSize'⟩)

/-- Construct a vector by prepending an element to the front of a vector,
using `insertIdx` at `0`. -/
def cons {α} {n : ℕ} (hd : α) (tl : Vector α n) : Vector α (n + 1) :=
  tl.insertIdx 0 hd

@[simp]
theorem cons_toList_eq_List_cons {α} {n : ℕ} (hd : α) (tl : Vector α n) :
    (cons hd tl).toList = hd :: tl.toList := by
  simp only [toList, cons, insertIdx]
  rw [Array.toList_insertIdx]
  simp only [List.insertIdx_zero]

theorem foldl_eq_toList_foldl {α β} {n : ℕ} (f : β → α → β) (init : β) (v : Vector α n) :
    v.foldl (f:=f) (b:=init) = v.toList.foldl (f:=f) (init:=init) := by
  rw [Vector.foldl]
  rw [←Array.foldl_toList]
  rfl

-- evaluation cons (hd:=6) (tl:=⟨#[2, 3], rfl⟩)

theorem zipWith_cons {α β γ} {n : ℕ} (f : α → β → γ)
    (a : α) (b : Vector α n) (c : β) (d : Vector β n) :
  zipWith f (cons a b) (cons c d) = cons (f a c) (zipWith f b d) := by
  apply Vector.toList_inj.mp
  conv_lhs => simp only [toList_zipWith]
  simp_rw [cons_toList_eq_List_cons]
  rw [List.zipWith_cons_cons]
  conv_rhs => rw [toList_zipWith]

variable {R : Type*} {n : ℕ}

/-- Inner product between two vectors of the same size. Should be faster than `_root_.dotProduct`
    due to efficient operations on `Vector`s. -/
def dotProduct [Zero R] [Add R] [Mul R] (a b : Vector R n) : R :=
  a.zipWith (· * ·) b |>.foldl (· + ·) 0

@[inherit_doc]
scoped notation:80 a " *ᵥ " b => dotProduct a b

@[simp]
lemma dotProduct_cons [AddCommMonoid R] [Mul R] (a : R) (b : Vector R n) (c : R) (d : Vector R n) :
    dotProduct (cons a b) (cons c d) = a * c + dotProduct b d := by
  unfold dotProduct
  rw [zipWith_cons]
  simp_rw [foldl_eq_toList_foldl]
  rw [cons_toList_eq_List_cons]
  have h : ∀ (init : R) (L : List R),
      List.foldl (fun x1 x2 => x1 + x2) init L = init + List.foldl (fun x1 x2 => x1 + x2) 0 L := by
    intro init L
    induction L generalizing init with
    | nil => simp
    | cons x xs ih =>
      show List.foldl _ (init + x) xs = init + List.foldl _ (0 + x) xs
      rw [ih (init + x), ih (0 + x), _root_.zero_add, _root_.add_assoc]
  rw [List.foldl_cons]
  show List.foldl _ (0 + a * c) _ = _
  rw [_root_.zero_add, h]

namespace Matrix

variable {α : Type*}

/- Note `Vector.flatten` converts a `Vector (m * n)` into a `Matrix α m n` -/
end Matrix

end Vector

section RootDotProduct

open Vector

variable {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ}

end RootDotProduct

namespace Vector

variable {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ}

theorem dotProduct_eq_root_dotProduct (a b : Vector R n) :
    dotProduct a b = _root_.dotProduct a.get b.get := by
  refine induction₂_temp ?_ (fun hd tl hd' tl' ih => ?_) a b
  · simp [dotProduct, _root_.dotProduct]
  · simp [Vector.cast]
    -- By definition of dot product, we can expand the right-hand side.
    simp [dotProduct];
    -- By definition of dot product, we can expand the right-hand side.
    -- The left-hand side is the foldl of the zipWith operation on the two arrays,
    -- which is equivalent to the dot product of the corresponding vectors.
    simp [_root_.dotProduct];
    convert dotProduct_cons hd tl hd' tl' using 1;
    · -- The array's foldl of the zipWith operation is the same as the dot product
      -- of the vectors because the vector's dot product is defined as the sum
      -- of the products of corresponding elements.
      simp [dotProduct, Vector.cons];
      simp +decide [ Vector.foldl, Vector.zipWith ];
    · simp +decide [ Fin.sum_univ_succ, ih ];
      rfl

end Vector

namespace Vector

end Vector
end
end
-- ===== end of `LvmMlVector` =====

/-!
  # Multilinear Polynomials

  This file defines computable representations of **multilinear polynomials**.

  The first representation is by their coefficients, and the second representation is by their
  evaluations over the Boolean hypercube `{0,1}^n`. Both representations are defined as `Vector`s of
  length `2^n`, where `n` is the number of variables. We will define operations on these
  representations, and prove equivalence between them, and with the standard Mathlib definition of
  multilinear polynomials, which is the type `R⦃≤ 1⦄[X Fin n]` (notation for
  `MvPolynomial.restrictDegree (Fin n) R 1`).

  ## TODOs
  - The abstract zeta formula for `monoToLagrange`
  - A naive `O(4^n)` zeta spec `monoToLagrangeSpec` mirroring `lagrangeToMonoSpec`,
    plus equivalence `monoToLagrange = monoToLagrangeSpec`
-/

section

namespace CompPoly

/-- `CMlPolynomialEval n R` is the type of multilinear polynomials in `n` variables over a ring `R`.
  It is represented by its evaluations over the Boolean hypercube `{0,1}^n`,
  i.e. Lagrange basis coefficients.
  The indexing is **little-endian** (i.e. the least significant bit is the first bit). -/
@[reducible]
def CMlPolynomialEval (R : Type*) (n : ℕ) := Vector R (2 ^ n) -- coefficient of Lagrange basis
variable {R : Type*} {n : ℕ}

-- Note: `finFunctionFinEquiv` maps `i : Fin (2 ^ n)` to its bit-vector in little‑endian order,
-- with bit 0 the least significant bit. For example, `6 : Fin 8` maps to `[0, 1, 1]`.
-- #check finFunctionFinEquiv

-- #check Pi.single

namespace CMlPolynomial

section CMlPolynomialInstances

-- Create a zero polynomial over n variables
end CMlPolynomialInstances

section CMlPolynomialMonomialBasisAndEvaluations

variable [CommSemiring R]
variable {S : Type*} [CommSemiring S]

/-
Monomial-basis evaluations at point `w`.

Returns the length-`2^n` vector whose index `i : Fin (2^n)` encodes a Boolean vector in
little‑endian order (bit 0 is the least significant bit). The entry at `i` is
`∏_{j < n} (if the j-th bit of i is 1 then w[j] else 1)`.
-/
-- evaluation monomialBasis #v[(1 : ℤ), 2, 3] (n := 3)
-- evaluation Nat.digits 2 8

end CMlPolynomialMonomialBasisAndEvaluations

end CMlPolynomial

namespace CMlPolynomialEval

section CMlPolynomialEvalInstances

-- Create a zero polynomial over n variables
end CMlPolynomialEvalInstances

section CMlPolynomialLagrangeBasisAndEvaluations

variable [CommRing R]
variable {S : Type*} [CommRing S]

/-- Lagrange (hypercube) basis at point `w`.

Returns the length-`2^n` vector `v` such that for any `x ∈ {0,1}^n`, letting
`i = ∑_{j=0}^{n-1} x_j · 2^j` (little‑endian indexing), we have
`v[i] = ∏_{j < n} (x_j · w[j] + (1 - x_j) · (1 - w[j]))`.
Equivalently, for `i : Fin (2^n)`,
`v[i] = ∏_{j < n}, (if the j-th bit of i is 1 then w[j] else 1 - w[j])`.
-/
def lagrangeBasis (w : Vector R n) : Vector R (2 ^ n) :=
  Vector.ofFn (fun i => ∏ j : Fin n, if (BitVec.ofFin i).getLsb j then w[j] else 1 - w[j])

-- evaluation lagrangeBasis #v[(1 : ℤ), 2, 3] (n := 3)
-- evaluation Nat.digits 2 8

/-- The `i`-th element of `lagrangeBasis w` is the product of `w[j]` if the `j`-th bit of `i` is 1,
    and `1 - w[j]` if the `j`-th bit of `i` is 0. -/
theorem lagrangeBasis_getElem {w : Vector R n} (i : Fin (2 ^ n)) :
    (lagrangeBasis w)[i] = ∏ j : Fin n, if (BitVec.ofFin i).getLsb j then w[j] else 1 - w[j] := by
  rw [lagrangeBasis]
  simp only [BitVec.getLsb_eq_getElem, Fin.getElem_fin, BitVec.getElem_ofFin, Vector.getElem_ofFn]

private lemma lagrange_basis_even {n : ℕ} (x : Vector R (n + 1)) (j : Fin (2 ^ n)) :
    (lagrangeBasis x).get ⟨2 * j.val, by omega⟩ =
    (1 - x.head) * (lagrangeBasis x.tail).get j := by
  unfold lagrangeBasis
  simp only [Vector.get_ofFn]
  simp only [BitVec.getLsb_eq_getElem, Fin.getElem_fin, BitVec.getElem_ofFin]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  rw [← Nat.bit_false_apply j.val]
  simp only [Nat.testBit_bit_zero, Bool.false_eq_true, ite_false]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [Nat.testBit_bit_succ]
  simp [Vector.tail_eq_cast_extract, Nat.add_comm]

private lemma lagrange_basis_odd {n : ℕ} (x : Vector R (n + 1)) (j : Fin (2 ^ n)) :
    (lagrangeBasis x).get ⟨2 * j.val + 1, by omega⟩ =
    x.head * (lagrangeBasis x.tail).get j := by
  unfold lagrangeBasis
  simp only [Vector.get_ofFn]
  simp only [BitVec.getLsb_eq_getElem, Fin.getElem_fin, BitVec.getElem_ofFin]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  rw [← Nat.bit_true_apply j.val]
  simp only [Nat.testBit_bit_zero, ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [Nat.testBit_bit_succ]
  simp [Vector.tail_eq_cast_extract, Nat.add_comm]

/-- Map a ring homomorphism over a `CMlPolynomialEval` -/
def map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (p : CMlPolynomialEval R n) : CMlPolynomialEval S n :=
  Vector.map (fun a => f a) p

/-- One multilinear-extension interpolation step, eliminating the next little-endian variable. -/
@[inline, specialize]
def evalMleStep {n : ℕ}
    (values : Vector R (2 ^ (n + 1))) (x0 : R) : Vector R (2 ^ n) :=
  Vector.ofFn fun j : Fin (2 ^ n) ↦
    (1 - x0) * values.get ⟨2 * j.val, by omega⟩ +
      x0 * values.get ⟨2 * j.val + 1, by omega⟩

/-- Evaluate hypercube values by recursively interpolating the multilinear extension. -/
@[inline, specialize]
def evalMleValues :
    {n : ℕ} → Vector R (2 ^ n) → Vector R n → R
  | 0, values, _ => values.get ⟨0, by norm_num⟩
  | n + 1, values, x =>
      evalMleValues (evalMleStep values x.head) x.tail

/-- Evaluate a `CMlPolynomialEval` by recursive multilinear-extension interpolation. -/
@[inline, specialize]
def evalMle (p : CMlPolynomialEval R n) (x : Vector R n) : R :=
  evalMleValues p x

/-- Evaluate a `CMlPolynomialEval` through a ring homomorphism using multilinear-extension
interpolation. -/
@[inline, specialize]
def eval₂Mle (p : CMlPolynomialEval R n) (f : R →+* S) (x : Vector S n) : S :=
  evalMle (map f p) x

/-- Evaluate a `CMlPolynomialEval` at a point -/
def eval (p : CMlPolynomialEval R n) (x : Vector R n) : R :=
  Vector.dotProduct p (lagrangeBasis x)

-- Theorems about evaluations

private lemma eval_mle_step_dot_product {n : ℕ}
    (p : CMlPolynomialEval R (n + 1)) (x : Vector R (n + 1)) :
    Vector.dotProduct (evalMleStep p x.head) (lagrangeBasis x.tail) =
    Vector.dotProduct p (lagrangeBasis x) := by
  rw [Vector.dotProduct_eq_root_dotProduct, Vector.dotProduct_eq_root_dotProduct]
  unfold _root_.dotProduct
  have hsplit :
      (∑ i : Fin (2 ^ (n + 1)), p.get i * (lagrangeBasis x).get i) =
        (∑ i : Fin (2 ^ n), p.get ⟨2 * i.val, by omega⟩ *
          (lagrangeBasis x).get ⟨2 * i.val, by omega⟩) +
        (∑ i : Fin (2 ^ n), p.get ⟨2 * i.val + 1, by omega⟩ *
          (lagrangeBasis x).get ⟨2 * i.val + 1, by omega⟩) := by
    convert (Fin.sum_univ_pow_two_even_add_odd (n := n)
        (f := fun i ↦ if h : i < 2 ^ (n + 1) then
          p.get ⟨i, h⟩ * (lagrangeBasis x).get ⟨i, h⟩ else 0)).symm using 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.is_lt, dite_eq_left]
    · congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [dite_eq_left (by omega)]
      · apply Finset.sum_congr rfl
        intro i _
        rw [dite_eq_left (by omega)]
  rw [hsplit]
  unfold evalMleStep
  simp only [Vector.get_ofFn]
  simp only [lagrange_basis_even, lagrange_basis_odd]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_mul]
  congr 1
  · rw [mul_comm (1 - x.head) (p.get ⟨2 * j.val, by omega⟩), mul_assoc]
  · rw [mul_comm x.head (p.get ⟨2 * j.val + 1, by omega⟩), mul_assoc]

/-- Multilinear-extension interpolation agrees with the dot-product evaluator. -/
theorem eval_mle_eq_eval (p : CMlPolynomialEval R n) (x : Vector R n) :
    evalMle p x = eval p x := by
  induction n with
  | zero =>
      rw [eval, Vector.dotProduct_eq_root_dotProduct]
      simp [evalMle, evalMleValues, lagrangeBasis, _root_.dotProduct]
  | succ n ih =>
      simp only [evalMle, evalMleValues]
      trans Vector.dotProduct (evalMleStep p x.head) (lagrangeBasis x.tail)
      · exact ih _ _
      · simp only [eval]
        exact eval_mle_step_dot_product p x

end CMlPolynomialLagrangeBasisAndEvaluations

end CMlPolynomialEval

namespace CMlPolynomial

-- Conversion between the coefficient (i.e. monomial) and evaluation (on the Boolean hypercube)
-- representations.

variable {R : Type*} [AddCommGroup R]

-- evaluation lagrangeToMono 2 #v[(78 : ℤ), 3, 4, 100]
-- evaluation lagrangeToMonoSpec (n:=2) #v[(78 : ℤ), 3, 4, 100]

end CMlPolynomial

end CompPoly

/-! ### evaluation Tests

This section contains tests to verify the functionality of multilinear polynomial operations.
-/
section Tests

-- evaluation CMlPolynomial.zero (n := 2) (R := ℤ)
-- evaluation CMlPolynomial.add #v[1, 2, 3, 4] #v[5, 6, 7, 8] (n := 2) (R := ℤ)
-- evaluation CMlPolynomial.smul 2 #v[1, 2, 3, 4] (n := 2) (R := ℤ)
-- evaluation CMlPolynomialEval.lagrangeBasis #v[(1 : ℤ), 2, 3] (n := 3)
-- evaluation CMlPolynomialEval.lagrangeBasis #v[(1 : ℤ), 2] (n := 2)
-- evaluation CMlPolynomialEval.eval #v[1, 2, 3, 4] #v[(1 : ℤ), 2] (n := 2)
-- evaluation CMlPolynomial.monoToLagrange 2 #v[(1 : ℤ), 2, 3, 4]
-- evaluation CMlPolynomial.lagrangeToMono 2 #v[(1 : ℤ), 3, 4, 10]
-- evaluation CMlPolynomial.lagrangeToMono 2 (CMlPolynomial.monoToLagrange 2 #v[(1 : ℤ), 2, 3, 4])
-- evaluation CMlPolynomial.monoToLagrange 2 (CMlPolynomial.lagrangeToMono 2 #v[(1 : ℤ), 3, 4, 10])
-- evaluation CMlPolynomial.monoToLagrange 1 #v[(1 : ℤ), 2]
-- evaluation CMlPolynomial.monoToLagrange 3 #v[(1 : ℤ), 2, 3, 4, 5, 6, 7, 8]
-- evaluation CMlPolynomialEval.lagrangeBasis #v[(1 : ℤ)] (n := 1)
-- evaluation CMlPolynomialEval.lagrangeBasis #v[(1 : ℤ), 2, 3, 4] (n := 4)
-- evaluation (CMlPolynomial.mk 2 #v[1, 2, 3, 4]) + (CMlPolynomial.mk 2 #v[5, 6, 7, 8])
-- evaluation ((4: ℤ) • (CMlPolynomial.mk 2 #v[(1: ℤ), 2, 3, 4]))

end Tests
