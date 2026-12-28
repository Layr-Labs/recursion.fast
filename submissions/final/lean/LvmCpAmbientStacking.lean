import LvmMlBasic
import Mathlib.Algebra.BigOperators.Fin

section BroadLvmCpMultilinear
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/Multilinear.lean` (formal rev 40f877dc) as `LvmCpMultilinear` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.Multilinear

  Algebra of hypercube tables: sums over the cube, the split of a cube into a low and a high
  block, Boolean points, and reading or placing the slice at a Boolean high index. Candidate for
  CompPoly.
-/





/-!
# Hypercube tables

Lemmas about CompPoly's value tables `CMlPolynomialEval R n` (a `Vector R (2 ^ n)`, bit `k` of the
index being coordinate `k`, low bit first) and their multilinear extension `evalMle`, over an
arbitrary commutative ring `R`. Candidate for CompPoly, beside `CompPoly.Multilinear.Basic`.
Nothing here transcribes a source.

* **Sums.** `sumCube`, `hadamard`; `evalMle_eq_sumCube_hadamard`: evaluating at `r` is summing the
  table against the Lagrange basis at `r`; `sumCube_lagrangeBasis`: the partition of unity;
  `evalMle_replicate`: a constant table extends to the constant.
* **Splitting.** `cubeIndex i j = i + 2 ^ k * j` has low bits `i` and high bits `j`;
  `sum_cube_split` turns a sum over the cube into a double sum; `lagrangeBasis_cubeIndex` factors
  the Lagrange basis across the split.
* **Boolean points.** `boolVec j` is the point of the cube with index `j`; the Lagrange basis
  there is an indicator (`lagrangeBasis_boolVec`), so evaluating reads the entry
  (`evalMle_boolVec`). `boolVec_zero` and `boolVec_onesIndex` name the two corners, and
  `lagrangeBasis_zero_index`, `lagrangeBasis_onesIndex` give the basis at them as products.
* **Slices.** `slice t j` is the subcube of `t` whose high bits are `j`, and `placeSlice t j` is
  the table that holds `t` on that subcube and zero elsewhere. `evalMle_split` writes an
  evaluation as the weighted sum of the slices; `evalMle_append_boolVec` is the selection
  identity, a Boolean high coordinate selects a slice; `evalMle_placeSlice` and
  `sumCube_placeSlice` are its converse. `sliceLow t i` is the strided subcube whose low bits
  are `i`, one entry every `2 ^ k`, and `evalMle_boolVec_append` its selection identity.
* **Low coordinates.** `lowCoords h z` is the low `k` coordinates of a point on `n ≥ k`, and
  `repeatHigh t h` reads a table on `k` variables on `n`, the same in every slice of the high
  coordinates: its extension ignores them (`evalMle_repeatHigh`).

A point is a `Vector R n`, and `z ++ s` puts `z` in the low coordinates.

Derived from Verified-zkEVM/leanth `leanth-project` at 23929f8c, by Aristotle (Harmonic),
Stefano Rocca and Elias Judin, ported to CompPoly's tables and little-endian indexing: the
partition of unity (`Polynomial/Multilinear.lean:213`, `eqTilde_sum_cube`), the collapse of a
sum onto one slice (`ProofSystem/ZeroCheck.lean:836-886`, `sum_prefix_collapse`), and the
selection identity (`ProofSystem/Stacking.lean:603`, `eval_MLE_stack_block`). The proofs are new:
they go through `eval_mle_eq_eval`, the dot product with `lagrangeBasis`, and one lemma,
`lagrangeBasis_cubeIndex`.

## Wrong readings excluded

* `evalMle_append_boolVec` reads the slice at the *high* index and `evalMle_boolVec_append`
  the slice at the *low* index; the two are different subcubes, a window of consecutive entries
  against one entry every `2 ^ k`.
* `placeSlice` puts zero in the other slices, so the cube sum is kept. Copying the table into
  every slice multiplies the sum by `2 ^ m`.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type*} [CommRing R]

/-! ## Sums and products of tables -/

/-- The sum of a table over the cube. -/
def sumCube {n : ℕ} (t : CMlPolynomialEval R n) : R := ∑ i : Fin (2 ^ n), t[i]

/-- The pointwise product of two tables. -/
def hadamard {n : ℕ} (s t : CMlPolynomialEval R n) : CMlPolynomialEval R n :=
  Vector.ofFn fun i ↦ s[i] * t[i]

@[simp] theorem hadamard_getElem {n : ℕ} (s t : CMlPolynomialEval R n) (i : Fin (2 ^ n)) :
    (hadamard s t)[i] = s[i] * t[i] := by
  simp [hadamard]

/-- `lagrangeBasis_getElem` with a natural-number index. -/
theorem lagrangeBasis_getElem_nat {n : ℕ} (w : Vector R n) {a : ℕ} (ha : a < 2 ^ n) :
    (lagrangeBasis w)[a] = ∏ b : Fin n, if a.testBit b then w[b] else 1 - w[b] := by
  have h := lagrangeBasis_getElem (w := w) ⟨a, ha⟩
  simp only [Fin.getElem_fin, BitVec.getLsb_eq_getElem, BitVec.getElem_ofFin] at h
  exact h

/-- Multilinear evaluation is the dot product of the table with the Lagrange basis. -/
theorem evalMle_eq_sum {n : ℕ} (t : CMlPolynomialEval R n) (x : Vector R n) :
    evalMle t x = ∑ i : Fin (2 ^ n), t[i] * (lagrangeBasis x)[i] := by
  rw [eval_mle_eq_eval, CMlPolynomialEval.eval, Vector.dotProduct_eq_root_dotProduct]
  simp [dotProduct, Vector.get_eq_getElem]

/-- Evaluation is invariant under casting the number of variables. -/
theorem evalMle_cast {n n' : ℕ} (h : n = n') (t : CMlPolynomialEval R n) (x : Vector R n) :
    evalMle (Vector.cast (congrArg (2 ^ ·) h) t) (Vector.cast h x) = evalMle t x := by
  subst h
  simp

/-- Evaluation at a point of another ring is invariant under casting the number of variables. -/
theorem eval₂Mle_cast {S : Type*} [CommRing S] (φ : R →+* S) {n n' : ℕ} (h : n = n')
    (t : CMlPolynomialEval R n) (x : Vector S n) :
    eval₂Mle (Vector.cast (congrArg (2 ^ ·) h) t) φ (Vector.cast h x) = eval₂Mle t φ x := by
  subst h
  simp

private theorem evalMle_replicate_one {n : ℕ} (x : Vector R n) :
    evalMle (Vector.replicate (2 ^ n) (1 : R)) x = 1 := by
  induction n with
  | zero => simp [evalMle_zero]
  | succ n ih =>
    rw [evalMle_succ]
    have h : evalMleLayer (Vector.replicate (2 ^ (n + 1)) (1 : R)) x.head =
        Vector.replicate (2 ^ n) 1 := by
      apply Vector.ext
      intro j hj
      rw [← Vector.get_eq_getElem _ ⟨j, hj⟩, evalMleLayer_get]
      simp only [Vector.get_replicate, Vector.getElem_replicate]
      ring
    rw [h, ih]

/-- The Lagrange basis sums to one over the cube: the partition of unity. -/
theorem sumCube_lagrangeBasis {n : ℕ} (r : Vector R n) : sumCube (lagrangeBasis r) = 1 := by
  have h := evalMle_replicate_one r
  rw [evalMle_eq_sum] at h
  simpa [sumCube] using h

/-- A constant table extends to the constant. -/
theorem evalMle_replicate {n : ℕ} (a : R) (x : Vector R n) :
    evalMle (Vector.replicate (2 ^ n) a) x = a := by
  rw [evalMle_eq_sum]
  simp only [Fin.getElem_fin, Vector.getElem_replicate]
  rw [← Finset.mul_sum]
  have hs := sumCube_lagrangeBasis x
  simp only [sumCube, Fin.getElem_fin] at hs
  rw [hs, mul_one]

/-! ## Splitting the cube -/

/-- The index of the cube `{0,1}^(k+m)` whose low `k` bits are `i` and whose high `m` bits are
`j`. -/
def cubeIndex {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) : Fin (2 ^ (k + m)) :=
  ⟨i.val + 2 ^ k * j.val, by
    rw [pow_add]
    calc i.val + 2 ^ k * j.val < 2 ^ k + 2 ^ k * j.val := Nat.add_lt_add_right i.isLt _
      _ = 2 ^ k * (j.val + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_left _ j.isLt⟩

@[simp] theorem cubeIndex_val {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (cubeIndex i j).val = i.val + 2 ^ k * j.val := rfl

theorem cubeIndex_div {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (cubeIndex i j).val / 2 ^ k = j.val := by
  rw [cubeIndex_val, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt i.isLt,
    zero_add]

theorem cubeIndex_mod {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (cubeIndex i j).val % 2 ^ k = i.val := by
  rw [cubeIndex_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Bit `a` of `cubeIndex i j` is bit `a` of `i` below `k` and bit `a - k` of `j` above. -/
theorem testBit_cubeIndex {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) (a : ℕ) :
    (cubeIndex i j).val.testBit a = if a < k then i.val.testBit a else j.val.testBit (a - k) := by
  rw [cubeIndex_val, add_comm]
  exact Nat.testBit_two_pow_mul_add j.val i.isLt a

/-- The split of the cube into low and high blocks, as an equivalence. -/
def cubeSplit (k m : ℕ) : Fin (2 ^ k) × Fin (2 ^ m) ≃ Fin (2 ^ (k + m)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by rw [pow_add, mul_comm])))

@[simp] theorem cubeSplit_apply {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    cubeSplit k m (i, j) = cubeIndex i j := by
  ext
  simp [cubeSplit, cubeIndex]

/-- A sum over the cube is a double sum over the high and the low block. -/
theorem sum_cube_split {M : Type*} [AddCommMonoid M] {k m : ℕ} (f : Fin (2 ^ (k + m)) → M) :
    ∑ x, f x = ∑ j : Fin (2 ^ m), ∑ i : Fin (2 ^ k), f (cubeIndex i j) := by
  rw [← (cubeSplit k m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- The low `k` coordinates of a point. -/
def lowVec {k m : ℕ} (w : Vector R (k + m)) : Vector R k :=
  Vector.ofFn fun a ↦ w[a.val]'(by omega)

/-- The high `m` coordinates of a point. -/
def highVec {k m : ℕ} (w : Vector R (k + m)) : Vector R m :=
  Vector.ofFn fun b ↦ w[k + b.val]'(by omega)

omit [CommRing R] in
@[simp] theorem lowVec_append {k m : ℕ} (z : Vector R k) (s : Vector R m) :
    lowVec (z ++ s) = z := by
  apply Vector.ext
  intro a _
  simp [lowVec]

omit [CommRing R] in
@[simp] theorem highVec_append {k m : ℕ} (z : Vector R k) (s : Vector R m) :
    highVec (z ++ s) = s := by
  apply Vector.ext
  intro b hb
  simp [highVec, Vector.getElem_append_right]

omit [CommRing R] in
/-- A point is its low coordinates followed by its high coordinates. -/
theorem lowVec_append_highVec {k m : ℕ} (w : Vector R (k + m)) :
    lowVec w ++ highVec w = w := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_append]
  split
  · simp [lowVec]
  · simp only [highVec, Vector.getElem_ofFn]
    congr 1
    (clear hi; omega)

/-- The Lagrange basis factors across the split of the index. -/
theorem lagrangeBasis_cubeIndex {k m : ℕ} (w : Vector R (k + m)) (i : Fin (2 ^ k))
    (j : Fin (2 ^ m)) :
    (lagrangeBasis w)[cubeIndex i j] =
      (lagrangeBasis (lowVec w))[i] * (lagrangeBasis (highVec w))[j] := by
  simp only [Fin.getElem_fin, lagrangeBasis_getElem_nat, testBit_cubeIndex]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [lowVec, a.isLt]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp [highVec]

/-! ## Boolean points -/

/-- The point of the cube with index `j`, as ring elements. -/
def boolVec {m : ℕ} (j : Fin (2 ^ m)) : Vector R m :=
  Vector.ofFn fun b ↦ if j.val.testBit b then 1 else 0

/-- The index of a cube point, read bit by bit: coordinate `b` is bit `b`, and a coordinate
that is not `1` reads as `0`. The inverse of `boolVec` on the cube (`boolIndex_boolVec`). -/
def boolIndex [DecidableEq R] : {m : ℕ} → Vector R m → Fin (2 ^ m)
  | 0, _ => 0
  | m + 1, p => ⟨(if p[0] = 1 then 1 else 0) + 2 * (boolIndex p.tail).val, by
      have := (boolIndex p.tail).isLt
      simp only [Nat.add_sub_cancel] at this
      rw [pow_succ]
      split <;> omega⟩

/-- The all-ones index of the cube `{0,1}^m`. -/
def onesIndex (m : ℕ) : Fin (2 ^ m) :=
  ⟨(2 ^ m - 1 : ℕ), by have := Nat.two_pow_pos m; omega⟩

/-- The point of index zero is the origin. -/
theorem boolVec_zero {m : ℕ} :
    (boolVec (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) : Vector R m) = Vector.replicate m 0 := by
  apply Vector.ext
  intro b hb
  simp [boolVec]

/-- The tail of a cube point is the cube point of the index halved. -/
theorem boolVec_tail {m : ℕ} (j : Fin (2 ^ (m + 1))) :
    (boolVec j : Vector R (m + 1)).tail =
      boolVec (⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩ :
        Fin (2 ^ m)) := by
  apply Vector.ext
  intro i hi
  simp only [boolVec, Vector.getElem_tail, Vector.getElem_ofFn, Nat.testBit_add_one]

/-- On the cube, the decoder inverts the encoder. -/
theorem boolIndex_boolVec [DecidableEq R] [Nontrivial R] :
    {m : ℕ} → (j : Fin (2 ^ m)) → boolIndex (boolVec j : Vector R m) = j
  | 0, j => by
    apply Fin.ext
    have hj : j.val = 0 := Nat.lt_one_iff.mp (by simp)
    simp only [boolIndex, Fin.val_zero, hj]
  | m + 1, j => by
    apply Fin.ext
    simp only [boolIndex, boolVec_tail, boolIndex_boolVec (m := m)]
    have h0 : (boolVec j : Vector R (m + 1))[0] = if j.val % 2 = 1 then 1 else 0 := by
      simp [boolVec, Nat.testBit_zero]
    rw [h0]
    have h := Nat.mod_add_div j.val 2
    by_cases hj : j.val % 2 = 1
    · rw [ite_eq_left hj, ite_eq_left rfl]
      (clear * - hj; omega)
    · rw [ite_eq_right hj, ite_eq_right zero_ne_one]
      (clear * - hj; omega)

/-- The decoder commutes with casting the number of variables. -/
theorem boolIndex_cast [DecidableEq R] {m m' : ℕ} (h : m = m') (p : Vector R m) :
    boolIndex (Vector.cast h p) = Fin.cast (congrArg (2 ^ ·) h) (boolIndex p) := by
  subst h
  rfl

/-- Casting the number of variables of a cube point casts its index. -/
theorem boolVec_cast {m m' : ℕ} (h : m = m') (j : Fin (2 ^ m)) :
    Vector.cast h (boolVec j : Vector R m) = boolVec (Fin.cast (congrArg (2 ^ ·) h) j) := by
  subst h
  rfl

/-- Two cube points side by side are the cube point of the combined index. -/
theorem boolVec_append {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (boolVec i : Vector R k) ++ (boolVec j : Vector R m) = boolVec (cubeIndex i j) := by
  apply Vector.ext
  intro a ha
  simp only [boolVec, Vector.getElem_append, Vector.getElem_ofFn, testBit_cubeIndex]
  split <;> rfl

/-- Two indices below `2 ^ m` agree iff their `m` low bits agree. -/
theorem fin_eq_iff_testBit {m : ℕ} (i j : Fin (2 ^ m)) :
    i = j ↔ ∀ b : Fin m, i.val.testBit b = j.val.testBit b := by
  refine ⟨fun h b ↦ by rw [h], fun h ↦ Fin.ext (Nat.eq_of_testBit_eq fun b ↦ ?_)⟩
  by_cases hb : b < m
  · exact h ⟨b, hb⟩
  · have hi : i.val < 2 ^ b :=
      lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (by (clear * - hb; omega)))
    have hj : j.val < 2 ^ b :=
      lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by (clear * - hb; omega)))
    rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]

/-- The Lagrange basis at a Boolean point is the indicator of that point. -/
theorem lagrangeBasis_boolVec {m : ℕ} (j i : Fin (2 ^ m)) :
    (lagrangeBasis (boolVec j : Vector R m))[i.val] = if i = j then 1 else 0 := by
  rw [lagrangeBasis_getElem_nat _ i.isLt]
  have h : ∀ b : Fin m,
      (if i.val.testBit b then (boolVec j : Vector R m)[b]
        else 1 - (boolVec j : Vector R m)[b]) =
      if i.val.testBit b = j.val.testBit b then 1 else 0 := by
    intro b
    simp only [boolVec, Fin.getElem_fin, Vector.getElem_ofFn]
    cases i.val.testBit b <;> cases j.val.testBit b <;> simp
  simp only [h, Fintype.prod_boole]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, (fin_eq_iff_testBit i j).not.mp hij]

/-- Evaluating a table at a point of the cube reads the entry. -/
theorem evalMle_boolVec {m : ℕ} (t : CMlPolynomialEval R m) (j : Fin (2 ^ m)) :
    evalMle t (boolVec j) = t[j] := by
  rw [evalMle_eq_sum]
  simp only [Fin.getElem_fin, lagrangeBasis_boolVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## Slices: reading and placing a subcube -/

/-- The slice of a table at the high index `j`: the entries whose high `m` bits are `j`. -/
def slice {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m)) :
    CMlPolynomialEval R k :=
  Vector.ofFn fun i ↦ t[cubeIndex i j]

omit [CommRing R] in
theorem slice_getElem {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m))
    (i : Fin (2 ^ k)) : (slice t j)[i] = t[cubeIndex i j] := by
  simp [slice]

/-- The bound of `cubeIndex`, on natural numbers. -/
theorem cubeIndex_lt {k m : ℕ} {i : ℕ} (hi : i < 2 ^ k) (j : Fin (2 ^ m)) :
    i + 2 ^ k * j.val < 2 ^ (k + m) :=
  (cubeIndex ⟨i, hi⟩ j).isLt

omit [CommRing R] in
/-- `slice_getElem` with a natural-number index. -/
theorem slice_getElem_nat {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m)) {i : ℕ}
    (hi : i < 2 ^ k) :
    (slice t j)[i] = t[i + 2 ^ k * j.val]'(cubeIndex_lt hi j) := by
  rw [slice, Vector.getElem_ofFn]
  rfl

/-- Mapping the entries commutes with taking a slice. -/
theorem slice_map {S : Type*} [CommRing S] (φ : R →+* S) {k m : ℕ}
    (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m)) :
    CMlPolynomialEval.map φ (slice t j) = slice (CMlPolynomialEval.map φ t) j := by
  apply Vector.ext
  intro i hi
  simp [slice, CMlPolynomialEval.map]

/-- Evaluation at a split point is the sum of the slices' evaluations, each weighted by the
Lagrange basis of the high coordinates. -/
theorem evalMle_split {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k)
    (s : Vector R m) :
    evalMle t (z ++ s) = ∑ j : Fin (2 ^ m), (lagrangeBasis s)[j] * evalMle (slice t j) z := by
  rw [evalMle_eq_sum, sum_cube_split]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalMle_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangeBasis_cubeIndex, lowVec_append, highVec_append, slice_getElem]
  ring

/-- The selection identity: a Boolean high coordinate selects the slice at that index. -/
theorem evalMle_append_boolVec {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k)
    (j : Fin (2 ^ m)) :
    evalMle t (z ++ (boolVec j : Vector R m)) = evalMle (slice t j) z := by
  rw [evalMle_split]
  simp only [Fin.getElem_fin, lagrangeBasis_boolVec, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The slice of a table at the low index `i`: the entries whose low `k` bits are `i`, one
every `2 ^ k` entries. -/
def sliceLow {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (i : Fin (2 ^ k)) :
    CMlPolynomialEval R m :=
  Vector.ofFn fun j ↦ t[cubeIndex i j]

omit [CommRing R] in
theorem sliceLow_getElem {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (i : Fin (2 ^ k))
    (j : Fin (2 ^ m)) : (sliceLow t i)[j] = t[cubeIndex i j] := by
  simp [sliceLow]

/-- Mapping the entries commutes with taking a low slice. -/
theorem sliceLow_map {S : Type*} [CommRing S] (φ : R →+* S) {k m : ℕ}
    (t : CMlPolynomialEval R (k + m)) (i : Fin (2 ^ k)) :
    CMlPolynomialEval.map φ (sliceLow t i) = sliceLow (CMlPolynomialEval.map φ t) i := by
  apply Vector.ext
  intro j hj
  simp [sliceLow, CMlPolynomialEval.map]

/-- The strided selection identity: Boolean low coordinates select the slice at that low
index. The mirror of `evalMle_append_boolVec`. -/
theorem evalMle_boolVec_append {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (i : Fin (2 ^ k))
    (s : Vector R m) :
    evalMle t ((boolVec i : Vector R k) ++ s) = evalMle (sliceLow t i) s := by
  rw [evalMle_split, evalMle_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalMle_boolVec, slice_getElem, sliceLow_getElem, mul_comm]

/-- A table placed at the high index `j`: its entries in the slice at `j`, zero in every other
slice. -/
def placeSlice {k m : ℕ} (t : CMlPolynomialEval R k) (j : Fin (2 ^ m)) :
    CMlPolynomialEval R (k + m) :=
  Vector.ofFn fun x ↦ if x.val / 2 ^ k = j.val then
    t[x.val % 2 ^ k]'(Nat.mod_lt _ (Nat.two_pow_pos k)) else 0

/-- Slicing a placed table gives the table at its index and zero at every other index. -/
theorem slice_placeSlice {k m : ℕ} (t : CMlPolynomialEval R k) (j h : Fin (2 ^ m)) :
    slice (placeSlice t j) h = if h = j then t else Vector.replicate (2 ^ k) 0 := by
  apply Vector.ext
  intro i hi
  have hdiv := cubeIndex_div (⟨i, hi⟩ : Fin (2 ^ k)) h
  simp only [cubeIndex_val] at hdiv
  by_cases hh : h = j
  · subst h
    simp [slice, placeSlice, hdiv, Nat.mod_eq_of_lt hi]
  · have hn : h.val ≠ j.val := fun he ↦ hh (Fin.ext he)
    simp [slice, placeSlice, hdiv, hh, hn]

/-- The extension of a placed table is the table's extension times the Lagrange basis of the
high coordinates at the index. -/
theorem evalMle_placeSlice {k m : ℕ} (t : CMlPolynomialEval R k) (j : Fin (2 ^ m))
    (z : Vector R k) (s : Vector R m) :
    evalMle (placeSlice t j) (z ++ s) = (lagrangeBasis s)[j] * evalMle t z := by
  rw [evalMle_split, Finset.sum_eq_single j]
  · simp [slice_placeSlice]
  · intro h _ hh
    simp [slice_placeSlice, hh, evalMle_replicate]
  · simp

/-! ## Splitting the low coordinates, and one coordinate at a time -/

/-- The low split: evaluation at `z ++ s` is the sum over the low index of the evaluations at the
Boolean low points, weighted by the Lagrange basis of `z`. -/
theorem evalMle_split_low {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k)
    (s : Vector R m) :
    evalMle t (z ++ s) =
      ∑ i : Fin (2 ^ k), (lagrangeBasis z)[i] * evalMle t ((boolVec i : Vector R k) ++ s) := by
  rw [evalMle_eq_sum, sum_cube_split, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalMle_eq_sum, sum_cube_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangeBasis_cubeIndex, lowVec_append, highVec_append, Finset.mul_sum,
    Finset.sum_eq_single i]
  · rw [lagrangeBasis_cubeIndex, lowVec_append, highVec_append]
    simp only [Fin.getElem_fin, lagrangeBasis_boolVec, ite_true]
    ring
  · intro i' _ hne
    rw [lagrangeBasis_cubeIndex, lowVec_append, highVec_append]
    simp [lagrangeBasis_boolVec, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Evaluation is linear: the extension of a weighted sum of tables is the weighted sum of
their extensions. -/
theorem evalMle_ofFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → R)
    (p : ι → CMlPolynomialEval R n) (r : Vector R n) :
    evalMle (Vector.ofFn fun x ↦ ∑ i ∈ s, a i * (p i)[x]) r = ∑ i ∈ s, a i * evalMle (p i) r := by
  simp only [evalMle_eq_sum, Fin.getElem_fin, Vector.getElem_ofFn, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Evaluation is affine in each coordinate: the value at a point whose coordinate `k` is `X`
interpolates between the values at `0` and at `1`. -/
theorem evalMle_set {n : ℕ} (t : CMlPolynomialEval R n) (p : Vector R n) {k : ℕ} (hk : k < n)
    (X : R) :
    evalMle t (p.set k X) = (1 - X) * evalMle t (p.set k 0) + X * evalMle t (p.set k 1) := by
  simp only [evalMle_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Fin.getElem_fin, lagrangeBasis_getElem_nat _ a.isLt]
  have hrest : ∀ Y : R, ∏ b ∈ Finset.univ.erase (⟨k, hk⟩ : Fin n),
      (if a.val.testBit b then (p.set k Y)[b.val] else 1 - (p.set k Y)[b.val]) =
      ∏ b ∈ Finset.univ.erase (⟨k, hk⟩ : Fin n),
        (if a.val.testBit b then p[b.val] else 1 - p[b.val]) := by
    intro Y
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hbk : k ≠ b.val := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h.symm)
    rw [Vector.getElem_set_ne hk b.isLt hbk]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin n)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin n)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin n)),
    hrest, hrest, hrest]
  simp only [Vector.getElem_set_self]
  cases a.val.testBit k <;> simp <;> ring

/-! ## Tables of the low coordinates -/

omit [CommRing R] in
/-- The low `k` coordinates of a point on `n ≥ k` coordinates. -/
def lowCoords {k n : ℕ} (h : k ≤ n) (z : Vector R n) : Vector R k :=
  Vector.cast (min_eq_left h) (z.take k)

omit [CommRing R] in
@[simp] theorem getElem_lowCoords {k n : ℕ} (h : k ≤ n) (z : Vector R n) {a : ℕ} (ha : a < k) :
    (lowCoords h z)[a] = z[a] := by
  simp only [lowCoords, Vector.getElem_cast, Vector.getElem_take]

omit [CommRing R] in
/-- The low coordinates of a point split at `k` are its first part. -/
@[simp] theorem lowCoords_append {k m : ℕ} (z : Vector R k) (s : Vector R m) :
    lowCoords (Nat.le_add_right k m) (z ++ s) = z := by
  apply Vector.ext
  intro a ha
  rw [getElem_lowCoords _ _ ha, Vector.getElem_append_left ha]

/-- A table on `k` coordinates read on `n ≥ k`: the entry at `x` is the table's entry at the low
`k` bits of `x`, whatever the high bits. -/
def repeatHigh {k n : ℕ} (t : CMlPolynomialEval R k) (_ : k ≤ n) : CMlPolynomialEval R n :=
  Vector.ofFn fun x ↦ t[x.val % 2 ^ k]'(Nat.mod_lt _ (Nat.two_pow_pos k))

omit [CommRing R] in
/-- Every slice of a repeated table is the table. -/
theorem slice_repeatHigh {k m : ℕ} (t : CMlPolynomialEval R k) (j : Fin (2 ^ m)) :
    slice (repeatHigh t (Nat.le_add_right k m)) j = t := by
  apply Vector.ext
  intro i hi
  rw [← Fin.getElem_fin _ ⟨i, hi⟩, slice_getElem]
  simp only [repeatHigh, Fin.getElem_fin, Vector.getElem_ofFn, cubeIndex_mod]

/-- The extension of a repeated table ignores the high coordinates: it is the table's extension
at the low ones. -/
theorem evalMle_repeatHigh {k n : ℕ} (t : CMlPolynomialEval R k) (h : k ≤ n) (z : Vector R n) :
    evalMle (repeatHigh t h) z = evalMle t (lowCoords h z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← lowVec_append_highVec z, evalMle_split]
  simp only [slice_repeatHigh, ← Finset.sum_mul, lowCoords_append]
  have hs := sumCube_lagrangeBasis (highVec z)
  simp only [sumCube] at hs
  rw [hs, one_mul]

end
end LeanVM.Protocol
end BroadLvmCpMultilinear

section BroadLvmCpAmbientStacking
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/AmbientStacking.lean` (formal rev 40f877dc) as `LvmCpAmbientStacking` for lvm (WP-2).
/-
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Aristotle (Harmonic)

Derived-source notice:
Copyright (c) 2026 Leanth Contributors. All rights reserved.
-/

/-
  LeanVM.Protocol.ToCompPoly.AmbientStacking

  The multilinear extension of an aligned stack at an arbitrary point, for any pad. Candidate
  for CompPoly.
-/


-- ===== merged from `LvmCpStacking` (GOLF module merge: `LvmCpStacking.lean` is now a stub importing `LvmCpAmbientStacking`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToCompPoly/Stacking.lean` (formal rev 40f877dc) as `LvmCpStacking` for lvm (WP-2).
/-
  LeanVM.Protocol.ToCompPoly.Stacking

  Aligned stacking of hypercube tables of different heights into one table, and the selection
  identity: the stack at a point whose high coordinates are a block's selector bits is that
  block at the low coordinates. Candidate for CompPoly.
-/

/-!
# Aligned stacking

A `Blocks` is a list of sizes, largest first: block `b` has `2 ^ size b` entries. Laid end to
end in that order, each block starts at an offset that is a multiple of its own height
(`pow_size_dvd_offset`), so it occupies a subcube of any table tall enough to hold them all:
the subcube whose high coordinates are the bits of `selector b = offset b / 2 ^ size b`. The
layout knows sizes only. The tables are a separate argument, `t : B.Tables R`, one table per
block over any commutative ring, so one layout serves tables over different rings.

* `stackAt t μ pad` lays the tables out on `μ` variables and fills the rest with `pad`.
* `unstack hμ q b` reads block `b` off any table `q` of `μ` variables, stack or not.
* `extendPoint hμ b z` lifts a point of block `b` to the point `(z, selector bits)` of the stack;
  `lowPoint` and `highPoint` split a point of the stack the same way.
* The selection identity: `stack_eval` for a stack, and `unstack_eval₂`, `stack_eval₂` for any
  table or a stack when the point lies in another ring than the entries.
  `unstack_eval₂_eq_sumCube` writes it as a sum over the cube against a Lagrange basis.
* `map_stackAt`, `unstack_map`: mapping the entries commutes with stacking and reading.
* `total_eq_sum`, `prod_stackAt`: the total height is the sum of the blocks' heights, and the
  product of a stack's cells is the product of its blocks' cells times the pad once per cell no
  block covers.

Candidate for CompPoly, beside `CompPoly.Multilinear`: every object here is a CompPoly table or
its evaluation. The request it answers is tracked upstream as
[ArkLib #900](https://github.com/Verified-zkEVM/ArkLib/issues/900). Nothing here transcribes a
source.

Derived from Verified-zkEVM/leanth `leanth-project` at 23929f8c, by Aristotle (Harmonic),
Stefano Rocca and Elias Judin: the layout is `ProofSystem/Stacking.lean:48` (`AlignedLayout`),
alignment is `pow_height_dvd_offset` (:388), the window lemmas are :397 and :409, the selection
identity is `eval_MLE_stack_block` (:603), and reading a block is `unstack` (:724-777), restated
little-endian. The proofs are new.

## Wrong readings excluded

* Alignment is a theorem of the descending order, not a hypothesis: sizes 2, 1, 0 in that order
  are aligned, in any other order they are not.
* The pad is a parameter, and no selection identity depends on it.
* `stackAt` is total: when the tables do not fit on `μ` variables it truncates. Every statement
  that needs the fit takes `B.total ≤ 2 ^ μ`.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type*} [CommRing R]

/-- The sizes of the blocks of an aligned layout: `n` blocks, block `b` on `size b` variables,
largest first. -/
structure Blocks where
  /-- The number of blocks. -/
  n : ℕ
  /-- The number of variables of each block; its height is `2 ^ size b`. -/
  size : Fin n → ℕ
  /-- Largest first. -/
  descending : Antitone size

namespace Blocks

variable (B : Blocks)

/-- One table per block, over the ring `R`. -/
abbrev Tables (R : Type*) : Type _ := (b : Fin B.n) → CMlPolynomialEval R (B.size b)

/-! ## Offsets -/

/-- The sum of the heights of the first `k` blocks. -/
def offsetNat (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.range k, if h : c < B.n then 2 ^ B.size ⟨c, h⟩ else 0

/-- The offset of block `b`: the sum of the heights of the blocks before it. -/
def offset (b : Fin B.n) : ℕ := B.offsetNat b.val

/-- The total height of the blocks. -/
def total : ℕ := B.offsetNat B.n

/-- The total height is the sum of the blocks' heights. -/
theorem total_eq_sum : B.total = ∑ b : Fin B.n, 2 ^ B.size b := by
  rw [total, offsetNat, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun b _ ↦ dite_eq_left b.isLt

theorem offsetNat_succ (k : ℕ) (hk : k < B.n) :
    B.offsetNat (k + 1) = B.offsetNat k + 2 ^ B.size ⟨k, hk⟩ := by
  simp [offsetNat, Finset.sum_range_succ, hk]

theorem offsetNat_mono : Monotone B.offsetNat := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Windows of distinct blocks are disjoint and in order. -/
theorem offset_add_pow_le_offset {b c : Fin B.n} (hbc : b < c) :
    B.offset b + 2 ^ B.size b ≤ B.offset c := by
  rw [offset, offset, ← B.offsetNat_succ b.val b.isLt]
  exact B.offsetNat_mono hbc

/-- Every window fits below the total. -/
theorem offset_add_pow_le_total (b : Fin B.n) : B.offset b + 2 ^ B.size b ≤ B.total := by
  rw [offset, total, ← B.offsetNat_succ b.val b.isLt]
  exact B.offsetNat_mono b.isLt

/-- Alignment: the offset of a block is a multiple of its height, because every earlier block
is at least as large. -/
theorem pow_size_dvd_offset (b : Fin B.n) : 2 ^ B.size b ∣ B.offset b := by
  unfold offset offsetNat
  refine Finset.dvd_sum fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  have hcn : c < B.n := lt_trans hc b.isLt
  rw [dite_eq_left hcn]
  exact Nat.pow_dvd_pow 2 (B.descending (Fin.le_def.mpr (Nat.le_of_lt hc)))

/-- Index `x` lies in the window of block `b`. -/
abbrev InWindow (b : Fin B.n) (x : ℕ) : Prop :=
  B.offset b ≤ x ∧ x < B.offset b + 2 ^ B.size b

theorem inWindow_unique {b c : Fin B.n} {x : ℕ} (hb : B.InWindow b x) (hc : B.InWindow c x) :
    b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact absurd (lt_of_lt_of_le hb.2 (B.offset_add_pow_le_offset h)) (not_lt.mpr hc.1)
  · exact h
  · exact absurd (lt_of_lt_of_le hc.2 (B.offset_add_pow_le_offset h)) (not_lt.mpr hb.1)

/-- Every index below the total belongs to a block window: there are no internal gaps. -/
theorem exists_inWindow {x : ℕ} (hx : x < B.total) : ∃ b, B.InWindow b x := by
  by_contra h
  have hno : ∀ b : Fin B.n, ¬ B.InWindow b x := by simpa using h
  have hprefix : ∀ k, k ≤ B.n → B.offsetNat k ≤ x := by
    intro k hk
    induction k with
    | zero => simp [offsetNat]
    | succ k ih =>
      have hk' : k < B.n := by (clear * - hk; omega)
      have hp := ih (by (clear * - hk; omega))
      rw [B.offsetNat_succ k hk']
      have hn := hno ⟨k, hk'⟩
      change ¬ (B.offsetNat k ≤ x ∧ x < B.offsetNat k + 2 ^ B.size ⟨k, hk'⟩) at hn
      (clear * - hk' hp hn; omega)
  have := hprefix B.n le_rfl
  exact (not_lt_of_ge this) hx

/-- Alignment identifies window membership with the quotient selecting the high slice. -/
theorem inWindow_iff_div (b : Fin B.n) (x : ℕ) :
    B.InWindow b x ↔ x / 2 ^ B.size b = B.offset b / 2 ^ B.size b := by
  have ha := Nat.mul_div_cancel' (B.pow_size_dvd_offset b)
  rw [Nat.div_eq_iff (Nat.two_pow_pos (B.size b))]
  rw [Nat.mul_comm (B.offset b / 2 ^ B.size b), ha]
  have hp := Nat.two_pow_pos (B.size b)
  change (B.offset b ≤ x ∧ x < B.offset b + 2 ^ B.size b) ↔ _
  (clear * - B b x ha hp; omega)

/-! ## The stack -/

/-- The stack on `μ` variables: block `b`'s entries at its window, `pad` past the total. -/
def stackAt (t : B.Tables R) (μ : ℕ) (pad : R) : CMlPolynomialEval R μ :=
  Vector.ofFn fun x ↦
    if B.total ≤ x.val then pad
    else ∑ b : Fin B.n,
      if B.InWindow b x.val then ((t b)[x.val - B.offset b]?).getD 0 else 0

theorem stackAt_getElem_of_inWindow (t : B.Tables R) {μ : ℕ} (pad : R) {b : Fin B.n} {x : ℕ}
    (hx : x < 2 ^ μ) (h : B.InWindow b x) :
    (B.stackAt t μ pad)[x] = (t b)[x - B.offset b]'(by have := h.2; omega) := by
  simp only [stackAt, Vector.getElem_ofFn]
  rw [ite_eq_right (by have := B.offset_add_pow_le_total b; (clear * - B x μ b h this; omega)), Finset.sum_eq_single b]
  · rw [ite_eq_left h, Vector.getElem?_eq_getElem (by have := h.2; (clear * - x B b μ h; omega)), Option.getD_some]
  · intro c _ hc
    rw [ite_eq_right fun h' ↦ hc (B.inWindow_unique h' h)]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem stackAt_getElem_of_total_le (t : B.Tables R) {μ : ℕ} (pad : R) {x : ℕ}
    (hx : x < 2 ^ μ) (h : B.total ≤ x) : (B.stackAt t μ pad)[x] = pad := by
  simp [stackAt, h]

/-- Mapping the entries commutes with stacking, the pad included. No injectivity and no fit
hypothesis is needed. -/
theorem map_stackAt {S : Type*} [CommRing S] (φ : R →+* S) (t : B.Tables R) (μ : ℕ)
    (pad : R) :
    CMlPolynomialEval.map φ (B.stackAt t μ pad) =
      B.stackAt (fun b ↦ CMlPolynomialEval.map φ (t b)) μ (φ pad) := by
  apply Vector.ext
  intro x hx
  simp only [CMlPolynomialEval.map, Vector.getElem_map, stackAt, Vector.getElem_ofFn]
  change φ (if B.total ≤ x then pad else ∑ b : Fin B.n,
      if B.InWindow b x then ((t b)[x - B.offset b]?).getD 0 else 0) =
    if B.total ≤ x then φ pad else ∑ b : Fin B.n,
      if B.InWindow b x then (Vector.map φ (t b))[x - B.offset b]?.getD 0 else 0
  split_ifs <;>
    simp_all only [map_sum, apply_ite, Vector.getElem?_map, ← Option.getD_map, map_zero]

/-- A stack that the blocks fill does not depend on the pad. -/
theorem stackAt_eq_of_total_eq (t : B.Tables R) {μ : ℕ} (h : B.total = 2 ^ μ) (pad pad' : R) :
    B.stackAt t μ pad = B.stackAt t μ pad' := by
  apply Vector.ext
  intro i hi
  simp [stackAt, h, Nat.not_le.mpr hi]

/-! ## Selectors -/

/-- Every block fits in a stack of `μ` variables. -/
theorem size_le {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n) : B.size b ≤ μ := by
  have h1 : 2 ^ B.size b ≤ 2 ^ μ :=
    le_trans (by have := B.offset_add_pow_le_total b; (clear * - this; omega)) hμ
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

/-- The selector of block `b` in a stack of `μ` variables: the index `offset_b >> size_b` of
the high `μ - size_b` coordinates. -/
def selector {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n) : Fin (2 ^ (μ - B.size b)) :=
  ⟨B.offset b / 2 ^ B.size b, by
    have h1 := B.offset_add_pow_le_total b
    have h2 : B.offset b < 2 ^ B.size b * 2 ^ (μ - B.size b) := by
      rw [← pow_add, Nat.add_sub_cancel' (B.size_le hμ b)]
      have h3 := Nat.two_pow_pos (B.size b)
      omega
    exact Nat.div_lt_of_lt_mul h2⟩

@[simp] theorem selector_val {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n) :
    (B.selector hμ b).val = B.offset b / 2 ^ B.size b := rfl

/-- A point of block `b` lifted to the stack: the point in the low coordinates, the bits of the
block's selector in the high ones. -/
def extendPoint {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n) (z : Vector R (B.size b)) :
    Vector R μ :=
  Vector.cast (Nat.add_sub_cancel' (B.size_le hμ b))
    (z ++ (boolVec (B.selector hμ b) : Vector R (μ - B.size b)))

/-- The low coordinates of a point of the stack: a point of block `b`. -/
def lowPoint {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n) (z : Vector R μ) :
    Vector R (B.size b) :=
  lowVec (Vector.cast (Nat.add_sub_cancel' (B.size_le hμ b)).symm z)

/-- The high coordinates of a point of the stack, on which block `b`'s selector is tested. -/
def highPoint {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n) (z : Vector R μ) :
    Vector R (μ - B.size b) :=
  highVec (Vector.cast (Nat.add_sub_cancel' (B.size_le hμ b)).symm z)

omit [CommRing R] in
/-- A point of the stack is its low part followed by its high part. -/
theorem cast_lowPoint_append_highPoint {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n)
    (z : Vector R μ) :
    Vector.cast (Nat.add_sub_cancel' (B.size_le hμ b))
      (B.lowPoint hμ b z ++ B.highPoint hμ b z) = z := by
  rw [lowPoint, highPoint, lowVec_append_highVec]
  simp

/-! ## Reading a block off a table -/

/-- Block `b` read off a table of `μ` variables: the cells of its window. The table need not be
a stack. -/
def unstack {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (q : CMlPolynomialEval R μ)
    (b : Fin B.n) : CMlPolynomialEval R (B.size b) :=
  slice (Vector.cast (congrArg (2 ^ ·) (Nat.add_sub_cancel' (B.size_le hμ b)).symm) q)
    (B.selector hμ b)

omit [CommRing R] in
/-- A block read is the cell at the block's offset plus the local index. -/
theorem unstack_getElem {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (q : CMlPolynomialEval R μ)
    (b : Fin B.n) {i : ℕ} (hi : i < 2 ^ B.size b) :
    (B.unstack hμ q b)[i] = q[i + B.offset b]'(by
      have := B.offset_add_pow_le_total b
      omega) := by
  rw [unstack, slice_getElem_nat _ _ hi]
  simp [selector_val, Nat.mul_div_cancel' (B.pow_size_dvd_offset b)]

/-- Reading a block off the stack returns the block. -/
@[simp] theorem unstack_stackAt (t : B.Tables R) {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (pad : R)
    (b : Fin B.n) : B.unstack hμ (B.stackAt t μ pad) b = t b := by
  apply Vector.ext
  intro i hi
  rw [B.unstack_getElem hμ _ b hi]
  have hx : i + B.offset b < 2 ^ μ := by
    have := B.offset_add_pow_le_total b
    (clear * - i B b μ hμ hi this; omega)
  rw [B.stackAt_getElem_of_inWindow t (b := b) pad hx ⟨by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - B b i; omega)), by (clear * - hi; omega)⟩]
  simp

/-- Mapping the entries commutes with reading a block. -/
theorem unstack_map {S : Type*} [CommRing S] (φ : R →+* S) {μ : ℕ}
    (hμ : B.total ≤ 2 ^ μ) (q : CMlPolynomialEval R μ) (b : Fin B.n) :
    B.unstack hμ (CMlPolynomialEval.map φ q) b =
      CMlPolynomialEval.map φ (B.unstack hμ q b) := by
  apply Vector.ext
  intro i hi
  rw [B.unstack_getElem hμ _ b hi]
  simp only [CMlPolynomialEval.map, Vector.getElem_map]
  exact congrArg φ (B.unstack_getElem hμ q b hi).symm

/-! ## The selection identity -/

/-- The selection identity, for any table: the table at a lifted point is the block read off
it, at the point. -/
private theorem unstack_eval {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (q : CMlPolynomialEval R μ)
    (b : Fin B.n) (z : Vector R (B.size b)) :
    evalMle q (B.extendPoint hμ b z) = evalMle (B.unstack hμ q b) z := by
  have hk : B.size b + (μ - B.size b) = μ := Nat.add_sub_cancel' (B.size_le hμ b)
  have hq : q = Vector.cast (congrArg (2 ^ ·) hk)
      (Vector.cast (congrArg (2 ^ ·) hk.symm) q) := by simp
  rw [extendPoint]
  conv_lhs => rw [hq, evalMle_cast hk, evalMle_append_boolVec]
  rfl

/-- The selection identity at a point of another ring. -/
theorem unstack_eval₂ {S : Type*} [CommRing S] (φ : R →+* S) {μ : ℕ}
    (hμ : B.total ≤ 2 ^ μ) (q : CMlPolynomialEval R μ) (b : Fin B.n)
    (z : Vector S (B.size b)) :
    eval₂Mle q φ (B.extendPoint hμ b z) = eval₂Mle (B.unstack hμ q b) φ z := by
  rw [eval₂Mle, eval₂Mle, ← B.unstack_map]
  exact B.unstack_eval hμ (CMlPolynomialEval.map φ q) b z

/-- The selection identity for the stack at a point of another ring. -/
theorem stack_eval₂ {S : Type*} [CommRing S] (φ : R →+* S) (t : B.Tables R) {μ : ℕ}
    (hμ : B.total ≤ 2 ^ μ) (pad : R) (b : Fin B.n) (z : Vector S (B.size b)) :
    eval₂Mle (B.stackAt t μ pad) φ (B.extendPoint hμ b z) = eval₂Mle (t b) φ z := by
  rw [B.unstack_eval₂, B.unstack_stackAt]

/-! ## The product of a stack's cells -/

/-- The cells of the first `k` blocks, read off the stack as an initial segment, multiply to the
product of those blocks' cells. -/
private theorem prod_range_offsetNat (t : B.Tables R) {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (pad : R)
    (k : ℕ) (hk : k ≤ B.n) :
    ∏ x ∈ Finset.range (B.offsetNat k),
        (if h : x < 2 ^ μ then (B.stackAt t μ pad)[x] else 1) =
      ∏ c ∈ Finset.range k, if h : c < B.n then ∏ y : Fin (2 ^ B.size ⟨c, h⟩), (t ⟨c, h⟩)[y]
        else 1 := by
  induction k with
  | zero => simp [offsetNat]
  | succ k ih =>
    have hkn : k < B.n := by (clear * - hk; omega)
    rw [B.offsetNat_succ k hkn, Finset.prod_range_add, ih (by (clear * - hk; omega)), Finset.prod_range_succ,
      dite_eq_left hkn]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    have hwin : B.InWindow ⟨k, hkn⟩ (B.offsetNat k + y) := ⟨by simp [offset], by simp [offset]⟩
    have hx : B.offsetNat k + y < 2 ^ μ := by
      have := B.offset_add_pow_le_total ⟨k, hkn⟩
      simp only [offset] at this
      (clear * - B k hkn y μ hμ this; omega)
    rw [dite_eq_left hx, B.stackAt_getElem_of_inWindow t pad hx hwin]
    simp [offset]

/-- The product of a stack's cells is the product of its blocks' cells, times the pad once for
each cell no block covers. -/
theorem prod_stackAt (t : B.Tables R) {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (pad : R) :
    ∏ x : Fin (2 ^ μ), (B.stackAt t μ pad)[x] =
      (∏ b : Fin B.n, ∏ y : Fin (2 ^ B.size b), (t b)[y]) * pad ^ (2 ^ μ - B.total) := by
  have hrange : ∏ x : Fin (2 ^ μ), (B.stackAt t μ pad)[x] =
      ∏ x ∈ Finset.range (2 ^ μ), (if h : x < 2 ^ μ then (B.stackAt t μ pad)[x] else 1) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun x _ ↦ by simp
  rw [hrange, show Finset.range (2 ^ μ) = Finset.range (B.total + (2 ^ μ - B.total)) by
    rw [Nat.add_sub_cancel' hμ], Finset.prod_range_add]
  congr 1
  · rw [total, B.prod_range_offsetNat t hμ pad B.n le_rfl, ← Fin.prod_univ_eq_prod_range]
    simp
  · rw [← Finset.card_range (2 ^ μ - B.total), ← Finset.prod_const]
    refine Finset.prod_congr (by simp) fun y hy ↦ ?_
    rw [Finset.mem_range] at hy
    have hx : B.total + y < 2 ^ μ := by (clear * - B y μ hμ hy; omega)
    rw [dite_eq_left hx, B.stackAt_getElem_of_total_le t pad hx (by (clear * - B y μ; omega))]

end Blocks

end
end LeanVM.Protocol
end
-- ===== end of `LvmCpStacking` =====

/-!
# A stack at an arbitrary point

At a point whose high coordinates are not selector bits, every block contributes. The block
`b` contributes its extension at the point's low coordinates, weighted by
`selectorWeight b`, the Lagrange basis of the high coordinates at the block's selector; the
cells no block covers contribute the pad, weighted by what is left of the partition of unity
(`stack_eval_ambient`). When the blocks fill the stack the weights sum to one
(`sum_selectorWeight_of_total_eq`).
`stack_eval₂_ambient` is the statement at a point of another ring than the entries. Over an
arbitrary commutative ring.

Candidate for CompPoly, beside `CompPoly.Multilinear`. The request it answers is tracked
upstream as [ArkLib #900](https://github.com/Verified-zkEVM/ArkLib/issues/900). Nothing here
transcribes a source.

Derived from Verified-zkEVM/leanth at 23929f8c922cd4461ab22dbfaa6520f3ad23a3b2,
`Leanth/LeanVM/Protocol.lean:9818-9850` (`eval_MLE_stack_ambient`), by Aristotle (Harmonic),
Stefano Rocca and Elias Judin. The source statement, for pad zero, is extended to any pad and
to a point of another ring.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

section

variable {R : Type*} [CommRing R]

private theorem evalMle_map_sub_const {n : ℕ} (t : CMlPolynomialEval R n) (a : R)
    (z : Vector R n) :
    evalMle (Vector.map (fun x ↦ x - a) t) z = evalMle t z - a := by
  rw [evalMle_eq_sum]
  simp only [Fin.getElem_fin, Vector.getElem_map, sub_mul, Finset.sum_sub_distrib]
  have hc : (∑ i : Fin (2 ^ n), a * (lagrangeBasis z)[i.val]) = a := by
    simpa only [evalMle_eq_sum, Fin.getElem_fin, Vector.getElem_replicate] using
      evalMle_replicate a z
  rw [hc]
  congr 1
  exact (evalMle_eq_sum t z).symm

namespace Blocks

variable (B : Blocks)

/-- The weight of block `b` at a point of the stack: the Lagrange basis of the point's high
coordinates at the block's selector. -/
def selectorWeight {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n) (z : Vector R μ) : R :=
  (lagrangeBasis (B.highPoint hμ b z))[B.selector hμ b]

/-- A table placed in a block's window, zero outside it. -/
def windowTable {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n)
    (t : CMlPolynomialEval R (B.size b)) : CMlPolynomialEval R μ :=
  Vector.cast (congrArg (2 ^ ·) (Nat.add_sub_cancel' (B.size_le hμ b)))
    (placeSlice t (B.selector hμ b))

/-- A window table reads the local value inside its window and vanishes outside it. -/
theorem windowTable_getElem {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n)
    (t : CMlPolynomialEval R (B.size b)) (x : Fin (2 ^ μ)) :
    (B.windowTable hμ b t)[x] = if h : B.InWindow b x.val then
      t[x.val - B.offset b]'(by have := h.2; omega) else 0 := by
  simp only [windowTable, Fin.getElem_fin, Vector.getElem_cast, placeSlice,
    Vector.getElem_ofFn, selector_val]
  by_cases hx : B.InWindow b x.val
  · have hd := (B.inWindow_iff_div b x.val).mp hx
    have hm := Nat.mod_add_div x.val (2 ^ B.size b)
    rw [hd, Nat.mul_div_cancel' (B.pow_size_dvd_offset b)] at hm
    have he : x.val % 2 ^ B.size b = x.val - B.offset b := by (clear * - μ x B b hx hm; omega)
    simp [hx, hd, he]
  · simp [hx, (B.inWindow_iff_div b x.val).not.mp hx]

/-- The extension of a window table is the table's extension at the low coordinates, times the
block's weight. -/
theorem evalMle_windowTable {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (b : Fin B.n)
    (t : CMlPolynomialEval R (B.size b)) (z : Vector R μ) :
    evalMle (B.windowTable hμ b t) z =
      B.selectorWeight hμ b z * evalMle t (B.lowPoint hμ b z) := by
  conv_lhs => rw [← B.cast_lowPoint_append_highPoint hμ b z]
  rw [windowTable, evalMle_cast, evalMle_placeSlice]
  rfl

/-- The stack is the constant pad plus, on each window, the block minus the pad. -/
theorem stackAt_decomposition (t : B.Tables R) {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (pad : R) :
    B.stackAt t μ pad = Vector.ofFn (fun x ↦ pad +
      ∑ b : Fin B.n, (B.windowTable hμ b (Vector.map (fun v ↦ v - pad) (t b)))[x]) := by
  apply Vector.ext
  intro x hx
  simp only [Vector.getElem_ofFn]
  by_cases hp : B.total ≤ x
  · rw [B.stackAt_getElem_of_total_le t pad hx hp]
    have hn : ∀ b : Fin B.n, ¬ B.InWindow b x := by
      intro b hb
      have := B.offset_add_pow_le_total b
      (clear * - hp hb this; omega)
    simp [B.windowTable_getElem, hn]
  · obtain ⟨b, hb⟩ := B.exists_inWindow (Nat.lt_of_not_ge hp)
    rw [B.stackAt_getElem_of_inWindow t (b := b) pad hx hb, Finset.sum_eq_single b]
    · rw [B.windowTable_getElem, dite_eq_left hb]
      simp
    · intro c _ hc
      rw [B.windowTable_getElem, dite_eq_right (fun hh ↦ hc (B.inWindow_unique hh hb))]
    · simp

/-- The stack at an arbitrary point: every block at the point's low coordinates, weighted by
its selector at the high ones, plus the pad times the weight no block covers. -/
theorem stack_eval_ambient (t : B.Tables R) {μ : ℕ} (hμ : B.total ≤ 2 ^ μ) (pad : R)
    (z : Vector R μ) :
    evalMle (B.stackAt t μ pad) z =
      (∑ b : Fin B.n, B.selectorWeight hμ b z * evalMle (t b) (B.lowPoint hμ b z)) +
        pad * (1 - ∑ b : Fin B.n, B.selectorWeight hμ b z) := by
  rw [B.stackAt_decomposition t hμ pad, evalMle_eq_sum]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hc : (∑ i : Fin (2 ^ μ), pad * (lagrangeBasis z)[i.val]) = pad := by
    simpa only [evalMle_eq_sum, Fin.getElem_fin, Vector.getElem_replicate] using
      evalMle_replicate pad z
  rw [hc]
  have ht (b : Fin B.n) :
      (∑ i : Fin (2 ^ μ), (B.windowTable hμ b (Vector.map (fun v ↦ v - pad) (t b)))[i.val] *
        (lagrangeBasis z)[i.val]) =
        B.selectorWeight hμ b z * (evalMle (t b) (B.lowPoint hμ b z) - pad) := by
    simpa only [evalMle_eq_sum, Fin.getElem_fin] using
      (B.evalMle_windowTable hμ b (Vector.map (fun v ↦ v - pad) (t b)) z).trans
        (congrArg (B.selectorWeight hμ b z * ·)
          (evalMle_map_sub_const (t b) pad (B.lowPoint hμ b z)))
  simp_rw [ht, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  ring

/-- When the blocks fill the stack, their weights sum to one at every point. -/
theorem sum_selectorWeight_of_total_eq {μ : ℕ} (h : B.total = 2 ^ μ) (z : Vector R μ) :
    (∑ b : Fin B.n, B.selectorWeight h.le b z) = 1 := by
  let t : B.Tables R := fun b ↦ Vector.replicate (2 ^ B.size b) 0
  have h0 := B.stack_eval_ambient t h.le 0 z
  have h1 := B.stack_eval_ambient t h.le 1 z
  rw [B.stackAt_eq_of_total_eq t h 1 0, h0] at h1
  have hc : (0 : R) = 1 * (1 - ∑ b : Fin B.n, B.selectorWeight h.le b z) :=
    add_left_cancel (by simpa only [zero_mul, add_zero] using h1)
  rw [one_mul] at hc
  exact (sub_eq_zero.mp hc.symm).symm

end Blocks

end
end LeanVM.Protocol
end BroadLvmCpAmbientStacking
