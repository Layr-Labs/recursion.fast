import LvmMlBasic
import Mathlib.Algebra.BigOperators.Fin
section BroadLvmCpMultilinear
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R : Type*} [CommRing R]
theorem lagrangeBasis_getElem_nat {n : ℕ} (w : Vector R n) {a : ℕ} (ha : a < 2 ^ n) :
    (lagrangeBasis w)[a] = ∏ b : Fin n, if a.testBit b then w[b] else 1 - w[b] := by
  have h := lagrangeBasis_getElem (w := w) ⟨a, ha⟩
  simp only [Fin.getElem_fin, BitVec.getLsb_eq_getElem, BitVec.getElem_ofFin] at h
  exact h
theorem evalMle_eq_sum {n : ℕ} (t : CMlPolynomialEval R n) (x : Vector R n) :
    evalMle t x = ∑ i : Fin (2 ^ n), t[i] * (lagrangeBasis x)[i] := by
  rw [eval_mle_eq_eval, CMlPolynomialEval.eval, Vector.dotProduct_eq_root_dotProduct]
  simp [dotProduct, Vector.get_eq_getElem]
theorem eval₂Mle_cast {S : Type*} [CommRing S] (φ : R →+* S) {n n' : ℕ} (h : n = n')
    (t : CMlPolynomialEval R n) (x : Vector S n) :
    eval₂Mle (Vector.cast (congrArg (2 ^ ·) h) t) φ (Vector.cast h x) = eval₂Mle t φ x := by
  subst h
  simp
def cubeIndex {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) : Fin (2 ^ (k + m)) :=
  ⟨i.val + 2 ^ k * j.val, by
    rw [pow_add]
    calc i.val + 2 ^ k * j.val < 2 ^ k + 2 ^ k * j.val := Nat.add_lt_add_right i.isLt _
      _ = 2 ^ k * (j.val + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_left _ j.isLt⟩
@[simp] theorem cubeIndex_val {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (cubeIndex i j).val = i.val + 2 ^ k * j.val := rfl
theorem testBit_cubeIndex {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) (a : ℕ) :
    (cubeIndex i j).val.testBit a = if a < k then i.val.testBit a else j.val.testBit (a - k) := by
  rw [cubeIndex_val, add_comm]
  exact Nat.testBit_two_pow_mul_add j.val i.isLt a
def cubeSplit (k m : ℕ) : Fin (2 ^ k) × Fin (2 ^ m) ≃ Fin (2 ^ (k + m)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by rw [pow_add, mul_comm])))
@[simp] theorem cubeSplit_apply {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    cubeSplit k m (i, j) = cubeIndex i j := by
  ext
  simp [cubeSplit, cubeIndex]
theorem sum_cube_split {M : Type*} [AddCommMonoid M] {k m : ℕ} (f : Fin (2 ^ (k + m)) → M) :
    ∑ x, f x = ∑ j : Fin (2 ^ m), ∑ i : Fin (2 ^ k), f (cubeIndex i j) := by
  rw [← (cubeSplit k m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp
def lowVec {k m : ℕ} (w : Vector R (k + m)) : Vector R k :=
  Vector.ofFn fun a ↦ w[a.val]'(by omega)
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
def boolVec {m : ℕ} (j : Fin (2 ^ m)) : Vector R m :=
  Vector.ofFn fun b ↦ if j.val.testBit b then 1 else 0
def boolIndex [DecidableEq R] : {m : ℕ} → Vector R m → Fin (2 ^ m)
  | 0, _ => 0
  | m + 1, p => ⟨(if p[0] = 1 then 1 else 0) + 2 * (boolIndex p.tail).val, by
      have := (boolIndex p.tail).isLt
      simp only [Nat.add_sub_cancel] at this
      rw [pow_succ]
      split <;> omega⟩
theorem boolVec_tail {m : ℕ} (j : Fin (2 ^ (m + 1))) :
    (boolVec j : Vector R (m + 1)).tail =
      boolVec (⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩ :
        Fin (2 ^ m)) := by
  apply Vector.ext
  intro i hi
  simp only [boolVec, Vector.getElem_tail, Vector.getElem_ofFn, Nat.testBit_add_one]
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
theorem boolVec_cast {m m' : ℕ} (h : m = m') (j : Fin (2 ^ m)) :
    Vector.cast h (boolVec j : Vector R m) = boolVec (Fin.cast (congrArg (2 ^ ·) h) j) := by
  subst h
  rfl
theorem boolVec_append {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (boolVec i : Vector R k) ++ (boolVec j : Vector R m) = boolVec (cubeIndex i j) := by
  apply Vector.ext
  intro a ha
  simp only [boolVec, Vector.getElem_append, Vector.getElem_ofFn, testBit_cubeIndex]
  split <;> rfl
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
def slice {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m)) :
    CMlPolynomialEval R k :=
  Vector.ofFn fun i ↦ t[cubeIndex i j]
omit [CommRing R] in
theorem slice_getElem {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m))
    (i : Fin (2 ^ k)) : (slice t j)[i] = t[cubeIndex i j] := by
  simp [slice]
theorem slice_map {S : Type*} [CommRing S] (φ : R →+* S) {k m : ℕ}
    (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m)) :
    CMlPolynomialEval.map φ (slice t j) = slice (CMlPolynomialEval.map φ t) j := by
  apply Vector.ext
  intro i hi
  simp [slice, CMlPolynomialEval.map]
theorem evalMle_split {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k)
    (s : Vector R m) :
    evalMle t (z ++ s) = ∑ j : Fin (2 ^ m), (lagrangeBasis s)[j] * evalMle (slice t j) z := by
  rw [evalMle_eq_sum, sum_cube_split]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalMle_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangeBasis_cubeIndex, lowVec_append, highVec_append, slice_getElem]
  ring
theorem evalMle_append_boolVec {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k)
    (j : Fin (2 ^ m)) :
    evalMle t (z ++ (boolVec j : Vector R m)) = evalMle (slice t j) z := by
  rw [evalMle_split]
  simp only [Fin.getElem_fin, lagrangeBasis_boolVec, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
end
end LeanVM.Protocol
end BroadLvmCpMultilinear
section BroadLvmCpAmbientStacking
section
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R : Type*} [CommRing R]
structure Blocks where
  n : ℕ
  size : Fin n → ℕ
  descending : Antitone size
namespace Blocks
variable (B : Blocks)
end Blocks
end
end LeanVM.Protocol
end
namespace LeanVM.Protocol
open CompPoly CMlPolynomialEval
section
variable {R : Type*} [CommRing R]
namespace Blocks
variable (B : Blocks)
end Blocks
end
end LeanVM.Protocol
end BroadLvmCpAmbientStacking
