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
section
section
universe u
namespace Vector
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
theorem zipWith_cons {α β γ} {n : ℕ} (f : α → β → γ)
    (a : α) (b : Vector α n) (c : β) (d : Vector β n) :
  zipWith f (cons a b) (cons c d) = cons (f a c) (zipWith f b d) := by
  apply Vector.toList_inj.mp
  conv_lhs => simp only [toList_zipWith]
  simp_rw [cons_toList_eq_List_cons]
  rw [List.zipWith_cons_cons]
  conv_rhs => rw [toList_zipWith]
variable {R : Type*} {n : ℕ}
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
    simp [dotProduct];
    simp [_root_.dotProduct];
    convert dotProduct_cons hd tl hd' tl' using 1;
    ·
      simp [dotProduct, Vector.cons];
      simp +decide [ Vector.foldl, Vector.zipWith ];
    · simp +decide [ Fin.sum_univ_succ, ih ];
      rfl
end Vector
namespace Vector
end Vector
end
end
section
namespace CompPoly
@[reducible]
def CMlPolynomialEval (R : Type*) (n : ℕ) := Vector R (2 ^ n)
variable {R : Type*} {n : ℕ}
namespace CMlPolynomial
section CMlPolynomialInstances
end CMlPolynomialInstances
section CMlPolynomialMonomialBasisAndEvaluations
variable [CommSemiring R]
variable {S : Type*} [CommSemiring S]
end CMlPolynomialMonomialBasisAndEvaluations
end CMlPolynomial
namespace CMlPolynomialEval
section CMlPolynomialEvalInstances
end CMlPolynomialEvalInstances
section CMlPolynomialLagrangeBasisAndEvaluations
variable [CommRing R]
variable {S : Type*} [CommRing S]
def lagrangeBasis (w : Vector R n) : Vector R (2 ^ n) :=
  Vector.ofFn (fun i => ∏ j : Fin n, if (BitVec.ofFin i).getLsb j then w[j] else 1 - w[j])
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
def map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (p : CMlPolynomialEval R n) : CMlPolynomialEval S n :=
  Vector.map (fun a => f a) p
@[inline, specialize]
def evalMleStep {n : ℕ}
    (values : Vector R (2 ^ (n + 1))) (x0 : R) : Vector R (2 ^ n) :=
  Vector.ofFn fun j : Fin (2 ^ n) ↦
    (1 - x0) * values.get ⟨2 * j.val, by omega⟩ +
      x0 * values.get ⟨2 * j.val + 1, by omega⟩
@[inline, specialize]
def evalMleValues :
    {n : ℕ} → Vector R (2 ^ n) → Vector R n → R
  | 0, values, _ => values.get ⟨0, by norm_num⟩
  | n + 1, values, x =>
      evalMleValues (evalMleStep values x.head) x.tail
@[inline, specialize]
def evalMle (p : CMlPolynomialEval R n) (x : Vector R n) : R :=
  evalMleValues p x
@[inline, specialize]
def eval₂Mle (p : CMlPolynomialEval R n) (f : R →+* S) (x : Vector S n) : S :=
  evalMle (map f p) x
def eval (p : CMlPolynomialEval R n) (x : Vector R n) : R :=
  Vector.dotProduct p (lagrangeBasis x)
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
variable {R : Type*} [AddCommGroup R]
end CMlPolynomial
end CompPoly
section Tests
end Tests
