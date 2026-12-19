/-
  A lower bound for the cost of history-dependent stopping.
  The finite rows select the length tape, and columns the work tape.
  They are independent, while each decision may depend on BOTH.
  This is separate from the recursion.fast correctness certificate.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace R13Product
open Finset

/-- Oppositely signed displacements are the only negative terms. -/
theorem cross (d e L H lo hi : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (hB0 : -L ≤ d) (hB1 : d ≤ H) (hW0 : -lo ≤ e) (hW1 : e ≤ hi) :
    -(L*hi + H*lo) ≤ d*e := by
  rcases le_total 0 d with hd|hd
  · have e0 := mul_le_mul_of_nonneg_left hW0 hd
    have d1 := mul_le_mul_of_nonneg_right hB1 hl
    linarith only [e0, d1, mul_nonneg hL hh]
  · have e1 := mul_le_mul_of_nonneg_left hW1 (neg_nonneg.mpr hd)
    have d0 := mul_le_mul_of_nonneg_right hB0 hh
    linarith only [e1, d0, mul_nonneg hH hl]

/-- Relate the additive price to actual score via a pointwise correction. -/
theorem floor_point (s c p x y B M L H lo hi : ℝ)
    (hc : 0 ≤ c) (hp : (s + c*y)*p = c*x)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (hB0 : -L ≤ B-x) (hB1 : B-x ≤ H)
    (hW0 : -lo ≤ M-y) (hW1 : M-y ≤ hi) :
    (s+c*y)*(B+p*M) - c*x*y - c*(L*hi+H*lo) ≤ (s+c*M)*B := by
  have h := mul_le_mul_of_nonneg_left
    (cross (B-x) (M-y) L H lo hi hL hH hl hh hB0 hB1 hW0 hW1) hc
  calc
    _ ≤ (s+c*y)*(B+p*M) - c*x*y + c*((B-x)*(M-y)) := by linarith only [h]
    _ = _ := by
      rw [mul_add (s+c*y), ← mul_assoc (s+c*y) p M, hp]
      ring

/-- A total additive lower bound A can be used in place of the additive
    score for any particular decision rule. The four one-sided deviations
    are functions of just one tape each. No such restriction on B or M. -/
theorem tape_bound {n m : ℕ}
    (B M : Fin n → Fin m → ℝ)
    (L H : Fin n → ℝ) (lo hi : Fin m → ℝ) (s c p x y A : ℝ)
    (hc : 0 ≤ c) (hp : (s+c*y)*p = c*x) (hs : 0 ≤ s+c*y)
    (hL : ∀ i, 0 ≤ L i) (hH : ∀ i, 0 ≤ H i)
    (hl : ∀ j, 0 ≤ lo j) (hh : ∀ j, 0 ≤ hi j)
    (hB : ∀ i j, -L i ≤ B i j-x ∧ B i j-x ≤ H i)
    (hW : ∀ i j, -lo j ≤ M i j-y ∧ M i j-y ≤ hi j)
    (hA : A ≤ ∑ i, ∑ j, (B i j + p*M i j)) :
    (s+c*y)*A - (n : ℝ)*m*(c*x*y) -
       c*((∑ i, L i)*(∑ j, hi j)+(∑ i, H i)*(∑ j, lo j))
      ≤ ∑ i, ∑ j, (s+c*M i j)*B i j := by
  let f (i : Fin n) (j : Fin m) := B i j + p*M i j
  have h :
      (∑ i, ∑ j, ((s+c*y)*f i j - c*x*y - c*(L i*hi j + H i*lo j)))
        ≤ ∑ i, ∑ j, (s+c*M i j)*B i j := by
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      floor_point s c p x y (B i j) (M i j) (L i) (H i) (lo j) (hi j)
        hc hp (hL i) (hH i) (hl j) (hh j)
        (hB i j).1 (hB i j).2 (hW i j).1 (hW i j).2
  have hcost : (s+c*y)*A ≤ (s+c*y)*(∑ i, ∑ j, f i j) :=
    mul_le_mul_of_nonneg_left hA hs
  refine le_trans ?_ h
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hcost]

/-- Second moment bound on a one-sided expectation. A positive upper
    bound r on the quadratic mean suffices. No bound on the support. -/
theorem positive_part {n : ℕ} (d : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (hq : (∑ i, (d i)^2) ≤ n*r^2) :
    2*(∑ i, max (d i) 0) ≤ (∑ i, d i) + n*r := by
  have h : ∀ z : ℝ, 4*r*max z 0 ≤ z^2 + 2*r*z + r^2 := by
    intro z
    rcases le_total 0 z with hp|hn
    · rw [max_eq_left hp]
      nlinarith only [sq_nonneg (z-r)]
    · rw [max_eq_right hn]
      nlinarith only [sq_nonneg (z+r)]
  have q := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => h (d i))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at q
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [q,hq]

#print axioms cross
#print axioms floor_point
#print axioms tape_bound
#print axioms positive_part
end R13Product
