/-
  Two optimizer lemmas. The first keeps the within-tree mixed moment.
  The second applies to multiplication of two positive means as in the
  independent, uncapped, first-hit comparator. This is auxiliary analysis.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace R13Threshold

theorem endpoint (l x u d : ℝ) (h : l ≤ x) (hu : x ≤ u) :
    min (l*d) (u*d) ≤ x*d := by
  rcases le_total 0 d with hp|hn
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h hp)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hu hn)

/-- The choice of a reference does not affect the validity of pruning.
    Strictly better at every corner implies strictly better at every
    feasible point. No independence of the three moments in one row. -/
theorem discard (a0 a a1 b0 b b1 c B M J R N K : ℝ)
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hb0 : b0 ≤ b) (hb1 : b ≤ b1)
    (h : 0 < min (a0*(B-R)) (a1*(B-R)) +
             min (b0*(M-N)) (b1*(M-N)) + c*(J-K)) :
    a*R + b*N + c*K < a*B + b*M + c*J := by
  linarith only [h, endpoint a0 a a1 (B-R) ha0 ha1, endpoint b0 b b1 (M-N) hb0 hb1]

/-- The coefficient used by the capped optimizer follows from the
    first moments and a within-tree mixed moment J. K is the mixed moment
    of the other trees. B,M are the focused tree, X,Y all others. -/
theorem split (s c B M J X Y K : ℝ) :
    s*(B+X) + c*(J+K+B*Y+X*M) =
    s*X+c*K + (s+c*Y)*B + c*X*M + c*J := by ring

/-- A positive product minimizer is optimal for the corresponding
    additive price. The statement compares two arbitrary policies. -/
theorem supporting (B B' T T' : ℝ)
    (hb : 0 ≤ B) (hb' : 0 ≤ B') (ht : 0 ≤ T) (ht' : 0 ≤ T')
    (h : B*T ≤ B'*T') :
    2*(B*T) ≤ B'*T + B*T' := by
  have hx := mul_le_mul_of_nonneg_right h (mul_nonneg hb ht)
  have hy : 0 ≤ B'*T + B*T' := add_nonneg (mul_nonneg hb' ht) (mul_nonneg hb ht')
  by_contra hh
  have hk := mul_self_lt_mul_self hy (lt_of_not_ge hh)
  nlinarith only [hk, hx, sq_nonneg (B'*T-B*T')]

theorem price (s c B B' M M' p : ℝ)
    (hb : 0 ≤ B) (hb' : 0 ≤ B')
    (ht : 0 < s+c*M) (ht' : 0 ≤ s+c*M')
    (h : B*(s+c*M) ≤ B'*(s+c*M'))
    (hp : (s+c*M)*p = c*B) :
    B+p*M ≤ B'+p*M' := by
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add (s+c*M) B, mul_add (s+c*M) B', ← mul_assoc (s+c*M) p M,
      ← mul_assoc (s+c*M) p M', hp]
  linarith only [supporting B B' (s+c*M) (s+c*M') hb hb' ht.le ht' h]

#print axioms endpoint
#print axioms discard
#print axioms split
#print axioms supporting
#print axioms price
end R13Threshold
