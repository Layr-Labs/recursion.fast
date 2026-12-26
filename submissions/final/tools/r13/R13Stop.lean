/-
  A finite-horizon stopping rule for independent draws with a fixed additive
  cost. This auxiliary calculation is separate from the challenge certificate.
  It does not assume any particular hardware throughput or prove optimality
  for the product of time and length.
-/
import Std

namespace R13Stop

abbrev Histogram := List (Nat × Nat)

/-- The two coordinates are the size and its multiplicity. -/
def sum (f : Nat → Nat) : Histogram → Nat
  | [] => 0
  | (x, m) :: xs => m * f x + sum f xs

def mass (d : Histogram) := sum (fun _ => 1) d

def gain (d : Histogram) (scale b : Nat) :=
  scale * sum (fun x => b - x) d

theorem gain_mono {b c : Nat} (h : b ≤ c) (d : Histogram) (scale : Nat) :
    gain d scale b ≤ gain d scale c := by
  unfold gain
  apply Nat.mul_le_mul_left
  induction d with
  | nil => exact Nat.le_refl 0
  | cons p d ih =>
    rcases p with ⟨x, m⟩
    simp only [sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) ih

/-- A single active parent contributes a sibling label. A double contributes none. -/
theorem label_count (parents children single both : Nat)
    (hp : parents = single + both) (hc : children = single + 2 * both) :
    children - parents = both ∧ 2 * parents - children = single := by
  omega

/-- Maximum expected net saving versus stopping now, in units of
    1 / (scale * mass ^ n). The cost parameter is per draw times scale * mass.
    The subtraction in Nat includes the option to stop for zero saving.
    The next best size is min b x, including under a repeated query. -/
def saving (d : Histogram) (scale cost : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, b =>
    gain d scale b * (mass d)^n +
      sum (fun x => saving d scale cost n (min b x)) d -
      cost * (mass d)^n

theorem sum_zero (d : Histogram) : sum (fun _ => 0) d = 0 := by
  induction d with
  | nil => rfl
  | cons p d ih => rcases p with ⟨x, m⟩; simp [sum, ih]

theorem below (d : Histogram) (scale cost n b : Nat) (h : gain d scale b ≤ cost) :
    saving d scale cost n b = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have e : (fun x => saving d scale cost n (min b x)) = fun _ => 0 :=
      funext fun x => ih _ (Nat.le_trans (gain_mono (Nat.min_le_left b x) _ _) h)
    rw [saving, e, sum_zero, Nat.add_zero]
    exact Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right _ h)

/-- With at least one draw left, the one-draw comparison is decisive for
    every remaining horizon. For the example in opening_law.py take scale =
    cutoff * 10^6 and cost = price * 2^64 * mass d. -/
theorem stop_iff (d : Histogram) (scale cost n b : Nat) (hd : 0 < mass d) :
    saving d scale cost (n + 1) b = 0 ↔ gain d scale b ≤ cost := by
  refine ⟨?_, below d scale cost (n+1) b⟩
  intro h
  apply Nat.le_of_not_lt
  intro gt
  have strict := Nat.mul_lt_mul_of_pos_right gt (Nat.pow_pos (n := n) hd)
  rw [saving] at h
  omega

#print axioms stop_iff
#print axioms label_count

end R13Stop
