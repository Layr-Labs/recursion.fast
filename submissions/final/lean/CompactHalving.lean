import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Equiv

/- Algebra of the five rounds of terminal/fast11/batch.rs. Instantiate σ k with
   k iterations of Frobenius. In characteristic two subtraction is XOR. -/
namespace Packed674.Halving
open Finset
variable {F : Type*} [Field F] {h : ℕ}

def claim (σ : Fin h → F ≃+* F) (t : Fin h → F) : F :=
  ∑ k, σ k (t k)

/-- Weights and target maintained by the reader. Each step consumes one
    right-half message and the challenge drawn after that message. -/
structure State (F : Type*) where
  weights : Fin 32 → F
  target : F

variable (σ : ℕ → F ≃+* F) (t : Fin 32 → F)

def initial (c : F) : State F := ⟨fun _ => 1, c⟩

def update (h : ℕ) (s : State F) (m r : F) : State F :=
  ⟨fun j => if j.val % (2*h) < h then s.weights j
    else s.weights j * (σ (j.val % h)).symm r,
   s.target - σ h m + r*m⟩

def value (n : ℕ) (s : State F) : F :=
  ∑ j : Fin 32, σ (j.val % n) (s.weights j * t j)

def half (h : ℕ) (s : State F) (left : Bool) : F :=
  ∑ j : Fin 32, if decide (j.val % (2*h) < h) = left
    then σ (j.val % h) (s.weights j * t j) else 0

theorem before (add : ∀ a b x, σ (a+b) x = σ a (σ b x))
    (h : ℕ) (pos : 0 < h) (s : State F) :
    value σ t (2*h) s = half σ t h s true + σ h (half σ t h s false) := by
  unfold half value
  rw [map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have lt := Nat.mod_lt j.val (show 0 < 2*h by omega)
  have rem := Nat.mod_mod_of_dvd j.val (show h ∣ 2*h from dvd_mul_left _ _)
  by_cases b : j.val % (2*h) < h
  · rw [Nat.mod_eq_of_lt b] at rem
    simp [b,← rem]
  · have eq : j.val % (2*h) = h + j.val % h := by
      conv => rhs; rw [← rem]
      have hd : j.val % (2*h) / h = 1 := by
        apply Nat.le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr lt)
        · exact (Nat.le_div_iff_mul_le pos).mpr (by omega)
      have := Nat.div_add_mod (j.val % (2*h)) h
      rw [hd,mul_one] at this
      exact this.symm
    simp [b]
    rw [eq,add,add]

theorem after (h : ℕ) (s : State F) (m r : F) :
    value σ t h (update σ h s m r) = half σ t h s true + r * half σ t h s false := by
  unfold value half
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases b : j.val % (2*h) < h
  · simp [update,b]
  · simp [update,b]
    ac_rfl

/-- A false state can become true for at most one draw at this step.
    This applies to arbitrary incoming weights, including earlier folds. -/
theorem unique_draw (add : ∀ a b x, σ (a+b) x = σ a (σ b x))
    (h : ℕ) (pos : 0 < h) (s : State F) (m r u : F)
    (bad : value σ t (2*h) s ≠ s.target)
    (hr : value σ t h (update σ h s m r) = (update σ h s m r).target)
    (hu : value σ t h (update σ h s m u) = (update σ h s m u).target) : r = u := by
  by_contra ne
  rw [after] at hr hu
  simp only [update] at hr hu
  have eq := congrArg₂ (· - ·) hr hu
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← sub_mul,← sub_mul] at eq
  have hm := mul_left_cancel₀ (sub_ne_zero.mpr ne) eq
  rw [hm] at hr
  exact bad (by rw [before σ t add h pos,hm,add_right_cancel hr,sub_add_cancel])

theorem start (c : F) : value σ t 32 (initial c) = claim (fun j => σ j.val) t := by
  apply sum_congr rfl
  intro j _
  simp [initial,Nat.mod_eq_of_lt j.isLt]

theorem finish (zero : ∀ x, σ 0 x = x) (s : State F) (scale : F) :
    (∑ j, (scale * s.weights j) * t j) = scale * value σ t 1 s := by
  simp only [value,Nat.mod_one,zero,mul_sum,mul_assoc]

end Packed674.Halving
