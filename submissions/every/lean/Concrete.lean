import Adjoint
import TileProjection
set_option autoImplicit false
namespace R13
open Packing
variable {E : Type} (o : Ops E)

theorem snoc (l : List Nat) (n : Nat) (f : Nat → E) :
    total o (l ++ [n]) f = o.add (total o l f) (f n) := by
  induction l with
  | nil => change o.add (f n) o.zero = o.add o.zero (f n); rw [o.add_zero, o.zero_add]
  | cons a l ih =>
    change o.add (f a) (total o (l++[n]) f) = o.add (o.add (f a) (total o l f)) (f n)
    rw [ih]
    have h := o.swap (f a) o.zero (total o l f) (f n)
    rw [o.add_zero, o.zero_add] at h
    exact h

theorem single (n k : Nat) (f : Nat → E) :
    total o (List.range n) (fun j => if k = j then f j else o.zero) =
    if k < n then f k else o.zero := by
  induction n with
  | zero => rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
  | succ n ih =>
    rw [List.range_succ, snoc, ih]
    by_cases h : k = n
    · subst k
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _), o.zero_add]
    · rw [ite_eq_right h, o.add_zero]
      by_cases lt : k < n
      · rw [ite_eq_left lt, ite_eq_left (by omega)]
      · rw [ite_eq_right lt, ite_eq_right (by omega)]

theorem gather (n : Nat) (m : Nat → Option Nat) (f : Nat → E)
    (hm : ∀ i j, m i = some j → j < n) (i : Nat) :
    total o (List.range n) (fun j => if m i = some j then f j else o.zero) =
    project o.zero m f i := by
  cases h : m i with
  | none => simp only [project, h, reduceCtorEq, ite_false, total_zero]
  | some k => simp only [project, h, Option.some.injEq, single, ite_eq_left (hm i k h)]

-- This theorem is over the actual 14 tiles, including arbitrary values in physical gaps.
-- n may be the full padded size or just the live prefix.
theorem actual (n : Nat) (hn : 28 * 2 ^ 17 ≤ n) (w b p : Nat → E) :
    dot o (List.range n) (fun j => o.add (b j) (project o.zero backward w j)) p =
    o.add (dot o (List.range n) b p)
      (dot o (List.range (2^24)) w (project o.zero forward p)) := by
  let f := fun (i j : Nat) => if forward i = some j then o.mul (w i) (p j) else o.zero
  have hx : ∀ i, total o (List.range n) (f i) = o.mul (w i) (project o.zero forward p i) := by
    intro i
    have h := gather o n forward (fun j => o.mul (w i) (p j))
      (fun a b h => Nat.lt_of_lt_of_le (range_forward a b h).2 hn) i
    change total o (List.range n) (f i) = _ at h
    rw [h]
    cases hi : forward i <;> simp only [project, hi, o.mul_zero]
  have hy : ∀ j, total o (List.range (2^24)) (fun i => f i j) =
      o.mul (project o.zero backward w j) (p j) := by
    intro j
    have h := gather o (2^24) backward (fun i => o.mul (w i) (p j))
      (fun b a h => (range_forward a b ((inverse a b).mpr h)).1) j
    have he : (fun i => f i j) =
        (fun i => if backward j = some i then o.mul (w i) (p j) else o.zero) := by
      funext i
      simp only [f, inverse]
    rw [he, h]
    cases hj : backward j <;> simp only [project, hj, o.zero_mul]
  have h := commute o (List.range (2^24)) (List.range n) f
  rw [funext hx, funext hy] at h
  unfold dot
  simp only [o.add_mul, total_add, h]

end R13
#print axioms R13.actual
