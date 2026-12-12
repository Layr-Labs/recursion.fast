-- New for H6 (shape B): the algebra of the deferred wiring check over `Q2` and the matrix values handed to the
-- three-claim check: `Q2`'s matrix extensions are `facQ2 t_x t_y` times `Q`'s (`matMleES_Q2`), and the wiring's
-- summand at the end point is `wGE γ vs` times the two copies' `z̃` combined by the copy bit (`wireCheckQ2`).
import Lvm6PhBTyWire

/-!
# The deferred wiring check over `Q2`

* `eqAtF_copyXY`: an entry's weight on the 43-variable point `r_x ‖ t_x ‖ r_y ‖ t_y` at copy `b`;
* **`matMleES_Q2`**: `matMleES (entsQ2 (entsE Q lay)) 21 o (r_x ‖ t_x ‖ r_y ‖ t_y) = facQ2 t_x t_y · matMleE Q lay o
  (r_x ‖ r_y)`;
* **`mleYE_Q2`**: `z̃₂(r_y ‖ t_y) = eq([t_y], 0)·z̃₀(r_y) + eq([t_y], 1)·z̃₁(r_y)`;
* **`wireCheckQ2`**: with true matrix values, the wiring summand at `(r_x ‖ t_x, r_y ‖ t_y)` is
  `wGE γ vs · (eq([t_y], 0)·z̃₀(r_y) + eq([t_y], 1)·z̃₁(r_y))`.
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters
open Lvm6.Ty (mleYE wGE matMleE entsE entsE_fit)
open Lvm6.Q2 (entsQ2 copyB facQ2 copies_sum eqAtF_split2)
open Finset

/-- An entry's weight at copy `b` on `r_x ‖ t_x ‖ r_y ‖ t_y`. -/
theorem eqAtF_copyXY (rx ry : List E2) (tx ty : E2) (hrx : rx.length = xVars) (hry : ry.length = yVars)
    {x y : ℕ} (hx : x < 2 ^ xVars) (hy : y < 2 ^ yVars) (b : ℕ) (hb : b < 2) :
    eqAtF (rx ++ [tx] ++ (ry ++ [ty])) (x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b)) =
      eqAtF (rx ++ ry) (x + 2 ^ xVars * y) * (eqAtF [tx] b * eqAtF [ty] b) := by
  have hx' : x < 2 ^ rx.length := by rw [hrx]; exact hx
  have e1 : x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b) =
      x + 2 ^ rx.length * (b + 2 ^ [tx].length * (y + 2 ^ ry.length * b)) := by
    rw [hrx, hry, xVars2, pow_succ]; simp only [List.length_singleton]; ring
  rw [e1, List.append_assoc, eqAtF_split2 _ _ hx', eqAtF_split2 [tx] _ (by simpa using hb),
    eqAtF_split2 ry _ (by rw [hry]; exact hy), ← hrx, eqAtF_split2 _ _ hx']
  ring

/-- **`Q2`'s matrix extensions are the copy factor times `Q`'s.** -/
theorem matMleES_Q2 (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (o : ℕ) (rx ry : List E2) (tx ty : E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars) :
    matMleES (entsQ2 (entsE Q lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])) =
      facQ2 tx ty * matMleE Q lay o (rx ++ ry) := by
  have hfit := entsE_fit Q lay hlay
  unfold matMleES matMleE entsQ2
  rw [List.filter_append, List.map_append, List.sum_append, ← copies_sum, add_mul, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf := hfit e (List.mem_filter.mp he).1
    have h := eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 0 (by norm_num)
    simp only [mul_zero, add_zero] at h
    rw [h, cE]; ring
  · rw [List.filter_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf := hfit e (List.mem_filter.mp he).1
    have h := eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 1 (by norm_num)
    simp only [mul_one] at h
    simp only [Function.comp_apply, copyB, cE]
    rw [h]; ring

/-- **The doubled `z̃` at the copy bit.** -/
theorem mleYE_Q2 (zz : ℕ → ℕ → FK) (ry : List E2) (ty : E2) (hry : ry.length = yVars) :
    mleYE (ry ++ [ty]) (Ty.zwE (z2 zz)) =
      eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1)) := by
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  unfold mleYE
  rw [List.length_append, List.length_singleton, hry, pow_succ, mul_two, Finset.sum_range_add,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy ↦ ?_) (Finset.sum_congr rfl fun y hy ↦ ?_)
  · have hy' := Finset.mem_range.mp hy
    have h := eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 0
    rw [mul_zero, add_zero] at h
    rw [h]
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hy', Nat.mod_eq_of_lt hy']
    ring
  · have hy' := Finset.mem_range.mp hy
    have h := eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 1
    rw [mul_one, hry] at h
    rw [add_comm (2 ^ yVars) y, h]
    simp only [Ty.zwE, z2]
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hy', zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hy']
    ring

/-- **The deferred wiring check's algebra**: with true matrix values at `(r_x ‖ t_x, r_y ‖ t_y)`, the summand is
`wGE γ vs` times the copies' `z̃` combined by the copy bit. -/
theorem wireCheckQ2 (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zz : ℕ → ℕ → FK) (γ : E2) (rx ry vs : List E2)
    (tx ty : E2) (hry : ry.length = yVars)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (entsE Q lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty]))) :
    wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 zz)) γ (rx ++ [tx]) (ry ++ [ty]) =
      wGE γ vs * (eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1))) := by
  rw [wireGES, wireMES_vs _ _ (fun e he ↦ (entsQ2_fit Q lay hlay e he).1) γ _ _ vs hV, mleYE_Q2 zz ry ty hry]

end Lvm6.PhB
