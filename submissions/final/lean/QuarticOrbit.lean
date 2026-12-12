import TerminalClaimCombiner
import Lvm6AffFold
import LvmFieldE2Correct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Four quadratic equations along the GF(2^32) Frobenius orbit of a challenge. -/
namespace QuarticOrbit
open Finset Polynomial LeanVM.Parameters

noncomputable def sigma : E2 →+* E2 := iterateFrobenius E2 2 32

theorem fourth (x : E2) : sigma (sigma (sigma (sigma x))) = x := by
  change (((x ^ (2 ^ 32 : ℕ)) ^ (2 ^ 32 : ℕ)) ^ (2 ^ 32 : ℕ)) ^ (2 ^ 32 : ℕ) = x
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  change x ^ (2 ^ 128 : ℕ) = x
  rw [← card_E2]
  exact FiniteField.pow_card x

def twist (x : E2) : E2 := x ^ (2 ^ 32 : ℕ) + x ^ 2

private noncomputable def quad (a b : E2) : E2[X] := X^2 + C b*X + C a

private theorem quad_deg (a b : E2) : (quad a b).natDegree = 2 := by
  dsimp [quad]
  compute_degree!

private theorem conjugate_step {x a b : E2} (h : sigma x = (quad a b).eval x) :
    sigma (sigma x) = (quad (sigma a) (sigma b)).eval (sigma x) := by
  simpa only [quad, eval_add, eval_pow, eval_X, eval_mul, eval_C, map_add, map_pow, map_mul]
    using congrArg sigma h

private theorem root_count (a b : E2) :
    #{x : E2 | sigma x = (quad a b).eval x} ≤ 16 := by
  classical
  let f := quad a b
  let g := quad (sigma a) (sigma b)
  let h := quad (sigma (sigma a)) (sigma (sigma b))
  let k := quad (sigma (sigma (sigma a))) (sigma (sigma (sigma b)))
  let orbit := k.comp (h.comp (g.comp f))
  let poly := orbit - X
  have hd : orbit.natDegree = 16 := by
    simp only [orbit, k, h, g, f, natDegree_comp, quad_deg]
  have hs : poly.natDegree = 16 := by
    rw [show poly = orbit - X from rfl, natDegree_sub_eq_left_of_natDegree_lt (by simp [hd]), hd]
  have hp : poly ≠ 0 := by intro e; simp [e] at hs
  calc
    _ ≤ poly.roots.toFinset.card := by
      apply card_le_card
      intro x hx
      have h1 := (mem_filter.mp hx).2
      have h2 := conjugate_step h1
      have h3 := conjugate_step h2
      have h4 := conjugate_step h3
      rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
      simp only [poly, orbit, eval_sub, eval_comp, eval_X]
      change k.eval (h.eval (g.eval (f.eval x))) - x = 0
      apply sub_eq_zero.mpr
      exact (congrArg (fun y ↦ k.eval (h.eval (g.eval y))) h1.symm).trans
        ((congrArg (fun y ↦ k.eval (h.eval y)) h2.symm).trans
          ((congrArg (fun y ↦ k.eval y) h3.symm).trans (h4.symm.trans (fourth x))))
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := card_roots' _
    _ = 16 := hs

/-- Every nonzero defect triple has at most sixteen bad challenges out of 2^128. -/
theorem sixteen_bad (a b c : E2) (falseClaim : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    #{x : E2 | a + b*x + c*twist x = 0} ≤ 16 := by
  classical
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      simp [falseClaim.resolve_right (by simp)]
    · have hsub : (univ.filter fun x : E2 ↦ a + b*x + 0*twist x = 0) ⊆ {-a / b} := by
        intro x hx
        have he := (mem_filter.mp hx).2
        simp only [zero_mul, add_zero] at he
        rw [mem_singleton, eq_div_iff hb]
        linear_combination he
      exact (card_le_card hsub).trans (by simp)
  · let d := -a/c
    let e := -b/c
    refine (card_le_card ?_).trans (root_count d e)
    intro x hx
    have hh := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simp only [quad, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    change a + b*x + c*(sigma x + x^2) = 0 at hh
    have two : (2:E2) = 0 := CharP.cast_eq_zero E2 2
    dsimp [d,e]
    field_simp
    linear_combination hh - c*x^2*two

end QuarticOrbit
