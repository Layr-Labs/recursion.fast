import TerminalClaimCombiner
import Lvm6AffFold
import LvmFieldE2Correct
import Mathlib.FieldTheory.Finite.Basic

namespace Semilinear33
open Finset LeanVM.Parameters
noncomputable def twist : E2 →+* E2 := iterateFrobenius E2 2 33
private abbrev d : ℕ := 2^33-1
private abbrev j : ℕ := 317596875835130919245009745406435646941

private theorem undo (v : E2) (hv : v ≠ 0) : (v ^ d) ^ j = v := by
  have hm : d * j = (2^128-1) * 8017272286 + 1 := by decide
  have hq : v ^ (2^128-1 : ℕ) = 1 := by
    rw [← card_E2]
    exact FiniteField.pow_card_sub_one_eq_one v hv
  rw [← pow_mul, hm, pow_succ, pow_mul, hq, one_pow, one_mul]

private theorem isolate (b c v t : E2) (hc : c ≠ 0) (hv : v ≠ 0)
    (h : b*v+c*(t*v)=0) : t = -b/c := by
  have prod : (b+c*t)*v=0 := by linear_combination h
  have hh := (mul_eq_zero.mp prod).resolve_right hv
  rw [eq_div_iff hc]
  linear_combination hh

/-- At most two seeds mask any nonzero triple of scalar defects. -/
theorem two_bad (a b c : E2) (falseClaim : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    #{x : E2 | a + b*x + c*twist x = 0} ≤ 2 := by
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
  · by_cases hx : ∃ r : E2, a + b*r + c*twist r = 0
    · obtain ⟨r, hr⟩ := hx
      have sub : (univ.filter fun x : E2 ↦ a+b*x+c*twist x = 0) ⊆ {r, r+(-b/c)^j} := by
        intro x h
        have he := (mem_filter.mp h).2
        by_cases eq : x = r
        · simp [eq]
        · have hn := sub_ne_zero.mpr eq
          have hd : b*(x-r)+c*twist (x-r)=0 := by
            rw [map_sub]
            linear_combination he - hr
          change b*(x-r)+c*((x-r)^(2^33 : ℕ))=0 at hd
          have hp : 2^33 = d+1 := by decide
          rw [hp, pow_succ] at hd
          have hval : (x-r)^d = -b/c := isolate b c (x-r) _ hc hn hd
          have recover := congrArg (fun w : E2 ↦ w^j) hval
          change ((x-r)^d)^j = (-b/c)^j at recover
          rw [undo _ hn] at recover
          simp only [mem_insert, mem_singleton]
          right
          exact (sub_eq_iff_eq_add.mp recover).trans (add_comm _ _)
      exact (card_le_card sub).trans (Finset.card_le_two)
    · have e : (univ.filter fun x : E2 ↦ a+b*x+c*twist x = 0) = ∅ := by
        apply filter_eq_empty_iff.mpr
        exact fun x _ h ↦ hx ⟨x,h⟩
      rw [e]
      simp
end Semilinear33
