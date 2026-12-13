import TerminalClaimCombiner
import Lvm6AffFold
import LvmFieldE2Correct
import LvmE2VRingA
import Mathlib.FieldTheory.Finite.Basic

namespace Semilinear65
open Finset LeanVM.Parameters
noncomputable def twist : E2 →+* E2 := iterateFrobenius E2 2 65
private abbrev d : ℕ := 2^65-1
private abbrev j : ℕ := 226854911280625642321214234336985175381

private theorem undo (v : E2) (hv : v ≠ 0) : (v ^ d) ^ j = v := by
  have hm : d * j = (2^128-1) * 24595658764946068822 + 1 := by decide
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
          change b*(x-r)+c*((x-r)^(2^65 : ℕ))=0 at hd
          have hp : 2^65 = d+1 := by decide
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

open Lvm

private abbrev Y : E2 := ⟨0,1⟩
private abbrev conjE : E2 ≃+* E2 := starRingAut
private abbrev frob64 := iterateFrobenius E2 2 64

private theorem frob64_base (x : K) : frob64 (algebraMap K E2 x) = algebraMap K E2 x := by
  change algebraMap K E2 x ^ (2^64 : ℕ) = _
  rw [← map_pow]
  congr 1
  simpa only [BF64.card_bf64] using FiniteField.pow_card x

private theorem conj_base (x : K) : conjE (algebraMap K E2 x) = algebraMap K E2 x := by
  apply QuadraticAlgebra.ext
  · simp [conjE, starRingAut_apply, QuadraticAlgebra.re_star]
  · simp [conjE, starRingAut_apply, QuadraticAlgebra.im_star]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem frob64_Y : frob64 Y = conjE Y := by
  let y : FE2 := ⟨0,1⟩
  have h : y^(2^64 : ℕ) = (⟨FK.x,1⟩ : FE2) := by decide +kernel
  have hy : y.toE2 = Y := rfl
  change Y^(2^64 : ℕ) = _
  rw [← hy, ← FE2.toE2_npow, h, hy]
  apply QuadraticAlgebra.ext
  · change FK.toBF64 FK.x = 0 + LeanVM.Parameters.g * 1
    simp only [zero_add, mul_one]
    rfl
  · change FK.toBF64 1 = -(1 : K)
    rw [FK.toBF64_one]
    exact eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)

private theorem frob64_eq_conj (z : E2) : frob64 z = conjE z := by
  obtain ⟨a,b⟩ := z
  rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def]
  rw [map_add,map_add,map_mul,map_mul,frob64_base,frob64_base,conj_base,conj_base]
  rw [show (QuadraticAlgebra.omega : E2) = Y from rfl, frob64_Y]

@[inline] private def timesX (v : FK) : FK := ⟨Lvm.Typed.KT.mulXw v.val⟩

private theorem timesX_eq (v : FK) : timesX v = FK.x*v := by
  apply FK.toBF64_injective
  apply BF64.toQuot_injective
  rw [FK.toQuot_toBF64, FK.toQuot_toBF64, FK.Q_mul]
  exact Lvm.Typed.KT.mulXw_eq v.val

@[inline] private def conjF (x : FE2) : FE2 := ⟨x.re + timesX x.im, x.im⟩
private theorem conjF_ok (x : FE2) : FE2.toE2 (conjF x) = conjE (FE2.toE2 x) := by
  simp only [conjF,timesX_eq]
  apply QuadraticAlgebra.ext
  · change FK.toBF64 (x.re+FK.x*x.im) = _
    simp only [FK.toBF64_add,FK.toBF64_mul]
    rfl
  · change FK.toBF64 x.im = -FK.toBF64 x.im
    exact eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)

@[inline] private def squareF (z : FE2) : FE2 :=
  let t := FK.sq z.im
  ⟨FK.sq z.re + t, timesX t⟩

private theorem squareF_eq (z : FE2) : squareF z = FE2.sq z := by
  simp only [squareF,FE2.sq,timesX_eq]

/-- The executable weight uses two base-field squares and two shift-and-reduce operations. -/
@[inline] def towerWeight (z : FE2) : FE2 := conjF (squareF z)
theorem towerWeight_eq (z : FE2) : (towerWeight z).toE2 = z.toE2 ^ (2^65 : ℕ) := by
  rw [towerWeight, squareF_eq, conjF_ok, ← frob64_eq_conj, FE2.toE2_sq, ← sq]
  change (z.toE2 ^ 2) ^ (2^64 : ℕ) = _
  rw [← pow_mul]
  rfl

end Semilinear65
