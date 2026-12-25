import FourCheckpointTables

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Finset

variable {F : Type} [Field F]

private theorem shift_sum (d v : ℕ → F) {k l : ℕ} (h : k+l = 5) :
    ∑ j ∈ range 1600, d j * v (keccakAlong j k) =
      ∑ j ∈ range 1600, d (keccakAlong j l) * v j := by
  let g := fun j ↦ d (keccakAlong j l) * v j
  have inv₁ (x : ℕ) (hx : x < 1600) := keccakAlong_along (j := x) (k := k) (k' := l) h
  have inv₂ (x : ℕ) (hx : x < 1600) := keccakAlong_along (j := x) (k := l) (k' := k) (by omega)
  have hsum := sum_permF 1600 (fun j ↦ keccakAlong j k) (fun j ↦ keccakAlong j l)
    (fun _ hx ↦ keccakAlong_lt _ hx) (fun _ hx ↦ keccakAlong_lt _ hx)
    inv₂ inv₁ g
  refine Eq.trans (sum_congr rfl fun j hj ↦ ?_) hsum
  simp only [g, inv₁ j (mem_range.mp hj)]

/-- Public coefficients on the two bit tables of the cross layer after a pivot. -/
def crossY (a b w : ℕ → F) (j : ℕ) : F := a (keccakAlong j 4) + b 1600 * w j

def crossZ (b w : ℕ → F) (j : ℕ) : F :=
  let u := keccakAlong j 3
  (b u + b 1600) * w u

theorem cross_pullback (a b w y z : ℕ → F) :
    ∑ s ∈ range 2048, (a s * crossA y s + b s * crossB w y z s) =
      a 1600 + ∑ j ∈ range 1600, (crossY a b w j * y j + crossZ b w j * z j) := by
  rw [show 2048 = 1601 + 447 by decide, sum_range_add, sum_range_succ]
  have pad (i : ℕ) : crossA y (1601+i) = 0 ∧ crossB w y z (1601+i) = 0 := by
    simp [crossA, crossB, show ¬1601+i < 1600 by omega, show 1601+i ≠ 1600 by omega]
  simp only [(pad _).1, (pad _).2, mul_zero, add_zero, sum_const_zero]
  have live (j : ℕ) (hj : j ∈ range 1600) :
      a j * crossA y j + b j * crossB w y z j =
      a j * y (keccakAlong j 1) + (b j * w j) * z (keccakAlong j 2) := by
    simp [crossA, crossB, mem_range.mp hj, mul_assoc]
  rw [sum_congr rfl live]
  simp only [crossA, crossB, lt_irrefl, ite_false, ite_true, mul_one]
  rw [mul_sum]
  have special (j : ℕ) : b 1600 * (w j * (y j + z (keccakAlong j 2))) =
      b 1600 * w j * y j + (b 1600 * w j) * z (keccakAlong j 2) := by ring
  simp only [special, sum_add_distrib, crossY, crossZ, add_mul, sum_add_distrib]
  rw [shift_sum a y (k := 1) (l := 4) (by decide),
      shift_sum (fun j ↦ b j * w j) z (k := 2) (l := 3) (by decide),
      shift_sum (fun j ↦ b 1600 * w j) z (k := 2) (l := 3) (by decide)]
  ring

/-- Weights on the state at one cycle row, after assigning its products to cover columns 0,2,4. -/
def cycleCoefficient (a b : ℕ → F) (w : List F) (extra : ℕ → F) (x y z : ℕ) : F :=
  let linear := b 960 * ((aW w x y z + aW w ((x+3)%5) y z) + extra (64*(x+5*y)+z))
  let s := fun i ↦ aSlot i y z
  linear + match x with
    | 0 => a (s 0) + b (s 2) * aW w 3 y z
    | 1 => b (s 0) * aW w 4 y z + b (s 1) * aW w 0 y z
    | 2 => a (s 1)
    | 3 => b (s 1) * aW w 1 y z + b (s 2) * aW w 2 y z
    | _ => a (s 2)

theorem cycle_pullback (a b : ℕ → F) (w : List F) (extra t : ℕ → F) :
    ∑ s ∈ range 1024, (a s * aTabA t s + b s * cycleB w extra t s) =
      a 960 + ∑ y ∈ range 5, ∑ z ∈ range 64, ∑ x ∈ range 5,
        cycleCoefficient a b w extra x y z * aT t x y z := by
  let g (s : ℕ) := a s * aTabA t s + b s * cycleB w extra t s
  change (∑ s ∈ range 1024, g s) = _
  have gslot (i y z : ℕ) (hi : i < 3) (hy : y < 5) (hz : z < 64) :
      g (aSlot i y z) = a (aSlot i y z) * aT t (2*i) y z +
      b (aSlot i y z) * aRowB w t i y z := by
    have hh : aSlot i y z ≠ 960 := by unfold aSlot; omega
    simp [g, cycleB, aTabA_slot t hi hy hz, aTabB_slot w t hi hy hz, hh]
  have gpad (i : ℕ) : g (961+i) = 0 := by
    simp [g, cycleB, aTabA_pad, aTabB_pad, show 961+i ≠ 960 by omega]
  have gs : g 960 = a 960 + b 960 * (aLin w t + ∑ j ∈ range 1600, extra j * t j) := by
    simp [g, cycleB, aTabA_960, aTabB_960]
  rw [sum_slots, gs]
  simp only [gpad, sum_const_zero, add_zero]
  rw [show ∀ u v c : F, u + (v+c) = v + (u+c) by intros; ring, add_right_inj]
  rw [sum1600_xyz, aLin, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have hys := mem_range.mp hy
  have hzs := mem_range.mp hz
  rw [gslot 0 y z (by decide) hys hzs, gslot 1 y z (by decide) hys hzs,
    gslot 2 y z (by decide) hys hzs]
  simp only [cycleCoefficient, aRowB, aT, sum_range_succ, sum_range_zero, zero_add,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul]
  ring

end Lvm6.KBB.Four
