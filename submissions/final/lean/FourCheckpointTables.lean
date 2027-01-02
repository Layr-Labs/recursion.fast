import FourCheckpointPivot
import Lvm6KALayer
import Lvm6Ride

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset

section Position

variable {F : Type} [Field F]

/-- At each of the 512 positions the host sums products over all fixed half-tables. -/
def positionTerms {n : ℕ} (a b : Fin n → ℕ → F) (p : List F) : F :=
  ∑ i, aMle (a i) 0 p * aMle (b i) 0 p

def positionFamily {n : ℕ} (a b : Fin n → ℕ → F) (acc : List F) : F :=
  cubeSumF (positionTerms a b) 9 acc

theorem position_plain {n : ℕ} {β : Type} (a b : β → Fin n → ℕ → F) :
    PlainFamilyF (fun q acc ↦ positionFamily (a q) (b q) acc) 2 9 :=
  cube_plainFamilyF _ 9 fun q pre post ↦ by
    unfold positionTerms aMle
    exact PolyLEF.sum _ fun i _ ↦ polyLEF_mle_mul _ _ 512 512 pre post

theorem position_full {n : ℕ} (a b : Fin n → ℕ → F) {p : List F} (hp : p.length = 9) :
    positionFamily a b p = positionTerms a b p := cubeSumF_full _ hp

theorem position_nil [CharP F 2] {n : ℕ} (a b : Fin n → ℕ → F) :
    positionFamily a b [] = ∑ i, ∑ j ∈ range 512, a i j * b i j := by
  rw [positionFamily, cubeSumF_nil]
  unfold positionTerms
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have em (t : ℕ → F) : aMle t 0 (bitsF j 9) = t j := by
    simpa [aMle] using sum_eqAtF_bitsF (m := 9) (mem_range.mp hj) t
  rw [em, em]

/-- The first position block retains the accumulator's original equality challenges.
Divide one table by the nonzero equality weights at its Boolean entries. -/
def maskedPositions {n : ℕ} (a : Fin n → ℕ → F) (r : List F) (i : Fin n) (u : ℕ) : F :=
  a i u / eqAtF r u

theorem eqAt_ne_zero (r : List E2) (hr : Lvm6.Ride.ne01 r) (u : ℕ) : eqAtF r u ≠ 0 := by
  induction r generalizing u with
  | nil => simp [eqAtF_nil]
  | cons x xs ih =>
    have hx := hr x (by simp)
    have ht : Lvm6.Ride.ne01 xs := fun t h ↦ hr _ (List.mem_cons_of_mem _ h)
    rw [eqAtF_succ]
    apply mul_ne_zero _ (ih ht _)
    split_ifs
    · exact hx.1
    · intro h
      apply hx.2
      have hh := addF_eq_zero_iff.mp h
      exact hh.symm

theorem position_eq_family {n : ℕ} {β : Type} (r : List F) (hr : r.length = 9)
    (a b : β → Fin n → ℕ → F) :
    EqFamilyF (fun q acc ↦ eqCubeSumF r 9 (positionTerms (maskedPositions (a q) r) (b q)) acc) r 2 :=
  eqCubeSumF_eqFamily r 9 2 hr _ fun q pre post ↦ by
    unfold positionTerms aMle
    exact PolyLEF.sum _ fun i _ ↦ polyLEF_mle_mul _ _ 512 512 pre post

theorem position_eq_nil {n : ℕ} (a b : Fin n → ℕ → E2) (r : List E2) (hr : Lvm6.Ride.ne01 r) :
    eqCubeSumF r 9 (positionTerms (maskedPositions a r) b) [] =
      ∑ i, ∑ j ∈ range 512, a i j * b i j := by
  rw [eqCubeSumF_nil]
  simp only [positionTerms, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have em (t : ℕ → E2) : aMle t 0 (bitsF j 9) = t j := by
    simpa [aMle] using sum_eqAtF_bitsF (m := 9) (mem_range.mp hj) t
  rw [em, em, maskedPositions]
  field_simp [eqAt_ne_zero r hr j]

/-- The extra direct source on an even backward layer shares the affine slot of the cycle cover. -/
def cycleB (w : List F) (extra t : ℕ → F) (s : ℕ) : F :=
  aTabB w t s + if s = 960 then ∑ j ∈ range 1600, extra j * t j else 0

theorem cycle_sum (w : List F) (extra t : ℕ → F) :
    ∑ s ∈ range 1024, aTabA t s * cycleB w extra t s =
    ∑ j ∈ range 1600, (extra j * t j +
      w.getD j 0 * (t j + (1 + t (keccakAlong j 1)) * t (keccakAlong j 2))) := by
  simp only [cycleB, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    aSlot_sum, mem_range, show 960 < 1024 by decide, ite_true, aTabA_960, one_mul]
  rw [add_comm]

/-- MLE of a table with just one nonzero entry, for an arbitrary transcript point. -/
theorem one_slot (p : List F) (h s : ℕ) (d : F) :
    aMle (fun j ↦ if j = s then d else 0) h p =
    if h = s / 512 then eqAtF p (s % 512) * d else 0 := by
  unfold aMle
  dsimp only
  by_cases hit : h = s/512
  · rw [if_pos hit]
    rw [sum_eq_single (s % 512)]
    · rw [if_pos (by omega)]
    · intro j hj hne
      rw [if_neg (by simp only [mem_range] at hj; omega), mul_zero]
    · intro hn
      exact False.elim (hn (mem_range.mpr (Nat.mod_lt _ (by decide))))
  · rw [if_neg hit]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [if_neg (by omega), mul_zero]

theorem cycle_mle (w p : List F) (extra t : ℕ → F) (h : ℕ) :
    aMle (cycleB w extra t) h p = aMle (aTabB w t) h p +
      if h = 1 then aC1 p * (∑ j ∈ range 1600, extra j * t j) else 0 := by
  have add (a b : ℕ → F) : aMle (fun j ↦ a j + b j) h p = aMle a h p + aMle b h p := by
    simp [aMle, mul_add, sum_add_distrib]
  unfold cycleB
  rw [add, one_slot]
  rfl

/-- Slot weights can be summed in natural order even when they are sent in four 512-slot halves. -/
private theorem four_blocks (f : ℕ → F) :
    ∑ h ∈ range 4, ∑ u ∈ range 512, f (512*h+u) = ∑ s ∈ range 2048, f s := by
  simpa only [Nat.mul_comm 512] using (sum_range_mulB 4 512 f).symm

/-- Multilinear batching of four arbitrary half-tables. -/
theorem cross_halves (w y z : ℕ → F) :
    ∑ h ∈ range 4, ∑ u ∈ range 512,
      crossA y (512*h+u) * crossB w y z (512*h+u) =
    ∑ j ∈ range 1600, w j * (y j + (1+y (keccakAlong j 1))*z (keccakAlong j 2)) := by
  exact (four_blocks (fun s ↦ crossA y s * crossB w y z s)).trans (cross_sum w y z)

/-- A disjoint union of half-table families reuses the same nine challenges. -/
theorem join_terms {n m : ℕ} (a b : Fin n → ℕ → F) (u v : Fin m → ℕ → F) (p : List F) :
    positionTerms (Fin.addCases a u) (Fin.addCases b v) p =
      positionTerms a b p + positionTerms u v p := by
  rw [positionTerms, Fin.sum_univ_add]
  simp [positionTerms]

end Position

end Lvm6.KBB.Four
