import FourCheckpointHead
import FourCheckpointPullback

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset

section Algebra
variable {F : Type} [Field F]

/-- A position's multilinear extension over the instance and segment bits. -/
def column (n : ℕ) (s : ℕ → ℕ → F) (p : List F) (j : ℕ) : F :=
  ∑ v ∈ range (2^n), eqAtF p v * s v j

def weightedProduct (w u v : ℕ → F) : F :=
  ∑ j ∈ range 1600, w j * (u j + (1+u (keccakAlong j 1))*v (keccakAlong j 2))

def weightedDirect (w u : ℕ → F) : F := ∑ j ∈ range 1600, w j * u j

/-- On cross layers the auxiliary table holds chi(y) and direct weights vanish.
On the other layers both backward arguments are y. -/
def instanceValue (n : ℕ) (w v d : ℕ → F) (t y z : ℕ → ℕ → F) (p : List F) : F :=
  weightedProduct w (column n t p) (column n t p) +
    weightedProduct v (column n y p) (column n z p) + weightedDirect d (column n y p)

theorem instance_degree (n : ℕ) (w v d : ℕ → F) (t y z : ℕ → ℕ → F) (pre post : List F) :
    PolyLEF 2 fun x ↦ instanceValue n w v d t y z (pre ++ x :: post) := by
  have one (a : ℕ → ℕ → F) (j : ℕ) : PolyLEF 1 fun x ↦ column n a (pre ++ x :: post) j :=
    polyLEF_mle pre post _ _
  have product (wt : ℕ → F) (a b : ℕ → ℕ → F) : PolyLEF 2 fun x ↦
      weightedProduct wt (column n a (pre ++ x :: post)) (column n b (pre ++ x :: post)) := by
    refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
    exact PolyLEF.add ((one a j).mono (by decide)) (PolyLEF.mul
      (PolyLEF.add (PolyLEF.const 1 _) (one a _)) (one b _))
  apply PolyLEF.add (PolyLEF.add (product w t t) (product v y z))
  exact PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ((one y j).mono (by decide)) _

theorem instance_family {β : Type} (n : ℕ) (r : List F) (hr : r.length = n)
    (w v d : ℕ → F) (t y z : β → ℕ → ℕ → F) :
    EqFamilyF (fun q acc ↦ eqCubeSumF r n (instanceValue n w v d (t q) (y q) (z q)) acc) r 2 :=
  eqCubeSumF_eqFamily r n 2 hr _ fun _ ↦ instance_degree _ _ _ _ _ _ _

theorem instance_start [CharP F 2] (n : ℕ) (r : List F) (w v d : ℕ → F) (t y z : ℕ → ℕ → F) :
    eqCubeSumF r n (instanceValue n w v d t y z) [] =
      ∑ i ∈ range (2^n), eqAtF r i * (weightedProduct w (t i) (t i) +
        weightedProduct v (y i) (z i) + weightedDirect d (y i)) := by
  rw [eqCubeSumF_nil]
  apply sum_congr rfl
  intro i hi
  have ec (a : ℕ → ℕ → F) : column n a (bitsF i n) = a i :=
    funext fun _ ↦ sum_eqAtF_bitsF (mem_range.mp hi) _
  simp only [instanceValue, ec]

/-- Each layer keeps the same instance point for the two branches. The host at
that point is exactly the sum of the 512-slot table products entering the position rounds. -/
theorem cross_exit (w : List F) (v t y z : ℕ → F) :
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct v y z =
      (∑ s ∈ range 1024, aTabA t s * cycleB w (fun _ ↦ 0) t s) +
      (∑ s ∈ range 2048, crossA y s * crossB v y z s) := by
  rw [cycle_sum, cross_sum]
  simp [weightedProduct]

theorem cycle_exit (w v : List F) (d t y : ℕ → F) :
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct (fun j ↦ v.getD j 0) y y +
      weightedDirect d y =
      (∑ s ∈ range 1024, aTabA t s * cycleB w (fun _ ↦ 0) t s) +
      (∑ s ∈ range 1024, aTabA y s * cycleB v d y s) := by
  rw [cycle_sum, cycle_sum]
  simp only [zero_mul, zero_add, sum_add_distrib, weightedProduct, weightedDirect]
  ring

end Algebra

section Rounds

/-- The state before applying the backward round, even when the proposed endpoint is false. -/
noncomputable def backStart (s : ℕ) (endState : KeccakState) (last : Bool) : KeccakState :=
  if last then (roundPerm (keccakRC.getD (s+5) 0)).symm endState else backTwo s endState

noncomputable def backEnd (s : ℕ) (endState : KeccakState) (last : Bool) : KeccakState :=
  if last then endState else backStart s endState true

def backRC (s : ℕ) (last : Bool) : UInt64 :=
  keccakRC.getD (if last then s+5 else s+4) 0

theorem back_round (s : ℕ) (endState : KeccakState) (last : Bool) :
    Keccak.round (backStart s endState last) (backRC s last) = backEnd s endState last := by
  cases last with
  | false => exact (roundPerm (keccakRC.getD (s+4) 0)).apply_symm_apply _
  | true => exact (roundPerm (keccakRC.getD (s+5) 0)).apply_symm_apply _

variable {F : Type} [Field F] [CharP F 2]

/-- Removing the public iota bits yields chi of the linear state. -/
theorem back_pre_iota (s : ℕ) (e : KeccakState) (last : Bool) (j : ℕ) (hj : j < 1600) :
    (bitF (sbit (backEnd s e last) j) : F) + bitF (iotaB (backRC s last) j) =
      bitF (chiB (Lb (sbit (backStart s e last))) j) := by
  rw [← back_round, sbit_round _ _ hj, roundB, bitF_xor]
  simp [add_assoc,CharTwo.add_self_eq_zero]

/-- A backward cross layer, on one arbitrary state, recovers the original
linear weighted value after transposing through the inverse linear map. -/
theorem back_cross_value [Finite F] (w : ℕ → F) (state : KeccakState) :
    let b := sbit state
    let y := chiB (Lb b)
    weightedProduct (fun j ↦ (inverseRoundWeights w).getD j 0) (fun j ↦ bitF (y j))
      (fun j ↦ bitF (chiB y j)) = weightedDirect w (fun j ↦ bitF (b j)) := by
  dsimp only
  unfold weightedDirect weightedProduct
  rw [← weighted_bits w (sbit state)]
  refine sum_congr rfl fun j _ ↦ congrArg ((inverseRoundWeights w).getD j 0 * ·) ?_
  simpa only [crossBit, bitF_xor, bitF_not, bitF_and] using
    congrArg (bitF (F := F)) (cross_chi (Lb (sbit state)) j)

/-- The forward host adds iota at its input challenge. The backward endpoint
adds it at the *output* challenge, after computing its new linear weights. -/
theorem strip_iota (w : ℕ → F) (pre : KeccakState) (rc : UInt64) :
    weightedDirect w (fun j ↦ bitF (sbit (Keccak.round pre rc) j)) =
      weightedProduct w (fun j ↦ bitF (Lb (sbit pre) j)) (fun j ↦ bitF (Lb (sbit pre) j)) +
      weightedDirect w (fun j ↦ bitF (iotaB rc j)) := by
  simp only [weightedDirect, weightedProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [sbit_round _ _ (mem_range.mp hj), roundB, bitF_xor, Six.bitF_chiB, mul_add]

end Rounds
end Lvm6.KBB.Four
