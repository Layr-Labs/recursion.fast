import FourCheckpointFirstRider

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset

section
variable {F : Type} [Field F]

/-- At flat position s, use the beta power of its table half. The reciprocal
equality mask acts only on A of the first layer. -/
def pivotA (start : ℕ) (p : List F) (mask : ℕ → F) (beta : F) (s : ℕ) : F :=
  beta^(start + s/512 + 1) * eqAtF p (s%512) * mask (s%512)

/-- B at that position is weighted by the value sent for the same half. -/
def pivotB (start : ℕ) (p : List F) (m : ℕ → F) (s : ℕ) : F :=
  m (start + s/512) * eqAtF p (s%512)

theorem pivot_halves (n start : ℕ) (p : List F) (mask m a b : ℕ → F) (beta : F) :
    (∑ i : Fin n,
      (aMle (fun j ↦ half a i j * mask j) 0 p * beta^(start+i.val+1) +
        m (start+i.val) * aMle (half b i) 0 p)) =
    ∑ s ∈ range (n*512),
      (pivotA start p mask beta s * a s + pivotB start p m s * b s) := by
  rw [sum_range_mulB]
  rw [← Fin.sum_univ_eq_sum_range _ n]
  apply sum_congr rfl
  intro i _
  simp only [aMle, Nat.mul_zero, zero_add, half, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have t : j < 512 := mem_range.mp hj
  have d : (i.val * 512 + j)/512 = i.val := by omega
  have r : (i.val * 512 + j)%512 = j := by omega
  simp only [pivotA, pivotB, d, r, Nat.mul_comm 512 i.val]
  ring

/-- Two forward half-tables precede the backward half-tables in the
transcript. The offset also enters the beta power of each backward half. -/
theorem pivot_blocks (n : ℕ) (p : List F) (mask m fa fb ba bb : ℕ → F) (beta : F) :
    (∑ i : Fin (2+n),
      (aMle (fun j ↦ Fin.addCases (half fa) (half ba) i j * mask j) 0 p * beta^(i.val+1) +
        m i.val * aMle (Fin.addCases (half fb) (half bb) i) 0 p)) =
    (∑ j ∈ range 1024, (pivotA 0 p mask beta j * fa j + pivotB 0 p m j * fb j)) +
    ∑ j ∈ range (n*512), (pivotA 2 p mask beta j * ba j + pivotB 2 p m j * bb j) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
  exact congrArg₂ (· + ·) (by simpa using pivot_halves 2 0 p mask m fa fb beta)
    (pivot_halves n 2 p mask m ba bb beta)


end

/-- Expand the actual first-layer exit on the two physical instance tables.
The scale and the accumulator residual do not enter either position weight. -/
theorem first_transport (s : Start) (physical : Stack) (p z : List E2)
    (t : PivotOut) (rider : E2)
    (h : PivotHolds t (posA s physical p z) (posB s physical p z) rider) :
    let col := logicalStack physical
    let fw := column 16 (forwardBits col) p
    let bw := column 16 (fun u j ↦ bitF (backwardRow col u j)) p
    let bz := column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p
    let w := fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
    let mask := fun j ↦ (eqAtF s.mask j)⁻¹
    let m := fun j ↦ t.sent.getD j 0
    t.carry = rider ∧ t.value =
      (∑ j ∈ range 1024, (pivotA 0 z mask t.beta j * aTabA fw j +
        pivotB 0 z m j * cycleB s.weights (fun _ ↦ 0) fw j)) +
      ∑ j ∈ range 2048, (pivotA 2 z mask t.beta j * crossA bw j +
        pivotB 2 z m j * crossB w bw bz j) := by
  dsimp only
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← sum_add_distrib]
  conv_lhs => arg 2; ext i; rw [add_comm]
  let col := logicalStack physical
  let fw := column 16 (forwardBits col) p
  let bw := column 16 (fun u j ↦ bitF (backwardRow col u j)) p
  let bz := column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p
  let w := fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
  let mask := fun j ↦ (eqAtF s.mask j)⁻¹
  let m := fun j ↦ t.sent.getD j 0
  have eq := pivot_blocks 4 z mask m (aTabA fw) (cycleB s.weights (fun _ ↦ 0) fw)
    (crossA bw) (crossB w bw bz) t.beta
  have hm (i : Fin 6) : maskedPositions (firstAs physical p) s.mask i =
      fun j ↦ Fin.addCases (m := 2) (n := 4) (half (aTabA fw)) (half (crossA bw)) i j * mask j := by
    funext j
    simp only [maskedPositions, div_eq_mul_inv]
    rfl
  simp only [posA, posB, hm, firstBs, crossBs, values]
  with_reducible_and_instances exact eq

end Lvm6.KBB.Four
