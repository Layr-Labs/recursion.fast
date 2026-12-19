import FourCheckpointTransport

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

section
variable {F : Type} [Field F]

def cycleVector (a b : ℕ → F) (w : List F) (extra : ℕ → F) : List F :=
  (List.range 1600).map fun j ↦ cycleCoefficient a b w extra ((j/64)%5) (j/320) (j%64)

theorem cycle_flat (a b : ℕ → F) (w : List F) (extra t : ℕ → F) :
    ∑ j ∈ range 1024, (a j * aTabA t j + b j * cycleB w extra t j) =
      a 960 + weightedDirect (fun j ↦ (cycleVector a b w extra).getD j 0) t := by
  rw [cycle_pullback, weightedDirect, sum1600_xyz]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro x hx
  simp only [mem_range] at hx hy hz
  let j := 64*(x+5*y)+z
  have hj : j < 1600 := by dsimp [j]; omega
  have hidx : (j/64%5, j/320, j%64) = (x,y,z) := by
    dsimp [j]
    congr 1 <;> (try congr 1) <;> omega
  change _ = (cycleVector a b w extra).getD j 0 * t j
  simp only [cycleVector, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]
  rw [Prod.mk.injEq, Prod.mk.injEq] at hidx
  rw [hidx.1, hidx.2.1, hidx.2.2]
  rfl

theorem weighted_column (n : ℕ) (w : ℕ → F) (v : ℕ → ℕ → F) (p : List F) :
    weightedDirect w (column n v p) =
      ∑ i ∈ range (2^n), eqAtF p i * weightedDirect w (v i) := by
  simp only [weightedDirect, column, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem cross_flat (a b w y z : ℕ → F) :
    ∑ j ∈ range 2048, (a j * crossA y j + b j * crossB w y z j) =
      a 1600 + (weightedDirect (crossY a b w) y + weightedDirect (crossZ b w) z) := by
  rw [cross_pullback, sum_add_distrib]
  rfl

variable [CharP F 2]

theorem column_transpose (n : ℕ) (w : List F) (v : ℕ → ℕ → Bool) (p : List F) :
    weightedDirect (fun j ↦ w.getD j 0) (column n (fun u j ↦ bitF (Lb (v u) j)) p) =
    weightedDirect (fun j ↦ (linearTransposeF w).getD j 0) (column n (fun u j ↦ bitF (v u j)) p) := by
  rw [weighted_column, weighted_column]
  exact sum_congr rfl fun u _ ↦ congrArg (_ * ·) (transpose_bitsF w (v u))

end

structure Weights where
  forward : List E2
  backward : List E2
  direct : List E2

/-- State claims at a layer boundary. The last component is present when
the reverse branch refers to both chi(y) and y. -/
def linearValue (w : Weights) (f y z : ℕ → E2) : E2 :=
  weightedDirect (fun j ↦ w.forward.getD j 0) f +
  weightedDirect (fun j ↦ w.backward.getD j 0) z +
  weightedDirect (fun j ↦ w.direct.getD j 0) y

def vector (f : ℕ → E2) : List E2 := (List.range 1600).map f

theorem weighted_vector (f v : ℕ → E2) :
    weightedDirect (fun j ↦ (vector f).getD j 0) v = weightedDirect f v := by
  apply sum_congr rfl
  intro j hj
  simp only [vector, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (mem_range.mp hj), Option.map_some, Option.getD_some]

/-- Pull a six-half pivot through one forward cycle and the reverse cross
table. These coefficients depend only on the transcript. -/
def crossWeights (f : List E2) (v a b c d : ℕ → E2) : Weights :=
  ⟨linearTransposeF (cycleVector a b f (fun _ ↦ 0)), vector (crossZ d v), vector (crossY c d v)⟩

theorem cross_step (f : List E2) (v a b c d : ℕ → E2)
    (state : ℕ → ℕ → Bool) (x y : ℕ → E2) (p : List E2) :
    let l := column 16 (fun u j ↦ bitF (Lb (state u) j)) p
    (∑ j ∈ range 1024, (a j * aTabA l j + b j * cycleB f (fun _ ↦ 0) l j)) +
      (∑ j ∈ range 2048, (c j * crossA x j + d j * crossB v x y j)) =
      (a 960 + c 1600) + linearValue (crossWeights f v a b c d)
        (column 16 (fun u j ↦ bitF (state u j)) p) x y := by
  dsimp only
  rw [cycle_flat, cross_flat, column_transpose, linearValue, crossWeights]
  dsimp only
  rw [weighted_vector, weighted_vector]
  ring

def firstForward (col : Stack) (u : ℕ) : ℕ → Bool :=
  let m := (u/8192)%4
  sbit (roundsFrom (6*m) 3 (checkpoint 13 col (yOfB col) m (u%8192)))

/-- The first pivot's corrected linear value and independent accumulator
residual are simultaneously true for the same proposed physical witness. -/
theorem first_successor (s : Start) (physical : Stack) (p z : List E2)
    (t : PivotOut) (rider : E2)
    (h : PivotHolds t (posA s physical p z) (posB s physical p z) rider) :
    let col := logicalStack physical
    let mask := fun j ↦ (eqAtF s.mask j)⁻¹
    let m := fun j ↦ t.sent.getD j 0
    let a := pivotA 0 z mask t.beta
    let b := pivotB 0 z m
    let c := pivotA 2 z mask t.beta
    let d := pivotB 2 z m
    let v := fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
    t.carry = rider ∧ t.value + (a 960 + c 1600) =
      linearValue (crossWeights s.weights v a b c d)
        (column 16 (fun u j ↦ bitF (firstForward col u j)) p)
        (column 16 (fun u j ↦ bitF (backwardRow col u j)) p)
        (column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p) := by
  have eq := first_transport s physical p z t rider h
  refine ⟨eq.1, ?_⟩
  rw [eq.2]
  change ((∑ j ∈ range 1024, _) + ∑ j ∈ range 2048, _) + _ = _
  rw [show forwardBits (logicalStack physical) =
      fun u j ↦ bitF (Lb (firstForward (logicalStack physical) u) j) from rfl, cross_step]
  rw [add_comm _ (linearValue ..), add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Lvm6.KBB.Four
