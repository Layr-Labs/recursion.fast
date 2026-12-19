import FourCheckpointStarter

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.Ride Lvm6.SPB Lvm6.KsH Finset

/-- The selected round constant only depends on the segment's two low bits. -/
def segmentIota (point w : List E2) (offset : ℕ) : E2 :=
  sumF ((List.range 8).map fun m ↦
    eqAtF (point.drop 13) m * sumF ((List.range 64).filterMap fun j ↦
      if (Lvm.keccakRC.getD (6*(m%4)+offset) 0).toNat.testBit j then some (w.getD j 0) else none))

theorem segmentIota_eq (p w : List E2) (offset : ℕ) :
    segmentIota p w offset =
    ∑ m ∈ range 8, eqAtF (p.drop 13) m * iotaWF (keccakRC.getD (6*(m%4)+offset) 0) w := by
  unfold segmentIota
  rw [sumF_map_range]
  refine sum_congr rfl fun m _ ↦ congrArg (_ * ·) ?_
  rw [sumF_filterMap_range, iotaWF, keccakRC_eqV]

/-- At each row, expose the Keccak inputs immediately before the forward chi
and immediately after the chi of the first backward round. -/
noncomputable def forwardBits (col : Stack) (u j : ℕ) : E2 :=
  let m := (u/8192)%4
  let st := roundsFrom (6*m) 3 (checkpoint 13 col (yOfB col) m (u%8192))
  bitF (Lb (sbit st) j)

noncomputable def backwardRow (col : Stack) (u : ℕ) : ℕ → Bool :=
  chiB (Lb (sbit (tableState 13 (middle true 13 col (yOfB col)) u)))

noncomputable def firstCube (s : Start) (physical : Stack) (acc : List E2) : E2 :=
  let col := logicalStack physical
  let w := fun j ↦ s.weights.getD j 0
  let v := inverseRoundWeights w
  eqCubeSumF s.point 16 (instanceValue 16 w (fun j ↦ v.getD j 0) (fun _ ↦ 0)
    (forwardBits col) (fun u j ↦ bitF (backwardRow col u j))
    (fun u j ↦ bitF (chiB (backwardRow col u) j))) acc

theorem firstCube_family {β : Type} (s : Start) (hs : s.point.length = 16) (stk : β → Stack) :
    EqFamilyF (fun q acc ↦ firstCube s (stk q) acc) s.point 2 :=
  instance_family _ _ hs _ _ _ _ _ _

theorem firstCube_start (s : Start) (physical : Stack) (hp : s.point.length = 16) :
    firstCube s physical [] = segmentIota s.point s.weights 3 ↔ s.holds physical := by
  let col := logicalStack physical
  let w := fun j ↦ s.weights.getD j 0
  let f := middle false 13 col (yOfB col)
  let b := middle true 13 col (yOfB col)
  have frow (u : ℕ) :
      weightedProduct w (forwardBits col u) (forwardBits col u) +
        iotaWF (keccakRC.getD (6*((u/8192)%4)+3) 0) s.weights =
      weightedDirect w (fun j ↦ bitF (sbit (tableState 13 f u) j)) := by
    let m := (u/8192)%4
    let st := checkpoint 13 col (yOfB col) m (u%8192)
    have hm : m < 4 := Nat.mod_lt _ (by decide)
    have e := @roundsFrom_succ (6*m) 3 (by omega) st
    change _ = weightedDirect w (fun j ↦ bitF (sbit (roundsFrom (6*m) 4 st) j))
    rw [e, strip_iota]
    apply congrArg (_ + ·)
    exact (sum_iotaBF _ _).symm
  have brow (u : ℕ) := back_cross_value w (tableState 13 b u)
  have total : firstCube s physical [] + segmentIota s.point s.weights 3 =
      Six.claimSumB (fun m x ↦ sbit (f m x)) 13 s.point s.weights +
      Six.claimSumB (fun m x ↦ sbit (b m x)) 13 s.point s.weights := by
    rw [firstCube, instance_start, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp]
    unfold Six.claimSumB
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← mul_add, ← mul_add]
    refine congrArg (eqAtF s.point u * ·) ?_
    have h := frow u
    have k := brow u
    have z : weightedDirect (fun _ ↦ (0:E2)) (fun j ↦ bitF (backwardRow col u j)) = 0 := by
      simp only [weightedDirect, zero_mul, sum_const_zero]
    rw [z, add_zero]
    have row := congrArg₂ (· + ·) h k
    rw [add_right_comm] at row
    simp only [backwardRow, w, col, f, b, tableState, weightedDirect, Nat.reducePow] at row ⊢
    with_reducible_and_instances exact row
  dsimp only [Start.holds]
  dsimp only [f, b, col] at total
  rw [← total, addF_eq_zero_iff]

end Lvm6.KBB.Four
