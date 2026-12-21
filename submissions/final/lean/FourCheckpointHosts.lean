import FourCheckpointCycle

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

noncomputable def forwardAt (col : Stack) (off u : ℕ) : KeccakState :=
  let m := (u/8192)%4
  roundsFrom (6*m) off (checkpoint 13 col (yOfB col) m (u%8192))

def bitsOf (s : ℕ → ℕ → Bool) (u j : ℕ) : E2 := bitF (s u j)

noncomputable def stateBits (col : Stack) (off u : ℕ) := sbit (forwardAt col off u)

noncomputable def beforeChi (col : Stack) (off u : ℕ) := Lb (stateBits col off u)

noncomputable def cycleHost (last : Bool) (col : Stack) (w : Weights) (pt : List E2)
    (off : ℕ) : List E2 → E2 :=
  eqCubeSumF pt 16 (instanceValue 16 (fun j ↦ w.forward.getD j 0)
    (fun j ↦ w.backward.getD j 0) (fun j ↦ w.direct.getD j 0)
    (bitsOf (beforeChi col off)) (bitsOf (backRowAt last col)) (bitsOf (backRowAt last col)))

theorem cycleFamily {β : Type} (last : Bool) (stk : β → Stack) (w : Weights) (pt : List E2)
    (hp : pt.length = 16) (off : ℕ) :
    EqFamilyF (fun q ↦ cycleHost last (stk q) w pt off) pt 2 :=
  instance_family _ _ hp _ _ _ _ _ _

noncomputable def cycleTablesA (last : Bool) (col : Stack) (off : ℕ) (p : List E2) :=
  cycleAs (column 16 (bitsOf (beforeChi col off)) p) (column 16 (bitsOf (backRowAt last col)) p)

noncomputable def cycleTablesB (last : Bool) (col : Stack) (w : Weights) (off : ℕ) (p : List E2) :=
  cycleBs w (column 16 (bitsOf (beforeChi col off)) p) (column 16 (bitsOf (backRowAt last col)) p)

theorem cycleBridge (last : Bool) (col : Stack) (w : Weights) (pt p : List E2) (off : ℕ)
    (hpt : pt.length = 16) (hp : p.length = 16) :
    cycleHost last col w pt off p =
    positionFamily (cycleTablesA last col off p) (cycleTablesB last col w off p) [] := by
  rw [cycleHost, eqCubeSumF_full _ 16 _ hp hpt, cycleTablesA, cycleTablesB, halves_cycle_start]
  rfl

theorem boolProduct (w : ℕ → E2) (a : ℕ → Bool) :
    weightedProduct w (fun j ↦ bitF (a j)) (fun j ↦ bitF (a j)) =
      weightedDirect w (fun j ↦ bitF (chiB a j)) := by
  unfold weightedProduct weightedDirect
  refine sum_congr rfl fun j _ ↦ congrArg (w j * ·) ?_
  exact (Six.bitF_chiB a j).symm

theorem forwardIota (col : Stack) (off u : ℕ) (hoff : off < 6) (w : List E2) :
    weightedProduct (fun j ↦ w.getD j 0) (bitsOf (beforeChi col off) u)
      (bitsOf (beforeChi col off) u) +
        iotaWF (keccakRC.getD (6*((u/8192)%4)+off) 0) w =
      weightedDirect (fun j ↦ w.getD j 0) (bitsOf (stateBits col (off+1)) u) := by
  let m := (u/8192)%4
  let s := checkpoint 13 col (yOfB col) m (u%8192)
  have hm : m < 4 := Nat.mod_lt _ (by decide)
  have e := @roundsFrom_succ (6*m) off (by omega) s
  change _ = weightedDirect _ (fun j ↦ bitF (sbit (roundsFrom (6*m) (off+1) s) j))
  rw [e, strip_iota]
  apply congrArg (_ + ·)
  exact (sum_iotaBF _ _).symm

theorem cycleStart (last : Bool) (col : Stack) (w : Weights) (p : List E2) (hp : p.length = 16)
    (off : ℕ) (ho : off < 6) :
    cycleHost last col w p off [] + segmentIota p w.forward off =
    linearValue w (column 16 (bitsOf (stateBits col (off+1))) p)
      (column 16 (bitsOf (backRowAt last col)) p)
      (column 16 (bitsOf (fun u ↦ chiB (backRowAt last col u))) p) := by
  rw [cycleHost, instance_start, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp, linearValue,
      weighted_column, weighted_column, weighted_column, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [← mul_add]
  apply congrArg (eqAtF p u * ·)
  simp only [Nat.reducePow]
  rw [add_right_comm, add_right_comm (weightedProduct ..), forwardIota col off u ho w.forward]
  exact congrArg (· + _) (congrArg (_ + ·) (boolProduct _ (backRowAt last col u)))

noncomputable def crossHost (col : Stack) (w : Weights) (p : List E2) : List E2 → E2 :=
  let v := inverseRoundWeights (fun j ↦ w.backward.getD j 0)
  let y := backRowAt true col
  eqCubeSumF p 16 (instanceValue 16 (fun j ↦ w.forward.getD j 0) (fun j ↦ v.getD j 0)
    (fun _ ↦ 0) (bitsOf (beforeChi col 1)) (bitsOf y) (bitsOf (fun u ↦ chiB (y u))))

theorem crossFamily {β : Type} (stk : β → Stack) (w : Weights) (p : List E2) (hp : p.length = 16) :
    EqFamilyF (fun q ↦ crossHost (stk q) w p) p 2 :=
  instance_family _ _ hp _ _ _ _ _ _

noncomputable def crossTablesA (col : Stack) (p : List E2) :=
  crossAs (column 16 (bitsOf (beforeChi col 1)) p) (column 16 (bitsOf (backRowAt true col)) p)

noncomputable def crossTablesB (col : Stack) (w : Weights) (p : List E2) :=
  let v := inverseRoundWeights (fun j ↦ w.backward.getD j 0)
  let y := backRowAt true col
  crossBs w.forward (fun j ↦ v.getD j 0) (column 16 (bitsOf (beforeChi col 1)) p)
    (column 16 (bitsOf y) p) (column 16 (bitsOf (fun u ↦ chiB (y u))) p)

theorem crossBridge (col : Stack) (w : Weights) (pt p : List E2)
    (hpt : pt.length = 16) (hp : p.length = 16) :
    crossHost col w pt p = positionFamily (crossTablesA col p) (crossTablesB col w p) [] := by
  rw [crossHost, eqCubeSumF_full _ 16 _ hp hpt, crossTablesA, crossTablesB, position_nil,
    halves_cross_start]
  simp only [instanceValue, weightedDirect, zero_mul, sum_const_zero, add_zero]

theorem crossStart (col : Stack) (w : Weights) (p : List E2) (hp : p.length = 16) :
    crossHost col w p [] + segmentIota p w.forward 1 =
    weightedDirect (fun j ↦ w.forward.getD j 0) (column 16 (bitsOf (stateBits col 2)) p) +
    weightedDirect (fun j ↦ w.backward.getD j 0)
      (column 16 (bitsOf (fun u ↦ sbit (backEndpoint false col u))) p) := by
  rw [crossHost, instance_start, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp,
    weighted_column, weighted_column, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_add, ← mul_add]
  refine congrArg (eqAtF p u * ·) ?_
  have empty (t : ℕ → E2) : weightedDirect (fun _ ↦ (0:E2)) t = 0 := by
    simp only [weightedDirect, zero_mul, sum_const_zero]
  simp only [Nat.reducePow]
  rw [empty, add_zero, add_right_comm, forwardIota col 1 u (by decide) w.forward]
  apply congrArg (_ + ·)
  let m := (u/8192)%4
  let e := checkpoint 13 col (yOfB col) (m+1) (u%8192)
  exact back_cross_value (fun j ↦ w.backward.getD j 0) (backStart (6*m) e true)

end Lvm6.KBB.Four
