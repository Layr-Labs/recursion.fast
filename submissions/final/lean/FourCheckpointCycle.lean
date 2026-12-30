import FourCheckpointLastRider

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

def cycleAs (t y : ℕ → E2) : Fin 4 → ℕ → E2 :=
  Fin.addCases (m := 2) (n := 2) (half (aTabA t)) (half (aTabA y))

def cycleBs (w : Weights) (t y : ℕ → E2) : Fin 4 → ℕ → E2 :=
  Fin.addCases (m := 2) (n := 2) (half (cycleB w.forward (fun _ ↦ 0) t))
    (half (cycleB w.backward (fun j ↦ w.direct.getD j 0) y))

theorem halves_cycle_start (w : Weights) (t y : ℕ → E2) :
    positionFamily (cycleAs t y) (cycleBs w t y) [] =
      weightedProduct (fun j ↦ w.forward.getD j 0) t t +
      weightedProduct (fun j ↦ w.backward.getD j 0) y y +
      weightedDirect (fun j ↦ w.direct.getD j 0) y := by
  rw [position_nil, Fin.sum_univ_add (a := 2) (b := 2)
    (fun i ↦ ∑ j ∈ range 512, cycleAs t y i j * cycleBs w t y i j)]
  simp only [cycleAs, cycleBs, Fin.addCases_left, Fin.addCases_right]
  rw [half_dot, half_dot]
  with_reducible_and_instances exact (cycle_exit w.forward w.backward
    (fun j ↦ w.direct.getD j 0) t y).symm

/-- On cycle layers both halves of each pair refer to the same state, so the
backward pivot leaves just one functional before the public round constant. -/
def cycleWeights (w : Weights) (a b c d : ℕ → E2) : Weights :=
  ⟨linearTransposeF (cycleVector a b w.forward (fun _ ↦ 0)),
    cycleVector c d w.backward (fun j ↦ w.direct.getD j 0), []⟩

theorem cycle_transport (w : Weights) (point : List E2)
    (f : ℕ → ℕ → Bool) (y : ℕ → ℕ → E2) (out : PositionExit)
    (holds : out.Holds (fun p ↦ cycleAs (column 16 (fun u j ↦ bitF (Lb (f u) j)) p)
      (column 16 y p)) (fun p ↦ cycleBs w (column 16 (fun u j ↦ bitF (Lb (f u) j)) p)
      (column 16 y p))) (hp : out.point = point) :
    let m := fun j ↦ out.tail.sent.getD j 0
    let a := pivotA 0 out.positions (fun _ ↦ 1) out.tail.beta
    let b := pivotB 0 out.positions m
    let c := pivotA 2 out.positions (fun _ ↦ 1) out.tail.beta
    let d := pivotB 2 out.positions m
    let nw := cycleWeights w a b c d
    out.tail.value + (a 960 + c 960) =
      weightedDirect (fun j ↦ nw.forward.getD j 0) (column 16 (fun u j ↦ bitF (f u j)) point) +
      weightedDirect (fun j ↦ nw.backward.getD j 0) (column 16 y point) := by
  subst point
  dsimp only
  unfold PositionExit.Holds at holds
  rw [← sum_add_distrib] at holds
  conv at holds => rhs; arg 2; ext i; rw [add_comm]
  let t := column 16 (fun u j ↦ (bitF (Lb (f u) j) : E2)) out.point
  let s := column 16 y out.point
  let m := fun j ↦ out.tail.sent.getD j 0
  have blocks := pivot_blocks 2 out.positions (fun _ ↦ (1:E2)) m
    (aTabA t) (cycleB w.forward (fun _ ↦ 0) t)
    (aTabA s) (cycleB w.backward (fun j ↦ w.direct.getD j 0) s) out.tail.beta
  simp only [mul_one] at blocks
  rw [holds]
  unfold cycleAs cycleBs values
  rw [blocks, cycle_flat, cycle_flat, column_transpose]
  dsimp only [cycleWeights]
  have cancel (a b x z : E2) : (a+x+(b+z))+(a+b) = x+z := by
    calc
      _ = (a+a)+(b+b)+(x+z) := by ac_rfl
      _ = _ := by simp only [CharTwo.add_self_eq_zero, zero_add]
  with_reducible_and_instances exact cancel _ _ _ _

/-- At each Boolean instance, the backward input is the endpoint stripped of iota. -/
noncomputable def backRowAt (last : Bool) (col : Stack) (u : ℕ) : ℕ → Bool :=
  let m := (u/8192)%4
  let e := checkpoint 13 col (yOfB col) (m+1) (u%8192)
  chiB (Lb (sbit (backStart (6*m) e last)))

noncomputable def backEndpoint (last : Bool) (col : Stack) (u : ℕ) : KeccakState :=
  let m := (u/8192)%4
  backEnd (6*m) (checkpoint 13 col (yOfB col) (m+1) (u%8192)) last

theorem column_iota (last : Bool) (col : Stack) (p w : List E2) (hp : p.length = 16) :
    weightedDirect (fun j ↦ w.getD j 0) (column 16 (fun u j ↦ bitF (backRowAt last col u j)) p) =
      weightedDirect (fun j ↦ w.getD j 0) (column 16 (fun u j ↦ bitF (sbit (backEndpoint last col u) j)) p) +
      segmentIota p w (if last then 5 else 4) := by
  rw [weighted_column, weighted_column, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← mul_add]
  apply congrArg (_ * ·)
  let m := (u/8192)%4
  let ep := checkpoint 13 col (yOfB col) (m+1) (u%8192)
  have hc : backRC (6*m) last = keccakRC.getD (6*m+(if last then 5 else 4)) 0 := by
    cases last <;> rfl
  rw [← sum_iotaBF, weightedDirect, weightedDirect, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_add]
  have e := back_pre_iota (F := E2) (6*m) ep last j (mem_range.mp hj)
  rw [hc] at e
  exact congrArg (w.getD j 0 * ·) e.symm

end Lvm6.KBB.Four
