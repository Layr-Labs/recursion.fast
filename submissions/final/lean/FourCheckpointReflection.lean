import FourCheckpointExits

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

def expectedValue {n : ℕ} (p : PivotOut) (a b : Fin n → E2) : E2 :=
  (∑ i, values p.sent i * b i) + ∑ i, a i * p.beta^(i.val+1)

theorem firstReflect (s : Start) (o : FirstOut) (q : Stack) (rider : E2)
    (carry : o.tail.carry = rider) (host : (firstBoundary s o).CrossHolds false 3 (logicalStack q)) :
    PivotHolds o.tail (posA s q o.point o.positions) (posB s q o.point o.positions) rider := by
  let v := expectedValue o.tail (posA s q o.point o.positions) (posB s q o.point o.positions)
  let reval : FirstOut := {o with tail := {o.tail with value := v}}
  have truth : PivotHolds reval.tail (posA s q reval.point reval.positions)
      (posB s q reval.point reval.positions) rider := ⟨carry,rfl⟩
  have known := (firstBoundaryHolds s reval q rider truth).2
  dsimp only [Boundary.CrossHolds,firstBoundary,crossBoundary,reval] at host known
  exact ⟨carry, add_right_cancel (host.trans known.symm)⟩

def PositionExit.expected {n : ℕ} (out : PositionExit) (a b : List E2 → Fin n → ℕ → E2) : E2 :=
  expectedValue out.tail (fun i ↦ aMle (a out.point i) 0 out.positions)
    (fun i ↦ aMle (b out.point i) 0 out.positions)

def PositionExit.revalue (out : PositionExit) (v : E2) : PositionExit :=
  {out with tail := {out.tail with value := v}}

theorem PositionExit.revalue_holds {n : ℕ} (out : PositionExit) (a b : List E2 → Fin n → ℕ → E2) :
    (out.revalue (out.expected a b)).Holds a b := rfl

theorem cycleReflect (last : Bool) (col : Stack) (off : ℕ) (w : Weights) (out : PositionExit)
    (hp : out.point.length = 16) (host : (cycleBoundary last w out).CycleHolds last off col) :
    out.Holds (cycleTablesA last col off) (cycleTablesB last col w off) := by
  let a := cycleTablesA last col off
  let b := cycleTablesB last col w off
  let o := out.revalue (out.expected a b)
  have known := cycleBoundaryHolds last col off w o hp (out.revalue_holds a b)
  dsimp only [Boundary.CycleHolds,cycleBoundary,o,PositionExit.revalue] at host known
  exact add_right_cancel (add_right_cancel (host.trans known.symm))

theorem crossReflect (col : Stack) (w : Weights) (out : PositionExit)
    (host : (crossBoundary w.forward w.backward (fun _ ↦ 1) out).CrossHolds true 1 col) :
    out.Holds (crossTablesA col) (crossTablesB col w) := by
  let a := crossTablesA col
  let b := crossTablesB col w
  let o := out.revalue (out.expected a b)
  have known := crossBoundaryHolds col w o (out.revalue_holds a b)
  dsimp only [Boundary.CrossHolds,crossBoundary,o,PositionExit.revalue] at host known
  exact add_right_cancel (host.trans known.symm)

theorem cycleInitialReflect (x : Boundary) {last : Bool} {off : ℕ} {col : Stack}
    (hp : x.point.length = 16) (ho : off < 6)
    (h : x.value + segmentIota x.point x.weights.forward off = cycleHost last col x.weights x.point off []) :
    x.CrossHolds last (off+1) col := by
  have eq := cycleStart last col x.weights x.point hp off ho
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero] at eq
  exact eq

theorem crossInitialReflect (x : Boundary) {col : Stack} (hp : x.point.length = 16)
    (h : x.value + segmentIota x.point x.weights.forward 1 = crossHost col x.weights x.point []) :
    x.CycleHolds false 2 col := by
  have eq := crossStart col x.weights x.point hp
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero] at eq
  exact eq

end Lvm6.KBB.Four
