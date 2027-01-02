import Opening76
import SpeedFront
import Batteries.Tactic.OpenPrivate
open private Packed674.Columns14.Internal.batchFast
  Packed674.Columns14.Internal.batchFast_eq from SpeedFront
namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
def padding (c : KClaimF) : FE2 :=
  eqAtFB c.point 2487 * ([1,2,3,6,520,1087].foldl (fun v j => v + c.weights.getD j 0) 0) +
  eqAtFB c.point 2037 * (c.weights.getD (14*64) 0 + c.weights.getD (16*64+63) 0)
def publicStart := 2^20 + 65536 + 2048
def oneAt := publicStart + 1024 + 17*512 + 4*512 + 4
def known (f : ByteArray) (ry : List FE2) : FE2 :=
  let word := fun i => FE2.ofK ⟨(Layer.little f (8*i) 8).toUInt64⟩
  let eq := eqAtFB ry
  eq oneAt + sumRangeFE2 15 (fun i => m2B (eq (publicStart+i)) (word i)) +
    eq (2^20+34643) + eq (2^20+34645) * FE2.ofK ⟨0x8000000000000000⟩
def linkTarget (stmt : Digest) (l : Link) (rho : FE2) : FE2 := Id.run do
  let q := TwinRuns.paired l.point.tail
  let phi := q.1 + l.point.headD 0 * (q.1 + q.2)
  let mut y := rho * (l.last + l.groups.foldl (· * ·) phi)
  let mut scale := rho
  let mut idx := 0
  for b in blocks do
    scale := scale*rho
    let mut x : FE2 := 1
    for j in [b.offset:b.offset+b.width] do
      let w := if j < 15 then l.weights.getD j 0
               else if 23 ≤ j ∧ j < 38 then l.weights.getD (j-8) 0 else 1
      x := x*((1+l.point.getD j 0)*w)
    y := y + scale * (l.groups.getD idx 0 + x)
    idx := idx+1
  for i in [:4] do
    scale := scale*rho
    y := y + scale*FE2.ofK (Lvm6.Inner4Ary.Ty2.digWordK stmt i)
  return y
structure Result where
  core : Packed674.Compact.Result
  link : Link
  rho : FE2
def fastBatch (c : FE2) := Packed674.Columns14.Internal.batchFast 5 ⟨fun _ => 1,c⟩
theorem fastBatch_eq : fastBatch = Packed674.Compact.Batch.verify := by
  funext c
  rw [fastBatch,Packed674.Columns14.Internal.batchFast_eq]
  rfl
def shared (matrix : MatrixEval) : VF Result :=
  VF.bind (rounds matrix) fun r =>
  let o : Packed674.Unified.Terminal.Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fE2Sample 4) fun rho =>
  VF.bind (fE2Sample 2) fun mu =>
  let c := r.sp.1.value + padding r.sp.1 + mu*r.sp.2.value + (mu*mu)*o.wEval
  VF.bind (fastBatch c) fun a =>
  VF.pure ⟨⟨r.sp,o,mu,a⟩,r.link,rho⟩
def target (stmt : Digest) (f : ByteArray) (r : Result) :=
  let o := r.core.wire
  let scalar := (o.value + o.wEval + known f o.ry) * (FE2.ofK ⟨3⟩)⁻¹
  r.core.state.target + scalar + linkTarget stmt r.link r.rho
abbrev Matrix := Array Nat → Array Nat → MatrixEval
abbrev Project := Result → Equation → FE2
def build (matrix : Matrix) (project : Project) : Opening.Capture :=
  fun _ stmt a b f t => do
    let (r,[]) ← shared (matrix a b) f t.acc.reverse | none
    guard (r.core.sp.1.point.length = 15 ∧ r.core.sp.2.point.length = 15 ∧
      r.core.wire.ry.length = 21 ∧ r.link.point.length = 44)
    return (target stmt f r, fun e => e.alphas.size == 12 && e.poly.size == 128 &&
      project r e == e.required)
end Trial.Entry.Capture
