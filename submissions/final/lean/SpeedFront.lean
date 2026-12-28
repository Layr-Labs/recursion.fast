import PrivateVerifier
import Batteries.Tactic.OpenPrivate
open private Packed674.Unified.Terminal.Grid.duoSum
  Packed674.Unified.Terminal.Grid.duoSum_eq from SparseBank

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Machine RowFold LeanVM.Parameters Lvm.E2V Lvm6.Tower32
open Lvm6.KBB Lvm6.Subfield32.Fast
open Lvm.FS Lvm.Replay Lvm6.VBMulti
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

-- Compute both tower coefficients in one traversal of each 64-bit lane.
-- The two sums share the bit reversals and each needs only one reduction.
private def dualLane (w : Array FE2) (i : Nat) :=
  Packed674.Unified.Terminal.Grid.duoSum w (64*i) 64 0 0 0 0 0 0 0 0

private theorem lane_sum (w : Array FE2) (i b : Nat) :
    sumU (fun j => m2UK (sigma32FK b j).val (w.getD (64*i+j) 0)) 0 64 =
      (List.range 64).foldl (fun v j => v + FE2.mulK (w.getD (64*i+j) 0) (sigma32FK b j)) 0 := by
  have eq (s : FK) (x : FE2) : (m2UK s.val x).fin = FE2.mulK x s := by
    rw [fin_m2UK_eq,fe2MulK_eq,mul_comm]
    rfl
  have add (f : Nat → FE2) (n : Nat) :
      ((List.range n).map f).sum = (List.range n).foldl (fun v j => v + f j) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
        List.sum_singleton,ih,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [sumU_eq,Nat.sub_zero,← List.range_eq_range']
  simp only [eq,add]

private theorem dualLane_eq (w : Array FE2) (i b : Nat) :
    (if b = 0 then (dualLane w i).1 else (dualLane w i).2) =
      (List.range 64).foldl (fun v j => v + FE2.mulK (w.getD (64*i+j) 0) (sigma32FK b j)) 0 := by
  rw [dualLane,Packed674.Unified.Terminal.Grid.duoSum_eq _ _ _ (by decide),← lane_sum]
  by_cases h : b = 0
  · subst b; rfl
  · simp only [ite_eq_right h,sumU,sigma32FK,show (1:Nat) ≠ 0 by decide,↓reduceIte]

private def quickParent (r : Packed674.Compact.Result) : Array (Nat × FE2) := Id.run do
  let c := r.sp.1
  let powers := powerRows (c.weights.extract 8 520)
  let mut w := Array.replicate 16 (0:FE2)
  for k in [:32] do
    let a := r.state.weights ⟨k%32,by omega⟩ * invFrobFE2 k (eqAtFB c.point 2501)
    let row := powers.getD k #[]
    for i in [:8] do
      let pair := dualLane row i
      for b in [:2] do
        let v := if b = 0 then pair.1 else pair.2
        w := w.set! (2*i+b) (w[2*i+b]! + a*v)
  return Array.ofFn fun i : Fin 16 =>
    (2*cell (i.val/2%4) (2499+i.val/8)+i.val%2,w[i.val]!)

private theorem quickParent_eq (r : Packed674.Compact.Result) : quickParent r = parentTerms r := by
  simp only [quickParent,parentTerms,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,dualLane_eq,List.range_eq_range']
  rfl

-- Keep the mixed reduction, statement words and query schedule unchanged.
private def quickReduce (r : Packed674.Compact.Result) (stmt : Digest) (l : Link) (ρ : FE2) : Extra := Id.run do
  let q := TwinRuns.paired l.point.tail
  let phi := q.1 + l.point.headD 0 * (q.1 + q.2)
  let mut target := ρ * (l.last + l.groups.foldl (· * ·) phi)
  let mut scale := ρ
  let mut terms := #[]
  let mut blockIdx := 0
  let mut delta : FE2 := 1
  for b in blocks do
    scale := scale*ρ
    let mut coeff : Array FE2 := #[1]
    for j in [b.offset:b.offset+b.width] do
      let u := l.point.getD j 0
      let w := if j < 15 then some (l.weights.getD j 0)
               else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
      let c := (1+u)*w.getD 1
      let d := match w with | some t => t+u | none => (1:FE2)
      delta := delta*c
      coeff := coeff.map (· * c) ++ coeff.map (· * d)
    target := target + scale * (l.groups.getD blockIdx 0 + coeff[0]!)
    blockIdx := blockIdx+1
    for m in [1:b.addr.size] do
      terms := terms.push (b.addr[m]!,scale*coeff[m]!)
  let mut raw := quickParent r
  for i in [:4] do
    scale := scale*ρ
    let addr := 2*cell i 2501
    raw := (raw.push (addr,scale)).push (addr+1,scale*FE2.ofK FK.x)
    target := target + scale*FE2.ofK (Lvm6.Inner4Ary.Ty2.digWordK stmt i)
  return ⟨target,terms.push (accStart+88,ρ*delta),raw⟩

private theorem quickReduce_eq : quickReduce = reduce := by
  funext r stmt l ρ
  unfold quickReduce reduce
  simp only [quickParent_eq]
  rfl

def fastCapture (matrix : MatrixEval) (stmt : Digest) : VF (Packed674.Compact.Result × Extra) :=
  VF.bind (rounds matrix) fun r =>
  let o : Unified.Terminal.Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fE2Sample 4) fun ρ =>
  VF.bind (fE2Sample 2) fun μ =>
  let c := adjustedOpt false r.sp.1 + parentPadding r.sp.1 + μ * adjustedOpt true r.sp.2 + (μ*μ)*o.wEval
  VF.bind (Packed674.Compact.Batch.verify c) fun a =>
  let result : Packed674.Compact.Result := ⟨r.sp,o,μ,a⟩
  VF.pure (result,quickReduce result stmt r.link ρ)

theorem fastCapture_eq (stmt : Digest) : fastCapture checkedMatrix stmt = capture stmt := by
  simp only [fastCapture,capture,quickReduce_eq]

end Packed674.Columns14.Internal
