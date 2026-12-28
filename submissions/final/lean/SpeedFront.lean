import SpeedRows
import PrivateVerifier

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

-- Use the same geometric recurrence as the projection for parent words.
private def dualLane (w : Array FE2) (i : Nat) :=
  RowSpeed.lane w (64*i)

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
  rw [dualLane,RowSpeed.lane_eq,← lane_sum]
  by_cases h : b = 0
  · subst b; rfl
  · simp only [ite_eq_right h,sumU,sigma32FK,show (1:Nat) ≠ 0 by decide,↓reduceIte]

-- All 32 parent weights use the same evaluation point. Compute its
-- inverse conjugates with the same table as the parent coefficients.
private def parentPower (x : FE2) : Tables.Built (Nat → FE2) :=
  let rows := powerRows #[x]
  ⟨fun k => if k < 32 then (rows.getD k #[]).getD 0 0 else invFrobFE2 k x⟩

private theorem parentPower_eq (x : FE2) : (parentPower x).read = fun k => invFrobFE2 k x := by
  funext k
  simp only [parentPower]
  split
  · rename_i h
    rw [powerRows_eq _ ⟨k,h⟩]
    simp
  · rfl

private def quickParent (r : Packed674.Compact.Result) : Array (Nat × FE2) := Id.run do
  let c := r.sp.1
  let powers := powerRows (c.weights.extract 8 520)
  let parent := (parentPower (eqAtFB c.point 2501)).read
  let mut w := Array.replicate 16 (0:FE2)
  for k in [:32] do
    let a := m2B (r.state.weights ⟨k%32,by omega⟩) (parent k)
    let row := powers.getD k #[]
    for i in [:8] do
      let pair := dualLane row i
      for b in [:2] do
        let v := if b = 0 then pair.1 else pair.2
        w := w.set! (2*i+b) (w[2*i+b]! + m2B a v)
  return Array.ofFn fun i : Fin 16 =>
    (2*cell (i.val/2%4) (2499+i.val/8)+i.val%2,w[i.val]!)

private theorem quickParent_eq (r : Packed674.Compact.Result) : quickParent r = parentTerms r := by
  simp only [quickParent,parentPower_eq,parentTerms,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,m2B_mul,dualLane_eq,List.range_eq_range']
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
      coeff := coeff.map (m2B · c) ++ coeff.map (m2B · d)
    target := target + scale * (l.groups.getD blockIdx 0 + coeff[0]!)
    blockIdx := blockIdx+1
    for m in [1:b.addr.size] do
      terms := terms.push (b.addr[m]!,m2B scale coeff[m]!)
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
  simp only [quickParent_eq,m2B_mul]
  rfl

-- Pass the completed conjugate table across a function boundary so
-- the compiler cannot rebuild it inside each weight lookup.
open Packed674.Halving in
@[noinline] private def batchStep (h : Nat) (s : State FE2) (m r : FE2)
    (atPower : Nat → FE2) : State FE2 :=
  ⟨fun j => if j.val % (2*h) < h then s.weights j
    else m2B (s.weights j) (atPower (j.val % h)),
    s.target - frobFE2 h m + m2B r m⟩

open Packed674.Halving Packed674.Compact.Batch in
private def batchFast : Nat → State FE2 → VF (State FE2)
  | 0,s => VF.bind (fE2SampleT Packed674.Compact.Batch.threshold) fun a => VF.pure (Packed674.Compact.Batch.scale s a)
  | n+1,s => VF.bind fReadF fun m => VF.bind (fE2Sample 1) fun r =>
    batchFast n (batchStep (2^n) s m r (parentPower r).read)

private theorem batchFast_eq : batchFast = Packed674.Compact.Batch.fast := by
  funext n s
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [batchFast, Packed674.Compact.Batch.fast, Packed674.Compact.Batch.step,
      batchStep, parentPower_eq, m2B_mul, ih]

def fastCapture (matrix : MatrixEval) (stmt : Digest) : VF (Packed674.Compact.Result × Extra) :=
  VF.bind (rounds matrix) fun r =>
  let o : Unified.Terminal.Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fE2Sample 4) fun ρ =>
  VF.bind (fE2Sample 2) fun μ =>
  let c := adjustedOpt false r.sp.1 + parentPadding r.sp.1 + μ * adjustedOpt true r.sp.2 + (μ*μ)*o.wEval
  VF.bind (batchFast 5 ⟨fun _ => 1,c⟩) fun a =>
  let result : Packed674.Compact.Result := ⟨r.sp,o,μ,a⟩
  VF.pure (result,quickReduce result stmt r.link ρ)

theorem fastCapture_eq (stmt : Digest) : fastCapture checkedMatrix stmt = capture stmt := by
  simp only [fastCapture,capture,quickReduce_eq,batchFast_eq,Packed674.Compact.Batch.verify]

end Packed674.Columns14.Internal
