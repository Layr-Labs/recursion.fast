import LoweredScalar

namespace Packed674.Columns14.Internal.Lowered
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables
open private Packed674.Columns14.tileCache Packed674.Columns14.pairsOK from SpeedLanes3
open private Packed674.Columns14.rows3 Packed674.Columns14.groupedGather from SpeedLanes4
open private Packed674.Unified.Terminal.Grid.Tables.memo_eq from SparsePack023
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

-- Compile the fixed transitions from the tile permutation into operand
-- indices. The runtime loop only selects a lane/top product and a band.
variable (routing : Array (Option Nat))

private def op (j : Nat) :=
  (routing.getD (j/4) none).map fun t => (4 * lane t + j%4, band t)

private def code := Array.ofFn fun j : Fin 8192 => op routing j.val

def schedule (ops : Array (Option (Nat × Nat))) (ls top : Pages) (vals : Array FE2) : Built Pages :=
  let bank := Array.ofFn fun i : Fin 64 => m2B (top (i.val%4)) (ls (i.val/4))
  memo fun j =>
    match ops.getD j none with
    | none => 0
    | some (k,b) =>
      let w := if k < 64 then bank.getD k 0 else m2B (top (k%4)) (ls (k/4))
      m2B w (vals.getD b 0)

private theorem get {α : Type} (f : Fin 8192 → α) (d : α) (j : Nat) (h : j < 8192) :
    (Array.ofFn f).getD j d = f ⟨j,h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,dite_eq_left h,Option.getD_some]

theorem schedule_eq (ls top : Pages) (vals : Array FE2) :
    (schedule (code routing) ls top vals).read = fun i => (routedProducts routing ls top vals).getD (i%8192) 0 := by
  unfold schedule
  rw [Packed674.Unified.Terminal.Grid.Tables.memo_eq]
  funext i
  have h := Nat.mod_lt i (by decide : 0 < 8192)
  rw [code,get _ _ _ h,routedProducts,get _ _ _ h]
  simp only [op]
  cases routing.getD (i%8192/4) none with
  | none => rfl
  | some t =>
    simp only [Option.map_some, show (4*lane t+i%8192%4)%4=i%8192%4 by omega,
      show (4*lane t+i%8192%4)/4=lane t by omega]

open private Packed674.Columns14.preparedPages Packed674.Columns14.runCarryTables from SpeedLanes2
open StrideRank in
private def jointWith (scalar : FE2) (cache : Fin 32 → CarryRow) (top : Pages) (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ctx : DotContext) (make : List FE2 → List FE2 → Pages × Pages) : FE2 :=
  if !compatible ctx top then Packed674.Columns14.runCarryTables r t lo ctx make else
  let factor := cols ctx
  let pads := (padRows ctx).read
  let d := Carry.shared ctx
  let plan := carryPlan d lo.tail
  let g := Tables.compact ctx
  let pages := Packed674.Columns14.preparedPages g pads
  (∑ k : Fin 32,
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    let x := term.2
    let plane := m2B (m2B (digitPair 8 x.planePoint lo) x.fixed)
      (dotGFArr x.weights d.plane 0 0 64)
    let states := make x.bottom.point x.top.point
    term.1 * (Tables.lanes x.cols.1 lo states.1 (some (read ctx pads pages factor top (fastCarry plan (cache k) ctx g.digits)).read) +
      x.a * endpointPrepared g x.cols.2 true x.top.point lo ctx states.2 pads d + x.c * plane)) +
    scalar

-- The main path uses a function over pages. Only the exceptional paths
-- of the previous kernels need the original array.
def contract (scalar : FE2) (cache : Fin 32 → CarryRow) (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals : Array FE2) (read : Pages) : FE2 :=
  let tile := (Packed674.Columns14.tileCache (tileAt ls vals)).read
  let f := sumRangeFE2 8 (fun j => ls (2*j))
  if Packed674.Columns14.pairsOK tile f then
    let ctx : DotContext := ⟨(eqTable lo.tail).read,read⟩
    if (List.range 150).all (fun l => ctx.page (20*l+19) == m2B (top 3) (tile (5*l+4))) then
      let tiles := Packed674.Columns14.rows3 tile
      jointWith scalar cache top r t lo ctx fun u v =>
        ((Packed674.Columns14.groupedGather f top tiles u lo.tail ctx).read, (Packed674.Columns14.groupedGather f top tiles v lo.tail ctx).read)
    else factorWith r t lo ls top vals (routedProducts routes ls top vals)
  else fastFactorWith2 r t lo ls top vals (routedProducts routes ls top vals)

open private Packed674.Columns14.LaneState Packed674.Columns14.stagedRead
  Packed674.Columns14.stagedRead_eq Packed674.Columns14.stagedGather
  Packed674.Columns14.stagedLanes Packed674.Columns14.stagedLanes_eq from SpeedLanes4

private def renderLanes (make : List FE2 → List FE2 → Packed674.Columns14.LaneState × Packed674.Columns14.LaneState)
    : List FE2 → List FE2 → Pages × Pages := fun u v =>
  let p := make u v
  (Packed674.Columns14.stagedRead p.1,Packed674.Columns14.stagedRead p.2)

private theorem renderLanes_eq (make : List FE2 → List FE2 → Packed674.Columns14.LaneState × Packed674.Columns14.LaneState) :
    renderLanes make = fun u v => (Packed674.Columns14.stagedRead (make u v).1,Packed674.Columns14.stagedRead (make u v).2) := by
  rfl

open StrideRank in
private def stagedJoint (scalar : FE2) (cache : Fin 32 → CarryRow) (top : Pages) (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ctx : DotContext) (make : List FE2 → List FE2 → Packed674.Columns14.LaneState × Packed674.Columns14.LaneState) : FE2 :=
  if !compatible ctx top then Packed674.Columns14.runCarryTables r t lo ctx (renderLanes make) else
  let factor := cols ctx
  let pads := (padRows ctx).read
  let d := Carry.shared ctx
  let plan := carryPlan d lo.tail
  let g := Tables.compact ctx
  let pages := Packed674.Columns14.preparedPages g pads
  (∑ k : Fin 32,
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    let x := term.2
    let plane := m2B (m2B (digitPair 8 x.planePoint lo) x.fixed)
      (dotGFArr x.weights d.plane 0 0 64)
    let states := make x.bottom.point x.top.point
    term.1 * (Packed674.Columns14.stagedLanes x.cols.1 lo states.1 (some (read ctx pads pages factor top (fastCarry plan (cache k) ctx g.digits)).read) +
      x.a * Packed674.Columns14.stagedLanes x.cols.2 lo states.2 none + x.c * plane)) +
    scalar

private theorem stagedJoint_eq (scalar : FE2) (cache : Fin 32 → CarryRow) (top : Pages)
    (r : Packed674.Compact.Result) (t : Tables.Ready) (lo : List FE2) (ctx : DotContext)
    (make : List FE2 → List FE2 → Packed674.Columns14.LaneState × Packed674.Columns14.LaneState) :
    stagedJoint scalar cache top r t lo ctx make =
      jointWith scalar cache top r t lo ctx (renderLanes make) := by
  simp only [stagedJoint,jointWith,renderLanes,Packed674.Columns14.stagedLanes_eq,endpointPrepared,↓reduceIte]

private def stagedContract (scalar : FE2) (cache : Fin 32 → CarryRow) (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals : Array FE2) (read : Pages) : FE2 :=
  let tile := (Packed674.Columns14.tileCache (tileAt ls vals)).read
  let f := sumRangeFE2 8 (fun j => ls (2*j))
  if Packed674.Columns14.pairsOK tile f then
    let ctx : DotContext := ⟨(eqTable lo.tail).read,read⟩
    if (List.range 150).all (fun l => ctx.page (20*l+19) == m2B (top 3) (tile (5*l+4))) then
      let tiles := Packed674.Columns14.rows3 tile
      stagedJoint scalar cache top r t lo ctx fun u v =>
        (Packed674.Columns14.stagedGather f top tiles u lo.tail ctx, Packed674.Columns14.stagedGather f top tiles v lo.tail ctx)
    else factorWith r t lo ls top vals (routedProducts routes ls top vals)
  else fastFactorWith2 r t lo ls top vals (routedProducts routes ls top vals)

private theorem stagedContract_eq (scalar : FE2) (cache : Fin 32 → CarryRow)
    (r : Packed674.Compact.Result) (t : Tables.Ready) (lo : List FE2)
    (ls top : Pages) (vals : Array FE2) (read : Pages) :
    stagedContract scalar cache r t lo ls top vals read =
      contract scalar cache r t lo ls top vals read := by
  simp only [stagedContract,contract,stagedJoint_eq,renderLanes_eq,Packed674.Columns14.stagedRead_eq]

def face (low : Chunk) (pages : Pages) (bank : Array FE2) : Nat → FE2 :=
  fun a =>
    if low.radix = 256 ∧ a%128 < 127 then
      m2B (bank.getD (a%128) 0) (pages (3072+a/128))
    else
      -- Includes the carry into the next page, and short challenge lists.
      let limb := fun i => m2B (low.weights.getD (i%low.radix) 0) (pages (i/256))
      let word := fun t =>
        let i := 2*(393216+t)
        limb i + m2B (FE2.ofK FK.x) (limb (i+1))
      word a + m2B yUnit (word (a+1))

def link (extra : Extra) (k : Nat) (low : Chunk) (pages : Pages) : FE2 := Id.run do
  let bank := faceBank low
  let limb := fun i => m2B (low.weights.getD (i%low.radix) 0) (pages (i/256))
  let mut v : FE2 := 0
  for (a,c) in extra.terms do
    v := v + m2B c (face low pages bank a)
  for (i,c) in extra.raw do
    v := v + m2B c (limb i)
  return twist ((4-k)%4) v

def boundedLink (extra : Extra) (k : Nat) (low : Chunk) (p : Pages) :=
  link extra k low (fun j => if j < 8192 then p j else 0)

def evaluate (r : Packed674.Compact.Result) (extra : Extra) (eq : Equation) : FE2 :=
  let ws := eq.alphas.toList
  let cols := lookupBank (fastRows r.sp)
  let ready := fastBuild r.sp r.wire r.μ r.state.weights cols
  let cache := (reuse ready).read
  let sc := (pack (high (r.wire.ry.drop 7)).read).read
  BEEP.sumFour (fun k =>
    let lo := (lowPoint ws).map (FaceTwist.applyTwist k)
    let ls := (eqTable ((ws.take 4).map (FaceTwist.applyTwist k))).read
    let top := (eqTable ((ws.drop 10).map (FaceTwist.applyTwist k))).read
    let vals := eq.poly.map (FaceTwist.applyTwist k)
    let pages := (schedule (code routes) ls top vals).read
    let scalar := wire (windows4 sc (r.wire.ry.drop 7) ls top vals pages).read
      r.wire ⟨(eqTable lo.tail).read,pages⟩ lo
    FaceTwist.applyTwist ((4-k)%4) (stagedContract scalar cache r ready lo ls top vals pages) +
      boundedLink extra k (chunk lo) pages)
    eq.lambda dualCoordinates.2.2

private theorem link_eq (extra : Extra) (k : Nat) (low : Chunk) (a : Array FE2) :
    link extra k low (fun i => a.getD i 0) = extraPart extra k low a := by
  unfold link extraPart face readFace
  rfl

private theorem contract_eq (sc : ScalarRank.Window) (cache : Fin 32 → CarryRow)
    (r : Packed674.Compact.Result) (t : Ready) (lo : List FE2) (ls top : Pages) (vals : Array FE2) :
    contract (ScalarRank.scalar sc r.wire ⟨(eqTable lo.tail).read,
      fun i => (routedProducts routes ls top vals).getD (i%8192) 0⟩ lo) cache r t lo ls top vals
      (fun i => (routedProducts routes ls top vals).getD (i%8192) 0) =
    strideFactor sc cache r t lo ls top vals (routedProducts routes ls top vals) := by
  unfold contract strideFactor jointWith StrideRank.joint
  rw [tileAt_eq]

private theorem bounds (a : Array FE2) (ha : a.size = 8192) :
    (fun j => if j < 8192 then a.getD (j%8192) 0 else 0) = fun j => a.getD j 0 := by
  funext j
  split
  · rename_i h; rw [Nat.mod_eq_of_lt h]
  · rename_i h
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (show a.size ≤ j by omega)]
    rfl

private theorem form (cache : Fin 32 → CarryRow)
    (r : Packed674.Compact.Result) (t : Ready) (lo : List FE2) (ls top : Pages) (vals : Array FE2)
    (extra : Extra) (k : Nat) (p : Pages) (hp : p = fun i => (routedProducts routes ls top vals).getD (i%8192) 0) :
    FaceTwist.applyTwist ((4-k)%4) (contract
      (wire (windows4 (pack (high (r.wire.ry.drop 7)).read).read (r.wire.ry.drop 7) ls top vals p).read
        r.wire ⟨(eqTable lo.tail).read,p⟩ lo) cache r t lo ls top vals p) +
      link extra k (chunk lo) (fun j => if j < 8192 then p j else 0) =
    FaceTwist.applyTwist ((4-k)%4) (strideFactor (ScalarRank.plan r.wire).read cache r t lo ls top vals (routedProducts routes ls top vals)) +
      extraPart extra k (chunk lo) (routedProducts routes ls top vals) := by
  rw [wire_eq _ _ _ _ _ _ _ hp]
  subst p
  have sz (rt : Array (Option Nat)) : (routedProducts rt ls top vals).size = 8192 := by
    unfold routedProducts
    exact Array.size_ofFn ..
  rw [contract_eq, bounds _ (sz routes),link_eq]

theorem evaluate_eq (r : Packed674.Compact.Result) (extra : Extra) (eq : Equation) :
    evaluate r extra eq = together r extra eq := by
  unfold evaluate together
  simp only [stagedContract_eq]
  refine congrArg (fun f => BEEP.sumFour f eq.lambda dualCoordinates.2.2) ?_
  funext k
  exact form _ _ _ _ _ _ _ _ _ _ (schedule_eq routes _ _ _)

end Packed674.Columns14.Internal.Lowered
