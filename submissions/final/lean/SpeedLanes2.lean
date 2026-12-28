import SpeedLanes

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
open private Packed674.Columns14.mergedGather from SpeedLanes
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- The page side is independent of the conjugate. Keep the four terms used
-- by every lane first, followed by padding and signature for the first 17.
private def carryPages (g : Prepared) (pads : Nat → Nat → FE2) (l i : Nat) : FE2 :=
  let a := yAddr 0 l - 1
  if i = 0 then m2B (g.ctx.low a) (g.ctx.page (a/128))
  else if i = 1 then g.ctx.page (a/128+16)
  else if i = 2 then g.ctx.page (a/128+17)
  else if i = 3 then g.ctx.page (a/128+20)
  else if i < 8 then pads l (i-4)
  else g.ctx.page (7936+4*l+(i-8))

private def carryWeights (x : Input) (i : Nat) : FE2 :=
  if i = 0 then -x.w0 else if i = 1 then x.v0 else if i = 2 then x.v1 else if i = 3 then x.v2
  else if i < 8 then x.pad (i-4) else x.sig.getD (i-8) 0

private def preparedPages (g : Prepared) (pads : Nat → Nat → FE2) :=
  prepareGather 300 (fun i => carryPages g pads (i/12) (i%12))

private def carryRead (g : Prepared) (pads : Nat → Nat → FE2) (pages : Array GatherFactor)
    (x : Input) : Built Pages :=
  let w := prepareGather 12 (carryWeights x)
  ⟨fun l => if l < 25 then
    let a := yAddr 0 l - 1
    let cont := Strides.cont x.weights g.rows x.v g.ctx x.c0 x.c1 (a/128)
    cont + dotGFArr w pages 0 (12*l) (if l < 17 then 12 else 4) + (if l < 17 then x.msg l else 0)
  else x.get g pads l⟩

private theorem carry_dot (g : Prepared) (pads : Nat → Nat → FE2) (x : Input)
    (l : Nat) (hl : l < 25) (n : Nat) (hn : n ≤ 12) :
    dotGFArr (prepareGather 12 (carryWeights x)) (preparedPages g pads) 0 (12*l) n =
      ∑ i ∈ range n, carryWeights x i * carryPages g pads l i := by
  rw [preparedPages,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [Nat.zero_add,show (12*l+i)/12=l by omega,show (12*l+i)%12=i by omega]

private theorem carryRead_eq (g : Prepared) (pads : Nat → Nat → FE2) (x : Input) :
    (carryRead g pads (preparedPages g pads) x).read = x.get g pads := by
  funext l
  simp only [carryRead]
  split
  · rename_i hl
    rw [carry_dot g pads x l hl _ (by split <;> decide)]
    by_cases h : l < 17
    · simp only [h, ↓reduceIte,Input.get,fourTerms,sumRangeFE2_eq,m2B_mul,sub_eq_add_neg]
      norm_num [sum_range_succ,carryWeights,carryPages,m2B_mul,neg_mul]
      abel
    · simp only [h, ↓reduceIte,Input.get,m2B_mul,sub_eq_add_neg]
      norm_num [sum_range_succ,carryWeights,carryPages,m2B_mul,neg_mul]
      abel
  · rfl

private def carryEndpoint (g : Prepared) (col : LaneRow) (r lo : List FE2) (ctx : DotContext)
    (state : Pages) (pads : Nat → Nat → FE2) (d : Carry.Shared) (pages : Array GatherFactor) :=
  let x := Carry.build d r lo.tail ctx g.digits
  Tables.lanes col lo state (some (carryRead g pads pages x).read)

private theorem carryEndpoint_eq (g : Prepared) (col : LaneRow) (r lo : List FE2) (ctx : DotContext)
    (state : Pages) (pads : Nat → Nat → FE2) (d : Carry.Shared) :
    carryEndpoint g col r lo ctx state pads d (preparedPages g pads) =
      endpointPrepared g col false r lo ctx state pads d := by
  simp only [carryEndpoint,carryRead_eq,endpointPrepared, Bool.false_eq_true,↓reduceIte]

private def runCarryTables (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ctx : DotContext) (make : List FE2 → List FE2 → Pages × Pages) : FE2 :=
  let pads := (padRows ctx).read
  let d := Carry.shared ctx
  let g := Tables.compact ctx
  let pages := preparedPages g pads
  (∑ k : Fin 32,
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    let x := term.2
    let plane := m2B (m2B (digitPair 8 x.planePoint lo) x.fixed)
      (dotGFArr x.weights d.plane 0 0 64)
    let states := make x.bottom.point x.top.point
    term.1 * (carryEndpoint g x.cols.1 x.bottom.point lo ctx states.1 pads d pages +
      x.a * endpointPrepared g x.cols.2 true x.top.point lo ctx states.2 pads d + x.c * plane)) +
    Tables.scalar r.wire ctx lo

private theorem runCarryTables_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ctx : DotContext) (make : List FE2 → List FE2 → Pages × Pages) :
    runCarryTables r t lo ctx make = runTables r t lo ctx make := by
  simp only [runCarryTables,carryEndpoint_eq,runTables]

def fastFactorWith2 (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) : FE2 :=
  let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
  let tile := tileWeight ls vals
  if (List.range 150).all (fun l => ctx.page (20*l+19) == m2B (top 3) (tile (5*l+4))) then
    let tiles := prepareGather 750 tile
    runCarryTables r t lo ctx fun u v =>
      ((Packed674.Columns14.mergedGather top tiles u lo.tail ctx).read, (Packed674.Columns14.mergedGather top tiles v lo.tail ctx).read)
  else factorWith r t lo ls top vals p

theorem fastFactorWith2_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) :
    fastFactorWith2 r t lo ls top vals p = factorWith r t lo ls top vals p := by
  rw [← fastFactorWith_eq]
  simp only [fastFactorWith2,fastFactorWith,runCarryTables_eq]

end Packed674.Columns14
