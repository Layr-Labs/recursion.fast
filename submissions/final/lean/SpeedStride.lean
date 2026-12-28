import SpeedScalar
import SpeedLanes4
import SpeedCarry
import SpeedLanes3

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
open private Packed674.Columns14.carryPages Packed674.Columns14.carryWeights
  Packed674.Columns14.preparedPages Packed674.Columns14.carryRead
  Packed674.Columns14.carryRead_eq Packed674.Columns14.runCarryTables
  Packed674.Columns14.carryEndpoint from SpeedLanes2
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace StrideRank

-- The 25 lane windows start one page before a tile boundary. All
-- conjugates share their 25 by 5 right factor for a given twist.
def page (ctx : DotContext) (l i : Nat) := ctx.page (2499+20*l+i)
def groups (ctx : DotContext) (l j : Nat) :=
  let p := page ctx l
  let i := 1+4*j
  p i + p (i+1) + p (i+2) + p (i+3)

def compatible (ctx : DotContext) (top : Pages) :=
  (List.range 25).all fun l => (List.range 4).all fun j =>
    let t := groups ctx l j
    (List.range 4).all fun i => page ctx l (1+4*j+i) == m2B (top i) t

def weight (x : Input) (i : Nat) :=
  (if i < 16 then m2B x.c0 (x.v i) else 0) +
  (if i = 0 then 0 else m2B x.c1 (x.v (i-1)))

def row (x : Input) (top : Pages) (i : Nat) :=
  if i = 0 then weight x 0
  else sumRangeFE2 4 fun b => m2B (weight x (1+4*(i-1)+b)) (top b)

def col (ctx : DotContext) (l i : Nat) :=
  if i = 0 then page ctx l 0 else groups ctx l (i-1)

def cols (ctx : DotContext) := prepareGather 125 (fun j => col ctx (j/5) (j%5))

theorem dot (ctx : DotContext) (top : Pages) (x : Input) (l : Nat) (hl : l < 25)
    (ok : compatible ctx top = true) (hw : x.weights = Strides.weights x.v x.c0 x.c1) :
    dotGFArr (prepareGather 5 (row x top)) (cols ctx) 0 (5*l) 5 =
    Strides.cont x.weights (Strides.band ctx) x.v ctx x.c0 x.c1 (2499+20*l) := by
  simp only [compatible,List.all_eq_true,List.mem_range,beq_iff_eq,m2B_mul] at ok
  rw [Strides.cont,ite_eq_left (by omega),hw,Strides.weights,Strides.band,cols,
    gather_sum _ _ _ _ _ _ _ (by decide) (by omega),
    gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
  have split (f : Nat → FE2) : ∑ i ∈ range 17, f i =
      f 0 + ∑ j ∈ range 4, ∑ i ∈ range 4, f (1+4*j+i) := by
    norm_num [sum_range_succ]
    abel
  rw [split,show 5 = 4+1 by rfl] -- simplify the five summands separately
  simp only [Nat.zero_add,show 2499+20*l-2499 = 20*l by omega,← Nat.add_assoc]
  rw [sum_range_succ']
  rw [add_comm,show 4+1 = (5:Nat) by rfl,show (5*l+0)/5=l by omega,show (5*l+0)%5=0 by omega]
  refine congrArg₂ (· + ·) (by simp only [row,col,weight,page,↓reduceIte]) ?_
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [show (5*l+(j+1))/5 = l by omega,show (5*l+(j+1))%5 = j+1 by omega]
  simp only [row,col,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,sumRangeFE2_eq,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := ok l hl j hj i (mem_range.mp hi)
  simp only [page,← Nat.add_assoc] at h
  simp only [h,m2B_mul,weight,mul_assoc]

def read (ctx : DotContext) (pads : Nat → Nat → FE2) (pages factor : Array GatherFactor)
    (top : Pages) (x : Input) : Built Pages :=
  let w := prepareGather 12 (Packed674.Columns14.carryWeights x)
  let a := prepareGather 5 (row x top)
  ⟨fun l => if l < 25 then
    dotGFArr a factor 0 (5*l) 5 + dotGFArr w pages 0 (12*l) (if l < 17 then 12 else 4) +
      (if l < 17 then x.msg l else 0)
  else x.get (Tables.compact ctx) pads l⟩

theorem read_eq (ctx : DotContext) (pads : Nat → Nat → FE2) (pages : Array GatherFactor)
    (top : Pages) (x : Input) (ok : compatible ctx top = true)
    (hw : x.weights = Strides.weights x.v x.c0 x.c1) :
    (read ctx pads pages (cols ctx) top x).read =
      (Packed674.Columns14.carryRead (Tables.compact ctx) pads pages x).read := by
  funext l
  simp only [read,Packed674.Columns14.carryRead]
  split
  · rw [dot ctx top x l (by assumption) ok hw,
      show (yAddr 0 l - 1)/128 = 2499+20*l by unfold yAddr rows states; omega]
    rfl
  · rfl

theorem weights (d : Carry.Shared) (r lo : List FE2) (ctx : DotContext) (digits : Array GatherFactor) :
    let x := Carry.build d r lo ctx digits
    x.weights = Strides.weights x.v x.c0 x.c1 := by
  unfold Carry.build
  split <;> rfl

def joint (sc : ScalarRank.Window) (cache : Fin 32 → CarryRow) (top : Pages) (r : Packed674.Compact.Result) (t : Tables.Ready)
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
    ScalarRank.scalar sc r.wire ctx lo

theorem joint_eq (top : Pages) (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ctx : DotContext) (make : List FE2 → List FE2 → Pages × Pages) :
    joint (ScalarRank.plan r.wire).read (carryRows t).read top r t lo ctx make = Packed674.Columns14.runCarryTables r t lo ctx make := by
  unfold joint
  split
  · rfl
  · rename_i h
    simp only [Bool.not_eq_true', Bool.not_eq_false] at h
    simp only [ScalarRank.scalar_eq,carryRows_eq,fastCarry_eq,Packed674.Columns14.runCarryTables,Packed674.Columns14.carryEndpoint,read_eq _ _ _ _ _ h (weights ..)]

end StrideRank

open private Packed674.Columns14.tileCache Packed674.Columns14.pairsOK from SpeedLanes3
open private Packed674.Columns14.rows3 Packed674.Columns14.groupedGather from SpeedLanes4

def strideFactor (sc : ScalarRank.Window) (cache : Fin 32 → CarryRow) (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) : FE2 :=
  let tile := (Packed674.Columns14.tileCache (tileWeight ls vals)).read
  let f := sumRangeFE2 8 (fun j => ls (2*j))
  if Packed674.Columns14.pairsOK tile f then
    let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
    if (List.range 150).all (fun l => ctx.page (20*l+19) == m2B (top 3) (tile (5*l+4))) then
      let tiles := Packed674.Columns14.rows3 tile
      StrideRank.joint sc cache top r t lo ctx fun u v =>
        ((Packed674.Columns14.groupedGather f top tiles u lo.tail ctx).read, (Packed674.Columns14.groupedGather f top tiles v lo.tail ctx).read)
    else factorWith r t lo ls top vals p
  else fastFactorWith2 r t lo ls top vals p

theorem strideFactor_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) :
    strideFactor (ScalarRank.plan r.wire).read (carryRows t).read r t lo ls top vals p = factorWith r t lo ls top vals p := by
  rw [← fastFactorWith4_eq]
  simp only [strideFactor,fastFactorWith4,StrideRank.joint_eq]

end Packed674.Columns14
