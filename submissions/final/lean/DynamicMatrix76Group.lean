import DynamicMatrix76Shape
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Shape
inductive Part where
  | row : Tag → Part
  | blk : Block → Part
def static : Seg → Part
  | .row r => .row (.fixed r)
  | .blk b => .blk b
def emit (s : Pins) : Part → Seg
  | .row t => .row (read s t)
  | .blk b => .blk b
def close (g : List Tag × Nat × List Batch) : List Batch :=
  if g.1.isEmpty then g.2.2 else ([],g.1) :: g.2.2
def step : Part → List Tag × Nat × List Batch → List Tag × Nat × List Batch
  | .row t,g =>
    if decide (glueCap ≤ g.2.1) then ([t],1,close g)
    else (t :: g.1,g.2.1+1,g.2.2)
  | .blk b,g => ([],0,(b.dims,b.tpl.map Tag.fixed) :: close g)
def batches (xs : List Part) : List Batch := close (xs.foldr step ([],0,[]))
variable (s : Pins)
theorem static_ok (x : Seg) : emit s (static x) = x := by cases x <;> rfl
theorem advance (p : Ptr) (xs : List Part) :
    p.adv (xs.map (emit s)) = p.adv (xs.map (emit blank)) := by
  have same (t : Ty) (x : Part) : Seg.w t (emit s x) = Seg.w t (emit blank x) := by
    cases x with
    | blk => rfl
    | row r => exact weight s t r
  simp only [Ptr.adv,segsW_eq_sum,List.map_map,Function.comp_def,same]
private def packed (s : Pins) (g : List Tag × Nat × List Batch) :=
  (g.1.map (read s),g.2.1,g.2.2.map (block s))
private theorem fixedBlock (b : Block) : block s (b.dims,b.tpl.map Tag.fixed) = b := by
  simp [block,List.map_map,Function.comp_def,read]
private theorem step_ok (x : Part) (g : List Tag × Nat × List Batch) :
    Lvm.VF.gStepN (emit s x) (packed s g) = packed s (step x g) := by
  cases x <;> simp only [Lvm.VF.gStepN,step,emit,packed,close,List.isEmpty_map] <;>
    split_ifs <;> simp only [List.map_cons,List.map_nil,fixedBlock] <;> rfl
private theorem fold_ok (xs : List Part) :
    (xs.map (emit s)).foldr Lvm.VF.gStepN ([],0,[]) = packed s (xs.foldr step ([],0,[])) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih,step_ok]
theorem group_ok (xs : List Part) :
    Lvm.VF.groupF (xs.map (emit s)) = (batches xs).map (block s) := by
  simp only [Lvm.VF.groupF,List.foldr_toArray,fold_ok,packed,List.isEmpty_map,batches,close]
  split <;> rfl
end Shape
end Trial.Entry.DynamicMatrix.Child
