import GuardRead76Linear
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm6 Lvm6.Node.Asm Lvm6.Ty Lvm6.Node.Dep
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace ReadGuard
def inst (ly : Lay) (q : Program) : TInst6 := {tiOf ly with Q := q}
variable (s : Pins) (ok : distinct = true)
include ok
private theorem row_eq (ly : Lay) (q q' : Program) (cs : Nat → Option FK)
    (wk : Nat → Nat) (cK : Nat) (B : Batch) (b : Nat) (Bq : Batch)
    (st tW twq : Nat) (r : Tag) (t : Nat) :
    rdRowP (inst ly q) cs wk cK (block s B) b (block s Bq) st tW twq (read s r) t =
    rdRowP (inst ly q') cs wk cK (block blank B) b (block blank Bq) st tW twq (read blank r) t := by
  cases r with
  | fixed r =>
    have size : (block s B).size = (block blank B).size := rfl
    have dims : (block s B).dims = (block blank B).dims := rfl
    simp only [rdRowP,read,rank_eq s,inst,rdReaddP,aliasInstP,size,dims,linear_eq s ok]
  | _ => rfl
private theorem block_eq (ly : Lay) (q q' : Program) (cs : Nat → Option FK)
    (wk : Nat → Nat) (cK : Nat) (B : Batch) (b : Nat) (Bq : Batch)
    (st tW twq : Nat) :
    rdBlkP (inst ly q) cs wk cK (block s B) b (block s Bq) st tW twq =
    rdBlkP (inst ly q') cs wk cK (block blank B) b (block blank Bq) st tW twq := by
  have tpl (z : Pins) : (block z B).tpl = B.2.map (read z) := rfl
  simp only [rdBlkP,tpl,List.zipIdx_map,List.all_map,Function.comp_def,Prod.map]
  exact congrArg (B.2.zipIdx.all) (funext fun x =>
    row_eq s ok ly q q' cs wk cK B b Bq st tW twq x.1 x.2)
theorem readd_eq (ly : Lay) (nk ne : Nat) (bs : List Batch) :
    readdChk6F (inst ly (program s nk ne bs)) =
    readdChk6F (inst ly (program blank nk ne bs)) := by
  have blocks (z : Pins) : (program z nk ne bs).blocks = bs.map (block z) := rfl
  have q (z : Pins) : (inst ly (program z nk ne bs)).Q = program z nk ne bs := rfl
  have cells : (program s nk ne bs).cells .K = (program blank nk ne bs).cells .K := by
    have len (z : Pins) : (program z nk ne bs).blocks.length = bs.length := List.length_map _
    simp only [Program.cells,len,start s]
  rw [readdChk6F_eq,readdChkP_orig,readdChkP_orig]
  simp only [readdChkP,blocks,List.zipIdx_map,List.all_map,Function.comp_def,Prod.map,
    q,cells,batch s,batch blank,start s,tw s]
  apply all_congr_mem
  intro x _
  exact block_eq s ok ly _ _ _ _ _ _ _ _ _ _ _
end ReadGuard
end Trial.Entry.DynamicMatrix.Child.Shape
