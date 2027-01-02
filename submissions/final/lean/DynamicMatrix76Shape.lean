import DynamicMatrix76Uniform
import DynamicMatrix76Labels
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Shape
structure Pins where
  word : Coeff → FK
  addr : Offset → Nat
def pins (a b : Array Nat) : Pins := ⟨Coeff.read a b,Offset.read a b⟩
def blank : Pins := ⟨fun _ => 0,fun _ => 0⟩
inductive Tag where
  | fixed : Row → Tag
  | digest : Addr → Coeff → Tag
  | route : Addr → Nat → Offset → Tag
  | linear : List Addr → Coeff → Bool → Tag
def read (s : Pins) : Tag → Row
  | .fixed r => r
  | .digest a c => ⟨.lin 0 (s.word c),.K,[a,a]⟩
  | .route a y j => ⟨.lin 1 0,.K,[a,(kc (y+s.addr j)).addr]⟩
  | .linear xs c h => ⟨.e2 (.lin (s.word c) 0 0) h,.K,xs⟩
abbrev Batch := List Nat × List Tag
def block (s : Pins) (b : Batch) : Block := ⟨b.1,b.2.map (read s)⟩
def program (s : Pins) (nK nE : Nat) (bs : List Batch) : Program :=
  let qs := bs.map (block s)
  ⟨nK,nE,qs,(List.range qs.length).filter fun b => (qs.getD b default).dims.isEmpty⟩
variable (s : Pins)
theorem writes (r : Tag) : (read s r).writes = (read blank r).writes := by cases r <;> rfl
theorem weight (τ : Ty) (r : Tag) : Row.w τ (read s r) = Row.w τ (read blank r) := by
  simp only [Row.w,writes s]
theorem con (r : Tag) : Row.isCon (read s r) = Row.isCon (read blank r) := by
  cases r with
  | linear _ _ h => cases h <;> rfl
  | _ => rfl
theorem src (r : Tag) (n m : Nat) (v : CSrc) :
    srcOk (read s r) n m v = srcOk (read blank r) n m v := by
  cases r <;> cases v <;> rfl
theorem tw (b : Batch) (τ : Ty) : (block s b).tw τ = (block blank b).tw τ := by
  simp only [block,Block.tw,List.map_map,Function.comp_def,weight s]
theorem constraints (b : Batch) : nCon (block s b) = nCon (block blank b) := by
  simp only [nCon,block,List.filter_map,List.length_map,Function.comp_def,con s]
theorem tpl (n m : Nat) (rs : List Tag) (cs : List (Option Nat)) (ks es : List CSrc) (u : Nat) :
    tplOk n m (rs.map (read s)) cs ks es u = tplOk n m (rs.map (read blank)) cs ks es u := by
  induction rs generalizing cs ks es u with
  | nil => rfl
  | cons r rs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [List.map_cons,tplOk,writes s,con s,src s,ih]
theorem validBlocks (n : Nat) (xs : List XChunk) (a k e : Nat) (ls : List BLay) (bs : List Batch) :
    blocksOk n xs a k e ls (bs.map (block s)) = blocksOk n xs a k e ls (bs.map (block blank)) := by
  induction bs generalizing ls a k e with
  | nil => rfl
  | cons b bs ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      have dims : (block s b).dims = (block blank b).dims := rfl
      have size : (block s b).size = (block blank b).size := rfl
      have rows : ∀ x y z u, tplOk (block blank b).size n (block s b).tpl x y z u =
          tplOk (block blank b).size n (block blank b).tpl x y z u := tpl s _ _ _
      simp only [List.map_cons,blocksOk,dims,size,tw s,constraints s,rows,ih]
private theorem cstRow (r : Tag) (f : Addr → Bool) :
    ((read s r).op.kind != .loadE || (read s r).args.all f) =
    ((read blank r).op.kind != .loadE || (read blank r).args.all f) := by
  cases r <;> rfl
theorem constants (ly : Lay) (bs : List Batch) :
    cstOk ly.cst ly.nInK ly.blocks (bs.map (block s)) =
      cstOk ly.cst ly.nInK ly.blocks (bs.map (block blank)) := by
  simp only [cstOk,List.all_map,Function.comp_def,block,cstRow s]
theorem layout (ly : Lay) (nK nE : Nat) (bs : List Batch)
    (ok : ly.Ok (program blank nK nE bs)) : ly.Ok (program s nK nE bs) := by
  simp only [Lay.Ok,Lay.okB,program,List.length_map,validBlocks s,constants s] at *
  exact ok
end Shape
end Trial.Entry.DynamicMatrix.Child
