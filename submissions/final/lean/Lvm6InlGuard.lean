import Lvm6NodeAsmChk
import LvmWiring
-- New for v4c R2 (2026-12-16): `inlGuardB`, the inline set's hygiene check at start-up (no proof depends on it).


set_option autoImplicit false
namespace Lvm6.Inl
open Lvm Lvm.Loop Lvm.Typed
def inlMark (inl:List (ℕ × ℕ × Bool)):Array Bool :=
  inl.foldl (fun a it ↦ a.set! it.2.1 true)
    (Array.replicate (inl.foldl (fun m it ↦ max m (it.2.1 + 1)) 0) false)
def protOkB (Q:Program) (lay:Lay) (mk:Array Bool):Bool :=
  let F:=K.FL.ofLay Q lay
  let free:ℕ→Bool:=fun w ↦ !mk.getD w false
  let cellFree:Ty→ℕ→Bool:=fun τ n ↦ (F.cellEntsF τ n 1).all fun p ↦ free p.1
  let loadFree:List ℕ→List CSrc→Bool:=fun dims srcs ↦ srcs.all fun s ↦
    match s with
    | .load args => (List.range (2 ^ dims.sum)).all fun jf ↦
        args.all fun a ↦ cellFree a.ty (a.at (unflat dims jf))
    | .alias tgt => tgt.all fun t ↦ free (F.wordD .K t 0)
    | .slot _ => true
  free 0 &&
    (Q.blocks.all fun B ↦ B.tpl.all fun r ↦
      match r.op with
      | .readd _ _ => (List.range B.size).all fun jf ↦
          let a:=r.args.getD 0 default
          cellFree a.ty (a.at (unflat B.dims jf))
      | _ => true) &&
    (lay.blocks.all fun B ↦ loadFree B.dims B.srcK && loadFree B.dims B.srcE) &&
    (lay.aux.all fun b ↦ b.rows.all fun r ↦ r.ops.all fun op ↦
      match op.2.1 with
      | .word base stride => (List.range (2 ^ b.l)).all fun j ↦ free (base + stride * j)
      | .cell a => (List.range (2 ^ b.l)).all fun j ↦ cellFree a.ty (a.at [j])
      | .one => true)
def inlGuardB (Q:Program) (lay:Lay):Bool :=
  match lay.inl with
  | [] => true
  | inl => protOkB Q lay (inlMark inl)
end Lvm6.Inl
