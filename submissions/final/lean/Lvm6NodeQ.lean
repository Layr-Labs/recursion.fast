import Lvm6QDCompose
import Lvm6QKTree
import Lvm6QKLink
import Lvm6QCWhir
import Lvm6NodeStmt
set_option autoImplicit false
namespace Lvm6.Node
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Q (eLane6)
open Lvm6.QK
open Lvm6.QD
open Lvm6.Ty (TInst6 typedProgE typedClaimsE phiVarsE PhiQE)
open Lvm6.K (treeProg)
open Lvm6.KB (spCaller6Multi spItemsB)
def pendL (L:List V.Lev):List V.Item→ℕ→ℕ
  | [],n => n
  | .E k :: r,n => pendL L r (n + 2 * k)
  | .K k :: r,n => pendL L r (n + k)
  | .cap i :: r,n => pendL L r (n + 4 * 2 ^ (L.getD i default).lv)
  | _ :: r,_ => pendL L r 0
def partLane (pre:List V.Item):ℕ :=
  eLane6 P6 (2 + V.queriesOf P17.levs pre) + 5 + pendL P17.levs pre 0
def aTree:ℕ:=partLane P17.commitPart
def aSp:ℕ:=partLane (P17.commitPart ++ P17.treePart)
def aLink:ℕ:=layEnd (spItemsB 12) aSp
def aTy:ℕ:=partLane (P17.commitPart ++ P17.treePart ++ P17.spongePart)
structure NodeOutE where
  tree:TreeOutC
  sp:SpOutC
  link:LinkOutC
  ty:TyOutC
def node6E (Ti:TInst6) (pubC:ℕ→Cell) (ain:List C2) (yIn:C2) (own:List C2) (ownY:C2)
    (gate:Cell):BM NodeOutE :=
  treeG6 18 aTree gate >>= fun t ↦ spG6Multi 12 aSp gate >>= fun s ↦
    ksLinkG6 12 10 3021 3471 3936 aLink gate >>= fun l ↦
      ty6 Ti pubC ain yIn own ownY aTy gate >>= fun y ↦ pure ⟨t,s,l,y⟩
variable {c:Ctx} {M:Mem}
theorem node6E_har (Ti:TInst6) (hok:Ti.Ok) (hlay:TyLayOk Ti) (L:Lvm.M3.Lay) (pubC:ℕ→Cell)
    (ain:List C2) (yIn:C2) (own:List C2) (ownY:C2) (hain:ain.length=phiVarsE)
    (hown:own.length=phiVarsE) (gate:Cell) (hg:gate.val M=1) :
    HsA c M (node6E Ti pubC ain yIn own ownY gate) fun o ↦
      Runs M (layItems (treeItems 18) aTree) (treeProg 18) (TreeRep M o.tree) ∧
      Runs M (layItems (spItemsB 12) aSp) (spCaller6Multi 12) (SpRep M o.sp) ∧
      Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 3021 3471 3936)) (LinkRep M o.link) ∧
      (accOut6 (ain.map (ev2 M),ev2 M yIn) (gdraws M (aA aTy) 2) ((o.ty.zero.rx ++ o.ty.wire.ry).map (ev2 M))
          (scal M (aA aTy + 20) (phiVarsE + 1)) (ev2 M (ld2 (aA aTy + 20 + 2 * (phiVarsE + 1) + 1))) =
        (own.map (ev2 M),ev2 M ownY) ∧
      (PhiQE Ti.Q Ti.lay (own.map (ev2 M))=ev2 M ownY →
        Runs M (layItems tyItems aTy)
          (typedProgE Ti L (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M),ev2 M yIn))
          (fun out ↦ out=typedClaimsE Ti (o.ty.wire.ry.map (ev2 M)) (o.ty.wire.rv.map (ev2 M))))):=by
  unfold node6E
  refine hsA_bind (treeHar 18 (by norm_num) aTree gate c M hg) fun t ht ↦ ?_
  refine hsA_bind (spHarMulti 12 (by norm_num) aSp gate c M hg) fun s hs ↦ ?_
  refine hsA_bind (linkHar 12 10 3021 3471 3936 (by norm_num) (by norm_num) (by norm_num) aLink gate c M hg)
    fun l hl ↦ ?_
  refine hsA_bind (ty6_har Ti hok hlay L pubC ain yIn own ownY hain hown aTy gate hg) fun y hy ↦ ?_
  exact hsA_pure ⟨ht,hs,hl,hy⟩
end Lvm6.Node
