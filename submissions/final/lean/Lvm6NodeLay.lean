import Lvm6LayP
import Lvm6NodeAux
import Lvm6DataLay
import Lvm6NodeLayF
import Lvm6InlData
set_option autoImplicit false
namespace Lvm6.Node.LayQ
open Lvm Lvm.Loop Lvm.Typed Lvm.QSig Lvm6.Node.Dep Lvm6.LayData
open Lvm6.Q (qsig6)
def layP6:Option LayP :=
  LayP.ofHex Lvm6.Data.layHex
def layR6:Lay:=match layP6 with
  | some p => layOfP p [] cstOf6
  | none => default
def pS0:Lvm.Loop.Build.Ptr:=pSF layR6 ⟨nK,0⟩
theorem pS0_eq:pS0=pS layR6 ⟨nK,0⟩:=by
  rw [pS0,pSF_eq]
def soR6:SigOut × WalkC:=(qsig6 sigI sigIl sbC pS0).1
theorem soR6_eq:soR6=(qsig6 sigI sigIl sbC (pS layR6 ⟨nK,0⟩)).1:=by
  rw [soR6,pS0_eq]
def layQOf (r:Lay):Option LayP→Lay
  | some p => { r with aux:=auxOf6F soR6 (auxBaseArr p.auxBase.toArray) }
  | none => default
theorem layQOf_eq (o:Option LayP):layQOf (match o with | some p => layOfP p [] cstOf6 | none => default) o =
    match o with
    | some p => layOfP p (auxOf6 (qsig6 sigI sigIl sbC (pS layR6 ⟨nK,0⟩)).1 (auxBaseOfP p))
        [(zC,[0]),(qtC,Lvm6.Q.qltData6 P6 lay6)]
    | none => default:=by
  cases o with
  | none => rfl
  | some p =>
    simp only [layQOf]
    rw [auxOf6F_eq,soR6_eq,cstOf6_eq]
    rfl
def _root_.Lvm.Typed.Lay.withInl (l:Lay) (s:List (ℕ × ℕ × Bool)):Lay:={ l with inl:=s }
theorem _root_.Lvm.Typed.Lay.withInl_inl (l:Lay) (s:List (ℕ × ℕ × Bool)):(l.withInl s).inl=s:=rfl
def layQ6:Lay:=Lay.withInl (layQOf layR6 layP6) inl6
theorem layQ6_inl:layQ6.inl=inl6:=Lay.withInl_inl (layQOf layR6 layP6) inl6
end Lvm6.Node.LayQ
