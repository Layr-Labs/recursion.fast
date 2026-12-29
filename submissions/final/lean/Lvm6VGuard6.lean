import Lvm6NodeTi
import Lvm6GspKsW
import Lvm6NodeFinal
import Lvm6VPhiP6

-- Lvm6NodeTiQ.lean
section
set_option autoImplicit false
namespace Lvm6.Node.Ti
open Lvm6.Node.Dep Lvm6.BF
def tiOfLM (lay:Lvm.Typed.Lay) (p:Lvm.Loop.Program):Ty.TInst6 :=
  ⟨p,lay,regW6 (regTgt lay) lay .com,Lvm6.Gsp.ksWT (Lvm6.Gsp.cowTbl lay),regW6 (regTgt lay) lay .sflat,
    regW6 (regTgt lay) lay .sigma,fun _ ↦ 0⟩
def tiOfLQ (lay:Lvm.Typed.Lay):Ty.TInst6:=tiOfLM lay (progQ6F lay)
theorem tiOfLQ_eq (lay:Lvm.Typed.Lay):tiOfLQ lay=tiOfL lay:=by
  simp only [tiOfLQ,tiOfLM,tiOfL,progQ6F_eq,Lvm6.Gsp.ksWT_eq]
theorem tiOfLM_eq (lay:Lvm.Typed.Lay) {p:Lvm.Loop.Program} (h:p=progQ6F lay) :
    tiOfLM lay p=tiOfL lay:=by
  subst h
  exact tiOfLQ_eq lay
def tyBaseOfQM (lay:Lvm.Typed.Lay) (p:Lvm.Loop.Program) (h:p=progQ6F lay)
    (P:Lvm6.V.PT):Lvm6.V.TyBase6 where
  Ti:=tiOfLM lay p
  P:=P
  bs:=regBase6 lay .sflat
  bg:=regBase6 lay .sigma
  mapsReg:=by rw [tiOfLM_eq lay h]; exact (tyBaseOf lay P).mapsReg
def tyBaseOfQ (lay:Lvm.Typed.Lay) (P:Lvm6.V.PT):Lvm6.V.TyBase6:=tyBaseOfQM lay (progQ6F lay) rfl P
theorem tyBase6_ext {B B':Lvm6.V.TyBase6} (hT:B.Ti=B'.Ti) (hP:B.P=B'.P) (hs:B.bs=B'.bs)
    (hg:B.bg=B'.bg):B=B':=by
  cases B
  cases B'
  cases hT
  cases hP
  cases hs
  cases hg
  rfl
theorem tyBaseOfQM_eq (lay:Lvm.Typed.Lay) {p:Lvm.Loop.Program} (h:p=progQ6F lay)
    (P:Lvm6.V.PT):tyBaseOfQM lay p h P=tyBaseOf lay P :=
  tyBase6_ext (tiOfLM_eq lay h) rfl rfl rfl
theorem tyBaseOfQ_eq (lay:Lvm.Typed.Lay) (P:Lvm6.V.PT):tyBaseOfQ lay P=tyBaseOf lay P :=
  tyBaseOfQM_eq lay rfl P
def progQ6_6:Lvm.Loop.Program:=progQ6F Lvm6.Node.LayQ.layQ6
end Lvm6.Node.Ti
end

-- Lvm6VGuard6.lean
section
set_option autoImplicit false
namespace Lvm6.V
def base6:TyBase6:=Lvm6.Node.Ti.tyBaseOfQM Lvm6.Node.LayQ.layQ6 Lvm6.Node.Ti.progQ6_6 rfl phiP6
theorem base6_eq:base6=Lvm6.Node.Ti.tiOf6 phiP6:=Lvm6.Node.Ti.tyBaseOfQM_eq _ _ _
def guard6:Bool:=staticOk6 base6
end Lvm6.V
namespace Lvm6.Node.Asm
open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Node.Dep
open Lvm6.Node.Ti (tiOf6)
open Lvm6.V (TyBase6 staticOk6 inst6 phasesV base6 guard6 base6_eq)
open LeanVM.Parameters
theorem node6V_of_eq {B:TyBase6} {P:Lvm6.V.PT} (e:B=tiOf6 P) (h:staticOk6 B=true) :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 B h))) (rest6 B h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS:=by
  subst e
  exact node6V_tiOf6 P h
theorem node6V_base6 (h:guard6=true) :
    Stmt.node6V (fun _ => layeredVS (phasesV (inst6 base6 h))) (rest6 base6 h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_of_eq base6_eq h
theorem node6V_of_eq_fallback {B:TyBase6} {P:Lvm6.V.PT} (e:B=tiOf6 P) (h:staticOk6 B=true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 B h))) (rest6 B h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS:=by
  subst e
  exact node6V_tiOf6_fallback P h
theorem node6V_base6_fallback (h:guard6=true) :
    Stmt.node6V (fun _ => fallbackVS (phasesV (inst6 base6 h))) (rest6 base6 h) (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_of_eq_fallback base6_eq h
end Lvm6.Node.Asm
end
