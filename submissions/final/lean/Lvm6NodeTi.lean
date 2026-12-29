import Lvm6VGuard
import Lvm6NodeLay
import Lvm6NodeBuildF
set_option autoImplicit false
namespace Lvm6.Node.Ti
open Lvm6.Node.Dep Lvm6.Node.LayQ
def regBase6 (lay:Lvm.Typed.Lay) (s:Lvm.Typed.YSrc):ℕ :=
  ((lay.yregs.find? fun r => r.src == s).map (·.base)).getD 0
def tiOfL (lay:Lvm.Typed.Lay):Ty.TInst6 :=
  ⟨progQ6 lay,lay,regW6 (regTgt lay) lay .com,ksWOf lay,regW6 (regTgt lay) lay .sflat,
    regW6 (regTgt lay) lay .sigma,fun _ ↦ 0⟩
def tyBaseOf (lay:Lvm.Typed.Lay) (P:Lvm6.V.PT):Lvm6.V.TyBase6 where
  Ti:=tiOfL lay
  P:=P
  bs:=regBase6 lay .sflat
  bg:=regBase6 lay .sigma
  mapsReg:=⟨rfl,rfl,rfl⟩
def tiOf6 (P:Lvm6.V.PT):Lvm6.V.TyBase6:=tyBaseOf layQ6 P
theorem tiOf6_Q (P:Lvm6.V.PT):(tiOf6 P).Ti.Q=progQ6 layQ6:=by
  unfold tiOf6 tyBaseOf tiOfL; rfl
theorem tiOf6_P (P:Lvm6.V.PT):(tiOf6 P).P=P:=by
  unfold tiOf6 tyBaseOf tiOfL; rfl
end Lvm6.Node.Ti
