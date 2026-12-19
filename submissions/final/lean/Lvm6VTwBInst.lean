-- Deployed shape-B instance (`M = 22`, zero Hotwire, zero mini-bus):
-- `InstOkB`, `iBdep`, `tyCdep`, `tyFdep`, `tyFdep_dec`, `instOkB_dep`.
import Lvm6VTwBMA
import Lvm6VTwBClaims
import Lvm6PhBProg
import Lvm6VGuard6
import Lvm6VPhiPT

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm Lvm.E2V
open Lvm6.QD (TyLayOk StreamRegs6)

/-- **The instance facts the fast typed phase needs** (the deployed guard's, at the instance's `Ti`). -/
structure InstOkB (i : ProgB.InstB) (ev : List FE2 → FE2) : Prop where
  ok : i.Ti.Ok
  lay : TyLayOk i.Ti
  str : StreamRegs6 i.Ti
  phi : PhiOk ev i.Ti.Q i.Ti.lay

/-- **The deployed shape-B instance** of a header. -/
def iBdep (x : Hdr) : ProgB.InstB :=
  ⟨base6.Ti, PhB.pwAOf base6.Ti x, PhB.pwBOf base6.Ti x, accFix x⟩

/-- The typed stack claims (`claimsOnStackB`). -/
noncomputable def tyCdep (_x : Hdr) (o : PhB.OutB) : List StackClaim6 := PhB.claimsOnStackB base6.Ti o

/-- Their twin. -/
def tyFdep (_x : Hdr) (o : OutBF) : List FClaim := claimsBF base6.Ti o

theorem tyFdep_dec (x : Hdr) (o : OutBF) : (tyFdep x o).map FClaim.dec = tyCdep x (outBD o) :=
  claimsBF_dec _ _

/-- **The guard gives the instance facts** at every header (`base6.P.eval8`). -/
theorem instOkB_dep (h : guard6 = true) (x : Hdr) : InstOkB (iBdep x) base6.P.eval8 :=
  ⟨⟨(staticOk6_ok h).lay, (staticOk6_ok h).one⟩, (staticOk6_ok h).tyLay, (staticOk6_ok h).tyLay.1,
    fun pt => (PT.eval8_eq _ pt).trans (phiChk_ok (staticOk6_ok h).lay (staticOk6_ok h).phi pt)⟩

/-- **The guard gives the instance facts** at every header (`phiFast6`, paired fast evaluator). -/
theorem instOkB_dep_fast (h : guard6 = true) (x : Hdr) : InstOkB (iBdep x) phiFast6 :=
  ⟨⟨(staticOk6_ok h).lay, (staticOk6_ok h).one⟩, (staticOk6_ok h).tyLay, (staticOk6_ok h).tyLay.1,
    fun pt => (congrFun phiFast6_eq pt).trans (phiChk_ok (staticOk6_ok h).lay (staticOk6_ok h).phi pt)⟩

end Lvm6.V
