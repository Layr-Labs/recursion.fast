import G3C24DriverStatic
import G3C24DriverGeneric

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.Replay Lvm.T Lvm6.Q Lvm6.Node.Split24
open Lvm6.V.T24 (shV24)


def driverAcc24 (π : ByteArray) (tr : Trace) : List V.NV :=
  ((PA π P17T24.levs tr).walk P17T24.levs (sched6T24 P17T24) (ns0 P17T24 (aOf tr 1), 2)).1.acc

theorem vs6_of_drive24 {F' : Trace → Bool}
    {F : ByteArray → List V.NV → Bool} {vk c : Digest} {π : ByteArray} {tr : Trace}
    (hD : OProg.runSeq tr (drive6 P6T24 c π F') = some true)
    (hF : F' tr = true → V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17T24.logN) vk c (π.extract 0 (Lvm6.hdrLen P17T24)) = true ∧
      PowOK6 P6T24 tr ∧ F π (driverAcc24 π tr) = true) :
    OProg.runSeq tr (V.VS6 shV24 F vk c π) = some true :=
  vs6_of_driveSchedule P17T24 (sched6T24 P17T24) walkOK24 driverStatic24.1 driverStatic24.2.1
    driverStatic24.2.2 hD hF

theorem driverAcc24_eq (ws : List Word) :
    driverAcc24 (reassemble6 P6T24 (decode6 P6T24 ws)) (decode6 P6T24 ws) = accOf24 ws := rfl

theorem accV_of_link24 {F : ByteArray → List V.NV → Bool} {vk c : Digest} {tr : Trace} {σ : Sig}
    (hS : isS (reassemble6 P6T24 tr) = true) (hL : LinkOk6 P6T24 c tr)
    (hH : V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17T24.logN) vk c
      ((reassemble6 P6T24 tr).extract 0 (Lvm6.hdrLen P17T24)) = true)
    (hPow : PowOK6 P6T24 tr)
    (hF : F (reassemble6 P6T24 tr) (driverAcc24 (reassemble6 P6T24 tr) tr) = true)
    (hπ : (reassemble6 P6T24 tr).size < 2 ^ 64) (hsig : SigOk vk (traceDigest tr) σ = true) :
    accV (V.VS6 shV24 F) vk c ⟨reassemble6 P6T24 tr, tr, σ⟩ = true := by
  simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
  refine ⟨⟨⟨⟨hπ, hL.1 ▸ planLength24⟩, size_of_link hL driverStatic24.2.2⟩, hsig⟩, ?_⟩
  rw [Vwith, ite_eq_left hS]
  exact vs6_of_drive24 (F' := fun _ => true) (replay6 refs24 hL _) fun _ => ⟨hH, hPow, hF⟩

#print axioms vs6_of_drive24
#print axioms accV_of_link24

end Lvm6.Node.T24
