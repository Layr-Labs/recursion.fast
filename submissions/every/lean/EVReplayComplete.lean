import EVAtBridge
import EVTerminalReturn
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 24000

namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Dep Lvm6.QC Lvm6.QC.Frob6
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Node2.EV.OpenSlots Lvm6.Whir.PQ.TermP1

theorem terminalOK : AfterBridge := CCHar.after_finPQP_of_pq2FinP

/-- The exact opening replay at a represented batched claim. -/
theorem replayCC {c : Ctx} {M : Mem} (I : Inp) (vT vS : C2) (B : ℕ)
    (gate : Cell) (hg : gate.val M = 1) (hp : I.aL 0 = a0EV) (hq : I.aL 1 = a1EV)
    (hr : I.aL 2 = a2EV) (cl : Cl)
    (hfp : HsA c M (frobPhaseGen P17.gRing vT vS I.vs I.aRing gate) fun fp => baseAt M I fp cl) :
    HsA c M (ccGIEV I vT vS B gate) fun _ =>
      RunsO M layOEV (whirPPQ2 cl) (fun y => y = true) :=
  replayAtClaim terminalOK I vT vS B gate hg hp hq hr cl hfp
end Lvm6.Node2.EV.Row
