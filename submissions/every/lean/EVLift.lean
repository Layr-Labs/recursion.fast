import EVJoint
import EVShape

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps

/-- Lift `after_finPQP_of_pq2FinP` to `QC.RunsO`. -/
theorem runsO_finPQP_of_pq2FinP {M : Mem} {lay : List QC.OEv}
    (w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4))
    (hMA : Whir.MA 13 w.2) (σ : E2) (s : Fin 160 → E2) (v : List E2)
    (hsmp : smpOKD s = true)
    (h : QC.RunsO M lay (pq2FinP 2 6 4 17 2 w.2 (smpOf s v) σ) (fun b => b = true)) :
    QC.RunsO M lay (finPQP Whir.chalE2 (V2 bFmt) w σ s v) (fun b => b = true) := by
  intro hp evs he
  obtain ⟨out, ha, rfl⟩ := h hp evs he
  exact ⟨true, after_finPQP_of_pq2FinP w hMA σ s v hsmp evs ha, rfl⟩

end Lvm6.Node2.EV.CCHar
