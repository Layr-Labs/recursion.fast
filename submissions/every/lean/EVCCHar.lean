import EVStartClaim
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000
namespace Lvm6.Node2.EV.CCHar
open Lvm6.Node.Split Lvm6.PQ2Params17 Lvm6.K.RideP.EV Lvm6.Node.Dep
open Multiproof.SmallCaps2 (vS2)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters
open Multiproof.SmallCaps
set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)
open Lvm6.Node2.EV.OpenSlots Lvm6.QC.Frob6
variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hpow : PowLanes6 P6 ws) (view : ∀ j < ws.length, (logicalMem M).k j = laneK ws j)

/- Bind the opening replay to the actual memory view and the deployed family. -/
include hw hpow view in
theorem physicalAtFamily {c : Ctx} (B : V.TyBase6) (hB : V.staticOk6 B = true) (vk : Digest)
    (hg : gateC.val M = 1)
    {d : Digest} (hl : LinkOk6 P6 d τW) (hm : (Lvm6.Q.hdrOf6 τW).take 8 = Lvm6.Q.magic6)
    (hs : ∀ j < 114, M.k (Dep.lay6.sb + j) = laneK ws j) (hz : M.k Dep.zC = 0)
    (ho : OkAt c M (famQ6 B.Ti.lay) ⟨nK, 0⟩)
    (hphi : Ty.PhiQE B.Ti.Q B.Ti.lay (ownC.map (ev2 M)) = ev2 M ownYC) :
    F6FT (fun _ ↦ vS2) (phasesFEV (V.inst6 B hB)) P17 vk πW (accOfV vS2 πW τW) = true ∧
    V.EV.FREVX (V.inst6 B hB) (fun _ ↦ B.P.eval) vS2 P17 πW (accOfV vS2 πW τW) = true := by
  have slots := open_slots_ev hw view hpow
  have hr := physicalEV (c := c) hw hpow view B hB vk gateC hg hl hm hs hz slots.1 slots.2
  rw [node6E2_congr (Ti := B.Ti) (Ti' := tiOf B.Ti.lay) rfl] at hr
  have hn := (famQ6_parts ho).1
  refine hr ⟨nK, 0⟩ hn.1 hn.2 hphi ?_
  intro c0 hc r hmid
  exact ccGIEV_runsO hB (famQ6_parts ho).2.2.2.2 hg (outShapeEV_n6 ho hg) (rootLanes_ev hl hs)
    (claim0At_ev hw view hpow c0 hc) hmid
end Lvm6.Node2.EV.CCHar
