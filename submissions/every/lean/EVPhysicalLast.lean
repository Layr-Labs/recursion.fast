import EVStep
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000
namespace Lvm6.Node2.EV.Row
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

/- Physical replay for an arbitrary base. The postcondition requires only the typed
    identity and the last program on the glued values for the two preceding levels. -/
include hw hpow view in
theorem physicalFromLast {c : Ctx} (B : V.TyBase6) (hB : V.staticOk6 B = true) (vk : Digest)
    (gate : Cell) (hg : gate.val M = 1)
    {d : Digest} (hl : LinkOk6 P6 d τW) (hm : (Lvm6.Q.hdrOf6 τW).take 8 = Lvm6.Q.magic6)
    (hs : ∀ j < 114, M.k (Dep.lay6.sb + j) = laneK ws j) (hz : M.k Dep.zC = 0) :
    HsA c M (node6E2 B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC gate >>= fun o =>
      famR >>= fun _ => ccGo o B.Ti.lay ccbC gate) fun _ =>
      ∃ o l k, zeroOK M l ∧ level1Rep M a1EV k ∧
       (Ty.PhiQE B.Ti.Q B.Ti.lay (ownC.map (ev2 M)) = ev2 M ownYC →
        (∀ c0, afterV (commit6 P17) (readEV πW τW [] P17.commitPart) = some (.ret c0) →
          ∀ r, MiddleRep M B.Ti (hdrOfV vS2 πW) o r →
          lastOK M l k (evBatch M (laneAt geo2 i2R) c0 r)) →
        F6FT (fun _ ↦ vS2) (phasesFEV (V.inst6 B hB)) P17 vk πW (accOfV vS2 πW τW) = true ∧
        V.EV.FREVX (V.inst6 B hB) (fun _ ↦ B.P.eval) vS2 P17 πW (accOfV vS2 πW τW) = true) := by
  have slots := open_slots_ev hw view hpow
  refine hsA_bind (physicalEV hw hpow view B hB vk gate hg hl hm hs hz slots.1 slots.2) fun o ho => ?_
  refine nextStep fun _ => ?_
  intro p holds asserts
  obtain ⟨l,k,h0,h1⟩ := goTwo o B.Ti.lay ccbC gate hg p holds asserts
  refine ⟨o,l,k,h0,h1,fun hty hf => ho hty fun c0 hc r hr => ?_⟩
  exact openingFromLast _ l k h0 h1 (hf c0 hc r hr)
end Lvm6.Node2.EV.Row
