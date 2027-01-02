import EVTail
import SmallCapsEvents
import Lvm6Plan2
import Lvm6QLinkP17
import Lvm6NodeSplitSim

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 25000
namespace Lvm6.Node2.EV
open Lvm6.Node.Split Lvm6.PQ2Params17 Lvm6.K.RideP.EV Lvm6.Node.Dep Lvm6.QC.Frob6
open Multiproof.SmallCaps2 (vS2)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters

set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)

open Lvm6.Node Lvm6.Q
def initStateEV (ws : List Word) := initEV (decode6 P6 ws)
def stAfterEV (ws : List Word) (pre : List V.Item) :=
  nxt πW levsPQ2 τW pre (initStateEV ws)
theorem stateAppendEV (ws : List Word) (pre part : List V.Item) :
    stAfterEV ws (pre ++ part) = nxt πW levsPQ2 τW part (stAfterEV ws pre) :=
  nxt_append _ _ _ pre part _

theorem initialItemsEV : P17.commitPart = [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] := rfl

section Input

variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6 ws)
abbrev toItEV (part : List V.Item) : List It := part.flatMap (itOfs lvPQ2)
/-- The walk's entry at a ground draw, at variables (KDN: `hc6` and `claim0At` rewrite with it; their former
`change` to `⟨.fs _ g, _⟩ :: _` was checked by the kernel by running the walk over the whole schedule). -/
theorem walk_G_append (lv : ℕ → Lv) (w : WS6) (g : ℕ) (R : List It) :
    (walk lv w (itOfs lv (.G g) ++ R)).1 = ⟨.fs w.st g, 40 + w.pend⟩ :: (walk lv (walkIt lv w (.G g)).2 R).1 :=
  rfl
include hw in
/-- The simulation at the start (entry 2, the cursor after `HDR`), on stage 2's schedule `its2S`. -/
theorem inv0 : Inv P6 ws lvPQ2 w06 (initStateEV ws) (toItEV itsPQ2) := by
  have hP : 1 < P6.length := by
    rw [show P6.length = 3481 from planPQ2_ok.2.2.2.2.2.1]
    decide
  have hb := contrib_len (P := P6) (ws := ws) hw (n := 1) hP (st := 0) (g := 0) (len := Lvm6.seedLen P17) rfl
  have hb1 : (bodyTo τW P6 1).length = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Lvm6.Node.bodyTo_succ]; rfl
  have hW : walkOK lvPQ2 (toItEV itsPQ2) = true := planPQ2_ok.1
  simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hW
  refine ⟨rfl, le_rfl, ?_, rfl, rfl, hW.1.1, hW.1.2⟩
  show Lvm6.hdrLen P17 = (bodyTo τW P6 (1 + 1)).length + 0
  rw [hb, hb1]
  simp only [Lvm6.seedLen]
  omega

theorem cap0 : V.capOfL levsPQ2 (levsPQ2.getD 0 default).ht (levsPQ2.getD 0 default).wd =
    (lvPQ2 0).lv := by decide

include hw hM hpow in
theorem initialGrindEV :
    LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod (Lvm.FS.chalOf (aOf τW
      (nxt πW levsPQ2 τW [.B] (nxt πW levsPQ2 τW [.cap 0] (initStateEV ws))).2)) := by
  have h0 := inv0 hw
  rw [scheduleEV.1, toItEV, List.flatMap_append, initialItemsEV] at h0
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil] at h0
  obtain ⟨i1, -, -, -⟩ := sim_cap lvPQ2 levsPQ2 0 cap0 h0
  obtain ⟨⟨h2, -, -, -, hdrop, -, -⟩, -⟩ := sim_B lvPQ2 levsPQ2 streamOkP17 hw hM i1
  rw [walk_G_append] at hdrop
  change P6.drop _ = _ at hdrop
  obtain ⟨hn, hg⟩ := getD_of_drop hdrop
  have hpo := powOK6_of_lanes streamOkP17 hw hpow _ hn _ _ (by rw [hg])
  rw [h2]
  have := pw_of_powOK (by decide) hpo
  simp only [V.pw, decide_eq_true_eq, Lvm.VEq.answerBits_eq] at this
  exact this

include hw hM hpow in
theorem afterCommitEV {R : List It} (h : Inv P6 ws lvPQ2 w06 (initStateEV ws) (toItEV P17.commitPart ++ R)) :
    ∃ w, Inv P6 ws lvPQ2 w (stAfterEV ws P17.commitPart) R ∧ laneW P6 w = aTree := by
  rw [initialItemsEV] at h ⊢
  simp only [toItEV, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨i1, -, hi1, hp1⟩ := sim_cap lvPQ2 levsPQ2 0 cap0 h
  rw [List.flatMap_singleton] at i1 hi1 hp1
  have h1 : Inv P6 ws lvPQ2 (walk lvPQ2 w06 (itOfs lvPQ2 (.cap 0))).2
      (nxt πW levsPQ2 τW [.cap 0] (initStateEV ws))
      (toItEV [.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] ++ R) := by
    simpa only [toItEV, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using i1
  obtain ⟨i2, -, -, -, -, q2, d2⟩ := simPart lvPQ2 levsPQ2 streamOkP17 hw hM hpow _
    (by intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl <;> rfl) h1
  refine ⟨(walk lvPQ2 (walk lvPQ2 w06 (itOfs lvPQ2 (.cap 0))).2
    ([V.Item.B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1].flatMap (itOfs lvPQ2))).2, ?_, ?_⟩
  · rw [stAfterEV, nxt_cons]; exact i2
  · rw [laneW, q2, hi1, d2, hp1]
    rfl

include hw hM hpow in
theorem streamSlotsEV :
    PowLay M (layItems rideItemsEV aTree) ∧
    EvMatch M (layItems rideItemsEV aTree) ((readEV πW τW P17.commitPart rideItemsEV).map toEv) ∧
    QC.PowLayO M (layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82)) ∧
    QC.OEvMatch M (layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82))
      ((readEV πW τW (P17.commitPart ++ rideItemsEV) batchItemsEV).map toEv) ∧
    ∃ w, Inv P6 ws lvPQ2 w (stAfterEV ws prefixEV) (toItEV openingEV) ∧ laneW P6 w = laneAt geo2 i2O := by
  have h := inv0 hw
  rw [scheduleEV.1, toItEV, List.flatMap_append] at h
  obtain ⟨w, hw1, ha⟩ := afterCommitEV hw hM hpow h
  rw [List.flatMap_append] at hw1
  obtain ⟨hw2, e2, -, p2, l2, -, -⟩ := simPart lvPQ2 levsPQ2 streamOkP17 hw hM hpow
    rideItemsEV (List.all_eq_true.mp scheduleEV.2.2.2.2.1) hw1
  rw [ha] at e2 p2 l2
  rw [← treeStartEV, joinEV.1] at l2
  rw [List.flatMap_append] at hw2
  obtain ⟨hw3, e3, -, p3, l3, -, -⟩ := simPart lvPQ2 levsPQ2 streamOkP17 hw hM hpow
    batchItemsEV (List.all_eq_true.mp scheduleEV.2.2.2.2.2) hw2
  rw [← l2] at e3 p3 l3
  have hb : layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82) =
      QC.bl (layItems batchItemsEV (laneAt geo2 i2R + 82)) := rfl
  rw [hb]
  refine ⟨p2, e2, QC.powLayO_bl.mpr p3, QC.oevMatch_bl.mpr ?_,
    (walk lvPQ2 (walk lvPQ2 w (toItEV rideItemsEV)).2 (toItEV batchItemsEV)).2, ?_, ?_⟩
  · unfold readEV atEV
    rw [nxt_append]
    exact e3
  · rw [prefixEV, stateAppendEV, nxt_append]
    exact hw3
  · rw [← l3, ← joinEV.1, ← joinEV.2]
    rfl

open Multiproof.SmallCaps

theorem fixedRideEV : (layItems rideItemsEV aTree).all fixedEvent = true := by decide +kernel

abbrev batchLayEV := layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82)

theorem fixedBatchEV : batchLayEV.all fixedOpening = true ∧ batchLayEV.map layerSlot = batchLayEV := by
  unfold batchLayEV
  rw [allPositionsEV.2.2.2.2.1]
  decide +kernel

variable (view : ∀ j < ws.length, (logicalMem M).k j = laneK ws j)

include hw view hpow in
theorem physicalSlotsEV :
    PowLay M (layItems rideItemsEV aTree) ∧
    EvMatch M (layItems rideItemsEV aTree) ((readEV πW τW P17.commitPart rideItemsEV).map toEv) ∧
    QC.PowLayO M batchLayEV ∧ QC.OEvMatch M batchLayEV
      ((readEV πW τW (P17.commitPart ++ rideItemsEV) batchItemsEV).map toEv) := by
  obtain ⟨p, e, pr, er, _⟩ := streamSlotsEV hw view hpow
  refine ⟨powLay_original fixedRideEV p, eventMatch_original fixedRideEV e, ?_, ?_⟩
  · rw [← fixedBatchEV.2]
    exact openingPow_original fixedBatchEV.1 pr
  · rw [← fixedBatchEV.2]
    exact openingEvents_original fixedBatchEV.1 er

include hw view hpow in
theorem physicalEV {c : Ctx} (B : V.TyBase6) (hB : V.staticOk6 B = true) (vk : Digest)
    (gate : Cell) (hg : gate.val M = 1)
    {d : Digest} (hl : LinkOk6 P6 d τW) (hm : (Lvm6.Q.hdrOf6 τW).take 8 = Lvm6.Q.magic6)
    (hs : ∀ j < 114, M.k (Dep.lay6.sb + j) = laneK ws j) (hz : M.k Dep.zC = 0)
    {lay : List QC.OEv} (hpO : QC.PowLayO M lay)
    (heO : QC.OEvMatch M lay ((readEV πW τW prefixEV openingEV).map toEv)) :
    HsA c M (node6E2 B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC gate) fun o ↦
      (Ty.PhiQE B.Ti.Q B.Ti.lay (ownC.map (ev2 M)) = ev2 M ownYC →
        (∀ c0, afterV (commit6 P17) (readEV πW τW [] P17.commitPart) = some (.ret c0) →
          ∀ r, MiddleRep M B.Ti (hdrOfV vS2 πW) o r →
          QC.RunsO M lay (whirPPQ2 (evBatch M (laneAt geo2 i2R) c0 r)) (fun y ↦ y = true)) →
        F6FT (fun _ ↦ vS2) (phasesFEV (V.inst6 B hB)) P17 vk πW (accOfV vS2 πW τW) = true ∧
        V.EV.FREVX (V.inst6 B hB) (fun _ ↦ B.P.eval) vS2 P17 πW (accOfV vS2 πW τW) = true) := by
  obtain ⟨hp, he, hpR, heR⟩ := physicalSlotsEV hw hpow view
  have ht : Lvm6.Node.Hdr.TyIn M B.Ti (hdrOfV vS2 πW) :=
    Lvm6.Node.Hdr.tyIn_hdr B.Ti hl hm hs hz
  exact transcriptEV B hB vk πW τW gate hg ht (initialGrindEV hw view hpow)
    hp he hpR heR hpO heO

end Input

end Lvm6.Node2.EV
