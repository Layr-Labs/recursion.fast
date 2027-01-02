import Lvm6Node2
import Lvm6QRideFrobEV
import Lvm6NodeTailHH
import Lvm6NodeDeploy
import Lvm6RideFrobEV
import Lvm6QKRun
import Lvm6VTwEV
import Lvm6NodeTail
import Lvm6QCFrob6
import Lvm6NodeSplitSim
import Lvm6NodeTailW
import SmallCapsDerive2
import Lvm6WhirPQ2Iface

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 800000

namespace Lvm6.Node2.EV
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Node Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6
open Lvm6.V.Frob6 RecursionFast

theorem stackCountEV (T : TreeOutFrob) (d : RideP.RSt) (h : Digest) (Ti : Ty.TInst6) :
    (treeClaimsFrob 18 h T ++ spClaimsEV d ++
      Ty.claimsOnStack (Ty.typedClaimsE Ti d.ry d.rv)).length = 46 := by
  have eq : (treeClaimsFrob 18 h T).length = 12 := by
    simp only [treeClaimsFrob, List.length_map]
    exact treeCols_length 18 h T.toDummy
  rw [List.length_append, List.length_append, eq, spClaimsEV, spS_claims_length, typed_len]

noncomputable def evBatch (M : Mem) (a : ℕ) (c0 : StackClaim6)
    (r : StackClaim6 × List StackClaim6) : StackClaim6 :=
  Ring.batch (ev2 M (ld2 (a + 92))) (placeCFrob r.1 (c0 :: r.2))

theorem runBatchEV (M : Mem) (a : ℕ) (c0 : StackClaim6) (r : StackClaim6 × List StackClaim6) :
    QC.RunsO M (layBatchOnly6 P17.gRing (a + 82)) (batchOnly6S P17 r.1 (c0 :: r.2))
      (fun cl ↦ cl = evBatch M a c0 r) := by
  have h : batchOK P17 := by decide
  unfold batchOnly6S
  refine QC.runsO_bind' (List.nil_append _).symm (QC.runsO_require h) fun _ _ ↦ ?_
  refine QC.runsO_bind' (List.append_nil _).symm
    (runsO_batchOnly6 M P17.gRing h.2 r.1 (c0 :: r.2) (a + 82))
    fun pair hp ↦ QC.runsO_pure ?_
  rw [hp.2, hp.1]
  rfl

theorem replayEV (Φ : PhasesF) (sh : Shape) (vk : Digest) (x : List UInt8)
    {vc vm vr vo : List V.Val} {c0 : StackClaim6} {o : StackClaim6 × List StackClaim6}
    {cl : StackClaim6}
    (hc : afterV (Φ.commit sh) vc = some (.ret c0))
    (hm : afterV (Φ.ride sh (hdrView sh x)) vm = some (.ret o))
    (hJ : (c0 :: o.2).length + 1 ≤ sh.J₀)
    (hr : afterV (Φ.ring sh o.1 (c0 :: o.2)) vr = some (.ret cl))
    (hw : afterV (Φ.whir sh cl) vo = some (.ret true)) :
    V.replay (prog6F Φ sh vk x) (vc ++ (vm ++ (vr ++ vo))) = true := by
  apply replay_of_afterV
  have hb : afterV (batchJF Φ sh o.1 (c0 :: o.2)) vr = some (.ret cl) := by
    rw [batchJF, ← List.nil_append vr, afterV_bind_append _ (afterV_require hJ)]
    exact hr
  rw [prog6F, afterV_bind_append _ hc, rest6F, afterV_bind_append _ hm, afterV_bind_append _ hb]
  exact hw

theorem decBatchEV {M : Mem} {a : ℕ} {v : V.VShape} (vk : Digest) {π : ByteArray}
    {acc : List V.NV} {vc vm vr vo : List V.Val} {inst : Hdr → Ty.TyInst6}
    {c0 : StackClaim6} {r : StackClaim6 × List StackClaim6}
    (hs : (acc.map (V.NV.val π)).reverse = vc ++ (vm ++ (vr ++ vo)))
    (hc : afterV ((phasesFEV inst).commit P17) vc = some (.ret c0))
    (hm : afterV ((phasesFEV inst).ride P17 (hdrOfV v π)) vm = some (.ret r))
    (hl : r.2.length = 46)
    (hp : QC.PowLayO M (layBatchOnly6 P17.gRing (a + 82))) (hn : NoRows vr)
    (he : QC.OEvMatch M (layBatchOnly6 P17.gRing (a + 82)) (vr.map toEv))
    (hw : afterV ((phasesFEV inst).whir P17 (evBatch M a c0 r)) vo = some (.ret true)) :
    F6FT (fun _ ↦ v) (phasesFEV inst) P17 vk π acc = true := by
  obtain ⟨cl, hr, rfl'⟩ := afterV_of_runsO (runBatchEV M a c0 r) hp hn he
  have bound : (c0 :: r.2).length + 1 ≤ P17.J₀ := by rw [List.length_cons, hl, J0_eq]; decide
  rw [rfl'] at hr
  unfold F6FT
  rw [hs]
  exact replayEV (phasesFEV inst) P17 vk _ hc hm bound hr hw

theorem fastBatchEV (inst : Hdr → Ty.TyInst6) (ev : Hdr → List FE2 → FE2)
    (hlay : ∀ x, QD.TyLayOk (inst x).Ti) (hregs : ∀ x, V.regsOkB (inst x).Ti = true)
    (htab : ∀ x, V.PhiOk (ev x) (inst x).Ti.Q (inst x).Ti.lay) (v : V.VShape)
    (vk : Digest) (π : ByteArray) (acc : List V.NV)
    (h : F6FT (fun _ ↦ v) (phasesFEV inst) P17 vk π acc = true) :
    V.EV.FREVX inst ev v P17 π acc = true := by
  rw [V.EV.FREVX_eq inst ev hlay hregs htab v P17 rfl (by decide) vk]
  exact h

open Lvm6.Node.Dep Lvm6.PQ2Params17
theorem frobSplitEV : Ride.itemsOf s65Frob6 = frobEndItems ++ [.B, .G P17.gRing] := by
  rfl

theorem lengthToBatchEV (a : ℕ) : layEnd frobEndItems a = a + 82 := by
  rfl

theorem lengthThroughBatchEV (a : ℕ) :
    layEnd (Ride.itemsOf s65Frob6) a = a + 101 := by rfl

theorem slotsEV (a : ℕ) :
    QC.bl (layItems (Ride.itemsOf s65Frob6) a) = layFrob6 P17.gRing a := by
  rw [frobSplitEV, layItems_append, lengthToBatchEV]
  simp only [QC.bl, List.map_append]
  rfl

theorem allPositionsEV :
    i2R = 1346 ∧ i2O = 1361 ∧ i2Lev 1 = 1386 ∧ i2Lev 2 = 1409 ∧
    laneAt geo2 i2R = 12959 ∧ laneAt geo2 i2O = 13060 ∧
    laneAt geo2 (i2Lev 1) = 32288 ∧ laneAt geo2 (i2Lev 2) = 44785 := by decide +kernel

theorem endTreeEV :
    layEnd (treeItemsRKEV Ride.kdH Ride.PH 18 (Ride.itemsOf RideP.preE)) aTree2 = 12959 := by
  decide +kernel

theorem joinEV :
    layEnd rideItemsEV aTree2 = laneAt geo2 i2R + 82 ∧
    layEnd rideItemsEV aTree2 + 19 = laneAt geo2 i2O := by
  rw [rideItemsEV, QK.layEnd_append, lengthToBatchEV, endTreeEV,
    allPositionsEV.2.2.2.2.1, allPositionsEV.2.2.2.2.2.1]
  exact ⟨rfl, rfl⟩

open Lvm6.QR Lvm6.QR.EV
abbrev treeLanesEV :=
  treeItemsRKEV Ride.kdH Ride.PH 18 (Ride.itemsOf RideP.preE)

abbrev frobStartEV := layEnd treeLanesEV aTree2

theorem rideSlotsEV :
    layItems rideItemsEV aTree2 =
      layItems treeLanesEV aTree2 ++ layItems frobEndItems frobStartEV :=
  layItems_append _ _ _

theorem treeStartEV : aTree2 = Lvm6.Node.aTree := by decide +kernel

theorem treeRunHdrEV {M : Mem} {Ti : Ty.TInst6} {x : Hdr} {lay : List LEv}
    {P : TreeOutFrob × RideP.RSt → Prop} (hT : Lvm6.Node.Hdr.TyIn M Ti x)
    (hr : Runs M lay (treeProgRKFrob Ride.kdH
      (drvEV Ti (fun y ↦ ((pubCOf Ti.lay y).val M).c₀) (ainC.map (ev2 M), ev2 M yInC)) Ride.PH 18) P) :
    Runs M lay (treeProgRKFrob Ride.kdH
      (drvEV Ti (QD.pwOf Ti (hdrBytes x)) (V.accFix x)) Ride.PH 18) P := by
  rw [← hT.pw, ← hT.acc]
  exact hr

theorem runPlainEV {M : Mem} {α : Type} {p : VerifierProgram α}
    {lay : List LEv} {Q : α → Prop} (h : QC.RunsO M (QC.bl lay) p Q) :
    Runs M lay p Q :=
  fun hp evs he ↦ h (QC.powLayO_bl.mpr hp) evs (QC.oevMatch_bl.mpr he)

def MiddleRep (M : Mem) (Ti : Ty.TInst6) (x : Hdr) (o : RideOutEV)
    (out : StackClaim6 × List StackClaim6) : Prop :=
  ∃ r : TreeOutFrob × RideP.RSt, RideRepEV M o r ∧
    out.1 = (frobBundle (treeBitClaim r.1).pt (treeBitClaim r.1).om (treeBitClaim r.1).v
      (spBitClaim r.2).pt (spBitClaim r.2).om (spBitClaim r.2).v
      (ev2 M (ld2 (frobStartEV + 1)))
      ((List.range 6).map (fun i ↦ (ev2 M (ld2 (frobStartEV + 10 + 12 * i)),
        ev2 M (ld2 (frobStartEV + 13 + 12 * i)))))).claim ∧
    out.2 = treeClaimsFrob 18 x.h r.1 ++ spClaimsEV r.2 ++
      Ty.claimsOnStack (Ty.typedClaimsE Ti r.2.ry r.2.rv)

theorem middleRunEV {M : Mem} {Ti : Ty.TInst6} {x : Hdr} {o : RideOutEV}
    (hT : Lvm6.Node.Hdr.TyIn M Ti x)
    (hr : Runs M (layItems treeLanesEV aTree2) (treeProgRKFrob Ride.kdH
      (drvEV Ti (fun y ↦ ((pubCOf Ti.lay y).val M).c₀) (ainC.map (ev2 M), ev2 M yInC)) Ride.PH 18)
      (RideRepEV M o)) :
    Runs M (layItems rideItemsEV aTree2)
      (rideProgEV Ti (QD.pwOf Ti (hdrBytes x)) (V.accFix x) x.h 18)
      (MiddleRep M Ti x o) := by
  rw [rideSlotsEV]
  unfold rideProgEV
  refine runs_bind (treeRunHdrEV hT hr) fun r hrep ↦ ?_
  let tr := treeBitClaim r.1
  let sp := spBitClaim r.2
  have hfo := runsO_frobEnd6 M tr.pt tr.om tr.v sp.pt sp.om sp.v frobStartEV
  refine runs_bind' (List.append_nil _).symm
    (runPlainEV (lay := layItems frobEndItems frobStartEV) hfo)
    fun fo hf ↦ runs_pure ⟨r, hrep, ?_, rfl⟩
  exact hf.2.2.trans (by rw [hf.1, hf.2.1])

theorem nodeMiddleEV {c : Ctx} {M : Mem} {x : Hdr}
    (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hain : ainC.length = Ty.phiVarsE) (hown : ownC.length = Ty.phiVarsE)
    (gate : Cell) (hg : gate.val M = 1) (hT : Lvm6.Node.Hdr.TyIn M Ti x) :
    HsA c M (rideGFEV Ti (pubCOf Ti.lay) ainC yInC ownC ownYC aTree2 gate) fun o ↦
      QD.accOut6 (ainC.map (ev2 M), ev2 M yInC) (gdraws M (aAccRK Ride.kdH Ride.PH aTree2) 2)
          (o.d.accRxy.map (ev2 M))
          (scal M (aAccRK Ride.kdH Ride.PH aTree2 + 20) (Ty.phiVarsE + 1))
          (ev2 M (ld2 (aAccRK Ride.kdH Ride.PH aTree2 + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
        (ownC.map (ev2 M), ev2 M ownYC) ∧
      (Ty.PhiQE Ti.Q Ti.lay (ownC.map (ev2 M)) = ev2 M ownYC →
        Runs M (layItems rideItemsEV aTree2)
          (rideProgEV Ti (QD.pwOf Ti (hdrBytes x)) (V.accFix x) x.h 18)
          (MiddleRep M Ti x o)) :=
  hsA_mono (rideHar_EV Ti hok hlay (pubCOf Ti.lay) ainC yInC ownC ownYC hain hown aTree2 gate c M hg)
    fun _ h ↦ ⟨h.1, fun hp ↦ middleRunEV hT (h.2 hp)⟩

theorem phaseRunEV {M : Mem} {x : Hdr} {o : RideOutEV} {B : V.TyBase6}
    (hB : V.staticOk6 B = true)
    (h : Runs M (layItems rideItemsEV aTree2)
      (rideProgEV B.Ti (QD.pwOf B.Ti (hdrBytes x)) (V.accFix x) x.h 18)
      (MiddleRep M B.Ti x o)) :
    Runs M (layItems rideItemsEV Lvm6.Node.aTree)
      ((phasesFEV (V.inst6 B hB)).ride P17 x) (MiddleRep M B.Ti x o) := by
  rw [← treeStartEV]
  change Runs M _ (rideProgSEV (V.inst6 B hB) P17 x) _
  rw [rideProgSEV, ite_eq_left Lvm6.Node.rideShape_P17]
  exact h

theorem afterMiddleEV {c : Ctx} {M : Mem} {x : Hdr}
    (B : V.TyBase6) (hB : V.staticOk6 B = true) (hok : B.Ti.Ok) (hlay : QD.TyLayOk B.Ti)
    (gate : Cell) (hg : gate.val M = 1) (hT : Lvm6.Node.Hdr.TyIn M B.Ti x)
    (hp : PowLay M (layItems rideItemsEV Lvm6.Node.aTree))
    {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M (layItems rideItemsEV Lvm6.Node.aTree) (vs.map toEv)) :
    HsA c M (rideGFEV B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC aTree2 gate) fun o ↦
      QD.accOut6 (ainC.map (ev2 M), ev2 M yInC) (gdraws M (aAccRK Ride.kdH Ride.PH aTree2) 2)
          (o.d.accRxy.map (ev2 M))
          (scal M (aAccRK Ride.kdH Ride.PH aTree2 + 20) (Ty.phiVarsE + 1))
          (ev2 M (ld2 (aAccRK Ride.kdH Ride.PH aTree2 + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
        (ownC.map (ev2 M), ev2 M ownYC) ∧
      (Ty.PhiQE B.Ti.Q B.Ti.lay (ownC.map (ev2 M)) = ev2 M ownYC →
        ∃ r, Lvm6.Node.afterV ((phasesFEV (V.inst6 B hB)).ride P17 x) vs = some (.ret r) ∧
          MiddleRep M B.Ti x o r) := by
  have hain : ainC.length = Ty.phiVarsE := by simp [ainC]; rfl
  have hown : ownC.length = Ty.phiVarsE := by simp [ownC]; rfl
  exact hsA_mono (nodeMiddleEV B.Ti hok hlay hain hown gate hg hT) fun _ h ↦
    ⟨h.1, fun hprom ↦ afterV_of_runs (phaseRunEV hB (h.2 hprom)) hp hn he⟩


theorem batchOrderEV (M : Mem) (a : ℕ) (c0 : StackClaim6)
    (r : StackClaim6 × List StackClaim6) :
    evBatch M a c0 r = Ring.batch (ev2 M (ld2 (a + 92))) (c0 :: r.1 :: r.2) := rfl

theorem fastCheckedEV {B : V.TyBase6} {hB : V.staticOk6 B = true} {v : V.VShape}
    {vk : Digest} {π : ByteArray} {acc : List V.NV}
    (h : F6FT (fun _ ↦ v) (phasesFEV (V.inst6 B hB)) P17 vk π acc = true) :
    V.EV.FREVX (V.inst6 B hB) (fun _ ↦ B.P.eval) v P17 π acc = true :=
  fastBatchEV (V.inst6 B hB) (fun _ ↦ B.P.eval)
    (fun _ ↦ (V.staticOk6_ok hB).tyLay)
    (fun _ ↦ (V.staticOk6_ok hB).regs)
    (fun _ ↦ V.phiChk_ok (V.staticOk6_ok hB).lay (V.staticOk6_ok hB).phi) v vk π acc h

theorem countFromMiddleEV {M : Mem} {Ti : Ty.TInst6} {x : Hdr} {o : RideOutEV}
    {r : StackClaim6 × List StackClaim6} (h : MiddleRep M Ti x o r) : r.2.length = 46 := by
  obtain ⟨s, _, _, he⟩ := h
  rw [he]
  exact stackCountEV s.1 s.2 x.h Ti

theorem deployedEV {c : Ctx} {M : Mem}
    (B : V.TyBase6) (hB : V.staticOk6 B = true) (v : V.VShape) (vk : Digest) (π : ByteArray)
    (gate : Cell) (hg : gate.val M = 1)
    (hT : Lvm6.Node.Hdr.TyIn M B.Ti (hdrOfV v π))
    {acc : List V.NV} {vc vm vr vo : List V.Val} {c0 : StackClaim6}
    (hs : (acc.map (V.NV.val π)).reverse = vc ++ (vm ++ (vr ++ vo)))
    (hc : afterV ((phasesFEV (V.inst6 B hB)).commit P17) vc = some (.ret c0))
    (hp : PowLay M (layItems rideItemsEV Lvm6.Node.aTree))
    (hn : NoRows vm)
    (he : EvMatch M (layItems rideItemsEV Lvm6.Node.aTree) (vm.map toEv))
    (hpR : QC.PowLayO M (layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82)))
    (hnR : NoRows vr)
    (heR : QC.OEvMatch M (layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82)) (vr.map toEv)) :
    HsA c M (node6E2 B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC gate) fun o ↦
      QD.accOut6 (ainC.map (ev2 M), ev2 M yInC) (gdraws M (aAccRK Ride.kdH Ride.PH aTree2) 2)
          (o.d.accRxy.map (ev2 M))
          (scal M (aAccRK Ride.kdH Ride.PH aTree2 + 20) (Ty.phiVarsE + 1))
          (ev2 M (ld2 (aAccRK Ride.kdH Ride.PH aTree2 + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
        (ownC.map (ev2 M), ev2 M ownYC) ∧
      (Ty.PhiQE B.Ti.Q B.Ti.lay (ownC.map (ev2 M)) = ev2 M ownYC →
        (∀ r, MiddleRep M B.Ti (hdrOfV v π) o r →
          afterV ((phasesFEV (V.inst6 B hB)).whir P17 (evBatch M (laneAt geo2 i2R) c0 r))
            vo = some (.ret true)) →
        F6FT (fun _ ↦ v) (phasesFEV (V.inst6 B hB)) P17 vk π acc = true ∧
        V.EV.FREVX (V.inst6 B hB) (fun _ ↦ B.P.eval) v P17 π acc = true) := by
  have ho := V.staticOk6_ok hB
  have hok : B.Ti.Ok := ⟨ho.lay, ho.one⟩
  refine hsA_mono (afterMiddleEV B hB hok ho.tyLay gate hg hT hp hn he) fun o h ↦ ?_
  refine ⟨h.1, fun hpv hw ↦ ?_⟩
  obtain ⟨r, hm, hr⟩ := h.2 hpv
  have ok := decBatchEV (inst := V.inst6 B hB) (v := v) vk hs hc hm
    (countFromMiddleEV hr) hpR hnR heR (hw r hr)
  exact ⟨ok, fastCheckedEV ok⟩


end Lvm6.Node2.EV

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 800000

namespace Lvm6.Node2.EV
open Lvm6.Node.Split Lvm6.PQ2Params17 Lvm6.K.RideP.EV
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop LeanVM.Parameters

/-! ## `RowsF` along a list -/

theorem rowsF_append {F : List Ev → ℕ × List ℕ} {E : List Ev} {a b : List V.Val} (ha : RowsF F E a)
    (hb : RowsF F (E ++ a.map toEv) b) : RowsF F E (a ++ b) := by
  intro pre i ps r post he
  rcases List.append_eq_append_iff.mp he with ⟨a', rfl, hb'⟩ | ⟨c', rfl, hc'⟩
  · rw [hb a' i ps r post hb', List.map_append, List.append_assoc]
  · cases c' with
    | nil =>
      simp only [List.nil_append] at hc'
      rw [← hc'] at hb
      have := hb [] i ps r post rfl
      simpa using this
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      exact ha pre i ps r c'' rfl

theorem rowsF_noRows {F : List Ev → ℕ × List ℕ} {E : List Ev} {a : List V.Val} (h : NoRows a) : RowsF F E a := by
  intro pre i ps r post he
  exact absurd rfl (h (V.Val.rows i ps r) (by rw [he]; simp) i ps r)

theorem qcount_noRows {a : List V.Val} (h : NoRows a) : qcount (a.map toEv) = 0 := by
  simp only [qcount, List.countP_eq_zero, List.mem_map]
  rintro e ⟨v, hv, rfl⟩
  cases v with
  | rows i ps r => exact absurd rfl (h _ hv i ps r)
  | _ => simp [toEv, isQ]

/-! ## Caps and values of the items without openings -/

/-- The caps an item reads. -/
def capsN : V.Item → ℕ
  | .cap _ => 1
  | _ => 0

/-- Items without openings or positions. -/
def pcB : V.Item → Bool
  | .open _ | .pos _ _ => false
  | _ => true

section Caps

variable (π : ByteArray) (L : List V.Lev) (tr : Trace)

theorem rep_caps {f : AS → AS} (hf : ∀ s, (f s).1.caps = s.1.caps) :
    ∀ m s, (V.Prims.rep (PA π L tr) f m s).1.caps = s.1.caps
  | 0, _ => rfl
  | m + 1, s => (rep_caps hf m (f s)).trans (hf s)

theorem posRest_caps (ht : ℕ) : ∀ cs s, (V.Prims.posRest (PA π L tr) ht cs s).1.caps = s.1.caps
  | [], _ => rfl
  | _ :: cs, _ => posRest_caps ht cs _

theorem item_caps (it : V.Item) (s : AS) :
    (nxt π L tr [it] s).1.caps.length = s.1.caps.length + capsN it := by
  rw [nxt_one]
  cases it with
  | E k =>
    show (V.Prims.rep (PA π L tr) ((PA π L tr).rd 16) k s).1.caps.length = _
    rw [rep_caps π L tr (f := (PA π L tr).rd 16) (fun _ ↦ rfl)]; rfl
  | K k =>
    show (V.Prims.rep (PA π L tr) ((PA π L tr).rd 8) k s).1.caps.length = _
    rw [rep_caps π L tr (f := (PA π L tr).rd 8) (fun _ ↦ rfl)]; rfl
  | cap i => simp [V.Prims.item, PA, aCap, capsN]
  | G g => rfl
  | D k =>
    show (V.Prims.rep (PA π L tr) ((PA π L tr).draw V.tt V.keepPs) k s).1.caps.length = _
    rw [rep_caps π L tr (f := (PA π L tr).draw V.tt V.keepPs) (fun _ ↦ rfl)]; rfl
  | B => rfl
  | pos i g =>
    show (V.Prims.posRest (PA π L tr) _ _ _).1.caps.length = _
    rw [posRest_caps]; rfl
  | «open» i =>
    show ((PA π L tr).opn i s).1.caps.length = _
    simp only [PA]
    split <;> rfl

theorem walk_caps : ∀ (its : List V.Item) (s : AS),
    (nxt π L tr its s).1.caps.length = s.1.caps.length + (its.map capsN).sum
  | [], _ => rfl
  | it :: its, s => by
    rw [nxt_cons, walk_caps its, item_caps, List.map_cons, List.sum_cons]; omega

theorem noRows_pc : ∀ (its : List V.Item), (∀ it ∈ its, pcB it = true) → ∀ s, NoRows (segV π L tr its s)
  | [], _, s => by intro v hv; exact absurd hv (by simp [segV, clr, V.Prims.walk, PA])
  | it :: its, h, s => by
    rw [segV_cons]
    intro v hv i ps r
    rcases List.mem_append.mp hv with hv | hv
    · have hp := h it List.mem_cons_self
      cases it with
      | E k => rw [(item_E π L tr k s).1] at hv; simp only [List.mem_map] at hv
               obtain ⟨_, _, rfl⟩ := hv; simp [V.NV.val]
      | K k => rw [(item_K π L tr k s).1] at hv; simp only [List.mem_map] at hv
               obtain ⟨_, _, rfl⟩ := hv; simp [V.NV.val]
      | D k => rw [(item_D π L tr k s).1] at hv; simp only [List.mem_map] at hv
               obtain ⟨_, _, rfl⟩ := hv; simp [V.NV.val]
      | G g => rw [(item_G π L tr g s).1] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
               rcases hv with rfl | rfl <;> simp [V.NV.val]
      | B => rw [(item_B π L tr s).1] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
             subst hv; simp [V.NV.val]
      | cap j => rw [(item_cap π L tr j s).1] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                 subst hv; simp
      | pos _ _ => simp [pcB] at hp
      | «open» _ => simp [pcB] at hp
    · exact noRows_pc its (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) _ v hv i ps r

/-! ## A position group and an opening -/

/-- **The further draws of a position group** on the pure driver (CA2's `posRest_core` without the run). -/
theorem posRest_PA {ht t p i0 : ℕ} (hp : 128 / ht = p) (hp1 : 1 ≤ p) :
    ∀ (m j : ℕ) (s : AS), (∀ x < m, (j + x) * p < t) → s.2 = i0 + j →
      s.1.ps = posAll tr i0 ht (min t (j * p)) →
      (V.Prims.posRest (PA π L tr) ht ((List.range' j m).map (cntf p t)) s).2 = i0 + j + m ∧
      (V.Prims.posRest (PA π L tr) ht ((List.range' j m).map (cntf p t)) s).1.ps =
        posAll tr i0 ht (min t ((j + m) * p)) ∧
      (V.Prims.posRest (PA π L tr) ht ((List.range' j m).map (cntf p t)) s).1.acc =
        ((List.range m).map fun x ↦ V.NV.draw (aOf tr (i0 + j + x))).reverse ++ s.1.acc
  | 0, j, s, _, h2, hps =>
    ⟨by show s.2 = _; omega, by show s.1.ps = _; simpa using hps, by show s.1.acc = _; simp⟩
  | m + 1, j, s, hd, h2, hps => by
    have hs : V.Prims.posRest (PA π L tr) ht ((List.range' j (m + 1)).map (cntf p t)) s =
        V.Prims.posRest (PA π L tr) ht ((List.range' (j + 1) m).map (cntf p t))
          (aDraw (V.addPs ht (cntf p t j)) (aOf tr s.2) s.1, s.2 + 1) := by
      rw [List.range'_succ]; rfl
    have hps' : (aDraw (V.addPs ht (cntf p t j)) (aOf tr s.2) s.1).ps = posAll tr i0 ht (min t ((j + 1) * p)) := by
      simp only [aDraw, V.addPs, hps, cntf, h2]
      subst hp
      exact posAll_snoc tr i0 ht t j hp1 (by have := hd 0 (by omega); simpa using this)
    obtain ⟨e1, e2, e3⟩ := posRest_PA hp hp1 m (j + 1)
      (aDraw (V.addPs ht (cntf p t j)) (aOf tr s.2) s.1, s.2 + 1) (fun x hx ↦ by
      have := hd (x + 1) (by omega); rwa [show j + (x + 1) = j + 1 + x by omega] at this)
      (by show s.2 + 1 = i0 + (j + 1); omega) hps'
    rw [hs]
    refine ⟨by rw [e1]; omega, by rw [e2, show j + 1 + m = j + (m + 1) by omega], ?_⟩
    rw [e3]
    simp only [aDraw, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
      List.append_assoc, h2, Nat.add_zero, List.singleton_append]
    congr 2
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    congr 2
    omega

/-- **A position group** `pos i g` of a level with `d` draws (`p = ⌊128/ht⌋` positions each, `t` in all):
the nonce, `d` draws, and the positions `posAll` of those draws. -/
theorem item_pos {i g : ℕ} (hp1 : 1 ≤ V.Lev.per (L.getD i default)) (ht1 : 1 ≤ (L.getD i default).t) (s : AS) :
    segV π L tr [.pos i g] s = V.NV.val π (.rd s.1.off 8) ::
        (List.range (V.Lev.draws (L.getD i default))).map (fun x ↦ V.NV.val π (.draw (aOf tr (s.2 + x)))) ∧
      (nxt π L tr [.pos i g] s).2 = s.2 + V.Lev.draws (L.getD i default) ∧
      (nxt π L tr [.pos i g] s).1.ps = posAll tr s.2 (L.getD i default).ht (L.getD i default).t ∧
      (nxt π L tr [.pos i g] s).1.caps = s.1.caps := by
  generalize hl : L.getD i default = lev at hp1 ht1
  have hd1 : 1 ≤ V.Lev.draws lev := le_max_left _ _
  have hd : V.Lev.draws lev = (lev.t + lev.per - 1) / lev.per := by
    have : 1 ≤ (lev.t + lev.per - 1) / lev.per := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    simp only [V.Lev.draws]; omega
  obtain ⟨n, hn⟩ : ∃ n, V.Lev.draws lev = n + 1 := ⟨V.Lev.draws lev - 1, by omega⟩
  have hcn : V.Lev.cnts lev = cntf lev.per lev.t 0 :: (List.range' 1 n).map (cntf lev.per lev.t) := by
    simp only [V.Lev.cnts, hn, List.range_succ_eq_map, List.map_cons, List.map_map, List.range'_eq_map_range]
    refine List.cons_eq_cons.mpr ⟨rfl, ?_⟩
    apply List.map_congr_left
    intro x _
    simp only [Function.comp, cntf, Nat.succ_eq_add_one]
    rw [Nat.add_comm x 1]
  have hall : ∀ x < n + 1, x * lev.per < lev.t := fun x hx ↦
    lt_t_of_lt_d hp1 (by rw [← hd, hn]; exact hx)
  have key : ∀ t0 : AS, V.Prims.item (PA π L tr) L (.pos i g) t0 =
      V.Prims.posRest (PA π L tr) lev.ht ((List.range' 1 n).map (cntf lev.per lev.t))
        (aDraw (V.addPs lev.ht (cntf lev.per lev.t 0)) (aOf tr t0.2) (aRd π 8 { t0.1 with ps := [] }), t0.2 + 1) := by
    intro t0
    show V.Prims.posRest (PA π L tr) (L.getD i default).ht (V.Lev.cnts (L.getD i default)).tail _ = _
    rw [hl, hcn]
    rfl
  have hper : 128 / lev.ht = lev.per := rfl
  have hps0 : ∀ t0 : AS, (aDraw (V.addPs lev.ht (cntf lev.per lev.t 0)) (aOf tr t0.2)
      (aRd π 8 { t0.1 with ps := [] })).ps = posAll tr t0.2 lev.ht (min lev.t (1 * lev.per)) := by
    intro t0
    have := posAll_snoc tr t0.2 lev.ht lev.t 0 (by rw [hper]; exact hp1) (by rw [hper]; omega)
    rw [hper] at this
    simp only [Nat.zero_mul, Nat.min_zero, Nat.add_zero, Nat.zero_add] at this
    simp only [aDraw, aRd, V.addPs, cntf, Nat.zero_mul, Nat.sub_zero, List.nil_append]
    rw [← this]
    simp [posAll]
  obtain ⟨a1, a2, a3⟩ := posRest_PA π L tr (i0 := (clr s).2) hper hp1 n 1
    (aDraw (V.addPs lev.ht (cntf lev.per lev.t 0)) (aOf tr (clr s).2) (aRd π 8 { (clr s).1 with ps := [] }),
      (clr s).2 + 1) (fun x hx ↦ hall _ (by omega)) rfl (hps0 (clr s))
  obtain ⟨b1, b2, -⟩ := posRest_PA π L tr (i0 := s.2) hper hp1 n 1
    (aDraw (V.addPs lev.ht (cntf lev.per lev.t 0)) (aOf tr s.2) (aRd π 8 { s.1 with ps := [] }), s.2 + 1)
    (fun x hx ↦ hall _ (by omega)) rfl (hps0 s)
  rw [hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [segV_one, key, a3]
    simp only [aDraw, aRd, clr, List.map_append, List.map_reverse, List.reverse_append,
      List.reverse_reverse, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.range_succ_eq_map, List.map_map, Nat.add_zero, List.cons_append]
    congr 2
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    congr 3
    omega
  · rw [nxt_one, key, b1]; omega
  · rw [nxt_one, key, b2, show 1 + n = n + 1 by omega]
    congr 1
    have := t_le_d (t := lev.t) hp1
    rw [← hd, hn] at this
    exact Nat.min_eq_left this
  · rw [nxt_one, key, posRest_caps]; rfl

/-- **An opening** whose commitment's cap was read: one value `.rows i ps r` at the current positions. -/
theorem item_open {i : ℕ} (s : AS) (hc : i < s.1.caps.length) :
    ∃ r, segV π L tr [.open i] s = [.rows i s.1.ps r] ∧ (nxt π L tr [.open i] s).1.caps = s.1.caps := by
  rw [segV_one, nxt_one]
  show ∃ r, ((((PA π L tr).opn i (clr s)).1.acc.map (V.NV.val π)).reverse = _) ∧ ((PA π L tr).opn i s).1.caps = _
  have hx : s.1.caps[i]? = some s.1.caps[i] := List.getElem?_eq_getElem hc
  obtain ⟨o, ht, w⟩ := s.1.caps[i]
  simp only [PA, clr, hx]
  exact ⟨_, rfl, rfl⟩

end Caps

/-! ## Draw values as `E2` numbers -/

theorem e2Nat_chal (a : Digest) : Whir.e2Nat (e2OfE (Lvm.FS.chalOf a)) = Lvm6.Q.drawN a := by
  have h1 := answerBits_mod a
  rw [Lvm.VEq.answerBits_eq] at h1
  rw [← h1]
  simp only [Whir.e2Nat, e2OfE, LeanVM.Protocol.Verifier.eToNat]
  have b0 := ((Lvm.FS.chalOf a).limb 0).toBitVec.isLt
  have b1 := ((Lvm.FS.chalOf a).limb 1).toBitVec.isLt
  simp only [LeanVM.Protocol.Verifier.kToNat] at *
  omega

/-! ## V1's positions are W1's -/

theorem posE2_posAll (tr : Trace) {h c d T : ℕ} (hc : 0 < c) (hT : T ≤ d * c) (hcp : 128 / h = c) (i0 n : ℕ)
    (hn : d ≤ n) :
    List.ofFn (fun k : Fin T ↦ (Whir.posE2 h c d T hc hT (fun k' ↦ ((((List.range n).map fun m ↦
      Lvm.FS.chalOf (aOf tr (i0 + m)))).map e2OfE).getD k' 0) k : ℕ)) = posAll tr i0 h T := by
  apply List.ext_getElem (by simp [posAll])
  intro k h1 h2
  simp only [List.length_ofFn] at h1
  have hk : k / c < n := by
    have : k / c < d := (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
    omega
  simp only [List.getElem_ofFn, posAll, List.getElem_map, List.getElem_range, Whir.posE2, Lvm6.Q.posOf,
    Nat.shiftRight_eq_div_pow]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some]
  rw [e2Nat_chal, hcp, ← pow_mul, Nat.mul_comm h]

theorem rowsF_single {F : List Ev → ℕ × List ℕ} {E : List Ev} {i : ℕ} {ps : List ℕ} {r : List (List K)}
    (h : (i, ps) = F E) : RowsF F E [.rows i ps r] := by
  intro pre i' ps' r' post he
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, V.Val.rows.injEq] at he
    obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := he
    simpa using h
  | cons x pre' => simp at he

theorem rep_ps_keep (π : ByteArray) (L : List V.Lev) (tr : Trace) :
    ∀ m (t : AS), (V.Prims.rep (PA π L tr) ((PA π L tr).draw V.tt V.keepPs) m t).1.ps = t.1.ps
  | 0, _ => rfl
  | m + 1, _ => (rep_ps_keep π L tr m _).trans rfl

noncomputable def posEV : ℕ → List Ev → List ℕ
  | 0, E => List.ofFn fun k : Fin 75 ↦
      (Whir.posE2 20 6 13 75 (by decide) (by decide) (fun k' ↦ (lastS E 14).getD k' 0) k : ℕ)
  | 1, E => List.ofFn fun k : Fin 46 ↦
      (Whir.posE2 18 7 7 46 (by decide) (by decide) (fun k' ↦ (lastS E 8).getD k' 0) k : ℕ)
  | _, E => List.ofFn fun k : Fin 17 ↦
      (Whir.posE2 17 7 3 17 (by decide) (by decide) (fun k' ↦ (lastS E 3).getD k' 0) k : ℕ)

noncomputable def depEV (E : List Ev) : ℕ × List ℕ := (qcount E, posEV (qcount E) E)

section Blocks

variable (π : ByteArray) (tr : Trace)

/-- What the draws between a position group and its opening do: draws, positions and caps kept. -/
def ExOK (ex : List V.Item) (ne : ℕ) : Prop :=
  ∀ t : AS, segV π levsPQ2 tr ex t = (List.range ne).map (fun x ↦ V.NV.val π (.draw (aOf tr (t.2 + x)))) ∧
    (nxt π levsPQ2 tr ex t).1.ps = t.1.ps ∧ (nxt π levsPQ2 tr ex t).1.caps = t.1.caps

theorem exOK_nil : ExOK π tr [] 0 := fun _ ↦ ⟨rfl, rfl, rfl⟩

theorem exOK_D1 : ExOK π tr [.D 1] 1 := fun t ↦
  ⟨(item_D π levsPQ2 tr 1 t).1, rep_ps_keep π levsPQ2 tr 1 t,
    rep_caps π levsPQ2 tr (f := (PA π levsPQ2 tr).draw V.tt V.keepPs) (fun _ ↦ rfl) 1 t⟩

/-- **A position group, the draws after it, the opening**: the opening value is `depEV` of the values before. -/
theorem rowsF_block {j g : ℕ} {ex : List V.Item} {ne : ℕ} (hex : ExOK π tr ex ne) {h c T d : ℕ} (hc : 0 < c)
    (hT : T ≤ d * c) (hT1 : 1 ≤ T)
    (hlev : (levsPQ2.getD j default).ht = h ∧ (levsPQ2.getD j default).t = T ∧
      V.Lev.per (levsPQ2.getD j default) = c ∧ V.Lev.draws (levsPQ2.getD j default) = d)
    (hpos : ∀ E, posEV j E = List.ofFn fun k : Fin T ↦
      (Whir.posE2 h c d T hc hT (fun k' ↦ (lastS E (d + ne)).getD k' 0) k : ℕ))
    (s : AS) (E : List Ev) (hq : qcount E = j) (hcap : j < s.1.caps.length) :
    RowsF depEV E (segV π levsPQ2 tr ([.pos j g] ++ ex ++ [.open j]) s) ∧
      qcount ((segV π levsPQ2 tr ([.pos j g] ++ ex ++ [.open j]) s).map toEv) = 1 ∧
      (nxt π levsPQ2 tr ([.pos j g] ++ ex ++ [.open j]) s).1.caps = s.1.caps := by
  obtain ⟨hht, hTT, hper, hdd⟩ := hlev
  obtain ⟨v1, n1, p1, c1⟩ := item_pos π levsPQ2 tr (i := j) (g := g) (by omega) (by omega) s
  obtain ⟨v2, p2, c2⟩ := hex (nxt π levsPQ2 tr [.pos j g] s)
  obtain ⟨r, v3, c3⟩ := item_open π levsPQ2 tr (i := j)
    (nxt π levsPQ2 tr ex (nxt π levsPQ2 tr [.pos j g] s)) (by rw [c2, c1]; exact hcap)
  rw [hdd] at v1 n1
  rw [hht, hTT] at p1
  have hseg : segV π levsPQ2 tr ([.pos j g] ++ ex ++ [.open j]) s =
      (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl π).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf tr (s.2 + m))).map V.Val.c) ++
      [.rows j (posAll tr s.2 h T) r] := by
    rw [segV_append, segV_append, nxt_append, v1, v2, v3, p2, p1, n1]
    simp only [List.range_add, List.map_append, List.map_map, List.cons_append, List.append_assoc,
      Function.comp_def, V.NV.val, Nat.add_assoc]
  have hnr : NoRows (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl π).drop s.1.off).take 8)) ::
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf tr (s.2 + m))).map V.Val.c) := by
    intro v hv i ps r'
    simp only [List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> simp
  have hev : (V.Val.e (Lvm.FS.eOfBytes (((Lvm.Replay.bl π).drop s.1.off).take 8)) ::
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf tr (s.2 + m))).map V.Val.c).map toEv =
      Ev.read (Lvm.FS.eOfBytes (((Lvm.Replay.bl π).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf tr (s.2 + m))).map Ev.sample := by
    simp only [List.map_cons, List.map_map, Function.comp_def, toEv]
  rw [hseg]
  refine ⟨rowsF_append (rowsF_noRows hnr) (rowsF_single ?_), ?_, ?_⟩
  · have hl := lastS_grp E (Lvm.FS.eOfBytes (((Lvm.Replay.bl π).drop s.1.off).take 8))
      ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf tr (s.2 + m)))
    rw [List.length_map, List.length_range] at hl
    have hq' : qcount (E ++ Ev.read (Lvm.FS.eOfBytes (((Lvm.Replay.bl π).drop s.1.off).take 8)) ::
        ((List.range (d + ne)).map fun m ↦ Lvm.FS.chalOf (aOf tr (s.2 + m))).map Ev.sample) = j := by
      rw [qcount_append, qcount_grp, hq, Nat.add_zero]
    rw [hev, depEV, hq', hpos, hl]
    have hcp : 128 / h = c := by rw [← hht, ← hper]; rfl
    rw [posE2_posAll tr hc hT hcp s.2 (d + ne) (by omega)]
  · rw [List.map_append, qcount_append, qcount_noRows hnr]; simp [qcount, toEv, isQ]
  · rw [nxt_append, nxt_append, c3, c2, c1]

end Blocks

def pre0EV : List V.Item := rep 5 [.E 4, .G 9, .D 1] ++
  [.E 5, .B, .cap 1, .B, .G 16, .D 16, .E 1]

def pre1EV : List V.Item := rep 4 [.E 4, .G 9, .D 1] ++
  [.E 4, .B, .cap 2, .B, .G gSmpPQ2, .D (2 * samplesPQ2 - 1), .E samplesPQ2, .B]

def pre2EV : List V.Item := rep scRoundsPQ2 [.E 2, .G gScPQ2] ++
  [.E hLenPQ2, .G gZetaPQ2, .E (vLenPQ2 - 1), .G gGammaPQ2, .D (gammaDrawsPQ2 - 1), .K gWordsPQ2, .B]

def levelEV (p : List V.Item) (i g : ℕ) (ex : List V.Item) :=
  p ++ ([.pos i g] ++ ex ++ [.open i])

def openingEV : List V.Item :=
  levelEV pre0EV 0 17 [.D 1] ++ (levelEV pre1EV 1 16 [.D 1] ++ levelEV pre2EV 2 gQueryPQ2 [])

def batchItemsEV : List V.Item := [.B, .G P17.gRing]
def prefixEV := P17.commitPart ++ (rideItemsEV ++ batchItemsEV)

theorem scheduleEV :
    itsPQ2 = P17.commitPart ++ (rideItemsEV ++ (batchItemsEV ++ openingEV)) ∧
    openingEV = Ride.itemsOf s66PQ2 ∧
    (prefixEV.map capsN).sum = 1 ∧ prefixEV.all pcB = true ∧
    rideItemsEV.all plainB = true ∧ batchItemsEV.all plainB = true := by decide +kernel

theorem rowsLevelEV (π : ByteArray) (tr : Trace)
    {j g : ℕ} {ex : List V.Item} {ne : ℕ} (hex : ExOK π tr ex ne)
    {h c T d : ℕ} (hc : 0 < c) (hT : T ≤ d * c) (hT1 : 1 ≤ T)
    (hlev : (levsPQ2.getD j default).ht = h ∧ (levsPQ2.getD j default).t = T ∧
      V.Lev.per (levsPQ2.getD j default) = c ∧ V.Lev.draws (levsPQ2.getD j default) = d)
    (hpos : ∀ E, posEV j E = List.ofFn fun k : Fin T ↦
      (Whir.posE2 h c d T hc hT (fun k' ↦ (lastS E (d + ne)).getD k' 0) k : ℕ))
    (p : List V.Item) (hp : p.all pcB = true)
    (s : AS) (E : List Ev) (hq : qcount E = j) (hcap : j < s.1.caps.length + (p.map capsN).sum) :
    RowsF depEV E (segV π levsPQ2 tr (levelEV p j g ex) s) ∧
    qcount (E ++ (segV π levsPQ2 tr (levelEV p j g ex) s).map toEv) = j + 1 ∧
    (nxt π levsPQ2 tr (levelEV p j g ex) s).1.caps.length = s.1.caps.length + (p.map capsN).sum := by
  rw [levelEV, segV_append, nxt_append]
  have hn := noRows_pc π levsPQ2 tr p (List.all_eq_true.mp hp) s
  have he : qcount (E ++ (segV π levsPQ2 tr p s).map toEv) = j := by
    rw [qcount_append, qcount_noRows hn, hq, Nat.add_zero]
  obtain ⟨b1, b2, b3⟩ := rowsF_block π tr (g := g) hex hc hT hT1 hlev hpos
    (nxt π levsPQ2 tr p s) _ he (by rw [walk_caps]; exact hcap)
  refine ⟨rowsF_append (rowsF_noRows hn) b1, ?_, ?_⟩
  · rw [List.map_append, ← List.append_assoc, qcount_append, he, b2]
  · rw [b3, walk_caps]

theorem rowsOpeningEV (π : ByteArray) (tr : Trace) (s : AS) (hs : s.1.caps.length = 1) :
    RowsF depEV [] (segV π levsPQ2 tr openingEV s) ∧
    qcount ((segV π levsPQ2 tr openingEV s).map toEv) = 3 := by
  rw [openingEV, segV_append, segV_append]
  obtain ⟨r0, e0, k0⟩ := rowsLevelEV π tr (g := 17) (j := 0) (h := 20) (c := 6) (d := 13) (T := 75)
    (exOK_D1 π tr) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ rfl)
    pre0EV (by decide) s [] rfl (by rw [hs]; decide)
  obtain ⟨r1, e1, k1⟩ := rowsLevelEV π tr (g := 16) (j := 1) (h := 18) (c := 7) (d := 7) (T := 46)
    (exOK_D1 π tr) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ rfl)
    pre1EV (by decide) _ _ e0 (by rw [k0, hs]; decide)
  obtain ⟨r2, e2, _⟩ := rowsLevelEV π tr (g := gQueryPQ2) (j := 2) (h := 17) (c := 7) (d := 3) (T := 17)
    (exOK_nil π tr) (by decide) (by decide) (by decide) (by decide) (fun _ ↦ rfl)
    pre2EV (by decide) _ _ e1 (by rw [k1, k0, hs]; decide)
  refine ⟨rowsF_append r0 (rowsF_append r1 r2), ?_⟩
  simpa only [List.nil_append, List.map_append, List.append_assoc] using e2

open Multiproof.SmallCaps2 (vS2)

def initEV (tr : Trace) : AS := (⟨V.hdrLen vS2, ByteArray.empty, aOf tr 1, [], [], [], 0⟩, 2)

def atEV (π : ByteArray) (tr : Trace) (p : List V.Item) :=
  nxt π levsPQ2 tr p (initEV tr)

def readEV (π : ByteArray) (tr : Trace) (pre part : List V.Item) :=
  segV π levsPQ2 tr part (atEV π tr pre)

theorem rawAccEV (v : V.VShape) (π : ByteArray) (tr : Trace) :
    ((accOfV v π tr).map (V.NV.val π)).reverse =
      segV π v.levs tr v.sched (⟨V.hdrLen v, ByteArray.empty, aOf tr 1, [], [], [], 0⟩, 2) := rfl

theorem fourEV (π : ByteArray) (tr : Trace) (a b c d : List V.Item) :
    segV π levsPQ2 tr (a ++ (b ++ (c ++ d))) (initEV tr) =
      readEV π tr [] a ++ (readEV π tr a b ++
        (readEV π tr (a ++ b) c ++ readEV π tr (a ++ (b ++ c)) d)) := by
  unfold readEV atEV
  rw [segV_append, segV_append, segV_append, nxt_append, nxt_append, nxt_append]
  rfl

theorem splitAccEV (π : ByteArray) (tr : Trace) :
    ((accOfV vS2 π tr).map (V.NV.val π)).reverse =
      readEV π tr [] P17.commitPart ++
        (readEV π tr P17.commitPart rideItemsEV ++
          (readEV π tr (P17.commitPart ++ rideItemsEV) batchItemsEV ++
            readEV π tr prefixEV openingEV)) := by
  have hL : vS2.levs = levsPQ2 := rfl
  have hS : vS2.sched = itsPQ2 := rfl
  rw [rawAccEV, hL, hS, scheduleEV.1]
  exact fourEV π tr P17.commitPart rideItemsEV batchItemsEV openingEV

theorem actualOpeningEV (π : ByteArray) (tr : Trace) :
    RowsF depEV [] (readEV π tr prefixEV openingEV) ∧
    qcount ((readEV π tr prefixEV openingEV).map toEv) = 3 := by
  refine rowsOpeningEV π tr _ ?_
  rw [atEV, walk_caps, scheduleEV.2.2.1]
  rfl


end Lvm6.Node2.EV

namespace Lvm6.Node2.EV
open RecursionFast Lvm Lvm.Replay Lvm6.Node LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Whir Lvm6.Whir.PQ Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.Inner17
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.Whir.PQ2Iface

theorem noOpenInnerEV : ∀ i, Op.opn i ∉ innerDOps := by
  intro i h
  simp [innerDOps, scRoundOps] at h

theorem tailQueryEV {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (ks na ht wd i gs gQ : ℕ)
    (ok : (Fin (ks + 1) → E2) → Bool) (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (F : List Ev → ℕ × List ℕ) (E : List Ev) (hF : ∀ l, qcount l = 0 →
      F (E ++ l) = (i, List.ofFn fun k ↦ (Whir.qPos L (lastS (E ++ l) (L.kq + 2)) k : ℕ))) :
    QN F (tailPQ L chalE2 ks na ht wd i gs gQ ok vals) E := by
  unfold tailPQ
  refine qn_bind_noq (follows_readFs _) (no_opn_replicate_rd _) fun l1 _ _ c1 ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun l1b _ _ c1b ↦ ?_
  refine qn_bind_noq (os := [.cap ht wd]) ⟨rfl, rfl⟩ (by simp) fun l2 _ _ c2 ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun l3 _ _ c3 ↦ ?_
  refine qn_bind_noq (follows_grp _ _) (no_opn_grp _) fun l4 _ _ c4 ↦ ?_
  refine qn_bind_noq PQ2Iface.follows_require (by simp) fun l4b _ _ c4b ↦ ?_
  refine qn_bind_noq (follows_readFs _) (no_opn_replicate_rd _) fun l5 _ _ c5 ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun l5b _ _ c5b ↦ ?_
  refine qn_bind (qn_of_follows F (follows_grp _ _) (no_opn_grp _) _) fun l6 qv h6 ↦ ?_
  obtain ⟨x, cs, rfl, hcs, rfl⟩ := grp6_after (g := gQ) (k := L.kq + 1) h6
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ret _ _
  have h := hF (l1 ++ l1b ++ l2 ++ l3 ++ l4 ++ l4b ++ l5 ++ l5b ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append, c1, c1b, c2, c3, c4, c4b, c5, c5b, qcount_grp])
  have hl := lastS_grp (E ++ l1 ++ l1b ++ l2 ++ l3 ++ l4 ++ l4b ++ l5 ++ l5b) x cs
  simp only [List.append_assoc] at h hl ⊢
  rw [h, ← hcs, hl]

theorem finalQueryEV {WI : WtIface E2} {n ℓ ks : ℕ} (V : FinPQ WI n ℓ ks)
    (s : Fin (ks + 1) → E2) (v : List E2) (b : V.β)
    (F : List Ev → ℕ × List ℕ) (E : List Ev) (hF : ∀ l, qcount l = 0 →
      F (E ++ l) = (V.i, List.ofFn fun k ↦ (V.pos (Whir.gv (lastS (E ++ l) (V.kq + 1))) k : ℕ))) :
    QN F (termPQ chalE2 V s v b) E := by
  unfold termPQ
  refine qn_bind_noq (follows_grp _ _) (no_opn_grp _) fun a _ _ ca ↦ ?_
  refine qn_bind_noq (PQ2Iface.follows_kReads _) (no_opn_replicate_rd _) fun d _ _ cd ↦ ?_
  refine qn_bind_noq PQ2Iface.follows_require (by simp) fun e _ _ ce ↦ ?_
  refine qn_bind_noq (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (by simp) fun f _ _ cf ↦ ?_
  refine qn_bind (qn_of_follows F (follows_grp _ _) (no_opn_grp _) _) fun q qv hq ↦ ?_
  obtain ⟨x, cs, rfl, hcs, rfl⟩ := grp6_after (g := V.gq) (k := V.kq) hq
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ite (fun _ ↦ qn_ret _ _) fun _ ↦ qn_fail _
  have h := hF (a ++ d ++ e ++ f ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append, ca, cd, ce, cf, qcount_grp])
  have hl := lastS_grp (E ++ a ++ d ++ e ++ f) x cs
  simp only [List.append_assoc] at h hl ⊢
  rw [hcs] at hl
  rw [h, hl]

theorem queriesEV (cl : (List E2 → E2) × E2) : QN depEV (whirPPQ2 cl) [] := by
  unfold whirPPQ2 ladPQ2_17
  dsimp only [ladPQP, finPQP]
  refine qn_bind_noq (follows_roundsP mid0.g 5) (no_opn_rounds _) fun l0 r0 _ c0 ↦ ?_
  refine qn_bind (qn_tailP mid0.L _ _ _ _ _ _ depEV _ fun l hl ↦ ?_) fun l1 o0 h1 ↦ ?_
  · simp only [depEV, List.nil_append, qcount_append, c0, hl]
    rfl
  have c1 := qcount_of_follows _ _ l1 (follows_tailP _ _ _ _ _ _ _) h1
  have c1' : qcount l1 = 1 := c1.trans (by decide)
  refine qn_bind_noq (follows_roundsP mid1PQ_17.g 4) (no_opn_rounds _) fun l2 r1 _ c2 ↦ ?_
  refine qn_bind (tailQueryEV mid1PQ_17.L _ _ _ _ _ _ _ _ _ depEV _ fun l hl ↦ ?_) fun l3 o1 h3 ↦ ?_
  · simp only [depEV, List.nil_append, qcount_append, c0, c1', c2, hl]
    rfl
  have c3 := qcount_of_follows _ _ l3 (follows_tailPQ _ _ _ _ _ _ _ _ _ _) h3
  have c3' : qcount l3 = 1 := c3.trans (by decide)
  refine qn_bind_noq (follows_innerD _ _ o1.s o1.v) noOpenInnerEV fun l4 b _ c4 ↦ ?_
  refine finalQueryEV (V2 bFmt) _ _ _ _ _ fun l hl ↦ ?_
  simp only [depEV, List.nil_append, qcount_append, c0, c1', c2, c3', c4, hl]
  rfl

end Lvm6.Node2.EV

namespace Lvm6.Node2.EV
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.PQ2Params17 Lvm6.K.RideP.EV Lvm6.Node.Dep Lvm6.QC.Frob6
open Multiproof.SmallCaps2 (vS2)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)

theorem afterV_drawN {α : Type} : ∀ (cs : List E) (f : List E → VerifierProgram α),
    afterV (Lvm6.drawN cs.length f) (cs.map V.Val.c) = afterV (f cs) []
  | [], _ => rfl
  | c :: cs, f => afterV_drawN cs fun cs' ↦ f (c :: cs')

/-- **`commit6` returns** on values of its kinds (a cap of level 0's shape, the bind, the nonce, the ground
draw `x0`, `M − 1` draws, a scalar) when the ground draw passes its grind. -/
theorem commit_after (sh : Shape) {vc : List V.Val} (x0 : E)
    (hp : LeanVM.Protocol.Verifier.powOK (sh.lvl 0).gOod x0)
    (h : ∃ (xB n y : E) (f : ℕ → E), vc = [.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] ++
      ([.c xB] ++ ([.e n, .c x0] ++ (((List.range (sh.M - 1)).map f).map V.Val.c ++ [.e y])))) :
    ∃ c0, afterV (commit6 sh) vc = some (.ret c0) := by
  obtain ⟨xB, n, y, f, rfl⟩ := h
  have hcap : afterV (VerifierProgram.readCommitment (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd)
      [.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] = some (.ret ()) := by
    simp [afterV, VerifierProgram.readCommitment]
  have hsep : afterV e2Sep [.c xB] = some (.ret ()) := rfl
  have hgrp : afterV (grp6 (sh.lvl 0).gOod (sh.M - 1)) ([.e n, .c x0] ++ ((List.range (sh.M - 1)).map f).map V.Val.c) =
      some (.ret (e2OfE x0 :: ((List.range (sh.M - 1)).map f).map e2OfE)) := by
    have e := afterV_drawN ((List.range (sh.M - 1)).map f)
      (fun cs ↦ (VerifierProgram.ret (e2OfE x0 :: cs.map e2OfE) : VerifierProgram (List E2)))
    rw [List.length_map, List.length_range] at e
    show afterV (if LeanVM.Protocol.Verifier.powOK (sh.lvl 0).gOod x0 then
      Lvm6.drawN (sh.M - 1) (fun cs ↦ VerifierProgram.ret (e2OfE x0 :: cs.map e2OfE)) else .fail)
        (((List.range (sh.M - 1)).map f).map V.Val.c) = _
    simp only [hp, ↓reduceIte]
    rw [e]
    rfl
  have hread : afterV e2Read [.e y] = some (.ret (e2OfE y)) := rfl
  rw [show [V.Val.e n, .c x0] ++ (((List.range (sh.M - 1)).map f).map V.Val.c ++ [.e y]) =
    ([.e n, .c x0] ++ ((List.range (sh.M - 1)).map f).map V.Val.c) ++ ([.e y] ++ []) by simp]
  rw [commit6, afterV_bind_append _ hcap, afterV_bind_append _ hsep, afterV_bind_append _ hgrp,
    afterV_bind_append _ hread]
  exact ⟨_, rfl⟩


theorem commitEV (π : ByteArray) (tr : Trace)
    (hp : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod (Lvm.FS.chalOf (aOf tr
      (nxt π levsPQ2 tr [.B] (nxt π levsPQ2 tr [.cap 0] (initEV tr))).2))) :
    ∃ c0, afterV (commit6 P17) (readEV π tr [] P17.commitPart) = some (.ret c0) := by
  have commitPart_eq : P17.commitPart = [.cap 0, .B, .G (P17.lvl 0).gOod, .D (P17.M - 1), .E 1] := rfl
  have hD : ∀ (t : AS) (k : ℕ), (List.range k).map (fun j ↦ V.NV.val π (.draw (aOf tr (t.2 + j)))) =
      ((List.range k).map fun j ↦ Lvm.FS.chalOf (aOf tr (t.2 + j))).map V.Val.c := fun t k ↦ by
    rw [List.map_map]; rfl
  refine commit_after P17 _ hp ?_
  rw [show readEV π tr [] P17.commitPart = segV π levsPQ2 tr P17.commitPart (initEV tr) from rfl, commitPart_eq,
    segV_cons π levsPQ2 tr (.cap 0), segV_cons π levsPQ2 tr .B,
    segV_cons π levsPQ2 tr (.G _), segV_cons π levsPQ2 tr (.D _), (item_cap π levsPQ2 tr 0 _).1,
    (item_B π levsPQ2 tr _).1, (item_G π levsPQ2 tr _ _).1, (item_D π levsPQ2 tr _ _).1,
    (item_E π levsPQ2 tr _ _).1, hD]
  exact ⟨_, _, _, _, rfl⟩

theorem noRowsEV (π : ByteArray) (tr : Trace) :
    NoRows (readEV π tr P17.commitPart rideItemsEV) ∧
    NoRows (readEV π tr (P17.commitPart ++ rideItemsEV) batchItemsEV) := by
  have pc : ∀ it ∈ prefixEV, pcB it = true := List.all_eq_true.mp scheduleEV.2.2.2.1
  constructor
  · exact noRows_pc π levsPQ2 tr rideItemsEV
      (fun it hi ↦ pc it (List.mem_append_right _ (List.mem_append_left _ hi))) _
  · exact noRows_pc π levsPQ2 tr batchItemsEV
      (fun it hi ↦ pc it (List.mem_append_right _ (List.mem_append_right _ hi))) _

theorem queryReplayEV {M : Mem} {p : VerifierProgram Bool} {vs : List V.Val}
    {lay : List QC.OEv} (h : QC.RunsO M lay p (fun y ↦ y = true))
    (hp : QC.PowLayO M lay) (he : QC.OEvMatch M lay (vs.map toEv))
    (hq : QN depEV p []) (hr : RowsF depEV [] vs) :
    afterV p vs = some (.ret true) := by
  obtain ⟨out, ha, ho⟩ := afterV_of_runsO_q (p := p) (vs := vs) h hp he
    (qAgree_of_qn depEV p vs [] hq hr)
  exact ha.trans (congrArg (fun b ↦ some (VerifierProgram.ret b)) ho)

theorem whirAtEV (inst : Hdr → Ty.TyInst6) (cl : StackClaim6) :
    (phasesFEV inst).whir P17 cl = whirPPQ2 cl := by
  change whirAt whirPPQ2 P17 cl = _
  unfold whirAt
  rw [ite_eq_left (by decide : openKey P17 = true)]

theorem verifyOpenEV {M : Mem} {π : ByteArray} {tr : Trace} {inst : Hdr → Ty.TyInst6}
    {cl : StackClaim6} {lay : List QC.OEv}
    (h : QC.RunsO M lay (whirPPQ2 cl) (fun y ↦ y = true))
    (hp : QC.PowLayO M lay)
    (he : QC.OEvMatch M lay ((readEV π tr prefixEV openingEV).map toEv)) :
    afterV ((phasesFEV inst).whir P17 cl) (readEV π tr prefixEV openingEV) = some (.ret true) := by
  rw [whirAtEV]
  exact queryReplayEV (p := whirPPQ2 cl) (vs := readEV π tr prefixEV openingEV)
    h hp he (queriesEV cl) (actualOpeningEV π tr).1

theorem transcriptEV {c : Ctx} {M : Mem}
    (B : V.TyBase6) (hB : V.staticOk6 B = true) (vk : Digest) (π : ByteArray) (tr : Trace)
    (gate : Cell) (hg : gate.val M = 1)
    (hT : Lvm6.Node.Hdr.TyIn M B.Ti (hdrOfV vS2 π))
    (hPC : LeanVM.Protocol.Verifier.powOK (P17.lvl 0).gOod (Lvm.FS.chalOf (aOf tr
      (nxt π levsPQ2 tr [.B] (nxt π levsPQ2 tr [.cap 0] (initEV tr))).2)))
    (hp : PowLay M (layItems rideItemsEV Lvm6.Node.aTree))
    (he : EvMatch M (layItems rideItemsEV Lvm6.Node.aTree)
      ((readEV π tr P17.commitPart rideItemsEV).map toEv))
    (hpR : QC.PowLayO M (layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82)))
    (heR : QC.OEvMatch M (layBatchOnly6 P17.gRing (laneAt geo2 i2R + 82))
      ((readEV π tr (P17.commitPart ++ rideItemsEV) batchItemsEV).map toEv))
    {lay : List QC.OEv} (hpO : QC.PowLayO M lay)
    (heO : QC.OEvMatch M lay ((readEV π tr prefixEV openingEV).map toEv)) :
    HsA c M (node6E2 B.Ti (pubCOf B.Ti.lay) ainC yInC ownC ownYC gate) fun o ↦
      (Ty.PhiQE B.Ti.Q B.Ti.lay (ownC.map (ev2 M)) = ev2 M ownYC →
        (∀ c0, afterV (commit6 P17) (readEV π tr [] P17.commitPart) = some (.ret c0) →
          ∀ r, MiddleRep M B.Ti (hdrOfV vS2 π) o r →
          QC.RunsO M lay (whirPPQ2 (evBatch M (laneAt geo2 i2R) c0 r)) (fun y ↦ y = true)) →
        F6FT (fun _ ↦ vS2) (phasesFEV (V.inst6 B hB)) P17 vk π (accOfV vS2 π tr) = true ∧
        V.EV.FREVX (V.inst6 B hB) (fun _ ↦ B.P.eval) vS2 P17 π (accOfV vS2 π tr) = true) := by
  obtain ⟨c0, hc⟩ := commitEV π tr hPC
  obtain ⟨pm, pr⟩ := noRowsEV π tr
  refine hsA_mono (deployedEV B hB vS2 vk π gate hg hT (splitAccEV π tr) (c0 := c0)
    hc hp pm he hpR pr heR) fun o ho hv hw ↦ ?_
  exact ho.2 hv fun r h ↦ verifyOpenEV (hw c0 hc r h) hpO heO

end Lvm6.Node2.EV
