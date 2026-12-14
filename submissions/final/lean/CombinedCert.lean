import CombinedBudget
import CombinedWire
import Subfield32GlueXBClose
import Subfield32GlueXBInd
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem wf_projectedReadMIR
  noLoop_projectedReadMIR outs_projectedReadMIR hasOut_projectedReadMIR cost_projectedReadMIR
  size_projectedReadMIR logicalAnswer ledger_slack)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB FrontSegB frontHeapB pick6_eq_decDB BackB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 schemeU scheme3 schemeBU ΦU K0 K1 K3 V3_off V3_v2 V3_on Ex3_off Ex3_on
  K3_ext_off K1_B SIU ExtU G6_of_ExtU accA exA Ex_hdrU hdrKey6_of_ExU shOf_take
  isBH isB isBH_take Rel_mono3 DD VScU3_not_isB VScU3_isB VSc6_isF VScU_not_isF refA
  esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ SIB followsP₂ qlenAll_P₂)
open Lvm6.VB (ok₂ hdrB_of_ok ok_schemeBU hngOf K0_εB_eq)
open scoped NNReal ENNReal

theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExT (schemeBU Φ vk P₂' ok₂') (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ BadT L) (hp : Lvm6.Subfield32.Deployed.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h)
    (hgw : Lvm6.Subfield32.Deployed.GWB cl h) :
    Inv (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M ∧
      (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  have hFull : ¬ Lvm.FS.Bad L := fun h => hBad (Or.inl h)
  have hNodup : (L.map logicalAnswer).Nodup := Classical.byContradiction fun h => hBad (Or.inr (Or.inl h))
  obtain ⟨hc, hcm, hfor⟩ := front_histBT Φ vk P₂' ok₂' hF hQ hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC (c := c) hNodup hπ hexp hM hDom.2.1 hDom.2.2 (notStateHit_of_notBad6 hFull)
  have hszF : 67108864 ≤ (frontStBC (extractorInput c π L)).M.size := by
    rw [frontStBC, size_sem, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [XB.mem6B]; omega
  have hnodup : (fillTabBC.map fun e => e.2.2).Nodup := by
    rw [fillTabBC_facts.2.1]; exact fill_okB.2.1
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTabBC _ m1 hszF
    fillTabBC_facts.1 hnodup
  have hnotin : ∀ {y : Nat}, (y < 33554432 ∨ 67108864 ≤ y) → y ∉ fillTabBC.map fun e => e.2.2 := fun hy => by
    rw [fillTabBC_facts.2.1]; exact XB.notin_dstsB hy
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillStBC c π L).M y = rd (frontStBC (extractorInput c π L)).M y := fun y hy hy' =>
    f2 y hy (hnotin hy')
  have hRows : RowsDB (fillStBC c π L).M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBT i L (XB.capB raw i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p => by simp [rowsBT, Multiproof.TruncatedMerkle.projectedRow, xRowOf], fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw : 134217728 ≤ wBB i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          norm_num [wBB]
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]
  have hSeg : Lvm6.Subfield32.XB.FrontSegB (fillStBC c π L).M h :=
    Lvm6.Subfield32.XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (c := c) hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor f1 m5 hr he)
  have hN := Lvm6.Subfield32.XB.n0_eqB hfor h1
  rw [hN] at hs
  have hsz : 2 ^ 33 ≤ (fillStBC c π L).M.size := by
    simp only [fillStBC, frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hMach := Lvm6.Subfield32.XB.mach_ofB (extractorInput c π L).toArray FDep XGB.cellsOK (fillStBC c π L) f3 hsz _ _
    (Lvm6.Subfield32.XB.frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := Lvm6.Subfield32.XB.chainDB _ (Lvm6.Subfield32.Desc.LvB FDep) 92 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz)
  rw [Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (Lvm6.Subfield32.Desc.descB FDep) (fillStBC c π L) := by
    simp only [preOutBC, Lvm6.CombinedCert.descBcC, Lvm6.Subfield32.Desc.descBcC, semXIR_seq, fillStBC, frontStBC]
  rw [hpre]
  simpa only [Lvm6.Subfield32.Desc.descB, Lvm6.Subfield32.Desc.descX6, semXIR_seq, Lvm6.Subfield32.XGB.lvRun] using And.intro y1 (And.intro y2 y3)

theorem extractB_compact (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, pB, hlen, hS, ⟨_hτ, hTG⟩, hA⟩ := hE
  obtain ⟨hcap, hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB hcap Lvm6.CombinedWire.VSBcompact vk c (hdrView P17B x) q hc hvk hb hx ⟨pB, hlen, hS, hTG, hA⟩

set_option maxRecDepth 4000 in
/-- Abstracted over `P` (like `Lvm6.VB.KBg`) so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk)) :=
  kcertOfInv (S := schemeBU (ΦU hB) vk P (ok₂ vk)) (εI := εI6) (εL := 0)
    (Ext := fun x h ↦ Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
    SI zero_le_εI6 (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    ((add_zero εI6).trans_lt εI6_lt_one)
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ Lvm6.CombinedCert.extractB_compact hB vk ((ok_schemeBU (ΦU hB) vk P (ok₂ vk) c x).symm.trans hok)
      (And.left hE))

theorem ext_of_avail_compactGT (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (vk : Digest)
    (L : Log) (c : Digest) (raw : Proof) (x : List UInt8) (h : List Ev) (hb : isB raw = true)
    (hμ : μT isBH (K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk (Lvm6.CombinedCert.KBcompactG P SI hF hB vk)) L < 1)
    (hacc : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c raw).runLog L = some true)
    (hE : ExT (schemeBU (ΦU hB) vk P (ok₂ vk)) (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h)) :
    Lvm6.Subfield32.Deployed.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
      (∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h) ∧ Lvm6.Subfield32.Deployed.GWB cl h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ :=
    final_goodT (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH _ L c raw hμ hacc
  have hFB : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
    fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  have hE3 := (Ex3T_on (ΦU hB) vk P (ok₂ vk) hFB
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = true := by
    rw [(ExT_hdrB hE).1, isBH_take raw _ (by decide)]; exact hb
  change (if isBH x = true then P x else _).Reachable h at hr
  change (if isBH x = true then P x else _).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then (Lvm6.CombinedCert.KBcompactG P SI hF hB vk).B x h else _) at hBd
  rw [hxb] at hr ha hBd
  simp only [↓reduceIte] at hr ha hBd
  have hD : (SI x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  obtain ⟨⟨hp, -⟩, hrg⟩ := (SI x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  exact ⟨hp, hrg⟩

theorem ext_of_avail3T (hB : V.staticOk6 V.base6 = true) (P : List UInt8 → VerifierProgram Bool)
    (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk)))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false) (hf : V.isF π = false)
    (hμ : μT isBH (K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KB) L < 1)
    (hacc : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c π).runLog L = some true)
    (hE : (schemeU (ΦU hB) vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) :
    ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ :=
    final_goodT (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH _ L c π hμ hacc
  have hE3 := (Ex3T_off (ΦU hB) (V.phasesFollowWU17 _) vk P (ok₂ vk)
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hf).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = false := by rw [(Ex_hdrU hE).1, isBH_take π 824 (by norm_num)]; exact hb
  change (if isBH x = true then _ else ((schemeU (ΦU hB) vk).P x)).Reachable h at hr
  change (if isBH x = true then _ else ((schemeU (ΦU hB) vk).P x)).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then KB.B x h else (K1 hB Lvm6.CombinedWire.VSBcompact vk).B x h) at hBd
  rw [hxb] at hr ha hBd
  simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
  rw [K1_B] at hBd
  have hD : (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  exact (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).post
    (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

theorem extA3T (hB : V.staticOk6 V.base6 = true) (P : List UInt8 → VerifierProgram Bool)
    (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk)))
    (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = XB.EX6DB (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD c π L)
    (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hb : isB π = false) (hf : V.isF π = false)
    (hμ : μT isBH (K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KB) L < 1)
    (hacc3 : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c π).runLog L = some true) :
    (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c w) ∨
      EX c π L = ExT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH (K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KB).ext c π L := by
  have hacc : ((schemeU (ΦU hB) vk).V c π).runLog L = some true := by
    rwa [V3T_off (ΦU hB) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf] at hacc3
  have hlen : π.size = X.pz6 :=
    len6_whirAt (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) vk c π L hS (accA hB vk L c π hf hacc)
  rw [hEA c π L hlen]
  obtain ⟨w, hw, hR⟩ := final_lawT (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH (K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KB) L c π hμ hacc3
  have hw' := hw
  rw [Lvm6.CompactB.ExT_map (S := scheme3 (ΦU hB) vk P (ok₂ vk)) (isTrunc := isBH)] at hw'
  obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have hp : (schemeU (ΦU hB) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (Ex3T_off (ΦU hB) (V.phasesFollowWU17 _) vk P (ok₂ vk)
      (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hf).symm.trans hp3
  have hpA : (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (exA hB vk c π hf L).symm.trans hp
  have hxb : isBH x = false := by rw [(Ex_hdrU hp).1, isBH_take π 824 (by norm_num)]; exact hb
  by_cases hD : W.InDomW c π L
  · right
    rw [XB.EX6DB_dom _ _ hS hD, hw]
    have hx : shOf x = P17 := by rw [(Ex_hdrU hp).1, shOf_take, hf]; rfl
    have hG := G6_of_ExtU hB hx (Lvm6.CombinedCert.ext_of_avail3T hB P vk KB hb hf hμ hacc3 hp)
    have hFull : ¬ Lvm.FS.Bad L := fun hb' =>
      (muT_lt_one (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH hμ).1 (Or.inl hb')
    obtain ⟨hI, hO, hH⟩ := Cert.descendsD_memB (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) hpA hlen hD.2.1 hD.2.2
      hFull hG
    rw [Cert.ex6_some_memB (Whir.I6 P17) hS hlen hpA hI hO hH, K3_ext_off hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KB c x h hxb]
    show some (ExtSpec6 (Whir.I6 P17) c x h) = some (ExtSpec6 (Whir.I6U (shOf x)) c x h)
    rw [hx, Whir.I6U_key openKey_P17, X.I6_P]
  · left
    have hk : X.hdrKey6 π = vk := hdrKey6_of_ExU hp
    rw [XB.EX6DB_out _ _ hS hD, hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

def submissionCompact : Submission :=
  { XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact)
      (EXU3C (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (extXU3C DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) with
    V := VTw.VwithS (VScU3 Lvm6.CombinedWire.VSBcompact) }

theorem submissionCompact_eq :
    Lvm6.CombinedCert.submissionCompact = XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact)
      (EXU3C (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (extXU3C DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) := by
  simp only [Lvm6.CombinedCert.submissionCompact, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

theorem hEA_U3C :
    ∀ c π L, π.size = X.pz6 →
      EXU3C (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) c π L =
        XB.EX6DB (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD c π L :=
  fun _ _ _ hs => EXU3C_P17 _ _ _ _ hs

set_option maxRecDepth 4000 in
/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`** (abstracted over `P` so Lean never unfolds `progB`). -/
theorem certifiedCompactG (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : Lvm6.VB.QLenAll P)
    (hRepT : ∀ (hB : V.staticOk6 V.base6 = true) vk L c π,
      (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true →
      π.size ∈ sizesBC ∧
        ∃ front raw : Proof,
          expandFront π = some front ∧
          isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
          FrontMatches front raw ∧
          (VT (schemeBU (ΦU hB) vk P (ok₂ vk)) (fun _ => true) c raw).runLog L = some true) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact := by
  rw [Lvm6.CombinedCert.submissionCompact_eq]
  set EX := EXU3C (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)
  set extX := extXU3C DD (.blk []) (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)
  have hq : ∀ H vk c π, isS π = true → ((VScU3 Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.queries_VSBcompact H vk c π
  have hc : Computes extX EX XB.fuel6B := Lvm6.CombinedCert.computesU3C (accV (VScU3 Lvm6.CombinedWire.VSBcompact))
  have hsz : extX.body.size ≤ progCap := Lvm6.CombinedCert.sizeU3C
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU3C _ _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · by_cases hg : V.guard6 = true
    · set KBc := Lvm6.CombinedCert.KBcompactG P (hSIB hg) hF hg vk
      set K := K3 hg Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KBc
      have hε : εFST K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
        have he1 : K.ε = 0 := by
          show max (K1 hg Lvm6.CombinedWire.VSBcompact vk).ε KBc.ε = 0
          have e1 : (K1 hg Lvm6.CombinedWire.VSBcompact vk).ε = 0 := rfl
          have e2 : KBc.ε = 0 := rfl
          rw [e1, e2, max_self]
        have he2 : K.εB = 7 * (2 : ℝ≥0)⁻¹ ^ 131 := by
          show max (K1 hg Lvm6.CombinedWire.VSBcompact vk).εB KBc.εB = _
          have e1 : (K1 hg Lvm6.CombinedWire.VSBcompact vk).εB = εI6 + 0 := rfl
          have e2 : KBc.εB = εI6 + 0 := rfl
          rw [e1, e2, max_self, add_zero]
        unfold εFST
        rw [he1, zero_add, he2]
        exact ledger_slack
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      change KS (Rel ((submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).acc vk))
        ((submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).V vk) (submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).E
        (submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).ε (submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).qV
      rw [submissionOf_acc, submissionOf_ε]
      have k := (KState.congr (kstate_of_kcertT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K) (V' := Vwith (VScU3 Lvm6.CombinedWire.VSBcompact) vk) (E' := EX) (by
        intro L c π hl hμ hacc
        have hμ' : μT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L < 1 :=
          (muT_le_adjusted (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L).trans_lt hμ
        cases hS : isS π
        · left
          obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 Lvm6.CombinedWire.VSBcompact) vk c π hS hacc
          exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
        · rw [V_S (VScU3 Lvm6.CombinedWire.VSBcompact) vk c π hS] at hacc
          cases hb : isB π
          · rw [VScU3_not_isB Lvm6.CombinedWire.VSBcompact vk c π hb] at hacc
            cases hf : V.isF π
            · have hv : (VT (scheme3 (ΦU hg) vk P (ok₂ vk)) isBH c π).runLog L = some true := by
                rw [V3T_off (ΦU hg) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf]
                exact refA hg vk L c π hS hf (by rw [VScU_not_isF vk c π hf]; exact hacc)
              rcases Lvm6.CombinedCert.extA3T hg P vk KBc EX Lvm6.CombinedCert.hEA_U3C L c π hS hb hf hμ' hv with hw | he
              · exact .inl hw
              · exact .inr ⟨hv, he⟩
            · rw [VSc6_isF vk c π hf] at hacc
              cases L <;> simp [OProg.runLog] at hacc
          · left
            rw [VScU3_isB Lvm6.CombinedWire.VSBcompact vk c π hb] at hacc
            obtain ⟨hπsz, front, raw, hexp, hSraw, hBraw, hrawSz, hFM, haccBU⟩ := hRepT hg vk L c π hacc
            have hacc3 : (VT (scheme3 (ΦU hg) vk P (ok₂ vk)) isBH c raw).runLog L = some true := by
              rwa [V3T_on (ΦU hg) vk P (ok₂ vk) hFC c raw hBraw]
            obtain ⟨w, hw, hR⟩ := final_lawT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L c raw hμ' hacc3
            have hw' := hw
            rw [Lvm6.CompactB.ExT_map (S := scheme3 (ΦU hg) vk P (ok₂ vk)) (isTrunc := isBH)] at hw'
            obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
            have hp : ExT (schemeBU (ΦU hg) vk P (ok₂ vk)) (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h) :=
              (Ex3T_on (ΦU hg) vk P (ok₂ vk) hFC (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans hp3
            have hxb : isBH x = true := by
              rw [(ExT_hdrB hp).1, isBH_take raw _ (by simp only [V.hdrLen]; omega)]
              exact hBraw
            have hK3 : K.ext c x h = witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
              have e := UB.kcert3_ext (S₀ := Cert.schemeU1 (ΦU hg) vk) (p := isBH) (P₂ := P) (ok₂ := ok₂ vk)
                (c₃ := V.capOfL Cert.levs3) (o₃ := V.occL Cert.levs3) (r₃ := Cert.r3 (ΦU hg) vk)
                (cB := V.capOfL (levsB P17B)) (oB := V.occL (levsB P17B))
                (rB := fun _ => some (V.rwOf (sched6B P17B))) (K1 hg Lvm6.CombinedWire.VSBcompact vk) KBc c x h
              simp only [hxb, ↓reduceIte] at e
              exact e
            by_cases hD : W.InDomW c π L
            · obtain ⟨hpin, cl, hma, htie, hgw⟩ :=
                Lvm6.CombinedCert.ext_of_avail_compactGT P (hSIB hg) hF hg vk L c raw x h hBraw hμ' hacc3 hp
              obtain ⟨hI, hO, hH⟩ := Lvm6.CombinedCert.descendsBC (ΦU hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
                hπsz hexp hFM hD (muT_lt_one (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH hμ').1 hpin hma htie hgw
              have hTape := hdrTapeBC (c := c) (L := L) (sizesBC_ok _ hπsz).1 hexp hFM (ExT_hdrB hp).1
              have hEq := extEqBC_tape (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (.blk [])
                (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
              rw [hK3] at hR
              exact ⟨witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h), hEq, hR⟩
            · have hok : ok₂ vk c x = true :=
                (ok_schemeBU (ΦU hg) vk P (ok₂ vk) c x).symm.trans (ExT_ok hp)
              have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.2.1
              have hkRaw : X.hdrKey6 raw = vk := by
                have hx : x = raw.data.toList.take (hdrLen P17) := (ExT_hdrB hp).1
                rw [X.hdrKey6, ← hx]; exact hkey
              have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_of_front hπsz hexp hFM).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c w
              rw [show EX c π L = search (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
                unfold EX EXU3C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩)).mono hε
      exact k.ks fun H c π => V_queries_le (VScU3 Lvm6.CombinedWire.VSBcompact) H (hq H) vk c π
    · have hoff : VScU3 Lvm6.CombinedWire.VSBcompact = W.VSoff := Cert.VScU3_off Lvm6.CombinedWire.VSBcompact hg (Lvm6.CombinedWire.VSBcompact_off hg)
      have hS := W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) hEW vk hS
  · rw [show (XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).δ = 0 from submissionOf_δ (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX]
    exact complete (VScU3 Lvm6.CombinedWire.VSBcompact) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).δ = 0 from submissionOf_δ (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`.** -/
theorem certifiedCompact : CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  Lvm6.CombinedCert.certifiedCompactG P₂ SIB followsP₂ qlenAll_P₂ (fun hB vk L c π => Lvm6.CombinedWire.VSBcompact_replaysT (ΦU hB) L vk c π)

end Lvm6.CombinedCert
