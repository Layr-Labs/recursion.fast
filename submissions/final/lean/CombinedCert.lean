-- End-to-end `CertificateR` for `43L-ZeroQ-MCHG` (`P17` fallback + compact `M = 22` Shape B,
-- `43` lanes, `W = h42`, `ht = [26, 25, 23]`, `q = [21, 16, 14]`, `tail = 0`, Dynamic-pL `tightExact`)
-- over MCHG-Merkle `31/30/29 B` + tag-0 252-bit P17 at logCap `2^120` (`εFSMchg ≤ 2047·2^-139`: `εIB = 2023·2^-139`
-- plus the full-digest charge `24·2^-139`, and the MCHG rows' `2046·2^-139`; `BadOff ≤ 1·2^-139`; total `≤ 2^-128`,
-- `progCap ≤ 2^20`, `fuel = 2^48 + 8192·t`).
import CombinedBudget
import CombinedWire
import Subfield32GlueXBClose
import Subfield32GlueXBInd
import LvmFSGen

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Lvm6.CombinedCert

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal

theorem descendsBC (hR : Lvm6.CompactB.RegionsB) (hN0 : Lvm6.Subfield32.XB.NDBEq) (hFk : Lvm6.XB.FillOKB) (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8}
    {h h_rep : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExBip (schemeBU Φ vk P₂' ok₂') (fun _ => .mchg) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hsnq : SameNQ h h_rep)
    (hπ : SizeBC π.size) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hFB : ¬ FullBad L)
    (hp : Lvm6.Subfield32.Deployed.IDB.pinned h_rep) {cl : StackClaim6}
    (hma : cl.Multiaffine 22)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h_rep, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h_rep)
    (hgw : Lvm6.Subfield32.Deployed.GWB cl h_rep) :
    Inv (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M ∧
      (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M
        (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  obtain ⟨hSep, hc, hcm, hfor⟩ := front_histB_mchg Φ vk P₂' ok₂' (nodup_snd_of_not_fullBad hFB) hF hQ hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC hR (c := c) hπ hexp hM hDom.2.1 hDom.2.2
    (notStateHit_of_notFullBad hFB) hSep
  have hfor' : List.Forall₂ (XB.EvSrcB ((schemeBU Φ vk P₂' ok₂').atS x) raw L) XB.srcsB h_rep :=
    Lvm6.BipBridge.SameNQ.evSrcB hfor hsnq
  have hcm' : commits h_rep = (List.range 3).map (fun i =>
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++
        rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
          (XB.capB raw i) p)) :=
    (SameNQ.commits_eq hsnq).symm.trans hcm
  have hszF : 67108864 ≤ (frontStBC (extractorInput c π L)).M.size := by
    rw [frontStBC, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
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
  have hRows : RowsDB (fillStBC c π L).M h_rep := by
    refine ⟨by rw [hcm']; simp, fun i hi => ?_⟩
    have hg : (commits h_rep).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++
          rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
            (XB.capB raw i) p) := by
      rw [hcm', List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw : 134217728 ≤ wBB i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          norm_num [wBB]
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]
  have hSeg : Lvm6.Subfield32.XB.FrontSegB (fillStBC c π L).M h_rep :=
    Lvm6.Subfield32.XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC hFk (c := c) hfor' f1 m4 hr he)
      (fun n dst hr x he => req_rdBC hR hFk rfl hM hfor' f1 m5 hr he)
  have hN := Lvm6.Subfield32.XB.n0_eqB hN0 hfor' h1
  rw [hN] at hs
  have hsz : 2 ^ 34 ≤ (fillStBC c π L).M.size := by
    simp only [fillStBC, frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hMach := Lvm6.Subfield32.XB.mach_ofB (extractorInput c π L).toArray FDep XGB.cellsOK (fillStBC c π L) f3 hsz _ _
    (Lvm6.Subfield32.XB.frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ :=
    Lvm6.Subfield32.XB.chainDB _ (Lvm6.Subfield32.Desc.LvB FDep) 86 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz)
  rw [Lvm6.BipBridge.SameNQ.pick6_IDB hsnq, Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (Lvm6.Subfield32.Desc.descB FDep) (fillStBC c π L) :=
    semXIR_seq (extractorInput c π L).toArray fillIRBC (Lvm6.Subfield32.Desc.descB FDep)
      (frontStBC (extractorInput c π L))
  have hdesc : ∀ (I : Array Word) (s : St),
      semXIR I (Lvm6.Subfield32.Desc.descB FDep) s =
        semXIR I XB.finXB (Lvm6.Subfield32.XGB.lvRun I (Lvm6.Subfield32.Desc.LvB FDep) s 3) := fun I s => by
    unfold Lvm6.Subfield32.Desc.descB Lvm6.Subfield32.Desc.descX6
    rw [semXIR_seq, semXIR_seq, semXIR_seq]
    rfl
  rw [hpre, hdesc]
  exact ⟨y1, y2, y3⟩

theorem extractB_compact (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h) :
    Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c
      (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, y, hS, hKids⟩ := hE
  obtain ⟨hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact KBB.Four.node hB Lvm6.CombinedWire.VSBcompact vk c hc hvk hb hS hKids

private theorem εIB_add_εL6_lt_one : Params17BS.εIB + εL6 < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB, εL6]
  norm_num

private theorem εIB_lt_one : Params17BS.εIB < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB]
  norm_num

set_option maxRecDepth 4000 in
/-- Abstracted over `P` so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk)) :=
  kcertOfInv (S := schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (εI := Params17BS.εIB) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
    SI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εIB_add_εL6_lt_one
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ Lvm6.CombinedCert.extractB_compact hB vk
      ((ok_schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))

set_option maxRecDepth 4000 in
/-- Unified MCHG + P17 knowledge certificate (`KCertMchg`) for the deployed two-shape union scheme. -/
noncomputable def KMcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIM : ∀ x, ASpecFam (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCertMchg (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3
      (Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk)) :=
  { K0 := K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk (KBcompactG P SI hF hB vk)
    εM := Params17BS.εIB
    εM_lt_one := by rw [← NNReal.coe_lt_coe]; push_cast [Params17BS.εIB]; norm_num
    PostM := fun x b h => b = true →
      Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h
    specM := fun x _ hmx => by
      have hxb : isBH x = true := by
        unfold mode3 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
      have hP : (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).P x = P x := by
        show (if isBH x = true then P x else _) = _; rw [hxb]; rfl
      rw [hP]
      exact hSIM x
    extM := fun _ x h => witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)
    extractM := fun {c x h_act h_rep} hpre _ hmx hsnq hpost => by
      have hxb : isBH x = true := by
        unfold mode3 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
      have hok0 : (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).ok c x = true :=
        (Bool.and_eq_true _ _ |>.mp hpre).1
      have hok : ok₂ vk c x = true := by
        change (if isBH x = true then ok₂ vk c x else _) = true at hok0
        rwa [hxb, ite_eq_left rfl] at hok0
      have hE_act : Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_act :=
        (Lvm6.BipBridge.SameNQ.found_iff (hdrView P17B x) hsnq).mpr (hpost rfl).1
      exact Lvm6.CombinedCert.extractB_compact hB vk hok hE_act
    capOffs := Lvm6.offsF
    capN := Lvm6.capNF
    capOffs_le := Lvm6.offsF_le
    capN_le := by decide
    capsOK := Lvm6.BipBridge.capsOK_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF
    capsMchg := Lvm6.BipBridge.capsMchg_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF }

def submissionCompact : Submission :=
  { XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact)
      (EXU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) with
    V := VTw.VwithS (VScU3 Lvm6.CombinedWire.VSBcompact) }

theorem submissionCompact_eq :
    Lvm6.CombinedCert.submissionCompact = XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact)
      (EXU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC))
      (extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)) := by
  simp only [Lvm6.CombinedCert.submissionCompact, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

set_option maxRecDepth 4000 in
/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`** (abstracted over `P` so Lean never
unfolds `progB`; given the retired leader facts `RegionsB` and `NDBEq` that its extractor's descent uses). -/
theorem certifiedCompactG (hRg : Lvm6.CompactB.RegionsB) (hN0 : Lvm6.Subfield32.XB.NDBEq) (hFk : Lvm6.XB.FillOKB)
    (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIBM : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      ASpecFam (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : QLenAll P)
    (hProgAll : ∀ (hB : V.staticOk6 V.base6 = true) vk,
      MchgProgOK (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3)
    (hRep : ∀ (hB : V.staticOk6 V.base6 = true) vk L c π,
      (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true →
      SizeBC π.size ∧
        ∃ front raw : Proof,
          expandFront π = some front ∧
          isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
          FrontMatches front raw ∧
          (VBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L = some true) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact := by
  rw [Lvm6.CombinedCert.submissionCompact_eq]
  set EX := EXU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)
  set extX := extXU2C DD (decBOfC frontAllBC Lvm6.CombinedCert.descBcC)
  have hq : ∀ H vk c π, isS π = true → ((VScU3 Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.queries_VSBcompact H vk c π
  have hc : Computes extX EX XB.fuel6B := Lvm6.CombinedCert.computesU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact))
  have hsz : extX.body.size ≤ progCap := Lvm6.CombinedCert.sizeU2C
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU2C _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · by_cases hg : V.guard6 = true
    · set KBc := Lvm6.CombinedCert.KBcompactG P (hSIB hg) hF hg vk
      set KM := Lvm6.CombinedCert.KMcompactG P (hSIB hg) (hSIBM hg) hF hg vk
      have hε : εFSMchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
        unfold εFSMchg
        have he1 : KM.K0.ε = 0 := by
          show max (K0 hg Lvm6.CombinedWire.VSBcompact vk).ε KBc.ε = 0
          rw [K0_ε_eq hg Lvm6.CombinedWire.VSBcompact vk, show KBc.ε = 0 from rfl, max_self]
        have he2 : KM.K0.εB = Params17BS.εIB := by
          show max (K0 hg Lvm6.CombinedWire.VSBcompact vk).εB KBc.εB = _
          rw [K0_εB_eq hg Lvm6.CombinedWire.VSBcompact vk, show KBc.εB = Params17BS.εIB + 0 from rfl,
            add_zero, max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast [εI6, Params17BS.εIB]; norm_num)]
          exact add_zero _
        have heM : KM.εM = Params17BS.εIB := rfl
        rw [he1, he2, heM, zero_add, max_self]
        refine max_le ?_ (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
        rw [← NNReal.coe_le_coe]
        push_cast [Params17BS.εIB, fullBadCount]
        norm_num
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      have hNoFS := noMerkleFS_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) hF
      have hProg := hProgAll hg vk
      have hTag0 := commitsTagOK0_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
      change KS (Rel ((submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).acc vk))
        (Vwith (VScU3 Lvm6.CombinedWire.VSBcompact) vk) EX
        (submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).ε
        qVlvm
      rw [submissionOf_acc, submissionOf_ε]
      refine ks_of_kcert_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hε
        (fun H c π => V_queries_le (VScU3 Lvm6.CombinedWire.VSBcompact) H (hq H) vk c π) ?_
      intro L c π _ hoff hμ hacc
      obtain ⟨hbm, -, -⟩ := muMchg_lt_one (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 hoff hμ
      have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
      have hp17 : ¬ BadP17 L := fun h => hbm (Or.inr (Or.inl h))
      cases hS : isS π
      · obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 Lvm6.CombinedWire.VSBcompact) vk c π hS hacc
        exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
      · rw [V_S (VScU3 Lvm6.CombinedWire.VSBcompact) vk c π hS] at hacc
        cases hb : isB π
        · rw [VScU3_not_isB Lvm6.CombinedWire.VSBcompact vk c π hb] at hacc
          obtain ⟨hszπ, haccP17⟩ := VSc6_replays hg vk c π L hacc
          let raw := π.extract 0 rawBytes
          have hbRaw : isB raw = false := by
            have h7 : 7 < rawBytes := by decide
            have h7π : 7 < π.size := by rw [hszπ]; decide
            have h7ex : 7 < (π.data.extract 0 rawBytes).size := by
              rw [Array.size_extract]
              change 7 < min rawBytes π.size - 0
              omega
            unfold isB at hb ⊢
            rw [show raw.data = π.data.extract 0 rawBytes from ByteArray.data_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7ex, Option.getD_some,
              Array.getElem_extract]
            simp only [Nat.zero_add]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7π, Option.getD_some] at hb
            exact hb
          have hacc3 : (VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L = some true := by
            rw [VBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) c raw hbRaw]
            exact haccP17
          obtain ⟨x, h, hpre, -, hEx, hcase⟩ :=
            final_good_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp : ExBip (schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (fun _ => .tag228)
              (fun _ x h => (x, h)) c raw L = some (x, h) :=
            (ExBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
              (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hbRaw).symm.trans
              (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
          have hxb : isBH x = false := by
            rw [(ExBip_hdr hp).1, show V.hdrLen (toV P17) = 824 from rfl, isBH_take raw 824 (by norm_num)]
            exact hbRaw
          have hmx : mode3 x = .tag228 := by simp [mode3, hxb]
          rcases hcase with ⟨_, hr, ha, hBd, hBp, hDp⟩ | ⟨hmchg, _⟩
          · have hok3 : (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)).ok c x = true :=
              (Bool.and_eq_true _ _ |>.mp hpre).1
            have hR : Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c (KM.K0.ext c x h) :=
              KM.K0.extract hok3 hr ha hBd hBp hDp
            rw [show KM.K0 = K3 hg Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KBc from rfl,
                K3_ext_off hg Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KBc c x h hxb] at hR
            by_cases hD : W.InDomW c π L
            · have hG : X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hg x) q) x h := by
                change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).Reachable h at hr
                change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).after h = some (.ret true) at ha
                change ¬ (if isBH x = true then _ else (K0 hg Lvm6.CombinedWire.VSBcompact vk).B x h) at hBd
                rw [hxb] at hr ha hBd
                simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
                have hD0 : (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).D [] h := by
                  by_contra hD0; exact hBd (Or.inl hD0)
                exact (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).post
                  (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
              obtain ⟨hI, hO, hH⟩ := descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg) hp
                hszπ hD.2.1 hD.2.2 hfb hp17 hG
              have hEq := ex6F_some_memB (accV (VScU3 Lvm6.CombinedWire.VSBcompact))
                (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) (Whir.I6 P17) hS hszπ hD hp hI hO hH
              exact ⟨ExtSpec6F (Whir.I6 P17) c x h, hEq, hR⟩
            · have hkRaw : X.hdrKey6 raw = vk := hdrKey6_of_ExBip hp
              have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_fallback hszπ).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c w
              rw [show EX c π L = search (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
          · rw [hmx] at hmchg; cases hmchg
        · rw [VScU3_isB Lvm6.CombinedWire.VSBcompact vk c π hb] at hacc
          obtain ⟨hπsz, front, raw, hexp, hSraw, hBraw, hrawSz, hFM, haccBU⟩ := hRep hg vk L c π hacc
          have hacc3 : (VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L = some true := by
            rw [VBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC c raw hBraw]
            exact haccBU
          obtain ⟨x, h, hpre, hvx, hEx, hcase⟩ :=
            final_good_mchg (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp : ExBip (schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk)) (fun _ => .mchg)
              (fun _ x h => (x, h)) c raw L = some (x, h) :=
            (ExBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC
              (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans
              (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
          have hxb : isBH x = true := by
            rw [(exBip_runB _ _ _ _ hp).1, isBH_take raw 824 (by norm_num)]
            exact hBraw
          have hmx : mode3 x = .mchg := by simp [mode3, hxb]
          rcases hcase with ⟨htag, _⟩ | ⟨_, h_rep, hsnq, hpost⟩
          · rw [hmx] at htag; cases htag
          · have hR : Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c
                (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) :=
              KM.extractM hpre hvx hmx hsnq hpost
            by_cases hD : W.InDomW c π L
            · obtain ⟨⟨hpin, -⟩, cl, hma, htie, hgw⟩ := hpost rfl
              obtain ⟨hI, hO, hH⟩ := Lvm6.CombinedCert.descendsBC hRg hN0 hFk (V.Φ6 V.base6 hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
                hsnq hπsz hexp hFM hD hfb hpin hma htie hgw
              have hTape := hdrTapeBC (c := c) (L := L) hπsz hexp hFM (exBip_runB _ _ _ _ hp).1
              have hEq := extEqBC_tape (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD
                (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
              exact ⟨witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h), hEq, hR⟩
            · have hok : ok₂ vk c x = true :=
                (ok_schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk) c x).symm.trans (ExBip_ok hp)
              have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.1
              have hkRaw : X.hdrKey6 raw = vk := by
                have hx : x = raw.data.toList.take (hdrLen P17) := (exBip_runB _ _ _ _ hp).1
                rw [X.hdrKey6, ← hx]; exact hkey
              have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_of_front hπsz hexp hFM).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c w
              rw [show EX c π L = search (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
    · have hoff : VScU3 Lvm6.CombinedWire.VSBcompact = W.VSoff :=
        Cert.VScU3_off Lvm6.CombinedWire.VSBcompact hg (Lvm6.CombinedWire.VSBcompact_off hg)
      have hS := W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) hEW vk hS
  · rw [show (XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).δ = 0 from
      submissionOf_δ (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX]
    exact complete (VScU3 Lvm6.CombinedWire.VSBcompact) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).δ = 0 from
        submissionOf_δ (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **End-to-end `CertificateR` for the retired leader's `Lvm6.CombinedCert.submissionCompact`**, from the retired
leader's level-2 facts `LadBOkMchg` and `FinBSubOK` (false at H-PQ2's tree-2 ledger) and its format facts
`OpsDBEq`, `LadBtB`, `RegionsB`, `NDBEq` (false at FORMAT-HPQ2's schedule); the H-PQ2 certificate does not use this
theorem. -/
theorem certifiedCompact (hL : Lvm6.Subfield32.Deployed.LadBOkMchg) (hFS : Lvm6.BipBridge.FinBSubOK)
    (hO : Lvm6.Subfield32.Deployed.OpsDBEq) (hT : Lvm6.KBB.Four.LadBtB) (hR : Lvm6.CompactB.RegionsB)
    (hN0 : Lvm6.Subfield32.XB.NDBEq) (hFk : Lvm6.XB.FillOKB) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  Lvm6.CombinedCert.certifiedCompactG hR hN0 hFk P₂ SIB (SIBMchg hL) (followsP₂ hO) (qlenAll_P₂ hT)
    (fun hB vk => mchgProgOK_scheme3 hFS hO (V.Φ6 V.base6 hB) vk (ok₂ vk))
    (fun hB vk L c π => Lvm6.CombinedWire.VSBcompact_replays (V.Φ6 V.base6 hB) L vk c π)

end Lvm6.CombinedCert
