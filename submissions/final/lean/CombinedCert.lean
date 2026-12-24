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
open Lvm6.Whir (ASpec)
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

theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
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
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC (c := c) hπ hexp hM hDom.2.1 hDom.2.2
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
    Lvm6.Subfield32.XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (c := c) hfor' f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor' f1 m5 hr he)
  have hN := Lvm6.Subfield32.XB.n0_eqB hfor' h1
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
    (hSIM : ∀ x, ASpec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCertMchg (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3
      (Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk)) where
  K0 := K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk (KBcompactG P SI hF hB vk)
  εM := Params17BS.εIB
  εM_lt_one := εIB_lt_one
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
  capsMchg := Lvm6.BipBridge.capsMchg_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF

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
unfolds `progB`). -/
theorem certifiedCompactG (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIBM : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      ASpec (P x) (fun h ↦ h = [])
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
              obtain ⟨hI, hO, hH⟩ := Lvm6.CombinedCert.descendsBC (V.Φ6 V.base6 hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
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

/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`.** -/
theorem certifiedCompact : CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  Lvm6.CombinedCert.certifiedCompactG P₂ SIB SIBMchg followsP₂ qlenAll_P₂
    (fun hB vk => mchgProgOK_scheme3 (V.Φ6 V.base6 hB) vk (ok₂ vk))
    (fun hB vk L c π => Lvm6.CombinedWire.VSBcompact_replays (V.Φ6 V.base6 hB) L vk c π)

end Lvm6.CombinedCert
-- Generated by compact_wire.py from the pinned Compact43 table.
namespace Lvm6.Balanced.Wire
open RecursionFast
set_option autoImplicit false

def schedule : Array (Nat × Nat × Nat) := #[
  (7, 0, 0),
  (856, 0, 0),
  (80, 0, 0),
  (40, 18, 2643331914816587),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (136, 6, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 5, 1152921504606846976),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (40, 6, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (152, 8, 2305843009213693952),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (168, 6, 4611686018427387904),
  (32, 0, 0),
  (32, 0, 0),
  (40, 5, 9223372036854775808),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 7, 4611686018427387904),
  (40, 2, 9223372036854775808),
  (72, 6, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (120, 7, 2305843009213693952),
  (72, 6, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (72, 6, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (152, 8, 2305843009213693952),
  (40, 2, 9223372036854775808),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (72, 5, 9223372036854775808),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (72, 6, 4611686018427387904),
  (88, 6, 4611686018427387904),
  (104, 8, 2305843009213693952),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (40, 2, 9223372036854775808),
  (56, 5, 9223372036854775808),
  (56, 5, 9223372036854775808),
  (56, 5, 9223372036854775808),
  (56, 5, 9223372036854775808),
  (56, 5, 9223372036854775808),
  (56, 5, 9223372036854775808),
  (56, 5, 9223372036854775808),
  (40, 8, 4553139223271571456),
  (200, 19, 2528819340889514),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (232, 19, 2412259191137256),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (248, 19, 2197991418427019),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (264, 19, 1849741711668320),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (280, 19, 1384774702941475),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (296, 19, 1372771304219965),
  (32, 0, 0),
  (168, 13, 141182611574312293),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (136, 27, 5297000000000),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (200, 13, 131025589158894142),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (232, 13, 116747159571065934),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (248, 13, 86315435512257278),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (264, 14, 70318752482958632),
  (32, 0, 0),
  (136, 9, 1517713074423857152),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (136, 23, 80947000000000),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (200, 10, 1214170459539085721),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (232, 10, 1071326876063899166),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (248, 10, 791850299699403731),
  (32, 0, 0),
  (32, 0, 0),
  (32, 0, 0),
  (264, 11, 607085229769542860),
  (32, 0, 0),
  (4200, 26, 54000000000000),
  (32, 0, 0)]

def bytes (d : Digest) : ByteArray := ⟨d.toArray⟩

def digest (b : ByteArray) (i : Nat) : Digest :=
  Vector.ofFn fun j => b[i+j.val]?.getD 0

def le (b : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [:n] do
    v := v + ((b[i+j]?.getD 0).toNat <<< (8*j))
  return v

def magic : ByteArray := ⟨#[83,108,118,109,54,0,0,3]⟩
def seed : ByteArray := ⟨#[108,118,109,54,47,49,0]⟩

structure Front where
  raw : ByteArray
  msgs : Array ByteArray

/-- The nonce stream follows 1492 data words. All nonce bits are used. -/
def unpackFront (vk c : Digest) (p : ByteArray) : Option Front := do
  guard (12082 ≤ p.size ∧ p.size ≤ 1048576)
  guard (p.extract 0 3 == (⟨#[83,66,1]⟩ : ByteArray))
  let hdr := (pushU64 (pushU64 magic 1) 131072) ++ p.extract 3 99 ++
    (⟨Array.replicate 688 0⟩ : ByteArray) ++ p.extract 99 115
  guard (digest hdr 88 == vk)
  guard (nodeStmtF (digest hdr 56) (leafStmtF (digest hdr 24) 131072) == c)
  let mut data := 115
  let mut bits := 0
  let mut raw := hdr
  let mut msgs := #[seed,hdr]
  for k in [2:358] do
    let (n,w,_) := schedule[k]?.getD (0,0,0)
    let off := raw.size
    let count := (n-32)/8 - (if w == 0 then 0 else 1)
    for _ in [:count] do
      let j := raw.size / 8
      if (553 ≤ j ∧ j < 557) ∨ (718 ≤ j ∧ j < 722) then
        raw := pushU64 raw 0
      else
        raw := raw ++ p.extract data (data+8)
        data := data + 8
    if w > 0 then
      let nonce := (le p (11939 + bits/8) ((bits%8+w+7)/8) >>> (bits%8)) % (2^w)
      raw := pushU64 raw nonce
      bits := bits+w
    msgs := msgs.push (raw.extract off raw.size)
  guard (data == 11939 && bits == 1144 && raw.size == 14200)
  return ⟨raw,msgs⟩

/-- The extractor reads these three digests directly from the packed
proof. Bind them explicitly to the roots absorbed by the public chain. -/
def boundRoots (p : Proof) (f : Front) : Prop :=
  digest p 131 = digest (f.msgs[2]?.getD .empty) 16 ∧
  digest p 5891 = digest (f.msgs[252]?.getD .empty) 96 ∧
  digest p 6867 = digest (f.msgs[305]?.getD .empty) 64

instance (p : Proof) (f : Front) : Decidable (boundRoots p f) := by
  unfold boundRoots
  infer_instance

def decode (vk c : Digest) (p : Proof) : Option Front :=
  (unpackFront vk c p).bind fun f => if boundRoots p f then some f else none

theorem decoded_roots {vk c : Digest} {p : Proof} {f : Front}
    (h : decode vk c p = some f) : boundRoots p f := by
  rw [decode,Option.bind_eq_some_iff] at h
  obtain ⟨g,_,hg⟩ := h
  split at hg
  next ok => exact Option.some.inj hg ▸ ok
  next => contradiction

abbrev Answers := Array Digest

def chain (f : Front) (done : Answers → OProg Bool) :
    Nat → Nat → ByteArray → Answers → OProg Bool
  | 0, _, _, a => done a
  | n+1, k, st, a =>
    let t := (schedule[k]?.getD (0,0,0)).2.2
    .query (st ++ (f.msgs[k]?.getD ByteArray.empty)) fun d =>
      if t == 0 || le (bytes d) 16 8 < t then
        chain f done n (k+1) (bytes d) (a.push d)
      else .ret false

def positions (a : Answers) (k h m : Nat) : List Nat :=
  (List.range m).map fun i =>
    let r := 128 / h
    let d := a[k+i/r]?.getD default
    (le (bytes d) 0 16 >>> (h*(i%r))) % (2^h)

abbrev Nodes := List (Nat × Digest)
abbrev Rows := List (Nat × ByteArray)

def leaves (p : ByteArray) (level width : Nat) (done : Nat → Nodes → Rows → OProg Bool) :
    List Nat → Nat → Nodes → Rows → OProg Bool
  | [], off, ns, rs => done off ns.reverse rs.reverse
  | j::js, off, ns, rs =>
    if off+width ≤ p.size then
      let row := p.extract off (off+width)
      .query ((ByteArray.empty.push level.toUInt8) ++ row) fun d =>
        leaves p level width done js (off+width) ((j,d)::ns) ((j,row)::rs)
    else .ret false

def parents (p : ByteArray) (done : Nat → Nodes → OProg Bool) :
    Nat → Nodes → Nat → Nodes → OProg Bool
  | _, [], off, out => done off out.reverse
  | 0, _::_, _, _ => .ret false
  | n+1, (j,d)::more, off, out =>
    let both := j%2 == 0 && more.head?.map Prod.fst == some (j+1)
    let endOff := if both then off else off+32
    let other := if both then bytes (more.head?.getD default).2 else p.extract off endOff
    if endOff ≤ p.size then
      .query (if j%2 == 0 then bytes d ++ other else other ++ bytes d) fun parent =>
        parents p done n (if both then more.drop 1 else more) endOff ((j/2,parent)::out)
    else .ret false

def path (p : ByteArray) (root : Digest) (done : Nat → OProg Bool) :
    Nat → Nat → Nodes → OProg Bool
  | 0, off, ns => if ns == [(0,root)] then done off else .ret false
  | n+1, off, ns => parents p (path p root done n) ns.length ns off []

abbrev Opened := List (Nat × ByteArray)

def domain (level : Nat) (rs : Rows) (done : Opened → OProg Bool) :
    List Nat → Opened → OProg Bool
  | [], out => done out.reverse
  | j::js, out =>
    match rs.lookup j with
    | none => .ret false
    | some row =>
      let tag : ByteArray := ⟨#[66,69,69,80,118,49,68,level.toUInt8]⟩
      .query (pushU64 tag (j/4)) fun d =>
        domain level rs done js ((le (bytes d) (8*(j%4)) 8,row)::out)

def level (p : ByteArray) (a : Answers) (i k h m w off : Nat) (root : Digest)
    (done : Nat → Opened → OProg Bool) : OProg Bool :=
  let pos := positions a k h m
  let unique := pos.eraseDups.mergeSort (· ≤ ·)
  leaves p i w (fun next ns rows =>
    path p root (fun endOff => domain i rows (done endOff) pos []) h next ns)
    unique off [] []

abbrev Decision := Front → Answers → Opened → Opened → Opened → Bool

def verify (check : Decision) (vk c : Digest) (p : ByteArray) : OProg Bool :=
  match decode vk c p with
  | none => .ret false
  | some f =>
    chain f (fun a =>
      level p a 0 282 24 18 208 12082 (digest (f.msgs[2]?.getD .empty) 16) fun o r =>
      level p a 1 335 23 13 256 o (digest (f.msgs[252]?.getD .empty) 96) fun u s =>
      level p a 2 356 22 10 256 u (digest (f.msgs[305]?.getD .empty) 64) fun v t =>
        .ret (v == p.size && check f a r s t))
      358 0 .empty #[]

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four.Fast
set_option autoImplicit false

def draw (a : Answers) (k : Nat) : FE2 := fe2OfAns (a[k]?.getD default)
def msg (f : Front) (k i : Nat) : FE2 := fe2At (f.msgs[k]?.getD .empty) (16*i)

/-- Build the same read and draw stream as the four-checkpoint front,
starting immediately after the six first-level sample targets. -/
def events (f : Front) (a : Answers) : List NV := Id.run do
  let mut out : Array NV := #[]
  let mut off := 824+48+8+96
  for k in [45:219] do
    let size := (f.msgs[k]?.getD .empty).size - (if k == 45 then 96 else 0)
    for _ in [:size/16] do
      out := out.push (.rd off 16)
      off := off+16
    if size%16 == 8 then
      out := out.push (.rd off 8)
      off := off+8
    out := out.push (.draw (a[k]?.getD default))
  return out.toList

abbrev Base := FrontWord × FE2 × List (FE2 × FE2)

def frontProgram (f : Front) (a : Answers) : Option Base := do
  let x := hdrView P17B (hdrBytesB f.raw)
  let (p,tr) ← frontF x (msg f 2 0) f.raw (events f a)
  let (mu,tr) ← fE2Sample gC1 f.raw tr
  let (rl,tr) ← fFrobRounds 6 f.raw tr
  guard tr.isEmpty
  return (p,mu,rl)

/-- The fast opening phase is sound under the pinned instance and region checks. -/
def front (f : Front) (a : Answers) : Option Base :=
  (frontProgram f a).bind fun b => if Lvm6.V.flagB then some b else none

def initial (b : Base) (gamma : FE2) (lo hi s : List FE2) : FE2 × FE2 :=
  let (p,mu,rl) := b
  let sp := endWord p.1.1.1
  let w := wBitOfFB p.2
  let acc := p.1.1.2.2
  let cs := Six.Fast.accCoefficients acc
  let eqs := eqArrB 7 acc.zs
  let coeffs := powersF gamma 4
  let value := dotF coeffs [FrobK.valFoldF 64 rl (sp.value + mu * w.v),
    0,Six.Fast.leafValue acc cs eqs,sumF p.2.rv]
  let sa := s.toArray
  let dF := if sp.point.length=16 then mergedDot sp w mu rl lo hi s sa
            else dot8 (mergedClaim sp w mu rl).f lo hi s
  let dL := corrected (linkTerm p.1.2 lo) hi s sa
  let dA := Six.Fast.leafDotTab cs eqs lo hi sa
  let dR := sharedRegion p.2 lo hi s sa
  (value,dotF coeffs [dF,dL,dA,dR])

structure Check where
  z : FE2
  us : List FE2
  y : FE2
  deriving Inhabited

def samples (f : Front) (a : Answers) (seed bits target n : Nat) : List Check :=
  (List.range n).map fun i =>
    let k := seed + i*(bits+1)
    ⟨draw a k, (List.range bits).map fun j => draw a (k+1+j), msg f target i⟩

abbrev Step := Nat × Nat × Nat × Nat

/-- Each entry specifies the fold query, newly sampled checks, the seed
of their draws, and the number of targets before the round polynomial. -/
def rounds (f : Front) (a : Answers) (bits : Nat) (live : List Check)
    (steps : List Step) : List RndF × List Check := Id.run do
  let mut checks := live
  let mut rs := #[]
  let mut count := bits
  for (k,n,start,off) in steps do
    let fields := msg f k
    let u := draw a k
    let v := draw a (k+1)
    let fresh := samples f a start count k n
    checks := (checks ++ fresh).zipIdx.map fun (c,i) =>
      let y := c.y + m2B (u + m2B v c.z + c.us.headD 0) (fields (off+4+i))
      ⟨c.z, c.us.tail, y⟩
    rs := rs.push (⟨fields off, fields (off+1), fields (off+2), fields (off+3), u, v⟩ : RndF)
    count := count-1
  return (rs.toList,checks)

/-- Normalized novel-basis factors at a point in the quadratic extension. -/
def factors (z : FE2) : List FE2 := Id.run do
  let mut x := z
  let mut ws := #[]
  for r in Lvm6.Subfield32.Fast.rootsN.take 17, u in Lvm6.Subfield32.Fast.invRootsN do
    ws := ws.push (m2B x (FE2.ofK u))
    x := m2B x (x + FE2.ofK r)
  return ws.toList

def contract (ws : List FE2) (s : Array FE2) : FE2 := Id.run do
  let mut v := s
  for w in ws do
    let mut t := Array.emptyWithCapacity ((v.size+1)/2)
    for i in [:(v.size+1)/2] do
      t := t.push ((v[2*i]?.getD 0) + m2B w (v[2*i+1]?.getD 0))
    v := t
  return v[0]?.getD 0

def high (ws : List FE2) (k : Nat) (hi : Array FE2) : FE2 :=
  m2B (ws.getD k 0) (contract (ws.take 3) hi)

/-- Restrict a basis functional through all subsequent low-bit folds. -/
def restrictEval (ws al : List FE2) (s : Array FE2) : FE2 :=
  let coeff := (List.zip ws al).foldl (fun c (w,u) => m2B c (1+u+m2B u w)) 1
  m2B coeff (contract ((ws.drop al.length).take 8) s)

def lane (i : Nat) (row : ByteArray) (j : Nat) : FE2 :=
  if i != 0 then fe2At row (16*j)
  else if j ≤ 12 then FE2.ofK (Lvm.kAt row (8*(25-j)))
  else if 25 ≤ j ∧ j ≤ 36 then FE2.ofK (Lvm.kAt row (8*(37-j)))
  else if j == 42 then FE2.ofK (Lvm.kAt row 0)
  else 0

def rowChecks (i : Nat) (rs : List RndF) (rows : Opened) : List Check :=
  rows.map fun (x,row) =>
    let z := FE2.ofK ⟨x.toUInt64⟩
    ⟨z,[],foldRowFB z rs.length rs (lane i row) 0⟩

/-- Add all live checks and revealed evaluations to the next equation.
The old running equation is zero on new high coefficients. -/
def switchEq (k : Nat) (lam : FE2) (checks : List Check) (hi : Array FE2)
    (al : List FE2) (s : Array FE2) (state : FE2 × FE2) : FE2 × FE2 := Id.run do
  let mut power := lam
  let mut (claim,weight) := state
  for c in checks do
    let ws := factors c.z
    claim := claim + m2B power (c.y + high ws k hi)
    weight := weight + m2B power (restrictEval ws al s)
    power := m2B power lam
  return (claim,weight)

def decision (f : Front) (a : Answers) (x y z : Opened) : Bool := Id.run do
  let some base := front f a | return false
  let (r0,c0) := rounds f a 6 (samples f a 3 6 45 6)
    [(220,0,0,0),(228,1,222,1),(235,1,230,1),(241,1,237,1),(246,1,243,1),(250,1,248,1)]
  let (r2,c2) := rounds f a 4 (samples f a 252 4 282 6)
    [(288,0,0,0),(294,1,290,1),(299,1,296,1),(303,1,301,1)]
  let (r3,c3) := rounds f a 4 (samples f a 305 4 335 6)
    [(339,0,0,0),(345,1,341,1),(350,1,347,1),(354,1,352,1)]
  let hi0 := ((List.range 6).map (msg f 252)).toArray
  let hi1 := ((List.range 4).map (msg f 305)).toArray
  let s := (List.range 260).map (msg f 356)
  let sa := (s.take 256).toArray
  let top := alphasF 6 r0
  let last := alphasF 4 r3
  let lo := alphasF 4 r2 ++ last
  let (claim,weight) := initial base (draw a 219) lo top s
  let state := (foldsCF 6 r0 claim,weight)
  let state := switchEq 16 (draw a 287) (c0 ++ rowChecks 0 r0 x) hi0 lo sa state
  let state := switchEq 12 (draw a 338) (c2 ++ rowChecks 1 r2 y) hi1 last sa
    (foldsCF 4 r2 state.1,state.2)
  let full := s.toArray
  let finalOk := (c3 ++ rowChecks 2 r3 z).all fun c =>
    c.y == contract ((factors c.z).take 9) full
  return finalOk && foldsCF 4 r3 state.1 == state.2

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast
set_option autoImplicit false

variable (H : ByteArray → Digest)

theorem chain_le (f : Front) (done : Answers → OProg Bool) (bound : Nat)
    (hd : ∀ a, ((done a).queries H).length ≤ bound) (n k : Nat) (st : ByteArray) (a : Answers) :
    ((chain f done n k st a).queries H).length ≤ n + bound := by
  induction n generalizing k st a with
  | zero => simpa [chain] using hd a
  | succ n ih =>
    rw [chain, OProg.queries,List.length_cons]
    split
    · exact (Nat.succ_le_succ (ih _ _ _)).trans (by omega)
    · simp [OProg.queries]; omega

theorem leaves_le (p : ByteArray) (i w : Nat) (done : Nat → Nodes → Rows → OProg Bool)
    (m bound : Nat) (hd : ∀ o ns rs, ns.length ≤ m → ((done o ns rs).queries H).length ≤ bound)
    (ps : List Nat) (o : Nat) (ns : Nodes) (rs : Rows) (hm : ns.length + ps.length ≤ m) :
    ((leaves p i w done ps o ns rs).queries H).length ≤ ps.length + bound := by
  induction ps generalizing o ns rs with
  | nil => simpa [leaves] using hd o ns.reverse rs.reverse (by simpa using hm)
  | cons j ps ih =>
    rw [leaves]
    split
    · rw [OProg.queries,List.length_cons,List.length_cons]
      apply le_trans (Nat.succ_le_succ (ih _ _ _ ?_))
      · omega
      · simp only [List.length_cons] at hm ⊢
        omega
    · simp [OProg.queries]

theorem parents_le (p : ByteArray) (done : Nat → Nodes → OProg Bool)
    (m bound : Nat) (hd : ∀ o ns, ns.length ≤ m → ((done o ns).queries H).length ≤ bound)
    (n : Nat) (ns : Nodes) (o : Nat) (out : Nodes) (hm : out.length + ns.length ≤ m) :
    ((parents p done n ns o out).queries H).length ≤ n + bound := by
  induction n generalizing ns o out with
  | zero =>
    cases ns with
    | nil => simpa [parents] using hd o out.reverse (by simpa using hm)
    | cons => simp [parents,OProg.queries]
  | succ n ih =>
    cases ns with
    | nil =>
      rw [parents]
      exact (hd o out.reverse (by simpa using hm)).trans (by omega)
    | cons a ns =>
      rcases a with ⟨j,d⟩
      rw [parents]
      by_cases paired : (j%2 == 0 && ns.head?.map Prod.fst == some (j+1)) = true <;>
        simp only [paired, Bool.false_eq_true, ↓reduceIte] <;> split
      all_goals first
        | solve | simp [OProg.queries]
        | rw [OProg.queries,List.length_cons]
          apply le_trans (Nat.succ_le_succ (ih _ _ _ ?_))
          · omega
          · simp only [List.length_cons,List.length_drop] at hm ⊢
            omega

theorem path_le (p : ByteArray) (root : Digest) (done : Nat → OProg Bool)
    (m bound : Nat) (hd : ∀ o, ((done o).queries H).length ≤ bound)
    (h o : Nat) (ns : Nodes) (hm : ns.length ≤ m) :
    ((path p root done h o ns).queries H).length ≤ h*m + bound := by
  induction h generalizing o ns with
  | zero =>
    rw [path]
    split
    · simpa using hd o
    · simp [OProg.queries]
  | succ h ih =>
    rw [path,Nat.succ_mul]
    exact (parents_le H p _ m (h*m+bound) ih _ _ _ _ (by simpa using hm)).trans (by omega)

theorem domain_le (i : Nat) (rs : Rows) (done : Opened → OProg Bool)
    (bound : Nat) (hd : ∀ r, ((done r).queries H).length ≤ bound)
    (ps : List Nat) (out : Opened) :
    ((domain i rs done ps out).queries H).length ≤ ps.length + bound := by
  induction ps generalizing out with
  | nil => simpa [domain] using hd out.reverse
  | cons j ps ih =>
    rw [domain]
    split
    · simp [OProg.queries]
    · simp only [OProg.queries,List.length_cons]
      exact (Nat.succ_le_succ (ih _)).trans (by omega)

theorem dedup_le (xs ys : List Nat) :
    (List.eraseDupsBy.loop (· == ·) xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact (ih ys).trans (by simp)
    · exact (ih (x::ys)).trans (by simp; omega)

theorem level_le (p : ByteArray) (a : Answers) (i k h m w o : Nat) (root : Digest)
    (done : Nat → Opened → OProg Bool) (bound : Nat)
    (hd : ∀ u r, ((done u r).queries H).length ≤ bound) :
    ((level p a i k h m w o root done).queries H).length ≤ (h+2)*m + bound := by
  have hp : (positions a k h m).length = m := by simp [positions]
  have hu : ((positions a k h m).eraseDups.mergeSort (· ≤ ·)).length ≤ m := by
    rw [List.length_mergeSort]
    simpa [List.eraseDups, List.eraseDupsBy,hp] using dedup_le (positions a k h m) []
  unfold level
  apply le_trans (leaves_le H _ _ _ _ m (h*m+(m+bound)) ?_ _ _ _ _ (by simpa using hu))
  · rw [Nat.add_mul, Nat.two_mul]
    omega
  · intro j ns rs hj
    apply path_le H _ _ _ m _ _ _ _ _ hj
    intro t
    exact (domain_le H _ _ _ bound (hd t) _ _).trans (by omega)

theorem queries_verify (check : Decision) (vk c : Digest) (p : ByteArray) :
    ((verify check vk c p).queries H).length ≤ 1391 := by
  unfold verify
  split
  · simp [OProg.queries]
  · apply chain_le H _ _ (26*18+25*13+24*10)
    intro a
    apply level_le H _ _ _ _ _ _ _ _ _ _ (25*13+24*10)
    intro o r
    apply level_le H _ _ _ _ _ _ _ _ _ _ (24*10)
    intro u s
    apply level_le H _ _ _ _ _ _ _ _ _ _ 0
    intro v t
    simp [OProg.queries]

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast
set_option autoImplicit false

/-- At least one public high coefficient must be nonzero at each level.
Read both limbs in the existing SB1 frame. -/
def highBlock (p : Proof) (start count : Nat) : Bool :=
  (List.range count).any fun j =>
    let off := 3+8*(start+2*j)
    toWord (le p off 8) != 0 || toWord (le p (off+8) 8) != 0

def highGuard (p : Proof) : Bool :=
  highBlock p 724 6 && highBlock p 850 4 && highBlock p 1484 4

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast

/-- Only the final compression format changes. The P17 branch retains its
original header and the witness branch keeps the original tag. -/
def branch (vk c : Digest) (p : Proof) : OProg Bool :=
  if p.extract 0 3 == (⟨#[83,66,1]⟩ : ByteArray) then
    if 12082 ≤ p.size ∧ p.size ≤ 50674 ∧ digest p 67 = vk ∧ highGuard p = true then verify decision vk c p
    else .ret false
  else Lvm6.Cert.VSc6 vk c p

/-- Development verifier for compiled replay tests. No certificate is claimed
for this record. The inherited extractor still needs the Compact43 decoder. -/
def probe : Submission :=
  { Lvm6.CombinedCert.submissionCompact with V := Lvm6.VTw.VwithS branch }

theorem probe_verifier : probe.V = Lvm6.VTw.VwithS branch := rfl
end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm.T

theorem queries_probe (H : ByteArray → Digest) (vk c : Digest) (p : Proof) :
    ((probe.V vk c p).queries H).length ≤ qVlvm := by
  rw [probe_verifier, Lvm6.VTw.VwithS_eq, Lvm6.VTw.VwithT_eq]
  apply V_queries_le
  intro key stmt proof _
  unfold branch
  split
  · split
    · exact (queries_verify H decision key stmt proof).trans (by decide)
    · simp [OProg.queries]
  · exact Lvm6.Cert.queries_VSc6 H key stmt proof

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm.T

/-- Only the extractor is left as a parameter. It does not participate in
signed acceptance. In particular the probe exercises this same relation. -/
def candidate (E : Digest → Proof → Log → Option Wit) (X : XProg) : Submission :=
  { probe with E := E, ext := X }

variable (E : Digest → Proof → Log → Option Wit) (X : XProg)

theorem candidate_acc : (candidate E X).acc = probe.acc := rfl

theorem candidate_queries (H : ByteArray → Digest) (vk c : Digest) (p : Proof) :
    (((candidate E X).V vk c p).queries H).length ≤ (candidate E X).qV :=
  queries_probe H vk c p

/-- Perfect completeness of the contract's witness-sending prover. This
property does not imply success of a timed prover request. -/
theorem candidate_complete (vk : Digest) :
    CompleteWithError (Rel ((candidate E X).acc vk)) ((candidate E X).P vk)
      ((candidate E X).V vk) (candidate E X).δ := by
  have hv : (candidate E X).V = Vwith branch := by
    change probe.V = _
    rw [probe_verifier, Lvm6.VTw.VwithS_eq, Lvm6.VTw.VwithT_eq]
  have hd : (candidate E X).δ = 0 := by
    change (Lvm6.submissionOf branch E X).δ = 0
    exact Lvm6.submissionOf_δ _ _ _
  rw [hd]
  exact Lvm.T.complete branch _ hv rfl rfl vk

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast

/-- The outstanding probability bound is stated against the same signed
acceptance predicate used in compiled replay. The full log includes calls
made during verification. -/
def ExtractionBound (E : Digest → Proof → Log → Option Wit) : Prop :=
  ∀ (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat),
    (∀ H, (A.queries H).length ≤ Q) → Q + probe.qV ≤ logCap →
    prob (fun x L => (probe.V vk x.1 x.2).runLog L = some true ∧
        ¬ ∃ w, E x.1 x.2 L = some w ∧ Rel (probe.acc vk) x.1 w)
      (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
        (Q + probe.qV) * probe.ε

/-- Conditional assembly only. Each of the three hypotheses must still
be supplied for the same concrete Balanced extractor. -/
theorem certificate_of_extractor (E : Digest → Proof → Log → Option Wit) (X : XProg)
    (secure : ExtractionBound E) (computes : Computes X E probe.fuel)
    (size : X.body.size ≤ progCap) :
    CertificateR Lvm6.XB.declared6B (candidate E X) := by
  have ref := Lvm6.CombinedCert.certifiedCompact
  obtain ⟨he,hd,hq,hf,_⟩ := ref.toCertificate.cap
  exact ⟨⟨fun vk => ⟨fun H c p => candidate_queries E X H vk c p, secure vk⟩,
    candidate_complete E X, computes, he,hd,hq,hf,size⟩,ref.bounds⟩

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Header
open RecursionFast Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 190000

/-- Aligned tape position of the low word. The first three proof bytes are
the SB1 tag. All following header words straddle two tape words. -/
def word3 (I : Array Word) (k : Nat) : Word :=
  (I.getD k 0 >>> 24) ||| (I.getD (k+1) 0 <<< 40)

def align (d : Nat) : List Prim :=
  [.const 222 (toWord 24), .op .shr 220 220 222,
   .const 222 (toWord 40), .op .shl 221 221 222, .op .or d 220 221]

def read3 (d k : Nat) : XIR :=
  .seq (readAt 220 k) (.seq (readAt 221 (k+1)) (.blk (align d)))

theorem wf_read3 (d k : Nat) (hd : 4 ≤ d) : WF (read3 d k) := by
  simp [read3,readAt,WF,align,Prim.dst,rA,hd]

theorem lo_read3 (d k : Nat) (hd : d < 256) : Lo (read3 d k) := by
  simp [read3,readAt,Lo,align,Prim.dst,rA,regs,hd]

theorem read3_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {d k : Nat} (hd : d < 220) (hk : k+1 < 2^64) :
    (∀ i, 212 ≤ i → i < 220 → rd (semXIR I (read3 d k) s).M i =
      if i = d then word3 I k else rd s.M i) ∧
    (semXIR I (read3 d k) s).o = s.o ∧ regs ≤ (semXIR I (read3 d k) s).M.size := by
  obtain ⟨e1,o1,s1⟩ := kc_readAt I s hs (d := 220) (by decide) (pos := k) (by omega)
  obtain ⟨e2,o2,s2⟩ := kc_readAt I _ s1 (d := 221) (by decide) (pos := k+1) hk
  refine ⟨?_,by rw [read3,semXIR_seq,semXIR_seq,kc_blk_o,o2,o1],by rw [size_sem]; exact hs⟩
  intro i hi hu
  have hw : ∀ p ∈ align d, p.dst < 256 := by
    simp [align,Prim.dst]; omega
  rw [read3,semXIR_seq,semXIR_seq,kc_blk_rd hw I _ s2,e2,e1]
  simp [kcEval,align,kcStep,upd,rA,show i ≠ 64 by omega,show i ≠ 220 by omega,
    show i ≠ 221 by omega,show i ≠ 222 by omega]
  simp [word3,XOp.eval,toWord]

theorem pack3 (l : List UInt8) (k : Nat) :
    ((packBytes l).getD k 0 >>> 24) ||| ((packBytes l).getD (k+1) 0 <<< 40) =
    (packBytes (l.drop 3)).getD k 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      kc_getLsbD_packBytes _ _ hz]
  conv_rhs => rw [List.getD_eq_getElem?_getD,List.getElem?_drop]
  by_cases h : z < 40
  · simp only [hz,h,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.or_false]
    rw [kc_getLsbD_packBytes _ _ (by omega),List.getD_eq_getElem?_getD,
        show 8*k+(24+z)/8 = 3+(8*k+z/8) by omega,show (24+z)%8=z%8 by omega]
  · rw [BitVec.getLsbD_of_ge _ (24+z) (by omega)]
    simp only [hz,h,decide_true,decide_false,Bool.not_false,Bool.true_and,Bool.false_or]
    rw [kc_getLsbD_packBytes _ _ (by omega),List.getD_eq_getElem?_getD,
        show 8*(k+1)+(z-40)/8 = 3+(8*k+z/8) by omega,show (z-40)%8=z%8 by omega]

theorem proof_word (c : Digest) (p : Proof) (log : Log) (k : Nat)
    (hk : k+1 < (p.size+7)/8) :
    word3 (extractorInput c p log).toArray (5+k) =
      (packBytes (p.data.toList.drop 3)).getD k 0 := by
  have hw (j : Nat) (hj : j ≤ k+1) :
      (extractorInput c p log).toArray.getD (5+j) 0 = (packBytes p.data.toList).getD j 0 := by
    have h : j < (p.size+7)/8 := by omega
    rw [getD_toArray, tape_getD_proof c p log h,List.getD_eq_getElem _ _ (by
      rw [packBytes_length, ← WitnessSending.size_eq_length]; exact h)]
  rw [word3,hw k (by omega),Nat.add_assoc,hw (k+1) le_rfl,pack3]

def load4 (k : Nat) : XIR :=
  .seq (read3 212 k) (.seq (read3 213 (k+1)) (.seq (read3 214 (k+2)) (read3 215 (k+3))))

theorem load4_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {k : Nat} (hk : k+4 < 2^64) :
    (∀ i, i < 4 → rd (semXIR I (load4 k) s).M (212+i) = word3 I (k+i)) ∧
    (semXIR I (load4 k) s).o = s.o ∧ regs ≤ (semXIR I (load4 k) s).M.size := by
  obtain ⟨e1,o1,s1⟩ := read3_sem I s hs (d := 212) (by decide) (k := k) (by omega)
  obtain ⟨e2,o2,s2⟩ := read3_sem I _ s1 (d := 213) (by decide) (k := k+1) (by omega)
  obtain ⟨e3,o3,s3⟩ := read3_sem I _ s2 (d := 214) (by decide) (k := k+2) (by omega)
  obtain ⟨e4,o4,s4⟩ := read3_sem I _ s3 (d := 215) (by decide) (k := k+3) hk
  simp only [load4, semXIR_seq]
  refine ⟨?_,o4.trans (o3.trans (o2.trans o1)),s4⟩
  intro i hi
  have lo : 212 ≤ 212 + i := by omega
  have up : 212 + i < 220 := by omega
  rw [e4 _ lo up, e3 _ lo up, e2 _ lo up, e1 _ lo up]
  interval_cases i <;> norm_num

theorem proof_digest (c : Digest) (p : Proof) (log : Log) (a i : Nat)
    (hi : i < 4) (ha : 8*a+40 ≤ p.size) :
    word3 (extractorInput c p log).toArray (5+a+i) =
      (packBytes (Wire.digest p (3+8*a)).toList).getD i 0 := by
  rw [Nat.add_assoc,proof_word c p log (a+i) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [kc_getLsbD_packBytes _ _ hz,kc_getLsbD_packBytes _ _ hz,
    List.getD_eq_getElem?_getD,List.getElem?_drop,Array.getElem?_toList,
    List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [Wire.digest,Vector.getElem_toList,Vector.getElem_ofFn]
  rw [show 3 + 8*a + (8*i + z/8) = 3 + (8*(a+i)+z/8) by omega]
  rfl

def emit4 : XIR := .seq (.out 212) (.seq (.out 213) (.seq (.out 214) (.out 215)))

def prior : XIR := .seq (load4 9) emit4

def leaf : XIR :=
  .seq (load4 5) (.seq (.blk [.const 216 (toWord 131072)]) (.seq (.blk kcInitPs)
    (.seq (kcRoundsIR RecursionFast.Keccak.rc.toList) (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131)))))))

theorem wf_load4 (k : Nat) : WF (load4 k) :=
  ⟨wf_read3 _ _ (by decide), wf_read3 _ _ (by decide), wf_read3 _ _ (by decide), wf_read3 _ _ (by decide)⟩

theorem lo_load4 (k : Nat) : Lo (load4 k) :=
  ⟨lo_read3 _ _ (by decide), lo_read3 _ _ (by decide), lo_read3 _ _ (by decide), lo_read3 _ _ (by decide)⟩

theorem wf_prior : WF prior := ⟨wf_load4 _, by simp [emit4,WF]⟩
theorem lo_prior : Lo prior := ⟨lo_load4 _, by simp [emit4,Lo]⟩
theorem wf_leaf : WF leaf :=
  ⟨wf_load4 _,(wf_leafStmtIRConst 5 (toWord 131072)).2.2.2.2⟩
theorem lo_leaf : Lo leaf :=
  ⟨lo_load4 _,(lo_leafStmtIRConst 5 (toWord 131072)).2.2.2.2⟩

theorem prior_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    (c : Digest) (hc : ∀ i < 4, word3 I (9+i) = (packBytes c.toList).getD i 0) :
    (semXIR I prior s).o.toList = s.o.toList ++ packBytes c.toList := by
  obtain ⟨e,o,_⟩ := load4_sem I s hs (k := 9) (by decide)
  have he (i : Nat) (hi : i < 4) := (e i hi).trans (hc i hi)
  have len : (packBytes c.toList).length = 4 := by rw [packBytes_length]; simp
  rw [prior,semXIR_seq,emit4,kc_outs4,o,he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide)]
  congr 1
  generalize packBytes c.toList = l at len ⊢
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  rfl

set_option maxRecDepth 8000 in
theorem leaf_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    (h : Digest) (hh : ∀ i < 4, word3 I (5+i) = (packBytes h.toList).getD i 0) :
    (semXIR I leaf s).o.toList = s.o.toList ++ packBytes (leafStmt h 131072).toList := by
  obtain ⟨e,o4,z4⟩ := load4_sem I s hs (k := 5) (by decide)
  set s4 := semXIR I (load4 5) s
  set s5 := semXIR I (.blk [.const 216 (toWord 131072)]) s4
  have z5 : regs ≤ s5.M.size := by unfold s5; rw [size_sem]; exact z4
  have up : rd s5.M = upd (rd s4.M) 216 (toWord 131072) := by
    unfold s5
    rw [kc_blk_rd (by simp [Prim.dst]) I _ z4]
    simp only [kcEval,List.foldl_cons,List.foldl_nil,kcStep]
  have wn : rd s5.M 216 = toWord 131072 := by rw [up]; simp [upd]
  have held (i : Nat) (hi : i < 4) :
      rd s5.M (212+i) = (packBytes h.toList).getD i 0 := by
    rw [up,upd,ite_eq_right (by omega)]
    exact (e i hi).trans (hh i hi)
  have init := kc_init_run (rd s5.M)
  rw [← kc_blk_rd (fun p hp => (kcInitPs_dst p hp).2.trans (by decide)) I s5 z5,
    held 0 (by decide),held 1 (by decide),held 2 (by decide),held 3 (by decide),wn] at init
  have z6 : regs ≤ (semXIR I (.blk kcInitPs) s5).M.size := by rw [size_sem]; exact z5
  have hR := kcRoundsIR_sem I RecursionFast.Keccak.rc.toList _ _ z6 init.1 init.2
  rw [Vector.foldl_toList, ← RecursionFast.Keccak.keccakFF] at hR
  have o5 : s5.o = s4.o := kc_blk_o _ _ _
  simp only [leaf,kc_sem_seq]
  change (semXIR I (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))
    (semXIR I (kcRoundsIR RecursionFast.Keccak.rc.toList) (semXIR I (.blk kcInitPs) s5))).o.toList = _
  rw [kc_outs4, hR.2, kc_blk_o, o5, o4,leafStmt_kc,kc_packBytes_outBytes]
  obtain ⟨a0,a1,a2,a3,-⟩ := hR.1
  rw [a0,a1,a2,a3]

end Lvm6.Balanced.Header

namespace Lvm6.Balanced.Header
open RecursionFast Lvm.X Lvm6.X Lvm6.CompactB
open Multiproof.SmallCaps (canonicalBase streamWords)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 50000

/-- The suffix serializes the two signed child proofs recovered in the
stack. Only the two input digests need the SB1 unaligned tape reader. -/
def output : XIR :=
  .seq (emit6IR (toWord 1)) (.seq prior (.seq leaf XB.bothChildrenB))

theorem wf_output : WF output :=
  ⟨wf_emit6IR _,wf_prior,wf_leaf,XB.wf_bothChildrenB⟩

theorem noLoopT_output : NoLoopT output :=
  ⟨by simp [emit6IR,NoLoopT], by simp [prior,emit4,load4,read3,readAt,NoLoopT],
    ⟨by simp [load4,read3,readAt,NoLoopT],(noLoopT_leafStmtIRConst 5 (toWord 131072)).2.2.2.2⟩,
    XB.noLoopT_bothChildrenB⟩

theorem cost_output (t : Nat) : cost output t ≤ 27000200 := by
  have ref := cost_nodeOutIRBC t
  simp only [output,nodeOutIRBC,leaf,leafStmtIRConst,load4,prior,emit4,read3,readAt,
    cost,align,List.length_cons,List.length_nil,Nat.reduceAdd,show blkSteps 1 = 1 by decide,show blkSteps 5 = 9 by decide] at ref ⊢
  omega

theorem size_output : sizeIR output ≤ 133200 := by
  have ref := sizeIR_nodeOutIRBC
  simp only [output,nodeOutIRBC,leaf,leafStmtIRConst,load4,prior,emit4,read3,readAt,
    sizeIR,align,List.length_cons,List.length_nil,Nat.reduceAdd,show blkSteps 1 = 1 by decide,show blkSteps 5 = 9 by decide] at ref ⊢
  omega

theorem outs_output (t : Nat) : outs output t ≤ 204240 := by
  have ref := outs_nodeOutIRBC t
  have ot : outs (tcp6IR 10 4) t = 4 := by
    rw [Multiproof.SmallCaps.noLoop_outs _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]; decide
  simp only [output,nodeOutIRBC,leaf,leafStmtIRConst,load4,prior,emit4,read3,readAt,ot,outs] at ref ⊢
  omega

theorem output_sem (c : Digest) (p : Proof) (log : Log) (hp : 72 ≤ p.size)
    (s : St) (hs : Inv s.M) (hroom : canonicalBase + streamWords ≤ s.M.size)
    (q : Stack) (hH : XB.HeapHoldsB s.M q) (x : Hdr)
    (hn : x.n.toNat = 131072) (hc : x.c' = Wire.digest p 35) (hh : x.h = Wire.digest p 3) :
    (semXIR (extractorInput c p log).toArray output s).o.toList =
      s.o.toList ++ witWords (XB.witOfB x q) := by
  set I := (extractorInput c p log).toArray
  have hC (i : Nat) (hi : i < 4) : word3 I (9+i) = (packBytes x.c'.toList).getD i 0 := by
    rw [hc]; exact proof_digest c p log 4 i hi hp
  have hL (i : Nat) (hi : i < 4) : word3 I (5+i) = (packBytes x.h.toList).getD i 0 := by
    rw [hh]; exact proof_digest c p log 0 i hi (by omega)
  obtain ⟨e1,f1⟩ := emit6IR_sem I s hs (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hs
  have z1 := size_sem I (emit6IR (toWord 1)) s
  have g1 := hframe I (emit6IR (toWord 1)) s (by simp [emit6IR,Lo,Prim.dst,oW6,regs])
  simp only [output,semXIR_seq]
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 z1 g1 ⊢
  have e2 := prior_sem I s1 i1.1 x.c' hC
  have i2 := inv_sem I wf_prior i1
  have z2 := size_sem I prior s1
  have g2 := hframe I prior s1 lo_prior
  generalize semXIR I prior s1 = s2 at e2 i2 z2 g2 ⊢
  have e3 := leaf_sem I s2 i2.1 x.h hL
  have i3 := inv_sem I wf_leaf i2
  have z3 := size_sem I leaf s2
  have g3 := hframe I leaf s2 lo_leaf
  generalize semXIR I leaf s2 = s3 at e3 i3 z3 g3 ⊢
  have h3 : XB.HeapHoldsB s3.M q := by
    intro w hw
    have hr : regs ≤ colB6 + w := Nat.le_add_right_of_le (by decide)
    rw [g3 _ hr,g2 _ hr,g1 _ hr,hH w hw]
  rw [XB.bothChildrenB_sem I s3 i3 (by rw [z3,z2,z1]; exact hroom),e3,e2,e1,
    ← XB.out_witOfB h3 x,hn]
  simp only [witWords,List.append_assoc,List.cons_append,List.nil_append]

end Lvm6.Balanced.Header

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Cert (DD)
set_option autoImplicit false

/-- The Balanced format stores the public key in proof bytes 67 through
98. Only the logical extractor outside the machine domain uses search. -/
def keyOf (p : Proof) : Digest :=
  if p.size = pz6F then hdrKey6C p else digest p 67

def extractWith (decoder : XIR) (c : Digest) (p : Proof) (log : Log) : Option Wit :=
  if isS p = true then
    if W.InDomW c p log then Eden XB.mem6B mpwX (extIRU2C DD decoder) c p log
    else search probe.acc (keyOf p) c
  else RecursionFast.WitnessSending.decode p

theorem extract_in_domain (decoder : XIR) (c : Digest) (p : Proof) (log : Log)
    (hd : W.InDomW c p log) :
    extractWith decoder c p log = EXU2C probe.acc DD decoder c p log := by
  simp only [extractWith, EXU2C, ite_eq_left hd]

theorem extract_fallback (decoder : XIR) (c : Digest) (p : Proof) (log : Log)
    (hp : p.size = pz6F) :
    extractWith decoder c p log = EXU2C probe.acc DD decoder c p log := by
  simp only [extractWith, EXU2C, keyOf, ite_eq_left hp]

theorem extract_witness (decoder : XIR) (c : Digest) (p : Proof) (log : Log)
    (hp : isS p = false) :
    extractWith decoder c p log = RecursionFast.WitnessSending.decode p := by
  simp [extractWith,hp]

theorem machine_computes (decoder : XIR) (ok : DecOkBC decoder) :
    Computes (extXU2C DD decoder) (extractWith decoder) probe.fuel := by
  intro c p log h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU2C X.descOk6_FDep ok c p log h1 h2 h3
  have hwf := wf_extIRU2C (wf_dec6F X.descOk6_FDep) ok.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) hwf ho
  by_cases hS : isS p = true
  · rw [extractWith, ite_eq_left hS, ite_eq_left ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [extractWith, ite_eq_right hS, ← edenU2C_W _ _ c p log (lt_of_le_of_lt h1
      (by simp only [outCap]; norm_num)) (by simpa using hS), Eden, ← hd]

theorem machine_size (decoder : XIR) (hs : sizeIR decoder ≤ 722064) :
    (extXU2C DD decoder).body.size ≤ progCap := by
  apply sizeU2C_gen
  exact (Nat.add_le_add CombinedCert.sizeIR_dec6F_DD_tight hs).trans (by decide)

theorem certificate_of_decoder (decoder : XIR) (ok : DecOkBC decoder)
    (hs : sizeIR decoder ≤ 722064) (he : ExtractionBound (extractWith decoder)) :
    CertificateR XB.declared6B (candidate (extractWith decoder) (extXU2C DD decoder)) :=
  certificate_of_extractor _ _ he (machine_computes decoder ok) (machine_size decoder hs)

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Multiproof.SmallCaps (canonicalBase streamWords)
open Lvm6.Cert (DD)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 50000

/-- Only the stack recovery prefix is parameterized. The output program,
P17 path and witness path are fixed. -/
def decoder (recover : XIR) : XIR := .seq recover Header.output

structure RecoveryOk (recover : XIR) : Prop where
  wf : WF recover
  silent : hasOut recover = false
  bounds : ∀ c (p : Proof) (log : Log) (s : St), p.size ≤ 8 * outCap →
    (∀ e ∈ log, e.1.size < 2 ^ 64) → (extractorInput c p log).length ≤ 2 ^ 64 →
    Inv s.M → XB.mem6B + mpwX * (extractorInput c p log).length ≤ s.M.size →
    BoundsOk (extractorInput c p log).toArray (extractorInput c p log).length recover s
  cost_le : ∀ t, cost recover t + 27000201 ≤ 2^48 - 2^36 + 8000*t
  size_le : sizeIR recover ≤ 588863

theorem silent_outs (r : XIR) (t : Nat) (h : hasOut r = false) : outs r t = 0 := by
  induction r <;> simp_all [hasOut,outs]

theorem decoder_ok {r : XIR} (h : RecoveryOk r) : DecOkBC (decoder r) where
  wf := ⟨h.wf,Header.wf_output⟩
  bounds c p log s hp hq ht hi hm :=
    ⟨h.bounds c p log s hp hq ht hi hm,boundsOk_of_noLoopT' Header.noLoopT_output _⟩
  cost t := by
    rw [decoder,cost]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (Header.cost_output t) _) _).trans
      (by have := h.cost_le t; omega)
  outs t := by
    rw [decoder,outs,silent_outs r t h.silent,Nat.zero_add]
    exact (Header.outs_output t).trans (by decide)

theorem decoder_size {r : XIR} (h : RecoveryOk r) : sizeIR (decoder r) ≤ 722064 := by
  rw [decoder,sizeIR_seq]
  exact (Nat.add_le_add_right (Nat.add_le_add h.size_le Header.size_output) 1).trans (by decide)

theorem certificate_of_recovery (r : XIR) (ok : RecoveryOk r)
    (he : ExtractionBound (extractWith (decoder r))) :
    CertificateR XB.declared6B (candidate (extractWith (decoder r)) (extXU2C DD (decoder r))) :=
  certificate_of_decoder _ (decoder_ok ok) (decoder_size ok) he

def preOutput (r : XIR) (inp : List Word) : St :=
  semXIR inp.toArray r (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz6F) (initSt (XB.mem6B + mpwX * inp.length))))

theorem parse_wf (n : Nat) : WF (parseIR n) :=
  (wf_extIRWith (pz := n) (dec := .blk []) (by simp [WF])).1

theorem preOutput_spec {r : XIR} (hr : RecoveryOk r) (inp : List Word) :
    Inv (preOutput r inp).M ∧ (preOutput r inp).o = #[] ∧
    canonicalBase + streamWords ≤ (preOutput r inp).M.size := by
  unfold preOutput
  refine ⟨inv_sem _ hr.wf (inv_sem _ (parse_wf 0) (inv_sem _ (parse_wf pz6F)
    (inv_initSt (Nat.le_add_right_of_le (by decide : regs ≤ XB.mem6B))))),?_,?_⟩
  · rw [sem_o _ _ _ hr.silent,sem_o _ _ _ (by simp [parseIR,readAt,hasOut]),
        sem_o _ _ _ (by simp [parseIR,readAt,hasOut]),initSt_o]
  · simp only [size_sem,initSt_M,size_runPrims,Array.size_replicate]
    exact (show canonicalBase + streamWords ≤ XB.mem6B by decide).trans (Nat.le_add_right _ _)

/-- The only semantic obligation on the recovery prefix is to supply
the decoded stack. The tape uses offsets 3 and 35 for the two digests. -/
theorem extracts_node {r : XIR} (hr : RecoveryOk r) (c : Digest) (p : Proof) (log : Log)
    (hS : isS p = true) (hlen : 72 ≤ p.size) (hsmall : p.size < pz6F)
    (hD : W.InDomW c p log) (q : Stack) (x : Hdr)
    (hn : x.n.toNat = 131072) (hc : x.c' = digest p 35) (hh : x.h = digest p 3)
    (hH : XB.HeapHoldsB (preOutput r (extractorInput c p log)).M q) :
    extractWith (decoder r) c p log = some (XB.witOfB x q) := by
  rw [extractWith,ite_eq_left hS,ite_eq_left hD,Eden,den]
  set inp := extractorInput c p log
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M :=
    inv_initSt (Nat.le_add_right_of_le (by decide : regs ≤ XB.mem6B))
  have hk5 := Lvm6.W.parse_isK pz6F inp.toArray _ h0
  have hz5 := parse_regs pz6F inp.toArray _ h0
  have h1 := inv_sem inp.toArray (parse_wf pz6F) h0
  have hzB := parse_regs 0 inp.toArray _ h1
  have hpos : 0 < p.data.size := lt_of_lt_of_le (by decide : 0 < 72) hlen
  have hb0 : p.data[0]? = some sByte := by
    have hg : p.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte,getD_toArray,Lvm6.W.tape_byte0 c p log hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = toWord p.size := by rw [getD_toArray,tape_getD4]
  have hlt : p.size < 2^64 := hsmall.trans (by decide)
  have toWord_inj_lt {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
      (he : toWord a = toWord b) : a = b := by
    simpa only [toNat_toWord ha,toNat_toWord hb] using congrArg BitVec.toNat he
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6F := fun he =>
    hsmall.ne (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  have hZ0 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 0 := fun he =>
    (by omega : p.size ≠ 0) (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_right hZ6] at hz5
  rw [ite_eq_right hZ0] at hzB
  rw [extIRU2C,semXIR_seq,semXIR_ite,ite_eq_right (by rw [hk5]; decide),
    decUIR2C,semXIR_ite,ite_eq_left hz5,elseBC,semXIR_seq,semXIR_ite,
    ite_eq_left hzB,decoder,semXIR_seq]
  obtain ⟨hi,ho,hm⟩ := preOutput_spec hr inp
  rw [show semXIR inp.toArray r (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz6F) (initSt (XB.mem6B + mpwX * inp.length)))) =
      preOutput r inp from rfl]
  rw [Header.output_sem c p log hlen _ hi hm q hH x hn hc hh,ho,Array.toList_empty,
      List.nil_append,XB.decodeWit_witOfB]


theorem extract_outside (r : XIR) (vk c : Digest) (p : Proof) (log : Log)
    (hS : isS p = true) (hsmall : p.size < pz6F) (hkey : digest p 67 = vk)
    (hD : ¬ W.InDomW c p log) (hR : ∃ w, Rel (probe.acc vk) c w) :
    ∃ w, extractWith (decoder r) c p log = some w ∧ Rel (probe.acc vk) c w := by
  have ha : probe.acc = accV branch := by
    apply acc_eq branch probe _ rfl
    rw [probe_verifier,VTw.VwithS_eq,VTw.VwithT_eq]
  rw [extractWith,ite_eq_left hS,ite_eq_right hD,keyOf,ite_eq_right hsmall.ne,hkey]
  apply search_spec_acc _ hR
  intro stmt proof h
  rw [ha] at h
  exact X.sFits_accV h

open Multiproof.SmallCaps (physicalWord physicalWord_bounds physicalLens physicalLens_size storedLeft)

/-- Half-slots 30 and 31 occupy just two contiguous blocks of 65536 words.
All other addresses may contain scratch data when recovery finishes. -/
def ChildrenAt (M : Mem) (q : Stack) : Prop :=
  ∀ j, 30 * XB.halfStrideB ≤ j → j < 32 * XB.halfStrideB →
    rd M (colB6 + j) = stW q j

theorem child_congr {a b : Stack} (k : Nat)
    (h : ∀ i < XB.halfStrideB, stW a (k * XB.halfStrideB + i) = stW b (k * XB.halfStrideB + i)) :
    XB.childB a k = XB.childB b k := by
  unfold XB.childB storedLeft
  have raw : readTrace6 lensD (fun j => stW a (k * XB.halfStrideB + physicalWord j)) =
      readTrace6 lensD (fun j => stW b (k * XB.halfStrideB + physicalWord j)) := by
    refine readTrace6_congr lensD fun j hj => h _ ?_
    exact physicalWord_bounds (size := XB.halfStrideB) (j := j) (by decide)
      (by rw [lanesD] at hj; simp only [XB.halfStrideB]; omega)
  have phys : readTrace6 physicalLens (fun j => stW a (k * XB.halfStrideB + j)) =
      readTrace6 physicalLens (fun j => stW b (k * XB.halfStrideB + j)) := by
    refine readTrace6_congr physicalLens fun j hj => h _ ?_
    rw [physicalLens_size] at hj
    simp only [XB.halfStrideB]; omega
  have sig : sigOf (stW a) (k * XB.halfStrideB + 31 * 2^11) =
      sigOf (stW b) (k * XB.halfStrideB + 31 * 2^11) := by
    refine sigOf_congr fun j hj => ?_
    rw [Nat.add_assoc]
    exact h _ (by simp only [XB.halfStrideB]; omega)
  simp only [raw,phys,sig]

theorem children_suffice {M : Mem} {q : Stack} (x : Hdr) (h : ChildrenAt M q) :
    ∃ a : Stack, XB.HeapHoldsB M a ∧ XB.witOfB x a = XB.witOfB x q := by
  let a : Stack := fun j => LeanVM.Parameters.K.ofLane (UInt64.ofBitVec (rd M (colB6+j)))
  have he (j : Nat) : stW a j = rd M (colB6+j) := rfl
  have hc (k : Nat) (hk : k = 30 ∨ k = 31) : XB.childB a k = XB.childB q k := by
    apply child_congr
    intro i hi
    rw [he]
    apply h <;> simp only [XB.halfStrideB] at * <;> omega
  exact ⟨a,fun j _ => (he j).symm, by rw [XB.witOfB,XB.witOfB,hc 30 (by decide),hc 31 (by decide)]⟩

theorem extracts_children {r : XIR} (hr : RecoveryOk r) (c : Digest) (p : Proof) (log : Log)
    (hS : isS p = true) (hlen : 72 ≤ p.size) (hsmall : p.size < pz6F)
    (hD : W.InDomW c p log) (q : Stack) (x : Hdr)
    (hn : x.n.toNat = 131072) (hc : x.c' = digest p 35) (hh : x.h = digest p 3)
    (hH : ChildrenAt (preOutput r (extractorInput c p log)).M q) :
    extractWith (decoder r) c p log = some (XB.witOfB x q) := by
  obtain ⟨a,ha,hw⟩ := children_suffice x hH
  rw [← hw]
  exact extracts_node hr c p log hS hlen hsmall hD a x hn hc hh ha

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Cert (DD)
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 5000

def tag (p : Proof) : Bool := p.extract 0 3 == (⟨#[83,66,1]⟩ : ByteArray)

def Recovered (r : XIR) (vk c : Digest) (p : Proof) (log : Log) : Prop :=
  ∃ (q : Stack) (x : Hdr), x.n.toNat = 131072 ∧ x.c' = digest p 35 ∧ x.h = digest p 3 ∧
    Rel (probe.acc vk) c (XB.witOfB x q) ∧
    (W.InDomW c p log → ChildrenAt (preOutput r (extractorInput c p log)).M q)

def FallbackE (r : XIR) := EXU2C probe.acc DD (decoder r)

def Failure (r : XIR) (vk c : Digest) (p : Proof) (log : Log) : Prop :=
  isS p = true ∧
  ((tag p = true ∧ 12082 ≤ p.size ∧ p.size ≤ 50674 ∧ digest p 67 = vk ∧ highGuard p = true ∧
    (verify decision vk c p).runLog log = some true ∧ ¬ Recovered r vk c p log) ∨
   (tag p = false ∧ p.size = pz6F ∧ (Cert.VSc6 vk c p).runLog log = some true ∧
    ¬ ∃ w, FallbackE r c p log = some w ∧ Rel (probe.acc vk) c w))

theorem failure_of_no_witness {r : XIR} (hr : RecoveryOk r) (vk c : Digest) (p : Proof) (log : Log)
    (acc : (probe.V vk c p).runLog log = some true)
    (bad : ¬ ∃ w, extractWith (decoder r) c p log = some w ∧ Rel (probe.acc vk) c w) :
    Failure r vk c p log := by
  have hv : probe.V = Vwith branch := by
    rw [probe_verifier,VTw.VwithS_eq,VTw.VwithT_eq]
  rw [hv] at acc
  cases hs : isS p with
  | false =>
    exfalso
    apply bad
    rw [extract_witness _ _ _ _ hs,acc_eq branch probe hv rfl]
    exact V_W_runLog branch vk c p hs acc
  | true =>
    refine ⟨hs,?_⟩
    rw [V_S branch vk c p hs,branch] at acc
    cases ht : tag p with
    | false =>
      rw [ite_eq_right (by change ¬ tag p = true; simp [ht])] at acc
      have hp : p.size = pz6F := by
        by_cases hg : V.guard6 = true
        · exact (Cert.VSc6_replays hg vk c p log acc).1
        · rw [Cert.VSc6_off hg] at acc
          simp [W.VSoff,OProg.runLog] at acc
      exact Or.inr ⟨rfl,hp,acc,by unfold FallbackE; rwa [extract_fallback (decoder r) c p log hp] at bad⟩
    | true =>
      unfold tag at ht
      rw [ite_eq_left ht] at acc
      split at acc
      · rename_i h
        obtain ⟨lo,hi,hk,hg⟩ := h
        refine Or.inl ⟨rfl,lo,hi,hk,hg,acc,?_⟩
        rintro ⟨q,x,hn,hc,hh,hR,hm⟩
        apply bad
        have hsmall := lt_of_le_of_lt hi (by decide : 50674 < pz6F)
        by_cases hd : W.InDomW c p log
        · exact ⟨_,extracts_children hr c p log hs (by omega) hsmall hd q x hn hc hh (hm hd),hR⟩
        · exact extract_outside r vk c p log hs hsmall hk hd ⟨_,hR⟩
      · simp [OProg.runLog] at acc


/-- One joint probability bound suffices for both transcript formats.
The witness branch is excluded deterministically. -/
def ReplayBound (r : XIR) : Prop :=
  ∀ (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat),
    (∀ H, (A.queries H).length ≤ Q) → Q + probe.qV ≤ logCap →
    prob (fun x L => Failure r vk x.1 x.2 L)
      (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
        (Q + probe.qV) * probe.ε

theorem certificate_of_replay (r : XIR) (ok : RecoveryOk r) (bound : ReplayBound r) :
    CertificateR XB.declared6B (candidate (extractWith (decoder r)) (extXU2C DD (decoder r))) := by
  apply certificate_of_recovery r ok
  intro vk A Q ha hq
  refine le_trans (prob_mono ?_ _ _) (bound vk A Q ha hq)
  exact fun x L h => failure_of_no_witness ok vk x.1 x.2 L h.1 h.2

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Locate
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {F : Type*} [Field F] {n m : Nat} (dom : Fin n ↪ F)

/-- As the affine descent is unwound, each lift can invalidate one
additional position in the final agreement set, jointly across all lanes. -/
theorem one_more {S R : Finset (Fin n)} {r d : Nat} (prior : (S \ R).card ≤ r)
    {Q : Wd F n (m+1)} {T : Tup F (m+1)} (near : NearT dom Q d R T) :
    (S \ agree dom T Q).card ≤ r+1 := by
  classical
  let lost := R.filter fun x => ∃ v, (T v).eval (dom x) ≠ Q v x
  have sub : S \ agree dom T Q ⊆ (S \ R) ∪ lost := by
    intro x hx
    obtain ⟨hs,ha⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ R
    · apply mem_union_right
      exact mem_filter.mpr ⟨h, not_forall.mp (mt (mem_agree dom T Q x).mpr ha)⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add prior near.2))

/-- The selected positions need not be random. Any subset of the
folded agreement set retains the same absolute error budget. -/
theorem descend {S : Finset (Fin n)} {r d A : Nat} (Q : Wd F n (m+1))
    (a b : F) (B : Tup F (m+1) → Prop) (U : Tup F m)
    (miss : (S \ agree dom U (foldQ dom a b Q)).card ≤ r)
    (good : ¬ pullT dom Q A d a b B U) :
    ∃ T : Tup F (m+1), DegLE d T ∧ (S \ agree dom T Q).card ≤ r+1 ∧ ¬ B T := by
  classical
  simp only [pullT, not_forall] at good
  obtain ⟨_,T,near,h⟩ := good
  exact ⟨T,near.1,one_more dom miss near,h⟩

/-- A nonzero error locator and bounded numerators need only satisfy
the key equations on the selected sites. -/
structure Fits {ι : Type*} (S : Finset (Fin n)) (Q : ι → Fin n → F)
    (r d : Nat) (E : F[X]) (N : ι → F[X]) : Prop where
  nz : E ≠ 0
  deg : E.natDegree ≤ r
  num : ∀ i, (N i).natDegree ≤ d+r
  eqn : ∀ x ∈ S, ∀ i, (N i).eval (dom x) = E.eval (dom x) * Q i x

variable {ι : Type*} [Fintype ι] {S : Finset (Fin n)} {Q : ι → Fin n → F}
    {T : ι → F[X]} {r d : Nat}

theorem locator_exists (hd : DegLE d T) (miss : (S \ agree dom T Q).card ≤ r) :
    ∃ E N, Fits dom S Q r d E N := by
  classical
  let bad := S \ agree dom T Q
  let E : F[X] := ∏ x ∈ bad, (X - C (dom x))
  have ne : E ≠ 0 := prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have small : E.natDegree ≤ r := by
    unfold E
    apply le_trans (natDegree_prod_le _ _)
    simpa [bad] using miss
  refine ⟨E, fun i => E * T i, ne,small,?_,?_⟩
  · intro i
    exact natDegree_mul_le.trans ((Nat.add_le_add small (hd i)).trans (by omega))
  · intro x hx i
    rw [eval_mul]
    by_cases h : x ∈ agree dom T Q
    · rw [(mem_agree dom T Q x).mp h i]
    · have hzero : E.eval (dom x) = 0 := by
        unfold E
        rw [eval_prod]
        exact prod_eq_zero (mem_sdiff.mpr ⟨hx,h⟩) (by simp)
      rw [hzero,zero_mul,zero_mul]

theorem exact_recovery (hd : DegLE d T) (miss : (S \ agree dom T Q).card ≤ r)
    (enough : d+2*r < S.card) {E : F[X]} {N : ι → F[X]} (f : Fits dom S Q r d E N)
    (i : ι) : N i / E = T i := by
  classical
  have ident : N i = T i * E := by
    by_contra hn
    have rd : (N i - T i * E).natDegree ≤ d+r :=
      (natDegree_sub_le _ _).trans (max_le (f.num i) (natDegree_mul_le.trans (Nat.add_le_add (hd i) f.deg)))
    have bound := card_filter_eval_eq_zero_le dom (sub_ne_zero.mpr hn)
      (S ∩ agree dom T Q) (by
        intro x hx
        obtain ⟨hS,hQ⟩ := mem_inter.mp hx
        rw [eval_sub,eval_mul,f.eqn x hS i,(mem_agree dom T Q x).mp hQ i,mul_comm,sub_self])
    have split := card_sdiff_add_card_inter S (agree dom T Q)
    omega
  rw [ident,mul_div_cancel_right₀ _ f.nz]


/-- Induction invariant for the reverse pass. Only the bad-descent
predicate is pulled through the folds. Sample constraints are checked
separately by the forward soundness proof. -/
def Lift {l : Nat} (base : Wd F n l) (d : Nat) (B : Tup F l → Prop)
    (Q : Wd F n m) (P : Tup F m → Prop) (j : Nat) : Prop :=
  ∀ (U : Tup F m) (S : Finset (Fin n)) (e : Nat), DegLE d U →
    (S \ agree dom U Q).card ≤ e → ¬ P U →
    ∃ T : Tup F l, DegLE d T ∧ (S \ agree dom T base).card ≤ e+j ∧ ¬ B T

theorem lift_start (base : Wd F n m) (d : Nat) (B : Tup F m → Prop) :
    Lift dom base d B base B 0 :=
  fun U _ _ hd h hB => ⟨U,hd,h,hB⟩

theorem lift_step {l j : Nat} {base : Wd F n l} {B : Tup F l → Prop}
    {current : Wd F n (m+1)} {P : Tup F (m+1) → Prop}
    (prev : Lift dom base d B current P j) (A : Nat) (a b : F) :
    Lift dom base d B (foldQ dom a b current) (pullT dom current A d a b P) (j+1) := by
  intro U points errs _ miss good
  obtain ⟨V,hv,hv',hp⟩ := descend dom current a b P U miss good
  obtain ⟨T,ht,ht',hb⟩ := prev V points (errs+1) hv hv' hp
  exact ⟨T,ht,ht'.trans (by omega),hb⟩

/-- Only use the chosen lanes in the linear system. No agreement loss
is charged for projecting the tuple, even if the lane map repeats. -/
theorem selected {κ : Type*} [Fintype κ] (lanes : κ → ι)
    (hd : DegLE d T) (miss : (S \ agree dom T Q).card ≤ r)
    (enough : d+2*r < S.card) :
    (∃ E N, Fits dom S (Q ∘ lanes) r d E N) ∧
    ∀ E N, Fits dom S (Q ∘ lanes) r d E N → ∀ i, N i / E = T (lanes i) := by
  have hd' : DegLE d (T ∘ lanes) := fun i => hd (lanes i)
  have miss' : (S \ agree dom (T ∘ lanes) (Q ∘ lanes)).card ≤ r := by
    refine le_trans (card_le_card ?_) miss
    intro x hx
    obtain ⟨hs,hx⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hs, fun h => hx ?_⟩
    exact (mem_agree _ _ _ _).mpr fun i => (mem_agree _ _ _ _).mp h (lanes i)
  exact ⟨locator_exists dom hd' miss',fun _ _ h => exact_recovery dom hd' miss' enough h⟩

/-- Once a folded agreement set has been located, all exact solutions
on sufficiently many of its distinct positions give the same selected
pre-fold polynomials. -/
theorem from_folded {l j : Nat} {base : Wd F n l} {B : Tup F l → Prop}
    {current : Wd F n m} {P : Tup F m → Prop}
    (h : Lift dom base d B current P j) (U : Tup F m) (hd : DegLE d U) (good : ¬ P U)
    (sub : S ⊆ agree dom U current) (many : d+2*j < S.card)
    {κ : Type*} [Fintype κ] (lanes : κ → Fin l → Bool) :
    ∃ T : Tup F l, DegLE d T ∧ ¬ B T ∧
      (∃ E N, Fits dom S (base ∘ lanes) j d E N) ∧
      ∀ E N, Fits dom S (base ∘ lanes) j d E N → ∀ i, N i / E = T (lanes i) := by
  obtain ⟨T,ht,miss,hb⟩ := h U S 0 hd (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  rw [zero_add] at miss
  exact ⟨T,ht,hb,selected dom lanes ht miss many⟩

/-- The conservative dimensions count the full high part at each level. -/
theorem frozen_counts :
    (65541 + 2*6 < 65554 ∧ 65554 ≤ 280000) ∧
    (4099 + 2*4 < 4108 ∧ 4108 ≤ 23500) ∧
    (259 + 2*4 < 268 ∧ 268 ≤ 2080) := by decide

end Lvm6.Balanced.Locate

namespace Lvm6.Balanced.DomainLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def tag (level : Nat) : ByteArray := ⟨#[66,69,69,80,118,49,68,level.toUInt8]⟩
def request (level group : Nat) : ByteArray := pushU64 (tag level) group

theorem length_request (l g : Nat) : (request l g).size = 16 := by
  rw [WitnessSending.size_eq_length,request,pushU64_data,List.length_append]
  simp [tag,enc64]

theorem request_words (l g : Nat) :
    (packBytes (request l g).data.toList).getD 0 0 = toWord (ofLE (tag l).data.toList) ∧
    (packBytes (request l g).data.toList).getD 1 0 = toWord g := by
  rw [request,pushU64_data,kc_packBytes_append_getD _ _ (k := 1) (by rfl),
    kc_packBytes_append_getD _ _ (k := 1) (by rfl)]
  constructor
  · rw [ite_eq_left (by decide),packBytes,List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_range (by change 0 < (8+7)/8; decide)]
    simp [List.take_of_length_le (show (tag l).data.toList.length ≤ 8 by exact le_rfl)]
  · exact kc_packBytes_enc64 g

theorem le8 (b : ByteArray) (i : Nat) (hi : i+8 ≤ b.size) :
    Wire.le b i 8 = ofLE ((b.data.toList.drop i).take 8) := by
  let v := fun j : Nat => b[i+j]?.getD 0
  have he : (b.data.toList.drop i).take 8 = List.ofFn (fun j : Fin 8 => v j.val) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take,List.getElem?_drop,List.getElem?_ofFn]
    split
    · rename_i h
      rw [Array.getElem?_toList]
      change b[i+j]? = some (b[i+j]?.getD 0)
      have hj : i+j < b.size := by omega
      simp only [getElem?_pos, hj, Option.getD_some]
    · rfl
  rw [he]
  have h : Wire.le b i 8 = 0 + ((v 0).toNat <<< 0) + ((v 1).toNat <<< 8) +
      ((v 2).toNat <<< 16) + ((v 3).toNat <<< 24) + ((v 4).toNat <<< 32) +
      ((v 5).toNat <<< 40) + ((v 6).toNat <<< 48) + ((v 7).toNat <<< 56) := by
    simp only [Wire.le, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl, pure_bind]
    change [0,1,2,3,4,5,6,7].foldl (fun x j => x + ((v j).toNat <<< (8*j))) 0 = _
    simp only [List.foldl_cons,List.foldl_nil,Nat.reduceMul]
  rw [h]
  simp [ofLE,List.ofFn_succ,Nat.shiftLeft_eq]
  ring


theorem answer_word (d : Digest) (m : Nat) (hm : m < 4) :
    ((packBytes d.toList).getD m 0).toNat = Wire.le (Wire.bytes d) (8*m) 8 := by
  have hs : (Wire.bytes d).size = 32 := d.size_toArray
  rw [le8 _ _ (by omega),packBytes,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range (by simp; omega)]
  change (toWord (ofLE ((d.toList.drop (8*m)).take 8))).toNat = _
  apply toNat_toWord
  apply lt_of_lt_of_le (ofLE_lt _)
  rw [List.length_take,List.length_drop,Vector.length_toList,min_eq_left (by omega)]
  decide

theorem same_query (a b : ByteArray) (ha : a.size = 16) (hb : b.size = 16)
    (h0 : (packBytes a.data.toList).getD 0 0 = (packBytes b.data.toList).getD 0 0)
    (h1 : (packBytes a.data.toList).getD 1 0 = (packBytes b.data.toList).getD 1 0) :
    a = b := by
  rw [WitnessSending.size_eq_length] at ha hb
  have hh : packBytes a.data.toList = packBytes b.data.toList := by
    apply List.ext_getElem
    · simp [packBytes_length,ha,hb]
    intro i hi hj
    rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hj]
    rw [packBytes_length,ha] at hi
    interval_cases i <;> assumption
  have e := unpack_packBytes a.data.toList
  rw [hh,ha,← hb,unpack_packBytes] at e
  exact ByteArray.ext (Array.toList_inj.mp e.symm)

/-- Register 209 holds a word offset obtained by walking the log. The
first three words identify the request, followed by four coordinates.
Tape reads past a short unrelated record are harmless, since the
length and both query words must match before the answer is used. -/
def fetch : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (fetch n) (.seq
      (.blk [.const 218 (toWord n), .op .add 218 209 218])
      (.input (210+n) 218))

theorem fetch_static : WF (fetch 7) ∧ Lo (fetch 7) ∧ NoLoopT (fetch 7) ∧
    sizeIR (fetch 7) = 43 ∧ ∀ t, cost (fetch 7) t = 43 := by
  simp [fetch,WF,Lo,NoLoopT,Prim.dst,regs,sizeIR,cost,blkSteps]

theorem fetch_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {n : Nat} (hn : n ≤ 7) :
    (semXIR I (fetch n) s).o = s.o ∧
    ∀ i, i ≠ 218 → rd (semXIR I (fetch n) s).M i =
      if 210 ≤ i ∧ i < 210+n then I.getD (toWord (p+(i-210))).toNat 0 else rd s.M i := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i _ => ?_⟩
    rw [ite_eq_right_iff.mpr (by intro hi; omega)]
    rfl
  | succ n ih =>
    obtain ⟨ho,hr⟩ := ih (by omega)
    let t := semXIR I (fetch n) s
    have ht : regs ≤ t.M.size := by unfold t; rw [size_sem]; exact hs
    have hx : rd t.M 209 = toWord p := by simpa [t,hp] using hr 209 (by decide)
    let a : List Prim := [.const 218 (toWord n), .op .add 218 209 218]
    let u := semXIR I (.blk a) t
    have hu : rd u.M = upd (rd t.M) 218 (toWord (p+n)) := by
      unfold u
      rw [kc_blk_rd (by simp [a,Prim.dst]) I t ht]
      funext i
      by_cases hi : i = 218 <;> simp [kcEval,a,kcStep,upd,XOp.eval,hx,hi,toWord_add]
    refine ⟨by rw [fetch,semXIR_seq,semXIR_seq]; exact ho, ?_⟩
    intro i hi
    change rd (Prim.run u.M (.const (210+n) (I.getD (rd u.M 218).toNat 0))) i = _
    rw [rd_run_kcStep _ _ (by simp [Prim.dst,u,size_sem]; unfold regs at ht; omega),hu]
    have he : (upd (rd t.M) 218 (toWord (p+n)) 218).toNat = (toWord (p+n)).toNat := by
      simp only [upd,ite_true]
    rw [he]
    simp only [kcStep,upd,hi,ite_false,t,hr i hi]
    split_ifs <;> first | rfl | omega | (subst i; simp)

def matchesRequest (M : Mem) (level group : Nat) : Prop :=
  rd M 210 = toWord 16 ∧ rd M 211 = toWord (ofLE (tag level).data.toList) ∧
  rd M 212 = toWord group

/-- At every log entry the register test is equivalent to byte equality.
A matching request puts exactly the verifier's four coordinates in 213–216. -/
theorem fetch_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : regs ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k)) (l g : Nat) :
    let M := (semXIR (extractorInput c p log).toArray (fetch 7) s).M
    (matchesRequest M l g ↔ log[k].1 = request l g) ∧
    (matchesRequest M l g → ∀ m < 4, (rd M (213+m)).toNat =
      Wire.le (Wire.bytes log[k].2) (8*m) 8) := by
  let I := (extractorInput c p log).toArray
  let M := (semXIR I (fetch 7) s).M
  let a := posL p.size + 1 + entryOff log k
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have hd : entryOff log (k+1) ≤ entryOff log log.length := by
    rw [entryOff_length]; exact entryOff_le_sum log (k+1)
  rw [entryOff_succ log hk,qWords] at hd
  have lim : a+5+(log[k].1.size+7)/8 ≤ 2^64 := by unfold a; omega
  have word (i : Nat) (hi : i < 7) (ha : a+i < 2^64) :
      rd M (210+i) = (extractorInput c p log).getD (a+i) 0 := by
    have hh := (fetch_sem I s hs hp (n := 7) le_rfl).2 (210+i) (by omega)
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left,toNat_toWord ha] at hh
    exact hh.trans (getD_toArray _ _)
  have size : rd M 210 = toWord log[k].1.size := by
    exact (word 0 (by decide) (by omega)).trans (tape_entry4 c p log rfl hk)
  have qw (h : log[k].1.size = 16) (j : Nat) (hj : j < 2) :
      rd M (211+j) = (packBytes log[k].1.data.toList).getD j 0 := by
    rw [show 211+j = 210+(1+j) by omega,word _ (by omega) (by omega),← Nat.add_assoc]
    exact tape_query4 c p log rfl hk (by rw [h]; omega)
  obtain ⟨e0,e1⟩ := request_words l g
  have test : matchesRequest M l g ↔ log[k].1 = request l g := by
    rw [matchesRequest,size]
    constructor
    · rintro ⟨h,h0,h1⟩
      have hh := congrArg BitVec.toNat h
      rw [toNat_toWord hq,toNat_toWord (by decide)] at hh
      exact same_query _ _ hh (length_request l g)
        ((qw hh 0 (by decide)).symm.trans (h0.trans e0.symm))
        ((qw hh 1 (by decide)).symm.trans (h1.trans e1.symm))
    · intro h
      have hl : log[k].1.size = 16 := by rw [h,length_request]
      exact ⟨congrArg toWord hl,(qw hl 0 (by decide)).trans (by rw [h]; exact e0),
        (qw hl 1 (by decide)).trans (by rw [h]; exact e1)⟩
  refine ⟨test, fun h m hm => ?_⟩
  have hl : log[k].1.size = 16 := by rw [test.mp h,length_request]
  change (rd M (213+m)).toNat = _
  rw [show 213+m = 210+(3+m) by omega,word _ (by omega) (by omega),
    show a+(3+m) = a+1+(log[k].1.size+7)/8+m by omega,
    tape_answer4 c p log (pL := posL p.size) rfl hk hm,answer_word _ _ hm]

/-- Scan by level, retaining the group index in 212 for direct addressing.
This avoids a fresh walk through the log for each group. -/
def checkLevel (l : Nat) : List Prim :=
  [.const 218 (toWord 16), .op .xor 218 210 218,
   .const 219 (toWord (ofLE (tag l).data.toList)), .op .xor 219 211 219,
   .op .or 218 218 219]

def readGroup (l : Nat) : XIR := .seq (fetch 7) (.blk (checkLevel l))

theorem readGroup_static (l : Nat) : WF (readGroup l) ∧ Lo (readGroup l) ∧
    NoLoopT (readGroup l) ∧ sizeIR (readGroup l) = 53 ∧ ∀ t, cost (readGroup l) t = 53 := by
  obtain ⟨hw,hl,hn,hz,hc⟩ := fetch_static
  simp [readGroup,WF,Lo,NoLoopT,checkLevel,Prim.dst,regs,sizeIR,cost,blkSteps,hw,hl,hn,hz,hc]

theorem checkLevel_sem (l : Nat) (I : Array Word) (t : St) (ht : regs ≤ t.M.size) :
    let M := (semXIR I (.blk (checkLevel l)) t).M
    (rd M 218 = 0 ↔ rd t.M 210 = toWord 16 ∧
      rd t.M 211 = toWord (ofLE (tag l).data.toList)) ∧
    ∀ i, i ≠ 218 → i ≠ 219 → rd M i = rd t.M i := by
  dsimp only
  rw [kc_blk_rd (by simp [checkLevel,Prim.dst]) I t ht]
  constructor
  · simp [checkLevel,kcEval,kcStep,upd,XOp.eval,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
  · intro i hi hj
    simp [checkLevel,kcEval,kcStep,upd,hi,hj]

theorem readGroup_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : regs ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k)) (l : Nat) :
    let v := semXIR (extractorInput c p log).toArray (readGroup l) s
    v.o = s.o ∧
    (∀ i, i < 210 ∨ 219 < i → rd v.M i = rd s.M i) ∧
    (∀ g, (rd v.M 218 = 0 ∧ rd v.M 212 = toWord g) ↔ log[k].1 = request l g) ∧
    (rd v.M 218 = 0 → ∀ m < 4, (rd v.M (213+m)).toNat =
      Wire.le (Wire.bytes log[k].2) (8*m) 8) := by
  let I := (extractorInput c p log).toArray
  let t := semXIR I (fetch 7) s
  obtain ⟨he,hf⟩ := checkLevel_sem l I t (by unfold t; rw [size_sem]; exact hs)
  obtain ⟨ho,hr⟩ := fetch_sem I s hs hp (n := 7) le_rfl
  dsimp only [readGroup,semXIR_seq]
  refine ⟨ho,?_,?_,?_⟩
  · intro i hi
    rw [hf i (by omega) (by omega),hr i (by omega),ite_eq_right_iff.mpr (by intro h; omega)]
  · intro g
    rw [he,hf 212 (by decide) (by decide),and_assoc]
    exact (fetch_log c p log hk hq ht s hs hp l g).1
  · intro h m hm
    rw [hf (213+m) (by omega) (by omega)]
    obtain ⟨h0,h1⟩ := he.mp h
    apply (fetch_log c p log hk hq ht s hs hp l (rd t.M 212).toNat).2 _ m hm
    exact ⟨h0,h1,by simp [toWord,t,I]⟩

end Lvm6.Balanced.DomainLog

namespace Lvm6.Balanced.DomainLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 10000

/-- Five words per group, with a separate presence bit so that an all-zero
answer and a missing query remain distinct. Reserve 2^24 words per level. -/
def base (l : Nat) := 2^32 + 2^25 * l
def slot (l g : Nat) := base l + 5*g

theorem slot_bounds {l g : Nat} (hl : l < 3) (hg : g < 2^22) :
    regs ≤ slot l g ∧ slot l g + 5 ≤ base (l+1) ∧ base (l+1) ≤ XB.mem6B := by
  unfold slot base regs XB.mem6B
  omega

def source (n : Nat) := if n = 4 then cOne else 213+n

def address (l n : Nat) : List Prim :=
  [.const 220 (toWord 5), .op .mul 220 220 212,
   .const 221 (toWord (base l+n)), .op .add 220 220 221]

def put (l : Nat) : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (put l n) (.seq (.blk (address l n)) (.store 220 (source n)))

theorem wf_put (l n : Nat) : WF (put l n) := by
  induction n <;> simp_all [put,WF,address,Prim.dst,cTmp]

theorem put_static (l : Nat) : NoLoopT (put l 5) ∧ sizeIR (put l 5) = 71 ∧
    hasOut (put l 5) = false ∧ ∀ t, cost (put l 5) t = 66 := by
  simp [put,address,NoLoopT,sizeIR,cost,blkSteps,hasOut]

theorem put_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g n : Nat} (hl : l < 3) (hg : g < 2^22) (hn : n ≤ 5) (h : rd s.M 212 = toWord g) :
    (semXIR I (put l n) s).o = s.o ∧
    ∀ i, i ≠ cTmp → i ≠ 220 → i ≠ 221 →
      rd (semXIR I (put l n) s).M i =
        if slot l g ≤ i ∧ i < slot l g+n then rd s.M (source (i-slot l g)) else rd s.M i := by
  obtain ⟨hlow,hhigh,hmem⟩ := slot_bounds hl hg
  induction n with
  | zero =>
    exact ⟨rfl,fun i _ _ _ => by simp [put,semXIR,runPrims]⟩
  | succ n ih =>
    obtain ⟨ho,hr⟩ := ih (by omega)
    let t := semXIR I (put l n) s
    let u := semXIR I (.blk (address l n)) t
    have ht : Inv t.M := inv_sem I (wf_put l n) hs
    have hu : Inv u.M := inv_sem I (by simp [WF,address,Prim.dst]) ht
    have he : rd u.M = kcEval (address l n) (rd t.M) :=
      kc_blk_rd (by simp [address,Prim.dst]) I t ht.1
    have hf (i : Nat) (hi : i ≠ 220) (hj : i ≠ 221) : rd u.M i = rd t.M i := by
      rw [he]; simp [address,kcEval,kcStep,upd,hi,hj]
    have hreg (i : Nat) (hi : i < regs) (hj : i ≠ cTmp) (hk : i ≠ 220) (hm : i ≠ 221) :
        rd t.M i = rd s.M i := by
      rw [hr i hj hk hm,ite_eq_right_iff.mpr (by intro hp; omega)]
    have haddr : rd u.M 220 = toWord (slot l g+n) := by
      have hh := (hreg 212 (by decide) (by decide) (by decide) (by decide)).trans h
      rw [he]
      simp [address,kcEval,kcStep,upd,XOp.eval,hh,slot,toWord,← BitVec.ofNat_mul,← BitVec.ofNat_add]
      congr 1
      omega
    have hv : source n < 220 ∧ source n ≠ cTmp := by unfold source cOne cTmp; split <;> omega
    have hz' : slot l g+n < u.M.size := by
      unfold u t; rw [size_sem,size_sem]; omega
    have hb : slot l g+n < 2^64 := by unfold XB.mem6B at hmem; omega
    rw [put,semXIR_seq,semXIR_seq]
    refine ⟨?_, ?_⟩
    · simp only [semXIR, ho]
    intro i hi hj hk
    have str (x : St) : (semXIR I (.store 220 (source n)) x).M = storeM x.M 220 (source n) := rfl
    rw [str]
    rw [rd_storeM hu haddr (by omega) hb hz' (by decide) hv.2 hi,
      hf i hj hk,hf (source n) (by omega) (by omega),
      hreg _ (by unfold regs; omega) hv.2 (by omega) (by omega),hr i hi hj hk]
    split_ifs <;> first | rfl | omega | (subst i; simp)

/-- Only records with the requested tag and an in-range group can write.
The final level has half as many groups as the other two. -/
def groups (l : Nat) := if l = 0 then 2^22 else if l = 1 then 2^21 else 2^20
def inRange (l : Nat) : List Prim :=
  [.const 219 (toWord (groups l)), .op .ltu 219 212 219]

def deposit (l : Nat) : XIR :=
  .ite 218 (.blk []) (.seq (.blk (inRange l)) (.ite 219 (put l 5) (.blk [])))

def visit (l : Nat) : XIR := .seq (readGroup l) (deposit l)

theorem visit_static (l : Nat) : WF (visit l) ∧ NoLoopT (visit l) ∧
    sizeIR (visit l) = 133 ∧ hasOut (visit l) = false ∧ ∀ t, cost (visit l) t = 126 := by
  obtain ⟨hw,_,hn,hz,hc⟩ := readGroup_static l
  obtain ⟨hN,hZ,hO,hC⟩ := put_static l
  have hh : hasOut (readGroup l) = false := by simp [readGroup,fetch,hasOut]
  simp [visit,deposit,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,hw,hn,hz,hc,hN,hZ,hO,hC,hh,
    wf_put,inRange,Prim.dst]

theorem groups_le (l : Nat) : groups l ≤ 2^22 := by unfold groups; split_ifs <;> decide

theorem deposit_slot (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g : Nat} (hl : l < 3) (hg : g < groups l) {m : Nat} (hm : m < 5) :
    rd (semXIR I (deposit l) s).M (slot l g+m) =
      if rd s.M 218 = 0 ∧ rd s.M 212 = toWord g then rd s.M (source m)
      else rd s.M (slot l g+m) := by
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord,a]
  have hg' := lt_of_lt_of_le hg (groups_le _)
  have he : rd s.M 212 = toWord g ↔ a = g := by
    constructor
    · intro h
      unfold a
      rw [h,toNat_toWord (by omega)]
    · intro h
      exact h ▸ ha
  have high := (slot_bounds hl hg').1
  unfold regs at high
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  simp only [he]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h,semXIR_seq,branch,hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 (slot l g+m)
          (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h',ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      rw [hw]
      by_cases hag : a = g
      · subst g
        simp only [h,true_and,ite_true,Nat.add_sub_cancel_left]
        rw [ite_eq_left (by omega),hf _ (by unfold source cOne; split <;> omega)]
      · rw [ite_eq_right_iff.mpr (by intro h0; unfold slot at h0; omega),
          hf _ (by omega),ite_eq_right_iff.mpr (by intro h0; exact (hag h0.2).elim)]
    · have hag : a ≠ g := by omega
      simp only [h',h,hag,ite_false,ite_true,and_false]
      exact hf _ (by omega)
  · simp only [h,ite_false,false_and]; rfl


/-- The state transition at any legal group depends only on exact equality
of the log request. All other records leave its five words untouched. -/
theorem visit_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (visit l) s).M (slot l g+m)).toNat =
      if log[k].1 = request l g then
        if m = 4 then 1 else Wire.le (Wire.bytes log[k].2) (8*m) 8
      else (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  obtain ⟨_,hf,he,ha⟩ := readGroup_log c p log hk hq ht s hs.1 hp l
  rw [visit,semXIR_seq,deposit_slot I v hv hz' hl hg hm]
  by_cases h : log[k].1 = request l g
  · have e := (he g).mpr h
    rw [ite_eq_left e,ite_eq_left h]
    by_cases h4 : m = 4
    · rw [source,ite_eq_left h4,ite_eq_left h4,cOne,hv.2 0 (by decide)]
      rfl
    · simp only [source,h4,ite_false]
      exact ha e.1 m (by omega)
  · have e := mt (he g).mp h
    have low := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
    unfold regs at low
    rw [ite_eq_right e,ite_eq_right h]
    exact congrArg BitVec.toNat (hf (slot l g+m) (by omega))

end Lvm6.Balanced.DomainLog

namespace Lvm6.Balanced.DomainLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

/-- Advance by the length word, the packed body and optionally a digest.
Splitting off the low bits avoids overflow on full-width byte lengths. -/
def bump (extra : Nat) := ceil8Ps 223 222 ++
  [.op .add 209 209 223, .const 223 (toWord extra), .op .add 209 209 223]

def skip (extra : Nat) : XIR := .seq (.input 222 209) (.blk (bump extra))

def start : XIR := .seq (.blk [.const 209 (toWord 4)]) (.seq (skip 1)
  (.seq (.input 206 209) (.blk [.op .add 209 209 cOne])))

def step (l : Nat) := XIR.seq (visit l) (skip 5)
def scan (l : Nat) := XIR.seq start (.loopT 207 206 ⟨0,1,5⟩ (step l))

theorem skip_static (a : Nat) : WF (skip a) ∧ Lo (skip a) ∧ NoLoopT (skip a) ∧
    ¬ Writes (skip a) 207 ∧ hasOut (skip a) = false ∧ sizeIR (skip a) = 21 ∧
    ∀ t, cost (skip a) t = 21 := by
  simp [skip,bump,ceil8Ps,rKc,rT2,WF,Lo,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps,regs,Prim.dst]

theorem untouched (l : Nat) (i : Nat) (hi : 205 ≤ i) (hj : i < 210) :
    ¬ Writes (visit l) i := by
  simp [visit,readGroup,fetch,checkLevel,deposit,inRange,put,address,Writes,cTmp,Prim.dst]
  omega

theorem skip_sem (I : Array Word) (s : St) (hs : Inv s.M) (a : Nat)
    {p n : Nat} (hp : rd s.M 209 = toWord p) (h : p < 2^64)
    (hn : I.getD p 0 = toWord n) (hb : n < 2^64) :
    rd (semXIR I (skip a) s).M 209 = toWord (p+a+(n+7)/8) := by
  let t := semXIR I (.input 222 209) s
  have ht : Inv t.M := inv_sem I (by simp [WF]) hs
  have h209 : rd t.M 209 = toWord p := by
    exact (frame I (.input 222 209) s (by simp [WF]) hs 209 (by decide)
      (by simp [Writes])).trans hp
  have h222 : rd t.M 222 = toWord n := by
    have hz := hs.1
    unfold regs at hz
    unfold t
    rw [semXIR,rd_set_self (by omega),hp,toNat_toWord h,hn]
  rw [skip,semXIR_seq,kc_blk_rd (by simp [bump,ceil8Ps,rKc,rT2,Prim.dst]) I t ht.1]
  have e : toWord p + ceil8 (toWord n) + toWord a = toWord (p+a+(n+7)/8) := by
    rw [ceil8_toWord hb,toWord_add,toWord_add]
    congr 1; omega
  simpa [bump,ceil8Ps,rKc,rT2,kcEval,kcStep,upd,XOp.eval,h209,h222,ceil8] using e

theorem start_static : WF start ∧ Lo start ∧ NoLoopT start ∧ hasOut start = false ∧
    sizeIR start = 27 ∧ ∀ t, cost start t = 27 := by
  obtain ⟨hw,hl,hn,_,ho,hz,hc⟩ := skip_static 1
  simp [start,WF,Lo,NoLoopT,hasOut,sizeIR,cost,blkSteps,regs,Prim.dst,hw,hl,hn,ho,hz,hc]

theorem step_static (l : Nat) : WF (step l) ∧ NoLoopT (step l) ∧
    ¬ Writes (step l) 207 ∧ hasOut (step l) = false ∧ sizeIR (step l) = 155 ∧
    ∀ t, cost (step l) t = 148 := by
  obtain ⟨hw,_,hn,hx,ho,hz,hc⟩ := skip_static 5
  obtain ⟨vw,vn,vz,vo,vc⟩ := visit_static l
  simp [step,WF,NoLoopT,Writes,hasOut,sizeIR,cost,hw,hn,hx,ho,hz,hc,vw,vn,vz,vo,vc,
    untouched l 207 (by decide) (by decide)]

theorem scan_static (l : Nat) : WF (scan l) ∧ hasOut (scan l) = false ∧
    sizeIR (scan l) = 188 ∧ ∀ t, cost (scan l) t = 31 + (t/5)*151 := by
  obtain ⟨hw,_,_,ho,hz,hc⟩ := start_static
  obtain ⟨vw,_,vx,vo,vz,vc⟩ := step_static l
  simp [scan,WF,hasOut,sizeIR,cost,Aff.eval,regs,cTmp,hw,ho,hz,hc,vw,vx,vo,vz,vc]
  omega

theorem start_sem (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) :
    let v := semXIR (extractorInput c p log).toArray start s
    rd v.M 209 = toWord (posL p.size + 1) ∧ rd v.M 206 = toWord log.length := by
  let I := (extractorInput c p log).toArray
  let u := semXIR I (.blk [.const 209 (toWord 4)]) s
  let t := semXIR I (skip 1) u
  have hu : Inv u.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have hv : Inv t.M := inv_sem I (skip_static 1).1 hu
  have h4 : rd u.M 209 = toWord 4 := by
    unfold u
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  have hpos : rd t.M 209 = toWord (posL p.size) :=
    skip_sem I u hu 1 h4 (by decide) ((getD_toArray _ _).trans (tape_getD4 c p log)) hp
  have endp := tape_entries_end4 c p log (pL := posL p.size) rfl
  have hcount : I.getD (rd t.M 209).toNat 0 = toWord log.length := by
    rw [hpos,toNat_toWord (by omega),getD_toArray,tape_getD_posL4 c p log (pL := posL p.size) rfl]
  let w := semXIR I (.input 206 209) t
  have hw : Inv w.M := inv_sem I (by simp [WF]) hv
  have h209 := (frame I (.input 206 209) t (by simp [WF]) hv 209 (by decide)
    (by simp [Writes])).trans hpos
  have h206 : rd w.M 206 = toWord log.length := by
    have hz := hv.1
    unfold regs at hz
    unfold w
    rw [semXIR,rd_set_self (by omega),hcount]
  have hone : rd w.M cOne = toWord 1 := hw.2 0 (by decide)
  change rd w.M 209 = _ at h209
  dsimp only [start,semXIR_seq]
  rw [kc_blk_rd (by simp [Prim.dst]) I w hw.1]
  simp [kcEval,kcStep,upd,XOp.eval,h209,h206,hone,toWord_add]

theorem count_sem (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) :
    let v := semXIR (extractorInput c p log).toArray start s
    (rd (entryT 207 206 v.M) 207).toNat = log.length ∧
    log.length ≤ (extractorInput c p log).length / 5 := by
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have h5 := length_logEntries log
  rw [entries_length,← entryOff_length] at h5
  have hv := (start_sem c p log s hs hp ht).2
  have hz := hs.1
  unfold regs at hz
  dsimp only
  rw [rd_entryT (by rw [size_sem]; omega),hv,toNat_toWord (by omega)]
  exact ⟨rfl,by omega⟩

private theorem bounded_loop (I : Array Word) (t : Nat) (s : St) (a b : XIR)
    (ha : NoLoopT a) (hb : NoLoopT b)
    (hc : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat ≤ t / 5) :
    BoundsOk I t (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s := by
  have fixed (x : XIR) (hx : NoLoopT x) (v : St) : BoundsOk I t x v := boundsOk_of_noLoopT' hx v
  rw [BoundsOk,BoundsOk]
  exact ⟨fixed a ha s, by simpa [Aff.eval] using hc, fun _ _ => fixed b hb _⟩

theorem scan_bounds (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) (l : Nat) :
    BoundsOk (extractorInput c p log).toArray (extractorInput c p log).length (scan l) s := by
  obtain ⟨hc,hl⟩ := count_sem c p log s hs hp ht
  exact bounded_loop _ _ s start (step l) start_static.2.2.1 (step_static l).2.1
    (le_trans (le_of_eq hc) hl)

def update (l g m : Nat) (old : Nat) (e : ByteArray × Digest) : Nat :=
  if e.1 = request l g then
    if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8
  else old

theorem step_sem (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    let t := semXIR (extractorInput c p log).toArray (step l) s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log (k+1)) ∧
    (rd t.M (slot l g+m)).toNat = update l g m (rd s.M (slot l g+m)).toNat log[k] := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (visit l) s
  have hv : Inv v.M := inv_sem I (visit_static l).1 hs
  have hp' : rd v.M 209 = toWord (posL p.size + 1 + entryOff log k) :=
    (frame I _ s (visit_static l).1 hs 209 (by decide) (untouched l _ (by decide) (by decide))).trans hp
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have ho := entryOff_lt log hk le_rfl
  have hq' := (getD_toArray _ _).trans (tape_entry4 c p log (pL := posL p.size) rfl hk)
  have low := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  dsimp only [step,semXIR_seq]
  constructor
  · rw [skip_sem I v hv 5 hp' (by omega) hq' hq,entryOff_succ log hk,qWords]
    exact congrArg toWord (by clear * - hk; omega)
  · rw [hframe I _ v (skip_static 5).2.1 _ (by omega)]
    exact visit_log c p log hk hq ht s hs hz hp hl hg hm

/-- After k visits the cursor points exactly at entry k. Each group has
the last matching answer in the prefix, or its initial value if absent. -/
theorem prefix_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5)
    (k : Nat) (hk : k ≤ log.length) :
    let t := iterL (semXIR (extractorInput c p log).toArray (step l)) 207 k s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log k) ∧
    (rd t.M (slot l g+m)).toNat =
      (log.take k).foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  have high := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  unfold regs at high
  induction k with
  | zero => simpa [iterL,entryOff] using hp
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    obtain ⟨hc,hr⟩ := ih (by omega)
    have hlt : k < log.length := hk
    obtain ⟨hc',hr'⟩ := step_sem c p log hlt (hq _ (List.getElem_mem hlt)) ht t hi hsize hc hl hg hm
    dsimp only
    rw [iterL_succ',rd_decS (by decide),rd_decS (by omega),
      List.take_succ_eq_append_getElem hlt,List.foldl_append,List.foldl_cons,List.foldl_nil,← hr]
    exact ⟨hc',hr'⟩

def enter (u : St) : St := ⟨entryT 207 206 u.M,u.o⟩

private theorem run_loop (I : Array Word) (s : St) (a b : XIR) (n : Nat)
    (h : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat = n) :
    semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s =
    iterL (semXIR I b) 207 n (enter (semXIR I a s)) := by
  subst n
  rfl

private theorem init_loop (I : Array Word) (s : St) (a : XIR) (ha : WF a) (lo : Lo a)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (j : Nat) (hj : regs ≤ j) :
    let w := enter (semXIR I a s)
    Inv w.M ∧ XB.mem6B ≤ w.M.size ∧ rd w.M 209 = rd (semXIR I a s).M 209 ∧
      rd w.M j = rd s.M j := by
  let v := semXIR I a s
  have hv := inv_sem I ha hs
  have hsize : XB.mem6B ≤ (entryT 207 206 v.M).size := by
    rw [size_entryT]; unfold v; rw [size_sem]; exact hz
  have hw : Inv (entryT 207 206 v.M) :=
    inv_of_frame hv (size_entryT ..) (fun i hi => entryT_frame _ (by omega))
  exact ⟨hw,hsize,entryT_frame _ (by decide),
    (entryT_frame _ (by unfold regs at hj; omega)).trans (hframe I a s lo _ hj)⟩

theorem scan_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (scan l) s).M (slot l g+m)).toNat =
      log.foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let w := enter (semXIR I start s)
  have high := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  obtain ⟨hw,hsize,hpos,hslot⟩ := init_loop I s start start_static.1 start_static.2.1 hs hz
    (slot l g+m) (by omega)
  have hc := hpos.trans (start_sem c p log s hs hp ht).1
  have e := (prefix_sem c p log hq ht w hw hsize hc hl hg hm log.length le_rfl).2
  rw [List.take_length] at e
  have n := (count_sem c p log s hs hp ht).1
  rw [scan,run_loop I s start (step l) log.length n]
  exact e.trans (congrArg (fun x : Word => log.foldl (update l g m) x.toNat) hslot)

end Lvm6.Balanced.DomainLog

namespace Lvm6.Balanced.DomainLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Balanced.Wire (preOutput parse_wf)
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 10000

/-- Lazy sampling cannot append an already recorded query. This property
holds for the joint prover and verifier program, regardless of adaptivity. -/
theorem restrict_logs {α : Type} (B : α → Log → Prop) (A : OProg α) (log : Log)
    (h : (log.map Prod.fst).Nodup) :
    prob B A log = prob (fun x L => (L.map Prod.fst).Nodup ∧ B x L) A log := by
  apply le_antisymm
  · refine prob_mono_of_inv (fun L => (L.map Prod.fst).Nodup) ?_
      (fun x L hl hb => ⟨hl,hb⟩) A h
    intro L q a hl he
    have hn : q ∉ L.map Prod.fst := by
      intro hq
      obtain ⟨e,hm,eq⟩ := List.mem_map.mp hq
      have hf := List.find?_eq_none.mp he e hm
      simp [eq] at hf
    rw [List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨hl,by simp,?_⟩
    intro b hb d hd heq
    have hbq : b = q := heq.trans (List.mem_singleton.mp hd)
    exact hn (hbq ▸ hb)
  · exact prob_mono (fun _ _ h' => h'.2) A log

theorem missing (l g m : Nat) (log : Log) (h : request l g ∉ log.map Prod.fst) (z : Nat) :
    log.foldl (update l g m) z = z := by
  induction log generalizing z with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [List.foldl_cons,ih h.2,update,ite_eq_right (Ne.symm h.1)]

def lookup (log : Log) (l g : Nat) := log.find? fun e => e.1 = request l g

theorem fold_lookup (l g m : Nat) (log : Log) (h : (log.map Prod.fst).Nodup) (z : Nat) :
    log.foldl (update l g m) z =
      match lookup log l g with
      | none => z
      | some e => if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8 := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at h
    by_cases he : e.1 = request l g
    · have hq : request l g ∉ es.map Prod.fst := he ▸ h.1
      rw [List.foldl_cons,missing l g m es hq]
      simp [lookup,List.find?,update,he]
    · rw [List.foldl_cons,update,ite_eq_right he,ih h.2]
      simp [lookup,List.find?,he]

def initial (x : List Word) := semXIR x.toArray (parseIR 0)
  (semXIR x.toArray (parseIR pz6F) (initSt (XB.mem6B + mpwX * x.length)))

theorem initial_spec (x : List Word) :
    Inv (initial x).M ∧ XB.mem6B ≤ (initial x).M.size ∧
    ∀ i, regs ≤ i → rd (initial x).M i = 0 := by
  have hlo (n : Nat) : Lo (parseIR n) := by
    simp [parseIR,Lo,readAt,kindPs,Prim.dst,regs,rA,rK,rB0,rIsK,rIsSz,rLen]
  unfold initial
  refine ⟨inv_sem _ (parse_wf _) (inv_sem _ (parse_wf _)
    (inv_initSt (Nat.le_add_right_of_le (by decide : regs ≤ XB.mem6B)))),?_,?_⟩
  · simp only [size_sem,initSt_M,size_runPrims,Array.size_replicate]
    omega
  intro i hi
  rw [hframe _ _ _ (hlo 0) i hi,hframe _ _ _ (hlo pz6F) i hi,initSt_M]
  unfold regs at hi
  simp only [runPrims,initPs,List.foldl,Prim.run,cOne,cBase,cRed,c63]
  simp only [rd_set_ne (show 3 ≠ i by omega),rd_set_ne (show 2 ≠ i by omega),
    rd_set_ne (show 1 ≠ i by omega),rd_set_ne (show 0 ≠ i by omega)]
  simp [Lvm.X.rd,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
  split <;> rfl

def point (M : Mem) (l j : Nat) : Option Nat :=
  if (rd M (slot l (j/4)+4)).toNat = 1 then
    some (rd M (slot l (j/4)+j%4)).toNat
  else none

theorem point_spec (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    {l j : Nat} (hl : l < 3) (hj : j/4 < groups l) :
    point (preOutput (scan l) (extractorInput c p log)).M l j =
      (lookup log l (j/4)).map (fun e => Wire.le (Wire.bytes e.2) (8*(j%4)) 8) := by
  let x := extractorInput c p log
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have high := (slot_bounds hl (lt_of_lt_of_le hj (groups_le _))).1
  have hw (m : Nat) (hm : m < 5) : (rd (preOutput (scan l) x).M (slot l (j/4)+m)).toNat =
      match lookup log l (j/4) with
      | none => 0
      | some e => if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8 := by
    have he := scan_sem c p log hq ht hp (initial x) hi hz hl hj hm
    rw [h0 _ (by omega),fold_lookup _ _ _ _ hd] at he
    exact he
  unfold point
  rw [hw 4 (by decide),hw (j%4) (by omega)]
  cases lookup log l (j/4) <;> simp [show j%4 ≠ 4 by omega]

/-- Replay the verifier's domain stage from extracted memory, preserving
its order, repeated positions and failure behavior for missing answers. -/
def fromTable (M : Mem) (l : Nat) (rs : Wire.Rows) (done : Wire.Opened → Option Bool) :
    List Nat → Wire.Opened → Option Bool
  | [], out => done out.reverse
  | j::js, out =>
    match rs.lookup j with
    | none => some false
    | some row => (point M l j).bind fun x => fromTable M l rs done js ((x,row)::out)

theorem table_domain (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    {l : Nat} (hl : l < 3) (rs : Wire.Rows) (done : Wire.Opened → OProg Bool)
    (js : List Nat) (hj : ∀ j ∈ js, j/4 < groups l) (out : Wire.Opened) :
    fromTable (preOutput (scan l) (extractorInput c p log)).M l rs
      (fun z => (done z).runLog log) js out =
    (Wire.domain l rs done js out).runLog log := by
  induction js generalizing out with
  | nil => rfl
  | cons j js ih =>
    rw [fromTable,Wire.domain]
    cases he : rs.lookup j with
    | none => rfl
    | some row =>
      have h := point_spec c p log hq ht hp hd hl (hj j (by simp))
      have tail := ih (fun i hi => hj i (List.mem_cons_of_mem j hi))
      simp only [h,lookup,request,tag,OProg.runLog,Option.bind_map,Function.comp_def,tail]
      rfl

theorem positions_fit (a : Wire.Answers) {l : Nat} (k m : Nat) :
    ∀ j ∈ Wire.positions a k (if l = 0 then 24 else if l = 1 then 23 else 22) m, j/4 < groups l := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  generalize hx : (if l = 0 then 24 else if l = 1 then 23 else 22 : Nat) = h
  have hh : 2^h = 4 * groups l := by
    subst h
    unfold groups
    split_ifs <;> decide
  apply Nat.div_lt_of_lt_mul
  rw [← hh]
  exact Nat.mod_lt _ (by have := Nat.two_pow_pos h; omega)

end Lvm6.Balanced.DomainLog

namespace Lvm6.Balanced.DomainLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Balanced.Wire (preOutput RecoveryOk)
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

/-- All heap cells outside the level's reserved range survive a deposit. -/
theorem deposit_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l i : Nat} (hl : l < 3) (hi : regs ≤ i) (far : i < base l ∨ base (l+1) ≤ i) :
    rd (semXIR I (deposit l) s).M i = rd s.M i := by
  let a := (rd s.M 212).toNat
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have ha : rd t.M 212 = toWord a := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,toWord,a]
  have hi' : rd t.M i = rd s.M i :=
    hframe I _ s (by simp [Lo,inRange,Prim.dst,regs]) i hi
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  split
  · rw [semXIR_seq,branch,hc]
    by_cases h : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have ha' := lt_of_lt_of_le h (groups_le _)
      have bound := (slot_bounds hl ha').2.1
      have hn : ¬ (slot l a ≤ i ∧ i < slot l a+5) := by unfold slot at *; omega
      unfold regs at hi
      have hw := (put_sem I t ht htz hl ha' (n := 5) le_rfl ha).2 i
        (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h,ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      rw [hw,ite_eq_right hn,hi']
    · simp only [h,ite_false,ite_true]
      exact hi'
  · rfl

theorem step_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l i : Nat} (hl : l < 3) (hi : regs ≤ i) (far : i < base l ∨ base (l+1) ≤ i) :
    rd (semXIR I (step l) s).M i = rd s.M i := by
  let t := semXIR I (readGroup l) s
  have ht : Inv t.M := inv_sem I (readGroup_static l).1 hs
  have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
  rw [step,semXIR_seq,hframe I _ _ (skip_static 5).2.1 i hi,
    visit,semXIR_seq,deposit_frame I t ht htz hl hi far]
  exact hframe I _ s (readGroup_static l).2.1 i hi

private theorem preserve_loop (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {i : Nat} (hi : regs ≤ i) (a b : XIR) (ha : WF a) (lo : Lo a) (hb : WF b)
    (keep : ∀ t : St, Inv t.M → XB.mem6B ≤ t.M.size → rd (semXIR I b t).M i = rd t.M i) :
    rd (semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s).M i = rd s.M i := by
  let v := semXIR I a s
  let w := enter v
  have hv : Inv v.M := inv_sem I ha hs
  have hw : Inv w.M := inv_of_frame hv (size_entryT ..) (fun j hj => entryT_frame _ (by omega))
  have hsize : w.M.size = s.M.size := (size_entryT ..).trans (size_sem ..)
  have he : rd w.M i = rd s.M i :=
    (entryT_frame _ (by unfold regs at hi; omega)).trans (hframe I a s lo _ hi)
  have loop (n : Nat) : rd (iterL (semXIR I b) 207 n w).M i = rd s.M i := by
    induction n with
    | zero => exact he
    | succ n ih =>
      have hinv := iterL_inv (c := 207) (by decide)
        (fun _ h => inv_sem I hb h) n w hw
      rw [iterL_succ',rd_decS (by unfold regs at hi; omega),keep _ hinv _,ih]
      rw [size_iterL (fun u => size_sem I b u),hsize]; exact hz
  have run (a : XIR) (v : St) :
      semXIR I (.loopT 207 206 ⟨0,1,5⟩ a) v =
        iterL (semXIR I a) 207 (rd (entryT 207 206 v.M) 207).toNat (enter v) := rfl
  rw [semXIR_seq,run]
  exact loop _

theorem scan_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l i : Nat} (hl : l < 3) (hi : regs ≤ i) (far : i < base l ∨ base (l+1) ≤ i) :
    rd (semXIR I (scan l) s).M i = rd s.M i :=
  preserve_loop I s hs hz hi start (step l) start_static.1 start_static.2.1 (step_static l).1
    (fun t h z => step_frame I t h z hl hi far)

def build : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (build n) (scan n)

theorem build_static (n : Nat) : WF (build n) ∧ hasOut (build n) = false ∧
    sizeIR (build n) = 1+189*n ∧ ∀ t, cost (build n) t = 1 + (32+(t/5)*151)*n := by
  induction n with
  | zero => simp [build,WF,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨hw,ho,hz,hc⟩ := ih
    obtain ⟨hw',ho',hz',hc'⟩ := scan_static n
    simp [build,WF,hasOut,sizeIR,cost,hw,ho,hz,hc,hw',ho',hz',hc',Nat.mul_succ]
    constructor
    · omega
    · intro t; omega

theorem build_bounds (n : Nat) (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) :
    BoundsOk (extractorInput c p log).toArray (extractorInput c p log).length (build n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [build,BoundsOk]
    exact ⟨ih,scan_bounds c p log _ (inv_sem _ (build_static n).1 hs) hp ht n⟩

theorem build_sem (c : Digest) (p : Proof) (log : Log) (hd : W.InDomW c p log)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5)
    (n : Nat) (hn : n ≤ 3) :
    (rd (semXIR (extractorInput c p log).toArray (build n) s).M (slot l g+m)).toNat =
      if l < n then log.foldl (update l g m) (rd s.M (slot l g+m)).toNat
      else (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  have hp := hd.1
  unfold outCap at hp
  induction n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    let t := semXIR I (build n) s
    have ht : Inv t.M := inv_sem I (build_static n).1 hs
    have ht' : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
    have prev := ih (by omega)
    rw [build,semXIR_seq]
    by_cases h : n = l
    · subst n
      rw [scan_sem c p log hd.2.1 hd.2.2 (by omega) t ht ht' hl hg hm,prev,
        ite_eq_right (by omega),ite_eq_left (by omega)]
    · have high := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
      have far : slot l g+m < base n ∨ base (n+1) ≤ slot l g+m := by
        have hg' := lt_of_lt_of_le hg (groups_le _)
        unfold slot base; omega
      rw [scan_frame I t ht ht' (l := n) (by omega) (by omega) far,prev]
      simp only [show l < n+1 ↔ l < n by omega]

/-- Three level scans and their shared tables fit the actual prefix budget.
The rest of the decoder is still required to populate the witness slots. -/
theorem build_budget : sizeIR (build 3) = 568 ∧
    ∀ t, cost (build 3) t = 97 + (t/5)*453 ∧ cost (build 3) t ≤ 97 + 91*t := by
  obtain ⟨_,_,hz,hc⟩ := build_static 3
  exact ⟨hz,fun t => by rw [hc]; omega⟩

theorem build_point (c : Digest) (p : Proof) (log : Log) (hd : W.InDomW c p log)
    (hn : (log.map Prod.fst).Nodup) {l j : Nat} (hl : l < 3) (hj : j/4 < groups l) :
    point (preOutput (build 3) (extractorInput c p log)).M l j =
      (lookup log l (j/4)).map (fun e => Wire.le (Wire.bytes e.2) (8*(j%4)) 8) := by
  let x := extractorInput c p log
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have high := (slot_bounds hl (lt_of_lt_of_le hj (groups_le _))).1
  have hw (m : Nat) (hm : m < 5) : (rd (preOutput (build 3) x).M (slot l (j/4)+m)).toNat =
      match lookup log l (j/4) with
      | none => 0
      | some e => if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8 := by
    have he := build_sem c p log hd (initial x) hi hz hl hj hm 3 le_rfl
    rw [ite_eq_left hl,h0 _ (by omega),fold_lookup _ _ _ _ hn] at he
    exact he
  unfold point
  rw [hw 4 (by decide),hw (j%4) (by omega)]
  cases lookup log l (j/4) <;> simp [show j%4 ≠ 4 by omega]

theorem build_domain (c : Digest) (p : Proof) (log : Log) (hd : W.InDomW c p log)
    (hn : (log.map Prod.fst).Nodup) {l : Nat} (hl : l < 3)
    (rs : Wire.Rows) (done : Wire.Opened → OProg Bool)
    (js : List Nat) (hj : ∀ j ∈ js, j/4 < groups l) (out : Wire.Opened) :
    fromTable (preOutput (build 3) (extractorInput c p log)).M l rs
      (fun z => (done z).runLog log) js out =
    (Wire.domain l rs done js out).runLog log := by
  induction js generalizing out with
  | nil => rfl
  | cons j js ih =>
    rw [fromTable,Wire.domain]
    cases he : rs.lookup j with
    | none => rfl
    | some row =>
      have h := build_point c p log hd hn hl (hj j (by simp))
      have tail := ih (fun i hi => hj i (List.mem_cons_of_mem j hi))
      simp only [h,lookup,request,tag,OProg.runLog,Option.bind_map,Function.comp_def,tail]
      rfl

/-- Prefix the remaining recovery work with the three concrete scans. -/
def recovery (solve : XIR) := XIR.seq (build 3) solve

structure SolverOk (solve : XIR) : Prop where
  wf : WF solve
  silent : hasOut solve = false
  bounds : ∀ c (p : Proof) (log : Log) (s : St), W.InDomW c p log →
    Inv s.M → XB.mem6B + mpwX * (extractorInput c p log).length ≤ s.M.size →
    BoundsOk (extractorInput c p log).toArray (extractorInput c p log).length solve
      (semXIR (extractorInput c p log).toArray (build 3) s)
  cost_le : ∀ t, cost solve t + 27000299 ≤ 2^48 - 2^36 + 7909*t
  size_le : sizeIR solve ≤ 588294

theorem recovery_ok {solve : XIR} (h : SolverOk solve) : RecoveryOk (recovery solve) where
  wf := ⟨(build_static 3).1,h.wf⟩
  silent := by rw [recovery,hasOut,(build_static 3).2.1,h.silent]; rfl
  bounds c p log s hp hq ht hs hz := by
    rw [recovery,BoundsOk]
    exact ⟨build_bounds 3 c p log s hs (by unfold outCap at hp; omega) ht,
      h.bounds c p log s ⟨hp,hq,ht⟩ hs hz⟩
  cost_le t := by
    rw [recovery,cost]
    have := (build_budget.2 t).2
    have := h.cost_le t
    omega
  size_le := by
    rw [recovery,sizeIR_seq,build_budget.1]
    have := h.size_le
    omega

end Lvm6.Balanced.DomainLog

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Cert (DD)
open Lvm6.Balanced.DomainLog (SolverOk recovery recovery_ok restrict_logs)
set_option autoImplicit false
set_option maxHeartbeats 180000

/-- Only logs reachable under lazy sampling contribute. In particular,
a repeated domain request cannot overwrite a different earlier answer. -/
def SolverBound (solve : XIR) : Prop :=
  ∀ (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat),
    (∀ H, (A.queries H).length ≤ Q) → Q + probe.qV ≤ logCap →
    prob (fun x L => (L.map Prod.fst).Nodup ∧ Failure (recovery solve) vk x.1 x.2 L)
      (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
        (Q + probe.qV) * probe.ε

theorem certificate_of_solver (solve : XIR) (ok : SolverOk solve) (bound : SolverBound solve) :
    CertificateR XB.declared6B (candidate (extractWith (decoder (recovery solve)))
      (extXU2C DD (decoder (recovery solve)))) := by
  apply certificate_of_replay _ (recovery_ok ok)
  intro vk A Q ha hq
  rw [restrict_logs _ _ [] (by simp)]
  exact bound vk A Q ha hq

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Solver
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section

/-- Two polynomial pairs suffice to interpolate a single received lane.
The shift d accounts for the desired quotient degree. -/
structure Row (F : Type*) [Field F] where
  num : F[X]
  den : F[X]
  w : Nat

variable {F : Type*} [Field F]

def Bounded (d : Nat) (u : Row F) : Prop :=
  u.num.natDegree ≤ u.w ∧ (u.den ≠ 0 → d + u.den.natDegree ≤ u.w)

def residual (u : Row F) (x y : F) := u.num.eval x - u.den.eval x * y
def det (u v : Row F) := u.num * v.den - u.den * v.num

def shift (x : F) (u : Row F) : Row F :=
  ⟨(X-C x)*u.num,(X-C x)*u.den,u.w+1⟩

def combine (a b : F) (u v : Row F) : Row F :=
  ⟨C a*v.num - C b*u.num,C a*v.den - C b*u.den,v.w⟩

theorem shift_bound {d : Nat} {u : Row F} (h : Bounded d u) (x : F) :
    Bounded d (shift x u) := by
  obtain ⟨hn,he⟩ := h
  have small : ∀ p : F[X], ((X-C x)*p).natDegree ≤ 1 + p.natDegree := fun p =>
    natDegree_mul_le.trans (by rw [natDegree_X_sub_C])
  refine ⟨(small _).trans (by dsimp [shift]; omega),?_⟩
  simp only [shift]
  intro nz
  have := he (right_ne_zero_of_mul nz)
  have := small u.den
  omega

theorem combine_bound {d : Nat} {u v : Row F} (hu : Bounded d u) (hv : Bounded d v)
    (hw : u.w ≤ v.w) (a b : F) : Bounded d (combine a b u v) := by
  have lin (p q : F[X]) :
      (C a*p-C b*q).natDegree ≤ max p.natDegree q.natDegree :=
    (natDegree_sub_le _ _).trans (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))
  refine ⟨(lin _ _).trans (max_le hv.1 (hu.1.trans hw)),?_⟩
  simp only [combine]
  intro hn
  by_cases hv0 : v.den = 0
  · have hu0 : u.den ≠ 0 := by intro e; simp [hv0,e] at hn
    have hh := hu.2 hu0
    have h := lin v.den u.den
    rw [hv0,natDegree_zero,max_eq_right (Nat.zero_le _)] at h
    rw [hv0]; omega
  · by_cases hu0 : u.den = 0
    · have h := lin v.den u.den
      rw [hu0,natDegree_zero,max_eq_left (Nat.zero_le _)] at h
      rw [hu0]
      exact (Nat.add_le_add_left h _).trans (hv.2 hv0)
    · have h := lin v.den u.den
      have := hu.2 hu0
      have := hv.2 hv0
      omega

theorem shift_eval (u : Row F) (x z t : F) :
    residual (shift x u) z t = (z-x) * residual u z t := by
  simp [residual,shift]; ring

theorem combine_eval (u v : Row F) (a b z t : F) :
    residual (combine a b u v) z t = a * residual v z t - b * residual u z t := by
  simp [residual,combine]; ring

theorem shift_det (u v : Row F) (x : F) :
    det (shift x u) v = (X-C x)*det u v := by
  simp only [shift,det]; ring

theorem combine_det (u v : Row F) (a b : F) :
    det u (combine a b u v) = C a * det u v := by
  simp only [combine,det]; ring

abbrev Pair (K : Type*) [Field K] := Row K × Row K
def initialPair (d : Nat) : Pair F := (⟨1,0,0⟩,⟨0,1,d⟩)

/-- Each step raises at most one weight. When both discrepancies are
nonzero the pivot is the lower-weight row. No inversion is needed. -/
def step [DecidableEq F] (u v : Row F) (x y : F) : Pair F :=
  let a := residual u x y
  let b := residual v x y
  if a = 0 then
    if b = 0 then (u,v) else (shift x v,u)
  else if b = 0 then (shift x u,v)
  else if u.w ≤ v.w then (shift x u,combine a b u v)
  else (shift x v,combine b a v u)

structure Valid (d k : Nat) (p : Pair F) : Prop where
  left : Bounded d p.1
  right : Bounded d p.2
  weight : p.1.w + p.2.w ≤ d + k
  independent : det p.1 p.2 ≠ 0

def Holds (p : Pair F) (x y : F) : Prop :=
  residual p.1 x y = 0 ∧ residual p.2 x y = 0

theorem init_valid (d : Nat) : Valid d 0 (initialPair d : Pair F) := by
  constructor <;> simp [initialPair,Bounded,det]

theorem det_swap {u v : Row F} (h : det u v ≠ 0) : det v u ≠ 0 := by
  rw [show det v u = -det u v by unfold det; ring]
  exact neg_ne_zero.mpr h

variable [DecidableEq F]

theorem valid_step {u v : Row F} {d k : Nat} (h : Valid d k (u,v)) (x y : F) :
    Valid d (k+1) (step u v x y) := by
  obtain ⟨hl,hr,hw,hi⟩ := h
  dsimp only at hl hr hw hi
  have hn := X_sub_C_ne_zero x
  have hs := det_swap hi
  unfold step
  dsimp only
  split
  · split
    · exact ⟨hl,hr,by dsimp only; omega,hi⟩
    · refine ⟨shift_bound hr x,hl,by simp only [shift]; omega,?_⟩
      rw [shift_det]; exact mul_ne_zero hn hs
  · rename_i ha
    split
    · refine ⟨shift_bound hl x,hr,by simp only [shift]; omega,?_⟩
      rw [shift_det]; exact mul_ne_zero hn hi
    · rename_i hb
      split
      · rename_i huv
        refine ⟨shift_bound hl x,combine_bound hl hr huv _ _,by simp only [shift,combine]; omega,?_⟩
        rw [shift_det,combine_det]
        exact mul_ne_zero hn (mul_ne_zero (C_ne_zero.mpr ha) hi)
      · rename_i hvu
        refine ⟨shift_bound hr x,combine_bound hr hl (by omega) _ _,by simp only [shift,combine]; omega,?_⟩
        rw [shift_det,combine_det]
        exact mul_ne_zero hn (mul_ne_zero (C_ne_zero.mpr hb) hs)

theorem step_new (u v : Row F) (x y : F) : Holds (step u v x y) x y := by
  simp only [step,Holds]
  split_ifs <;> simp_all [shift_eval,combine_eval,mul_comm]

theorem step_old (u v : Row F) (x y z t : F) (h : Holds (u,v) z t) :
    Holds (step u v x y) z t := by
  obtain ⟨hu,hv⟩ := h
  simp only [step,Holds]
  split_ifs <;> simp [shift_eval,combine_eval,hu,hv]

variable {n : Nat} (dom : Fin n ↪ F) (q : Fin n → F)

def run (d : Nat) (xs : List (Fin n)) : Pair F :=
  xs.foldl (fun p i => step p.1 p.2 (dom i) (q i)) (initialPair d)

theorem run_spec (d : Nat) (xs : List (Fin n)) :
    Valid d xs.length (run dom q d xs) ∧ ∀ i ∈ xs, Holds (run dom q d xs) (dom i) (q i) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨init_valid d,by simp⟩
  | append_singleton ys j ih =>
    rw [show run dom q d (ys ++ [j]) = step (run dom q d ys).1 (run dom q d ys).2 (dom j) (q j)
          by simp [run,List.foldl_append],List.length_append,List.length_singleton]
    refine ⟨valid_step ih.1 _ _,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact step_old _ _ _ _ _ _ (ih.2 i h)
    · rw [List.mem_singleton.mp h]
      exact step_new _ _ _ _

def pick (p : Pair F) := if p.1.w ≤ p.2.w then p.1 else p.2

omit [DecidableEq F] in
theorem pick_spec {d k r : Nat} {p : Pair F} (h : Valid d k p) (hk : k ≤ d+2*r+1) :
    Bounded d (pick p) ∧ (pick p).w ≤ d+r ∧
    ((pick p).den = 0 → (pick p).num ≠ 0) ∧
    ∀ x y, Holds p x y → residual (pick p) x y = 0 := by
  obtain ⟨hl,hr,hw,hi⟩ := h
  unfold pick
  split
  · exact ⟨hl,by omega,fun he hn => hi (by simp [det,he,hn]),fun _ _ h => h.1⟩
  · exact ⟨hr,by omega,fun he hn => hi (by simp [det,he,hn]),fun _ _ h => h.2⟩

/-- At the frozen sample count the lighter row cannot have denominator
zero. Otherwise its numerator has more distinct roots than its degree. -/
theorem solves {d r : Nat} (xs : List (Fin n)) (hd : xs.Nodup) (hc : xs.length = d+2*r+1) :
    let u := pick (run dom q d xs)
    Locate.Fits dom xs.toFinset (fun _ : Unit => q) r d u.den (fun _ => u.num) := by
  let u := pick (run dom q d xs)
  obtain ⟨h,hh⟩ := run_spec dom q d xs
  obtain ⟨hb,hw,hn,hr⟩ := pick_spec (r := r) h hc.le
  have eqn (i : Fin n) (hi : i ∈ xs.toFinset) :
      u.num.eval (dom i) = u.den.eval (dom i) * q i :=
    sub_eq_zero.mp (hr _ _ (hh i (List.mem_toFinset.mp hi)))
  have small : u.num.natDegree ≤ d+r := hb.1.trans hw
  have nz : u.den ≠ 0 := by
    intro he
    have hh := card_filter_eval_eq_zero_le dom (hn he) xs.toFinset (fun i hi => by
      change u.num.eval (dom i) = 0
      rw [eqn i hi,he,eval_zero,zero_mul])
    rw [List.toFinset_card_of_nodup hd,hc] at hh
    change d+2*r+1 ≤ u.num.natDegree at hh
    omega
  exact ⟨nz,Nat.le_of_add_le_add_left ((hb.2 nz).trans hw),fun _ => small,
    fun i hi _ => eqn i hi⟩

def decode (d : Nat) (xs : List (Fin n)) : F[X] :=
  let u := pick (run dom q d xs)
  u.num / u.den

variable {ι : Type*} [Fintype ι] {d r : Nat} {T : ι → F[X]} {Q : ι → Fin n → F}

/-- Each lane can use a separate locator. The bad positions can differ
between lanes, and the algorithm never needs to know which they are. -/
theorem decode_lane (xs : List (Fin n)) (hd : xs.Nodup) (hc : xs.length = d+2*r+1)
    (ht : DegLE d T) (miss : (xs.toFinset \ agree dom T Q).card ≤ r) (i : ι) :
    decode dom (Q i) d xs = T i := by
  have many : d+2*r < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup hd,hc]; omega
  exact (Locate.selected dom (fun _ : Unit => i) ht miss many).2 _ _
    (solves dom (Q i) xs hd hc) ()

theorem decode_folded {l j m : Nat} {base : Wd F n l} {B : Tup F l → Prop}
    {current : Wd F n m} {P : Tup F m → Prop}
    (lift : Locate.Lift dom base d B current P j) (U : Tup F m)
    (hd : DegLE d U) (good : ¬ P U) (xs : List (Fin n)) (unique : xs.Nodup)
    (hc : xs.length = d+2*j+1) (sub : xs.toFinset ⊆ agree dom U current) :
    ∃ T : Tup F l, DegLE d T ∧ ¬ B T ∧
      ∀ i, decode dom (base i) d xs = T i := by
  obtain ⟨T,ht,miss,hb⟩ := lift U xs.toFinset 0 hd
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  rw [zero_add] at miss
  exact ⟨T,ht,hb,decode_lane dom xs unique hc ht miss⟩

section Components
variable {E : Type*} [Field E] (embed : F →+* E) (proj : E →+ F)

/-- Coordinates in a fixed base-field basis commute with evaluation at
embedded base points. The coordinate projection need only be linear. -/
def component (p : E[X]) : F[X] :=
  ∑ i ∈ Finset.range (p.natDegree+1), C (proj (p.coeff i)) * X^i

omit [DecidableEq F] in
theorem component_coeff (p : E[X]) (k : Nat) :
    (component proj p).coeff k = proj (p.coeff k) := by
  rw [component,finsetSum_coeff]
  by_cases hk : k < p.natDegree+1
  · simp [hk]
  · have h : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hk,h]

omit [DecidableEq F] in
theorem component_deg (p : E[X]) : (component proj p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [component_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

omit [DecidableEq F] in
theorem component_eval (linear : ∀ a b, proj (a * embed b) = proj a * b)
    (p : E[X]) (x : F) : (component proj p).eval x = proj (p.eval (embed x)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (component_deg proj p)),eval_eq_sum_range,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [component_coeff,← map_pow,linear]

/-- Recover a base-field component directly from its wire limb, even when
the reverse-fold agreement statement is over the extension field. -/
theorem decode_component (linear : ∀ a b, proj (a * embed b) = proj a * b)
    (xs : List (Fin n)) (hd : xs.Nodup) (hc : xs.length = d+2*r+1)
    (ext : Fin n ↪ E) (hdom : ∀ i, ext i = embed (dom i))
    {P : ι → E[X]} {W : ι → Fin n → E} (ht : DegLE d P)
    (miss : (xs.toFinset \ agree ext P W).card ≤ r) (i : ι) :
    decode dom (fun x => proj (W i x)) d xs = component proj (P i) := by
  classical
  apply decode_lane dom (T := component proj ∘ P) (Q := fun a j => proj (W a j))
    xs hd hc (fun a => (component_deg proj (P a)).trans (ht a)) _ i
  refine le_trans (card_le_card ?_) miss
  intro x hx
  obtain ⟨hs,hx⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hs, fun h => hx ?_⟩
  apply (mem_agree _ _ _ _).mpr
  intro a
  change (component proj (P a)).eval (dom x) = proj (W a x)
  rw [component_eval embed proj linear,← hdom,(mem_agree _ _ _ _).mp h a]

end Components
end
end Lvm6.Balanced.Solver

namespace Lvm6.Balanced.Select
open Finset
set_option autoImplicit false
variable {n : ℕ} {S : Type} [DecidableEq S] (w : Fin n → S)

/-- Scan only matching rows. Keep the first occurrence of each coordinate.
The accumulator is in reverse encounter order. -/
def scan (acc : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => acc
  | i :: xs => scan (if w i ∈ acc.map w then acc else i :: acc) xs

theorem scan_spec (xs acc : List (Fin n)) (ha : (acc.map w).Nodup) :
    ((scan w acc xs).map w).Nodup ∧
    (∀ i ∈ scan w acc xs, i ∈ acc ∨ i ∈ xs) ∧
    (∀ i, i ∈ acc ∨ i ∈ xs → w i ∈ (scan w acc xs).map w) := by
  induction xs generalizing acc with
  | nil => simp [scan,ha]; exact fun i hi => ⟨i,hi,rfl⟩
  | cons i xs ih =>
    rw [scan]
    split
    next h =>
      obtain ⟨hd,hsub,hall⟩ := ih acc ha
      refine ⟨hd,fun j hj => ?_,fun j hj => ?_⟩
      · specialize hsub j hj
        simp only [List.mem_cons]
        tauto
      · simp only [List.mem_cons] at hj
        rcases hj with hj|rfl|hj
        · exact hall _ (.inl hj)
        · obtain ⟨k,hk,eq⟩ := List.mem_map.mp h
          rw [← eq]
          exact hall _ (.inl hk)
        · exact hall _ (.inr hj)
    next h =>
      obtain ⟨hd,hsub,hall⟩ := ih (i :: acc) (by simp [h,ha])
      refine ⟨hd,fun j hj => ?_,fun j hj => hall j ?_⟩
      · specialize hsub j hj
        simp only [List.mem_cons] at *
        tauto
      · simp only [List.mem_cons] at *
        tauto

def pick (ok : Fin n → Bool) (xs : List (Fin n)) (k : ℕ) :=
  (scan w [] (xs.filter ok)).reverse.take k

theorem pick_spec (ok : Fin n → Bool) (xs : List (Fin n)) (k : ℕ)
    (enough : k ≤ ((xs.filter ok).toFinset.image w).card) :
    ((pick w ok xs k).map w).Nodup ∧ (pick w ok xs k).length = k ∧
      ∀ i ∈ pick w ok xs k, i ∈ xs ∧ ok i = true := by
  obtain ⟨hd,hsub,hall⟩ := scan_spec w (xs.filter ok) [] (by simp)
  have hc := Finset.card_le_card (show (xs.filter ok).toFinset.image w ⊆
      ((scan w [] (xs.filter ok)).map w).toFinset by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hall i (.inr (List.mem_toFinset.mp hi))))
  rw [List.toFinset_card_of_nodup hd,List.length_map] at hc
  unfold pick
  refine ⟨?_,?_,fun i hi => ?_⟩
  · rw [List.map_take,List.map_reverse]
    exact (List.nodup_reverse.mpr hd).take
  · rw [List.length_take,List.length_reverse,min_eq_left (enough.trans hc)]
  · exact List.mem_filter.mp ((hsub i (List.mem_reverse.mp
      (List.mem_of_mem_take hi))).resolve_left (by simp))

theorem enough_visible (ok : Fin n → Bool) (xs : List (Fin n)) (k b : ℕ)
    (h : ¬ Repeats 16 w) (A : Finset (Fin n))
    (miss : (A \ (xs.filter ok).toFinset).card ≤ b) (size : k + 15 + b ≤ A.card) :
    k ≤ ((xs.filter ok).toFinset.image w).card := by
  let V := (xs.filter ok).toFinset
  have ha := agreement_allowance w h V
  have hi : Set.InjOn w ↑(V \ redundant w) := fun _ hx _ hy =>
    representative_inj w (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
  have hc := Finset.card_le_card (Finset.image_mono
    (show V \ redundant w ⊆ V from Finset.sdiff_subset) (f := w))
  rw [Finset.card_image_of_injOn hi] at hc
  have hl := Finset.card_le_card (show A ⊆ (A \ V) ∪ V by
    intro i hi
    by_cases hv : i ∈ V
    · exact Finset.mem_union_right _ hv
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hv⟩))
  have hu := hl.trans (Finset.card_union_le _ _)
  change (A \ V).card ≤ b at miss
  change k ≤ (V.image w).card
  omega

/-- Reindex by selected positions so the decoder gets an embedding even
when some physical positions have identical domain values. -/
def points (xs : List (Fin n)) (h : (xs.map w).Nodup) : Fin xs.length ↪ S where
  toFun i := w (xs.get i)
  inj' := by
    intro i j he
    have eq := List.nodup_iff_injective_get.mp h
      (a₁ := ⟨i.val,by simp⟩) (a₂ := ⟨j.val,by simp⟩) (by simpa using he)
    exact Fin.ext (congrArg (@Fin.val (xs.map w).length) eq)

open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} [Fintype ι]

theorem decode_selected (x : Fin n → F) (xs : List (Fin n)) (ok : Fin n → Bool)
    (d r : ℕ) (Q : ι → Fin n → F) (T : ι → Polynomial F) (ht : DegLE d T)
    (enough : d+2*r+1 ≤ ((xs.filter ok).toFinset.image x).card) :
    let ys := pick x ok xs (d+2*r+1)
    let dom := points x ys (pick_spec x ok xs _ enough).1
    let received := fun i j => Q i (ys.get j)
    (univ \ agree dom T received).card ≤ r →
    ∀ i, Solver.decode dom (received i) d (List.finRange ys.length) = T i := by
  intro ys dom received miss
  apply Solver.decode_lane dom _ (List.nodup_finRange _) _ ht
  · simpa using miss
  · simpa using (pick_spec x ok xs _ enough).2.1
end Lvm6.Balanced.Select

namespace Lvm6.Balanced.Merkle
open RecursionFast Lvm.X Wire
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {L : Log}

theorem reverse_hit (unique : (L.map Prod.snd).Nodup) {q : ByteArray} {d : Digest}
    (mem : (q,d) ∈ L) : xFindA L d = some (q,d) := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rw [xFindA,List.find?_cons]
    rcases List.mem_cons.mp mem with eq|tail
    · subst a; simp
    · have h : a.2 ≠ d := fun e => unique.1 (List.mem_map.mpr ⟨(q,d),tail,e.symm⟩)
      simpa [h,xFindA] using ih unique.2 tail

theorem query_hit {q : ByteArray} {k : Digest → OProg Bool}
    (h : (OProg.query q k).runLog L = some true) :
    ∃ d, (q,d) ∈ L ∧ (k d).runLog L = some true := by
  rw [OProg.runLog,Option.bind_eq_some_iff] at h
  obtain ⟨⟨a,d⟩,he,hk⟩ := h
  have eq : a = q := by simpa using (List.find?_some he)
  subst a
  exact ⟨d,List.mem_of_find?_eq_some he,hk⟩

theorem first (d : Digest) (b : ByteArray) : xWin (bytes d ++ b) 0 = d := by
  apply Vector.ext
  intro i hi
  simp only [xWin,xDg,xQb,ByteArray.data_append,Array.toList_append,List.drop_zero,
    Vector.getElem_ofFn,bytes]
  rw [List.getD_append _ _ _ _ (by simpa using hi),List.getD_eq_getElem _ _ (by simpa using hi)]
  rfl

theorem second (d : Digest) (b : ByteArray) (hb : b.size = 32) :
    xWin (b ++ bytes d) 32 = d := by
  have he : b.data.toList.length = 32 := by simpa using hb
  apply Vector.ext
  intro i hi
  simp only [xWin,xDg,xQb,ByteArray.data_append,Array.toList_append,Vector.getElem_ofFn,bytes]
  rw [List.drop_append_of_le_length (le_of_eq he.symm),List.drop_eq_nil_of_le (le_of_eq he),
    List.nil_append,List.getD_eq_getElem _ _ (by simpa using hi)]
  rfl

def Covered (L : Log) (p t : Nat) (a : Option Digest) (ns : Nodes) :=
  ∀ d, (p / 2^t,d) ∈ ns → xDescend L t d p = a

theorem down (unique : (L.map Prod.snd).Nodup) {p t j : Nat} {d v : Digest}
    {b : ByteArray} (hb : b.size = 32)
    (mem : (if j%2 == 0 then bytes d ++ b else b ++ bytes d,v) ∈ L)
    (hj : p / 2^t = j) :
    xDescend L (t+1) v p = xDescend L t d p := by
  rw [xDescend,reverse_hit unique mem,Option.bind_some,hj]
  have hs : (bytes d).size = 32 := d.size_toArray
  by_cases h : j%2 = 0
  · simp [h,ByteArray.size_append,hs,hb,first]
  · simp [h,ByteArray.size_append,hs,hb,second d b hb]

theorem parents_hit (unique : (L.map Prod.snd).Nodup) (b : ByteArray)
    (done : Nat → Nodes → OProg Bool) (n : Nat) (ns : Nodes) (off : Nat) (out : Nodes)
    (h : (parents b done n ns off out).runLog L = some true) :
    ∃ o os, (done o os).runLog L = some true ∧
      ∀ p t a, Covered L p (t+1) a os → Covered L p (t+1) a out ∧ Covered L p t a ns := by
  induction n generalizing ns off out with
  | zero =>
    cases ns with
    | nil => exact ⟨off,out.reverse,h,fun p t a hc => ⟨by simpa [Covered] using hc,by simp [Covered]⟩⟩
    | cons => simp [parents,OProg.runLog] at h
  | succ n ih =>
    cases ns with
    | nil => exact ⟨off,out.reverse,h,fun p t a hc => ⟨by simpa [Covered] using hc,by simp [Covered]⟩⟩
    | cons e more =>
      obtain ⟨j,d⟩ := e
      rw [parents] at h
      by_cases paired : (j%2 == 0 && more.head?.map Prod.fst == some (j+1)) = true
      · obtain ⟨he,hhead⟩ := Bool.and_eq_true_iff.mp paired
        have even := eq_of_beq he
        cases more with
        | nil => simp at hhead
        | cons f tail =>
          obtain ⟨k,u⟩ := f
          have hk : k = j+1 := by simpa using hhead
          subst k
          simp only [even,beq_self_eq_true,List.head?_cons,Option.map_some,Bool.and_self,
            ↓reduceIte,Option.getD_some,List.drop_succ_cons,List.drop_zero] at h
          split at h
          next =>
            obtain ⟨v,hv,hr⟩ := query_hit h
            obtain ⟨o,os,hd,hc⟩ := ih _ _ _ hr
            refine ⟨o,os,hd,fun p t a ha => ?_⟩
            obtain ⟨ho,ht⟩ := hc p t a ha
            refine ⟨fun z hz => ho z (List.mem_cons_of_mem _ hz),fun z hz => ?_⟩
            simp only [List.mem_cons,Prod.mk.injEq] at hz
            rcases hz with ⟨hj,rfl⟩|⟨hj,rfl⟩|hz
            · rw [← down unique (b := bytes u) u.size_toArray (by simpa [even] using hv) hj]
              apply ho
              rw [pow_succ,← Nat.div_div_eq_div_mul,hj]
              exact List.mem_cons_self
            · have odd : (j+1)%2 ≠ 0 := by omega
              rw [← down unique (b := bytes d) d.size_toArray (by simpa [odd] using hv) hj]
              apply ho
              rw [pow_succ,← Nat.div_div_eq_div_mul,hj,show (j+1)/2=j/2 by omega]
              exact List.mem_cons_self
            · exact ht z hz
          next => simp [OProg.runLog] at h
      · simp only [paired,Bool.false_eq_true,↓reduceIte] at h
        split at h
        next bound =>
          obtain ⟨v,hv,hr⟩ := query_hit h
          obtain ⟨o,os,hd,hc⟩ := ih _ _ _ hr
          refine ⟨o,os,hd,fun p t a ha => ?_⟩
          obtain ⟨ho,ht⟩ := hc p t a ha
          refine ⟨fun z hz => ho z (List.mem_cons_of_mem _ hz),fun z hz => ?_⟩
          simp only [List.mem_cons,Prod.mk.injEq] at hz
          rcases hz with ⟨hj,rfl⟩|hz
          · have hs : (b.extract off (off+32)).size = 32 := by rw [ByteArray.size_extract]; omega
            rw [← down unique hs hv hj]
            apply ho
            rw [pow_succ,← Nat.div_div_eq_div_mul,hj]
            exact List.mem_cons_self
          · exact ht z hz
        next => simp [OProg.runLog] at h

theorem path_hit (unique : (L.map Prod.snd).Nodup) (b : ByteArray) (root : Digest)
    (done : Nat → OProg Bool) (n off : Nat) (ns : Nodes)
    (h : (path b root done n off ns).runLog L = some true) :
    ∃ o, (done o).runLog L = some true ∧
      ∀ p t, Covered L p t (xDescend L (t+n) root p) ns := by
  induction n generalizing off ns with
  | zero =>
    rw [path] at h
    split at h
    next he =>
      have eq := eq_of_beq he
      subst ns
      refine ⟨off,h,fun p t d hd => ?_⟩
      simp only [List.mem_singleton,Prod.mk.injEq] at hd
      rw [hd.2,Nat.add_zero]
    next => simp [OProg.runLog] at h
  | succ n ih =>
    rw [path] at h
    obtain ⟨j,os,hr,hc⟩ := parents_hit unique _ _ _ _ _ _ h
    obtain ⟨o,hd,hp⟩ := ih _ _ hr
    refine ⟨o,hd,fun p t => ?_⟩
    rw [show t+n.succ = t+1+n by omega]
    exact (hc p t _ (hp p (t+1))).2

def linked (L : Log) (i w : Nat) (ns : Nodes) (rs : Rows) :=
  ∀ j row, (j,row) ∈ rs → row.size = w ∧
    ∃ d, (j,d) ∈ ns ∧ ((ByteArray.empty.push i.toUInt8) ++ row,d) ∈ L

theorem leaves_hit (b : ByteArray) (i w : Nat) (done : Nat → Nodes → Rows → OProg Bool)
    (ps : List Nat) (off : Nat) (ns : Nodes) (rs : Rows) (hl : linked L i w ns rs)
    (h : (leaves b i w done ps off ns rs).runLog L = some true) :
    ∃ o os rows, (done o os rows).runLog L = some true ∧ linked L i w os rows := by
  induction ps generalizing off ns rs with
  | nil => exact ⟨off,ns.reverse,rs.reverse,h,by simpa [linked] using hl⟩
  | cons j ps ih =>
    rw [leaves] at h
    split at h
    next bound =>
      obtain ⟨d,mem,hr⟩ := query_hit h
      refine ih _ _ _ ?_ hr
      intro k row hk
      simp only [List.mem_cons,Prod.mk.injEq] at hk
      rcases hk with ⟨rfl,rfl⟩|hk
      · exact ⟨by rw [ByteArray.size_extract]; omega,d,List.mem_cons_self,mem⟩
      · obtain ⟨hw,v,hv,hq⟩ := hl k row hk
        exact ⟨hw,v,List.mem_cons_of_mem _ hv,hq⟩
    next => simp [OProg.runLog] at h

theorem opened_leaf (unique : (L.map Prod.snd).Nodup) {i w n j : Nat} {row : ByteArray}
    {ns : Nodes} {rs : Rows} {root : Digest} (hl : linked L i w ns rs)
    (hc : Covered L j 0 (xDescend L n root j) ns)
    (hr : rs.lookup j = some row) (hj : j < 2^n) :
    row.size = w ∧ xLeafBytesG n 0 L [root] j =
      some (xQb ((ByteArray.empty.push i.toUInt8) ++ row)) := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hr
  obtain ⟨hw,d,hd,mem⟩ := hl j row (by simp [eq])
  have he := hc d (by simpa using hd)
  rw [xDescend] at he
  refine ⟨hw,?_⟩
  simp [xLeafBytesG,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,← he,reverse_hit unique mem]

open Lvm Lvm.T Lvm6.CompactB Lvm6.X DomainLog

/-- Each opening is paired with its actual sampled index, including repeated
indices. The coordinate comes from the machine table and the row includes
the level byte in the authenticated preimage. -/
def Sample (M : Mem) (L : Log) (root : Digest) (i n w j : Nat) (r : Nat × ByteArray) :=
  j < 2^n ∧ point M i j = some r.1 ∧ r.2.size = w ∧
  xLeafBytesG n 0 L [root] j = some (xQb ((ByteArray.empty.push i.toUInt8) ++ r.2))

theorem sample_rows (M : Mem) (i : Nat) (rs : Rows) (done : Opened → Option Bool)
    (js : List Nat) (out : Opened) (P : Nat → Nat × ByteArray → Prop)
    (ok : ∀ j ∈ js, ∀ x row, point M i j = some x → rs.lookup j = some row → P j (x,row))
    (h : fromTable M i rs done js out = some true) :
    ∃ ys, done (out.reverse ++ ys) = some true ∧ List.Forall₂ P js ys := by
  induction js generalizing out with
  | nil => exact ⟨[],by simpa [fromTable] using h,.nil⟩
  | cons j js ih =>
    rw [fromTable] at h
    cases he : rs.lookup j with
    | none => simp [he] at h
    | some row =>
      simp only [he,Option.bind_eq_some_iff] at h
      obtain ⟨x,hx,hr⟩ := h
      obtain ⟨ys,hd,hy⟩ := ih _ (fun k hk => ok k (List.mem_cons_of_mem _ hk)) hr
      exact ⟨(x,row)::ys,by simpa using hd,.cons (ok j List.mem_cons_self x row hx he) hy⟩

theorem level_hit (c : Digest) (b : Proof) (hd : W.InDomW c b L)
    (hn : (L.map Prod.fst).Nodup) (unique : (L.map Prod.snd).Nodup)
    (a : Answers) (i k n m w off : Nat) (root : Digest) (done : Nat → Opened → OProg Bool)
    (hi : i < 3) (hg : 2^n ≤ 4 * groups i)
    (h : (Wire.level b a i k n m w off root done).runLog L = some true) :
    ∃ o ys, (done o ys).runLog L = some true ∧
      List.Forall₂ (Sample (preOutput (build 3) (extractorInput c b L)).M L root i n w)
        (positions a k n m) ys := by
  unfold Wire.level at h
  obtain ⟨u,ns,rs,hp,hl⟩ := leaves_hit _ _ _ _ _ _ _ _ (by simp [linked]) h
  obtain ⟨o,hr,hc⟩ := path_hit unique _ _ _ _ _ _ hp
  have hj (j : Nat) (hm : j ∈ positions a k n m) : j < 2^n := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
    exact Nat.mod_lt _ (by positivity)
  rw [← build_domain c b L hd hn hi rs (done o) (positions a k n m)
    (fun j hm => by have := hj j hm; omega) []] at hr
  refine ⟨o,sample_rows _ _ _ _ _ _ _ ?_ hr⟩
  intro j hm x row hx he
  have hc' : Covered L j 0 (xDescend L n root j) ns := by simpa using hc j 0
  exact ⟨hj j hm,hx,opened_leaf unique hl hc' he (hj j hm)⟩


/-- Rebuild the public answer vector directly from the log, independently
of the prover. Thresholds affect acceptance but are unnecessary here. -/
def replay (L : Log) (f : Front) : Nat → Nat → ByteArray → Answers → Option Answers
  | 0, _, _, a => some a
  | n+1,k,st,a =>
    (L.find? fun e => e.1 = st ++ (f.msgs[k]?.getD ByteArray.empty)).bind fun e =>
      replay L f n (k+1) (bytes e.2) (a.push e.2)

theorem chain_hit (f : Front) (done : Answers → OProg Bool) (n k : Nat) (st : ByteArray)
    (a : Answers) (h : (chain f done n k st a).runLog L = some true) :
    ∃ z, replay L f n k st a = some z ∧ z.size = a.size + n ∧ (done z).runLog L = some true := by
  induction n generalizing k st a with
  | zero => exact ⟨a,rfl,rfl,h⟩
  | succ n ih =>
    rw [chain,OProg.runLog,Option.bind_eq_some_iff] at h
    obtain ⟨e,he,hr⟩ := h
    split at hr
    · obtain ⟨z,hr,hz,hd⟩ := ih _ _ _ hr
      exact ⟨z,by rw [replay,he,Option.bind_some,hr],by rw [hz,Array.size_push]; omega,hd⟩
    · simp [OProg.runLog] at hr

theorem verify_samples (vk c : Digest) (b : Proof) (hd : W.InDomW c b L)
    (hn : (L.map Prod.fst).Nodup) (unique : (L.map Prod.snd).Nodup)
    (check : Decision) (h : (verify check vk c b).runLog L = some true) :
    let M := (preOutput (build 3) (extractorInput c b L)).M
    ∃ f a r s t, decode vk c b = some f ∧ replay L f 358 0 .empty #[] = some a ∧
      a.size = 358 ∧ check f a r s t = true ∧
      List.Forall₂ (Sample M L (digest (f.msgs[2]?.getD .empty) 16) 0 24 208)
        (positions a 282 24 18) r ∧
      List.Forall₂ (Sample M L (digest (f.msgs[252]?.getD .empty) 96) 1 23 256)
        (positions a 335 23 13) s ∧
      List.Forall₂ (Sample M L (digest (f.msgs[305]?.getD .empty) 64) 2 22 256)
        (positions a 356 22 10) t := by
  rw [verify] at h
  cases he : decode vk c b with
  | none => simp [he,OProg.runLog] at h
  | some f =>
    simp only [he] at h
    obtain ⟨a,ha,hsize,h0⟩ := chain_hit _ _ _ _ _ _ h
    obtain ⟨o,r,h1,hr⟩ := level_hit c b hd hn unique _ _ _ _ _ _ _ _ _ (by decide) (by decide) h0
    obtain ⟨u,s,h2,hs⟩ := level_hit c b hd hn unique _ _ _ _ _ _ _ _ _ (by decide) (by decide) h1
    obtain ⟨v,t,h3,ht⟩ := level_hit c b hd hn unique _ _ _ _ _ _ _ _ _ (by decide) (by decide) h2
    exact ⟨f,a,r,s,t,rfl,ha,hsize,(Bool.and_eq_true_iff.mp (Option.some.inj h3)).2,hr,hs,ht⟩

end Lvm6.Balanced.Merkle

namespace Lvm6.Balanced.Merkle
open RecursionFast Lvm.X Lvm.FS Wire
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {L : Log}

/-- All three root offsets are relative to the message after its 32-byte
chain state. Using all three at every length gives an upper bound. -/
def offsets (_ : Nat) : List Nat := [16,96,64]

theorem earlier_child (clean : ¬ FullBad L) {i : Nat} (hi : i < L.length)
    (hs : L[i].1.size = 64) {e : ByteArray × Digest} (he : e ∈ L)
    (hb : e.2 = xWin L[i].1 0 ∨ e.2 = xWin L[i].1 32) :
    ∃ j, ∃ hj : j < L.length, j < i ∧ L[j] = e := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨j,hj,?_,rfl⟩
  by_contra! h
  apply clean
  refine Or.inr (Or.inr ⟨i,j,h,hj,?_⟩)
  rcases hb with hb|hb
  · exact Or.inl ⟨by omega,by rw [hs]; decide,hb⟩
  · exact Or.inr ⟨hs,hb⟩

theorem earlier_root (clean : ¬ CapHit offsets L) {i : Nat} (hi : i < L.length)
    {o : Nat} (ho : o ∈ offsets 0) {e : ByteArray × Digest} (he : e ∈ L)
    (hs : e.1.size = 64) (hb : e.2 = xWin L[i].1 (32+o)) :
    ∃ j, ∃ hj : j < L.length, j < i ∧ L[j] = e := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨j,hj,?_,rfl⟩
  by_contra! h
  exact clean ⟨i,j,h,hj,hs,o,ho,hb⟩

def rowAt (L : Log) (n : Nat) (root : Digest) (p : Nat) :=
  (xDescend L n root p).bind fun d => (xFindA L d).map fun e => xQb e.1

theorem earlier_find (clean : ¬ FullBad L) {i j : Nat} (hj : j < L.length)
    (hji : j < i) (e : ByteArray × Digest) (he : L[j] = e) :
    xFindA (L.take i) e.2 = some e := by
  have hn : (L.map Prod.snd).Nodup := by
    by_contra bad
    exact clean (.inr (.inl bad))
  have hn' : ((L.take i).map Prod.snd).Nodup := by
    rw [List.map_take]
    exact hn.take
  apply reverse_hit hn'
  subst e
  exact List.mem_iff_getElem.mpr ⟨j,by simp; omega,by simp⟩

theorem earlier_row (clean : ¬ FullBad L) {i : Nat} (n p : Nat) (root : Digest)
    (prior : ∀ e ∈ L, e.2 = root → (0 < n → e.1.size = 64) →
      ∃ j, ∃ hj : j < L.length, j < i ∧ L[j] = e)
    {r : List UInt8} (h : rowAt L n root p = some r) :
    rowAt (L.take i) n root p = some r := by
  induction n generalizing root with
  | zero =>
    simp only [rowAt,xDescend,Option.bind_some,Option.map_eq_some_iff] at h ⊢
    obtain ⟨e,he,rfl⟩ := h
    have eq : e.2 = root := by simpa [xFindA] using List.find?_some he
    obtain ⟨j,hj,hji,hv⟩ := prior e (List.mem_of_find?_eq_some he) eq (by omega)
    exact ⟨e,eq ▸ earlier_find clean hj hji e hv,rfl⟩
  | succ n ih =>
    rw [rowAt,xDescend,Option.bind_assoc,Option.bind_eq_some_iff] at h
    obtain ⟨e,he,ht⟩ := h
    have eq : e.2 = root := by simpa [xFindA] using List.find?_some he
    split at ht
    next hs =>
      obtain ⟨j,hj,hji,hv⟩ := prior e (List.mem_of_find?_eq_some he) eq (fun _ => hs)
      have found := earlier_find clean hj hji e hv
      rw [eq] at found
      rw [rowAt,xDescend,found,Option.bind_some,ite_eq_left hs]
      refine ih _ ?_ ht
      intro f hf hf' _
      obtain ⟨k,hk,hkj,hv'⟩ := earlier_child clean hj (by rw [hv,hs]) hf
        (by rw [hv]; split at hf' <;> simp [hf'])
      exact ⟨k,hk,lt_trans hkj hji,hv'⟩
    next => simp at ht

theorem root_window (s : Digest) (b : ByteArray) (o : Nat) :
    xWin (bytes s ++ b) (32+o) = digest b o := by
  have hs : (bytes s).data.toList.length = 32 := by simp [bytes]
  rw [xWin,xQb,ByteArray.data_append,Array.toList_append,← List.drop_drop,
    List.drop_append_of_le_length (le_of_eq hs.symm),List.drop_eq_nil_of_le (le_of_eq hs),List.nil_append]
  apply Vector.ext
  intro i hi
  simp [xDg,digest,List.getD_eq_getElem?_getD,List.getElem?_drop]
  rfl

theorem replay_record (f : Front) (n k : Nat) (st : ByteArray) (a z : Answers)
    (h : replay L f n k st a = some z) (u : Nat) (hu : k < u) (hv : u < k+n) :
    ∃ s d, (bytes s ++ (f.msgs[u]?.getD .empty),d) ∈ L := by
  induction n generalizing k st a with
  | zero => omega
  | succ n ih =>
    rw [replay,Option.bind_eq_some_iff] at h
    obtain ⟨e,_,hr⟩ := h
    by_cases hku : k+1 = u
    · subst u
      cases n with
      | zero => omega
      | succ n =>
        rw [replay,Option.bind_eq_some_iff] at hr
        obtain ⟨⟨q,d⟩,hq,_⟩ := hr
        have eq : q = bytes e.2 ++ (f.msgs[k+1]?.getD .empty) := by simpa using List.find?_some hq
        subst q
        exact ⟨e.2,d,List.mem_of_find?_eq_some hq⟩
    · exact ih _ _ _ hr (by omega) (by omega)

/-- A single prefix, ending immediately before the commitment query,
already contains every opened leaf of this level. -/
theorem committed (clean : ¬ FullBad L) (caps : ¬ CapHit offsets L)
    {f : Front} {a : Answers} (ha : replay L f 358 0 .empty #[] = some a)
    {u o : Nat} (hu : 0 < u) (hv : u < 358) (ho : o ∈ offsets 0)
    (n : Nat) (hn : 0 < n) :
    ∃ i, ∃ hi : i < L.length,
      (∃ s, L[i].1 = bytes s ++ (f.msgs[u]?.getD .empty)) ∧
      ∀ p r, p < 2^n →
        xLeafBytesG n 0 L [digest (f.msgs[u]?.getD .empty) o] p = some r →
        xLeafBytesG n 0 (L.take i) [digest (f.msgs[u]?.getD .empty) o] p = some r := by
  obtain ⟨s,d,mem⟩ := replay_record _ _ _ _ _ _ ha u hu hv
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  refine ⟨i,hi,⟨s,by rw [he]⟩,?_⟩
  intro p r hp hr
  simp only [xLeafBytesG,Nat.sub_zero,Nat.mod_eq_of_lt hp,Nat.div_eq_of_lt hp,
    List.getElem?_cons_zero,Option.bind_some] at hr ⊢
  refine earlier_row clean (i := i) n p _ ?_ hr
  intro e hm eq hs
  exact earlier_root caps hi ho hm (hs hn) (by rw [he]; exact eq.trans (root_window _ _ _).symm)

open Classical in
theorem bad_step {q : ByteArray} (clean : ¬ FullBad L) (caps : ¬ CapHit offsets L)
    (fresh : q ∉ L.map Prod.fst) (hl : L.length < logCap) :
    (Finset.univ.filter fun d : Digest =>
      FullBad (L ++ [(q,d)]) ∨ CapHit offsets (L ++ [(q,d)])).card ≤ 6 * 2^120 := by
  apply (fullBadCap_step_frac (N := 3) (fun _ => le_rfl) clean caps fresh hl).trans
  split <;> decide

end Lvm6.Balanced.Merkle

namespace Lvm6.Balanced.Merkle
open RecursionFast Lvm.FS RecursionFast.PaperTheorem
open scoped NNReal NNRat
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 10000

def Bad (L : Log) := FullBad L ∨ CapHit offsets L
/-- The ith fresh answer has at most 6i+5 excluded values (i starts at zero).
Cached calls spend no fresh-answer allowance. -/
noncomputable def charge : ℝ≥0 := (2^256)⁻¹ * (3 * 2^120 + 2)

noncomputable def potential (k n : ℕ) : ℝ≥0 :=
  (2^256)⁻¹ * (n * (6 * (k : ℝ≥0) + 3*n + 2))

theorem potential_next (k n : ℕ) :
    (2^256 : ℝ≥0)⁻¹ * (6*k+5) + potential (k+1) n = potential k (n+1) := by
  unfold potential
  push_cast
  ring

theorem potential_cached (k n : ℕ) : potential k n ≤ potential k (n+1) := by
  rw [← potential_next]
  rw [add_comm]
  refine le_trans ?_ (le_add_of_nonneg_right bot_le)
  unfold potential
  gcongr
  omega

theorem risk {α : Type} :
    ∀ (p : OProg α) (n : ℕ) (L : Log), (∀ H, Consistent H L → (p.queries H).length ≤ n) →
      L.length + n ≤ logCap → ¬ Bad L →
      prob (fun _ L => Bad L) p L ≤ potential L.length n
  | .ret _, _, _, _, _, clean => by simp [prob,clean]
  | .query _ _, 0, _, h, _, _ => (bound_zero h).elim
  | .query q c, n+1, L, h, hl, clean => by
    classical
    rw [prob]
    split
    next e he =>
      exact (risk _ n L (bound_found he h) (by omega) clean).trans
        (potential_cached _ _)
    next hf =>
      let B := fun a : Digest => FullBad (L ++ [(q,a)]) ∨ CapHit offsets (L ++ [(q,a)])
      have hc : (Finset.univ.filter B).card ≤ 6 * L.length + 5 := by
        apply (fullBadCap_step_le (N := 3) (fun _ => le_rfl) (fun b => clean (Or.inl b))
          (fun b => clean (Or.inr b)) (find_none_fresh hf)).trans
        split <;> omega
      have hs : (∑ a : Digest, if B a then (1 : ℝ≥0) else 0) ≤ 6 * L.length + 5 := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast hc
      calc
        _ ≤ ((2 : ℝ≥0)^256)⁻¹ * ∑ a : Digest, ((if B a then 1 else 0) + potential (L.length+1) n) := by
          apply mul_le_mul_of_nonneg_left _ bot_le
          apply Finset.sum_le_sum
          intro a _
          by_cases hb : B a
          · rw [ite_eq_left hb]
            exact (prob_le_one _ _ _).trans (le_add_of_nonneg_right bot_le)
          · rw [ite_eq_right hb,zero_add]
            simpa using risk (c a) n _ (bound_fresh hf h a) (by simp; omega) hb
        _ ≤ ((2 : ℝ≥0)^256)⁻¹ * (6*L.length+5) + potential (L.length+1) n := by
          rw [Finset.sum_add_distrib,mul_add,avg_const]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hs bot_le) _
        _ = _ := potential_next _ _

theorem bad_probability {α : Type} (p : OProg α) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hl : n ≤ logCap) :
    prob (fun _ L => Bad L) p [] ≤ n * charge :=
  by
    refine le_trans (risk p n [] (fun H _ => h H) (by simpa) (not_or.mpr ⟨not_fullBad_nil,not_capHit_nil _⟩)) ?_
    unfold potential charge
    simp only [List.length_nil,Nat.cast_zero,mul_zero,zero_add]
    rw [mul_left_comm]
    unfold logCap at hl
    have hc : (n : ℝ≥0) ≤ 2^120 := by exact_mod_cast hl
    gcongr
end Lvm6.Balanced.Merkle

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Balanced.DomainLog (SolverOk recovery)
open Lvm6.Cert (DD)
open scoped NNReal NNRat
set_option autoImplicit false
set_option maxHeartbeats 320000

/-- Only the residual failure event on clean logs remains. The budget
line explicitly pays for the union with all Merkle bad events. -/
def CleanBound (solve : XIR) (remaining : ℝ≥0) : Prop :=
  ∀ (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat),
    (∀ H, (A.queries H).length ≤ Q) → Q + probe.qV ≤ logCap →
    prob (fun x L => ¬ Merkle.Bad L ∧ Failure (recovery solve) vk x.1 x.2 L)
      (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
        (Q + probe.qV) * remaining

theorem certificate_of_clean_solver (solve : XIR) (ok : SolverOk solve)
    (remaining : ℝ≥0) (budget : Merkle.charge + remaining ≤ probe.ε)
    (bound : CleanBound solve remaining) :
    CertificateR XB.declared6B (candidate (extractWith (decoder (recovery solve)))
      (extXU2C DD (decoder (recovery solve)))) := by
  apply certificate_of_solver _ ok
  intro vk A Q ha hq
  let G := A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => OProg.ret x
  have hg (H : ByteArray → Digest) : (G.queries H).length ≤ Q + probe.qV := by
    unfold G
    rw [RecursionFast.OProg.queries_bind,RecursionFast.OProg.queries_bind,List.length_append,List.length_append]
    exact Nat.add_le_add (ha H) (queries_probe H vk _ _)
  let F := fun x : Digest × Proof => fun L => Failure (recovery solve) vk x.1 x.2 L
  let B := fun _ : Digest × Proof => fun L => Merkle.Bad L
  let C := fun x L => ¬ B x L ∧ F x L
  refine le_trans (prob_mono (B' := fun x L => B x L ∨ C x L) ?_ G []) ?_
  · intro x L h
    exact or_iff_not_imp_left.mpr fun hn => ⟨hn,h.2⟩
  refine (prob_or_le B C G []).trans ?_
  refine (add_le_add (Merkle.bad_probability G _ hg hq) (bound vk A Q ha hq)).trans ?_
  rw [Nat.cast_add,← mul_add]
  exact mul_le_mul_of_nonneg_left budget bot_le

noncomputable def residual : ℝ≥0 := 2023 / 2^139

theorem merkle_split : Merkle.charge + residual ≤ probe.ε := by
  change Merkle.charge + residual ≤ ((1 / 2 ^ 128 : ℚ≥0) : ℝ≥0)
  norm_num [Merkle.charge,residual]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

theorem certificate_of_residual (solve : XIR) (ok : SolverOk solve)
    (bound : CleanBound solve residual) :
    CertificateR XB.declared6B (candidate (extractWith (decoder (recovery solve)))
      (extXU2C DD (decoder (recovery solve)))) :=
  certificate_of_clean_solver solve ok residual merkle_split bound

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Index
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X DomainLog
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Register 209 holds the runtime tape offset of the log count. -/
def addressLog : XIR := .seq (.blk [.const 209 (toWord 4)]) (skip 1)
def readCount (d : Nat) : XIR := .seq (.blk [.op .or rA 209 209]) (.input d rA)
def bases (b : Nat) : XIR := .blk [.op .add rP 209 cOne,.const rXA (toWord b)]
def walk (b : Nat) : XIR :=
  .seq (.seq (bases b) (readCount rN)) (.loopT rCW rN ⟨0,1,5⟩ walkBody)
def pass : XIR := .seq (.seq
  (.seq (.blk [.const rI 0,.const rIE 0,.const rJ 0,.const rJE 0,.const rKk 0]) (readCount rNS))
  (.loopT rCS rNS ⟨0,1,5⟩ stepIR)) (.blk swapPs)
def sort (b : Nat) : XIR := .seq (.seq (readCount rN)
  (.blk [.const rW2 1,.const rSrc (toWord b),.op .add rDst rSrc rN,.const rNP 64]))
  (.loopK Lvm.X.rCP rNP 64 pass)
def index (b : Nat) : XIR := .seq (walk b) (sort b)
def makeIndex : XIR := .seq addressLog (index XB.mem6B)

/-- A replacement preserves the final state and transfers every dynamic
loop bound from the specialized reference program. -/
def Same (p : Nat) (a b : XIR) : Prop :=
  WF b → ¬ Writes b 209 → ∀ (I : Array Word) (s : St), Inv s.M → rd s.M 209 = toWord p →
    semXIR I a s = semXIR I b s ∧ ∀ t, BoundsOk I t b s → BoundsOk I t a s

variable {p : Nat} {a b d e : XIR}

theorem Same.refl (p : Nat) (a : XIR) : Same p a a :=
  fun _ _ _ _ _ _ => ⟨rfl,fun _ h => h⟩

theorem Same.seq (u : Same p a b) (v : Same p d e) : Same p (.seq a d) (.seq b e) := by
  intro wf nw I s hs hp
  rw [WF] at wf
  rw [Writes,not_or] at nw
  obtain ⟨eq,hb⟩ := u wf.1 nw.1 I s hs hp
  have ht := inv_sem I wf.1 hs
  have hx := (frame I b s wf.1 hs 209 (by decide) nw.1).trans hp
  obtain ⟨eq',he⟩ := v wf.2 nw.2 I _ ht hx
  rw [semXIR_seq,semXIR_seq,eq,eq']
  refine ⟨rfl,fun t h => ?_⟩
  rw [BoundsOk,eq]
  exact ⟨hb t h.1,he t h.2⟩

theorem Same.loop {c n : Nat} {k : Word} (u : Same p a b) :
    Same p (.loopK c n k a) (.loopK c n k b) := by
  intro wf nw I s hs hp
  rw [WF] at wf
  rw [Writes,not_or,not_or] at nw
  let v : St := ⟨entryK c n k s.M,s.o⟩
  have hv : Inv v.M := inv_entryK hs wf.1.1
  have hx : rd v.M 209 = toWord p :=
    (entryK_frame _ (Ne.symm nw.1) (by decide)).trans hp
  have step (j : Nat) : iterL (semXIR I a) c j v = iterL (semXIR I b) c j v ∧
      rd (iterL (semXIR I b) c j v).M 209 = toWord p := by
    induction j with
    | zero => exact ⟨rfl,hx⟩
    | succ j ih =>
      have hi := iterL_inv (c := c) (by have := wf.1.1; omega)
        (fun _ h => inv_sem I wf.2.2.2 h) j v hv
      have hh := u wf.2.2.2 nw.2.2 I _ hi ih.2
      rw [iterL_succ',iterL_succ',ih.1,hh.1,rd_decS (Ne.symm nw.1)]
      exact ⟨rfl,(frame I _ _ wf.2.2.2 hi 209 (by decide) nw.2.2).trans ih.2⟩
  refine ⟨(step _).1,fun t h j hj => ?_⟩
  change BoundsOk I t a (iterL (semXIR I a) c j v)
  rw [(step j).1]
  have hi := iterL_inv (c := c) (by have := wf.1.1; omega)
    (fun _ h => inv_sem I wf.2.2.2 h) j v hv
  exact (u wf.2.2.2 nw.2.2 I _ hi (step j).2).2 t (h j hj)

theorem read_same (p d : Nat) : Same p (readCount d) (readAt d p) := by
  intro _ _ I s _ hp
  refine ⟨?_,fun _ _ => ⟨trivial,trivial⟩⟩
  simp [readCount,readAt,semXIR,runPrims,Prim.run,XOp.eval,hp,toWord]

theorem bases_same (p b : Nat) : Same p (bases b)
    (.blk [.const rP (toWord (p+1)),.const rXA (toWord b)]) := by
  intro _ _ I s hs hp
  have h1 : rd s.M cOne = toWord 1 := hs.2 _ (by decide)
  refine ⟨?_,fun _ _ => trivial⟩
  simp [bases,semXIR,runPrims,Prim.run,XOp.eval,hp,h1,toWord_add]

theorem index_same (p b : Nat) : Same p (index b) (idxIR4 b p) :=
  (((bases_same p b).seq (read_same p rN)).seq (.refl _ _)).seq
    (((read_same p rN).seq (.refl _ _)).seq
      (((((Same.refl _ _).seq (read_same p rNS)).seq (.refl _ _)).seq (.refl _ _)).loop))

theorem static (b p : Nat) : WF (index b) ∧ ¬ Writes (idxIR4 b p) 209 ∧
    hasOut (index b) = false := by
  simp +decide [index,walk,bases,readCount,sort,pass,idxIR4,walkIR4,walkPre4,walkBody,sortIR4,
    sortPre4,passIR4,passPre4,swapPs,stepIR,blockIR,cmpIR,cmpWord,aposIR,ceil8Ps,minPs,readAt,
    WF,Writes,hasOut,Prim.dst,rA,rN,rP,rXA,rQL,rT1,rT2,rKc,rCW,rW2,rSrc,rDst,rI,rIE,rJ,rJE,
    rKk,rAd,rX,rY,rPa,rPb,rKa,rKb,rF,rG,rH,Lvm.X.rCP,rNP,rCS,rNS,rV,cOne]

theorem address_static : WF addressLog ∧ Lo addressLog ∧ NoLoopT addressLog ∧
    hasOut addressLog = false ∧ sizeIR addressLog = 23 ∧ ∀ t, cost addressLog t = 23 := by
  obtain ⟨hw,hl,hn,_,ho,hz,hc⟩ := skip_static 1
  simp [addressLog,WF,Lo,NoLoopT,hasOut,sizeIR,cost,blkSteps,regs,Prim.dst,hw,hl,hn,ho,hz,hc]

theorem address_sem (c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (hp : π.size < 2^64) :
    rd (semXIR (extractorInput c π L).toArray addressLog s).M 209 = toWord (posL π.size) := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I (.blk [.const 209 (toWord 4)]) s
  have hu : Inv u.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have h4 : rd u.M 209 = toWord 4 := by
    unfold u
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  exact skip_sem I u hu 1 h4 (by decide) ((getD_toArray _ _).trans (tape_getD4 c π L)) hp

theorem index_cost (b t : Nat) : cost (index b) t = 2592 + t / 5 * 11871 := by
  simp only [index,walk,bases,readCount,sort,pass,walkBody,swapPs,stepIR,blockIR,cmpIR,cmpWord,
    aposIR,ceil8Ps,minPs,cost,blkSteps,List.length_cons,List.length_nil,List.length_append,
    Aff.eval,Nat.one_mul]
  norm_num
  omega

theorem index_size (b : Nat) : sizeIR (index b) = 294 := by
  simp only [index,walk,bases,readCount,sort,pass,walkBody,swapPs,stepIR,blockIR,cmpIR,cmpWord,
    aposIR,ceil8Ps,minPs,sizeIR,blkSteps,List.length_cons,List.length_nil,List.length_append]
  norm_num

theorem init_static : WF makeIndex ∧ hasOut makeIndex = false ∧ sizeIR makeIndex = 318 ∧
    ∀ t, cost makeIndex t = 2616 + t / 5 * 11871 := by
  obtain ⟨hw,_,_,ho,hz,hc⟩ := address_static
  obtain ⟨hi,_,hn⟩ := static XB.mem6B 0
  simp [makeIndex,WF,hasOut,sizeIR,cost,hw,ho,hz,hc,hi,hn,index_size,index_cost]
  omega

theorem offset_bound {c : Digest} {π : Proof} {L : Log} (hd : W.InDomW c π L) :
    posL π.size ≤ 2^60 ∧ π.size < 2^64 := by
  have hp := hd.1
  unfold posL
  unfold outCap at hp
  omega

theorem init_run (c : Digest) (π : Proof) (L : Log) (hd : W.InDomW c π L)
    (s : St) (hs : Inv s.M) :
    let I := (extractorInput c π L).toArray
    let u := semXIR I addressLog s
    let v := semXIR I makeIndex s
    v = semXIR I (idxIR4 XB.mem6B (posL π.size)) u ∧
    rd v.M 209 = toWord (posL π.size) ∧
    BoundsOk I (extractorInput c π L).length makeIndex s := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I addressLog s
  have hu : Inv u.M := inv_sem I address_static.1 hs
  obtain ⟨hl,hp⟩ := offset_bound hd
  have hx := address_sem c π L s hs hp
  have hw := wf_idxIR4 XB.mem6B (posL π.size)
  have hn := (static XB.mem6B (posL π.size)).2.1
  obtain ⟨eq,hb⟩ := index_same _ _ hw hn I u hu hx
  have hsafe := safe_idxIR4 XB.mem6B (posL π.size) (by omega)
    (tape_count_le4 c π L rfl hd.2.2)
  refine ⟨eq,?_,boundsOk_of_noLoopT' address_static.2.2.1 _,hb _ (boundsOk_of_safe hsafe hw u hu)⟩
  change rd (semXIR I (index XB.mem6B) u).M 209 = _
  rw [eq]
  exact (frame I _ _ hw hu 209 (by decide) hn).trans hx

theorem init_sorted (c : Digest) (π : Proof) (L : Log) (hd : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    let v := semXIR I makeIndex s
    Sorted4 (posL π.size) I L (fun j => rd v.M (XB.mem6B + j)) := by
  have h5 := length_logEntries L
  rw [entries_length,← entryOff_length] at h5
  have he := tape_entries_end4 c π L (pL := posL π.size) rfl
  have hu := inv_sem (extractorInput c π L).toArray address_static.1 hs
  obtain ⟨h1,h2,h3⟩ := idxIR4_sorted (bX := XB.mem6B) (by decide) (by decide)
    (offset_bound hd).1 c π L rfl hd.2.1 hd.2.2 _ hu
    (by rw [size_sem]; unfold mpwX at hz; omega)
  dsimp only
  rw [(init_run c π L hd s hs).1]
  exact ⟨h1,h2,h3⟩
end Lvm6.Balanced.Index

namespace Lvm6.Balanced.Index
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local irreducible] entryK entryT storeM
set_option maxRecDepth 10000

/-- All the writes of the index go to its two buffers. This is separate
from the sorting theorem, which only describes the contents of the first. -/
def before : XIR := .seq blockIR (.seq flagsIR (.seq chooseIR (.seq advIR (.load rV rAd))))
def inc : XIR := .blk [.op .add rAd rDst rKk,.op .add rKk rKk cOne]

theorem before_static : WF before ∧ Lo before ∧ ¬ Writes before rSrc ∧
    ¬ Writes before rDst ∧ ¬ Writes before rKk := by
  simp +decide [before,blockIR,flagsIR,chooseIR,advIR,cmpIR,cmpWord,aposIR,ceil8Ps,minPs,
    WF,Lo,Writes,rN,rW2,rSrc,rDst,rI,rIE,rJ,rJE,rKk,rV,rF,rG,rH,rAd,rX,rY,rPa,rPb,
    rKa,rKb,rKc,rQL,rT2]

theorem merge_step (I : Array Word) (s : St) (hs : Inv s.M) {D k i : Nat}
    (hd : rd s.M rDst = toWord D) (hk : rd s.M rKk = toWord k)
    (hi : regs ≤ i) (hlo : i < D) (hw : D+k < 2^64) (hz : D+k < s.M.size) :
    let v := semXIR I stepIR s
    rd v.M i = rd s.M i ∧ rd v.M rKk = toWord (k+1) := by
  let u := semXIR I before s
  let t := semXIR I inc u
  obtain ⟨hb,hl,_,hD,hK⟩ := before_static
  have hu : Inv u.M := inv_sem I hb hs
  have ht : Inv t.M := inv_sem I (by simp +decide [inc,WF,rAd,rKk]) hu
  have hd' : rd u.M rDst = toWord D := (frame I _ _ hb hs _ (by decide) hD).trans hd
  have hk' : rd u.M rKk = toWord k := (frame I _ _ hb hs _ (by decide) hK).trans hk
  have h1 : rd u.M cOne = toWord 1 := hu.2 _ (by decide)
  have he : rd t.M = kcEval [.op .add rAd rDst rKk,.op .add rKk rKk cOne] (rd u.M) :=
    kc_blk_rd (by decide) I u hu.1
  have ha : rd t.M rAd = toWord (D+k) ∧ rd t.M rKk = toWord (k+1) := by
    rw [he]
    simp [kcEval,kcStep,upd,XOp.eval,hd',hk',h1,toWord_add,show rKk ≠ rAd by decide,
      show rAd ≠ rKk by decide,show cOne ≠ rAd by decide]
  have hsize : t.M.size = s.M.size := (size_sem ..).trans (size_sem ..)
  have hheap : rd t.M i = rd s.M i :=
    (hframe I inc u (by simp +decide [inc,Lo,rAd,rKk]) i hi).trans (hframe I _ s hl i hi)
  have eq : semXIR I stepIR s = semXIR I (.store rAd rV) t := by
    simp only [stepIR_eq,tailIR,semXIR_seq,t,u,before,inc]
  dsimp only
  rw [eq,semXIR]
  dsimp only
  rw [rd_storeM ht ha.1 (by omega) hw (by omega) (by decide) (by decide)
      (by unfold regs at hi; unfold cTmp; omega),ite_eq_right (by omega),
    storeM_frame ht (by decide) (by decide) (by decide)]
  exact ⟨hheap,ha.2⟩

theorem step_static : WF stepIR ∧ ¬ Writes stepIR rSrc ∧ ¬ Writes stepIR rDst := by
  simp +decide [stepIR_eq,blockIR,flagsIR,chooseIR,advIR,tailIR,cmpIR,cmpWord,aposIR,ceil8Ps,minPs,
    WF,Writes,rN,rW2,rSrc,rDst,rI,rIE,rJ,rJE,rKk,rV,rF,rG,rH,rAd,rX,rY,rPa,rPb,
    rKa,rKb,rKc,rQL,rT2]

theorem merge_loop (I : Array Word) (s : St) (hs : Inv s.M) {D n i : Nat}
    (hd : rd s.M rDst = toWord D) (hk : rd s.M rKk = toWord 0)
    (hi : regs ≤ i) (hlo : i < D) (hw : D+n ≤ 2^64) (hz : D+n ≤ s.M.size) :
    let v := iterL (semXIR I stepIR) rCS n s
    rd v.M i = rd s.M i ∧ rd v.M rSrc = rd s.M rSrc ∧ rd v.M rDst = toWord D ∧
      rd v.M rKk = toWord n := by
  obtain ⟨wf,ns,nd⟩ := step_static
  induction n with
  | zero => exact ⟨rfl,rfl,hd,hk⟩
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (by omega) (by omega)
    let v := iterL (semXIR I stepIR) rCS n s
    have hv : Inv v.M := iterL_inv (by decide) (fun _ h => inv_sem I wf h) n s hs
    have hvz : v.M.size = s.M.size := size_iterL (fun u => size_sem I stepIR u) _ _ _
    obtain ⟨a,b⟩ := merge_step I v hv h3 h4 hi hlo (by omega) (by omega)
    dsimp only
    rw [iterL_succ',rd_decS (by unfold rCS; unfold regs at hi; omega),
      rd_decS (by decide),rd_decS (by decide),rd_decS (by decide)]
    exact ⟨a.trans h1,(frame I _ v wf hv _ (by decide) ns).trans h2,
      (frame I _ v wf hv _ (by decide) nd).trans h3,b⟩

theorem pass_frame (I : Array Word) (s : St) (hs : Inv s.M) {p S D n i : Nat}
    (hp : p < 2^64) (hc : I.getD p 0 = toWord n) (hS : rd s.M rSrc = toWord S)
    (hD : rd s.M rDst = toWord D) (hi : regs ≤ i) (hlo : i < D)
    (hw : D+n < 2^64) (hz : D+n ≤ s.M.size) :
    let v := semXIR I (passIR4 p) s
    rd v.M i = rd s.M i ∧ rd v.M rSrc = toWord D ∧ rd v.M rDst = toWord S := by
  let u := semXIR I (passPre4 p) s
  let v : St := ⟨entryT rCS rNS u.M,u.o⟩
  have hwf : WF (passPre4 p) := by
    simp +decide [passPre4,readAt,WF,Prim.dst,rA,rI,rIE,rJ,rJE,rKk,rNS]
  have hl : Lo (passPre4 p) := by
    simp +decide [passPre4,readAt,Lo,Prim.dst,rA,rI,rIE,rJ,rJE,rKk,rNS]
  have hu : Inv u.M := inv_sem I hwf hs
  have hv : Inv v.M := inv_of_frame hu (size_entryT ..) (fun j hj => entryT_frame _ (by unfold rCS; omega))
  have hsize : v.M.size = s.M.size := (size_entryT ..).trans (size_sem ..)
  have he : rd u.M rNS = toWord n := by
    unfold u passPre4
    rw [rd_seq_readAt I _ s hwf.1 hs (by decide) hp,hc]
  have hx : rd v.M rDst = toWord D ∧ rd v.M rSrc = toWord S ∧ rd v.M rKk = toWord 0 := by
    have hf (r : Nat) (hr : r = rDst ∨ r = rSrc) : rd v.M r = rd s.M r := by
      refine (entryT_frame _ ?_).trans (frame I _ _ hwf hs _ ?_ ?_)
      all_goals rcases hr with rfl|rfl <;> simp +decide [passPre4,readAt,Writes,rA,rSrc,rDst,rI,rIE,rJ,rJE,rKk,rNS,Prim.dst]
    refine ⟨(hf _ (.inl rfl)).trans hD,(hf _ (.inr rfl)).trans hS,?_⟩
    refine (entryT_frame _ (by decide : rCS ≠ rKk)).trans ?_
    unfold u passPre4
    rw [semXIR_seq,frame I _ _ hwf.2 (inv_sem I hwf.1 hs) rKk (by decide)
      (by simp +decide [readAt,Writes,rA,rNS,rKk,Prim.dst])]
    rw [kc_blk_rd (by decide) I s hs.1]
    simp [kcEval,kcStep,upd,toWord]
  have heq : semXIR I (.loopT rCS rNS ⟨0,1,5⟩ stepIR) u =
      iterL (semXIR I stepIR) rCS n v := by
    have := hu.1
    simp only [semXIR,rd_entryT (show rCS < u.M.size by unfold regs at this; unfold rCS; omega),
      he,toNat_toWord (show n < 2^64 by omega),v]
  let w := iterL (semXIR I stepIR) rCS n v
  obtain ⟨h1,h2,h3,_⟩ := merge_loop (n := n) I v hv hx.1 hx.2.2 hi hlo (by omega) (by omega)
  have hu' : rd v.M i = rd s.M i :=
    (entryT_frame _ (by unfold rCS; unfold regs at hi; omega)).trans (hframe I _ _ hl i hi)
  have ht : Inv w.M := iterL_inv (by decide) (fun _ h => inv_sem I step_static.1 h) n v hv
  have hj : rd w.M rSrc = toWord S := h2.trans hx.2.1
  have hk : rd w.M rDst = toWord D := h3
  have hswa : Lo (.blk swapPs) := by simp +decide [Lo]
  dsimp only
  rw [passIR4,semXIR_seq,semXIR_seq,heq]
  refine ⟨(hframe I _ w hswa i hi).trans (h1.trans hu'),?_⟩
  change rd (semXIR I (.blk swapPs) w).M rSrc = _ ∧ rd (semXIR I (.blk swapPs) w).M rDst = _
  have hwsize := ht.1
  unfold regs at hwsize
  simp only [swapPs,minPs,semXIR,runPrims,List.foldl,List.cons_append,List.nil_append,Prim.run]
  simp (disch := first | decide | (simp only [size_set,rV,rSrc,rDst,rW2,rT1,rT2,rKc]; clear * - hwsize; omega))
    only [rd_set_self,rd_set_ne,or_self_eval,hj,hk,and_self]

theorem sort_loop (I : Array Word) {p n i : Nat} (hp : p < 2^64) (hc : I.getD p 0 = toWord n)
    (hi : regs ≤ i) (m : Nat) (s : St) (hs : Inv s.M) {S D : Nat}
    (hS : rd s.M rSrc = toWord S) (hD : rd s.M rDst = toWord D)
    (lo : i < S ∧ i < D) (hw : S+n < 2^64 ∧ D+n < 2^64)
    (hz : S+n ≤ s.M.size ∧ D+n ≤ s.M.size) :
    rd (iterL (semXIR I (passIR4 p)) rCP m s).M i = rd s.M i := by
  induction m generalizing S D s with
  | zero => rfl
  | succ m ih =>
    let t := semXIR I (passIR4 p) s
    have wf : WF (passIR4 p) := (wf_idxIR4 0 p).2.2.2.2.2
    have hu : Inv (decS rCP t).M := inv_decS (inv_sem I wf hs) (by decide)
    obtain ⟨he,h1,h2⟩ := pass_frame I s hs hp hc hS hD hi lo.2 hw.2 hz.2
    have hsize : (decS rCP t).M.size = s.M.size := (size_decS ..).trans (size_sem ..)
    rw [iterL,ih _ hu (S := D) (D := S) ((rd_decS (by decide) t).trans h1)
      ((rd_decS (by decide) t).trans h2) lo.symm hw.symm (by rw [hsize]; exact hz.symm),
      rd_decS (by unfold regs at hi; unfold rCP; omega)]
    exact he

theorem sort_frame (I : Array Word) (s : St) (hs : Inv s.M) {p b n i : Nat}
    (hp : p < 2^64) (hc : I.getD p 0 = toWord n) (hi : regs ≤ i) (hlo : i < b)
    (hw : b+n+n < 2^64) (hz : b+n+n ≤ s.M.size) :
    rd (semXIR I (sortIR4 b p) s).M i = rd s.M i := by
  let u := semXIR I (sortPre4 b p) s
  let v : St := ⟨entryK rCP rNP 64 u.M,u.o⟩
  have wf : WF (sortPre4 b p) := (wf_idxIR4 b p).2.1
  have hl : Lo (sortPre4 b p) := by
    simp +decide [sortPre4,readAt,Lo,Prim.dst,regs,rN,rA,rW2,rSrc,rDst,rNP]
  have hu : Inv u.M := inv_sem I wf hs
  have hv : Inv v.M := inv_entryK hu (by decide)
  have he : v.M.size = s.M.size := (size_entryK ..).trans (size_sem ..)
  have hbase : rd u.M rSrc = toWord b ∧ rd u.M rDst = toWord (b+n) := by
    let x := semXIR I (readAt rN p) s
    have hx : Inv x.M := inv_sem I wf.1 hs
    have hN : rd x.M rN = toWord n := (rd_readAt I s hs (by decide) hp).trans hc
    have hsx := hx.1
    unfold regs at hsx
    unfold u sortPre4
    rw [semXIR_seq]
    unfold x at hsx hN
    generalize semXIR I (readAt rN p) s = y at hsx hN
    simp only [semXIR,runPrims,List.foldl,Prim.run]
    simp (disch := first | decide | (simp only [size_set,rSrc,rDst]; omega)) only [rd_set_self,rd_set_ne]
    exact ⟨rfl,by rw [hN]; exact add_toWord _ _⟩
  have hS : rd v.M rSrc = toWord b := (entryK_frame _ (by decide) (by decide)).trans hbase.1
  have hD : rd v.M rDst = toWord (b+n) := (entryK_frame _ (by decide) (by decide)).trans hbase.2
  have hi' : rd v.M i = rd s.M i := (entryK_frame _ (by unfold regs at hi; unfold rCP; omega)
    (by unfold regs at hi; unfold cTmp; omega)).trans (hframe I _ _ hl i hi)
  exact (sort_loop I hp hc hi (rd v.M rCP).toNat v hv hS hD (by omega) (by omega) (by omega)).trans hi'

theorem walk_loop (I : Array Word) (n : Nat) (s : St) (hs : Inv s.M) {b i : Nat}
    (hx : rd s.M rXA = toWord b) (hi : regs ≤ i) (hlo : i < b)
    (hw : b+n < 2^64) (hz : b+n ≤ s.M.size) :
    rd (iterL (semXIR I walkBody) rCW n s).M i = rd s.M i := by
  induction n generalizing s b with
  | zero => rfl
  | succ n ih =>
    let t := semXIR I walkBody s
    let j := (rd s.M rP).toNat
    obtain ⟨_,hxa,hmem⟩ := walkBody_sem I s hs (p := j) (by simp [toWord,j]) hx
      (BitVec.isLt _) (by omega) (by omega) (by omega)
    have ht : Inv (decS rCW t).M := inv_decS (inv_sem I wf_walkBody hs) (by decide)
    have he : (decS rCW t).M.size = s.M.size := (size_decS ..).trans (size_sem ..)
    rw [iterL,ih _ ht (b := b+1) ((rd_decS (by decide) t).trans hxa) (by omega)
      (by omega) (by omega),rd_decS (by unfold regs at hi; unfold rCW; omega)]
    exact (hmem i hi).trans (ite_eq_right (by omega))

theorem walk_frame (I : Array Word) (s : St) (hs : Inv s.M) {p b n i : Nat}
    (hp : p < 2^64) (hc : I.getD p 0 = toWord n) (hi : regs ≤ i) (hlo : i < b)
    (hw : b+n < 2^64) (hz : b+n ≤ s.M.size) :
    rd (semXIR I (walkIR4 b p) s).M i = rd s.M i := by
  let u := semXIR I (walkPre4 b p) s
  let v : St := ⟨entryT rCW rN u.M,u.o⟩
  have wf : WF (walkPre4 b p) := (wf_idxIR4 b p).1.1
  have hl : Lo (walkPre4 b p) := by simp +decide [walkPre4,readAt,Lo,Prim.dst,rP,rXA,rN,rA]
  have hu : Inv u.M := inv_sem I wf hs
  have hv : Inv v.M := inv_of_frame hu (size_entryT ..) (fun j hj => entryT_frame _ (by unfold rCW; omega))
  have he : v.M.size = s.M.size := (size_entryT ..).trans (size_sem ..)
  have hc' : rd u.M rN = toWord n := (rd_seq_readAt I _ s wf.1 hs (by decide) hp).trans hc
  have hx : rd v.M rXA = toWord b := by
    refine (entryT_frame _ (by decide : rCW ≠ rXA)).trans ?_
    unfold u walkPre4
    rw [semXIR_seq,frame I _ _ wf.2 (inv_sem I wf.1 hs) rXA (by decide)
      (by simp +decide [readAt,Writes,rA,rN,rXA,Prim.dst])]
    rw [kc_blk_rd (by simp +decide [Prim.dst,rP,rXA]) I s hs.1]
    simp [kcEval,kcStep,upd,toWord]
  have hcnt : (rd v.M rCW).toNat = n := by
    have := hu.1
    unfold v
    simp only [rd_entryT (show rCW < u.M.size by unfold regs at this; unfold rCW; omega),
      hc',toNat_toWord (show n < 2^64 by omega)]
  change rd (iterL _ _ (rd v.M rCW).toNat v).M i = _
  rw [hcnt,walk_loop I n v hv hx hi hlo hw (by omega)]
  exact (entryT_frame _ (by unfold regs at hi; unfold rCW; omega)).trans (hframe I _ _ hl i hi)

theorem init_frame (c : Digest) (π : Proof) (L : Log) (hd : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    {i : Nat} (hi : regs ≤ i) (hlo : i < XB.mem6B) :
    rd (semXIR (extractorInput c π L).toArray makeIndex s).M i = rd s.M i := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I addressLog s
  let v := semXIR I (walkIR4 XB.mem6B (posL π.size)) u
  have hu : Inv u.M := inv_sem I address_static.1 hs
  have hv : Inv v.M := inv_sem I (wf_walkIR4 ..) hu
  have h5 := length_logEntries L
  rw [entries_length,← entryOff_length] at h5
  have he := tape_entries_end4 c π L (pL := posL π.size) rfl
  have hc : I.getD (posL π.size) 0 = toWord L.length :=
    (getD_toArray _ _).trans (tape_getD_posL4 c π L rfl)
  have hp := (offset_bound hd).1
  have ht := hd.2.2
  have hw : XB.mem6B + L.length + L.length < 2^64 := by unfold XB.mem6B; omega
  have hsz : u.M.size = s.M.size := size_sem ..
  have hvz : v.M.size = u.M.size := size_sem ..
  unfold mpwX at hz
  rw [(init_run c π L hd s hs).1,idxIR4,semXIR_seq,sort_frame I v hv (by omega) hc hi hlo hw
    (by omega),walk_frame I u hu (by omega) hc hi hlo (by omega) (by omega)]
  exact hframe I _ s address_static.2.1 i hi
end Lvm6.Balanced.Index

namespace Lvm6.Balanced.Index
open RecursionFast Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 450000
attribute [local irreducible] entryK storeM
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

/-- Strengthening of the pinned entry's LvmXRead1.cr_leaf_semN.
The exact byte count distinguishes absent leaves from zero-valued rows. -/
theorem leaf_exact (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {n : ℕ} {d0 : Digest}
    {p : ℕ} (hW : crWalkN n L d0 p 0 s.M) :
    ∃ ql < 2 ^ 64, ql = ((crRdN n L d0 p).getD []).length ∧ rd (semXIR (crTape c π L) (crLeaf bX pL) s).M crQe = toWord ql ∧
      ∀ t, crCpW (crTape c π L) (rd (semXIR (crTape c π L) (crLeaf bX pL) s).M crX) ql t =
        crLeafW (crRdN n L d0 p) t := by
  set I := crTape c π L with hI
  have hs := hM.1
  simp only [regs] at hs
  rw [crLeaf, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const crQe 0]) (by simp +decide only [WF]) hM
  have hQ0 : rd (semXIR I (.blk [.const crQe 0]) s).M crQe = toWord 0 := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crQe]; (clear * - hs; omega))
  have fr0 : ∀ r, r ≠ crQe → rd (semXIR I (.blk [.const crQe 0]) s).M r = rd s.M r :=
    fun r hr => by
      simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  have hXs0 : ∀ a < L.length, rd (semXIR I (.blk [.const crQe 0]) s).M (bX + a) = Xi a :=
    fun a ha => by rw [fr0 _ (by simp only [crQe, regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a ha]
  have hW0 : crWalkN n L d0 p 0 (semXIR I (.blk [.const crQe 0]) s).M := by
    unfold crWalkN at hW ⊢
    rw [fr0 crOk (by decide), fr0 rQ0 (by decide), fr0 rQ1 (by decide), fr0 rQ2 (by decide),
      fr0 rQ3 (by decide)]
    exact hW
  generalize semXIR I (.blk [.const crQe 0]) s = s0 at hM0 hQ0 hXs0 hW0
  have hs0 := hM0.1
  simp only [regs] at hs0
  rw [semXIR_ite]
  rcases hW0 with ⟨hOk, d, hT, hc⟩ | ⟨hOk, hc⟩
  · rw [hOk, ite_eq_right (by decide), semXIR_seq]
    have hrd : crRdN n L d0 p = (xFindA L d).map fun e => xQb e.1 := by
      rw [crRdN, hc]; rfl
    rw [hrd]
    obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := cr_look_spec hbX hbX2 hpL hD hX s0 hM0 hXs0 d hT
    have hQ1 := (lk5 crQe (by decide) (by decide)).trans hQ0
    generalize semXIR I (lookIR4 bX pL) s0 = s1 at lk1 lk2 lk3 lk4 hQ1
    have hs1 := lk4.1
    simp only [regs] at hs1
    rw [semXIR_ite]
    cases hk : ansIdx L d with
    | none =>
      rw [lk2 hk, ite_eq_left rfl, xFindA_none hk]
      refine ⟨0, by norm_num, rfl, hQ1, fun t => ?_⟩
      simp [crCpW_zero, crLeafW_none]
    | some k =>
      obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
      obtain ⟨hkL, hpre⟩ := xFindA_some hk
      rw [hfd, ite_eq_right (by decide), hpre, Option.map_some]
      have hxl := hD.posE_lt hkL
      have hsm := hD.small
      have hq := hD.hq _ (List.getElem_mem hkL)
      obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by (clear * - hb hkL hsm; omega))
        (by (clear * - hkL hxl hq; omega)) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2 hkL; omega)), hXs0 b hb, hxb])
      have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
      rw [semXIR_seq]
      generalize semXIR I (crGet bX) s1 = s2 at g1 g2 hM2
      have hs2 := hM2.1
      simp only [regs] at hs2
      refine ⟨L[k].1.size, hq, by simp [xQb], ?_, fun t => ?_⟩
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [crQe]; (clear * - hkL hs2; omega)), g2, cr_tp_len hD hkL, or_self_eval]
      · have e : rd (semXIR I (.blk [.op .or crQe crQn crQn]) s2).M crX =
            toWord (posE4 pL L k) := by
          simp only [semXIR, runPrims, List.foldl, Prim.run]
          rw [rd_set_ne (by decide), g1]
        rw [e, cr_cpW_entry hD hkL t]
  · rw [hOk, ite_eq_left rfl]
    have hrd : crRdN n L d0 p = none := by rw [crRdN, hc]; rfl
    rw [hrd]
    refine ⟨0, by norm_num, rfl, by
      show rd (runPrims [] s0.M) crQe = _
      rw [runPrims_nil, hQ0], fun t => ?_⟩
    rw [crCpW_zero, crLeafW_none]
end Lvm6.Balanced.Index

namespace Lvm6.Balanced.Index
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

theorem Same.branch {p i : Nat} {a b d e : XIR} (u : Same p a b) (v : Same p d e) :
    Same p (.ite i a d) (.ite i b e) := by
  intro wf nw I s hs hp
  rw [WF] at wf
  rw [Writes,not_or] at nw
  obtain ⟨eq,hb⟩ := u wf.1 nw.1 I s hs hp
  obtain ⟨eq',he⟩ := v wf.2 nw.2 I s hs hp
  rw [semXIR,semXIR,eq,eq']
  refine ⟨rfl,fun t h => ?_⟩
  rw [BoundsOk] at h ⊢
  split <;> rename_i hh
  · rw [ite_eq_left hh] at h; exact he t h
  · rw [ite_eq_right hh] at h; exact hb t h

/-- Search the answer-sorted index, taking the log count from the runtime
offset. The slot of the earliest entry breaks ties between equal answers. -/
def search : XIR := .seq (.seq (readCount rN)
  (.blk [.const rLo 0,.op .or rLn rN rN,.const rNB 64]))
  (.seq (.loopK rCB rNB 64 (bsBody4 XB.mem6B)) (foundIR4 XB.mem6B))

def node : XIR := .ite crOk (.seq search (.ite rFd (.seq (crGet XB.mem6B) (.seq (.blk crChkPs)
  (.ite crB (.seq (.blk crChildPs) crLd4) (.blk [.const crOk 0])))) (.blk [.const crOk 0])))
  (.blk [])

def leaf : XIR := .seq (.blk [.const crQe 0]) (.ite crOk (.seq search
  (.ite rFd (.seq (crGet XB.mem6B) (.blk [.op .or crQe crQn crQn])) (.blk []))) (.blk []))

def descend (n : Nat) : XIR := .seq (.loopK crHc crNH (toWord n) node) leaf
def fixed (p n : Nat) : XIR := .seq (.loopK crHc crNH (toWord n) (crNode XB.mem6B p))
  (crLeaf XB.mem6B p)

theorem search_same (p : Nat) : Same p search (lookIR4 XB.mem6B p) :=
  ((read_same p rN).seq (.refl _ _)).seq (.refl _ _)

theorem descend_same (p n : Nat) : Same p (descend n) (fixed p n) := by
  have a : Same p node (crNode XB.mem6B p) :=
    ((search_same p).seq (.refl _ _)).branch (.refl _ _)
  have b : Same p leaf (crLeaf XB.mem6B p) :=
    (Same.refl _ _).seq (((search_same p).seq (.refl _ _)).branch (.refl _ _))
  exact a.loop.seq b

theorem fixed_static (p n : Nat) : WF (fixed p n) ∧ ¬ Writes (fixed p n) 209 := by
  have hn := cr_look_nw XB.mem6B p (r := 209) (by decide)
  refine ⟨⟨⟨by decide,by decide,cr_node_nw (.inr (.inr rfl)),cr_wf_node⟩,cr_wf_leaf⟩,?_⟩
  simp +decide [fixed,crNode,crLeaf,crGet,crChkPs,crChildPs,crLd4,Writes,hn,
    crK,crAd,crX,crQn,crB,crTA,crOk,crQe,rQ0,rQ1,rQ2,rQ3,crHc]

theorem search_run (c : Digest) (π : Proof) (L : Log) (hd : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size))
    (hx : Sorted4 (posL π.size) (crTape c π L) L (fun j => rd s.M (XB.mem6B+j)))
    (d : Digest) (ht : [rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3] = packBytes d.toList) :
    let v := semXIR (crTape c π L) search s
    (∀ k, ansIdx L d = some k → ∃ j < L.length, rd v.M rLo = toWord j ∧
      rd v.M rFd = 1 ∧ rd s.M (XB.mem6B+j) = toWord (posE4 (posL π.size) L k)) ∧
    (ansIdx L d = none → rd v.M rFd = 0) ∧
    (∀ x, regs ≤ x → rd v.M x = rd s.M x) ∧ Inv v.M ∧
    (∀ r, 117 ≤ r → r < regs → rd v.M r = rd s.M r) := by
  have he := (search_same _ (cr_wf_look _ _) (cr_look_nw _ _ (by decide))
    (crTape c π L) s hs hp).1
  dsimp only
  rw [he]
  exact cr_look_spec (bX := XB.mem6B) (by decide) (by decide) (offset_bound hd).1
    ⟨rfl,hd.2.1,hd.2.2⟩ hx s hs (fun _ _ => rfl) d ht


/-- The caller supplies the position, root words, height and initial
success flag. The result is a masked tape slice, empty on erasure. -/
theorem descend_run (c : Digest) (π : Proof) (L : Log) (hd : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size))
    (hx : Sorted4 (posL π.size) (crTape c π L) L (fun j => rd s.M (XB.mem6B+j)))
    (d : Digest) (ht : [rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3] = packBytes d.toList)
    {n j : Nat} (hn : n < 64) (hj : j < 2^62) (hpos : rd s.M crP = toWord j)
    (hcount : rd s.M crNH = toWord n) (hok : rd s.M crOk = 1) :
    let I := crTape c π L
    let v := semXIR I (descend n) s
    ∃ ql < 2^64, ql = ((Merkle.rowAt L n d j).getD []).length ∧ rd v.M crQe = toWord ql ∧ ∀ t,
      crCpW I (rd v.M crX) ql t = crLeafW (Merkle.rowAt L n d j) t := by
  let I := crTape c π L
  let p := posL π.size
  let b := XB.mem6B
  let u : St := ⟨entryK crHc crNH (toWord n) s.M,s.o⟩
  have hd' : RdDom p c π L := ⟨rfl,hd.2.1,hd.2.2⟩
  have hv : Inv u.M := inv_entryK hs (by decide)
  have he (r : Nat) (h : crHc ≠ r) (g : cTmp ≠ r) : rd u.M r = rd s.M r :=
    entryK_frame _ h g
  have he' (a : Nat) : rd u.M (b+a) = rd s.M (b+a) :=
    he _ (by unfold b XB.mem6B crHc; omega) (by unfold b XB.mem6B cTmp; omega)
  have hc : rd u.M crHc = toWord n := entryK_count hs (by decide) (by decide) (by decide) hcount
  have hw : crWalkN n L d j n u.M := by
    refine Or.inl ⟨(he _ (by decide) (by decide)).trans hok,d,?_,rfl⟩
    rw [he rQ0 (by decide) (by decide),he rQ1 (by decide) (by decide),
      he rQ2 (by decide) (by decide),he rQ3 (by decide) (by decide)]
    exact ht
  obtain ⟨h1,h2,h3,_,_⟩ := cr_nodeLoopN (bX := b) (by decide) (by decide) (offset_bound hd).1
    hd' hx hj n u hn hv (fun a _ => he' a) ((he _ (by decide) (by decide)).trans hpos) hc hw
  have eq := (descend_same p n (fixed_static p n).1 (fixed_static p n).2 I s hs hp).1
  have loop : semXIR I (.loopK crHc crNH (toWord n) (crNode b p)) s =
      iterL (semXIR I (crNode b p)) crHc n u := by
    change iterL _ _ (rd u.M crHc).toNat u = _
    rw [hc,toNat_toWord (by omega)]
  dsimp only
  rw [eq,fixed,semXIR_seq,loop]
  exact leaf_exact (bX := b) (by decide) (by decide) (offset_bound hd).1 hd' hx _ h2
    (fun a _ => (h3 (b+a) (by unfold b XB.mem6B regs; omega)).trans (he' a)) h1

theorem search_static : WF search ∧ NoLoopT search ∧ hasOut search = false ∧
    ¬ Writes search crHc := by
  simp +decide [search,bsBody4,ansLtIR,cmpTWord,eqTWord,foundIR4,aposIR,ceil8Ps,readCount,
    WF,Writes,NoLoopT,rQ0,rQ1,rQ2,rQ3,rLo,rLn,rHf,rMd,rCB,rNB,rFd,rA,rN,rQL,
    rT2,rKc,rAd,rX,rPa,rKa,rG,rH,rF,crHc]

theorem descend_static (n : Nat) :
    WF (descend n) ∧ NoLoopT (descend n) ∧ hasOut (descend n) = false := by
  obtain ⟨hw,hl,ho,hn⟩ := search_static
  simp +decide [descend,node,leaf,crGet,crChkPs,crChildPs,crLd4,WF,Writes,hasOut,NoLoopT,
    hw,hl,ho,crK,crAd,crX,crQn,crB,crTA,crOk,crQe,rQ0,rQ1,rQ2,rQ3,crHc,crNH]
  exact hn

theorem descend_cost (n t : Nat) (hn : n < 64) :
    cost (descend n) t = 6509 + 6532*n := by
  have hc : cost search t = 6486 := by
    simp only [search,bsBody4,foundIR4,ansLtIR,cmpTWord,eqTWord,aposIR,ceil8Ps,readCount,cost,
      blkSteps,List.length_append,List.length_cons,List.length_nil]
    norm_num
  simp only [descend,node,leaf,crGet,crChkPs,crChildPs,crLd4,cost,hc,blkSteps,List.length_cons,
    List.length_nil,toNat_toWord (show n < 2^64 by omega)]
  norm_num
  omega

/-- On each authenticated opening the machine exposes the packed tagged
row, including the zero-padded last word, with zeros beyond the payload. -/
theorem descend_sample (c : Digest) (π : Proof) (L : Log) (hd : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size))
    (hx : Sorted4 (posL π.size) (crTape c π L) L (fun j => rd s.M (XB.mem6B+j)))
    (d : Digest) (ht : [rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3] = packBytes d.toList)
    {n j i w : Nat} (hn : n ≤ 24) (hpos : rd s.M crP = toWord j)
    (hcount : rd s.M crNH = toWord n) (hok : rd s.M crOk = 1)
    {M : Mem} {r : Nat × ByteArray} (hr : Merkle.Sample M L d i n w j r) :
    let I := crTape c π L
    let v := semXIR I (descend n) s
    rd v.M crQe = toWord (1+w) ∧ ∀ t,
      crCpW I (rd v.M crX) (1+w) t =
        (packBytes (xQb ((ByteArray.empty.push i.toUInt8) ++ r.2))).getD t 0 := by
  have hj := hr.1
  have hm := hr.2.2.2
  simp only [xLeafBytesG,Nat.sub_zero,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,
    List.getElem?_cons_zero,Option.bind_some] at hm
  have hrow : Merkle.rowAt L n d j = some (xQb ((ByteArray.empty.push i.toUInt8) ++ r.2)) := hm
  have hsmall : j < 2^62 := hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ql,_,hlen,he,hv⟩ := descend_run c π L hd s hs hp hx d ht (by omega) hsmall hpos hcount hok
  have hw : ql = 1+w := by
    rw [hlen,hrow]
    change (xQb ((ByteArray.empty.push i.toUInt8) ++ r.2)).length = _
    rw [xQb,← WitnessSending.size_eq_length,ByteArray.size_append,hr.2.2.1]
    rfl
  rw [hw] at he hv
  refine ⟨he,fun t => ?_⟩
  rw [hv,hrow]
  rfl

theorem descend_size (n : Nat) : sizeIR (descend n) = 450 := by
  simp only [descend,node,leaf,crGet,crChkPs,crChildPs,crLd4,search,bsBody4,foundIR4,
    ansLtIR,cmpTWord,eqTWord,aposIR,ceil8Ps,readCount,sizeIR,blkSteps,List.length_append,
    List.length_cons,List.length_nil]
  norm_num

theorem all_paths (t : Nat) :
    2^24 * cost (descend 24) t + 2^23 * cost (descend 23) t + 2^22 * cost (descend 22) t ≤ 2^43 := by
  rw [descend_cost _ _ (by decide),descend_cost _ _ (by decide),descend_cost _ _ (by decide)]
  decide
end Lvm6.Balanced.Index

namespace Lvm6.Balanced.Index
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB DomainLog
open Lvm6.Balanced.Wire (preOutput)
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

def indexedPrefix : XIR := .seq (build 3) makeIndex

theorem prefix_static : WF indexedPrefix ∧ hasOut indexedPrefix = false ∧ sizeIR indexedPrefix = 887 ∧
    ∀ t, cost indexedPrefix t = 2714 + t / 5 * 12324 := by
  obtain ⟨hb,ho,hz,hc⟩ := build_static 3
  obtain ⟨hi,hi',he,hh⟩ := init_static
  simp [indexedPrefix,WF,hasOut,sizeIR,cost,hb,ho,hz,hc,hi,hi',he,hh]
  omega

/-- At the same machine state, all three coordinate tables remain
available alongside the complete reverse index. -/
theorem ready (c : Digest) (π : Proof) (L : Log) (hd : W.InDomW c π L)
    (hn : (L.map Prod.fst).Nodup) :
    let I := extractorInput c π L
    let s := preOutput indexedPrefix I
    Inv s.M ∧ rd s.M 209 = toWord (posL π.size) ∧
    Sorted4 (posL π.size) I.toArray L (fun k => rd s.M (XB.mem6B+k)) ∧
    ∀ l j, l < 3 → j/4 < groups l →
      point s.M l j = (DomainLog.lookup L l (j/4)).map
        (fun e => Wire.le (Wire.bytes e.2) (8*(j%4)) 8) := by
  let I := extractorInput c π L
  let s := preOutput (build 3) I
  have hs : Inv s.M := inv_sem I.toArray (build_static 3).1 (initial_spec I).1
  have hz : XB.mem6B + mpwX * I.length ≤ s.M.size := by
    simp only [s,preOutput,size_sem,initSt_M,size_runPrims,Array.size_replicate,le_refl]
  refine ⟨inv_sem I.toArray init_static.1 hs,(init_run c π L hd s hs).2.1,
    init_sorted c π L hd s hs hz,?_⟩
  intro l j hl hj
  obtain ⟨h1,h2,h3⟩ := slot_bounds hl (lt_of_lt_of_le hj (groups_le _))
  have keep (m : Nat) (hm : m < 5) :
      rd (preOutput indexedPrefix I).M (DomainLog.slot l (j/4)+m) = rd s.M (DomainLog.slot l (j/4)+m) :=
    init_frame c π L hd s hs hz (by omega) (by omega)
  rw [← build_point c π L hd hn hl hj,point,keep 4 (by decide),keep (j%4) (by omega)]
  rfl

def indexed (body : XIR) : XIR := .seq makeIndex body

structure BodyOk (body : XIR) : Prop where
  wf : WF body
  silent : hasOut body = false
  bounds : ∀ c (π : Proof) (L : Log) (s : St), W.InDomW c π L →
    Inv s.M → XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length body
      (semXIR (extractorInput c π L).toArray indexedPrefix s)
  cost_le : ∀ t, cost body t + 27002916 ≤ 2^48 - 2^36 + 5534*t
  size_le : sizeIR body ≤ 587975

theorem indexed_ok {body : XIR} (h : BodyOk body) : SolverOk (indexed body) where
  wf := ⟨init_static.1,h.wf⟩
  silent := by rw [indexed,hasOut,init_static.2.1,h.silent]; rfl
  bounds c π L s hd hs hz :=
    ⟨(init_run c π L hd _ (inv_sem _ (build_static 3).1 hs)).2.2,h.bounds c π L s hd hs hz⟩
  cost_le t := by
    rw [indexed,cost,init_static.2.2.2]
    have := h.cost_le t
    omega
  size_le := by
    rw [indexed,sizeIR,init_static.2.2.1]
    have := h.size_le
    omega
end Lvm6.Balanced.Index

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Cert (DD)
open Lvm6.Balanced.Index (indexed BodyOk indexed_ok)
set_option autoImplicit false

theorem certificate_of_indexed (body : XIR) (ok : BodyOk body)
    (bound : CleanBound (indexed body) residual) :
    CertificateR XB.declared6B (candidate (extractWith (decoder (DomainLog.recovery (indexed body))))
      (extXU2C DD (decoder (DomainLog.recovery (indexed body))))) :=
  certificate_of_residual _ (indexed_ok ok) bound
end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Roots
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def word (l : Fin 3) : Nat := if l = 0 then 16 else if l = 1 then 736 else 858
def height (l : Fin 3) : Nat := if l = 0 then 24 else if l = 1 then 23 else 22
def width (l : Fin 3) : Nat := if l = 0 then 208 else 256
def root (f : Wire.Front) (l : Fin 3) : Digest :=
  if l = 0 then Wire.digest (f.msgs[2]?.getD .empty) 16
  else if l = 1 then Wire.digest (f.msgs[252]?.getD .empty) 96
  else Wire.digest (f.msgs[305]?.getD .empty) 64

theorem packed {vk c : Digest} {π : Proof} {f : Wire.Front} (l : Fin 3)
    (hd : Wire.decode vk c π = some f) :
    Wire.digest π (3 + 8*word l) = root f l := by
  obtain ⟨a,b,d⟩ := Wire.decoded_roots hd
  fin_cases l
  · exact a
  · exact b
  · exact d

def move (l : Fin 3) : List Prim :=
  [.op .or rQ0 212 212, .op .or rQ1 213 213, .op .or rQ2 214 214, .op .or rQ3 215 215,
    .const crNH (toWord (height l)), .const crOk 1]

def setup (l : Fin 3) : XIR := .seq (Header.load4 (5+word l)) (.blk (move l))
def read (l : Fin 3) : XIR := .seq (setup l) (Index.descend (height l))

theorem setup_static (l : Fin 3) : WF (setup l) ∧ Lo (setup l) ∧ NoLoopT (setup l) ∧
    hasOut (setup l) = false ∧ ¬ Writes (setup l) 209 ∧ ¬ Writes (setup l) crP := by
  refine ⟨⟨Header.wf_load4 _,?_⟩,⟨Header.lo_load4 _,?_⟩,?_⟩
  all_goals simp +decide [setup,Header.load4,Header.read3,Header.align,readAt,move,WF,Lo,NoLoopT,
    hasOut,Writes,Prim.dst,regs,rQ0,rQ1,rQ2,rQ3,crNH,crOk,rA,crP]

theorem setup_sem (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front) (l : Fin 3)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size)
    (s : St) (hs : Inv s.M) :
    let t := semXIR (extractorInput c π L).toArray (setup l) s
    [rd t.M rQ0,rd t.M rQ1,rd t.M rQ2,rd t.M rQ3] = packBytes (root f l).toList ∧
    rd t.M crNH = toWord (height l) ∧ rd t.M crOk = 1 := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I (Header.load4 (5+word l)) s
  have hw : word l ≤ 858 := by unfold word; split_ifs <;> decide
  obtain ⟨h,_,hz⟩ := Header.load4_sem I s hs.1 (k := 5+word l) (by omega)
  have he (i : Nat) (hi : i < 4) :
      rd u.M (212+i) = (packBytes (root f l).toList).getD i 0 := by
    rw [← packed l hd]
    exact (h i hi).trans (Header.proof_digest c π L (word l) i hi (by omega))
  have eq : [rd u.M 212,rd u.M 213,rd u.M 214,rd u.M 215] = packBytes (root f l).toList := by
    have H := packBytes_digest_length (root f l)
    change [rd u.M (212+0),rd u.M (212+1),rd u.M (212+2),rd u.M (212+3)] = _
    rw [he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide)]
    generalize packBytes (root f l).toList = xs at H ⊢
    obtain ⟨a,b,d,e,rfl⟩ := List.length_eq_four.mp H
    rfl
  dsimp only
  rw [setup,semXIR_seq,kc_blk_rd (by simp +decide [move,Prim.dst,rQ0,rQ1,rQ2,rQ3,crNH,crOk]) I u hz]
  simp +decide [move,kcEval,kcStep,upd,XOp.eval,rQ0,rQ1,rQ2,rQ3,crNH,crOk,eq]

theorem setup_keep (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (setup l) s
    Inv t.M ∧ rd t.M 209 = rd s.M 209 ∧ rd t.M crP = rd s.M crP ∧
    ∀ x, regs ≤ x → rd t.M x = rd s.M x := by
  obtain ⟨hw,hl,_,_,hp,hq⟩ := setup_static l
  exact ⟨inv_sem I hw hs,frame I _ s hw hs _ (by decide) hp,
    frame I _ s hw hs _ (by decide) hq,hframe I _ s hl⟩

theorem read_sample (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front) (l : Fin 3)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size))
    (hx : Sorted4 (posL π.size) (crTape c π L) L (fun k => rd s.M (XB.mem6B+k)))
    {j : Nat} (hpos : rd s.M crP = toWord j)
    {M : Mem} {r : Nat × ByteArray} (hr : Merkle.Sample M L (root f l) l.val (height l) (width l) j r) :
    let I := crTape c π L
    let v := semXIR I (read l) s
    rd v.M crQe = toWord (1+width l) ∧ ∀ t,
      crCpW I (rd v.M crX) (1+width l) t =
        (packBytes (xQb ((ByteArray.empty.push l.val.toUInt8) ++ r.2))).getD t 0 := by
  let I := crTape c π L
  let u := semXIR I (setup l) s
  obtain ⟨hi,he,hj,hk⟩ := setup_keep l I s hs
  obtain ⟨ht,hc,ho⟩ := setup_sem vk c π L f l hd hlen s hs
  have hx' : Sorted4 (posL π.size) I L (fun k => rd u.M (XB.mem6B+k)) := by
    have e : (fun k => rd u.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) :=
      funext fun k => hk _ (by unfold regs XB.mem6B; omega)
    rw [e]; exact hx
  exact Index.descend_sample c π L dom u hi (he.trans hp) hx' _ ht
    (by fin_cases l <;> decide) (hj.trans hpos) hc ho hr

theorem read_static (l : Fin 3) : WF (read l) ∧ NoLoopT (read l) ∧ hasOut (read l) = false := by
  obtain ⟨hw,_,hn,ho,_,_⟩ := setup_static l
  obtain ⟨dw,dn,dout⟩ := Index.descend_static (height l)
  exact ⟨⟨hw,dw⟩,⟨hn,dn⟩,by simp [read,hasOut,ho,dout]⟩

theorem setup_budget (l : Fin 3) (t : Nat) :
    sizeIR (setup l) = 83 ∧ cost (setup l) t = 83 := by
  simp [setup,Header.load4,Header.read3,Header.align,move,readAt,sizeIR,cost,blkSteps]

theorem read_budget (l : Fin 3) (t : Nat) :
    sizeIR (read l) = 534 ∧ cost (read l) t = 6593 + 6532*height l := by
  have hn : height l < 64 := by fin_cases l <;> decide
  rw [read,sizeIR,cost,(setup_budget l t).1,(setup_budget l t).2,Index.descend_size,Index.descend_cost _ _ hn]
  constructor <;> omega

theorem read_frame (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) :
    let v := semXIR I (read l) s
    Inv v.M ∧ rd v.M 209 = rd s.M 209 ∧ rd v.M crP = rd s.M crP ∧
    ∀ x, regs ≤ x → rd v.M x = rd s.M x := by
  have lo : LoK Index.search := by
    simp +decide [Index.search,bsBody4,ansLtIR,cmpTWord,eqTWord,foundIR4,aposIR,ceil8Ps,
      Index.readCount,LoK,rQ0,rQ1,rQ2,rQ3,rLo,rLn,rHf,rMd,rCB,rNB,rFd,rA,rN,rQL,
      rT2,rKc,rAd,rX,rPa,rKa,rG,rH,rF]
  have no (x : Nat) (hx : x = 209 ∨ x = crP) : ¬ Writes Index.search x := by
    rcases hx with rfl|rfl <;>
      simp +decide [Index.search,bsBody4,ansLtIR,cmpTWord,eqTWord,foundIR4,aposIR,ceil8Ps,
        Index.readCount,Writes,rQ0,rQ1,rQ2,rQ3,rLo,rLn,rHf,rMd,rCB,rNB,rFd,rA,rN,rQL,
        rT2,rKc,rAd,rX,rPa,rKa,rG,rH,rF,crP]
  have hl : LoK (Index.descend (height l)) := by
    simp +decide [Index.descend,Index.node,Index.leaf,crGet,crChkPs,crChildPs,crLd4,LoK,lo,
      crK,crAd,crX,crQn,crB,crTA,crOk,crQe,rQ0,rQ1,rQ2,rQ3,crHc]
  have nw (x : Nat) (hx : x = 209 ∨ x = crP) : ¬ Writes (Index.descend (height l)) x := by
    have := no x hx
    simp +decide [Index.descend,Index.node,Index.leaf,crGet,crChkPs,crChildPs,crLd4,Writes,this,
      Prim.dst,crK,crAd,crX,crQn,crB,crTA,crOk,crQe,rQ0,rQ1,rQ2,rQ3,crHc,cTmp]
    rcases hx with rfl|rfl <;> decide
  obtain ⟨hu,hp,hj,hk⟩ := setup_keep l I s hs
  have hw := (Index.descend_static (height l)).1
  exact ⟨inv_sem I hw hu,(frame I _ _ hw hu 209 (by decide) (nw _ (.inl rfl))).trans hp,
    (frame I _ _ hw hu crP (by decide) (nw _ (.inr rfl))).trans hj,
    fun x hi => (hframeK I _ _ hl x hi).trans (hk x hi)⟩
end Lvm6.Balanced.Roots

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
open Lvm6.Balanced.Roots (height width root)
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 10000

/-- The first byte is the level. Payload words start one byte into
the log entry and may cross a tape-word boundary. -/
def lanes (l : Fin 3) : Nat := if l = 0 then 26 else 32

def pull : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (pull n) (.seq (.blk [.const 183 (toWord (1+n)),.op .add 183 crX 183])
    (.input (150+n) 183))

def valid (l : Fin 3) : XIR := .blk [
    .const 183 (toWord (1+width l)),.op .eq 184 crQe 183,
    .const 183 255,.op .and 185 150 183,.const 183 (toWord l.val),
    .op .eq 185 185 183,.op .and 184 184 185]

def unpack : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (unpack n) (.blk [
    .const 183 (toWord 8),.op .shr (150+n) (150+n) 183,
    .const 183 (toWord 56),.op .shl 185 (151+n) 183,.op .or (150+n) (150+n) 185])

def parse (l : Fin 3) : XIR :=
  .seq (pull (lanes l+1)) (.seq (valid l) (unpack (lanes l)))

def load (l : Fin 3) : XIR := .seq (Roots.read l) (parse l)

def tape (I : Array Word) (x : Word) (k : Nat) := I.getD (x + toWord (1+k)).toNat 0

theorem pull_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    (n : Nat) (hn : n ≤ 33) (i : Nat) (hi : i ≠ 183) :
    rd (semXIR I (pull n) s).M i =
    if 150 ≤ i ∧ i < 150+n then tape I (rd s.M crX) (i-150) else rd s.M i := by
  induction n generalizing i with
  | zero => simp [pull,semXIR,runPrims]
  | succ n ih =>
    let t := semXIR I (pull n) s
    let a : List Prim := [.const 183 (toWord (1+n)),.op .add 183 crX 183]
    let u := semXIR I (.blk a) t
    have ht : regs ≤ t.M.size := by unfold t; rw [size_sem]; exact hs
    have hx : rd t.M crX = rd s.M crX := by simpa [t,crX] using ih (by omega) crX (by decide)
    have hu : rd u.M = upd (rd t.M) 183 (rd s.M crX + toWord (1+n)) := by
      unfold u
      rw [kc_blk_rd (by simp [a,Prim.dst,crX]) I t ht]
      funext j
      by_cases hj : j = 183 <;> simp [kcEval,a,kcStep,upd,XOp.eval,hx,hj,show crX ≠ 183 by decide]
    change rd (Prim.run u.M (.const (150+n) (I.getD (rd u.M 183).toNat 0))) i = _
    rw [rd_run_kcStep _ _ (by simp [Prim.dst,u,size_sem]; unfold regs at ht; omega),hu]
    have hu' : upd (rd t.M) 183 (rd s.M crX + toWord (1+n)) 183 = rd s.M crX + toWord (1+n) := by
      simp [upd]
    rw [hu']
    simp only [kcStep,upd,ite_eq_right hi,t,ih (by omega) i hi]
    split_ifs <;> first | rfl | omega | (unfold tape; congr 4; omega)
theorem pack1 (l : List UInt8) (k : Nat) :
    ((packBytes l).getD k 0 >>> 8) ||| ((packBytes l).getD (k+1) 0 <<< 56) =
    (packBytes (l.drop 1)).getD k 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
      kc_getLsbD_packBytes _ _ hz]
  conv_rhs => rw [List.getD_eq_getElem?_getD,List.getElem?_drop]
  by_cases h : z < 56
  · simp only [hz,h,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.or_false]
    rw [kc_getLsbD_packBytes _ _ (by omega),List.getD_eq_getElem?_getD,
        show 8*k+(8+z)/8 = 1+(8*k+z/8) by omega,show (8+z)%8=z%8 by omega]
  · rw [BitVec.getLsbD_of_ge _ (8+z) (by omega)]
    simp only [hz,h,decide_true,decide_false,Bool.not_false,Bool.true_and,Bool.false_or]
    rw [kc_getLsbD_packBytes _ _ (by omega),List.getD_eq_getElem?_getD,
        show 8*(k+1)+(z-56)/8 = 1+(8*k+z/8) by omega,show (z-56)%8=z%8 by omega]


theorem valid_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) (l : Fin 3) :
    let t := semXIR I (valid l) s
    rd t.M 184 = (if rd s.M crQe = toWord (1+width l) ∧
      rd s.M 150 &&& 255 = toWord l.val then 1 else 0) ∧
    ∀ i < 183, rd t.M i = rd s.M i := by
  dsimp only
  rw [valid,kc_blk_rd (by simp [Prim.dst]) I s hs]
  constructor
  · simp [kcEval,kcStep,upd,XOp.eval,crQe]
    split_ifs <;> simp_all
  · intro i hi
    simp [kcEval,kcStep,upd,show i ≠ 183 by omega,show i ≠ 184 by omega,show i ≠ 185 by omega]

theorem unpack_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) (n : Nat) (hn : n ≤ 32)
    (i : Nat) (hi : i ≠ 183) (hj : i ≠ 185) :
    rd (semXIR I (unpack n) s).M i =
      if 150 ≤ i ∧ i < 150+n then (rd s.M i >>> 8) ||| (rd s.M (i+1) <<< 56) else rd s.M i := by
  induction n generalizing i with
  | zero => simp [unpack,semXIR,runPrims]
  | succ n ih =>
    let t := semXIR I (unpack n) s
    have ht : regs ≤ t.M.size := by unfold t; rw [size_sem]; exact hs
    have h1 : rd t.M (150+n) = rd s.M (150+n) := by
      rw [ih (by omega) _ (by omega) (by omega),ite_eq_right (by omega)]
    have h2 : rd t.M (151+n) = rd s.M (151+n) := by
      rw [ih (by omega) _ (by omega) (by omega),ite_eq_right (by omega)]
    rw [unpack,semXIR_seq,kc_blk_rd (by simp [Prim.dst]; omega) I t ht]
    have hn2 : 151+n ≠ 183 := by omega
    have hn3 : 150+n ≠ 183 := by omega
    have hn4 : 150+n ≠ 185 := by omega
    by_cases h : i = 150+n
    · subst i
      rw [ite_eq_left (by omega),show 150+n+1=151+n by omega]
      simp [kcEval,kcStep,upd,XOp.eval,hn2,hn3,hn4,h1,h2,toWord]
    · have he : rd t.M i = _ := ih (by omega) i hi hj
      simp only [kcEval,List.foldl,kcStep,upd,ite_eq_right hi,ite_eq_right hj,ite_eq_right h,he]
      split_ifs <;> first | rfl | omega

theorem tag_word (l : Fin 3) (row : ByteArray) :
    (packBytes (xQb ((ByteArray.empty.push l.val.toUInt8) ++ row))).getD 0 0 &&& 255 =
      toWord l.val := by
  have he : xQb ((ByteArray.empty.push l.val.toUInt8) ++ row) = l.val.toUInt8 :: row.data.toList := by
    simp [xQb,ByteArray.data_append]
  rw [he,kc_packBytes_cons1,ite_eq_left rfl]
  generalize (packBytes row.data.toList).getD 0 0 = w
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft]
  by_cases h : z < 8
  · simp only [h,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.or_false]
    fin_cases l <;> interval_cases z <;> decide
  · have h255 : (255 : Word).getLsbD z = false := by
      change (BitVec.ofNat 64 255).getLsbD z = _
      rw [BitVec.getLsbD_ofNat,Nat.testBit_lt_two_pow (by
        exact lt_of_lt_of_le (by decide : 255 < 2^8) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    rw [h255,Bool.and_false,toWord,BitVec.getLsbD_ofNat,Nat.testBit_lt_two_pow (by
      exact lt_of_lt_of_le (by have := l.isLt; omega : l.val < 2^8) (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

theorem lane_bound (l : Fin 3) : lanes l ≤ 32 ∧ width l = 8*lanes l ∧ 0 < lanes l := by
  fin_cases l <;> decide

/-- 184 is the shape flag. On failure the data registers are ignored. -/
theorem parse_sem (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 3) :
    let v := semXIR I (parse l) s
    let atWord := tape I (rd s.M crX)
    rd v.M 184 = (if rd s.M crQe = toWord (1+width l) ∧
      atWord 0 &&& 255 = toWord l.val then 1 else 0) ∧
    ∀ k < lanes l, rd v.M (150+k) = (atWord k >>> 8) ||| (atWord (k+1) <<< 56) := by
  let u := semXIR I (pull (lanes l+1)) s
  let v := semXIR I (valid l) u
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs.1
  have hv : regs ≤ v.M.size := by unfold v; rw [size_sem]; exact hu
  obtain ⟨hl,_,_⟩ := lane_bound l
  have he (k : Nat) (hk : k ≤ lanes l) :
      rd u.M (150+k) = tape I (rd s.M crX) k := by
    rw [pull_sem I s hs.1 _ (by omega) _ (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  have hq : rd u.M crQe = rd s.M crQe := by
    rw [pull_sem I s hs.1 _ (by omega) _ (by decide),ite_eq_right (by unfold crQe; omega)]
  obtain ⟨ha,hb⟩ := valid_sem I u hu l
  have ht (k : Nat) (hk : k ≤ lanes l) : rd v.M (150+k) = tape I (rd s.M crX) k :=
    (hb _ (by omega)).trans (he k hk)
  dsimp only
  rw [parse,semXIR_seq,semXIR_seq]
  constructor
  · rw [unpack_sem I v hv _ hl _ (by decide) (by decide),ite_eq_right (by omega),
      ha,hq,show rd u.M 150 = _ from he 0 (by omega)]
  · intro k hk
    rw [unpack_sem I v hv _ hl _ (by omega) (by omega),ite_eq_left (by omega),
      ht k (by omega),Nat.add_assoc,ht (k+1) (by omega)]

theorem parse_row (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 3) (row : ByteArray)
    (hq : rd s.M crQe = toWord (1+width l))
    (hr : ∀ t, crCpW I (rd s.M crX) (1+width l) t =
      (packBytes (xQb ((ByteArray.empty.push l.val.toUInt8) ++ row))).getD t 0) :
    let v := semXIR I (parse l) s
    rd v.M 184 = 1 ∧ ∀ k < lanes l, rd v.M (150+k) = (packBytes row.data.toList).getD k 0 := by
  obtain ⟨ha,hb⟩ := parse_sem I s hs l
  have hw := (lane_bound l).2.1
  have he (k : Nat) (hk : k ≤ lanes l) :
      tape I (rd s.M crX) k = (packBytes (xQb ((ByteArray.empty.push l.val.toUInt8) ++ row))).getD k 0 := by
    rw [← hr,crCpW,ite_eq_left (by omega)]
    rfl
  refine ⟨?_,fun k hk => ?_⟩
  · rw [ha,hq,he 0 (by omega),tag_word,ite_eq_left (by simp)]
  · rw [hb k hk,he k (by omega),he (k+1) (by omega),pack1]
    simp [xQb,ByteArray.data_append]

theorem load_sample (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front) (l : Fin 3)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size))
    (hx : Sorted4 (posL π.size) (crTape c π L) L (fun k => rd s.M (XB.mem6B+k)))
    {j : Nat} (hpos : rd s.M crP = toWord j)
    {M : Mem} {r : Nat × ByteArray} (hr : Merkle.Sample M L (root f l) l.val (height l) (width l) j r) :
    let v := semXIR (crTape c π L) (load l) s
    rd v.M 184 = 1 ∧ ∀ k < lanes l, rd v.M (150+k) = (packBytes r.2.data.toList).getD k 0 := by
  obtain ⟨hq,ht⟩ := Roots.read_sample vk c π L f l hd hlen dom s hs hp hx hpos hr
  exact parse_row _ _ (inv_sem _ (Roots.read_static l).1 hs) l r.2 hq ht

def Local (p : XIR) : Prop :=
  WF p ∧ Lo p ∧ NoLoopT p ∧ hasOut p = false ∧ ¬ Writes p 209 ∧ ¬ Writes p crP

theorem pull_static (n : Nat) (hn : n ≤ 33) : Local (pull n) ∧ sizeIR (pull n) = 1+6*n ∧
    ∀ t, cost (pull n) t = 1+6*n := by
  induction n with
  | zero => simp [pull,Local,WF,Lo,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨⟨hw,hl,hn',ho,hp,hj⟩,hz,hc⟩ := ih (by omega)
    unfold crP at hj
    simp [pull,Local,WF,Lo,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,Prim.dst,regs,crP,
      hw,hl,hn',ho,hp,hj,hz,hc]
    omega

theorem unpack_static (n : Nat) (hn : n ≤ 32) : Local (unpack n) ∧ sizeIR (unpack n) = 1+10*n ∧
    ∀ t, cost (unpack n) t = 1+10*n := by
  induction n with
  | zero => simp [unpack,Local,WF,Lo,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨⟨hw,hl,hn',ho,hp,hj⟩,hz,hc⟩ := ih (by omega)
    unfold crP at hj
    simp [unpack,Local,WF,Lo,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,Prim.dst,regs,crP,
      hw,hl,hn',ho,hp,hj,hz,hc]
    omega

theorem parse_static (l : Fin 3) : Local (parse l) ∧ sizeIR (parse l) = 23+16*lanes l ∧
    ∀ t, cost (parse l) t = 23+16*lanes l := by
  have hn := (lane_bound l).1
  obtain ⟨⟨hw,hl,hn',ho,hp,hj⟩,hz,hc⟩ := pull_static (lanes l+1) (by omega)
  obtain ⟨⟨uw,ul,un,uo,up,uj⟩,uz,uc⟩ := unpack_static _ hn
  unfold crP at hj uj
  simp [parse,Local,valid,WF,Lo,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,Prim.dst,regs,crP,
    hw,hl,hn',ho,hp,hj,hz,hc,uw,ul,un,uo,up,uj,uz,uc]
  omega

theorem load_static (l : Fin 3) : WF (load l) ∧ NoLoopT (load l) ∧ hasOut (load l) = false ∧
    sizeIR (load l) = 558+16*lanes l ∧ ∀ t, cost (load l) t = 6617+6532*height l+16*lanes l := by
  obtain ⟨hw,hn,ho⟩ := Roots.read_static l
  obtain ⟨⟨uw,_,un,uo,_,_⟩,uz,uc⟩ := parse_static l
  refine ⟨⟨hw,uw⟩,⟨hn,un⟩,by simp [load,hasOut,ho,uo],?_,fun t => ?_⟩
  · rw [load,sizeIR,(Roots.read_budget l 0).1,uz]; omega
  · rw [load,cost,(Roots.read_budget l t).2,uc]; omega

theorem load_keep (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) :
    let v := semXIR I (load l) s
    Inv v.M ∧ rd v.M 209 = rd s.M 209 ∧ rd v.M crP = rd s.M crP ∧
    ∀ x, regs ≤ x → rd v.M x = rd s.M x := by
  obtain ⟨hw,hl,_,_,hp,hj⟩ := (parse_static l).1
  obtain ⟨hu,he,hk,hf⟩ := Roots.read_frame l I s hs
  exact ⟨inv_sem I hw hu,(frame I _ _ hw hu 209 (by decide) hp).trans he,
    (frame I _ _ hw hu crP (by decide) hj).trans hk,
    fun x hi => (hframe I _ _ hl x hi).trans (hf x hi)⟩


/-- The mask uses exactly the low byte of the first packed word. A
missing path has length zero and cannot pass this predicate. -/
def shape (l : Fin 3) (q : List UInt8) : Prop :=
  q.length = 1+width l ∧ ((packBytes q).getD 0 0 &&& 255) = toWord l.val

theorem load_any (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front) (l : Fin 3)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size))
    (hx : Sorted4 (posL π.size) (crTape c π L) L (fun k => rd s.M (XB.mem6B+k)))
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < 2^height l) :
    let q := (Merkle.rowAt L (height l) (root f l) j).getD []
    let v := semXIR (crTape c π L) (load l) s
    (rd v.M 184 = 1 ↔ shape l q) ∧ (¬ shape l q → rd v.M 184 = 0) ∧
    (shape l q → ∀ k < lanes l, rd v.M (150+k) = (packBytes (q.drop 1)).getD k 0) := by
  let I := crTape c π L
  let u := semXIR I (Roots.setup l) s
  let v := semXIR I (Roots.read l) s
  let q := (Merkle.rowAt L (height l) (root f l) j).getD []
  obtain ⟨hi,he,hj',hk⟩ := Roots.setup_keep l I s hs
  obtain ⟨ht,hc,ho⟩ := Roots.setup_sem vk c π L f l hd hlen s hs
  have hx' : Sorted4 (posL π.size) I L (fun k => rd u.M (XB.mem6B+k)) := by
    have e : (fun k => rd u.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) :=
      funext fun k => hk _ (by unfold regs XB.mem6B; omega)
    rw [e]; exact hx
  have hn : height l < 62 := by fin_cases l <;> decide
  obtain ⟨ql,hql,hq,hl,hr⟩ := Index.descend_run c π L dom u hi (he.trans hp) hx' _ ht
    (by omega) (hj.trans_le (Nat.pow_le_pow_right (by decide) hn.le)) (hj'.trans hpos) hc ho
  change ql = q.length at hq
  change rd v.M crQe = toWord ql at hl
  change ∀ t, crCpW I (rd v.M crX) ql t = (packBytes q).getD t 0 at hr
  have hv : Inv v.M := inv_sem I (Roots.read_static l).1 hs
  obtain ⟨ha,hb⟩ := parse_sem I v hv l
  have hw : 1 + width l < 2^64 := by fin_cases l <;> decide
  have eq : rd v.M crQe = toWord (1+width l) ↔ q.length = 1+width l := by
    rw [hl,hq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rwa [toNat_toWord (by omega),toNat_toWord hw] at this
    · intro e; rw [e]
  have payload (h : q.length = 1+width l) (k : Nat) (hk : k ≤ lanes l) :
      tape I (rd v.M crX) k = (packBytes q).getD k 0 := by
    have := (lane_bound l).2.1
    rw [← hr,crCpW,ite_eq_left (by omega)]
    rfl
  change (rd (semXIR I (parse l) v).M 184 = 1 ↔ shape l q) ∧
    (¬ shape l q → rd (semXIR I (parse l) v).M 184 = 0) ∧
    (shape l q → ∀ k < lanes l, rd (semXIR I (parse l) v).M (150+k) = (packBytes (q.drop 1)).getD k 0)
  rw [ha]
  by_cases h : q.length = 1+width l
  · rw [payload h 0 (by omega)]
    have e := eq.mpr h
    refine ⟨by simp [e,shape,h],by simp [e,shape,h],?_⟩
    intro _ k hk
    rw [hb k hk,payload h k (by omega),payload h (k+1) (by omega),pack1]
  · simp [shape,h,mt eq.mp h]


/-- 186 holds the coordinate and 187 the group's presence word. The
shape flag and the unpacked lanes are preserved. -/
def addresses (l : Fin 3) : List Prim :=
  [.const 188 (toWord 4),.op .divu 189 crP 188,.op .remu 190 crP 188,
   .const 191 (toWord 5),.op .mul 189 191 189,.const 191 (toWord (DomainLog.base l.val)),
   .op .add 189 191 189,.op .add 190 189 190,.op .add 189 189 188]

def coordinate (l : Fin 3) : XIR := .seq (.blk (addresses l)) (.seq (.load 186 190) (.load 187 189))
def gather (l : Fin 3) : XIR := .seq (load l) (coordinate l)

theorem address_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < 2^64) :
    let v := semXIR I (.blk (addresses l)) s
    rd v.M 190 = toWord (DomainLog.slot l.val (j/4)+j%4) ∧
    rd v.M 189 = toWord (DomainLog.slot l.val (j/4)+4) := by
  dsimp only
  rw [kc_blk_rd (by simp [addresses,Prim.dst]) I s hs.1]
  simp [addresses,kcEval,kcStep,upd,show crP ≠ 188 by decide,show crP ≠ 189 by decide,
    hpos,divu_toWord hj (by decide : 4 < 2^64),remu_toWord hj (by decide : 4 < 2^64),
    mul_toWord,add_toWord,DomainLog.slot]

theorem coord_static (l : Fin 3) : Local (coordinate l) ∧ sizeIR (coordinate l) = 21 ∧
    ∀ t, cost (coordinate l) t = 21 := by
  simp [coordinate,addresses,Local,WF,Lo,NoLoopT,hasOut,Writes,Prim.dst,regs,crP,sizeIR,cost,blkSteps]

theorem coord_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < 2^height l) :
    let v := semXIR I (coordinate l) s
    (if (rd v.M 187).toNat = 1 then some (rd v.M 186).toNat else none) = DomainLog.point s.M l.val j ∧
    ∀ k < 186, rd v.M k = rd s.M k := by
  let u := semXIR I (.blk (addresses l)) s
  have hw := (coord_static l).1.1
  have hl := (coord_static l).1.2.1
  have hu : Inv u.M := inv_sem I hw.1 hs
  have hn : height l ≤ 24 := by fin_cases l <;> decide
  have hsmall := hj.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  obtain ⟨ha,hb⟩ := address_sem l I s hs hpos (by omega)
  obtain ⟨h1,h2,h3⟩ := DomainLog.slot_bounds l.isLt (show j/4 < 2^22 by omega)
  unfold XB.mem6B at h3
  obtain ⟨hx,hf,ht⟩ := load_sem I u hu (d := 186) (by decide) (by decide) ha (by omega)
  obtain ⟨hy,hg,_⟩ := load_sem I _ ht (d := 187) (by decide) (by decide)
    ((hf 189 (by decide)).trans hb) (by omega)
  dsimp only
  constructor
  · rw [coordinate,semXIR_seq,semXIR_seq,hy,hg 186 (by decide),hx,
      hf _ (by unfold regs at h1; omega),hframe I _ s hl.1 _ (by omega),hframe I _ s hl.1 _ (by omega)]
    rfl
  · intro k hk
    exact frame I _ s hw hs k (by unfold regs; omega) (by
      simp [coordinate,addresses,Writes,Prim.dst]; omega)

theorem gather_static (l : Fin 3) : WF (gather l) ∧ NoLoopT (gather l) ∧ hasOut (gather l) = false ∧
    sizeIR (gather l) = 580+16*lanes l ∧ ∀ t, cost (gather l) t = 6639+6532*height l+16*lanes l := by
  obtain ⟨hw,hn,ho,hz,hc⟩ := load_static l
  obtain ⟨⟨uw,_,un,uo,_,_⟩,uz,uc⟩ := coord_static l
  refine ⟨⟨hw,uw⟩,⟨hn,un⟩,by simp [gather,hasOut,ho,uo],?_,fun t => ?_⟩
  · rw [gather,sizeIR,hz,uz]; omega
  · rw [gather,cost,hc,uc]; omega

theorem gather_keep (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) :
    let v := semXIR I (gather l) s
    Inv v.M ∧ rd v.M 209 = rd s.M 209 ∧ rd v.M crP = rd s.M crP ∧
    ∀ x, regs ≤ x → rd v.M x = rd s.M x := by
  obtain ⟨hw,hl,_,_,hp,hj⟩ := (coord_static l).1
  obtain ⟨hu,he,hk,hf⟩ := load_keep l I s hs
  exact ⟨inv_sem I hw hu,(frame I _ _ hw hu 209 (by decide) hp).trans he,
    (frame I _ _ hw hu crP (by decide) hj).trans hk,
    fun x hi => (hframe I _ _ hl x hi).trans (hf x hi)⟩

theorem gather_any (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front) (l : Fin 3)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size))
    (hx : Sorted4 (posL π.size) (crTape c π L) L (fun k => rd s.M (XB.mem6B+k)))
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < 2^height l) :
    let q := (Merkle.rowAt L (height l) (root f l) j).getD []
    let v := semXIR (crTape c π L) (gather l) s
    (if (rd v.M 187).toNat = 1 then some (rd v.M 186).toNat else none) = DomainLog.point s.M l.val j ∧
    (rd v.M 184 = 1 ↔ shape l q) ∧ (¬ shape l q → rd v.M 184 = 0) ∧
    (shape l q → ∀ k < lanes l, rd v.M (150+k) = (packBytes (q.drop 1)).getD k 0) := by
  let I := crTape c π L
  let u := semXIR I (load l) s
  obtain ⟨hu,_,hj',hf⟩ := load_keep l I s hs
  obtain ⟨he,hk⟩ := coord_sem l I u hu (hj'.trans hpos) hj
  obtain ⟨ha,hb,hc⟩ := load_any vk c π L f l hd hlen dom s hs hp hx hpos hj
  have hn : height l ≤ 24 := by fin_cases l <;> decide
  have hsmall := hj.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlo := (DomainLog.slot_bounds l.isLt (show j/4 < 2^22 by omega)).1
  have hpt : DomainLog.point u.M l.val j = DomainLog.point s.M l.val j := by
    unfold DomainLog.point
    rw [hf _ (by omega),hf _ (by omega)]
  dsimp only
  rw [gather,semXIR_seq,hk 184 (by decide)]
  refine ⟨he.trans hpt,ha,hb,fun h k hkl => ?_⟩
  have := (lane_bound l).1
  exact (hk _ (by omega)).trans (hc h k hkl)

theorem gather_budget (t : Nat) :
    2^height 0 * cost (gather 0) t + 2^height 1 * cost (gather 1) t +
      2^height 2 * cost (gather 2) t < 2^43 := by
  rw [(gather_static 0).2.2.2.2 t,(gather_static 1).2.2.2.2 t,(gather_static 2).2.2.2.2 t]
  decide
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
open Lvm6.Balanced.Roots (height root)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
def touches (i : Nat) : XIR → Bool
  | .blk ps => ps.any (fun p => p.dst == i)
  | .load d _ | .input d _ => i == d
  | .store _ _ => i == cTmp
  | .out _ => false
  | .seq p q | .ite _ p q => touches i p || touches i q
  | .loopK c _ _ b => i == c || i == cTmp || touches i b
  | .loopT c _ _ b => i == c || touches i b

theorem touches_spec (i : Nat) (p : XIR) : Writes p i ↔ touches i p = true := by
  induction p <;> simp_all [Writes,touches,List.any_eq_true,or_assoc]


def beginScan (l : Fin 3) : XIR := .blk [.const crP 0,.const 197 (toWord (2^height l))]
def advance : XIR := .blk [.op .add crP crP cOne]
def step (l : Fin 3) (takeRow : XIR) : XIR := .seq (gather l) (.seq takeRow advance)
def scanRows (l : Fin 3) (takeRow : XIR) : XIR :=
  .seq (beginScan l) (.loopK 196 197 (toWord (2^height l)) (step l takeRow))

theorem count_lt (l : Fin 3) : 2^height l < 2^64 := by fin_cases l <;> decide

theorem scan_static (l : Fin 3) (a : XIR) (ha : WF a) (hn : NoLoopT a)
    (ho : hasOut a = false) (hc : ¬ Writes a 196) :
    WF (scanRows l a) ∧ NoLoopT (scanRows l a) ∧ hasOut (scanRows l a) = false ∧
    sizeIR (scanRows l a) = 598+16*lanes l+sizeIR a ∧
    ∀ t, cost (scanRows l a) t = 12+2^height l*(6645+6532*height l+16*lanes l+cost a t) := by
  obtain ⟨hw,hl,hout,hz,ht⟩ := gather_static l
  have hg : ¬ Writes (gather l) 196 := by rw [touches_spec]; fin_cases l <;> decide
  refine ⟨?_,?_,?_,?_,fun t => ?_⟩
  · simp +decide [scanRows,beginScan,step,advance,WF,Writes,Prim.dst,hw,hg,ha,hc,crP]
  · simp [scanRows,beginScan,step,advance,NoLoopT,hl,hn]
  · simp [scanRows,beginScan,step,advance,hasOut,hout,ho]
  · simp [scanRows,beginScan,step,advance,sizeIR,blkSteps,hz]; omega
  · simp [scanRows,beginScan,step,advance,cost,blkSteps,ht,toNat_toWord (count_lt l)]
    ring

/-- State seen by the consumer before the cursor advances. -/
def Observed (L : Log) (f : Wire.Front) (l : Fin 3) (M : Mem) (j : Nat) (v : St) : Prop :=
  let q := (Merkle.rowAt L (height l) (root f l) j).getD []
  (if (rd v.M 187).toNat = 1 then some (rd v.M 186).toNat else none) = DomainLog.point M l.val j ∧
  (rd v.M 184 = 1 ↔ shape l q) ∧ (¬ shape l q → rd v.M 184 = 0) ∧
  (shape l q → ∀ k < lanes l, rd v.M (150+k) = (packBytes (q.drop 1)).getD k 0)

theorem advance_sem (I : Array Word) (s : St) (hs : Inv s.M) {j : Nat}
    (hj : rd s.M crP = toWord j) :
    let v := decS 196 (semXIR I advance s)
    Inv v.M ∧ rd v.M crP = toWord (j+1) ∧
    ∀ k, k < regs → k ≠ 196 → k ≠ crP → rd v.M k = rd s.M k := by
  have hw : WF advance := by simp [advance,WF,Prim.dst,crP]
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_decS (inv_sem I hw hs) (by decide),?_,?_⟩
  · rw [rd_decS (by decide),advance,kc_blk_rd (by simp [Prim.dst,crP]) I s hs.1]
    simp [kcEval,kcStep,upd,XOp.eval,hj,hone,toWord_add]
  · intro k hr he hk
    rw [rd_decS (Ne.symm he)]
    exact frame I _ s hw hs k hr (by simp [advance,Writes,Prim.dst,Ne.symm hk])

/-- The scan reserves the log offset and the heap for state carried
between iterations. The consumer may update the heap. -/
def Stable (P : Nat → Mem → Prop) : Prop :=
  ∀ j M N, P j M → N.size = M.size → rd N 209 = rd M 209 →
    (∀ k, regs ≤ k → rd N k = rd M k) → P j N

theorem scan_run (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front) (l : Fin 3)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (a : XIR) (ha : WF a) (hc : ¬ Writes a crP)
    (P : Nat → Mem → Prop) (stable : Stable P)
    (index : ∀ j M, j < 2^height l → P j M → rd M 209 = toWord (posL π.size) ∧
      Sorted4 (posL π.size) (crTape c π L) L (fun k => rd M (XB.mem6B+k)))
    (consume : ∀ j (v : St), j < 2^height l → Inv v.M → P j v.M → rd v.M crP = toWord j →
      Observed L f l v.M j v → P (j+1) (semXIR (crTape c π L) a v).M)
    (s : St) (hs : Inv s.M) (h0 : P 0 s.M) :
    let v := semXIR (crTape c π L) (scanRows l a) s
    Inv v.M ∧ P (2^height l) v.M ∧ rd v.M crP = toWord (2^height l) := by
  let I := crTape c π L
  let u := semXIR I (beginScan l) s
  have hw : WF (beginScan l) := by simp [beginScan,WF,Prim.dst,crP]
  have hu : Inv u.M := inv_sem I hw hs
  have hu' : rd u.M 197 = toWord (2^height l) ∧ rd u.M crP = toWord 0 := by
    unfold u beginScan
    rw [kc_blk_rd (by simp [Prim.dst,crP]) I s hs.1]
    simp [kcEval,kcStep,upd,crP,toWord_zero']
  let Q : Nat → St → Prop := fun j v => Inv v.M ∧ P j v.M ∧ rd v.M crP = toWord j
  change Q (2^height l) (semXIR I (scanRows l a) s)
  rw [scanRows,semXIR_seq]
  refine loopK_run I (c := 196) (n := 197) (step l a) Q u hu (by decide)
    (by decide) (by decide) hu'.1 (count_lt l) ?_ ?_
  · dsimp only [Q]
    refine ⟨inv_entryK hu (by decide),stable 0 s.M (entryK 196 197 (toWord (2^height l)) u.M) h0 (by simp [u]) ?_ ?_,?_⟩
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (2^height l)) u.M (by decide) (by decide)).trans
        (frame I _ s hw hs 209 (by decide) (by simp [beginScan,Writes,Prim.dst,crP]))
    · intro k hk
      unfold regs at hk
      exact (entryK_frame (c := 196) (n := 197) (K := toWord (2^height l)) u.M (by omega) (by unfold cTmp; omega)).trans
        (hframe I (beginScan l) s (by simp [beginScan,Lo,Prim.dst,crP,regs]) k hk)
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (2^height l)) u.M (by decide) (by decide)).trans hu'.2
  · intro j w hj hq
    dsimp only [Q] at hq ⊢
    obtain ⟨hi,hp,hpos⟩ := hq
    rw [step,semXIR_seq,semXIR_seq]
    obtain ⟨hoff,hx⟩ := index j w.M hj hp
    let v := semXIR I (gather l) w
    obtain ⟨hv,he,hj',hf⟩ := gather_keep l I w hi
    have hvp : P j v.M := stable j _ _ hp (size_sem I (gather l) w) he hf
    have hvj : rd v.M crP = toWord j := hj'.trans hpos
    have hpt : DomainLog.point v.M l.val j = DomainLog.point w.M l.val j := by
      have hn : height l ≤ 24 := by fin_cases l <;> decide
      have hsmall := hj.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
      have hlo := (DomainLog.slot_bounds l.isLt (show j/4 < 2^22 by omega)).1
      unfold DomainLog.point
      rw [hf _ (by omega),hf _ (by omega)]
    have obs : Observed L f l v.M j v := by
      unfold Observed
      rw [hpt]
      exact gather_any vk c π L f l hd hlen dom w hi hoff hx hpos hj
    have hnext := consume j v hj hv hvp hvj obs
    let z := semXIR I a v
    have hz : Inv z.M := inv_sem I ha hv
    have hzj : rd z.M crP = toWord j := (frame I _ v ha hv crP (by decide) hc).trans hvj
    obtain ⟨hi',hj'',hk⟩ := advance_sem I z hz hzj
    change Inv (decS 196 (semXIR I advance z)).M ∧ P (j+1) (decS 196 (semXIR I advance z)).M ∧ rd (decS 196 (semXIR I advance z)).M crP = toWord (j+1)
    refine ⟨hi',stable (j+1) z.M (decS 196 (semXIR I advance z)).M hnext (by simp) (hk 209 (by decide) (by decide) (by decide)) ?_,hj''⟩
    intro k hkr
    unfold regs at hkr
    exact (rd_decS (c := 196) (i := k) (by omega) (semXIR I advance z)).trans (hframe I advance z (by simp [advance,Lo,Prim.dst,crP,regs]) k hkr)
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Count, followed by coordinates. Positions start after the last
possible coordinate. The same scratch area is reused for each level. -/
def countAddr : Nat := 2^33
def coords : Nat := countAddr + 1
def positions : Nat := coords + 65554
def quota (l : Fin 3) : Nat := if l = 0 then 65554 else if l = 1 then 4108 else 268

theorem quota_bound (l : Fin 3) : quota l ≤ 65554 := by fin_cases l <;> decide

def seekInit : XIR := .seq (.blk [.const 200 (toWord coords),.const 201 0,
    .const 203 (toWord countAddr)]) (.load 199 203)
def seekBody : XIR := .seq (.load 202 200) (.blk [
    .op .eq 202 202 186,.op .or 201 201 202,.op .add 200 200 cOne])
def seek (l : Fin 3) : XIR :=
  .seq seekInit (.loopK 198 199 (toWord (quota l)) seekBody)

theorem seek_static (l : Fin 3) : WF (seek l) ∧ NoLoopT (seek l) ∧ hasOut (seek l) = false ∧
    LoK (seek l) ∧ sizeIR (seek l) = 26 ∧ ∀ t, cost (seek l) t = 16+10*quota l := by
  have h : quota l < 2^64 := by have := quota_bound l; omega
  simp +decide [seek,seekInit,seekBody,WF,Writes,NoLoopT,hasOut,LoK,
    sizeIR,cost,blkSteps,toNat_toWord h]
  omega

theorem seek_count (M : Mem) (hs : Inv M) {n k : Nat} (hn : rd M 199 = toWord n)
    (hk : n ≤ k) (hb : k < 2^64) :
    (rd (entryK 198 199 (toWord k) M) 198).toNat = n := by
  have hm := hs.1
  unfold regs at hm
  rcases hk.eq_or_lt with rfl|hlt
  · rw [entryK_count hs (by decide) (by decide) (by decide) hn,toNat_toWord hb]
  unfold entryK
  dsimp only
  rw [rd_set_ne (by decide : 198 ≠ 199),hn,rd_set_self (j := 198) (by omega)]
  have he : XOp.ltu.eval (toWord n) (toWord k) = 1 := by
    simp [XOp.eval,BitVec.lt_def,toNat_toWord (hlt.trans hb),toNat_toWord hb,hlt]
  rw [he,rd_set_self (by simp [cTmp]; omega),ite_eq_right (by decide),
    rd_set_self (by simp; omega),rd_set_ne (by decide : cTmp ≠ 199),
    rd_set_ne (by decide : 198 ≠ 199),hn]
  simp [XOp.eval,toNat_toWord (hlt.trans hb)]

def Seen (M : Mem) (x : Word) (n : Nat) : Prop := ∃ i < n, rd M (coords+i) = x

theorem seen_succ (M : Mem) (x : Word) (n : Nat) :
    Seen M x (n+1) ↔ Seen M x n ∨ rd M (coords+n) = x := by
  unfold Seen
  exact Nat.exists_lt_succ_right

theorem seek_step (I : Array Word) (s : St) (hs : Inv s.M) {j : Nat} (hj : j ≤ 65554)
    (hp : rd s.M 200 = toWord (coords+j)) :
    let v := decS 198 (semXIR I seekBody s)
    Inv v.M ∧ rd v.M 200 = toWord (coords+(j+1)) ∧
    rd v.M 201 = (rd s.M 201 ||| (if rd s.M (coords+j) = rd s.M 186 then 1 else 0)) ∧
    ∀ i, i ≠ 198 → i ≠ 200 → i ≠ 201 → i ≠ 202 → rd v.M i = rd s.M i := by
  have hw : WF seekBody := by simp [seekBody,WF,Prim.dst]
  let u := semXIR I (.load 202 200) s
  obtain ⟨hl,hf,hu⟩ := load_sem I s hs (d := 202) (by decide) (by decide) hp
    (by unfold coords countAddr; omega)
  change rd u.M 202 = _ at hl
  change ∀ i, i ≠ 202 → rd u.M i = rd s.M i at hf
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_decS (inv_sem I hw hs) (by decide),?_,?_,?_⟩
  · rw [rd_decS (by decide),seekBody,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I u hu.1]
    simp [kcEval,kcStep,upd,hf 200 (by decide),hf cOne (by decide),hp,hone,show cOne ≠ 201 by decide,show cOne ≠ 202 by decide,add_toWord,Nat.add_assoc]
  · rw [rd_decS (by decide),seekBody,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I u hu.1]
    simp [kcEval,kcStep,upd,XOp.eval,hl,hf 186 (by decide),hf 201 (by decide)]
  · intro i hi h1 h2 h3
    rw [rd_decS (Ne.symm hi)]
    by_cases hr : i < regs
    · exact frame I _ s hw hs i hr (by simp [seekBody,Writes,Prim.dst]; omega)
    · exact hframe I _ s (by simp [seekBody,Lo,Prim.dst,regs]) i (by omega)

def SeekInv (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 200 = toWord (coords+j) ∧ rd v.M 186 = rd M 186 ∧
  (∀ i, rd v.M (coords+i) = rd M (coords+i)) ∧
  (rd v.M 201 = 0 ↔ ¬ Seen M (rd M 186) j)

theorem seek_next (I : Array Word) (M : Mem) (j : Nat) (s : St) (hj : j ≤ 65554)
    (h : SeekInv M j s) : SeekInv M (j+1) (decS 198 (semXIR I seekBody s)) := by
  obtain ⟨hs,hp,hx,hf,hb⟩ := h
  obtain ⟨hi,ha,ho,hk⟩ := seek_step I s hs hj hp
  refine ⟨hi,ha,(hk 186 (by decide) (by decide) (by decide) (by decide)).trans hx,?_,?_⟩
  · intro i
    unfold coords countAddr
    exact (hk _ (by omega) (by omega) (by omega) (by omega)).trans (hf i)
  · rw [ho,hf,hx,seen_succ]
    by_cases he : rd M (coords+j) = rd M 186
    · simp [he]
    · simpa [he] using hb

theorem seek_start (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 3) :
    let u := semXIR I seekInit s
    Inv u.M ∧ rd u.M 199 = rd s.M countAddr ∧
      SeekInv s.M 0 ⟨entryK 198 199 (toWord (quota l)) u.M,u.o⟩ := by
  let p : List Prim := [.const 200 (toWord coords),.const 201 0,.const 203 (toWord countAddr)]
  let v := semXIR I (.blk p) s
  have hv : Inv v.M := inv_sem I (by simp [p,WF,Prim.dst]) hs
  have hr : rd v.M = kcEval p (rd s.M) := kc_blk_rd (by simp [p,Prim.dst]) I s hs.1
  have ha : rd v.M 203 = toWord countAddr := by rw [hr]; simp [p,kcEval,kcStep,upd]
  obtain ⟨hn,hf,hu⟩ := load_sem I v hv (d := 199) (by decide) (by decide) ha (by decide)
  dsimp only [seekInit,semXIR_seq,SeekInv]
  refine ⟨hu,hn.trans ?_,inv_entryK hu (by decide),?_,?_,?_,?_⟩
  · rw [hr]; simp [p,kcEval,kcStep,upd,countAddr]
  · rw [entryK_frame _ (by decide) (by decide),hf _ (by decide),hr]
    simp [p,kcEval,kcStep,upd]
  · rw [entryK_frame _ (by decide) (by decide),hf _ (by decide),hr]
    simp [p,kcEval,kcStep,upd]
  · intro i
    have h : regs ≤ coords+i := by unfold coords countAddr regs; omega
    have hb : 256 ≤ coords+i := h
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega),hf _ (by omega)]
    exact hframe I (.blk p) s (by simp [p,Lo,Prim.dst,regs]) _ h
  · rw [entryK_frame _ (by decide) (by decide),hf _ (by decide),hr]
    simp [p,kcEval,kcStep,upd,Seen]

theorem seek_sem (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 3)
    {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota l) :
    let v := semXIR I (seek l) s
    SeekInv s.M n v ∧ rd v.M 199 = toWord n ∧
    (∀ i, regs ≤ i → rd v.M i = rd s.M i) ∧
    (∀ i < 198, i ≠ cTmp → rd v.M i = rd s.M i) ∧ rd v.M 209 = rd s.M 209 := by
  obtain ⟨hw,_,_,hl,_⟩ := seek_static l
  obtain ⟨hu,he,h0⟩ := seek_start I s hs l
  have hb := quota_bound l
  let u := semXIR I seekInit s
  have hc' : rd u.M 199 = toWord n := he.trans hc
  refine ⟨?_,?_,hframeK I _ s hl,?_,?_⟩
  · rw [seek,semXIR_seq,semXIR,seek_count _ hu hc' hn (by omega)]
    have step' : ∀ j v, j < n → SeekInv s.M j v →
        SeekInv s.M (j+1) (decS 198 (semXIR I seekBody v)) :=
      fun j v hj hh => seek_next I _ j v (by omega) hh
    simpa only [Nat.zero_add] using iterL_ind (SeekInv s.M) step' n 0 _ (by omega) h0
  · rw [seek,semXIR_seq]
    exact (frame I _ u hw.2 hu 199 (by decide)
      (by simp [seekBody,Writes,Prim.dst,cTmp])).trans hc'
  · intro i hi ht
    exact frame I _ s hw hs i (by unfold regs; omega) (by
      simp [seek,seekInit,seekBody,Writes,Prim.dst,ht]; omega)
  · exact frame I _ s hw hs 209 (by decide) (by simp [seek,seekInit,seekBody,Writes,Prim.dst,cTmp])
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def savePrep : List Prim :=
  [.const 204 (toWord countAddr),.const 205 (toWord positions),
   .op .add 205 205 199,.op .add 206 199 cOne]
def save : XIR := .seq (.blk savePrep)
  (.seq (.store 200 186) (.seq (.store 205 crP) (.store 204 206)))
def room (l : Fin 3) : XIR := .blk [.const 207 (toWord (quota l)),.op .ltu 207 199 207]
def retain (l : Fin 3) : XIR := .seq (seek l) (.seq (room l)
  (.ite 201 (.blk []) (.ite 207 save (.blk []))))

theorem retain_static (l : Fin 3) : WF (retain l) ∧ NoLoopT (retain l) ∧
    hasOut (retain l) = false ∧ ¬ Writes (retain l) 196 ∧ ¬ Writes (retain l) crP ∧
    sizeIR (retain l) = 60 ∧ ∀ t, cost (retain l) t = 45 + 10*quota l := by
  obtain ⟨hw,hn,ho,_,hs,hc⟩ := seek_static l
  have hh : ¬ Writes (seek l) 196 ∧ ¬ Writes (seek l) crP := by
    simp +decide [seek,seekInit,seekBody,Writes,crP]
  simp +decide [retain,save,savePrep,room,WF,NoLoopT,hasOut,Writes,Prim.dst,hw,hn,ho,hh.1,hh.2,
    sizeIR,cost,blkSteps,hs,hc]
  omega

/-- Only three cells may change. The old payload is left in the log
and can be read again at the retained position. -/
def Saved (M : Mem) (n : Nat) (i : Nat) : Word :=
  if i = countAddr then toWord (n+1)
  else if i = positions+n then rd M crP
  else if i = coords+n then rd M 186
  else rd M i

theorem save_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {n : Nat} (hn : n < 65554) (hc : rd s.M 199 = toWord n) (ha : rd s.M 200 = toWord (coords+n)) :
    ∀ i, regs ≤ i → rd (semXIR I save s).M i = Saved s.M n i := by
  let u := semXIR I (.blk savePrep) s
  let v := semXIR I (.store 200 186) u
  let w := semXIR I (.store 205 crP) v
  have hu : Inv u.M := inv_sem I (by simp [savePrep,WF,Prim.dst]) hs
  have hr : rd u.M = kcEval savePrep (rd s.M) := kc_blk_rd (by simp [savePrep,Prim.dst]) I s hs.1
  have h1 : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have hp : rd u.M 200 = toWord (coords+n) := by rw [hr]; simp [savePrep,kcEval,kcStep,upd,ha]
  have hpos : rd u.M 205 = toWord (positions+n) := by
    rw [hr]; simp [savePrep,kcEval,kcStep,upd,hc,add_toWord]
  have hcnt : rd u.M 204 = toWord countAddr := by rw [hr]; simp [savePrep,kcEval,kcStep,upd]
  have hnext : rd u.M 206 = toWord (n+1) := by
    rw [hr]; simp [savePrep,kcEval,kcStep,upd,hc,h1,show cOne ≠ 204 by decide,
      show cOne ≠ 205 by decide,add_toWord]
  have he : rd u.M 186 = rd s.M 186 ∧ rd u.M crP = rd s.M crP := by
    rw [hr]; simp [savePrep,kcEval,kcStep,upd,crP]
  have hzu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have hzv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hzu
  have hzw : XB.mem6B ≤ w.M.size := by unfold w; rw [size_sem]; exact hzv
  have hb : 256 ≤ coords+n ∧ coords+n < positions+n ∧ positions+n < XB.mem6B := by
    unfold positions coords countAddr XB.mem6B; omega
  unfold XB.mem6B at hb hzu hzv hzw
  obtain ⟨hx,hf,hv⟩ := store_sem I u hu (v := 186) (by decide) (by decide) hp
    (by unfold regs; omega) (by omega) (by omega)
  have hpos' : rd v.M 205 = toWord (positions+n) := (hf 205 (by omega) (by decide)).trans hpos
  obtain ⟨hy,hg,hw⟩ := store_sem I v hv (v := crP) (by decide) (by decide) hpos'
    (by unfold regs; omega) (by omega) (by omega)
  have hcnt' : rd w.M 204 = toWord countAddr := (hg 204 (by omega) (by decide)).trans
    ((hf 204 (by omega) (by decide)).trans hcnt)
  obtain ⟨hz',hk,_⟩ := store_sem I w hw (v := 206) (by decide) (by decide) hcnt'
    (by decide) (by decide) (by unfold countAddr; omega)
  intro i hi
  unfold regs at hi
  rw [save,semXIR_seq,semXIR_seq,semXIR_seq,Saved]
  split
  next h =>
    subst i
    exact hz'.trans ((hg 206 (by omega) (by decide)).trans ((hf 206 (by omega) (by decide)).trans hnext))
  next h =>
    rw [hk i h (by unfold cTmp; omega)]
    split
    next e =>
      subst i
      exact hy.trans ((hf crP (by unfold crP; omega) (by decide)).trans he.2)
    next e =>
      rw [hg i e (by unfold cTmp; omega)]
      split
      next a => subst i; exact hx.trans he.1
      next a =>
        exact (hf i a (by unfold cTmp; omega)).trans
          (hframe I (.blk savePrep) s (by simp [savePrep,Lo,Prim.dst,regs]) i hi)

theorem room_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {n : Nat} (hc : rd s.M 199 = toWord n) (hn : n ≤ quota l) :
    let v := semXIR I (room l) s
    (rd v.M 207 = 0 ↔ ¬ n < quota l) ∧ ∀ i, i ≠ 207 → rd v.M i = rd s.M i := by
  have hb : quota l < 2^64 := by have := quota_bound l; omega
  dsimp only
  rw [room,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,XOp.eval,hc,BitVec.lt_def,toNat_toWord (hn.trans_lt hb),toNat_toWord hb]
  · intro i hi; simp [kcEval,kcStep,upd,hi]

theorem empty_block (I : Array Word) (s : St) : semXIR I (.blk []) s = s := rfl

open scoped Classical in
theorem retain_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota l) :
    let v := semXIR I (retain l) s
    rd v.M 209 = rd s.M 209 ∧
    ∀ i, regs ≤ i → rd v.M i =
      if n < quota l ∧ ¬ Seen s.M (rd s.M 186) n then Saved s.M n i else rd s.M i := by
  let u := semXIR I (seek l) s
  let w := semXIR I (room l) u
  obtain ⟨⟨hu,ha,hx,_,hb⟩,hcount,hf,hk,_⟩ := seek_sem I s hs l hc hn
  have hw : Inv w.M := inv_sem I (by simp [room,WF,Prim.dst]) hu
  obtain ⟨he,hg⟩ := room_sem l I u hu hcount hn
  change rd w.M 207 = 0 ↔ ¬ n < quota l at he
  have hp : rd w.M crP = rd s.M crP :=
    (hg crP (by decide)).trans (hk crP (by decide) (by decide))
  have hx' : rd w.M 186 = rd s.M 186 := (hg 186 (by decide)).trans hx
  have hb' : rd w.M 201 = 0 ↔ ¬ Seen s.M (rd s.M 186) n := by
    rw [hg 201 (by decide)]; exact hb
  have hz' : XB.mem6B ≤ w.M.size := by unfold w u; rw [size_sem,size_sem]; exact hz
  have h209 : ¬ Writes (retain l) 209 := by
    simp +decide [retain,seek,seekInit,seekBody,room,save,savePrep,Writes,Prim.dst]
  refine ⟨frame I _ s (retain_static l).1 hs 209 (by decide) h209,?_⟩
  intro i hi
  have hwi : rd w.M i = rd s.M i := (hg i (by unfold regs at hi; omega)).trans (hf i hi)
  rw [retain,semXIR_seq,semXIR_seq]
  change rd (semXIR I (.ite 201 (.blk []) (.ite 207 save (.blk []))) w).M i = _
  rw [semXIR]
  by_cases h : ¬ Seen s.M (rd s.M 186) n
  · rw [ite_eq_left (hb'.mpr h),semXIR]
    by_cases hlt : n < quota l
    · rw [ite_eq_right (mt he.mp (not_not.mpr hlt)),ite_eq_left ⟨hlt,h⟩]
      rw [save_sem I w hw hz' (hlt.trans_le (quota_bound l))
        ((hg 199 (by decide)).trans hcount) ((hg 200 (by decide)).trans ha) i hi]
      simp only [Saved,hwi,hp,hx']
    · rw [ite_eq_left (he.mpr hlt),ite_eq_right (fun k => hlt k.1)]
      rw [empty_block,hwi]
  · rw [ite_eq_right (mt hb'.mp h),ite_eq_right (fun k => h k.2)]
    rw [empty_block,hwi]
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Select
set_option autoImplicit false
variable {n : Nat} {S : Type} [DecidableEq S] (w : Fin n → S)

theorem scan_append (xs ys acc : List (Fin n)) :
    scan w acc (xs ++ ys) = scan w (scan w acc xs) ys := by
  induction xs generalizing acc with
  | nil => simp [scan]
  | cons i xs ih => simp only [List.cons_append,scan,ih]

theorem pick_append (ok : Fin n → Bool) (xs : List (Fin n)) (k : Nat) (i : Fin n) :
    let a := pick w ok xs k
    pick w ok (xs ++ [i]) k =
      if ok i = true ∧ a.length < k ∧ w i ∉ a.map w then a ++ [i] else a := by
  let ys := scan w [] (xs.filter ok)
  by_cases ho : ok i = true
  · simp only [pick,List.filter_append,List.filter_cons,ho,ite_true,List.filter_nil,
      scan_append,scan,← show ys = scan w [] (xs.filter ok) from rfl,true_and]
    by_cases h : ys.length < k
    · have ha : ys.reverse.length ≤ k := by simpa using h.le
      rw [List.take_of_length_le ha]
      simp only [List.length_reverse,h,true_and,List.map_reverse,List.mem_reverse]
      split
      next hm => simp [List.take_of_length_le ha]
      next hm =>
        rw [List.reverse_cons,List.take_of_length_le (by simp; omega)]
    · have he : (ys.reverse.take k).length = k := by simp [Nat.min_eq_left (le_of_not_gt h)]
      simp only [he,lt_self_iff_false,false_and,ite_false]
      split
      · rfl
      · rw [List.reverse_cons,List.take_append_of_le_length (by simp; omega)]
  · simp [pick,ho]
end Lvm6.Balanced.Select

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {n : Nat} (x : Fin n → Word)

def Stores (M : Mem) (xs : List (Fin n)) : Prop :=
  rd M countAddr = toWord xs.length ∧
  ∀ j (hj : j < xs.length), rd M (coords+j) = x xs[j] ∧
    rd M (positions+j) = toWord xs[j].val

theorem stored_seen {M : Mem} {xs : List (Fin n)} (h : Stores x M xs) (a : Word) :
    Seen M a xs.length ↔ a ∈ xs.map x := by
  constructor
  · rintro ⟨j,hj,e⟩
    exact List.mem_map.mpr ⟨xs[j],List.getElem_mem hj,(h.2 j hj).1.symm.trans e⟩
  · intro hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    exact ⟨j,hj,(h.2 j hj).1⟩

theorem stores_frame {M N : Mem} {xs : List (Fin n)} (h : Stores x M xs)
    (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Stores x N xs := by
  refine ⟨(hf _ (by decide)).trans h.1,fun j hj => ?_⟩
  rw [hf _ (by unfold coords countAddr regs; omega),hf _ (by unfold positions coords countAddr regs; omega)]
  exact h.2 j hj

theorem stores_append {M N : Mem} {xs : List (Fin n)} (h : Stores x M xs)
    (hb : xs.length < 65554) (i : Fin n) (hx : rd M 186 = x i) (hp : rd M crP = toWord i.val)
    (hf : ∀ j, regs ≤ j → rd N j = Saved M xs.length j) : Stores x N (xs ++ [i]) := by
  have ha : regs ≤ countAddr ∧ countAddr < coords ∧ positions = coords+65554 := by decide
  refine ⟨?_,fun j hj => ?_⟩
  · rw [hf _ ha.1]; simp [Saved]
  rw [hf _ (by omega),hf _ (by omega)]
  by_cases hj' : j < xs.length
  · rw [List.getElem_append_left hj',Saved,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),Saved,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h.2 _ hj'
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    have e : j = xs.length := by omega
    subst j
    rw [List.getElem_append_right (by omega)]
    simp [Saved,show coords+xs.length ≠ countAddr by omega,
      show positions+xs.length ≠ countAddr by omega,show coords ≠ positions by omega,hx,hp]

theorem retain_stores (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {xs : List (Fin n)} (h : Stores x s.M xs)
    (hn : xs.length ≤ quota l) (i : Fin n) (hx : rd s.M 186 = x i) (hp : rd s.M crP = toWord i.val) :
    Stores x (semXIR I (retain l) s).M
      (if xs.length < quota l ∧ x i ∉ xs.map x then xs ++ [i] else xs) := by
  obtain ⟨_,hf⟩ := retain_sem l I s hs hz h.1 hn
  simp only [hx,stored_seen x h] at hf
  split
  next he =>
    exact stores_append x h (he.1.trans_le (quota_bound l)) i hx hp
      (fun j hj => (hf j hj).trans (ite_eq_left he))
  next he => exact stores_frame x h (fun j hj => (hf j hj).trans (ite_eq_right he))
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
open Lvm6.Balanced.Roots (height)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Only the counter needs clearing. The membership test stops at that count. -/
def resetRows : XIR := .seq (.blk [.const 204 (toWord countAddr),.const 205 0]) (.store 204 205)
def acceptRow (l : Fin 3) (test : XIR) : XIR := .seq test (.ite 208 (retain l) (.blk []))
def collect (l : Fin 3) (test : XIR) : XIR := .seq resetRows (scanRows l (acceptRow l test))

def SafeTest (test : XIR) : Prop :=
  WF test ∧ NoLoopT test ∧ hasOut test = false ∧ ¬ Writes test 196 ∧ ¬ Writes test crP

theorem accept_static (l : Fin 3) {test : XIR} (h : SafeTest test) :
    SafeTest (acceptRow l test) ∧ sizeIR (acceptRow l test) = sizeIR test+63 ∧
    ∀ t, cost (acceptRow l test) t = cost test t + 47 + 10*quota l := by
  obtain ⟨hw,hn,ho,hc,hp⟩ := h
  obtain ⟨aw,an,ao,ac,ap,az,at'⟩ := retain_static l
  simp [acceptRow,SafeTest,WF,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,hw,hn,ho,hc,hp,
    aw,an,ao,ac,ap,az,at']
  intro t; omega

theorem collect_static (l : Fin 3) {test : XIR} (h : SafeTest test) :
    WF (collect l test) ∧ NoLoopT (collect l test) ∧ hasOut (collect l test) = false ∧
    sizeIR (collect l test) = 671 + 16*lanes l + sizeIR test ∧
    ∀ t, cost (collect l test) t =
      21 + 2^height l*(6692+6532*height l+16*lanes l+10*quota l+cost test t) := by
  obtain ⟨⟨hw,hn,ho,hc,_⟩,hz,ht⟩ := accept_static l h
  obtain ⟨aw,an,ao,az,ac⟩ := scan_static l _ hw hn ho hc
  simp [collect,resetRows,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,cTmp,
    aw,an,ao,az,ac,hz,ht]
  constructor
  · omega
  · intro t; ring

def Outside (M N : Mem) : Prop :=
  N.size = M.size ∧ rd N 209 = rd M 209 ∧
  ∀ i, regs ≤ i → (i < countAddr ∨ positions+65554 ≤ i) → rd N i = rd M i

theorem Outside.trans {A B C : Mem} (a : Outside A B) (b : Outside B C) : Outside A C :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun i hi ho => (b.2.2 i hi ho).trans (a.2.2 i hi ho)⟩

theorem reset_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let v := semXIR I resetRows s
    Inv v.M ∧ Outside s.M v.M ∧ rd v.M countAddr = toWord 0 := by
  let p : List Prim := [.const 204 (toWord countAddr),.const 205 0]
  let u := semXIR I (.blk p) s
  have hu : Inv u.M := inv_sem I (by simp [WF,p,Prim.dst]) hs
  have hr : rd u.M = kcEval p (rd s.M) := kc_blk_rd (by simp [p,Prim.dst]) I s hs.1
  have hp : rd u.M 204 = toWord countAddr := by rw [hr]; simp [p,kcEval,kcStep,upd]
  have hv : rd u.M 205 = toWord 0 := by rw [hr]; simp [p,kcEval,kcStep,upd,toWord_zero']
  obtain ⟨he,hf,hi⟩ := store_sem I u hu (v := 205) (by decide) (by decide) hp
    (by decide) (by decide) (by unfold u; rw [size_sem]; exact lt_of_lt_of_le (by decide) hz)
  refine ⟨hi,⟨size_sem I resetRows s,?_,?_⟩,he.trans hv⟩
  · exact frame I resetRows s (by simp [resetRows,WF,Prim.dst,cTmp]) hs 209 (by decide)
      (by simp [resetRows,Writes,Prim.dst,cTmp])
  · intro i hir ho
    have := show countAddr < positions+65554 by decide
    exact (hf i (by omega) (by unfold regs at hir; unfold cTmp; omega)).trans
      (hframe I (.blk p) s (by simp [p,Lo,Prim.dst,regs]) i hir)

theorem retain_outside (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota l) :
    Outside s.M (semXIR I (retain l) s).M := by
  obtain ⟨hp,hf⟩ := retain_sem l I s hs hz hc hn
  refine ⟨size_sem I _ _,hp,fun i hi ho => ?_⟩
  rw [hf i hi]
  split
  next h =>
    have := quota_bound l
    have hb : countAddr < coords ∧ positions = coords+65554 := by decide
    rw [Saved,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  next => rfl

variable {l : Fin 3} (x : Fin (2^height l) → Word) (ok : Fin (2^height l) → Bool)
def chosen (j : Nat) := Select.pick x ok ((List.finRange _).take j) (quota l)

theorem chosen_bound (j : Nat) : (chosen x ok j).length ≤ quota l := by
  simp [chosen,Select.pick]

theorem chosen_next (j : Nat) (hj : j < 2^height l) :
    let i : Fin (2^height l) := ⟨j,hj⟩
    let a := chosen x ok j
    chosen x ok (j+1) =
      if ok i = true ∧ a.length < quota l ∧ x i ∉ a.map x then a ++ [i] else a := by
  unfold chosen
  rw [List.take_succ_eq_append_getElem (by simpa using hj),List.getElem_finRange]
  exact Select.pick_append x ok _ _ _

/-- A matching routine uses the observed registers and the original
tables. It must leave the heap, log offset and cursor intact. -/
def TestOk (I : Array Word) (L : Log) (f : Wire.Front) (M : Mem) (test : XIR) : Prop :=
  ∀ (i : Fin (2^height l)) (v : St), Inv v.M → Outside M v.M → rd v.M crP = toWord i.val →
    Observed L f l v.M i.val v →
    let u := semXIR I test v
    rd u.M 209 = rd v.M 209 ∧ (∀ k, regs ≤ k → rd u.M k = rd v.M k) ∧
    (rd u.M 208 ≠ 0 ↔ ok i = true) ∧ (ok i = true → rd u.M 186 = x i)

def Collected (M : Mem) (j : Nat) (N : Mem) : Prop := Outside M N ∧ Stores x N (chosen x ok j)

theorem collected_stable (M : Mem) : Stable (Collected x ok M) := by
  intro j A B h he hp hf
  exact ⟨h.1.trans ⟨he,hp,fun k hk _ => hf k hk⟩,stores_frame x h.2 hf⟩

theorem accept_sem (I : Array Word) (L : Log) (f : Wire.Front) (M : Mem)
    (hz : XB.mem6B ≤ M.size) {test : XIR} (safe : SafeTest test) (good : TestOk x ok I L f M test)
    (j : Nat) (v : St) (hj : j < 2^height l) (hv : Inv v.M) (h : Collected x ok M j v.M)
    (hp : rd v.M crP = toWord j) (ho : Observed L f l v.M j v) :
    Collected x ok M (j+1) (semXIR I (acceptRow l test) v).M := by
  let i : Fin (2^height l) := ⟨j,hj⟩
  let u := semXIR I test v
  obtain ⟨he,hf,hb,hx⟩ := good i v hv h.1 hp ho
  have hu : Inv u.M := inv_sem I safe.1 hv
  have ht : Collected x ok M j u.M := collected_stable x ok M j v.M u.M h (size_sem I test v) he hf
  have hz' : XB.mem6B ≤ u.M.size := ht.1.1.symm ▸ hz
  have hpos : rd u.M crP = toWord i.val :=
    (frame I _ v safe.1 hv crP (by decide) safe.2.2.2.2).trans hp
  change rd u.M 208 ≠ 0 ↔ ok i = true at hb
  rw [acceptRow,semXIR_seq,semXIR]
  by_cases hy : ok i = true
  · rw [ite_eq_right (hb.mpr hy)]
    refine ⟨ht.1.trans (retain_outside l I u hu hz' ht.2.1 (chosen_bound x ok j)),?_⟩
    rw [chosen_next x ok j hj]
    change Stores x (semXIR I (retain l) u).M
      (if ok i = true ∧ _ then _ else _)
    simp only [hy,true_and]
    exact retain_stores x l I u hu hz' ht.2 (chosen_bound x ok j) i (hx hy) hpos
  · have hn := not_not.mp (mt hb.mp hy)
    rw [ite_eq_left hn,empty_block]
    refine ⟨ht.1,?_⟩
    rw [chosen_next x ok j hj,ite_eq_right (fun k => hy k.1)]
    exact ht.2

theorem collect_run (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL π.size))
    (hi : Sorted4 (posL π.size) (crTape c π L) L (fun k => rd s.M (XB.mem6B+k)))
    {test : XIR} (safe : SafeTest test) (good : TestOk x ok (crTape c π L) L f s.M test) :
    let v := semXIR (crTape c π L) (collect l test) s
    Inv v.M ∧ Outside s.M v.M ∧ Stores x v.M (Select.pick x ok (List.finRange _) (quota l)) := by
  let I := crTape c π L
  let u := semXIR I resetRows s
  obtain ⟨hu,he,hc⟩ := reset_sem I s hs hz
  have h0 : Collected x ok s.M 0 u.M := by
    refine ⟨he,?_⟩
    simp [Stores,chosen,Select.pick,Select.scan]
    exact hc
  have index : ∀ j N, j < 2^height l → Collected x ok s.M j N →
      rd N 209 = toWord (posL π.size) ∧ Sorted4 (posL π.size) I L (fun k => rd N (XB.mem6B+k)) := by
    intro j N _ h
    refine ⟨h.1.2.1.trans hp,?_⟩
    have eq : (fun k => rd N (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact h.1.2.2 _ (by unfold regs XB.mem6B; omega)
        (.inr (Nat.le_trans (by decide : positions+65554 ≤ XB.mem6B) (Nat.le_add_right _ _)))
    rw [eq]; exact hi
  obtain ⟨hw,_,_,_,hc'⟩ := (accept_static l safe).1
  obtain ⟨hv,⟨hout,hstore⟩,_⟩ := scan_run vk c π L f l hd hlen dom _ hw hc'
    _ (collected_stable x ok s.M) index (accept_sem x ok I L f s.M hz safe good) u hu h0
  refine ⟨hv,hout,?_⟩
  unfold chosen at hstore
  rw [List.take_of_length_le (by simp)] at hstore
  exact hstore
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
open Lvm6.Balanced.Roots (height root)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def flags : XIR := .blk [.op .eq 208 187 cOne,.op .and 208 184 208]
def eligible (check : XIR) : XIR := .seq flags (.ite 208 check (.blk [.const 208 0]))

theorem eligible_static {check : XIR} (h : SafeTest check) :
    SafeTest (eligible check) ∧ sizeIR (eligible check) = sizeIR check+6 ∧
    ∀ t, cost (eligible check) t = 5 + max (cost check t) 1 := by
  obtain ⟨hw,hn,ho,hc,hp⟩ := h
  simp [eligible,flags,SafeTest,WF,NoLoopT,hasOut,Writes,Prim.dst,hw,hn,ho,hc,hp,
    sizeIR,cost,blkSteps,show 208 ≠ crP by decide]
  exact ⟨by omega,fun t => by omega⟩

variable {l : Fin 3}

def atRow (L : Log) (f : Wire.Front) (i : Fin (2^height l)) :=
  (Merkle.rowAt L (height l) (root f l) i.val).getD []

def coordWord (M : Mem) (i : Fin (2^height l)) : Word :=
  toWord ((DomainLog.point M l.val i.val).getD 0)

def Visible (L : Log) (f : Wire.Front) (M : Mem) (i : Fin (2^height l)) : Prop :=
  shape l (atRow L f i) ∧ (DomainLog.point M l.val i.val).isSome = true

open scoped Classical in
noncomputable def matchesAt (L : Log) (f : Wire.Front) (M : Mem)
    (agrees : Fin (2^height l) → Bool) (i : Fin (2^height l)) : Bool :=
  if Visible L f M i then agrees i else false

theorem point_outside {M N : Mem} (h : Outside M N) (i : Fin (2^height l)) :
    DomainLog.point N l.val i.val = DomainLog.point M l.val i.val := by
  have hn : height l ≤ 24 := by fin_cases l <;> decide
  have hsmall := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  obtain ⟨ha,hb,_⟩ := DomainLog.slot_bounds l.isLt (show i.val/4 < 2^22 by omega)
  have hc : DomainLog.base (l.val+1) ≤ countAddr := by
    unfold DomainLog.base countAddr; have := l.isLt; omega
  unfold DomainLog.point
  rw [h.2.2 _ (by omega) (.inl (by omega)),h.2.2 _ (by omega) (.inl (by omega))]

theorem flags_sem (I : Array Word) (L : Log) (f : Wire.Front) (M : Mem)
    (i : Fin (2^height l)) (s : St) (hs : Inv s.M) (he : Outside M s.M)
    (ho : Observed L f l s.M i.val s) :
    let u := semXIR I flags s
    (rd u.M 208 ≠ 0 ↔ Visible L f M i) ∧
    (Visible L f M i → rd u.M 186 = coordWord M i ∧
      ∀ k < lanes l, rd u.M (150+k) = (packBytes ((atRow L f i).drop 1)).getD k 0) := by
  obtain ⟨hp,ha,hb,hc⟩ := ho
  rw [point_outside he i] at hp
  change rd s.M 184 = 1 ↔ shape l (atRow L f i) at ha
  change ¬ shape l (atRow L f i) → rd s.M 184 = 0 at hb
  have hone : rd s.M cOne = 1 := hs.2 0 (by decide)
  have eq : (rd s.M 187).toNat = 1 ↔ rd s.M 187 = 1 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by rw [h]; rfl⟩
  have hflag : rd (semXIR I flags s).M 208 ≠ 0 ↔ Visible L f M i := by
    rw [flags,kc_blk_rd (by simp [Prim.dst]) I s hs.1,Visible,← hp]
    by_cases h : shape l (atRow L f i)
    · simp [kcEval,kcStep,upd,XOp.eval,hone,ha.mpr h,h,eq]
      split_ifs <;> simp_all
    · simp [kcEval,kcStep,upd,XOp.eval,hb h,h]
  refine ⟨hflag,fun h => ?_⟩
  have ht : (rd s.M 187).toNat = 1 := by
    have := h.2
    rw [← hp] at this
    split at this <;> simp_all
  rw [flags,kc_blk_rd (by simp [Prim.dst]) I s hs.1,coordWord,← hp,ite_eq_left ht]
  constructor
  · simp [kcEval,kcStep,upd,toWord]
  · intro k hk
    have := (lane_bound l).1
    simp only [kcEval,List.foldl,kcStep,upd,ite_eq_right (show 150+k ≠ 208 by omega)]
    exact hc h.1 k hk

/-- The arithmetic routine is called only on a complete row with a
logged coordinate. Its output bit is read from register 208. -/
def Agreement (I : Array Word) (L : Log) (f : Wire.Front) (M : Mem)
    (agrees : Fin (2^height l) → Bool) (check : XIR) : Prop :=
  ∀ (i : Fin (2^height l)) (u : St), Inv u.M → Outside M u.M → rd u.M crP = toWord i.val →
    Visible L f M i → rd u.M 186 = coordWord M i →
    (∀ k < lanes l, rd u.M (150+k) = (packBytes ((atRow L f i).drop 1)).getD k 0) →
    let v := semXIR I check u
    rd v.M 209 = rd u.M 209 ∧ (∀ k, regs ≤ k → rd v.M k = rd u.M k) ∧
    (rd v.M 208 ≠ 0 ↔ agrees i = true) ∧ rd v.M 186 = rd u.M 186

theorem eligible_ok (I : Array Word) (L : Log) (f : Wire.Front) (M : Mem)
    (agrees : Fin (2^height l) → Bool) {check : XIR} (h : Agreement I L f M agrees check) :
    TestOk (coordWord M) (matchesAt L f M agrees) I L f M (eligible check) := by
  intro i s hs hout hp ho
  let u := semXIR I flags s
  have hw : WF flags := by simp [flags,WF,Prim.dst]
  have hu : Inv u.M := inv_sem I hw hs
  have he : rd u.M 209 = rd s.M 209 :=
    frame I _ s hw hs 209 (by decide) (by simp [flags,Writes,Prim.dst])
  have hf : ∀ k, regs ≤ k → rd u.M k = rd s.M k :=
    hframe I flags s (by simp [flags,Lo,Prim.dst,regs])
  have hpos : rd u.M crP = toWord i.val :=
    (frame I _ s hw hs crP (by decide) (by simp [flags,Writes,Prim.dst,crP])).trans hp
  have hbase : Outside M u.M := hout.trans ⟨size_sem I flags s,he,fun k hk _ => hf k hk⟩
  obtain ⟨hb,hrow⟩ := flags_sem I L f M i s hs hout ho
  change rd u.M 208 ≠ 0 ↔ Visible L f M i at hb
  dsimp only [eligible,semXIR_seq]
  rw [semXIR]
  by_cases hv : Visible L f M i
  · rw [ite_eq_right (hb.mpr hv)]
    obtain ⟨hx,hq⟩ := hrow hv
    obtain ⟨he',hf',ha,hx'⟩ := h i u hu hbase hpos hv hx hq
    refine ⟨he'.trans he,fun k hk => (hf' k hk).trans (hf k hk),?_,fun _ => hx'.trans hx⟩
    rwa [matchesAt,ite_eq_left hv]
  · rw [ite_eq_left (not_not.mp (mt hb.mp hv))]
    rw [kc_blk_rd (by simp [Prim.dst]) I u hu.1]
    simp [kcEval,kcStep,upd,matchesAt,hv,he]
    intro k hk
    simpa [show k ≠ 208 by unfold regs at hk; omega] using hf k hk

theorem collect_exact (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL π.size))
    (hi : Sorted4 (posL π.size) (crTape c π L) L (fun k => rd s.M (XB.mem6B+k)))
    (agrees : Fin (2^height l) → Bool) {check : XIR} (safe : SafeTest check)
    (good : Agreement (crTape c π L) L f s.M agrees check)
    (enough : quota l ≤ (((List.finRange _).filter (matchesAt L f s.M agrees)).toFinset.image
      (coordWord s.M)).card) :
    let v := semXIR (crTape c π L) (collect l (eligible check)) s
    let ys := Select.pick (coordWord s.M) (matchesAt L f s.M agrees) (List.finRange _) (quota l)
    Inv v.M ∧ Outside s.M v.M ∧ Stores (coordWord s.M) v.M ys ∧
    (ys.map (coordWord s.M)).Nodup ∧ ys.length = quota l ∧
    ∀ i ∈ ys, Visible L f s.M i ∧ agrees i = true := by
  obtain ⟨hv,he,hstore⟩ := collect_run _ _ vk c π L f hd hlen dom s hs hz hp hi
    (eligible_static safe).1 (eligible_ok _ _ _ _ _ good)
  obtain ⟨hn,hq,ha⟩ := Select.pick_spec _ _ _ _ enough
  refine ⟨hv,he,hstore,hn,hq,fun i hm => ?_⟩
  have h := (ha i hm).2
  unfold matchesAt at h
  split at h
  next h' => exact ⟨h',h⟩
  next => contradiction

theorem collection_cost (l : Fin 3) {check : XIR} (safe : SafeTest check) (t : Nat) :
    sizeIR (collect l (eligible check)) = 677 + 16*lanes l + sizeIR check ∧
    cost (collect l (eligible check)) t =
      21 + 2^height l*(6697+6532*height l+16*lanes l+10*quota l+max (cost check t) 1) := by
  obtain ⟨h,hs,ht⟩ := eligible_static safe
  obtain ⟨_,_,_,hz,hc⟩ := collect_static l h
  rw [hz,hc,hs,ht]
  constructor <;> ring

theorem collection_budget (check : Fin 3 → XIR) (safe : ∀ l, SafeTest (check l)) (t : Nat) :
    let b := fun l => collect l (eligible (check l))
    let work := fun l => 2^height l * max (cost (check l) t) 1
    cost (b 0) t + cost (b 1) t + cost (b 2) t =
      16057167249471 + work 0 + work 1 + work 2 ∧
    sizeIR (b 0) + sizeIR (b 1) + sizeIR (b 2) =
      3471 + sizeIR (check 0) + sizeIR (check 1) + sizeIR (check 2) := by
  dsimp only
  obtain ⟨s0,c0⟩ := collection_cost 0 (safe 0) t
  obtain ⟨s1,c1⟩ := collection_cost 1 (safe 1) t
  obtain ⟨s2,c2⟩ := collection_cost 2 (safe 2) t
  rw [s0,s1,s2,c0,c1,c2]
  norm_num [height,lanes,quota]
  constructor <;> ring

open DomainLog Wire in
theorem indexed_collection (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (hn : (L.map Prod.fst).Nodup) (agrees : Fin (2^height l) → Bool)
    {check : XIR} (safe : SafeTest check) :
    let I := extractorInput c π L
    let s := preOutput Index.indexedPrefix I
    let ok := matchesAt L f s.M agrees
    let x := coordWord (l := l) s.M
    let xs := List.finRange (2^height l)
    let ys := Select.pick x ok xs (quota l)
    let v := preOutput (.seq Index.indexedPrefix (collect l (eligible check))) I
    Agreement I.toArray L f s.M agrees check →
    quota l ≤ ((xs.filter ok).toFinset.image x).card →
    Inv v.M ∧ Outside s.M v.M ∧ Stores x v.M ys ∧ (ys.map x).Nodup ∧ ys.length = quota l ∧
      ∀ i ∈ ys, shape l (atRow L f i) ∧ agrees i = true ∧
        ∃ e, DomainLog.lookup L l.val (i.val/4) = some e ∧
          x i = toWord (Wire.le (Wire.bytes e.2) (8*(i.val%4)) 8) := by
  intro I s ok x xs ys v good enough
  obtain ⟨hs,hp,hi,ht⟩ := Index.ready c π L dom hn
  have hz : XB.mem6B ≤ s.M.size := by
    simp only [s,preOutput,size_sem,initSt_M,size_runPrims,Array.size_replicate]
    omega
  obtain ⟨hv,he,hstore,hnd,hq,ha⟩ :=
    collect_exact vk c π L f hd hlen dom s hs hz hp hi agrees safe good enough
  refine ⟨hv,he,hstore,hnd,hq,fun i hm => ?_⟩
  obtain ⟨⟨hshape,hvis⟩,hagree⟩ := ha i hm
  refine ⟨hshape,hagree,?_⟩
  have hj : i.val/4 < groups l.val := by
    apply Nat.div_lt_of_lt_mul
    have hh : 2^height l = 4 * groups l.val := by fin_cases l <;> decide
    rw [← hh]
    exact i.isLt
  have hpt : point s.M l.val i.val = _ := ht _ _ l.isLt hj
  change (point s.M l.val i.val).isSome = true at hvis
  rw [hpt] at hvis
  cases h : DomainLog.lookup L l.val (i.val/4) with
  | none => simp [h] at hvis
  | some e =>
    refine ⟨e,rfl,?_⟩
    unfold x coordWord
    rw [hpt,h]; rfl
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

/-- Four words per round, real part first. This region is above
the selection arrays and below the log index. -/
def challenge (l : Fin 3) (j : Nat) : Nat := 2^33 + 2^20 + 24*l.val + 4*j
def factor (M : Mem) (p : Nat) : E2 :=
  rdE2 M p + rdE2 M (p+2) * algebraMap K E2 (rdK M 186)

/-- Inputs occupy d through d+3. Scratch is disjoint from the row
and the scan cursor. Read the coordinate from register 186. -/
def combine (p d : Nat) : List SOp :=
  [.cst 80 (toWord p), .ld 81 80, .cst 80 (toWord (p+1)), .ld 82 80,
   .cst 80 (toWord (p+2)), .ld 83 80, .cst 80 (toWord (p+3)), .ld 84 80,
   .cst 85 (toWord 2), .mul 86 83 186, .op .xor 86 86 81,
   .mul 87 84 186, .op .xor 87 87 82,
   .mul 88 86 d, .mul 89 87 (d+1), .mul 90 86 (d+1), .mul 91 87 d, .mul 92 85 89,
   .op .xor 93 88 89, .op .xor 93 93 (d+2), .op .xor 94 90 91,
   .op .xor 94 94 92, .op .xor 94 94 (d+3)]

def copy (d : Nat) : XIR := .blk [.op .or d 93 93,.op .or (d+1) 94 94]
def pair (p d : Nat) : XIR := .seq (sIR (combine p d)) (copy d)

def Keep (d i : Nat) : Prop := 9 ≤ i ∧ (i < d ∨ (32 ≤ i ∧ i < 80) ∨ 95 ≤ i)
def Good (d : Nat) (a : XIR) : Prop :=
  WF a ∧ NoLoopT a ∧ hasOut a = false ∧ ∀ i, Keep d i → ¬ Writes a i

theorem combine_ok (p d : Nat) (hd : 16 ≤ d) (hb : d+3 < 32) :
    ∀ o ∈ combine p d, o.Ok := by
  simp [combine,SOp.Ok,Trk,regs]
  omega

theorem pair_good (p d : Nat) (hd : 16 ≤ d) (hb : d+3 < 32) : Good d (pair p d) := by
  refine ⟨⟨wf_sIR _ (combine_ok p d hd hb),?_⟩,⟨noLoopT_sIR _,?_⟩,?_,?_⟩
  · simp [copy,WF,Prim.dst]; omega
  · simp [copy,NoLoopT]
  · simp [pair,copy,hasOut,hasOut_sIR]
  · intro i hi
    unfold Keep at hi
    rw [pair,Writes,writes_sIR_iff]
    simp [copy,Writes,Prim.dst,combine,SOp.Wr,SOp.dst,SOp.isMul]
    omega

theorem pair_cost (p d t : Nat) : sizeIR (pair p d) = 135 ∧ cost (pair p d) t = 135 := by
  simp [pair,copy,sizeIR,cost,sizeIR_sIR,cost_sIR,combine,sCost,sSize,blkSteps]

theorem combine_loads (p d : Nat) (H f : Nat → Word) (hp : regs ≤ p) (hu : p+3 < 2^64) :
    sLd H (combine p d) f := by
  simp [combine,sLd,SOp.LdOk,SOp.step,toNat_toWord (by omega : p < 2^64),
    toNat_toWord (by omega : p+1 < 2^64),toNat_toWord (by omega : p+2 < 2^64),toNat_toWord hu]
  omega

theorem combine_value (M : Mem) (p d : Nat) (hb : d+3 < 32) (hu : p+3 < 2^64) :
    let out := sRun (rd M) (combine p d) (rd M)
    (⟨wK (out 93),wK (out 94)⟩ : E2) = rdE2 M (d+2) + factor M p * rdE2 M d := by
  obtain ⟨h1,h2⟩ := foldArith (rd M d) (rd M (d+1)) (rd M (d+2)) (rd M (d+3))
    (rd M p) (rd M (p+1)) (rd M (p+2)) (rd M (p+3)) (rd M 186) (toWord 2) rfl
  dsimp only
  simp only [combine,sRun,SOp.step,Function.update_apply,↓reduceIte,
    Nat.reduceEqDiff,eval_xor,toNat_toWord (by omega : p < 2^64),toNat_toWord (by omega : p+1 < 2^64),
    toNat_toWord (by omega : p+2 < 2^64),toNat_toWord hu]
  simp (disch := omega) only [ite_eq_right]
  rw [h1,h2]
  rfl

theorem pair_sem (p d : Nat) (hd : 16 ≤ d) (hb : d+3 < 32) (hp : regs ≤ p) (hu : p+3 < 2^64)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    let v := semXIR I (pair p d) s
    rdE2 v.M d = rdE2 s.M (d+2) + factor s.M p * rdE2 s.M d ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let u := semXIR I (sIR (combine p d)) s
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I (rd s.M) _ s (rd s.M) hs (combine_ok p d hd hb)
    (fun _ _ => rfl) (fun _ _ => rfl) (combine_loads p d _ _ hp hu)
  have hc : rd (semXIR I (copy d) u).M = kcEval [.op .or d 93 93,.op .or (d+1) 94 94] (rd u.M) :=
    kc_blk_rd (by simp [Prim.dst]; omega) I u hi.1
  dsimp only [pair,semXIR_seq]
  constructor
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [hc]
    have h93 := hr 93 (by simp [Trk,regs])
    have h94 := hr 94 (by simp [Trk,regs])
    change rd u.M 93 = _ at h93
    change rd u.M 94 = _ at h94
    simp [kcEval,kcStep,upd,XOp.eval,show 94 ≠ d by omega,h93,h94]
    exact combine_value s.M p d hb hu
  · intro i h
    exact (hframe I (copy d) u (by simp [copy,Lo,Prim.dst,regs]; omega) i h).trans (hf i h)
end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def rounds (l : Fin 3) : Nat := if l = 0 then 6 else 4

/-- Level zero has only 26 nonzero base-field slots in the 64-lane
expansion. The other levels use 16 consecutive quadratic elements. -/
def source (l : Fin 3) (j b : Nat) : Option Nat :=
  if l = 0 then
    if b ≠ 0 then none
    else if j ≤ 12 then some (25-j)
    else if 25 ≤ j ∧ j ≤ 36 then some (37-j)
    else if j = 42 then some 0 else none
  else if j < 16 then some (2*j+b) else none

def fetch (d : Nat) : Option Nat → Prim
  | none => .const d 0
  | some i => .op .or d (150+i) (150+i)
def access (f : Nat → Word) : Option Nat → Word
  | none => 0
  | some i => f i
def leaf (l : Fin 3) (j d : Nat) : XIR :=
  .blk [fetch d (source l j 0),fetch (d+1) (source l j 1)]
def lane (l : Fin 3) (f : Nat → Word) (j : Nat) : E2 :=
  ⟨wK (access f (source l j 0)),wK (access f (source l j 1))⟩

theorem fetch_dst (d : Nat) (i : Option Nat) : (fetch d i).dst = d := by cases i <;> rfl
theorem leaf_good (l : Fin 3) (j d : Nat) (hd : 16 ≤ d) (hb : d+1 < 32) :
    Good d (leaf l j d) := by
  refine ⟨?_,by simp [leaf,NoLoopT],by simp [leaf,hasOut],?_⟩
  · simp [leaf,WF,fetch_dst]; omega
  · intro i hi; unfold Keep at hi; simp [leaf,Writes,fetch_dst]; omega

theorem source_bound (l : Fin 3) (j b i : Nat) (hb : b ≤ 1) (h : source l j b = some i) :
    i < Rows.lanes l := by
  unfold source at h
  unfold Rows.lanes
  split_ifs at * <;> simp_all <;> omega

def Input (l : Fin 3) (f : Nat → Word) (c : Nat → E2) (M : Mem) : Prop :=
  (∀ i < Rows.lanes l, rd M (150+i) = f i) ∧
  ∀ k < rounds l, factor M (challenge l k) = c k

theorem leaf_sem (l : Fin 3) (j d : Nat) (hd : 16 ≤ d) (hb : d+1 < 32)
    (I : Array Word) (s : St) (hs : Inv s.M) (f : Nat → Word)
    (hf : ∀ i < Rows.lanes l, rd s.M (150+i) = f i) :
    rdE2 (semXIR I (leaf l j d) s).M d = lane l f j ∧
    ∀ i, regs ≤ i → rd (semXIR I (leaf l j d) s).M i = rd s.M i := by
  constructor
  · have h0 := source_bound l j 0
    have h1 := source_bound l j 1
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [leaf,kc_blk_rd (by simp [fetch_dst]; omega) I s hs.1,lane]
    cases h : source l j 0 <;> cases g : source l j 1
    all_goals simp [fetch,access,kcEval,kcStep,upd,XOp.eval,show ∀ i, 150+i ≠ d by intro i; omega]
    all_goals first
      | rw [hf _ (h0 _ (by decide) h),hf _ (h1 _ (by decide) g)]
      | rw [hf _ (h0 _ (by decide) h)]
      | rw [hf _ (h1 _ (by decide) g)]
    simp
  · exact hframe I _ s (by simp [leaf,Lo,fetch_dst,regs]; omega)

def tree (l : Fin 3) : Nat → Nat → Nat → XIR
  | 0,j,d => leaf l j d
  | k+1,j,d => .seq (tree l k (2*j) d)
      (.seq (tree l k (2*j+1) (d+2)) (pair (challenge l k) d))

def value (f c : Nat → E2) : Nat → Nat → E2
  | 0,j => f j
  | k+1,j => value f c k (2*j+1) + c k * value f c k (2*j)

theorem tree_good (l : Fin 3) (k j d : Nat) (hd : 16 ≤ d) (hb : d+2*k+1 < 32) :
    Good d (tree l k j d) := by
  induction k generalizing j d with
  | zero => exact leaf_good l j d hd (by omega)
  | succ k ih =>
    obtain ⟨aw,an,ao,ak⟩ := ih (2*j) d hd (by omega)
    obtain ⟨bw,bn,bo,bk⟩ := ih (2*j+1) (d+2) (by omega) (by omega)
    obtain ⟨cw,cn,co,ck⟩ := pair_good (challenge l k) d hd (by omega)
    refine ⟨⟨aw,bw,cw⟩,⟨an,bn,cn⟩,by simp [tree,hasOut,ao,bo,co],fun i hi => ?_⟩
    rw [tree,Writes,Writes]
    exact not_or.mpr ⟨ak i hi,not_or.mpr ⟨bk i (by unfold Keep at *; omega),ck i hi⟩⟩

theorem tree_cost (l : Fin 3) (k j d t : Nat) :
    sizeIR (tree l k j d) + 137 = 140*2^k ∧ cost (tree l k j d) t + 137 = 140*2^k := by
  induction k generalizing j d with
  | zero => simp [tree,leaf,sizeIR,cost,blkSteps]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (2*j) d
    obtain ⟨e,g⟩ := ih (2*j+1) (d+2)
    obtain ⟨u,v⟩ := pair_cost (challenge l k) d t
    simp only [tree,sizeIR,cost,pow_succ]; omega

theorem challenge_bounds (l : Fin 3) {k : Nat} (hk : k < rounds l) :
    regs ≤ challenge l k ∧ challenge l k + 3 < 2^64 ∧
    Rows.positions+65554 ≤ challenge l k ∧ challenge l k+3 < XB.mem6B := by
  have := l.isLt
  unfold challenge regs Rows.positions Rows.coords Rows.countAddr XB.mem6B
  unfold rounds at hk; split at hk <;> omega

theorem input_keep {l : Fin 3} {f : Nat → Word} {c : Nat → E2} {d : Nat} {a : XIR}
    (I : Array Word) (s : St) (hs : Inv s.M) (h : Input l f c s.M) (hg : Good d a)
    (hf : ∀ i, regs ≤ i → rd (semXIR I a s).M i = rd s.M i) :
    Input l f c (semXIR I a s).M := by
  have keep (i : Nat) (hi : 95 ≤ i) (hr : i < regs) :=
    frame I a s hg.1 hs i hr (hg.2.2.2 i (by unfold Keep; omega))
  constructor
  · intro i hi
    have := (Rows.lane_bound l).1
    exact (keep _ (by omega) (by unfold regs; omega)).trans (h.1 i hi)
  · intro k hk
    have ha := (challenge_bounds l hk).1
    rw [← h.2 k hk]
    unfold factor Lvm6.X.rdE2 Lvm.X.rdK
    rw [hf _ ha,hf _ (by omega),hf _ (by omega),hf _ (by omega),keep 186 (by decide) (by decide)]

theorem tree_sem (l : Fin 3) (f : Nat → Word) (c : Nat → E2) (I : Array Word)
    (k j d : Nat) (hd : 16 ≤ d) (hb : d+2*k+1 < 32) (hk : k ≤ rounds l)
    (s : St) (hs : Inv s.M) (h : Input l f c s.M) :
    let v := semXIR I (tree l k j d) s
    rdE2 v.M d = value (lane l f) c k j ∧ ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  induction k generalizing j d s with
  | zero => exact leaf_sem l j d hd (by omega) I s hs f h.1
  | succ k ih =>
    let u := semXIR I (tree l k (2*j) d) s
    let v := semXIR I (tree l k (2*j+1) (d+2)) u
    have ha := tree_good l k (2*j) d hd (by omega)
    have hb' := tree_good l k (2*j+1) (d+2) (by omega) (by omega)
    have hu : Inv u.M := inv_sem I ha.1 hs
    have hv : Inv v.M := inv_sem I hb'.1 hu
    obtain ⟨he,hf⟩ := ih (2*j) d hd (by omega) (by omega) s hs h
    have hi : Input l f c u.M := input_keep I s hs h ha hf
    obtain ⟨ho,hg⟩ := ih (2*j+1) (d+2) (by omega) (by omega) (by omega) u hu hi
    have hj : Input l f c v.M := input_keep I u hu hi hb' hg
    have hk' : k < rounds l := hk
    obtain ⟨hp,hp',_⟩ := challenge_bounds l hk'
    obtain ⟨hr,ht⟩ := pair_sem _ d hd (by omega) hp hp' I v hv
    have keep (i : Nat) (hi' : d ≤ i) (hl : i ≤ d+1) : rd v.M i = rd u.M i :=
      frame I _ u hb'.1 hu i (by unfold regs; omega) (hb'.2.2.2 i (by unfold Keep; omega))
    have low : rdE2 v.M d = rdE2 u.M d :=
      rdE2_of_frame (keep d le_rfl (by omega)) (keep (d+1) (by omega) le_rfl)
    change rdE2 u.M d = _ at he
    change rdE2 v.M (d+2) = _ at ho
    refine ⟨hr.trans ?_,fun i hi' => (ht i hi').trans ((hg i hi').trans (hf i hi'))⟩
    rw [ho,hj.2 k hk',low,he,value]
end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def words (b : ByteArray) (i : Nat) := (packBytes b.data.toList).getD i 0

theorem word_at (b : ByteArray) (i : Nat) (hi : 8*i < b.size) :
    wK (words b i) = FK.toBF64 (Lvm.kAt b (8*i)) := by
  have hb : i < (packBytes b.data.toList).length := by
    rw [packBytes_length,Array.length_toList]
    change 8*i < b.data.size at hi
    omega
  rw [words,wK_packBytes6 _ hb]
  symm
  apply Lvm.VEq.toBF64_kAt_of
  intro j _
  simp only [ByteArray.get!,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD,List.getElem?_drop,Array.getElem?_toList]
  rfl

theorem lane_wire (l : Fin 3) (b : ByteArray) (hb : b.size = Roots.width l)
    (j : Nat) (hj : j < 2^rounds l) :
    lane l (words b) j = FE2.toE2 (Wire.lane l.val b j) := by
  by_cases h : l = 0
  · subst l
    change b.size = 208 at hb
    simp only [lane,source,Wire.lane,Fin.val_zero,ne_eq,not_true_eq_false,ite_false,ite_true,
      show (0 != 0 : Bool) = false by decide, Bool.false_eq_true,show (1:Nat) ≠ 0 by decide,
      access,beq_iff_eq]
    split_ifs <;> first | contradiction | simp only [FE2.toE2,FE2.ofK]
    all_goals first
      | rw [word_at b _ (by omega)]; rfl
      | rfl
  · have hn : l.val ≠ 0 := fun e => h (Fin.ext e)
    have hw : b.size = 256 := by rw [hb,Roots.width,ite_eq_right h]
    have hj' : j < 16 := by simpa [rounds,h] using hj
    simp only [lane,source,h,ite_false,hj',ite_true,access,Wire.lane,bne_iff_ne,ite_eq_left hn,Nat.add_zero,
      FE2.toE2,fe2At]
    rw [word_at b _ (by omega),word_at b _ (by omega)]
    rw [show 8*(2*j) = 16*j by omega,show 8*(2*j+1) = 16*j+8 by omega]

/-- Evaluate the bottom layer first, as in the wire verifier. -/
theorem value_shift (f c : Nat → E2) (k j : Nat) :
    value f c (k+1) j = value (fun i => f (2*i+1) + c 0 * f (2*i)) (fun t => c (t+1)) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [value,ih,ih]; rfl

theorem value_wire (z : FE2) (k : Nat) (rs : List RndF) (f c : Nat → E2) (raw : Nat → FE2)
    (j : Nat) (hf : ∀ i < (j+1)*2^k, f i = FE2.toE2 (raw i))
    (hc : ∀ i < k, c i = FE2.toE2 ((rs.getD i default).α + (rs.getD i default).β * z)) :
    value f c k j = FE2.toE2 (foldRowF z k rs raw j) := by
  induction k generalizing rs f c raw with
  | zero => exact hf j (by simp)
  | succ k ih =>
    rw [value_shift,foldRowF]
    apply ih
    · intro i hi
      have ha := hc 0 (by omega)
      have hd : rs.getD 0 default = rs.headD default := by cases rs <;> rfl
      rw [hd] at ha
      rw [pow_succ,← Nat.mul_assoc] at hf
      rw [hf _ (by omega),hf _ (by omega),ha]
      simp only [toE2_add',toE2_mul']
    · intro i hi
      have hd : rs.tail.getD i default = rs.getD (i+1) default := by cases rs <;> rfl
      rw [hd]; exact hc _ (by omega)

def Challenges (l : Fin 3) (rs : List RndF) (M : Mem) : Prop :=
  rs.length = rounds l ∧ ∀ j < rounds l,
    rdE2 M (challenge l j) = FE2.toE2 (rs.getD j default).α ∧
    rdE2 M (challenge l j+2) = FE2.toE2 (rs.getD j default).β

def program (l : Fin 3) : XIR := tree l (rounds l) 0 16
def pointF (w : Word) : FE2 := FE2.ofK ⟨UInt64.ofBitVec w⟩
def folded (l : Fin 3) (rs : List RndF) (x : Word) (b : ByteArray) : E2 :=
  FE2.toE2 (foldRowFB (pointF x) rs.length rs (Wire.lane l.val b) 0)

theorem program_good (l : Fin 3) : Good 16 (program l) :=
  tree_good _ _ _ _ (by decide) (by fin_cases l <;> decide)

theorem program_sem (l : Fin 3) (rs : List RndF) (I : Array Word) (s : Lvm.X.St) (hs : Inv s.M)
    (b : ByteArray) (hb : b.size = Roots.width l)
    (hr : ∀ i < Rows.lanes l, rd s.M (150+i) = words b i) (h : Challenges l rs s.M) :
    let v := semXIR I (program l) s
    rdE2 v.M 16 = folded l rs (rd s.M 186) b ∧ ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let c := fun j => factor s.M (challenge l j)
  let z := pointF (rd s.M 186)
  have hc : ∀ j < rounds l, c j = FE2.toE2 ((rs.getD j default).α + (rs.getD j default).β * z) := by
    intro j hj
    obtain ⟨ha,hb'⟩ := h.2 j hj
    unfold c factor
    rw [ha,hb',toE2_add',toE2_mul',show FE2.toE2 z = algebraMap K E2 (rdK s.M 186) from toE2_ofK' _]
  have inp : Input l (words b) c s.M := ⟨hr,fun _ _ => rfl⟩
  obtain ⟨hv,hf⟩ := tree_sem l (words b) c I (rounds l) 0 16 (by decide)
    (by fin_cases l <;> decide) le_rfl s hs inp
  refine ⟨hv.trans ?_,hf⟩
  rw [folded,foldRowFB_eq,h.1]
  exact value_wire z _ rs _ c _ 0 (fun j hj => lane_wire l b hb j (by simpa using hj)) hc
end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Descending monomial coefficients, two words per element. -/
def coeffBase : Nat := 2^33 + 2^21
def terms (l : Fin 3) : Nat := if l = 0 then 65542 else if l = 1 then 4100 else 260

theorem terms_bound (l : Fin 3) : terms l ≤ 65542 ∧
    terms l + 2*rounds l = Rows.quota l := by fin_cases l <;> decide

def beginAt (base n : Nat) : XIR := .blk [
    .const 32 0,.const 33 0,.const 34 (toWord base),.const 35 (toWord n)]
def multiplyAdd : List SOp :=
  [.mul 32 32 186,.mul 33 33 186,.ld 37 34,.op .add 34 34 cOne,
    .ld 38 34,.op .add 34 34 cOne,.op .xor 32 32 37,.op .xor 33 33 38]
def evaluateAt (base n : Nat) : XIR :=
  .seq (beginAt base n) (.loopK 36 35 (toWord n) (sIR multiplyAdd))

theorem multiply_ok : ∀ o ∈ multiplyAdd, o.Ok := by simp [multiplyAdd,SOp.Ok,Trk,cOne,regs]

theorem at_static (base n : Nat) (hn : n < 2^64) : Rows.SafeTest (evaluateAt base n) ∧ sizeIR (evaluateAt base n) = 60 ∧
    (∀ t, cost (evaluateAt base n) t = 16 + 44*n) ∧
    ∀ i, 9 ≤ i → (i < 32 ∨ 38 < i) → ¬ Writes (evaluateAt base n) i := by
  have hw := wf_sIR _ multiply_ok
  have hh (i : Nat) (hi : 9 ≤ i) (hj : i < 32 ∨ 38 < i) : ¬ Writes (evaluateAt base n) i := by
    simp [evaluateAt,beginAt,Writes,writes_sIR_iff,multiplyAdd,Prim.dst,SOp.Wr,SOp.dst,SOp.isMul,cTmp]
    omega
  refine ⟨⟨?_,?_,?_,hh _ (by decide) (by decide),hh _ (by decide) (by decide)⟩,?_,?_,hh⟩
  · simp [evaluateAt,beginAt,WF,Prim.dst,writes_sIR_iff,multiplyAdd,SOp.Wr,SOp.dst,SOp.isMul,cTmp,regs]
    exact hw
  · simp [evaluateAt,beginAt,NoLoopT,noLoopT_sIR]
  · simp [evaluateAt,beginAt,hasOut,hasOut_sIR]
  · simp [evaluateAt,beginAt,sizeIR,sizeIR_sIR,blkSteps,multiplyAdd,sSize]
  · simp [evaluateAt,beginAt,cost,cost_sIR,blkSteps,multiplyAdd,sCost,toNat_toWord hn]
    ring


def evaluate (l : Fin 3) : XIR := evaluateAt coeffBase (terms l)

theorem eval_static (l : Fin 3) : Rows.SafeTest (evaluate l) ∧ sizeIR (evaluate l) = 60 ∧
    (∀ t, cost (evaluate l) t = 16 + 44*terms l) ∧
    ∀ i, 9 ≤ i → (i < 32 ∨ 38 < i) → ¬ Writes (evaluate l) i :=
  at_static _ _ (by have := (terms_bound l).1; omega)

def horner {R : Type} [Semiring R] (a : Nat → R) (z : R) : Nat → R
  | 0 => 0
  | j+1 => horner a z j * z + a j

theorem multiply_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 34 = toWord p) (hlo : regs ≤ p) (hhi : p+1 < 2^64) :
    let v := semXIR I (sIR multiplyAdd) s
    Inv v.M ∧ rd v.M 34 = toWord (p+2) ∧ rd v.M 186 = rd s.M 186 ∧
    rdE2 v.M 32 = rdE2 s.M 32 * algebraMap K E2 (rdK s.M 186) + rdE2 s.M p ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  have h1 : rd s.M cOne = 1 := hs.2 0 (by decide)
  have he : XOp.add.eval (toWord p) (1#64) = toWord (p+1) := add_one_toWord p
  have he' : XOp.add.eval (toWord (p+1)) (1#64) = toWord (p+2) := add_one_toWord (p+1)
  have ht := toNat_toWord (by omega : p < 2^64)
  have ht' := toNat_toWord hhi
  have hl : sLd (rd s.M) multiplyAdd (rd s.M) := by
    simp [multiplyAdd,sLd,SOp.step,SOp.LdOk,hp,h1,
      show cOne ≠ 32 by decide,show cOne ≠ 33 by decide,show cOne ≠ 37 by decide,
      he,ht,ht']
    omega
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I _ _ s _ hs multiply_ok (fun _ _ => rfl) (fun _ _ => rfl) hl
  refine ⟨hi,?_,?_,?_,hf⟩
  · rw [hr 34 (by simp [Trk,regs])]
    simp [multiplyAdd,sRun,SOp.step,hp,h1,he,he',
      show cOne ≠ 32 by decide,show cOne ≠ 33 by decide,show cOne ≠ 34 by decide,
      show cOne ≠ 37 by decide,show cOne ≠ 38 by decide]
  · rw [hr 186 (by simp [Trk,regs])]; simp [multiplyAdd,sRun,SOp.step,Function.update_apply]
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [hr 32 (by simp [Trk,regs]),hr (32+1) (by simp [Trk,regs])]
    apply QuadraticAlgebra.ext <;>
      simp [multiplyAdd,sRun,SOp.step,Function.update_apply,hp,h1,he,ht,ht',wK_xor,mulKW_spec,
        show cOne ≠ 32 by decide,show cOne ≠ 33 by decide,show cOne ≠ 37 by decide]

theorem horner_sum {R : Type} [Semiring R] (a : Nat → R) (z : R) (n : Nat) :
    horner a z n = ∑ i ∈ Finset.range n, a (n-1-i) * z^i := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,Finset.sum_mul,Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel,pow_zero,mul_one]
    refine congrArg (fun x : R => x + a n) ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ,← mul_assoc,show n-(i+1) = n-1-i by omega]

def Table (l : Fin 3) (P : Polynomial E2) (M : Mem) : Prop :=
  P.natDegree < terms l ∧ ∀ j < terms l, rdE2 M (coeffBase+2*j) = P.coeff (terms l-1-j)

theorem table_eval (l : Fin 3) (P : Polynomial E2) (M : Mem) (h : Table l P M) (z : E2) :
    horner (fun j => rdE2 M (coeffBase+2*j)) z (terms l) = P.eval z := by
  rw [horner_sum,Polynomial.eval_eq_sum_range' h.1]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h.2 _ (by omega),show terms l-1-(terms l-1-i) = i by omega]

def EvalInv (base : Nat) (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 34 = toWord (base+2*j) ∧ rd v.M 186 = rd M 186 ∧
  rdE2 v.M 32 = horner (fun i => rdE2 M (base+2*i)) (algebraMap K E2 (rdK M 186)) j ∧
  ∀ i, regs ≤ i → rd v.M i = rd M i

theorem eval_start (base n : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let u := semXIR I (beginAt base n) s
    Inv u.M ∧ rd u.M 35 = toWord n ∧
      EvalInv base s.M 0 ⟨entryK 36 35 (toWord n) u.M,u.o⟩ := by
  let u := semXIR I (beginAt base n) s
  have hw : WF (beginAt base n) := by simp [beginAt,WF,Prim.dst]
  have hu : Inv u.M := inv_sem I hw hs
  have hr : rd u.M 32 = 0 ∧ rd u.M 33 = 0 ∧ rd u.M 34 = toWord base ∧
      rd u.M 35 = toWord n ∧ rd u.M 186 = rd s.M 186 := by
    unfold u beginAt
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  dsimp only [EvalInv]
  refine ⟨hu,hr.2.2.2.1,inv_entryK hu (by decide),?_,?_,?_,?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]
    exact hr.2.2.1
  · rw [entryK_frame _ (by decide) (by decide)]
    exact hr.2.2.2.2
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    change (⟨wK (rd u.M 32),wK (rd u.M 33)⟩ : E2) = _
    rw [hr.1,hr.2.1,horner]; rfl
  · intro i hi
    unfold regs at hi
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hframe I (beginAt base n) s (by simp [beginAt,Lo,Prim.dst,regs]) i hi

theorem eval_step (base : Nat) (hlo : regs ≤ base) (I : Array Word) (M : Mem) (j : Nat) (s : St) (hj : base + 2*j + 1 < 2^64)
    (h : EvalInv base M j s) : EvalInv base M (j+1) (decS 36 (semXIR I (sIR multiplyAdd) s)) := by
  obtain ⟨hs,hp,hx,he,hf⟩ := h
  have ha : regs ≤ base+2*j := by omega
  obtain ⟨hi,hp',hx',he',hf'⟩ := multiply_sem I s hs hp ha hj
  refine ⟨inv_decS hi (by decide),?_,?_,?_,?_⟩
  · rw [rd_decS (by decide),hp',show base+2*j+2 = base+2*(j+1) by omega]
  · exact (rd_decS (by decide) _).trans (hx'.trans hx)
  · have eq : rdE2 s.M (base+2*j) = rdE2 M (base+2*j) :=
      rdE2_of_frame (hf _ ha) (hf _ (by omega))
    have hz : rdK s.M 186 = rdK M 186 := congrArg wK hx
    rw [rdE2_of_frame (rd_decS (by decide : 36 ≠ 32) _) (rd_decS (by decide : 36 ≠ 32+1) _),
      he',he,hz,eq,horner]
  · intro i hir
    unfold regs at hir
    exact (rd_decS (by omega) _).trans ((hf' i hir).trans (hf i hir))


theorem at_sem (base n : Nat) (hlo : regs ≤ base) (hhi : base+2*n < 2^64)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    EvalInv base s.M n (semXIR I (evaluateAt base n) s) := by
  obtain ⟨hu,hn,h0⟩ := eval_start base n I s hs
  exact loopK_run I (c := 36) (n := 35) (sIR multiplyAdd) (EvalInv base s.M)
    _ hu (by decide) (by decide) (by decide) hn (by omega) h0
    (fun j v hj hh => eval_step base hlo I s.M j v (by omega) hh)

theorem eval_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (P : Polynomial E2) (h : Table l P s.M) :
    let v := semXIR I (evaluate l) s
    Inv v.M ∧ rdE2 v.M 32 = P.eval (algebraMap K E2 (rdK s.M 186)) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  have hb := (terms_bound l).1
  obtain ⟨hv,_,_,he,hf⟩ := at_sem coeffBase (terms l) (by decide)
    (by unfold coeffBase; omega) I s hs
  exact ⟨hv,he.trans (table_eval l P _ h _),hf⟩
end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Lvm6.V (RndF)
open Rows (coordWord atRow)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def compareBoth : XIR := .blk [
    .op .eq 208 16 32,.op .eq 207 17 33,.op .and 208 208 207]
def checkRow (l : Fin 3) : XIR := .seq (program l) (.seq (evaluate l) compareBoth)

theorem check_static (l : Fin 3) : Rows.SafeTest (checkRow l) ∧
    ∀ i, 95 ≤ i → i ≠ 207 → i ≠ 208 → ¬ Writes (checkRow l) i := by
  obtain ⟨hw,hn,ho,hk⟩ := program_good l
  obtain ⟨⟨aw,an,ao,_,_⟩,_,_,af⟩ := eval_static l
  have keep (i : Nat) (hi : 95 ≤ i) (h7 : i ≠ 207) (h8 : i ≠ 208) : ¬ Writes (checkRow l) i := by
    have ha := hk i (by unfold Keep; omega)
    have hb := af i (by omega) (by omega)
    simp [checkRow,compareBoth,Writes,Prim.dst,ha,hb,Ne.symm h7,Ne.symm h8]
  exact ⟨⟨⟨hw,aw,by simp [compareBoth,WF,Prim.dst]⟩,⟨hn,an,by simp [compareBoth,NoLoopT]⟩,
      by simp [checkRow,compareBoth,hasOut,ho,ao],keep _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide)⟩,keep⟩

theorem compare_sem (I : Array Word) (s : St) (hs : Inv s.M) :
    rd (semXIR I compareBoth s).M 208 ≠ 0 ↔ rdE2 s.M 16 = rdE2 s.M 32 := by
  have he : rdE2 s.M 16 = rdE2 s.M 32 ↔ rd s.M 16 = rd s.M 32 ∧ rd s.M 17 = rd s.M 33 := by
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    simp only [QuadraticAlgebra.mk.injEq,wK_inj]
  rw [he,compareBoth,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,XOp.eval]
  split_ifs <;> simp_all

theorem check_sem (l : Fin 3) (rs : List RndF) (P : Polynomial E2) (I : Array Word)
    (s : St) (hs : Inv s.M) (b : ByteArray) (hb : b.size = Roots.width l)
    (hr : ∀ i < Rows.lanes l, rd s.M (150+i) = words b i) (hc : Challenges l rs s.M)
    (ht : Table l P s.M) :
    let v := semXIR I (checkRow l) s
    (rd v.M 208 ≠ 0 ↔ folded l rs (rd s.M 186) b = P.eval (algebraMap K E2 (rdK s.M 186))) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let u := semXIR I (program l) s
  let v := semXIR I (evaluate l) u
  obtain ⟨hh,hf⟩ := program_sem l rs I s hs b hb hr hc
  have hu : Inv u.M := inv_sem I (program_good l).1 hs
  have hx : rdK u.M 186 = rdK s.M 186 :=
    congrArg wK (frame I _ s (program_good l).1 hs 186 (by decide)
      ((program_good l).2.2.2 _ (by unfold Keep; omega)))
  have ht' : Table l P u.M := by
    refine ⟨ht.1,fun j hj => ?_⟩
    have ha : regs ≤ coeffBase+2*j := by unfold coeffBase regs; omega
    exact (rdE2_of_frame (hf _ ha) (hf _ (by omega))).trans (ht.2 j hj)
  obtain ⟨hv,he,hg⟩ := eval_sem l I u hu P ht'
  have keep (i : Nat) (hi : i < 32) (hj : 9 ≤ i) : rd v.M i = rd u.M i :=
    frame I _ u (eval_static l).1.1 hu i (by unfold regs; omega)
      ((eval_static l).2.2.2 i hj (.inl hi))
  have eq : rdE2 v.M 16 = rdE2 u.M 16 := rdE2_of_frame
    (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
  change rdE2 u.M 16 = _ at hh
  change rdE2 v.M 32 = _ at he
  refine ⟨(compare_sem I v hv).trans ?_,fun i hi => ?_⟩
  · rw [eq,hh,he,hx]
  · exact (hframe I compareBoth v (by simp [compareBoth,Lo,Prim.dst,regs]) i hi).trans
      ((hg i hi).trans (hf i hi))

variable {l : Fin 3}
def payload (L : Log) (f : Wire.Front) (i : Fin (2^Roots.height l)) : ByteArray :=
  ⟨((atRow L f i).drop 1).toArray⟩

open scoped Classical in
noncomputable def agrees (rs : List RndF) (P : Polynomial E2) (L : Log) (f : Wire.Front)
    (M : Mem) (i : Fin (2^Roots.height l)) : Bool :=
  decide (folded l rs (coordWord M i) (payload L f i) =
    P.eval (algebraMap K E2 (wK (coordWord M i))))

theorem arithmetic_agreement (rs : List RndF) (P : Polynomial E2) (I : Array Word)
    (L : Log) (f : Wire.Front) (M : Mem) (hc : Challenges l rs M) (ht : Table l P M) :
    Rows.Agreement (l := l) I L f M (agrees rs P L f M) (checkRow l) := by
  intro i s hs hout _ hv hx hr
  have read (k : Nat) (hk : Rows.positions+65554 ≤ k) : rdE2 s.M k = rdE2 M k := by
    have hreg : regs ≤ Rows.positions+65554 := by decide
    exact rdE2_of_frame (hout.2.2 k (hreg.trans hk) (.inr hk))
      (hout.2.2 (k+1) (Nat.le_succ_of_le (hreg.trans hk)) (.inr (Nat.le_succ_of_le hk)))
  have hc' : Challenges l rs s.M := by
    refine ⟨hc.1,fun j hj => ?_⟩
    have ha := (challenge_bounds l hj).2.2.1
    rw [read _ ha,read _ (by omega)]
    exact hc.2 j hj
  have ht' : Table l P s.M := by
    refine ⟨ht.1,fun j hj => ?_⟩
    have ha : Rows.positions+65554 ≤ coeffBase := by decide
    exact (read _ (by omega)).trans (ht.2 j hj)
  have hb : (payload L f i).size = Roots.width l := by
    have h := hv.1.1
    change ((atRow L f i).drop 1).toArray.size = _
    rw [List.size_toArray,List.length_drop,h]; omega
  have hr' : ∀ k < Rows.lanes l, rd s.M (150+k) = words (payload L f i) k := by
    simpa [payload,words] using hr
  obtain ⟨he,hf⟩ := check_sem l rs P I s hs _ hb hr' hc' ht'
  have keep (k : Nat) (ha : 95 ≤ k) (hb' : k < regs) (h7 : k ≠ 207) (h8 : k ≠ 208) :=
    frame I _ s (check_static l).1.1 hs k hb' ((check_static l).2 k ha h7 h8)
  refine ⟨keep _ (by decide) (by decide) (by decide) (by decide),hf,he.trans ?_,
    keep _ (by decide) (by decide) (by decide) (by decide)⟩
  rw [Lvm.X.rdK,hx,agrees,decide_eq_true_eq]

def selectRows (l : Fin 3) : XIR := Rows.collect l (Rows.eligible (checkRow l))

theorem check_cost (l : Fin 3) (t : Nat) :
    sizeIR (checkRow l) = (if l = 0 then 8890 else 2170) ∧
    cost (checkRow l) t = (if l = 0 then 2892694 else if l = 1 then 182526 else 13566) := by
  obtain ⟨_,hs,ht,_⟩ := eval_static l
  obtain ⟨ha,hb⟩ := tree_cost l (rounds l) 0 16 t
  simp only [checkRow,program,compareBoth,sizeIR,cost,hs,ht,blkSteps,List.length_cons,List.length_nil]
  unfold rounds terms at *
  split_ifs at * <;> norm_num at ha hb ⊢ <;> omega

theorem select_budget (t : Nat) :
    cost (selectRows 0) t + cost (selectRows 1) t + cost (selectRows 2) t = 66176558301247 ∧
    sizeIR (selectRows 0) + sizeIR (selectRows 1) + sizeIR (selectRows 2) = 16701 := by
  obtain ⟨hc,hs⟩ := Rows.collection_budget checkRow (fun l => (check_static l).1) t
  dsimp only at hc hs
  unfold selectRows
  rw [hc,hs,(check_cost 0 t).1,(check_cost 1 t).1,(check_cost 2 t).1,
    (check_cost 0 t).2,(check_cost 1 t).2,(check_cost 2 t).2]
  decide

/-- After preparing a target, the sorted log index and domain tables
must still have the values established by the prefix. -/
structure Ready (c : Digest) (π : Proof) (L : Log) (s : St) : Prop where
  inv : Inv s.M
  size : XB.mem6B ≤ s.M.size
  offset : rd s.M 209 = toWord (posL π.size)
  sorted : Sorted4 (posL π.size) (crTape c π L) L (fun k => rd s.M (XB.mem6B+k))
  points : ∀ (l : Fin 3) (i : Fin (2^Roots.height l)),
    DomainLog.point s.M l.val i.val = (DomainLog.lookup L l.val (i.val/4)).map
      (fun e => Wire.le (Wire.bytes e.2) (8*(i.val%4)) 8)

theorem ready_prefix (c : Digest) (π : Proof) (L : Log) (dom : W.InDomW c π L)
    (hn : (L.map Prod.fst).Nodup) :
    Ready c π L (Wire.preOutput Index.indexedPrefix (extractorInput c π L)) := by
  obtain ⟨hs,hp,hi,ht⟩ := Index.ready c π L dom hn
  refine ⟨hs,?_,hp,hi,fun l i => ht _ _ l.isLt ?_⟩
  · simp only [Wire.preOutput,size_sem,initSt_M,size_runPrims,Array.size_replicate]
    omega
  · apply Nat.div_lt_of_lt_mul
    have hh : 2^Roots.height l = 4 * DomainLog.groups l.val := by fin_cases l <;> decide
    rw [← hh]
    exact i.isLt

theorem ready_after {c : Digest} {π : Proof} {L : Log} {s v : St} (h : Ready c π L s)
    (hv : Inv v.M) (he : Rows.Outside s.M v.M) : Ready c π L v := by
  refine ⟨hv,he.1.symm ▸ h.size,he.2.1.trans h.offset,?_,fun l i =>
    (Rows.point_outside he i).trans (h.points l i)⟩
  have eq : (fun k => rd v.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
    funext k
    exact he.2.2 _ (by unfold regs XB.mem6B; omega)
      (.inr (Nat.le_trans (by decide : Rows.positions+65554 ≤ XB.mem6B) (Nat.le_add_right _ _)))
  rw [eq]; exact h.sorted

theorem indexed_matches (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (h : Ready c π L s) (l : Fin 3) (rs : List RndF) (P : Polynomial E2)
    (hc : Challenges l rs s.M) (ht : Table l P s.M) :
    let ok := Rows.matchesAt L f s.M (agrees (l := l) rs P L f s.M)
    let x := coordWord (l := l) s.M
    let xs := List.finRange (2^Roots.height l)
    let ys := Select.pick x ok xs (Rows.quota l)
    let v := semXIR (crTape c π L) (selectRows l) s
    Rows.quota l ≤ ((xs.filter ok).toFinset.image x).card →
    Ready c π L v ∧ Rows.Outside s.M v.M ∧ Rows.Stores x v.M ys ∧ (ys.map x).Nodup ∧
    ys.length = Rows.quota l ∧ ∀ i ∈ ys,
      Rows.shape l (atRow L f i) ∧ folded l rs (x i) (payload L f i) =
        P.eval (algebraMap K E2 (wK (x i))) ∧
      ∃ e, DomainLog.lookup L l.val (i.val/4) = some e ∧
        x i = toWord (Wire.le (Wire.bytes e.2) (8*(i.val%4)) 8) := by
  intro ok x xs ys v enough
  obtain ⟨hv,he,hstore,hnd,hq,ha⟩ := Rows.collect_exact vk c π L f hd hlen dom s h.inv h.size
    h.offset h.sorted _ (check_static l).1 (arithmetic_agreement rs P _ L f s.M hc ht) enough
  refine ⟨ready_after h hv he,he,hstore,hnd,hq,fun i hi => ?_⟩
  obtain ⟨⟨hshape,hvis⟩,hok⟩ := ha i hi
  refine ⟨hshape,of_decide_eq_true hok,?_⟩
  rw [h.points l i] at hvis
  cases e : DomainLog.lookup L l.val (i.val/4) with
  | none => simp [e] at hvis
  | some a =>
    refine ⟨a,rfl,?_⟩
    unfold x coordWord
    rw [h.points l i,e]; rfl
end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.Samples
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
open Rows (lanes quota)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- The decoder needs the two child columns in slot order at level
zero. Later levels need both limbs of every extension element. -/
def width (l : Fin 3) : Nat := if l = 0 then 2 else 32
def column (l : Fin 3) (k : Nat) : Nat := if l = 0 then 7-k else k
def base : Nat := 2^33 + 2^22
def start (l : Fin 3) (j : Nat) := base + j * width l
def stop (l : Fin 3) := start l (quota l)

theorem column_lt (l : Fin 3) (k : Nat) (hk : k < width l) :
    column l k < lanes l ∧ 150+column l k < 200 := by
  unfold column Rows.lanes width at *
  split_ifs at * <;> omega

theorem limits (l : Fin 3) :
    0 < width l ∧ regs ≤ base ∧ Rows.positions+65554 ≤ base ∧
    RowFold.coeffBase + 2*RowFold.terms l ≤ base ∧ stop l < XB.mem6B := by
  fin_cases l <;> decide

theorem start_step (l : Fin 3) (j : Nat) : start l (j+1) = start l j + width l := by
  simp [start,Nat.add_mul,Nat.add_assoc]

theorem start_mono (l : Fin 3) {i j : Nat} (h : i ≤ j) : start l i ≤ start l j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def inc (p : Nat) : XIR := .blk [.op .add p p cOne]

theorem inc_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : 9 ≤ p) (hr : p < regs) {j : Nat} (hj : rd s.M p = toWord j) :
    let v := semXIR I (inc p) s
    Inv v.M ∧ rd v.M p = toWord (j+1) ∧ ∀ i, i ≠ p → rd v.M i = rd s.M i := by
  have hw : WF (inc p) := by simp [inc,WF,Prim.dst]; omega
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_sem I hw hs,?_⟩
  rw [inc,kc_blk_rd (by simp [Prim.dst]; unfold regs at hr; omega) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,XOp.eval,hj,hone,toWord_add]
  · intro i hi; simp [kcEval,kcStep,upd,hi]

def scatter (l : Fin 3) : Nat → XIR
  | 0 => .blk []
  | k+1 => .seq (scatter l k) (.seq (.store 200 (150+column l k)) (inc 200))

theorem scatter_static (l : Fin 3) (n : Nat) : WF (scatter l n) ∧ NoLoopT (scatter l n) ∧
    hasOut (scatter l n) = false ∧ ¬ Writes (scatter l n) 196 ∧
    sizeIR (scatter l n) = 1+8*n ∧ ∀ t, cost (scatter l n) t = 1+7*n := by
  induction n with
  | zero => simp [scatter,WF,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨hw,hn,ho,hc,hz,ht⟩ := ih
    simp [scatter,inc,WF,NoLoopT,hasOut,Writes,Prim.dst,cTmp,sizeIR,cost,blkSteps,hw,hn,ho,hc,hz,ht]
    omega

theorem scatter_sem (l : Fin 3) (n : Nat) (hn : n ≤ width l) (I : Array Word)
    (s : St) (hs : Inv s.M) {p : Nat} (hp : rd s.M 200 = toWord p)
    (hlo : regs ≤ p) (hhi : p+n ≤ XB.mem6B) (hz : XB.mem6B ≤ s.M.size) :
    let v := semXIR I (scatter l n) s
    Inv v.M ∧ rd v.M 200 = toWord (p+n) ∧
    ∀ i, i ≠ cTmp → i ≠ 200 → rd v.M i =
      if p ≤ i ∧ i < p+n then rd s.M (150+column l (i-p)) else rd s.M i := by
  induction n with
  | zero =>
    rw [scatter,Rows.empty_block]
    exact ⟨hs,hp,fun i _ _ => by simp⟩
  | succ n ih =>
    let u := semXIR I (scatter l n) s
    let v := semXIR I (.store 200 (150+column l n)) u
    obtain ⟨hu,ha,hf⟩ := ih (by omega) (by omega)
    have hsize : p+n < u.M.size := by unfold u; rw [size_sem]; omega
    obtain ⟨he,hg,hv⟩ := store_sem I u hu (v := 150+column l n) (by decide)
      (by unfold cTmp; omega) ha (by omega) (by unfold XB.mem6B at hhi; omega) hsize
    unfold regs at hlo
    have hc : rd v.M 200 = toWord (p+n) := (hg 200 (by omega) (by decide)).trans ha
    obtain ⟨hw,hb,hk⟩ := inc_sem I v hv (by decide) (by decide) hc
    rw [scatter,semXIR_seq,semXIR_seq]
    refine ⟨hw,by rw [hb,Nat.add_assoc],fun i hi hj => ?_⟩
    rw [hk i hj]
    by_cases h : i = p+n
    · subst i
      have hh := (column_lt l n hn).2
      rw [he,hf _ (by unfold cTmp; omega) (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),Nat.add_sub_cancel_left]
    · rw [hg i h hi,hf i hi hj]
      split_ifs <;> first | rfl | omega
end Lvm6.Balanced.Samples

namespace Lvm6.Balanced.Samples
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
open Rows (quota positions atRow)
open Roots (height)
open RowFold (Ready)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

def setup (l : Fin 3) : XIR := .blk [
    .const 198 (toWord positions),.const 200 (toWord base),.const 197 (toWord (quota l))]
def visit (l : Fin 3) : XIR := .seq (.load crP 198) (.seq (Rows.load l)
    (.seq (scatter l (width l)) (inc 198)))
def build (l : Fin 3) : XIR :=
  .seq (setup l) (.loopK 196 197 (toWord (quota l)) (visit l))

theorem untouched (l : Fin 3) :
    ¬ Writes (Rows.load l) 196 ∧ ¬ Writes (Rows.load l) 198 ∧ ¬ Writes (Rows.load l) 200 := by
  simp only [Rows.touches_spec]
  fin_cases l <;> decide

theorem build_static (l : Fin 3) : WF (build l) ∧ NoLoopT (build l) ∧ hasOut (build l) = false ∧
    sizeIR (build l) = 581+16*Rows.lanes l+8*width l ∧
    ∀ t, cost (build l) t = 14+quota l*(6626+6532*height l+16*Rows.lanes l+7*width l) := by
  obtain ⟨hw,hn,ho,hz,ht⟩ := Rows.load_static l
  obtain ⟨aw,an,ao,ac,az,at'⟩ := scatter_static l (width l)
  have hc := (untouched l).1
  have hb : quota l < 2^64 := by have := Rows.quota_bound l; omega
  simp [build,setup,visit,inc,WF,Writes,Prim.dst,NoLoopT,hasOut,sizeIR,cost,blkSteps,regs,cTmp,
    crP,hw,hn,ho,hz,ht,aw,an,ao,ac,az,at',hc,toNat_toWord hb]
  constructor
  · omega
  · ring

/-- Only the occupied sample area may differ. The region grows by one
row per iteration. -/
def Frame (l : Fin 3) (j : Nat) (M N : Mem) : Prop :=
  N.size = M.size ∧ rd N 209 = rd M 209 ∧
  ∀ i, regs ≤ i → (i < base ∨ start l j ≤ i) → rd N i = rd M i

theorem frame_ready {c : Digest} {π : Proof} {L : Log} {s v : St} (h : Ready c π L s)
    {l : Fin 3} {j : Nat} (hj : j ≤ quota l) (hv : Inv v.M) (he : Frame l j s.M v.M) :
    Ready c π L v := by
  have hb : start l j < XB.mem6B := (start_mono l hj).trans_lt (limits l).2.2.2.2
  refine ⟨hv,he.1.symm ▸ h.size,he.2.1.trans h.offset,?_,?_⟩
  · have eq : (fun k => rd v.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact he.2.2 _ (by unfold regs XB.mem6B; omega) (.inr (by omega))
    rw [eq]; exact h.sorted
  · intro a i
    rw [← h.points a i]
    have hn : height a ≤ 24 := by fin_cases a <;> decide
    have hs := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨ha,hb',_⟩ := DomainLog.slot_bounds a.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (a.val+1) ≤ base := by unfold DomainLog.base base; have := a.isLt; omega
    unfold DomainLog.point
    rw [he.2.2 _ (by omega) (.inl (by omega)),he.2.2 _ (by omega) (.inl (by omega))]

variable {l : Fin 3}
abbrev Position (l : Fin 3) := Fin (2^height l)
def wire (L : Log) (f : Wire.Front) (i : Position l) (k : Nat) : Word :=
  (packBytes ((atRow L f i).drop 1)).getD (column l k) 0

def Filled (L : Log) (f : Wire.Front) (ys : List (Position l)) (j : Nat) (M : Mem) : Prop :=
  ∀ i (hi : i < ys.length), i < j → ∀ k < width l,
    rd M (start l i+k) = wire L f ys[i] k

def Loop (L : Log) (f : Wire.Front) (ys : List (Position l)) (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 198 = toWord (positions+j) ∧ rd v.M 200 = toWord (start l j) ∧
    Frame l j M v.M ∧ Filled L f ys j v.M

theorem initial (L : Log) (f : Wire.Front) (ys : List (Position l)) (I : Array Word)
    (s : St) (hs : Inv s.M) :
    let u := semXIR I (setup l) s
    Inv u.M ∧ rd u.M 197 = toWord (quota l) ∧
    Loop L f ys s.M 0 ⟨entryK 196 197 (toWord (quota l)) u.M,u.o⟩ := by
  let u := semXIR I (setup l) s
  have hw : WF (setup l) := by simp [setup,WF,Prim.dst]
  have hu : Inv u.M := inv_sem I hw hs
  have hr : rd u.M 198 = toWord positions ∧ rd u.M 200 = toWord base ∧
      rd u.M 197 = toWord (quota l) ∧ rd u.M 209 = rd s.M 209 := by
    unfold u setup
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  dsimp only [Loop,Frame]
  refine ⟨hu,hr.2.2.1,inv_entryK hu (by decide),?_,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]; exact hr.1
  · rw [entryK_frame _ (by decide) (by decide)]; simpa [start] using hr.2.1
  · simp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hr.2.2.2
  · intro i hi _
    unfold regs at hi
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hframe I (setup l) s (by simp [setup,Lo,Prim.dst,regs]) i hi
  · intro i _ hi; omega

theorem Loop.keep {L : Log} {f : Wire.Front} {ys : List (Position l)} {M : Mem}
    {j : Nat} {s v : St} (h : Loop L f ys M j s) (hv : Inv v.M)
    (hz : v.M.size = s.M.size) (hp : rd v.M 198 = rd s.M 198)
    (hd : rd v.M 200 = rd s.M 200) (ho : rd v.M 209 = rd s.M 209)
    (hf : ∀ i, regs ≤ i → rd v.M i = rd s.M i) : Loop L f ys M j v := by
  obtain ⟨_,ha,hb,⟨hs,he,hg⟩,hh⟩ := h
  refine ⟨hv,hp.trans ha,hd.trans hb,⟨hz.trans hs,ho.trans he,
    fun i hi e => (hf i hi).trans (hg i hi e)⟩,fun i hi hj k hk => ?_⟩
  have := (limits l).2.1
  exact (hf _ (by unfold start; omega)).trans (hh i hi hj k hk)

theorem read_one (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (h : Ready c π L s) {x : Position l → Word} {ys : List (Position l)}
    (hs : Rows.Stores x s.M ys) (hq : ys.length = quota l)
    (shaped : ∀ i ∈ ys, Rows.shape l (atRow L f i))
    (j : Nat) (v : St) (hj : j < quota l) (hv : Loop L f ys s.M j v) :
    let I := crTape c π L
    let w := semXIR I (Rows.load l) (semXIR I (.load crP 198) v)
    Loop L f ys s.M j w ∧
    ∀ k < width l, rd w.M (150+column l k) = wire L f (ys.get ⟨j,by omega⟩) k := by
  let I := crTape c π L
  let u := semXIR I (.load crP 198) v
  let w := semXIR I (Rows.load l) u
  have hj' : j < ys.length := hj.trans_eq hq.symm
  have hb := Rows.quota_bound l
  have hpos : rd v.M (positions+j) = toWord ys[j].val := by
    have := (limits l).2.2.1
    rw [hv.2.2.2.1.2.2 _ (by unfold regs positions Rows.coords Rows.countAddr; omega) (.inl (by omega))]
    exact (hs.2 j hj').2
  obtain ⟨he,hf,hu⟩ := load_sem I v hv.1 (d := crP) (by decide) (by decide) hv.2.1
    (by unfold positions Rows.coords Rows.countAddr; omega)
  have hu' : Loop L f ys s.M j u := hv.keep hu (size_sem ..) (hf 198 (by decide))
    (hf 200 (by decide)) (hf 209 (by decide))
    (fun i hi => hf i (by unfold regs at hi; unfold crP; omega))
  have hr : Ready c π L u := frame_ready h hj.le hu hu'.2.2.2.1
  obtain ⟨_,_,hq'⟩ := Rows.load_any vk c π L f l hd hlen dom u hu hr.offset hr.sorted
    (he.trans hpos) ys[j].isLt
  obtain ⟨hw,ho,_,hg⟩ := Rows.load_keep l I u hu
  have wf := (Rows.load_static l).1
  obtain ⟨_,ha,hb'⟩ := untouched l
  refine ⟨hu'.keep hw (size_sem ..) (frame I _ u wf hu _ (by decide) ha)
    (frame I _ u wf hu _ (by decide) hb') ho hg,fun k hk => ?_⟩
  exact hq' (shaped _ (List.getElem_mem hj')) _ (column_lt l k hk).1

theorem write_one (I : Array Word) (L : Log) (f : Wire.Front) (M : Mem)
    (hz : XB.mem6B ≤ M.size) (ys : List (Position l)) (hq : ys.length = quota l)
    (j : Nat) (v : St) (hj : j < quota l) (hv : Loop L f ys M j v)
    (row : ∀ k < width l, rd v.M (150+column l k) = wire L f (ys.get ⟨j,by omega⟩) k) :
    Loop L f ys M (j+1) (decS 196 (semXIR I (inc 198) (semXIR I (scatter l (width l)) v))) := by
  obtain ⟨hi,hp,hd,⟨hs,ho,hf⟩,hh⟩ := hv
  have ha := (limits l).2.1
  have hlo : regs ≤ start l j := by unfold start; omega
  have hhi : start l j+width l ≤ XB.mem6B := by
    rw [← start_step]
    exact (start_mono l hj).trans (limits l).2.2.2.2.le
  let u := semXIR I (scatter l (width l)) v
  let w := semXIR I (inc 198) u
  obtain ⟨hu,hend,hg⟩ := scatter_sem l _ le_rfl I v hi hd hlo hhi (hs.symm ▸ hz)
  have h198 : rd u.M 198 = toWord (positions+j) := by
    unfold regs at hlo
    rw [hg 198 (by decide) (by decide),ite_eq_right (by omega),hp]
  obtain ⟨hw,hn,hk⟩ := inc_sem I u hu (by decide) (by decide) h198
  have heap (a : Nat) (hr : regs ≤ a) : rd (decS 196 w).M a =
      if start l j ≤ a ∧ a < start l (j+1) then rd v.M (150+column l (a-start l j)) else rd v.M a := by
    unfold regs at hr
    rw [rd_decS (by omega),hk _ (by omega),hg _ (by unfold cTmp; omega) (by omega),start_step]
  refine ⟨inv_decS hw (by decide),?_,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [rd_decS (by decide),hn,Nat.add_assoc]
  · rw [rd_decS (by decide),hk _ (by decide),hend,start_step]
  · simp only [size_decS,size_sem,hs]
  · unfold regs at hlo
    rw [rd_decS (by decide),hk _ (by decide),hg _ (by decide) (by decide),ite_eq_right (by omega),ho]
  · intro a hr he
    have hmono : start l j ≤ start l (j+1) := start_mono l (Nat.le_succ j)
    have hbase : base ≤ start l j := by unfold start; omega
    rw [heap a hr,ite_eq_right (by omega),hf a hr (by omega)]
  · intro i hi' hij k hkw
    have hr : regs ≤ start l i+k := by unfold start; omega
    rw [heap _ hr]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|hlt
    · rw [ite_eq_left (by rw [start_step]; omega),Nat.add_sub_cancel_left]
      exact row k hkw
    · have hlt' := start_mono l hlt
      rw [start_step] at hlt'
      rw [ite_eq_right (by omega)]
      exact hh i hi' hlt k hkw

theorem frame_stores {x : Position l → Word} {ys : List (Position l)} {M N : Mem}
    (hs : Rows.Stores x M ys) (hq : ys.length = quota l) (he : Frame l (quota l) M N) :
    Rows.Stores x N ys := by
  refine ⟨(he.2.2 _ (by decide) (.inl (by decide))).trans hs.1,fun j hj => ?_⟩
  have hb : j < 65554 := (hj.trans_eq hq).trans_le (Rows.quota_bound l)
  have hc : regs ≤ Rows.coords ∧ Rows.coords+65554 = positions ∧ positions+65554 ≤ base := by decide
  rw [he.2.2 _ (by omega) (.inl (by omega)),he.2.2 _ (by omega) (.inl (by omega))]
  exact hs.2 j hj

theorem build_run (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (h : Ready c π L s) {x : Position l → Word} {ys : List (Position l)}
    (hs : Rows.Stores x s.M ys) (hq : ys.length = quota l)
    (shaped : ∀ i ∈ ys, Rows.shape l (atRow L f i)) :
    let v := semXIR (crTape c π L) (build l) s
    Ready c π L v ∧ Rows.Stores x v.M ys ∧ Frame l (quota l) s.M v.M ∧
      Filled L f ys (quota l) v.M := by
  let I := crTape c π L
  let u := semXIR I (setup l) s
  obtain ⟨hu,hn,h0⟩ := initial L f ys I s h.inv
  have step' (j : Nat) (v : St) (hj : j < quota l) (hv : Loop L f ys s.M j v) :
      Loop L f ys s.M (j+1) (decS 196 (semXIR I (visit l) v)) := by
    obtain ⟨hw,hr⟩ := read_one vk c π L f hd hlen dom s h hs hq shaped j v hj hv
    rw [visit,semXIR_seq,semXIR_seq,semXIR_seq]
    exact write_one I L f s.M h.size ys hq j _ hj hw hr
  have hb := Rows.quota_bound l
  obtain ⟨hv,_,_,he,hf⟩ := loopK_run I (c := 196) (n := 197) (visit l) (Loop L f ys s.M)
    u hu (by decide) (by decide) (by decide) hn (by omega) h0 step'
  exact ⟨frame_ready h le_rfl hv he,frame_stores hs hq he,he,hf⟩

theorem build_budget (t : Nat) :
    cost (build 0) t + cost (build 1) t + cost (build 2) t = 11427216810 ∧
    sizeIR (build 0) + sizeIR (build 1) + sizeIR (build 2) = 3711 := by
  obtain ⟨_,_,_,a,b⟩ := build_static 0
  obtain ⟨_,_,_,c,d⟩ := build_static 1
  obtain ⟨_,_,_,e,f⟩ := build_static 2
  rw [a,b,c,d,e,f]; decide
end Lvm6.Balanced.Samples

namespace Lvm6.Balanced.Samples
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB LeanVM.Parameters
open RowFold (Ready rounds terms)
open Rows (quota coordWord atRow)
open Lvm6.V (RndF)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def extract (l : Fin 3) : XIR := .seq (RowFold.selectRows l) (build l)

theorem extract_static (l : Fin 3) :
    WF (extract l) ∧ NoLoopT (extract l) ∧ hasOut (extract l) = false := by
  obtain ⟨hw,hn,ho,_,_⟩ := Rows.collect_static l (Rows.eligible_static (RowFold.check_static l).1).1
  obtain ⟨aw,an,ao,_,_⟩ := build_static l
  exact ⟨⟨hw,aw⟩,⟨hn,an⟩,by simp [extract,RowFold.selectRows,hasOut,ho,ao]⟩

theorem extract_budget (t : Nat) :
    cost (extract 0) t + cost (extract 1) t + cost (extract 2) t = 66187985518060 ∧
    sizeIR (extract 0) + sizeIR (extract 1) + sizeIR (extract 2) = 20415 := by
  obtain ⟨ha,hb⟩ := RowFold.select_budget t
  obtain ⟨hc,hd⟩ := build_budget t
  simp only [extract,cost,sizeIR]; omega

variable {l : Fin 3}
noncomputable def picked (l : Fin 3) (rs : List RndF) (P : Polynomial E2) (L : Log) (f : Wire.Front)
    (M : Mem) := Rows.matchesAt L f M (RowFold.agrees (l := l) rs P L f M)

def Batch (L : Log) (f : Wire.Front) (M : Mem) (x : Position l → Word)
    (ys : List (Position l)) : Prop :=
  ys.length = quota l ∧ (ys.map x).Nodup ∧ Rows.Stores x M ys ∧ Filled L f ys (quota l) M ∧
    ∀ i ∈ ys, Rows.shape l (atRow L f i)

theorem extract_run (vk c : Digest) (π : Proof) (L : Log) (f : Wire.Front)
    (hd : Wire.decode vk c π = some f) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π L)
    (s : St) (h : Ready c π L s) (l : Fin 3) (rs : List RndF) (P : Polynomial E2)
    (hc : RowFold.Challenges l rs s.M) (ht : RowFold.Table l P s.M) :
    let ok := picked l rs P L f s.M
    let x := coordWord (l := l) s.M
    let xs := List.finRange (2^Roots.height l)
    let ys := Select.pick x ok xs (quota l)
    let v := semXIR (crTape c π L) (extract l) s
    quota l ≤ ((xs.filter ok).toFinset.image x).card →
    Ready c π L v ∧ Batch L f v.M x ys ∧
    ∀ i ∈ ys, RowFold.folded l rs (x i) (RowFold.payload L f i) =
      P.eval (algebraMap K E2 (wK (x i))) := by
  intro ok x xs ys v enough
  obtain ⟨hu,_,hs,hn,hq,ha⟩ := RowFold.indexed_matches vk c π L f hd hlen dom s h l rs P hc ht enough
  have shape : ∀ i ∈ ys, Rows.shape l (atRow L f i) := fun i hi => (ha i hi).1
  obtain ⟨hv,he,_,hf⟩ := build_run vk c π L f hd hlen dom _ hu hs hq shape
  exact ⟨hv,⟨hq,hn,he,hf,shape⟩,fun i hi => (ha i hi).2.1⟩

def laneIndex (l : Fin 3) (k : Nat) : Nat := if l = 0 then 30+k else k/2
def project (l : Fin 3) (k : Nat) : E2 →+ K where
  toFun z := if l = 0 ∨ k%2 = 0 then z.re else z.im
  map_zero' := by split <;> rfl
  map_add' _ _ := by split <;> rfl

theorem project_linear (l : Fin 3) (k : Nat) (a : E2) (b : K) :
    project l k (a * algebraMap K E2 b) = project l k a * b := by
  simp [project]

theorem source_index (l : Fin 3) (k : Nat) (hk : k < width l) :
    laneIndex l k < 2^rounds l ∧
    RowFold.source l (laneIndex l k) (if l = 0 ∨ k%2 = 0 then 0 else 1) = some (column l k) := by
  unfold laneIndex rounds RowFold.source column width at *
  split_ifs at * <;> simp_all <;> omega

theorem projected (L : Log) (f : Wire.Front) (i : Position l) (h : Rows.shape l (atRow L f i))
    (k : Nat) (hk : k < width l) :
    wK (wire L f i k) = project l k (FE2.toE2 (Wire.lane l.val (RowFold.payload L f i) (laneIndex l k))) := by
  have hb : (RowFold.payload L f i).size = Roots.width l := by
    change ((atRow L f i).drop 1).toArray.size = _
    rw [List.size_toArray,List.length_drop,h.1]; omega
  obtain ⟨ha,he⟩ := source_index l k hk
  rw [← RowFold.lane_wire l _ hb _ ha]
  by_cases hh : l = 0 ∨ k%2 = 0
  · rw [ite_eq_left hh] at he
    simp [project,RowFold.lane,hh,he,RowFold.access,RowFold.words,RowFold.payload,wire]
  · rw [ite_eq_right hh] at he
    simp [project,RowFold.lane,hh,he,RowFold.access,RowFold.words,RowFold.payload,wire]

open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L : Log} {f : Wire.Front} {M : Mem} {x : Position l → Word} {ys : List (Position l)}

def degree (l : Fin 3) : Nat := terms l - 1
theorem count_eq (l : Fin 3) : quota l = degree l + 2 * rounds l + 1 := by fin_cases l <;> decide

theorem coord_at (h : Batch L f M x ys) (i : Fin ys.length) :
    rd M (Rows.coords + i.val) = x (ys.get i) := (h.2.2.1.2 i.val i.isLt).1

def domain (h : Batch L f M x ys) : Fin ys.length ↪ K where
  toFun i := rdK M (Rows.coords + i.val)
  inj' := by
    intro i j he
    dsimp only [Lvm.X.rdK] at he
    rw [coord_at h i,coord_at h j,wK_inj] at he
    exact (Select.points x ys h.2.1).injective he

def extDomain (h : Batch L f M x ys) : Fin ys.length ↪ E2 where
  toFun i := algebraMap K E2 (domain h i)
  inj' := fun _ _ he => (domain h).injective ((algebraMap K E2).injective he)

def received (L : Log) (f : Wire.Front) (ys : List (Position l))
    (a : Fin (2^rounds l)) (i : Fin ys.length) : E2 :=
  FE2.toE2 (Wire.lane l.val (RowFold.payload L f (ys.get i)) a.val)

def sample (l : Fin 3) (M : Mem) (k j : Nat) : K := rdK M (start l j+k)

theorem sample_eq (h : Batch L f M x ys) (k : Nat) (hk : k < width l) (i : Fin ys.length) :
    sample l M k i.val = project l k (received L f ys ⟨laneIndex l k,(source_index l k hk).1⟩ i) := by
  have he := h.2.2.2.1 i.val i.isLt (i.isLt.trans_eq h.1) k hk
  unfold sample Lvm.X.rdK
  rw [he]
  exact projected L f _ (h.2.2.2.2 _ (List.getElem_mem i.isLt)) k hk

/-- This result connects the machine's actual coordinate and value
cells to the mathematical decoder. The error bound is over full rows,
before projecting to a single limb. -/
theorem decode_input (h : Batch L f M x ys)
    (P : Fin (2^rounds l) → Polynomial E2) (ht : DegLE (degree l) P)
    (miss : ((List.finRange ys.length).toFinset \ agree (extDomain h) P (received L f ys)).card ≤ rounds l)
    (k : Nat) (hk : k < width l) :
    Solver.decode (domain h) (fun i => sample l M k i.val) (degree l) (List.finRange ys.length) =
      Solver.component (project l k) (P ⟨laneIndex l k,(source_index l k hk).1⟩) := by
  have he := Solver.decode_component (domain h) (algebraMap K E2) (project l k)
    (project_linear l k) (List.finRange ys.length) (List.nodup_finRange _)
    (by rw [List.length_finRange,h.1,count_eq]) (extDomain h) (fun _ => rfl) ht miss
    ⟨laneIndex l k,(source_index l k hk).1⟩
  simpa only [sample_eq h k hk] using he

end Lvm6.Balanced.Samples

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (horner horner_sum evaluateAt at_static at_sem)
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Each shift can raise a degree by one. The shifted weights alone
would give a looser bound on the space required by the numerator. -/
def Fits (n : Nat) (u : Row K) := u.num.natDegree < n ∧ u.den.natDegree < n

theorem Fits.succ {n : Nat} {u : Row K} (h : Fits n u) : Fits (n+1) u :=
  ⟨Nat.lt_succ_of_lt h.1,Nat.lt_succ_of_lt h.2⟩

theorem Fits.shift {n : Nat} {u : Row K} (h : Fits n u) (x : K) :
    Fits (n+1) (Solver.shift x u) := by
  have sm (p : K[X]) (hp : p.natDegree < n) :
      ((X-C x)*p).natDegree < n+1 := natDegree_mul_le.trans_lt (by rw [natDegree_X_sub_C]; omega)
  exact ⟨sm _ h.1,sm _ h.2⟩

theorem Fits.combine {n : Nat} {u v : Row K} (h : Fits n u) (g : Fits n v) (a b : K) :
    Fits n (Solver.combine a b u v) := by
  have sm (p q : K[X]) (hp : p.natDegree < n) (hq : q.natDegree < n) :
      (C a*p-C b*q).natDegree < n :=
    (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hp)
      ((natDegree_C_mul_le _ _).trans_lt hq))
  exact ⟨sm _ _ g.1 h.1,sm _ _ g.2 h.2⟩

theorem run_fits {m : Nat} (dom : Fin m ↪ K) (q : Fin m → K) (d : Nat) (xs : List (Fin m)) :
    let p := Solver.run dom q d xs
    Fits (xs.length+1) p.1 ∧ Fits (xs.length+1) p.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp [Solver.run,Solver.initialPair,Fits]
  | append_singleton ys i ih =>
    obtain ⟨h,g⟩ := ih
    rw [show Solver.run dom q d (ys ++ [i]) =
      Solver.step (Solver.run dom q d ys).1 (Solver.run dom q d ys).2 (dom i) (q i)
      by simp [Solver.run,List.foldl_append],List.length_append,List.length_singleton]
    dsimp only [Solver.step]
    split
    · split
      · exact ⟨h.succ,g.succ⟩
      · exact ⟨g.shift _,h.succ⟩
    · split
      · exact ⟨h.shift _,g.succ⟩
      · split
        · exact ⟨h.shift _,(h.combine g _ _).succ⟩
        · exact ⟨g.shift _,(g.combine h _ _).succ⟩

/-- Store numerator and denominator coefficients in adjacent words.
One quadratic Horner pass evaluates both at the same base-field point. -/
def Stored (M : Mem) (p n : Nat) (u : Row K) : Prop :=
  Fits n u ∧ ∀ j < n, rdE2 M (p+2*j) =
    ⟨u.num.coeff (n-1-j),u.den.coeff (n-1-j)⟩

theorem eval_limb (a : Nat → E2) (z : K) (n : Nat) (proj : E2 →+ K)
    (linear : ∀ b x, proj (b * algebraMap K E2 x) = proj b * x) :
    proj (horner a (algebraMap K E2 z) n) = horner (fun i => proj (a i)) z n := by
  induction n with
  | zero => simp [horner]
  | succ n ih => rw [horner,map_add,linear,ih,horner]

theorem stored_eval {M : Mem} {p n : Nat} {u : Row K} (h : Stored M p n u) (z : K) :
    horner (fun i => rdE2 M (p+2*i)) (algebraMap K E2 z) n =
      (⟨u.num.eval z,u.den.eval z⟩ : E2) := by
  have limb (k : Nat) (P : K[X]) (hp : P.natDegree < n)
      (he : ∀ i < n, Samples.project 1 k (rdE2 M (p+2*i)) = P.coeff (n-1-i)) :
      Samples.project 1 k (horner (fun i => rdE2 M (p+2*i)) (algebraMap K E2 z) n) = P.eval z := by
    rw [eval_limb _ _ _ _ (Samples.project_linear 1 k),horner_sum,eval_eq_sum_range' hp]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [he _ (by omega),show n-1-(n-1-i) = i by omega]
  apply QuadraticAlgebra.ext
  · exact limb 0 u.num h.1.1 (fun i hi => by rw [h.2 i hi]; rfl)
  · exact limb 1 u.den h.1.2 (fun i hi => by rw [h.2 i hi]; rfl)

def finish (d : Nat) : List SOp := [.mul d 33 187,.op .xor d 32 d]
def residual (p n d : Nat) : XIR := .seq (evaluateAt p n) (sIR (finish d))

theorem finish_ok {d : Nat} (hd : d = 192 ∨ d = 193) : ∀ o ∈ finish d, o.Ok := by
  simp [finish,SOp.Ok,Trk,regs]; omega

theorem residual_static (p n d : Nat) (hn : n < 2^64) (hd : d = 192 ∨ d = 193) :
    WF (residual p n d) ∧ NoLoopT (residual p n d) ∧ hasOut (residual p n d) = false ∧
    sizeIR (residual p n d) = 78 ∧ (∀ t, cost (residual p n d) t = 34+44*n) ∧
    ∀ i, 38 < i → i ≠ d → ¬ Writes (residual p n d) i := by
  obtain ⟨⟨hw,hl,ho,_,_⟩,hz,hc,hf⟩ := at_static p n hn
  refine ⟨⟨hw,wf_sIR _ (finish_ok hd)⟩,⟨hl,noLoopT_sIR _⟩,?_,?_,?_,?_⟩
  · simp [residual,hasOut,ho,hasOut_sIR]
  · simp [residual,sizeIR,hz,sizeIR_sIR,finish,sSize]
  · intro t; simp [residual,cost,hc,cost_sIR,finish,sCost]; omega
  · intro i hi he
    have := hf i (by omega) (.inr hi)
    simp [residual,Writes,this,writes_sIR_iff,finish,SOp.Wr,SOp.dst,SOp.isMul,he]; omega

theorem finish_sem (I : Array Word) (u : St) (hu : Inv u.M) {d : Nat}
    (hd : d = 192 ∨ d = 193) :
    let v := semXIR I (sIR (finish d)) u
    Inv v.M ∧ rdK v.M d = (rdE2 u.M 32).re + (rdE2 u.M 32).im * rdK u.M 187 ∧
    ∀ i, regs ≤ i → rd v.M i = rd u.M i := by
  obtain ⟨hr,hg,hw,_⟩ := sIR_sem I (rd u.M) _ u (rd u.M) hu (finish_ok hd)
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [finish,sLd,SOp.LdOk])
  refine ⟨hw,?_,hg⟩
  change wK (rd (semXIR I (sIR (finish d)) u).M d) = wK (rd u.M 32) + wK (rd u.M 33) * wK (rd u.M 187)
  rw [hr d (by unfold Trk regs; omega)]
  simp [finish,sRun,SOp.step,show 32 ≠ d by omega,eval_xor,
    wK_xor,mulKW_spec]

theorem residual_sem (I : Array Word) (s : St) (hs : Inv s.M) {p n d : Nat}
    (hp : regs ≤ p) (hb : p+2*n < 2^64) (hd : d = 192 ∨ d = 193)
    {r : Row K} (h : Stored s.M p n r) :
    let v := semXIR I (residual p n d) s
    Inv v.M ∧ rdK v.M d = Solver.residual r (rdK s.M 186) (rdK s.M 187) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [residual,semXIR_seq]
  let u := semXIR I (evaluateAt p n) s
  obtain ⟨hu,_,_,he,hf⟩ := at_sem p n hp hb I s hs
  have hv : rdE2 u.M 32 = ⟨r.num.eval (rdK s.M 186),r.den.eval (rdK s.M 186)⟩ :=
    he.trans (stored_eval h _)
  have hy : rd u.M 187 = rd s.M 187 := frame I _ s (at_static p n (by omega)).1.1 hs _
    (by decide) ((at_static p n (by omega)).2.2.2 _ (by decide) (.inr (by decide)))
  obtain ⟨hw,ho,hg⟩ := finish_sem I u hu hd
  refine ⟨hw,ho.trans ?_,fun i hi => (hg i hi).trans (hf i hi)⟩
  rw [hv, Solver.residual, CharTwo.sub_eq_add, show rdK u.M 187 = rdK s.M 187 from congrArg wK hy]

def capacity (l : Fin 3) := Rows.quota l + 1
def bank (side : Bool) : Nat := 2^33 + 2^24 + if side then 2^18 else 0
theorem layout (l : Fin 3) :
    regs ≤ bank false ∧ Samples.stop l ≤ bank false ∧
    bank false + 2*capacity l ≤ bank true ∧ bank true + 2*capacity l < XB.mem6B ∧
    bank true + 2*capacity l < 2^64 := by
  fin_cases l <;> decide

def discrepancies (l : Fin 3) : XIR :=
  .seq (residual (bank false) (capacity l) 192) (residual (bank true) (capacity l) 193)

theorem discrepancies_static (l : Fin 3) :
    WF (discrepancies l) ∧ NoLoopT (discrepancies l) ∧ hasOut (discrepancies l) = false ∧
    sizeIR (discrepancies l) = 157 ∧ (∀ t, cost (discrepancies l) t = 69+88*capacity l) ∧
    ∀ i, 38 < i → i ≠ 192 → i ≠ 193 → ¬ Writes (discrepancies l) i := by
  obtain ⟨_,_,_,_,hb⟩ := layout l
  obtain ⟨wa,la,oa,za,ca,fa⟩ := residual_static (bank false) (capacity l) 192 (by omega) (.inl rfl)
  obtain ⟨wb,lb,ob,zb,cb,fb⟩ := residual_static (bank true) (capacity l) 193 (by omega) (.inr rfl)
  refine ⟨⟨wa,wb⟩,⟨la,lb⟩,?_,?_,?_,?_⟩
  · simp [discrepancies,hasOut,oa,ob]
  · simp [discrepancies,sizeIR,za,zb]
  · intro t; simp [discrepancies,cost,ca,cb]; omega
  · intro i hi ha hb'
    exact not_or.mpr ⟨fa i hi ha,fb i hi hb'⟩

theorem discrepancies_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {a b : Row K} (ha : Stored s.M (bank false) (capacity l) a)
    (hb : Stored s.M (bank true) (capacity l) b) :
    let v := semXIR I (discrepancies l) s
    Inv v.M ∧ rdK v.M 192 = Solver.residual a (rdK s.M 186) (rdK s.M 187) ∧
    rdK v.M 193 = Solver.residual b (rdK s.M 186) (rdK s.M 187) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [discrepancies,semXIR_seq]
  obtain ⟨hl,_,hm,_,hh⟩ := layout l
  let u := semXIR I (residual (bank false) (capacity l) 192) s
  obtain ⟨hu,he,hf⟩ := residual_sem I s hs hl (by omega) (.inl rfl) ha
  have hb' : Stored u.M (bank true) (capacity l) b := by
    refine ⟨hb.1,fun j hj => ?_⟩
    exact (rdE2_of_frame (hf _ (by omega)) (hf _ (by omega))).trans (hb.2 j hj)
  obtain ⟨hv,hg,hk⟩ := residual_sem I u hu (by omega) (by omega) (.inr rfl) hb'
  obtain ⟨wa,_,_,_,_,fa⟩ := residual_static (bank false) (capacity l) 192 (by omega) (.inl rfl)
  obtain ⟨wb,_,_,_,_,fb⟩ := residual_static (bank true) (capacity l) 193 (by omega) (.inr rfl)
  refine ⟨hv,?_,hg.trans ?_,fun i hi => (hk i hi).trans (hf i hi)⟩
  · exact (congrArg wK (frame I _ u wb hu 192 (by decide)
      (fb 192 (by decide) (by decide)))).trans he
  · exact congrArg₂ (Solver.residual b)
      (congrArg wK (frame I _ s wa hs 186 (by decide) (fa 186 (by decide) (by decide))))
      (congrArg wK (frame I _ s wa hs 187 (by decide) (fa 187 (by decide) (by decide))))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def fetch : XIR := .seq (.load 186 190) (.load 187 191)
def observe (l : Fin 3) : XIR := .seq fetch (discrepancies l)

theorem fetch_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (bp : p < 2^64) (bq : q < 2^64) (lq : regs ≤ q) :
    let v := semXIR I fetch s
    Inv v.M ∧ rdK v.M 186 = rdK s.M p ∧ rdK v.M 187 = rdK s.M q ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [fetch,semXIR_seq]
  let u := semXIR I (.load 186 190) s
  obtain ⟨he,hf,hu⟩ := load_sem I s hs (d := 186) (by decide) (by decide) hp bp
  obtain ⟨hg,hk,hv⟩ := load_sem I u hu (d := 187) (p := 191) (by decide) (by decide)
    ((hf 191 (by decide)).trans hq) bq
  refine ⟨hv,congrArg wK ((hk 186 (by decide)).trans he),
    congrArg wK (hg.trans (hf q (by unfold regs at lq; omega))),?_⟩
  intro i hi
  unfold regs at hi
  exact (hk i (by omega)).trans (hf i (by omega))

theorem Stored.frame {M N : Mem} {p n : Nat} {a : Row K} (h : Stored M p n a)
    (hp : regs ≤ p) (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Stored N p n a := by
  refine ⟨h.1,fun j hj => ?_⟩
  exact (rdE2_of_frame (hf _ (by omega)) (hf _ (by omega))).trans (h.2 j hj)

theorem observe_static (l : Fin 3) :
    WF (observe l) ∧ NoLoopT (observe l) ∧ hasOut (observe l) = false ∧
    sizeIR (observe l) = 161 ∧ (∀ t, cost (observe l) t = 73+88*capacity l) ∧
    ∀ i, 38 < i → i ≠ 186 → i ≠ 187 → i ≠ 192 → i ≠ 193 → ¬ Writes (observe l) i := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := discrepancies_static l
  refine ⟨⟨by simp [fetch,WF],hw⟩,⟨by simp [fetch,NoLoopT],hl⟩,?_,?_,?_,?_⟩
  · simp [observe,fetch,hasOut,ho]
  · simp [observe,fetch,sizeIR,hz]
  · intro t; simp [observe,fetch,cost,hc]; omega
  · intro i hi h1 h2 h3 h4
    simp [observe,fetch,Writes,hf i hi h3 h4,h1,h2]

theorem observe_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {a b : Row K} (ha : Stored s.M (bank false) (capacity l) a)
    (hb : Stored s.M (bank true) (capacity l) b)
    {j k : Nat} (hj : j < Rows.quota l) (hk : k < Samples.width l)
    (hp : rd s.M 190 = toWord (Rows.coords+j)) (hq : rd s.M 191 = toWord (Samples.start l j+k)) :
    let x := rdK s.M (Rows.coords+j)
    let y := Samples.sample l s.M k j
    let v := semXIR I (observe l) s
    Inv v.M ∧ rdK v.M 186 = x ∧ rdK v.M 187 = y ∧
    rdK v.M 192 = Solver.residual a x y ∧ rdK v.M 193 = Solver.residual b x y ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [observe,semXIR_seq,Samples.sample,Lvm.X.rdK]
  have bp : Rows.coords+j < 2^64 := by
    have := Rows.quota_bound l
    unfold Rows.coords Rows.countAddr; omega
  have bq : Samples.start l j+k < 2^64 := by
    have he := Samples.start_mono l (Nat.succ_le_of_lt hj)
    have ht := (Samples.limits l).2.2.2.2
    unfold Samples.stop XB.mem6B at ht
    rw [Samples.start,Nat.succ_mul] at he
    unfold Samples.start at *
    omega
  have lq : regs ≤ Samples.start l j+k := by
    have := (Samples.limits l).2.1
    unfold Samples.start; omega
  let u := semXIR I fetch s
  obtain ⟨hu,hx,hy,hf⟩ := fetch_sem I s hs hp hq bp bq lq
  obtain ⟨hl,_,hm,_,_⟩ := layout l
  obtain ⟨hv,he,hg,hi⟩ := discrepancies_sem l I u hu (ha.frame hl hf) (hb.frame (by omega) hf)
  obtain ⟨hw,_,_,_,_,hn⟩ := discrepancies_static l
  have keep (i : Nat) (h : 38 < i) (h' : i < 192) :
      rdK (semXIR I (discrepancies l) u).M i = rdK u.M i :=
    congrArg wK (frame I _ u hw hu i (by unfold regs; omega) (hn i h (by omega) (by omega)))
  exact ⟨hv,(keep 186 (by decide) (by decide)).trans hx,(keep 187 (by decide) (by decide)).trans hy,
    he.trans (congrArg₂ (Solver.residual a) hx hy),hg.trans (congrArg₂ (Solver.residual b) hx hy),
    fun i h => (hi i h).trans (hf i h)⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

inductive Pivot where
  | skip | leftOnly | rightOnly | leftMix | rightMix

noncomputable def choose (a b : K) (m n : Nat) : Pivot :=
  if a = 0 then if b = 0 then .skip else .rightOnly
  else if b = 0 then .leftOnly else if m ≤ n then .leftMix else .rightMix

noncomputable def next (u v : Row K) (x a b : K) : Pivot → Solver.Pair K
  | .skip => (u,v)
  | .leftOnly => (Solver.shift x u,v)
  | .rightOnly => (Solver.shift x v,u)
  | .leftMix => (Solver.shift x u,Solver.combine a b u v)
  | .rightMix => (Solver.shift x v,Solver.combine b a v u)

theorem choose_step (u v : Row K) (x y : K) :
    let a := Solver.residual u x y
    let b := Solver.residual v x y
    next u v x a b (choose a b u.w v.w) = Solver.step u v x y := by
  dsimp only [choose,Solver.step]
  split_ifs <;> rfl

def compareWeights : XIR := .blk [.op .ltu 194 189 188]
def dispatch (p : Pivot → XIR) : XIR :=
  .seq compareWeights (.ite 192
    (.ite 193 (.ite 194 (p .rightMix) (p .leftMix)) (p .leftOnly))
    (.ite 193 (p .rightOnly) (p .skip)))

theorem dispatch_static (p : Pivot → XIR)
    (hp : ∀ i, WF (p i) ∧ NoLoopT (p i) ∧ hasOut (p i) = false) :
    WF (dispatch p) ∧ NoLoopT (dispatch p) ∧ hasOut (dispatch p) = false ∧
    sizeIR (dispatch p) = 6 + sizeIR (p .skip) + sizeIR (p .leftOnly) +
      sizeIR (p .rightOnly) + sizeIR (p .leftMix) + sizeIR (p .rightMix) ∧
    (∀ t c, (∀ i, cost (p i) t ≤ c) → cost (dispatch p) t ≤ c+5) ∧
    ∀ j, j ≠ 194 → (∀ i, ¬ Writes (p i) j) → ¬ Writes (dispatch p) j := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [dispatch,compareWeights,WF,Prim.dst,fun i => (hp i).1]
  · simp [dispatch,compareWeights,NoLoopT,fun i => (hp i).2.1]
  · simp [dispatch,compareWeights,hasOut,fun i => (hp i).2.2]
  · simp [dispatch,compareWeights,sizeIR,blkSteps]; omega
  · intro t c h
    have := h .skip
    have := h .leftOnly
    have := h .rightOnly
    have := h .leftMix
    have := h .rightMix
    simp [dispatch,compareWeights,cost,blkSteps]; omega
  · intro j hj h
    simp [dispatch,compareWeights,Writes,Prim.dst,h,Ne.symm hj]

theorem compare_sem (I : Array Word) (s : St) (hs : Inv s.M) {m n : Nat}
    (hm : rd s.M 188 = toWord m) (hn : rd s.M 189 = toWord n)
    (bm : m < 2^64) (bn : n < 2^64) :
    let u := semXIR I compareWeights s
    Inv u.M ∧ (rd u.M 194 = 0 ↔ m ≤ n) ∧ ∀ i, i ≠ 194 → rd u.M i = rd s.M i := by
  refine ⟨inv_sem I (by simp [compareWeights,WF,Prim.dst]) hs,?_⟩
  rw [compareWeights,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,XOp.eval,hm,hn,BitVec.lt_def,toNat_toWord bm,toNat_toWord bn]
  · intro i hi; simp [kcEval,kcStep,upd,hi]

theorem dispatch_sem (I : Array Word) (s : St) (hs : Inv s.M) (p : Pivot → XIR)
    {m n : Nat} (hm : rd s.M 188 = toWord m) (hn : rd s.M 189 = toWord n)
    (bm : m < 2^64) (bn : n < 2^64) :
    semXIR I (dispatch p) s =
      semXIR I (p (choose (rdK s.M 192) (rdK s.M 193) m n)) (semXIR I compareWeights s) := by
  obtain ⟨_,he,hf⟩ := compare_sem I s hs hm hn bm bn
  have zero (i : Nat) : rdK s.M i = 0 ↔ rd s.M i = 0 := by
    change wK (rd s.M i) = wK 0 ↔ _
    exact wK_inj
  simp only [dispatch,semXIR_seq,semXIR_ite,hf 192 (by decide),hf 193 (by decide),he,choose,zero]
  split_ifs <;> rfl

def iteration (l : Fin 3) (p : Pivot → XIR) : XIR := .seq (observe l) (dispatch p)

theorem iteration_static (l : Fin 3) (p : Pivot → XIR)
    (hp : ∀ i, WF (p i) ∧ NoLoopT (p i) ∧ hasOut (p i) = false) :
    WF (iteration l p) ∧ NoLoopT (iteration l p) ∧ hasOut (iteration l p) = false ∧
    sizeIR (iteration l p) = 168 + sizeIR (p .skip) + sizeIR (p .leftOnly) +
      sizeIR (p .rightOnly) + sizeIR (p .leftMix) + sizeIR (p .rightMix) ∧
    (∀ t c, (∀ i, cost (p i) t ≤ c) → cost (iteration l p) t ≤ 79+88*capacity l+c) ∧
    ∀ j, 194 < j → (∀ i, ¬ Writes (p i) j) → ¬ Writes (iteration l p) j := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := observe_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := dispatch_static p hp
  refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
  · simp [iteration,hasOut,ho,ao]
  · simp [iteration,sizeIR,hz,az]; omega
  · intro t c h
    have := ac t c h
    rw [iteration,cost,hc]; omega
  · intro j hj h
    exact not_or.mpr ⟨hf j (by omega) (by omega) (by omega) (by omega) (by omega),
      af j (by omega) h⟩

/-- State at entry to the selected polynomial update. -/
def Prepared (s v : St) (a b : Row K) (x y : K) : Prop :=
  Inv v.M ∧ rdK v.M 186 = x ∧ rdK v.M 187 = y ∧
  rdK v.M 192 = Solver.residual a x y ∧ rdK v.M 193 = Solver.residual b x y ∧
  ∀ i, 38 < i → i ≠ 186 → i ≠ 187 → i ≠ 192 → i ≠ 193 → i ≠ 194 →
    rd v.M i = rd s.M i

theorem iteration_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (p : Pivot → XIR) {a b : Row K} (ha : Stored s.M (bank false) (capacity l) a)
    (hb : Stored s.M (bank true) (capacity l) b)
    (hm : rd s.M 188 = toWord a.w) (hn : rd s.M 189 = toWord b.w)
    (bm : a.w < 2^64) (bn : b.w < 2^64)
    {j k : Nat} (hj : j < Rows.quota l) (hk : k < Samples.width l)
    (hp : rd s.M 190 = toWord (Rows.coords+j)) (hq : rd s.M 191 = toWord (Samples.start l j+k)) :
    let x := rdK s.M (Rows.coords+j)
    let y := Samples.sample l s.M k j
    ∃ i v, Prepared s v a b x y ∧
      next a b x (rdK v.M 192) (rdK v.M 193) i = Solver.step a b x y ∧
      semXIR I (iteration l p) s = semXIR I (p i) v := by
  let u := semXIR I (observe l) s
  obtain ⟨hu,hx,hy,he,hg,hi⟩ := observe_sem l I s hs ha hb hj hk hp hq
  obtain ⟨hw,_,_,_,_,hf⟩ := observe_static l
  have keep (i : Nat) (h : 38 < i) (h1 : i ≠ 186) (h2 : i ≠ 187) (h3 : i ≠ 192)
      (h4 : i ≠ 193) : rd u.M i = rd s.M i := by
    by_cases hr : i < regs
    · exact frame I _ s hw hs i hr (hf i h h1 h2 h3 h4)
    · exact hi i (by omega)
  have wm := (keep 188 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
  have wn := (keep 189 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn
  obtain ⟨hv,_,hk'⟩ := compare_sem I u hu wm wn bm bn
  let v := semXIR I compareWeights u
  have cell (i : Nat) (h : i ≠ 194) : rdK v.M i = rdK u.M i := congrArg wK (hk' i h)
  refine ⟨choose (rdK u.M 192) (rdK u.M 193) a.w b.w,v,?_,?_,dispatch_sem I u hu p wm wn bm bn⟩
  · exact ⟨hv,(cell 186 (by decide)).trans hx,(cell 187 (by decide)).trans hy,
      (cell 192 (by decide)).trans he,(cell 193 (by decide)).trans hg,
      fun i h h1 h2 h3 h4 h5 => (hk' i h5).trans (keep i h h1 h2 h3 h4)⟩
  · change rdK u.M 192 = _ at he
    change rdK u.M 193 = _ at hg
    rw [cell 192 (by decide),cell 193 (by decide),he,hg]
    exact choose_step a b _ _

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def limb (den : Bool) (u : Row K) := if den then u.den else u.num
def lower (p : K[X]) : Nat → K
  | 0 => 0
  | j+1 => p.coeff j

theorem shift_coeff (p : K[X]) (x : K) (j : Nat) :
    ((X-C x)*p).coeff j = x*p.coeff j + lower p j := by
  rw [sub_mul,coeff_sub,coeff_C_mul,CharTwo.sub_eq_add,add_comm]
  cases j <;> simp [lower,coeff_X_mul]

/-- Input 40,41 holds one coefficient from each row. Input 42,43
holds the next lower coefficients, or zeros at degree zero. -/
def arithmetic : Pivot → List SOp
  | .skip => [.op .or 44 40 40,.op .or 45 41 41]
  | .leftOnly => [.mul 44 186 40,.op .xor 44 44 42,.op .or 45 41 41]
  | .rightOnly => [.mul 44 186 41,.op .xor 44 44 43,.op .or 45 40 40]
  | .leftMix => [.mul 44 186 40,.op .xor 44 44 42,.mul 45 192 41,.mul 46 193 40,.op .xor 45 45 46]
  | .rightMix => [.mul 44 186 41,.op .xor 44 44 43,.mul 45 193 40,.mul 46 192 41,.op .xor 45 45 46]

theorem arithmetic_ok (i : Pivot) : ∀ o ∈ arithmetic i, o.Ok := by
  cases i <;> simp [arithmetic,SOp.Ok,Trk,regs]

theorem arithmetic_static (i : Pivot) :
    WF (sIR (arithmetic i)) ∧ NoLoopT (sIR (arithmetic i)) ∧ hasOut (sIR (arithmetic i)) = false ∧
    sizeIR (sIR (arithmetic i)) ≤ 47 ∧ (∀ t, cost (sIR (arithmetic i)) t ≤ 47) ∧
    ∀ j, 46 < j → ¬ Writes (sIR (arithmetic i)) j := by
  refine ⟨wf_sIR _ (arithmetic_ok i),noLoopT_sIR _,hasOut_sIR _,?_,?_,?_⟩
  · cases i <;> simp [sizeIR_sIR,arithmetic,sSize]
  · intro t; cases i <;> simp [cost_sIR,arithmetic,sCost]
  · intro j hj
    cases i <;> simp [writes_sIR_iff,arithmetic,SOp.Wr,SOp.dst,SOp.isMul] <;> omega

theorem arithmetic_sem (I : Array Word) (s : St) (hs : Inv s.M)
    (u v : Row K) (den : Bool) (j : Nat) (i : Pivot)
    (hu : rdK s.M 40 = (limb den u).coeff j) (hv : rdK s.M 41 = (limb den v).coeff j)
    (lu : rdK s.M 42 = lower (limb den u) j) (lv : rdK s.M 43 = lower (limb den v) j) :
    let t := semXIR I (sIR (arithmetic i)) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ rdK t.M 44 = (limb den r.1).coeff j ∧ rdK t.M 45 = (limb den r.2).coeff j ∧
    ∀ k, regs ≤ k → rd t.M k = rd s.M k := by
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I (rd s.M) _ s (rd s.M) hs (arithmetic_ok i)
    (fun _ _ => rfl) (fun _ _ => rfl) (by cases i <;> simp [arithmetic,sLd,SOp.LdOk])
  refine ⟨hi,?_,?_,hf⟩
  · unfold Lvm.X.rdK at *
    rw [hr 44 (by simp [Trk,regs])]
    cases den <;> cases i <;>
      simp [arithmetic,sRun,SOp.step,eval_xor,wK_xor,mulKW_spec,next,limb,
        Solver.shift,shift_coeff] at hu hv lu lv ⊢ <;> simp_all only
  · unfold Lvm.X.rdK at *
    rw [hr 45 (by simp [Trk,regs])]
    cases den <;> cases i <;>
      simp [arithmetic,sRun,SOp.step,eval_xor,wK_xor,mulKW_spec,next,limb,
        Solver.combine,coeff_C_mul,CharTwo.sub_eq_add] at hu hv ⊢ <;> simp_all only

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Two zero words following each bank supply the missing lower term at degree zero. -/
theorem padded_layout (l : Fin 3) : regs ≤ bank false ∧
    bank false + 2*capacity l + 2 ≤ bank true ∧ bank true + 2*capacity l + 2 < XB.mem6B := by
  fin_cases l <;> decide

def Addresses (M : Mem) (p q : Nat) : Prop :=
  rd M 47 = toWord p ∧ rd M 48 = toWord q ∧ rd M 49 = toWord (p+2) ∧ rd M 50 = toWord (q+2)

def readOps : List SOp := [.ld 40 47,.ld 41 48,.ld 42 49,.ld 43 50]
def writeOps : XIR := .seq (.store 47 44) (.store 48 45)

theorem read_ok : ∀ o ∈ readOps, o.Ok := by simp [readOps,SOp.Ok,Trk,regs]

theorem read_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (h : Addresses s.M p q) (hl : regs ≤ p) (hm : p < q) (hh : q+2 < 2^64) :
    let t := semXIR I (sIR readOps) s
    Inv t.M ∧ rdK t.M 40 = rdK s.M p ∧ rdK t.M 41 = rdK s.M q ∧
    rdK t.M 42 = rdK s.M (p+2) ∧ rdK t.M 43 = rdK s.M (q+2) ∧
    ∀ i, 43 < i → rd t.M i = rd s.M i := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have ea := toNat_toWord (by omega : p < 2^64)
  have eb := toNat_toWord (by omega : q < 2^64)
  have ec := toNat_toWord (by omega : p+2 < 2^64)
  have ed := toNat_toWord hh
  have ld : sLd (rd s.M) readOps (rd s.M) := by
    simp [readOps,sLd,SOp.LdOk,SOp.step,ha,hb,hc,hd,ea,eb,ec,ed]; omega
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I _ _ s _ hs read_ok (fun _ _ => rfl) (fun _ _ => rfl) ld
  refine ⟨hi,?_,?_,?_,?_,?_⟩
  · rw [Lvm.X.rdK,hr 40 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,ha,ea,Lvm.X.rdK]
  · rw [Lvm.X.rdK,hr 41 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,hb,eb,Lvm.X.rdK]
  · rw [Lvm.X.rdK,hr 42 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,hc,ec,Lvm.X.rdK]
  · rw [Lvm.X.rdK,hr 43 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,hd,ed,Lvm.X.rdK]
  · intro i hi'
    by_cases h : i < regs
    · exact frame I _ s (wf_sIR _ read_ok) hs i h (by
        simp [writes_sIR_iff,readOps,SOp.Wr,SOp.dst,SOp.isMul]; omega)
    · exact hf i (by omega)

theorem write_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 47 = toWord p) (hq : rd s.M 48 = toWord q)
    (hl : regs ≤ p) (hm : p < q) (hh : q < 2^64) (hb : q < s.M.size) :
    let t := semXIR I writeOps s
    Inv t.M ∧ rdK t.M p = rdK s.M 44 ∧ rdK t.M q = rdK s.M 45 ∧
    ∀ i, 46 < i → i ≠ p → i ≠ q → rd t.M i = rd s.M i := by
  dsimp only [writeOps,semXIR_seq]
  let u := semXIR I (.store 47 44) s
  obtain ⟨he,hf,hu⟩ := store_sem I s hs (v := 44) (by decide) (by decide) hp hl (by omega) (by omega)
  have hb' : q < u.M.size := by unfold u; rw [size_sem]; exact hb
  unfold regs at hl
  obtain ⟨hg,hk,hv⟩ := store_sem I u hu (v := 45) (p := 48) (by decide) (by decide)
    ((hf 48 (by omega) (by decide)).trans hq) (by unfold regs; omega) hh hb'
  refine ⟨hv,congrArg wK ((hk p (by omega) (by unfold cTmp; omega)).trans he),
    congrArg wK (hg.trans (hf 45 (by omega) (by decide))),?_⟩
  intro i hi h1 h2
  exact (hk i h2 (by unfold cTmp; omega)).trans (hf i h1 (by unfold cTmp; omega))

def updateCell (i : Pivot) : XIR := .seq (sIR readOps) (.seq (sIR (arithmetic i)) writeOps)

theorem updateCell_static (i : Pivot) :
    WF (updateCell i) ∧ NoLoopT (updateCell i) ∧ hasOut (updateCell i) = false ∧
    sizeIR (updateCell i) ≤ 69 ∧ (∀ t, cost (updateCell i) t ≤ 67) ∧
    ∀ j, 46 < j → ¬ Writes (updateCell i) j := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := arithmetic_static i
  refine ⟨⟨wf_sIR _ read_ok,hw,by simp [writeOps,WF,cTmp]⟩,
    ⟨noLoopT_sIR _,hl,by simp [writeOps,NoLoopT]⟩,?_,?_,?_,?_⟩
  · simp [updateCell,writeOps,hasOut,hasOut_sIR]
  · rw [updateCell,sizeIR,sizeIR,sizeIR_sIR]
    simp [readOps,sSize,writeOps,sizeIR]; omega
  · intro t
    rw [updateCell,cost,cost,cost_sIR]
    have := hc t
    simp [readOps,sCost,writeOps,cost]; omega
  · intro j hj
    have hr : ¬ Writes (sIR readOps) j := by
      simp [writes_sIR_iff,readOps,SOp.Wr,SOp.dst,SOp.isMul]; omega
    simp [updateCell,writeOps,Writes,hr,hf j hj,cTmp]; omega

theorem updateCell_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (h : Addresses s.M p q) (hl : regs ≤ p) (hm : p < q) (hh : q+2 < 2^64) (hb : q < s.M.size)
    (u v : Row K) (den : Bool) (j : Nat) (i : Pivot)
    (hu : rdK s.M p = (limb den u).coeff j) (hv : rdK s.M q = (limb den v).coeff j)
    (lu : rdK s.M (p+2) = lower (limb den u) j) (lv : rdK s.M (q+2) = lower (limb den v) j) :
    let t := semXIR I (updateCell i) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ rdK t.M p = (limb den r.1).coeff j ∧ rdK t.M q = (limb den r.2).coeff j ∧
    ∀ k, 46 < k → k ≠ p → k ≠ q → rd t.M k = rd s.M k := by
  dsimp only [updateCell,semXIR_seq]
  let a := semXIR I (sIR readOps) s
  let b := semXIR I (sIR (arithmetic i)) a
  obtain ⟨ha,e1,e2,e3,e4,fa⟩ := read_sem I s hs h hl hm hh
  obtain ⟨hb',ea,eb,fb⟩ := arithmetic_sem I a ha u v den j i
    (e1.trans hu) (e2.trans hv) (e3.trans lu) (e4.trans lv)
  obtain ⟨hw,_,_,_,_,hf⟩ := arithmetic_static i
  have keep (k : Nat) (hk : 46 < k) : rd b.M k = rd s.M k := by
    refine Eq.trans ?_ (fa k (by omega))
    by_cases hr : k < regs
    · exact frame I _ a hw ha k hr (hf k hk)
    · exact fb k (by omega)
  have size : q < b.M.size := by unfold b a; rw [size_sem,size_sem]; exact hb
  obtain ⟨ht,ep,eq,ft⟩ := write_sem I b hb' ((keep 47 (by decide)).trans h.1)
    ((keep 48 (by decide)).trans h.2.1) hl hm (by omega) size
  have cell (k : Nat) (hk : 43 < k) : rdK a.M k = rdK s.M k := congrArg wK (fa k hk)
  rw [cell 186 (by decide),cell 192 (by decide),cell 193 (by decide)] at ea eb
  exact ⟨ht,ep.trans ea,eq.trans eb,fun k hk kp kq => (ft k hk kp kq).trans (keep k hk)⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def Padded (M : Mem) (p n : Nat) (a : Row K) : Prop :=
  Stored M p n a ∧ rdK M (p+2*n) = 0 ∧ rdK M (p+2*n+1) = 0

def oddWord (j : Nat) : Bool := decide (j%2 = 1)
def termAt (a : Row K) (n j : Nat) := (limb (oddWord j) a).coeff (n-1-j/2)

theorem Padded.read {M : Mem} {p n : Nat} {a : Row K} (h : Padded M p n a)
    (j : Nat) (hj : j < 2*n) : rdK M (p+j) = termAt a n j := by
  have he := h.1.2 (j/2) (by omega)
  unfold termAt oddWord
  by_cases ho : j%2 = 1
  · rw [show p+j = p+2*(j/2)+1 by omega]
    rw [show decide (j%2 = 1) = true by simp [ho]]
    exact congrArg (fun z : E2 => z.im) he
  · rw [show p+j = p+2*(j/2) by omega]
    rw [show decide (j%2 = 1) = false by simp [ho]]
    exact congrArg (fun z : E2 => z.re) he

theorem Padded.look {M : Mem} {p n : Nat} {a : Row K} (h : Padded M p n a)
    (j : Nat) (hj : j < 2*n) :
    rdK M (p+j+2) = lower (limb (oddWord j) a) (n-1-j/2) := by
  by_cases he : j+2 < 2*n
  · rw [Nat.add_assoc,h.read _ he,termAt,show oddWord (j+2) = oddWord j by
          unfold oddWord; rw [show (j+2)%2 = j%2 by omega],
        show n-1-j/2 = n-1-(j+2)/2+1 by omega,lower]
  · rw [show n-1-j/2 = 0 by omega,lower]
    by_cases hj' : j+2 = 2*n
    · rw [show p+j+2 = p+2*n by omega,h.2.1]
    · rw [show p+j+2 = p+2*n+1 by omega,h.2.2]

def Outside (j k : Nat) : Prop :=
  52 < k ∧ (k < bank false ∨ bank false+j ≤ k) ∧ (k < bank true ∨ bank true+j ≤ k)

def Prefix (M : Mem) (p n j : Nat) (a : Row K) :=
  ∀ k < j, rdK M (p+k) = termAt a n k

theorem padded_of_prefix {M N : Mem} {n p : Nat} {a : Row K}
    (h : Prefix M p n (2*n) a) (ha : Fits n a)
    (h0 : rdK M (p+2*n) = rdK N (p+2*n)) (h1 : rdK M (p+2*n+1) = rdK N (p+2*n+1))
    {b : Row K} (hb : Padded N p n b) : Padded M p n a := by
  refine ⟨⟨ha,fun j hj => ?_⟩,h0.trans hb.2.1,h1.trans hb.2.2⟩
  apply QuadraticAlgebra.ext
  · have he := h (2*j) (by omega)
    rw [termAt,show oddWord (2*j) = false by simp [oddWord],show 2*j/2 = j by omega] at he
    exact he
  · have he := h (2*j+1) (by omega)
    rw [termAt,show oddWord (2*j+1) = true by simp [oddWord],
      show (2*j+1)/2 = j by omega,← Nat.add_assoc] at he
    exact he

def startWalk (l : Fin 3) : XIR := .blk [
  .const 47 (toWord (bank false)),.const 48 (toWord (bank true)),
  .const 49 (toWord (bank false+2)),.const 50 (toWord (bank true+2)),
  .const 51 (toWord (2*capacity l))]

def bump : XIR := .blk [.op .add 47 47 cOne,.op .add 48 48 cOne,
  .op .add 49 49 cOne,.op .add 50 50 cOne]
def body (i : Pivot) := XIR.seq (updateCell i) bump
def walk (l : Fin 3) (i : Pivot) : XIR :=
  .seq (startWalk l) (.loopK 52 51 (toWord (2*capacity l)) (body i))

theorem bump_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat} (h : Addresses s.M p q) :
    let t := semXIR I bump s
    Inv t.M ∧ Addresses t.M (p+1) (q+1) ∧ ∀ k, 50 < k → rd t.M k = rd s.M k := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have add (x : Nat) : XOp.add.eval (toWord x) (toWord 1) = toWord (x+1) := add_one_toWord x
  refine ⟨inv_sem I (by simp [bump,WF,Prim.dst]) hs,?_⟩
  rw [Addresses,bump,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,ha,hb,hc,hd,hone,add,
      show cOne ≠ 47 by decide,show cOne ≠ 48 by decide,show cOne ≠ 49 by decide]
  · intro k hk
    simp [kcEval,kcStep,upd,show k ≠ 47 by omega,show k ≠ 48 by omega,
      show k ≠ 49 by omega,show k ≠ 50 by omega]

structure Walking (l : Fin 3) (M : Mem) (r : Solver.Pair K) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  addr : Addresses s.M (bank false+j) (bank true+j)
  left : Prefix s.M (bank false) (capacity l) j r.1
  right : Prefix s.M (bank true) (capacity l) j r.2
  keep : ∀ k, Outside j k → rd s.M k = rd M k

theorem walk_entry (l : Fin 3) (M : Mem) (r : Solver.Pair K) (t : St)
    (ht : Inv t.M) (hz : t.M.size = M.size)
    (he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (2*capacity l) ∧
      ∀ k, 52 < k → rd t.M k = rd M k) :
    Walking l M r 0 ⟨entryK 52 51 (toWord (2*capacity l)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,fun _ hj => False.elim (by omega),
    fun _ hj => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · dsimp only [Addresses]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide),
      entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact he.1
  · intro k hk
    have := hk.1
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2.2 k this

theorem walk_start (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (r : Solver.Pair K) :
    let t := semXIR I (startWalk l) s
    Inv t.M ∧ rd t.M 51 = toWord (2*capacity l) ∧
    Walking l s.M r 0 ⟨entryK 52 51 (toWord (2*capacity l)) t.M,t.o⟩ := by
  let t := semXIR I (startWalk l) s
  have ht : Inv t.M := inv_sem I (by simp [startWalk,WF,Prim.dst]) hs
  have he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (2*capacity l) ∧
      ∀ k, 52 < k → rd t.M k = rd s.M k := by
    unfold Addresses t startWalk
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro k hk
    simp [show k ≠ 47 by omega,show k ≠ 48 by omega,show k ≠ 49 by omega,
      show k ≠ 50 by omega,show k ≠ 51 by omega]
  exact ⟨ht,he.2.1,walk_entry l s.M r t ht (size_sem I (startWalk l) s) he⟩

theorem Prefix.more {M N : Mem} {p n j : Nat} {a : Row K} (h : Prefix M p n j a)
    (he : rdK N (p+j) = termAt a n j)
    (hf : ∀ k < j, rd N (p+k) = rd M (p+k)) : Prefix N p n (j+1) a := by
  intro k hk
  by_cases e : k = j
  · subst k; exact he
  · exact (congrArg wK (hf k (by omega))).trans (h k (by omega))

theorem Walking.unread {l : Fin 3} {M : Mem} {r : Solver.Pair K} {j : Nat} {s : St}
    (h : Walking l M r j s) (side : Bool) (k : Nat) (hk : j ≤ k) (hb : k < 2*capacity l+2) :
    rdK s.M (bank side+k) = rdK M (bank side+k) := by
  obtain ⟨hl,hm,_⟩ := padded_layout l
  unfold regs at hl
  apply congrArg wK
  apply h.keep
  cases side <;> unfold Outside <;> omega

theorem walk_step (l : Fin 3) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (u v : Row K) (hu : Padded M (bank false) (capacity l) u)
    (hv : Padded M (bank true) (capacity l) v) (i : Pivot)
    (j : Nat) (s : St) (hj : j < 2*capacity l)
    (h : Walking l M (next u v (rdK M 186) (rdK M 192) (rdK M 193) i) j s) :
    Walking l M (next u v (rdK M 186) (rdK M 192) (rdK M 193) i) (j+1)
      (decS 52 (semXIR I (body i) s)) := by
  obtain ⟨hl,hm,hh⟩ := padded_layout l
  have hb : XB.mem6B < 2^64 := by decide
  have size := h.size
  let t := semXIR I (updateCell i) s
  have low (side : Bool) : rdK s.M (bank side+j+2) = rdK M (bank side+j+2) := by
    rw [Nat.add_assoc]; exact h.unread side _ (by omega) (by omega)
  obtain ⟨ht,ep,eq,ft⟩ := updateCell_sem I s h.inv h.addr (by omega) (by omega) (by omega)
    (by omega) u v (oddWord j) (capacity l-1-j/2) i
    ((h.unread false j le_rfl (by omega)).trans (hu.read j hj))
    ((h.unread true j le_rfl (by omega)).trans (hv.read j hj))
    ((low false).trans (hu.look j hj)) ((low true).trans (hv.look j hj))
  have reg (k : Nat) (hk : 52 < k) (hk' : k < regs) : rdK s.M k = rdK M k :=
    congrArg wK (h.keep k (by unfold Outside; omega))
  rw [reg 186 (by decide) (by decide),reg 192 (by decide) (by decide),
    reg 193 (by decide) (by decide)] at ep eq
  unfold regs at hl
  have addr : Addresses t.M (bank false+j) (bank true+j) := by
    obtain ⟨a,b,c,d⟩ := h.addr
    exact ⟨(ft 47 (by decide) (by omega) (by omega)).trans a,
      (ft 48 (by decide) (by omega) (by omega)).trans b,
      (ft 49 (by decide) (by omega) (by omega)).trans c,
      (ft 50 (by decide) (by omega) (by omega)).trans d⟩
  obtain ⟨hw,ha,fw⟩ := bump_sem I t ht addr
  let w := decS 52 (semXIR I bump t)
  have keep (k : Nat) (hk : 52 < k) : rd w.M k = rd t.M k :=
    (rd_decS (by omega) _).trans (fw k (by omega))
  have same (k : Nat) (hk : 52 < k) (a : k ≠ bank false+j) (b : k ≠ bank true+j) :
      rd w.M k = rd s.M k := (keep k hk).trans (ft k (by omega) a b)
  rw [body,semXIR_seq]
  refine ⟨inv_decS hw (by decide),?_,?_,h.left.more ?_ ?_,h.right.more ?_ ?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · dsimp only [Addresses]
    rw [rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),
      ← Nat.add_assoc (bank false) j 1,← Nat.add_assoc (bank true) j 1]
    exact ha
  · exact (congrArg wK (keep _ (by omega))).trans ep
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · exact (congrArg wK (keep _ (by omega))).trans eq
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · intro k hk
    unfold Outside at hk
    exact (same k hk.1 (by omega) (by omega)).trans (h.keep k (by unfold Outside; omega))

theorem walk_static (l : Fin 3) (i : Pivot) :
    WF (walk l i) ∧ NoLoopT (walk l i) ∧ hasOut (walk l i) = false ∧
    sizeIR (walk l i) ≤ 98 ∧ (∀ t, cost (walk l i) t ≤ 18+156*capacity l) ∧
    ∀ k, 52 < k → ¬ Writes (walk l i) k := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := updateCell_static i
  have hb : 2*capacity l < 2^64 := by fin_cases l <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [walk,startWalk,body,bump,WF,Prim.dst,hw,Writes,hf 52 (by decide),cTmp,regs]
  · simp [walk,startWalk,body,bump,NoLoopT,hl]
  · simp [walk,startWalk,body,bump,hasOut,ho]
  · simp [walk,startWalk,body,bump,sizeIR,blkSteps]; omega
  · intro t
    have h := Nat.mul_le_mul_left (2*capacity l) (show cost (updateCell i) t+7+1+3 ≤ 78 by
      have := hc t; omega)
    simp [walk,startWalk,body,bump,cost,blkSteps,toNat_toWord hb]; omega
  · intro k hk
    simp [walk,startWalk,body,bump,Writes,Prim.dst,cTmp,hf k (by omega)]; omega

structure Banks (l : Fin 3) (M : Mem) (r : Solver.Pair K) : Prop where
  left : Padded M (bank false) (capacity l) r.1
  right : Padded M (bank true) (capacity l) r.2

theorem walk_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (u v : Row K) (hu : Padded s.M (bank false) (capacity l) u)
    (hv : Padded s.M (bank true) (capacity l) v) (i : Pivot)
    (fits : let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
            Fits (capacity l) r.1 ∧ Fits (capacity l) r.2) :
    let t := semXIR I (walk l i) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ Banks l t.M r ∧ ∀ k, Outside (2*capacity l) k → rd t.M k = rd s.M k := by
  let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
  obtain ⟨ht,hn,h0⟩ := walk_start l I s hs r
  have hb : 2*capacity l < 2^64 := by fin_cases l <;> decide
  have he := loopK_run I (c := 52) (n := 51) (body i) (Walking l s.M r)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (walk_step l I s.M hz u v hu hv i)
  refine ⟨he.inv,⟨?_,?_⟩,he.keep⟩
  · apply padded_of_prefix he.left fits.1 _ _ hu
    · exact he.unread false _ le_rfl (by omega)
    · rw [Nat.add_assoc]; exact he.unread false _ (by omega) (by omega)
  · apply padded_of_prefix he.right fits.2 _ _ hv
    · exact he.unread true _ le_rfl (by omega)
    · rw [Nat.add_assoc]; exact he.unread true _ (by omega) (by omega)

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def weights : Pivot → List Prim
  | .skip => []
  | .leftOnly | .leftMix => [.op .add 188 188 cOne]
  | .rightOnly | .rightMix => [.op .or 50 188 188,.op .add 188 189 cOne,.op .or 189 50 50]

def advance (l : Fin 3) (i : Pivot) : XIR := .blk (weights i ++ [
  .op .add 190 190 cOne,.const 50 (toWord (Samples.width l)),.op .add 191 191 50])

def branch (l : Fin 3) (i : Pivot) := XIR.seq (walk l i) (advance l i)
def transition (l : Fin 3) := iteration l (branch l)

def Cursors (l : Fin 3) (M : Mem) (j k : Nat) : Prop :=
  rd M 190 = toWord (Rows.coords+j) ∧ rd M 191 = toWord (Samples.start l j+k)

def Weights (M : Mem) (r : Solver.Pair K) : Prop :=
  rd M 188 = toWord r.1.w ∧ rd M 189 = toWord r.2.w

theorem advance_static (l : Fin 3) (i : Pivot) :
    WF (advance l i) ∧ NoLoopT (advance l i) ∧ hasOut (advance l i) = false ∧
    sizeIR (advance l i) ≤ 11 ∧ (∀ t, cost (advance l i) t ≤ 11) ∧
    ∀ k, 191 < k → ¬ Writes (advance l i) k := by
  cases i <;> simp [advance,weights,WF,Prim.dst,NoLoopT,hasOut,sizeIR,cost,blkSteps,Writes] <;> omega

theorem advance_sem (l : Fin 3) (i : Pivot) (I : Array Word) (s : St) (hs : Inv s.M)
    (u v : Row K) (x a b : K) (hw : Weights s.M (u,v))
    {j k : Nat} (hc : Cursors l s.M j k) :
    let t := semXIR I (advance l i) s
    Inv t.M ∧ Weights t.M (next u v x a b i) ∧ Cursors l t.M (j+1) k ∧
    ∀ z, 191 < z → rd t.M z = rd s.M z := by
  obtain ⟨hm,hn⟩ := hw
  obtain ⟨hp,hq⟩ := hc
  change rd s.M 188 = toWord u.w at hm
  change rd s.M 189 = toWord v.w at hn
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have he : Samples.start l j + k + Samples.width l = Samples.start l (j+1)+k := by
    unfold Samples.start; rw [Nat.succ_mul]; omega
  have add (p q : Nat) : XOp.add.eval (toWord p) (toWord q) = toWord (p+q) := add_toWord p q
  refine ⟨inv_sem I (advance_static l i).1 hs,?_,?_,?_⟩
  · rw [Weights,advance,kc_blk_rd (by cases i <;> simp [weights,Prim.dst]) I s hs.1]
    cases i <;> simp [weights,kcEval,kcStep,upd,hm,hn,hone,add,next,Solver.shift,Solver.combine,
      show cOne ≠ 50 by decide]
  · rw [Cursors,advance,kc_blk_rd (by cases i <;> simp [weights,Prim.dst]) I s hs.1]
    cases i <;> simp [weights,kcEval,kcStep,upd,hp,hq,hone,add,he,Nat.add_assoc,
      show cOne ≠ 50 by decide,show cOne ≠ 188 by decide,show cOne ≠ 189 by decide]
  · intro z hz
    by_cases hr : z < regs
    · exact frame I _ s (advance_static l i).1 hs z hr ((advance_static l i).2.2.2.2.2 z hz)
    · exact hframe I (advance l i) s (by cases i <;> simp [advance,weights,Lo,Prim.dst,regs]) z (by omega)

theorem branch_static (l : Fin 3) (i : Pivot) :
    WF (branch l i) ∧ NoLoopT (branch l i) ∧ hasOut (branch l i) = false ∧
    sizeIR (branch l i) ≤ 110 ∧ (∀ t, cost (branch l i) t ≤ 30+156*capacity l) ∧
    ∀ k, 191 < k → ¬ Writes (branch l i) k := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := walk_static l i
  obtain ⟨aw,al,ao,az,ac,af⟩ := advance_static l i
  refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
  · simp [branch,hasOut,ho,ao]
  · rw [branch,sizeIR]; omega
  · intro t; have := hc t; have := ac t; rw [branch,cost]; omega
  · intro k hk; exact not_or.mpr ⟨hf k (by omega),af k hk⟩

theorem transition_static (l : Fin 3) :
    WF (transition l) ∧ NoLoopT (transition l) ∧ hasOut (transition l) = false ∧
    sizeIR (transition l) ≤ 718 ∧ (∀ t, cost (transition l) t ≤ 109+244*capacity l) ∧
    ∀ k, 194 < k → ¬ Writes (transition l) k := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := iteration_static l (branch l) (fun i =>
    ⟨(branch_static l i).1,(branch_static l i).2.1,(branch_static l i).2.2.1⟩)
  refine ⟨hw,hl,ho,?_,?_,?_⟩
  · have := (branch_static l .skip).2.2.2.1
    have := (branch_static l .leftOnly).2.2.2.1
    have := (branch_static l .rightOnly).2.2.2.1
    have := (branch_static l .leftMix).2.2.2.1
    have := (branch_static l .rightMix).2.2.2.1
    rw [transition,hz]; omega
  · intro t
    exact (hc t _ (fun i => (branch_static l i).2.2.2.2.1 t)).trans (by omega)
  · intro k hk; exact hf k hk (fun i => (branch_static l i).2.2.2.2.2 k (by omega))

theorem Padded.frame {M N : Mem} {p n : Nat} {a : Row K} (h : Padded M p n a)
    (hp : regs ≤ p) (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Padded N p n a :=
  ⟨h.1.frame hp hf,(congrArg wK (hf _ (by omega))).trans h.2.1,
    (congrArg wK (hf _ (by omega))).trans h.2.2⟩

theorem Banks.frame {l : Fin 3} {M N : Mem} {r : Solver.Pair K} (h : Banks l M r)
    (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Banks l N r := by
  obtain ⟨hl,hm,_⟩ := padded_layout l
  exact ⟨h.left.frame hl hf,h.right.frame (by omega) hf⟩

def Stable (l : Fin 3) (M N : Mem) : Prop :=
  ∀ k, 194 < k → Outside (2*capacity l) k → rd N k = rd M k

theorem branch_sem (l : Fin 3) (i : Pivot) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (u v : Row K) (h : Banks l s.M (u,v))
    (hw : Weights s.M (u,v)) {j k : Nat} (hc : Cursors l s.M j k)
    (fits : let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
            Fits (capacity l) r.1 ∧ Fits (capacity l) r.2) :
    let t := semXIR I (branch l i) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ Banks l t.M r ∧ Weights t.M r ∧ Cursors l t.M (j+1) k ∧ Stable l s.M t.M := by
  dsimp only [branch,semXIR_seq]
  let w := semXIR I (walk l i) s
  obtain ⟨hi,ha,hf⟩ := walk_sem l I s hs hz u v h.left h.right i fits
  have keep (z : Nat) (hl : 52 < z) (hh : z < regs) : rd w.M z = rd s.M z := by
    have := (padded_layout l).1
    have := (padded_layout l).2.1
    exact hf z (by unfold Outside; omega)
  have he : Weights w.M (u,v) :=
    ⟨(keep 188 (by decide) (by decide)).trans hw.1,(keep 189 (by decide) (by decide)).trans hw.2⟩
  have hp : Cursors l w.M j k :=
    ⟨(keep 190 (by decide) (by decide)).trans hc.1,(keep 191 (by decide) (by decide)).trans hc.2⟩
  obtain ⟨ht,hg,hd,hk⟩ := advance_sem l i I w hi u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) he hp
  exact ⟨ht,ha.frame (fun z hz' => hk z (by unfold regs at hz'; omega)),hg,hd,
    fun z hz' ho => (hk z (by omega)).trans (hf z ho)⟩

theorem transition_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (r : Solver.Pair K) (h : Banks l s.M r)
    (hw : Weights s.M r) (bm : r.1.w < 2^64) (bn : r.2.w < 2^64)
    {j k : Nat} (hj : j < Rows.quota l) (hk : k < Samples.width l) (hc : Cursors l s.M j k)
    (fits : let z := Solver.step r.1 r.2 (rdK s.M (Rows.coords+j)) (Samples.sample l s.M k j)
            Fits (capacity l) z.1 ∧ Fits (capacity l) z.2) :
    let t := semXIR I (transition l) s
    let z := Solver.step r.1 r.2 (rdK s.M (Rows.coords+j)) (Samples.sample l s.M k j)
    Inv t.M ∧ Banks l t.M z ∧ Weights t.M z ∧ Cursors l t.M (j+1) k ∧ Stable l s.M t.M := by
  obtain ⟨i,w,⟨hi,hx,_,_,_,hf⟩,he,ht⟩ := iteration_sem l I s hs (branch l) h.left.1 h.right.1
    hw.1 hw.2 bm bn hj hk hc.1 hc.2
  have size : w.M.size = s.M.size := by
    have := congrArg (fun t : St => t.M.size) ht
    simpa only [size_sem] using this.symm
  have ha : Banks l w.M r := h.frame (fun z hz' =>
    hf z (by unfold regs at hz'; omega) (by unfold regs at hz'; omega)
      (by unfold regs at hz'; omega) (by unfold regs at hz'; omega)
      (by unfold regs at hz'; omega) (by unfold regs at hz'; omega))
  have keep (z : Nat) (hl : 188 ≤ z) (hh : z ≤ 191) : rd w.M z = rd s.M z :=
    hf z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have wg : Weights w.M r :=
    ⟨(keep 188 (by decide) (by decide)).trans hw.1,(keep 189 (by decide) (by decide)).trans hw.2⟩
  have cp : Cursors l w.M j k :=
    ⟨(keep 190 (by decide) (by decide)).trans hc.1,(keep 191 (by decide) (by decide)).trans hc.2⟩
  have eq := branch_sem l i I w hi (by omega) r.1 r.2 ha wg cp (by
    dsimp only; rw [hx,he]; exact fits)
  dsimp only at eq ⊢
  rw [hx,he] at eq
  rw [transition,ht]
  exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,fun z hz' ho => (eq.2.2.2.2 z hz' ho).trans
    (hf z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Samples (degree sample width)
open Rows (quota)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def beginSamples (l : Fin 3) (k : Nat) : XIR := .blk [
  .const 190 (toWord Rows.coords),.const 191 (toWord (Samples.base+k)),
  .const 195 (toWord (quota l))]
def interpolate (l : Fin 3) (k : Nat) : XIR :=
  .seq (beginSamples l k) (.loopK 196 195 (toWord (quota l)) (transition l))

theorem interpolate_static (l : Fin 3) (k : Nat) :
    WF (interpolate l k) ∧ NoLoopT (interpolate l k) ∧ hasOut (interpolate l k) = false ∧
    sizeIR (interpolate l k) ≤ 735 ∧
    (∀ t, cost (interpolate l k) t ≤ 14+quota l*(112+244*capacity l)) ∧
    ∀ z, 196 < z → ¬ Writes (interpolate l k) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := transition_static l
  have hb : quota l < 2^64 := by have := Rows.quota_bound l; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [interpolate,beginSamples,WF,Prim.dst,hw,hf 196 (by decide),cTmp,regs]
  · simp [interpolate,beginSamples,NoLoopT,hl]
  · simp [interpolate,beginSamples,hasOut,ho]
  · simp [interpolate,beginSamples,sizeIR,blkSteps]; omega
  · intro t
    have := Nat.mul_le_mul_left (quota l)
      (show cost (transition l) t+3 ≤ 112+244*capacity l by have := hc t; omega)
    simp [interpolate,beginSamples,cost,blkSteps,toNat_toWord hb]; omega
  · intro z hz'
    simp [interpolate,beginSamples,Writes,Prim.dst,hf z (by omega),cTmp]; omega

variable {m : Nat}
noncomputable def afterRows (l : Fin 3) (dom : Fin m ↪ K) (q : Fin m → K) (j : Nat) :=
  Solver.run dom q (degree l) ((List.finRange m).take j)

theorem after_succ (l : Fin 3) (dom : Fin m ↪ K) (q : Fin m → K) (j : Nat) (hj : j < m) :
    afterRows l dom q (j+1) =
      Solver.step (afterRows l dom q j).1 (afterRows l dom q j).2 (dom ⟨j,hj⟩) (q ⟨j,hj⟩) := by
  unfold afterRows
  rw [List.take_succ_eq_append_getElem (by simpa using hj),List.getElem_finRange]
  simp [Solver.run,List.foldl_append]

theorem after_bounds (l : Fin 3) (dom : Fin m ↪ K) (q : Fin m → K) (j : Nat) (hj : j ≤ quota l) :
    let r := afterRows l dom q j
    r.1.w < 2^64 ∧ r.2.w < 2^64 ∧ Fits (capacity l) r.1 ∧ Fits (capacity l) r.2 := by
  let xs := (List.finRange m).take j
  have hw := (Solver.run_spec dom q (degree l) xs).1.weight
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := run_fits dom q (degree l) xs
  have hb : xs.length ≤ quota l := (List.length_take_le _ _).trans hj
  have hd : degree l ≤ 65541 := by fin_cases l <;> decide
  have := Rows.quota_bound l
  dsimp only [afterRows,Fits,capacity]
  unfold xs at *
  exact ⟨by omega,by omega,⟨by omega,by omega⟩,by omega,by omega⟩

structure Running (l : Fin 3) (M : Mem) (k : Nat) (dom : Fin m ↪ K) (q : Fin m → K)
    (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  banks : Banks l s.M (afterRows l dom q j)
  weights : Weights s.M (afterRows l dom q j)
  cursors : Cursors l s.M j k
  keep : ∀ z, 196 < z → Outside (2*capacity l) z → rd s.M z = rd M z

theorem input_bounds (l : Fin 3) {j k : Nat} (hj : j < quota l) (hk : k < width l) :
    196 < Rows.coords+j ∧ Outside (2*capacity l) (Rows.coords+j) ∧
    196 < Samples.start l j+k ∧ Outside (2*capacity l) (Samples.start l j+k) := by
  have he := Samples.start_mono l (Nat.succ_le_of_lt hj)
  rw [Samples.start_step] at he
  have hb := (layout l).2.1
  unfold Samples.stop at hb
  have hl : Samples.base ≤ Samples.start l j := Nat.le_add_right _ _
  have := Rows.quota_bound l
  have ha : Rows.coords + 65554 ≤ Samples.base := by decide
  have hp : 196 < Rows.coords := by decide
  have hq := (padded_layout l).2.1
  unfold Outside; omega

theorem run_sample (l : Fin 3) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (dom : Fin m ↪ K) (q : Fin m → K) (hm : m = quota l) {k : Nat} (hk : k < width l)
    (dx : ∀ i, dom i = rdK M (Rows.coords+i.val)) (dy : ∀ i, q i = sample l M k i.val)
    (j : Nat) (s : St) (hj : j < quota l) (h : Running l M k dom q j s) :
    Running l M k dom q (j+1) (decS 196 (semXIR I (transition l) s)) := by
  let r := afterRows l dom q j
  have hj' : j < m := by omega
  obtain ⟨hl,ha,hr,hb⟩ := input_bounds l hj hk
  have x : rdK s.M (Rows.coords+j) = dom ⟨j,hj'⟩ :=
    (congrArg wK (h.keep _ hl ha)).trans (dx ⟨j,hj'⟩).symm
  have y : sample l s.M k j = q ⟨j,hj'⟩ :=
    (congrArg wK (h.keep _ hr hb)).trans (dy ⟨j,hj'⟩).symm
  have eq : Solver.step r.1 r.2 (rdK s.M (Rows.coords+j)) (sample l s.M k j) =
      afterRows l dom q (j+1) := by rw [x,y,after_succ l dom q j hj']
  obtain ⟨bm,bn,_⟩ := after_bounds l dom q j hj.le
  have fits := (after_bounds l dom q (j+1) hj).2.2
  have ht := transition_sem l I s h.inv (h.size.symm ▸ hz) r h.banks h.weights bm bn hj hk
    h.cursors (by dsimp only; rw [eq]; exact fits)
  dsimp only at ht
  rw [eq] at ht
  obtain ⟨hi,hs,hw,hc,hf⟩ := ht
  refine ⟨inv_decS hi (by decide),?_,hs.frame ?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · intro z hz'; exact rd_decS (by unfold regs at hz'; omega) _
  · exact ⟨(rd_decS (by decide) _).trans hw.1,(rd_decS (by decide) _).trans hw.2⟩
  · exact ⟨(rd_decS (by decide) _).trans hc.1,(rd_decS (by decide) _).trans hc.2⟩
  · intro z hz' ho
    exact (rd_decS (by omega) _).trans ((hf z (by omega) ho).trans (h.keep z hz' ho))

theorem run_entry (l : Fin 3) (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (dom : Fin m ↪ K) (q : Fin m → K) (k : Nat)
    (h : Banks l M (Solver.initialPair (degree l)))
    (hw : Weights M (Solver.initialPair (degree l)))
    (he : rd t.M 195 = toWord (quota l) ∧ Cursors l t.M 0 k ∧
      ∀ z, z ≠ 190 → z ≠ 191 → z ≠ 195 → rd t.M z = rd M z) :
    Running l M k dom q 0 ⟨entryK 196 195 (toWord (quota l)) t.M,t.o⟩ := by
  have keep (z : Nat) (hz : 196 < z) :
      rd (entryK 196 195 (toWord (quota l)) t.M) z = rd M z := by
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2.2 z (by omega) (by omega) (by omega)
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,?_,fun z hz _ => keep z hz⟩
  · simp only [size_entryK,hz]
  · have eq : afterRows l dom q 0 = Solver.initialPair (degree l) := by simp [afterRows,Solver.run]
    rw [eq]
    exact h.frame (fun z hz => keep z (by unfold regs at hz; omega))
  · rw [show afterRows l dom q 0 = Solver.initialPair (degree l) by simp [afterRows,Solver.run]]
    dsimp only [Weights]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact ⟨(he.2.2 _ (by decide) (by decide) (by decide)).trans hw.1,
      (he.2.2 _ (by decide) (by decide) (by decide)).trans hw.2⟩
  · dsimp only [Cursors]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact he.2.1

theorem run_start (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (dom : Fin m ↪ K) (q : Fin m → K) (k : Nat)
    (h : Banks l s.M (Solver.initialPair (degree l)))
    (hw : Weights s.M (Solver.initialPair (degree l))) :
    let t := semXIR I (beginSamples l k) s
    Inv t.M ∧ rd t.M 195 = toWord (quota l) ∧
    Running l s.M k dom q 0 ⟨entryK 196 195 (toWord (quota l)) t.M,t.o⟩ := by
  let t := semXIR I (beginSamples l k) s
  have ht : Inv t.M := inv_sem I (by simp [beginSamples,WF,Prim.dst]) hs
  have he : rd t.M 195 = toWord (quota l) ∧ Cursors l t.M 0 k ∧
      ∀ z, z ≠ 190 → z ≠ 191 → z ≠ 195 → rd t.M z = rd s.M z := by
    unfold Cursors t beginSamples
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,Samples.start]
    intro z h1 h2 h3; simp [h1,h2,h3]
  exact ⟨ht,he.1,run_entry l s.M t ht (size_sem I (beginSamples l k) s) dom q k h hw he⟩

theorem interpolate_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (dom : Fin m ↪ K) (q : Fin m → K) (hm : m = quota l)
    {k : Nat} (hk : k < width l)
    (dx : ∀ i, dom i = rdK s.M (Rows.coords+i.val)) (dy : ∀ i, q i = sample l s.M k i.val)
    (h : Banks l s.M (Solver.initialPair (degree l)))
    (hw : Weights s.M (Solver.initialPair (degree l))) :
    let t := semXIR I (interpolate l k) s
    let r := Solver.run dom q (degree l) (List.finRange m)
    Inv t.M ∧ Banks l t.M r ∧ Weights t.M r ∧
    ∀ z, 196 < z → Outside (2*capacity l) z → rd t.M z = rd s.M z := by
  obtain ⟨ht,hn,h0⟩ := run_start l I s hs dom q k h hw
  have hb : quota l < 2^64 := by have := Rows.quota_bound l; omega
  have he := loopK_run I (c := 196) (n := 195) (transition l) (Running l s.M k dom q)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (run_sample l I s.M hz dom q hm hk dx dy)
  have eq : afterRows l dom q (quota l) = Solver.run dom q (degree l) (List.finRange m) := by
    unfold afterRows; rw [List.take_of_length_le (by rw [List.length_finRange,hm])]
  dsimp only
  rw [← eq]
  exact ⟨he.inv,he.banks,he.weights,he.keep⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Rows (quota)
open Samples (degree)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def span (l : Fin 3) := 2*capacity l+2
def unitIndex (l : Fin 3) (side : Bool) := 2*quota l + side.toNat
def seedValue (l : Fin 3) (side : Bool) (j : Nat) : K := if j = unitIndex l side then 1 else 0
def Seeded (l : Fin 3) (M : Mem) (side : Bool) (j : Nat) :=
  ∀ k < j, rdK M (bank side+k) = seedValue l side k

theorem seeded_banks (l : Fin 3) (M : Mem) (a : Seeded l M false (span l))
    (b : Seeded l M true (span l)) : Banks l M (Solver.initialPair (degree l)) := by
  have pad (s : Bool) (h : Seeded l M s (span l)) :
      rdK M (bank s+2*capacity l) = 0 ∧ rdK M (bank s+2*capacity l+1) = 0 := by
    rw [Nat.add_assoc (bank s),h _ (by unfold span; omega),h _ (by unfold span; omega)]
    have e : unitIndex l s < 2*capacity l := by cases s <;> simp [unitIndex,capacity]; omega
    simp [seedValue,show 2*capacity l ≠ unitIndex l s by omega,
      show 2*capacity l+1 ≠ unitIndex l s by omega]
  refine ⟨⟨⟨by simp [Solver.initialPair,Fits,capacity],?_⟩,pad false a⟩,
    ⟨⟨by simp [Solver.initialPair,Fits,capacity],?_⟩,pad true b⟩⟩
  · intro j hj
    unfold capacity at hj
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc (bank false),a _ (by unfold span capacity; omega),a _ (by unfold span capacity; omega)]
    simp [Solver.initialPair,capacity,seedValue,unitIndex,coeff_one]
    split_ifs <;> first | rfl | omega
  · intro j hj
    unfold capacity at hj
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc (bank true),b _ (by unfold span capacity; omega),b _ (by unfold span capacity; omega)]
    simp [Solver.initialPair,capacity,seedValue,unitIndex,coeff_one]
    simp [show 2*j ≠ 2*quota l+1 by omega,show quota l-j = 0 ↔ j = quota l by omega]

def startSeed (l : Fin 3) : XIR := .blk [
  .const 47 (toWord (bank false)),.const 48 (toWord (bank true)),
  .const 49 (toWord (bank false+2)),.const 50 (toWord (bank true+2)),
  .const 51 (toWord (span l)),.const 188 (toWord 0),.const 189 (toWord (degree l))]
def flags (l : Fin 3) : XIR := .blk [
  .const 44 (toWord (bank false+unitIndex l false)),.op .eq 44 47 44,
  .const 45 (toWord (bank true+unitIndex l true)),.op .eq 45 48 45]
def seedBody (l : Fin 3) := XIR.seq (flags l) (.seq writeOps bump)
def seedBanks (l : Fin 3) : XIR :=
  .seq (startSeed l) (.loopK 52 51 (toWord (span l)) (seedBody l))

theorem seed_eq (l : Fin 3) (side : Bool) (j : Nat) (hj : j < span l) :
    toWord (bank side+j) = toWord (bank side+unitIndex l side) ↔ j = unitIndex l side := by
  have hb : bank side + span l < 2^64 ∧ unitIndex l side < span l := by
    fin_cases l <;> cases side <;> decide
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have he := congrArg BitVec.toNat h
  rw [toNat_toWord (by omega),toNat_toWord (by omega)] at he
  omega

theorem flags_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hj : j < span l) (h : Addresses s.M (bank false+j) (bank true+j)) :
    let t := semXIR I (flags l) s
    Inv t.M ∧ rdK t.M 44 = seedValue l false j ∧ rdK t.M 45 = seedValue l true j ∧
    ∀ k, 46 < k → rd t.M k = rd s.M k := by
  refine ⟨inv_sem I (by simp [flags,WF,Prim.dst]) hs,?_⟩
  unfold Lvm.X.rdK
  rw [flags,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,h.1,h.2.1,XOp.eval,seed_eq l _ j hj,seedValue,apply_ite wK]
  refine ⟨rfl,rfl,?_⟩
  intro k hk; simp [show k ≠ 44 by omega,show k ≠ 45 by omega]

theorem Seeded.more {l : Fin 3} {side : Bool} {M N : Mem} {j : Nat} (h : Seeded l M side j)
    (he : rdK N (bank side+j) = seedValue l side j)
    (hf : ∀ k < j, rd N (bank side+k) = rd M (bank side+k)) : Seeded l N side (j+1) := by
  intro k hk
  by_cases e : k = j
  · subst k; exact he
  · exact (congrArg wK (hf k (by omega))).trans (h k (by omega))

structure Seeding (l : Fin 3) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  addr : Addresses s.M (bank false+j) (bank true+j)
  left : Seeded l s.M false j
  right : Seeded l s.M true j
  keep : ∀ k, Outside j k → rd s.M k = rd M k

theorem seed_step (l : Fin 3) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < span l) (h : Seeding l M j s) :
    Seeding l M (j+1) (decS 52 (semXIR I (seedBody l) s)) := by
  obtain ⟨hl,hm,hh⟩ := padded_layout l
  have hb : XB.mem6B < 2^64 := by decide
  have size := h.size
  let a := semXIR I (flags l) s
  let t := semXIR I writeOps a
  obtain ⟨hi,ea,eb,fa⟩ := flags_sem l I s h.inv hj h.addr
  have sa : a.M.size = s.M.size := size_sem ..
  unfold span at hj
  obtain ⟨ht,ep',eq',ft'⟩ := write_sem I a hi ((fa 47 (by decide)).trans h.addr.1)
    ((fa 48 (by decide)).trans h.addr.2.1) (by omega) (by omega) (by omega) (by omega)
  have ep := ep'.trans ea
  have eq := eq'.trans eb
  have ft (k : Nat) (hk : 46 < k) (p : k ≠ bank false+j) (q : k ≠ bank true+j) :
      rd t.M k = rd s.M k := (ft' k hk p q).trans (fa k hk)
  unfold regs at hl
  have addr : Addresses t.M (bank false+j) (bank true+j) := by
    obtain ⟨a,b,c,d⟩ := h.addr
    exact ⟨(ft 47 (by decide) (by omega) (by omega)).trans a,
      (ft 48 (by decide) (by omega) (by omega)).trans b,
      (ft 49 (by decide) (by omega) (by omega)).trans c,
      (ft 50 (by decide) (by omega) (by omega)).trans d⟩
  obtain ⟨hw,ha,fw⟩ := bump_sem I t ht addr
  let w := decS 52 (semXIR I bump t)
  have keep (k : Nat) (hk : 52 < k) : rd w.M k = rd t.M k :=
    (rd_decS (by omega) _).trans (fw k (by omega))
  have same (k : Nat) (hk : 52 < k) (a : k ≠ bank false+j) (b : k ≠ bank true+j) :
      rd w.M k = rd s.M k := (keep k hk).trans (ft k (by omega) a b)
  rw [seedBody,semXIR_seq,semXIR_seq]
  refine ⟨inv_decS hw (by decide),?_,?_,h.left.more ?_ ?_,h.right.more ?_ ?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · dsimp only [Addresses]
    rw [rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),
      ← Nat.add_assoc (bank false) j 1,← Nat.add_assoc (bank true) j 1]
    exact ha
  · exact (congrArg wK (keep _ (by omega))).trans ep
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · exact (congrArg wK (keep _ (by omega))).trans eq
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · intro k hk
    unfold Outside at hk
    exact (same k hk.1 (by omega) (by omega)).trans (h.keep k (by unfold Outside; omega))

theorem seed_static (l : Fin 3) :
    WF (seedBanks l) ∧ NoLoopT (seedBanks l) ∧ hasOut (seedBanks l) = false ∧
    sizeIR (seedBanks l) = 52 ∧ (∀ t, cost (seedBanks l) t = 22+28*span l) ∧
    ∀ z, 189 < z → ¬ Writes (seedBanks l) z := by
  have hb : span l < 2^64 := by fin_cases l <;> decide
  simp [seedBanks,startSeed,seedBody,flags,bump,writeOps,WF,NoLoopT,hasOut,sizeIR,cost,
    blkSteps,Prim.dst,Writes,cTmp,regs,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

theorem seed_entry (l : Fin 3) (t : St) (ht : Inv t.M)
    (ha : Addresses t.M (bank false) (bank true)) :
    Seeding l t.M 0 ⟨entryK 52 51 (toWord (span l)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,fun _ hj => False.elim (by omega),
    fun _ hj => False.elim (by omega),?_⟩
  · simp only [size_entryK]
  · dsimp only [Addresses]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide),
      entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact ha
  · intro k hk
    have := hk.1
    exact entryK_frame _ (by omega) (by unfold cTmp; omega)

theorem seed_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let v := semXIR I (seedBanks l) s
    Inv v.M ∧ Banks l v.M (Solver.initialPair (degree l)) ∧
    Weights v.M (Solver.initialPair (degree l)) ∧
    ∀ z, 189 < z → Outside (span l) z → rd v.M z = rd s.M z := by
  let t := semXIR I (startSeed l) s
  have ht : Inv t.M := inv_sem I (by simp [startSeed,WF,Prim.dst]) hs
  have he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (span l) ∧
      Weights t.M (Solver.initialPair (degree l)) ∧ ∀ z, 189 < z → rd t.M z = rd s.M z := by
    unfold Weights Addresses t startSeed
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,Solver.initialPair]
    intro z hk
    simp [show z ≠ 47 by omega,show z ≠ 48 by omega,show z ≠ 49 by omega,
      show z ≠ 50 by omega,show z ≠ 51 by omega,show z ≠ 188 by omega,show z ≠ 189 by omega]
  have hb : span l < 2^64 := by fin_cases l <;> decide
  have size : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
  have h := loopK_run I (c := 52) (n := 51) (seedBody l) (Seeding l t.M)
    t ht (by decide) (by decide) (by decide) he.2.1 hb (seed_entry l t ht he.1) (seed_step l I t.M size)
  refine ⟨h.inv,seeded_banks l _ h.left h.right,?_,fun z hz' ho => (h.keep z ho).trans (he.2.2.2 z hz')⟩
  exact ⟨(h.keep 188 (by exact ⟨by decide,.inl (by decide),.inl (by decide)⟩)).trans he.2.2.1.1,
    (h.keep 189 (by exact ⟨by decide,.inl (by decide),.inl (by decide)⟩)).trans he.2.2.1.2⟩

def solveRows (l : Fin 3) (k : Nat) : XIR := .seq (seedBanks l) (interpolate l k)

theorem solve_static (l : Fin 3) (k : Nat) :
    WF (solveRows l k) ∧ NoLoopT (solveRows l k) ∧ hasOut (solveRows l k) = false ∧
    sizeIR (solveRows l k) ≤ 788 ∧
    (∀ t, cost (solveRows l k) t ≤ 37+28*span l+quota l*(112+244*capacity l)) ∧
    ∀ z, 196 < z → ¬ Writes (solveRows l k) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := seed_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := interpolate_static l k
  refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
  · simp [solveRows,hasOut,ho,ao]
  · rw [solveRows,sizeIR]; omega
  · intro t; have := ac t; rw [solveRows,cost,hc]; omega
  · intro z hz'; exact not_or.mpr ⟨hf z (by omega),af z hz'⟩

theorem solve_sem {l : Fin 3} (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {L : Log} {f : Wire.Front} {x : Samples.Position l → Word} {ys : List (Samples.Position l)}
    (h : Samples.Batch L f s.M x ys) (k : Nat) (hk : k < Samples.width l) :
    let t := semXIR I (solveRows l k) s
    let r := Solver.run (Samples.domain h) (fun i => Samples.sample l s.M k i.val)
      (degree l) (List.finRange ys.length)
    Inv t.M ∧ Banks l t.M r ∧ Weights t.M r ∧
    ∀ z, 196 < z → Outside (span l) z → rd t.M z = rd s.M z := by
  let u := semXIR I (seedBanks l) s
  obtain ⟨hu,ha,hw,hf⟩ := seed_sem l I s hs hz
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have eq (z : Nat) (hl : 196 < z) (ho : z < bank false) :
      rdK s.M z = rdK u.M z := by
    have := (padded_layout l).2.1
    exact congrArg wK (hf z (by omega) (by unfold Outside; omega)).symm
  have bound (i : Fin ys.length) :
      Rows.coords+i.val < bank false ∧ Samples.start l i.val+k < bank false := by
    have hj := i.isLt.trans_eq h.1
    have ht := Samples.start_mono l (Nat.succ_le_of_lt hj)
    rw [Samples.start_step] at ht
    have hb := (layout l).2.1
    unfold Samples.stop at hb
    have := Rows.quota_bound l
    have hp : Rows.coords+65554 < bank false := by decide
    omega
  obtain ⟨ht,hb,hg,he⟩ := interpolate_sem l I u hu size (Samples.domain h)
    (fun i => Samples.sample l s.M k i.val) h.1 hk
    (fun i => by
      obtain ⟨hl,_,_⟩ := input_bounds l (i.isLt.trans_eq h.1) hk
      exact eq _ hl (bound i).1)
    (fun i => by
      obtain ⟨_,_,hl,_⟩ := input_bounds l (i.isLt.trans_eq h.1) hk
      exact eq _ hl (bound i).2) ha hw
  refine ⟨ht,hb,hg,fun z hl ho => ?_⟩
  have ho' : Outside (2*capacity l) z := by unfold Outside span at ho; unfold Outside; omega
  exact (he z hl ho').trans (hf z (by omega) ho)

def levelSteps (l : Fin 3) := 37+28*span l+quota l*(112+244*capacity l)
def solveCost (l : Fin 3) (t : Nat) :=
  ∑ k ∈ Finset.range (Samples.width l), cost (solveRows l k) t

theorem solve_budget (t : Nat) :
    solveCost 0 t + solveCost 1 t + solveCost 2 t ≤ 2229533240826 := by
  have h (l : Fin 3) : solveCost l t ≤ Samples.width l * levelSteps l := by
    unfold solveCost
    calc
      _ ≤ ∑ _k ∈ Finset.range (Samples.width l), levelSteps l :=
        Finset.sum_le_sum (fun k _ => (solve_static l k).2.2.2.2.1 t)
      _ = _ := by simp
  exact (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)).trans (by decide)

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Solver (Row)
open RowFold (rounds)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def numAt (p n j : Nat) := p+2*(n-1-j)
def denAt (p n j : Nat) := numAt p n j+1

theorem Stored.coeffs {M : Mem} {p n : Nat} {u : Row K} (h : Stored M p n u)
    (j : Nat) (hj : j < n) :
    rdK M (numAt p n j) = u.num.coeff j ∧ rdK M (denAt p n j) = u.den.coeff j := by
  have he := h.2 (n-1-j) (by omega)
  rw [show n-1-(n-1-j) = j by omega] at he
  exact ⟨congrArg (fun z : E2 => z.re) he,congrArg (fun z : E2 => z.im) he⟩

def probeDen (p n j : Nat) : XIR :=
  .seq (.blk [.const 59 (toWord (denAt p n j))]) (.load 60 59)

theorem probe_sem (I : Array Word) (s : St) (hs : Inv s.M) {p n : Nat} {u : Row K}
    (h : Stored s.M p n u) (hb : p+2*n < 2^64) (j : Nat) (hj : j < n) (hl : regs ≤ p) :
    let t := semXIR I (probeDen p n j) s
    Inv t.M ∧ rdK t.M 60 = u.den.coeff j ∧ ∀ z, 60 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (.blk [.const 59 (toWord (denAt p n j))]) s
  have ha : Inv a.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have he : rd a.M 59 = toWord (denAt p n j) ∧ ∀ z, 59 < z → rd a.M z = rd s.M z := by
    unfold a
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [show z ≠ 59 by omega]
  obtain ⟨hx,hf,hi⟩ := load_sem I a ha (d := 60) (by decide) (by decide) he.1
    (by unfold denAt numAt; omega)
  have hz : 59 < denAt p n j := by unfold denAt numAt; unfold regs at hl; omega
  exact ⟨hi,(congrArg wK (hx.trans (he.2 _ hz))).trans (h.coeffs j hj).2,
    fun z hk => (hf z (by omega)).trans (he.2 z (by omega))⟩

/-- Dispatch to a degree-specific division loop after testing each possible
leading coefficient from highest to lowest. -/
def scanDen (p n : Nat) (f : Nat → XIR) : Nat → XIR
  | 0 => .seq (probeDen p n 0) (f 0)
  | j+1 => .seq (probeDen p n (j+1)) (.ite 60 (f (j+1)) (scanDen p n f j))

theorem scan_sem (I : Array Word) (s : St) (hs : Inv s.M) {p n : Nat} {u : Row K}
    (h : Stored s.M p n u) (hb : p+2*n < 2^64) (hl : regs ≤ p)
    (f : Nat → XIR) (j : Nat) (hj : j < n) (hd : u.den.natDegree ≤ j) (hn : u.den ≠ 0) :
    ∃ t : St, Inv t.M ∧ rdK t.M 60 = u.den.leadingCoeff ∧
      (∀ z, 60 < z → rd t.M z = rd s.M z) ∧
      semXIR I (scanDen p n f j) s = semXIR I (f u.den.natDegree) t := by
  induction j generalizing s with
  | zero =>
    obtain ⟨hi,he,hf⟩ := probe_sem I s hs h hb 0 hj hl
    have hz : u.den.natDegree = 0 := by omega
    refine ⟨_,hi,?_,hf,?_⟩
    · rw [leadingCoeff,hz,he]
    · rw [hz,scanDen,semXIR_seq]
  | succ j ih =>
    let t := semXIR I (probeDen p n (j+1)) s
    obtain ⟨hi,he,hf⟩ := probe_sem I s hs h hb (j+1) hj hl
    have hzero : rd t.M 60 = 0 ↔ u.den.coeff (j+1) = 0 := by
      rw [← he]; exact wK_inj.symm
    rw [scanDen,semXIR_seq,semXIR_ite]
    by_cases hz : u.den.natDegree = j+1
    · have hne : rd t.M 60 ≠ 0 := fun h0 => hn (leadingCoeff_eq_zero.mp (by
        rw [leadingCoeff,hz]; exact hzero.mp h0))
      rw [ite_eq_right hne]
      refine ⟨t,hi,?_,hf,?_⟩
      · rw [leadingCoeff,hz]; exact he
      · rw [hz]
    · have h0 := hzero.mpr (coeff_eq_zero_of_natDegree_lt (by omega))
      rw [ite_eq_left h0]
      have ht := h.frame (N := t.M) hl (fun z h' => hf z (by unfold regs at h'; omega))
      obtain ⟨v,hv,ha,hk,eq⟩ := ih t hi ht (by omega) (by omega)
      exact ⟨v,hv,ha,fun z h' => (hk z h').trans (hf z h'),eq⟩

def chooseDen (l : Fin 3) (f : Bool → Nat → XIR) : XIR :=
  .seq compareWeights (.ite 194 (scanDen (bank true) (capacity l) (f true) (rounds l))
    (scanDen (bank false) (capacity l) (f false) (rounds l)))

theorem chooseDen_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (r : Solver.Pair K) (h : Banks l s.M r) (hw : Weights s.M r)
    (bm : r.1.w < 2^64) (bn : r.2.w < 2^64) (hd : (Solver.pick r).den.natDegree ≤ rounds l)
    (hn : (Solver.pick r).den ≠ 0) (f : Bool → Nat → XIR) :
    let a := Solver.pick r
    ∃ side t, Inv t.M ∧ rdK t.M 60 = a.den.leadingCoeff ∧
      Stored t.M (bank side) (capacity l) a ∧
      (∀ z, 194 < z → rd t.M z = rd s.M z) ∧
      semXIR I (chooseDen l f) s = semXIR I (f side a.den.natDegree) t := by
  let v := semXIR I compareWeights s
  obtain ⟨hi,he,hf⟩ := compare_sem I s hs hw.1 hw.2 bm bn
  have ha : Banks l v.M r := h.frame (fun z hz => hf z (by unfold regs at hz; omega))
  have hb : rounds l < capacity l := by fin_cases l <;> decide
  obtain ⟨hl,_,hm,_,hh⟩ := layout l
  let side := decide (r.2.w < r.1.w)
  have st : Stored v.M (bank side) (capacity l) (Solver.pick r) := by
    unfold side Solver.pick
    by_cases hle : r.1.w ≤ r.2.w
    · simpa [hle,not_lt.mpr hle] using ha.left.1
    · simpa [hle,lt_of_not_ge hle] using ha.right.1
  have bounds : regs ≤ bank side ∧ bank side+2*capacity l < 2^64 := by
    cases side <;> omega
  obtain ⟨t,ht,eq,hg,hu⟩ := scan_sem I v hi st bounds.2 bounds.1 (f side) _ hb hd hn
  have frame' (z : Nat) (hz : 194 < z) : rd t.M z = rd s.M z :=
    (hg z (by omega)).trans (hf z (by omega))
  refine ⟨side,t,ht,eq,st.frame bounds.1 (fun z hz => hg z (by unfold regs at hz; omega)),frame',?_⟩
  rw [← hu,chooseDen,semXIR_seq,semXIR_ite]
  simp only [he]
  by_cases hle : r.1.w ≤ r.2.w
  · simp [side,hle,not_lt.mpr hle,v]
  · simp [side,hle,lt_of_not_ge hle,v]

def Limits (P : XIR) (size fuel : Nat) : Prop :=
  WF P ∧ NoLoopT P ∧ hasOut P = false ∧ sizeIR P ≤ size ∧
  (∀ t, cost P t ≤ fuel) ∧ ∀ z, 194 < z → ¬ Writes P z

theorem scan_static (p n : Nat) (f : Nat → XIR) (j size fuel : Nat)
    (h : ∀ i ≤ j, Limits (f i) size fuel) :
    Limits (scanDen p n f j) ((j+1)*(size+5)) (fuel+5*(j+1)) := by
  induction j with
  | zero =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := h 0 le_rfl
    simp [Limits,scanDen,probeDen,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,hw,hl,ho]
    refine ⟨by omega,fun t => ?_,fun z hz' => ?_⟩
    · have := hc t; omega
    · simp [Writes,Prim.dst,hf z hz']; omega
  | succ j ih =>
    obtain ⟨aw,al,ao,az,ac,af⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := h (j+1) le_rfl
    simp [Limits,scanDen,probeDen,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,
      hw,hl,ho,aw,al,ao]
    refine ⟨?_,fun t => ?_,fun z hz' => ?_⟩
    · rw [Nat.succ_mul (j+1)]; omega
    · have := hc t; have := ac t; omega
    · simp [Writes,Prim.dst,hf z hz',af z hz']; omega

theorem chooseDen_static (l : Fin 3) (f : Bool → Nat → XIR) (size fuel : Nat)
    (h : ∀ side i, i ≤ rounds l → Limits (f side i) size fuel) :
    Limits (chooseDen l f) (3+2*((rounds l+1)*(size+5))) (3+fuel+5*(rounds l+1)) := by
  obtain ⟨aw,al,ao,az,ac,af⟩ := scan_static (bank false) (capacity l) _ _ _ _ (h false)
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := scan_static (bank true) (capacity l) _ _ _ _ (h true)
  simp [Limits,chooseDen,compareWeights,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,
    hw,hl,ho,aw,al,ao]
  refine ⟨by omega,fun t => ?_,fun z hz' => ?_⟩
  · have := hc t; have := ac t; omega
  · simp [Writes,Prim.dst,hf z hz',af z hz']; omega

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Finset LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Descending long division. Every quotient index in the sum is strictly
larger than j. The empty sum also handles constant denominators. -/
theorem quotient_coeff {num den Q : K[X]} {e : Nat}
    (hn : num = den * Q) (hz : den ≠ 0) (he : den.natDegree = e) (j : Nat) :
    Q.coeff j = (num.coeff (j+e) -
      ∑ i ∈ Finset.range e, den.coeff i * Q.coeff (j+e-i)) * (den.coeff e)⁻¹ := by
  have nz : den.coeff e ≠ 0 := by
    rw [← he]
    exact leadingCoeff_ne_zero.mpr hz
  have split : num.coeff (j+e) =
      (∑ i ∈ Finset.range e, den.coeff i * Q.coeff (j+e-i)) + den.coeff e * Q.coeff j := by
    rw [hn,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have cut : (∑ i ∈ Finset.range (j+e+1), den.coeff i * Q.coeff (j+e-i)) =
        ∑ i ∈ Finset.range (e+1), den.coeff i * Q.coeff (j+e-i) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      have hi' : den.natDegree < i := by
        simp only [Finset.mem_range] at hi
        omega
      rw [coeff_eq_zero_of_natDegree_lt hi',zero_mul]
    rw [cut,Finset.sum_range_succ,Nat.add_sub_cancel]
  rw [split,add_sub_cancel_left,mul_comm (den.coeff e),mul_assoc,mul_inv_cancel₀ nz,mul_one]

/-- A valid scalar locator forces exact divisibility when at most r
positions disagree with the proposed degree-bounded polynomial. -/
theorem exact_product {n d r : Nat} {dom : Fin n ↪ K} {q : Fin n → K}
    {S : Finset (Fin n)} {num den Q : K[X]}
    (h : Locate.Fits dom S (fun _ : Unit => q) r d den (fun _ => num))
    (hd : Q.natDegree ≤ d) (many : d+2*r < S.card)
    (miss : (S.filter fun i => Q.eval (dom i) ≠ q i).card ≤ r) :
    num = den * Q := by
  by_contra hn
  have deg : (num - den * Q).natDegree ≤ d+r :=
    (natDegree_sub_le _ _).trans (max_le (h.num ()) (natDegree_mul_le.trans
      ((Nat.add_le_add h.deg hd).trans (by omega))))
  have bound := card_filter_eval_eq_zero_le dom (sub_ne_zero.mpr hn)
    (S.filter fun i => Q.eval (dom i) = q i) (by
      intro i hi
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hi
      rw [eval_sub,eval_mul,he,h.eqn i hs (),sub_self])
  have split := Finset.card_filter_add_card_filter_not (s := S) (fun i => Q.eval (dom i) = q i)
  change (S.filter fun i => ¬Q.eval (dom i) = q i).card ≤ r at miss
  omega

open Samples (degree sample domain project received extDomain laneIndex source_index)

/-- The selected row of the interpolator on an actual machine batch is
an exact product for the requested base-field component. The error
budget is charged once over whole rows before any projection. -/
theorem input_product {l : Fin 3} {L : Log} {f : Wire.Front} {M : Mem}
    {x : Samples.Position l → Word} {ys : List (Samples.Position l)}
    (h : Samples.Batch L f M x ys)
    (P : Fin (2^rounds l) → Polynomial E2) (ht : DegLE (degree l) P)
    (miss : ((List.finRange ys.length).toFinset \ agree (extDomain h) P (received L f ys)).card ≤ rounds l)
    (k : Nat) (hk : k < Samples.width l) :
    let u := Solver.pick (Solver.run (domain h) (fun i => sample l M k i.val)
      (degree l) (List.finRange ys.length))
    let Q := Solver.component (project l k) (P ⟨laneIndex l k,(source_index l k hk).1⟩)
    u.den ≠ 0 ∧ u.den.natDegree ≤ rounds l ∧ Q.natDegree ≤ degree l ∧ u.num = u.den * Q := by
  let xs := List.finRange ys.length
  let a : Fin (2^rounds l) := ⟨laneIndex l k,(source_index l k hk).1⟩
  let Q := Solver.component (project l k) (P a)
  have hc : xs.length = degree l + 2*rounds l+1 := by
    rw [List.length_finRange,h.1,Samples.count_eq]
  have hs := Solver.solves (domain h) (fun i => sample l M k i.val) xs (List.nodup_finRange _) hc
  have hd : Q.natDegree ≤ degree l := (Solver.component_deg (project l k) (P a)).trans (ht a)
  have many : degree l + 2*rounds l < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_finRange _),hc]
    omega
  refine ⟨hs.nz,hs.deg,hd,exact_product hs hd many (le_trans (card_le_card ?_) miss)⟩
  intro i hi
  obtain ⟨hmem,ne⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_sdiff.mpr ⟨hmem,fun hag => ne ?_⟩
  have hval := (mem_agree _ _ _ _).mp hag a
  change (P a).eval (algebraMap K E2 (domain h i)) = received L f ys a i at hval
  change (Solver.component (project l k) (P a)).eval (domain h i) = sample l M k i.val
  rw [Solver.component_eval (algebraMap K E2) (project l k) (Samples.project_linear l k),
    hval,Samples.sample_eq h k hk]

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Invert the leading coefficient once, before the quotient loop. -/
def invertLead : XIR := .blk (invKC 61 60)

theorem invertLead_static :
    WF invertLead ∧ NoLoopT invertLead ∧ hasOut invertLead = false ∧
    sizeIR invertLead = 1033 ∧ (∀ t, cost invertLead t = 1033) ∧
    ∀ z, 61 < z → ¬ Writes invertLead z := by
  refine ⟨wf_invK 61 60 (by decide), by simp [invertLead,NoLoopT],
    by simp [invertLead,hasOut],?_,cost_invK 61 60,?_⟩
  · rw [invertLead,sizeIR,len_invKC]; rfl
  · intro z hz h
    obtain ⟨op,hop,he⟩ := h
    have := invKC_dst 61 60 op hop
    omega

theorem invertLead_sem (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I invertLead s
    Inv t.M ∧ rdK t.M 61 = (rdK s.M 60)⁻¹ ∧
    ∀ z, 12 ≤ z → z ≠ 61 → rd t.M z = rd s.M z := by
  refine ⟨inv_sem I invertLead_static.1 hs,?_,?_⟩
  · rw [invertLead,sem_blk]
    exact invKC_spec (M := s.M) (d := 61) (a := 60) hs (by decide) (by decide)
  · intro z hz hn
    rw [invertLead,sem_blk]
    exact invKC_frame 61 60 (.inr hz) hn s.M

/-- The first numerator word corresponds to degree d + e. -/
def divideInit (p n d e : Nat) : XIR := .blk [
  .const 62 (toWord (p+2*(n-1-(d+e)))),.const 63 (toWord (d+1))]
def divideSetup (p n d e : Nat) : XIR := .seq (divideInit p n d e) invertLead

theorem divideSetup_static (p n d e : Nat) :
    WF (divideSetup p n d e) ∧ NoLoopT (divideSetup p n d e) ∧
    hasOut (divideSetup p n d e) = false ∧ sizeIR (divideSetup p n d e) = 1037 ∧
    (∀ t, cost (divideSetup p n d e) t = 1037) ∧
    ∀ z, 63 < z → ¬ Writes (divideSetup p n d e) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := invertLead_static
  refine ⟨⟨by simp [divideInit,WF,Prim.dst],hw⟩,⟨by simp [divideInit,NoLoopT],hl⟩,?_,?_,?_,?_⟩
  · simp [divideSetup,divideInit,hasOut,ho]
  · simp [divideSetup,divideInit,sizeIR,blkSteps,hz]
  · intro t; simp [divideSetup,divideInit,cost,blkSteps,hc]
  · intro z hz'
    exact not_or.mpr ⟨by simp [divideInit,Writes,Prim.dst]; omega,hf z (by omega)⟩

theorem divideSetup_sem (p n d e : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (divideSetup p n d e) s
    Inv t.M ∧ rdK t.M 61 = (rdK s.M 60)⁻¹ ∧
    rd t.M 62 = toWord (p+2*(n-1-(d+e))) ∧ rd t.M 63 = toWord (d+1) ∧
    ∀ z, 63 < z → rd t.M z = rd s.M z := by
  let u := semXIR I (divideInit p n d e) s
  have hu : Inv u.M := inv_sem I (by simp [divideInit,WF,Prim.dst]) hs
  have h : rd u.M 62 = toWord (p+2*(n-1-(d+e))) ∧ rd u.M 63 = toWord (d+1) ∧
      ∀ z, z ≠ 62 → z ≠ 63 → rd u.M z = rd s.M z := by
    unfold u divideInit
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h1 h2
    simp [h1,h2]
  obtain ⟨ht,hi,hf⟩ := invertLead_sem I u hu
  dsimp only [divideSetup,semXIR_seq]
  refine ⟨ht,hi.trans ?_,(hf 62 (by decide) (by decide)).trans h.1,
    (hf 63 (by decide) (by decide)).trans h.2.1,?_⟩
  · exact congrArg (fun w : Word => (wK w)⁻¹) (h.2.2 60 (by decide) (by decide))
  · intro z hz
    exact (hf z (by omega) (by omega)).trans (h.2.2 z (by omega) (by omega))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Replace a consumed numerator coefficient by one quotient coefficient.
The intervening denominator word is retained. -/
def saveQuotient : XIR := .seq (.store 62 65) (.seq (Samples.inc 62) (Samples.inc 62))

theorem saveQuotient_static :
    WF saveQuotient ∧ NoLoopT saveQuotient ∧ hasOut saveQuotient = false ∧
    sizeIR saveQuotient = 9 ∧ (∀ t, cost saveQuotient t = 8) ∧
    ∀ z, 62 < z → ¬ Writes saveQuotient z := by
  simp [saveQuotient,Samples.inc,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem saveQuotient_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord p) (hl : regs ≤ p) (hb : p < 2^64) (hz : p < s.M.size) :
    let t := semXIR I saveQuotient s
    Inv t.M ∧ rdK t.M p = rdK s.M 65 ∧ rd t.M 62 = toWord (p+2) ∧
    ∀ z, 12 ≤ z → z ≠ 62 → z ≠ p → rd t.M z = rd s.M z := by
  dsimp only [saveQuotient,semXIR_seq]
  let u := semXIR I (.store 62 65) s
  let v := semXIR I (Samples.inc 62) u
  obtain ⟨he,hf,hu⟩ := store_sem I s hs (v := 65) (by decide) (by decide) hp hl hb hz
  have hn : 62 ≠ p := by unfold regs at hl; omega
  obtain ⟨hv,ha,hg⟩ := Samples.inc_sem I u hu (by decide) (by decide)
    ((hf 62 hn (by decide)).trans hp)
  obtain ⟨ht,hc,hk⟩ := Samples.inc_sem I v hv (by decide) (by decide) ha
  exact ⟨ht,congrArg wK ((hk p hn.symm).trans ((hg p hn.symm).trans he)),hc,
    fun z hz' h1 h2 => (hk z h1).trans ((hg z h1).trans (hf z h2 (by unfold cTmp; omega)))⟩

/-- For a denominator of degree e, quotient coefficient j goes into
the numerator slot of degree j+e. The highest degrees are consumed first. -/
def QuotientPrefix (M : Mem) (p n d e done : Nat) (Q : K[X]) : Prop :=
  ∀ j ≤ d, d-j < done → rdK M (p+2*(n-1-(j+e))) = Q.coeff j

theorem QuotientPrefix.more {M N : Mem} {p n d e done : Nat} {Q : K[X]}
    (h : QuotientPrefix M p n d e done Q) (hl : regs ≤ p) (hn : d+e < n) (hd : done ≤ d)
    (he : rdK N (p+2*(n-1-(d-done+e))) = Q.coeff (d-done))
    (hf : ∀ z, regs ≤ z → z ≠ p+2*(n-1-(d-done+e)) → rd N z = rd M z) :
    QuotientPrefix N p n d e (done+1) Q := by
  intro j hj hk
  by_cases eq : j = d-done
  · subst j; exact he
  · exact (congrArg wK (hf _ (by omega) (by omega))).trans (h j hj (by omega))

theorem QuotientPrefix.read {M : Mem} {p n d e : Nat} {Q : K[X]}
    (h : QuotientPrefix M p n d e (d+1) Q) (j : Nat) (hj : j ≤ d) :
    rdK M (p+2*(n-1-(j+e))) = Q.coeff j :=
  h j hj (by omega)

def quotientAddr (p n e j : Nat) := p+2*(n-1-(j+e))

/-- The only heap cells that may have changed are the consumed numerator slots. -/
def QuotientFrame (M N : Mem) (p n d e done : Nat) : Prop :=
  ∀ z, regs ≤ z → (∀ j ≤ d, d-j < done → z ≠ quotientAddr p n e j) → rd N z = rd M z

theorem QuotientFrame.more {M N T : Mem} {p n d e done : Nat}
    (h : QuotientFrame M N p n d e done) (hd : done ≤ d)
    (hf : ∀ z, regs ≤ z → z ≠ quotientAddr p n e (d-done) → rd T z = rd N z) :
    QuotientFrame M T p n d e (done+1) := by
  intro z hz hn
  exact (hf z hz (hn (d-done) (by omega) (by omega))).trans
    (h z hz (fun j hj hdone => hn j hj (by omega)))

theorem QuotientFrame.read_num {M N : Mem} {p n d e done : Nat} {u : Solver.Row K}
    (h : QuotientFrame M N p n d e done) (a : Stored M p n u)
    (hl : regs ≤ p) (hn : d+e < n) {j : Nat} (hj : j+e < n)
    (hnew : d < j ∨ done ≤ d-j) :
    rdK N (quotientAddr p n e j) = u.num.coeff (j+e) := by
  have he := a.2 (n-1-(j+e)) (by omega)
  rw [show n-1-(n-1-(j+e)) = j+e by omega] at he
  have hf := h (quotientAddr p n e j) (by unfold quotientAddr; omega)
    (fun k hk hm => by unfold quotientAddr; omega)
  exact (congrArg wK hf).trans (congrArg (fun z : E2 => z.re) he)

theorem QuotientFrame.read_den {M N : Mem} {p n d e done : Nat} {u : Solver.Row K}
    (h : QuotientFrame M N p n d e done) (a : Stored M p n u)
    (hl : regs ≤ p) {i : Nat} (hi : i < n) :
    rdK N (p+2*(n-1-i)+1) = u.den.coeff i := by
  have he := a.2 (n-1-i) (by omega)
  rw [show n-1-(n-1-i) = i by omega] at he
  have hf := h (p+2*(n-1-i)+1) (by omega)
    (fun k _ _ => by unfold quotientAddr; omega)
  exact (congrArg wK hf).trans (congrArg (fun z : E2 => z.im) he)

/-- During the first e iterations, a higher quotient slot may still hold
an original numerator coefficient. Its degree then forces it to be zero. -/
theorem QuotientFrame.read_prior {M N : Mem} {p n d e done : Nat}
    {u : Solver.Row K} {Q : K[X]} (h : QuotientFrame M N p n d e done)
    (a : Stored M p n u) (hu : u.num.natDegree ≤ d+e) (hq : Q.natDegree ≤ d)
    (hp : QuotientPrefix N p n d e done Q) (hl : regs ≤ p) (hn : d+2*e < n)
    {j i : Nat} (hj : j+done = d) (hi : i < e) :
    rdK N (quotientAddr p n e (j+e-i)) = Q.coeff (j+e-i) := by
  by_cases hk : j+e-i ≤ d
  · exact hp _ hk (by omega)
  · rw [h.read_num a hl (by omega) (by omega) (.inl (by omega)),
        coeff_eq_zero_of_natDegree_lt (show u.num.natDegree < j+e-i+e by omega),
        coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j+e-i by omega)]

theorem quotientAddr_step {p n d e done : Nat} (hn : d+e < n) (hd : done ≤ d) :
    quotientAddr p n e (d-done) = quotientAddr p n e d + 2*done := by
  unfold quotientAddr; omega

theorem saveQuotient_keep_inv (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord p) (hl : regs ≤ p) (hb : p < 2^64) (hz : p < s.M.size) :
    rdK (semXIR I saveQuotient s).M 61 = rdK s.M 61 := by
  obtain ⟨_,_,_,hf⟩ := saveQuotient_sem I s hs hp hl hb hz
  exact congrArg wK (hf 61 (by decide) (by decide) (by unfold regs at hl; omega))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

/-- Load the current numerator term into the division accumulator. -/
def loadNum : XIR := .load 65 62

/-- Scale the accumulator by the precomputed inverse leading coefficient. -/
def scaleNum : XIR := sIR [.mul 65 65 61]

theorem loadNum_static :
    WF loadNum ∧ NoLoopT loadNum ∧ hasOut loadNum = false ∧
    sizeIR loadNum = 1 ∧ (∀ t, cost loadNum t = 1) ∧
    ∀ z, 65 < z → ¬ Writes loadNum z := by
  simp [loadNum,WF,NoLoopT,hasOut,sizeIR,cost,Writes]
  intro z hz; omega

theorem scaleNum_ok : ∀ o ∈ [SOp.mul 65 65 61], o.Ok := by
  simp [SOp.Ok,regs]

theorem scaleNum_static :
    WF scaleNum ∧ NoLoopT scaleNum ∧ hasOut scaleNum = false ∧
    sizeIR scaleNum = 15 ∧ (∀ t, cost scaleNum t = 15) ∧
    ∀ z, 65 < z → ¬ Writes scaleNum z := by
  refine ⟨wf_sIR _ scaleNum_ok,noLoopT_sIR _,hasOut_sIR _,?_,?_,?_⟩
  · simp [scaleNum,sizeIR_sIR,sSize]
  · intro t; simp [scaleNum,cost_sIR,sCost]
  · intro z hz
    simp [scaleNum,writes_sIR_iff,SOp.Wr,SOp.dst,SOp.isMul]; omega

theorem loadNum_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord p) (hb : p < 2^64) :
    let t := semXIR I loadNum s
    Inv t.M ∧ rdK t.M 65 = rdK s.M p ∧ ∀ z, 12 ≤ z → z ≠ 65 → rd t.M z = rd s.M z := by
  obtain ⟨he,hf,hi⟩ := load_sem I s hs (d := 65) (by decide) (by decide) hp hb
  exact ⟨hi,congrArg wK he,fun z _ hz => hf z hz⟩

theorem scaleNum_sem (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I scaleNum s
    Inv t.M ∧ rdK t.M 65 = rdK s.M 65 * rdK s.M 61 ∧
    ∀ z, 12 ≤ z → z ≠ 65 → rd t.M z = rd s.M z := by
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I (rd s.M) _ s (rd s.M) hs scaleNum_ok
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [sLd,SOp.LdOk])
  refine ⟨hi,?_,?_⟩
  · rw [scaleNum,Lvm.X.rdK,hr 65 (by simp [Trk,regs])]
    simp [sRun,SOp.step,mulKW_spec,Lvm.X.rdK]
  · intro z hz hn
    by_cases h : z < regs
    · exact frame I scaleNum s scaleNum_static.1 hs z h (by
        simp [scaleNum,writes_sIR_iff,SOp.Wr,SOp.dst,SOp.isMul]; omega)
    · exact hf z (by omega)

theorem loadNum_counter : ¬ Writes loadNum 64 := by
  simp [loadNum,Writes]

theorem scaleNum_counter : ¬ Writes scaleNum 64 := by
  simp [scaleNum,writes_sIR_iff,SOp.Wr,SOp.dst,SOp.isMul]

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Multiply denominator coefficient i by the earlier quotient coefficient
at offset e - i from the current numerator and accumulate in register 65. -/
def productOps (p n e i : Nat) : List SOp := [
  .cst 66 (toWord (p+2*(n-1-i)+1)), .ld 66 66,
  .cst 67 (toWord (2*(e-i))), .op .sub 67 62 67, .ld 67 67,
  .mul 68 66 67, .op .xor 65 65 68]

def productTerm (p n e i : Nat) : XIR := sIR (productOps p n e i)

theorem productOps_ok (p n e i : Nat) : ∀ o ∈ productOps p n e i, o.Ok := by
  simp [productOps,SOp.Ok,Trk,regs]

theorem productTerm_frame (p n e i z : Nat) (hl : 12 ≤ z) (hh : z < 65 ∨ 68 < z) :
    ¬ Writes (productTerm p n e i) z := by
  simp [productTerm,writes_sIR_iff,productOps,SOp.Wr,SOp.dst,SOp.isMul]; omega

theorem productTerm_counter (p n e i : Nat) : ¬ Writes (productTerm p n e i) 64 :=
  productTerm_frame p n e i 64 (by decide) (.inl (by decide))

theorem productTerm_static (p n e i : Nat) :
    WF (productTerm p n e i) ∧ NoLoopT (productTerm p n e i) ∧
    hasOut (productTerm p n e i) = false ∧ sizeIR (productTerm p n e i) = 27 ∧
    (∀ t, cost (productTerm p n e i) t = 27) ∧
    ∀ z, 68 < z → ¬ Writes (productTerm p n e i) z := by
  refine ⟨wf_sIR _ (productOps_ok p n e i),noLoopT_sIR _,hasOut_sIR _,?_,?_,
    fun z hz => productTerm_frame p n e i z (by omega) (.inr hz)⟩
  · simp [productTerm,sizeIR_sIR,productOps,sSize]
  · intro t; simp [productTerm,cost_sIR,productOps,sCost]

theorem productTerm_sem (p n e i : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hl : regs ≤ p) (hb : p+2*n < 2^64) (hj : j+2*e < n) (hi : i < e)
    (hp : rd s.M 62 = toWord (p+2*(n-1-(j+e)))) :
    let t := semXIR I (productTerm p n e i) s
    Inv t.M ∧ rdK t.M 65 = rdK s.M 65 +
      rdK s.M (p+2*(n-1-i)+1) * rdK s.M (p+2*(n-1-(j+e-i+e))) ∧
    ∀ z, 12 ≤ z → (z < 65 ∨ 68 < z) → rd t.M z = rd s.M z := by
  have addr : XOp.sub.eval (toWord (p+2*(n-1-(j+e)))) (toWord (2*(e-i))) =
      toWord (p+2*(n-1-(j+e-i+e))) := by
    rw [sub_toWord (by omega) (by omega)]
    congr 1; omega
  have hd := toNat_toWord (by omega : p+2*(n-1-i)+1 < 2^64)
  have hq := toNat_toWord (by omega : p+2*(n-1-(j+e-i+e)) < 2^64)
  have load : sLd (rd s.M) (productOps p n e i) (rd s.M) := by
    simp [productOps,sLd,SOp.LdOk,SOp.step,hp,addr,hd,hq]; omega
  obtain ⟨hr,hf,ht,_⟩ := sIR_sem I _ _ s _ hs (productOps_ok p n e i)
    (fun _ _ => rfl) (fun _ _ => rfl) load
  refine ⟨ht,?_,?_⟩
  · unfold productTerm Lvm.X.rdK
    rw [hr 65 (by simp [Trk,regs])]
    simp [productOps,sRun,SOp.step,hp,addr,hd,hq,eval_xor,wK_xor,mulKW_spec]
  · intro z hz h
    by_cases hreg : z < regs
    · exact frame I _ s (productTerm_static p n e i).1 hs z hreg (productTerm_frame p n e i z hz h)
    · exact hf z (by omega)

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def accumulate (p n e : Nat) : Nat → XIR
  | 0 => loadNum
  | i+1 => .seq (accumulate p n e i) (productTerm p n e i)

def quotientBody (p n e : Nat) : XIR :=
  .seq (accumulate p n e e) (.seq scaleNum saveQuotient)

theorem accumulate_static (p n e i : Nat) :
    WF (accumulate p n e i) ∧ NoLoopT (accumulate p n e i) ∧ hasOut (accumulate p n e i) = false ∧
    sizeIR (accumulate p n e i) = 1+28*i ∧ (∀ t, cost (accumulate p n e i) t = 1+28*i) ∧
    ∀ z, z = 64 ∨ 68 < z → ¬ Writes (accumulate p n e i) z := by
  induction i with
  | zero =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := loadNum_static
    exact ⟨hw,hl,ho,hz,hc,fun z he => by rcases he with rfl|h; exact loadNum_counter; exact hf z (by omega)⟩
  | succ i ih =>
    obtain ⟨aw,al,ao,az,ac,af⟩ := ih
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := productTerm_static p n e i
    refine ⟨⟨aw,hw⟩,⟨al,hl⟩,?_,?_,?_,?_⟩
    · simp [accumulate,hasOut,ao,ho]
    · rw [accumulate,sizeIR,az,hz]; omega
    · intro t; rw [accumulate,cost,ac,hc]; omega
    · intro z he
      exact not_or.mpr ⟨af z he,productTerm_frame p n e i z (by omega) (by omega)⟩

theorem quotientBody_static (p n e : Nat) :
    WF (quotientBody p n e) ∧ NoLoopT (quotientBody p n e) ∧ hasOut (quotientBody p n e) = false ∧
    sizeIR (quotientBody p n e) = 27+28*e ∧ (∀ t, cost (quotientBody p n e) t = 26+28*e) ∧
    ∀ z, z = 64 ∨ 68 < z → ¬ Writes (quotientBody p n e) z := by
  obtain ⟨aw,al,ao,az,ac,af⟩ := accumulate_static p n e e
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := scaleNum_static
  obtain ⟨sw,sl,so,sz,sc,sf⟩ := saveQuotient_static
  refine ⟨⟨aw,hw,sw⟩,⟨al,hl,sl⟩,?_,?_,?_,?_⟩
  · simp [quotientBody,hasOut,ao,ho,so]
  · rw [quotientBody,sizeIR,sizeIR,az,hz,sz]; omega
  · intro t; rw [quotientBody,cost,cost,ac,hc,sc]; omega
  · intro z he
    refine not_or.mpr ⟨af z he,not_or.mpr ⟨?_,sf z (by omega)⟩⟩
    rcases he with rfl|h
    · exact scaleNum_counter
    · exact hf z (by omega)

theorem accumulate_sem (p n e j : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (hj : j+2*e < n)
    (hp : rd s.M 62 = toWord (quotientAddr p n e j)) (i : Nat) (hi : i ≤ e) :
    let t := semXIR I (accumulate p n e i) s
    Inv t.M ∧ rdK t.M 65 = rdK s.M (quotientAddr p n e j) +
      ∑ k ∈ Finset.range i, rdK s.M (denAt p n k) * rdK s.M (quotientAddr p n e (j+e-k)) ∧
    ∀ z, 12 ≤ z → (z < 65 ∨ 68 < z) → rd t.M z = rd s.M z := by
  induction i with
  | zero =>
    obtain ⟨ha,he,hf⟩ := loadNum_sem I s hs hp (by unfold quotientAddr; omega)
    simp only [accumulate,Finset.range_zero,Finset.sum_empty,add_zero]
    exact ⟨ha,he,fun z hz h => hf z hz (by omega)⟩
  | succ i ih =>
    let u := semXIR I (accumulate p n e i) s
    obtain ⟨ha,he,hf⟩ := ih (by omega)
    obtain ⟨ht,hg,hk⟩ := productTerm_sem p n e i I u ha hl hb hj hi
      ((hf 62 (by decide) (by decide)).trans hp)
    dsimp only [accumulate,semXIR_seq]
    refine ⟨ht,hg.trans ?_,fun z hz h => (hk z hz h).trans (hf z hz h)⟩
    have keep (z : Nat) (hz : p ≤ z) : rdK u.M z = rdK s.M z := by
      unfold regs at hl; exact congrArg wK (hf z (by omega) (by omega))
    change rdK u.M 65 = _ at he
    rw [he,keep _ (by omega),keep _ (by omega),Finset.sum_range_succ,add_assoc]
    rfl

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def divideLoop (p n d e : Nat) (body : XIR) : XIR :=
  .seq (divideSetup p n d e) (.loopK 64 63 (toWord (d+1)) body)

theorem divideLoop_static (p n d e : Nat) (body : XIR) {B C : Nat}
    (hd : d+1 < 2^64) (hw : WF body) (hl : NoLoopT body) (ho : hasOut body = false)
    (hz : sizeIR body ≤ B) (hc : ∀ t, cost body t ≤ C)
    (h64 : ¬ Writes body 64) (hf : ∀ z, 68 < z → ¬ Writes body z) :
    WF (divideLoop p n d e body) ∧ NoLoopT (divideLoop p n d e body) ∧
    hasOut (divideLoop p n d e body) = false ∧ sizeIR (divideLoop p n d e body) ≤ 1049+B ∧
    (∀ t, cost (divideLoop p n d e body) t ≤ 1046+(d+1)*(C+3)) ∧
    ∀ z, 68 < z → ¬ Writes (divideLoop p n d e body) z := by
  obtain ⟨aw,al,ao,az,ac,af⟩ := divideSetup_static p n d e
  refine ⟨⟨aw,?_⟩,⟨al,hl⟩,?_,?_,?_,?_⟩
  · simp [WF,hw,h64,cTmp,regs]
  · simp [divideLoop,hasOut,ao,ho]
  · simp [divideLoop,sizeIR,az]; omega
  · intro t
    have := Nat.mul_le_mul_left (d+1) (Nat.add_le_add_right (hc t) 3)
    simp [divideLoop,cost,ac,toNat_toWord hd]; omega
  · intro z hz'
    exact not_or.mpr ⟨af z (by omega),by simp [Writes,cTmp,hf z hz']; omega⟩

structure Dividing (M : Mem) (p n d e : Nat) (u : Solver.Row K) (Q : K[X])
    (done : Nat) (v : St) : Prop where
  inv : Inv v.M
  size : v.M.size = M.size
  inverse : rdK v.M 61 = (u.den.coeff e)⁻¹
  cursor : rd v.M 62 = toWord (quotientAddr p n e d + 2*done)
  «prefix» : QuotientPrefix v.M p n d e done Q
  frame : QuotientFrame M v.M p n d e done
  keep : ∀ z, 68 < z → z < regs → rd v.M z = rd M z

variable {M : Mem} {p n d e done : Nat} {u : Solver.Row K} {Q : K[X]} {v : St}

theorem Dividing.save (h : Dividing M p n d e u Q done v) (I : Array Word) (t : St)
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (hz : p+2*n ≤ M.size)
    (hn : d+2*e < n) (hd : done < d+1) (ht : Inv t.M) (htSize : t.M.size = v.M.size)
    (hv : rdK t.M 65 = Q.coeff (d-done))
    (hf : ∀ z, z = 61 ∨ z = 62 ∨ 68 < z → rd t.M z = rd v.M z) :
    Dividing M p n d e u Q (done+1) (semXIR I saveQuotient t) := by
  let addr := quotientAddr p n e (d-done)
  have he : addr = quotientAddr p n e d + 2*done :=
    quotientAddr_step (by omega) (by omega)
  have hc : rd t.M 62 = toWord addr := by rw [hf 62 (by decide),h.cursor,he]
  have ha : regs ≤ addr := by unfold addr quotientAddr; omega
  have ha' : addr < p+2*n := by unfold addr quotientAddr; omega
  have size := htSize.trans h.size
  obtain ⟨hi,hq,hc',hg⟩ := saveQuotient_sem I t ht hc ha (by omega) (by omega)
  have heap (z : Nat) (hz' : regs ≤ z) (ne : z ≠ addr) :
      rd (semXIR I saveQuotient t).M z = rd v.M z := by
    unfold regs at hz'
    exact (hg z (by omega) (by omega) ne).trans (hf z (.inr (.inr (by omega))))
  refine ⟨hi,(size_sem I saveQuotient t).trans size,?_,?_,
    h.prefix.more hl (by omega) (by omega) (hq.trans hv) heap,h.frame.more (by omega) heap,?_⟩
  · have eq := (hg 61 (by decide) (by decide) (by unfold regs at ha; omega)).trans (hf 61 (by decide))
    exact (congrArg wK eq).trans h.inverse
  · rw [hc',he,show 2*(done+1) = 2*done+2 by omega,Nat.add_assoc]
  · intro z h1 h2
    exact (hg z (by omega) (by omega) (by omega)).trans
      ((hf z (.inr (.inr h1))).trans (h.keep z h1 h2))

theorem Dividing.dec (h : Dividing M p n d e u Q done v) (hl : regs ≤ p) :
    Dividing M p n d e u Q done (decS 64 v) := by
  refine ⟨inv_decS h.inv (by decide),(size_decS ..).trans h.size,?_,?_,?_,?_,?_⟩
  · exact (congrArg wK (rd_decS (by decide : 64 ≠ 61) v)).trans h.inverse
  · exact (rd_decS (by decide) v).trans h.cursor
  · intro j hj hk
    unfold regs at hl
    exact (congrArg wK (rd_decS (by omega) v)).trans (h.prefix j hj hk)
  · intro z hz he
    exact (rd_decS (by unfold regs at hz; omega) v).trans (h.frame z hz he)
  · intro z hz hz'
    exact (rd_decS (by omega) v).trans (h.keep z hz hz')

theorem divide_entry (M : Mem) (p n d e : Nat) (u : Solver.Row K) (Q : K[X])
    (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (hi : rdK t.M 61 = (u.den.coeff e)⁻¹)
    (hc : rd t.M 62 = toWord (p+2*(n-1-(d+e))))
    (hf : ∀ z, 63 < z → rd t.M z = rd M z) :
    Dividing M p n d e u Q 0 ⟨entryK 64 63 (toWord (d+1)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ _ hj => False.elim (by omega),?_,?_⟩
  · simp only [size_entryK,hz]
  · unfold Lvm.X.rdK
    rw [entryK_frame _ (by decide) (by decide)]
    exact hi
  · rw [entryK_frame _ (by decide) (by decide)]
    exact hc
  · intro z hz' _
    unfold regs at hz'
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z (by omega)
  · intro z hz' _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z (by omega)

theorem divideLoop_sem (p n d e : Nat) (body : XIR) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (_hz : p+2*n ≤ s.M.size) (hn : d+2*e < n)
    {u : Solver.Row K} {Q : K[X]} (_stored : Stored s.M p n u) (_product : u.num = u.den * Q)
    (_nonzero : u.den ≠ 0) (degree : u.den.natDegree = e) (_degreeQ : Q.natDegree ≤ d)
    (lead : rdK s.M 60 = u.den.leadingCoeff)
    (step : ∀ (done : Nat) (v : St), done < d+1 → Dividing s.M p n d e u Q done v →
      Dividing s.M p n d e u Q (done+1) (semXIR I body v)) :
    let t := semXIR I (divideLoop p n d e body) s
    Inv t.M ∧ QuotientPrefix t.M p n d e (d+1) Q ∧ QuotientFrame s.M t.M p n d e (d+1) ∧
    (∀ z, 68 < z → z < regs → rd t.M z = rd s.M z) ∧
    rd t.M 62 = toWord (quotientAddr p n e d + 2*(d+1)) := by
  let t := semXIR I (divideSetup p n d e) s
  obtain ⟨ht,hi,hc,hk,hf⟩ := divideSetup_sem p n d e I s hs
  rw [lead,leadingCoeff,degree] at hi
  have h0 := divide_entry s.M p n d e u Q t ht (size_sem I (divideSetup p n d e) s) hi hc hf
  have hd : d+1 < 2^64 := by omega
  have h := loopK_run I (c := 64) (n := 63) body (Dividing s.M p n d e u Q)
    t ht (by decide) (by decide) (by decide) hk hd h0
    (fun j v hj hv => (step j v hj hv).dec hl)
  exact ⟨h.inv,h.prefix,h.frame,h.keep,h.cursor⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (rounds)
open Samples (degree)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

theorem quotient_step (I : Array Word) {M : Mem} {p n d e : Nat} {u : Solver.Row K} {Q : K[X]}
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (hz : p+2*n ≤ M.size) (hn : d+2*e < n)
    (stored : Stored M p n u) (product : u.num = u.den * Q) (nonzero : u.den ≠ 0)
    (degreeE : u.den.natDegree = e) (degreeQ : Q.natDegree ≤ d)
    (done : Nat) (v : St) (hd : done < d+1) (h : Dividing M p n d e u Q done v) :
    Dividing M p n d e u Q (done+1) (semXIR I (quotientBody p n e) v) := by
  let j := d-done
  have hj : j+done = d := by unfold j; omega
  have hp : rd v.M 62 = toWord (quotientAddr p n e j) := by
    rw [quotientAddr_step (by omega) (by omega)]; exact h.cursor
  let a := semXIR I (accumulate p n e e) v
  obtain ⟨ha,he,hf⟩ := accumulate_sem p n e j I v h.inv hl hb (by omega) hp e le_rfl
  obtain ⟨ht,hg,hk⟩ := scaleNum_sem I a ha
  have small : u.num.natDegree ≤ d+e := by
    rw [product]; exact natDegree_mul_le.trans (by omega)
  have terms : (∑ i ∈ Finset.range e, rdK v.M (denAt p n i) *
      rdK v.M (quotientAddr p n e (j+e-i))) =
      ∑ i ∈ Finset.range e, u.den.coeff i * Q.coeff (j+e-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact congrArg₂ (· * ·) (h.frame.read_den stored hl (i := i) (by omega))
      (h.frame.read_prior stored small degreeQ h.prefix hl hn hj hi')
  have num := h.frame.read_num stored hl (by omega) (j := j) (by omega) (.inr (by omega))
  have inv : rdK a.M 61 = (u.den.coeff e)⁻¹ :=
    (congrArg wK (hf 61 (by decide) (by decide))).trans h.inverse
  change rdK a.M 65 = _ at he
  rw [num,terms] at he
  rw [quotientBody,semXIR_seq,semXIR_seq]
  refine h.save I (semXIR I scaleNum a) hl hb hz hn hd ht ?_ (hg.trans ?_) ?_
  · unfold a; rw [size_sem,size_sem]
  · change _ = Q.coeff j
    rw [he,inv,quotient_coeff product nonzero degreeE j,CharTwo.sub_eq_add]
  · intro z hz'
    exact (hk z (by omega) (by omega)).trans (hf z (by omega) (by omega))

def divide (p n d e : Nat) := divideLoop p n d e (quotientBody p n e)

theorem divide_static (p n d e : Nat) (hd : d+1 < 2^64) :
    Limits (divide p n d e) (1076+28*e) (1046+(d+1)*(29+28*e)) := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := quotientBody_static p n e
  obtain ⟨aw,al,ao,az,ac,af⟩ := divideLoop_static p n d e _ hd hw hl ho hz.le
    (fun t => (hc t).le) (hf 64 (.inl rfl)) (fun z h => hf z (.inr h))
  refine ⟨aw,al,ao,az.trans (by omega),fun t => (ac t).trans ?_,fun z h => af z (by omega)⟩
  rw [show 26+28*e+3 = 29+28*e by omega]

def divisionBranch (l : Fin 3) (side : Bool) (e : Nat) : XIR :=
  divide (bank side) (capacity l) (degree l) e
def quotient (l : Fin 3) := chooseDen l (divisionBranch l)
def quotientSize (l : Fin 3) := 3+2*((rounds l+1)*(1076+28*rounds l+5))
def quotientSteps (l : Fin 3) := 3+(1046+(degree l+1)*(29+28*rounds l))+5*(rounds l+1)

theorem quotient_static (l : Fin 3) : Limits (quotient l) (quotientSize l) (quotientSteps l) := by
  apply chooseDen_static
  intro side e he
  have hd : degree l + 1 < 2^64 := by fin_cases l <;> decide
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := divide_static (bank side) (capacity l) (degree l) e hd
  exact ⟨hw,hl,ho,hz.trans (by omega),fun t => (hc t).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _),hf⟩

/-- The cursor is one stride past the constant coefficient. The values
themselves remain in descending order in the chosen numerator column. -/
def Result (l : Fin 3) (M : Mem) (Q : K[X]) : Prop :=
  ∃ base : Nat, regs ≤ base ∧ base+2*(degree l+1) < 2^33+2^26 ∧
    rd M 62 = toWord (base+2*(degree l+1)) ∧
    ∀ j ≤ degree l, rdK M (base+2*(degree l-j)) = Q.coeff j

theorem quotient_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (r : Solver.Pair K) (h : Banks l s.M r) (hw : Weights s.M r)
    (bm : r.1.w < 2^64) (bn : r.2.w < 2^64) (Q : K[X])
    (hn : (Solver.pick r).den ≠ 0) (hd : (Solver.pick r).den.natDegree ≤ rounds l)
    (hq : Q.natDegree ≤ degree l) (prod : (Solver.pick r).num = (Solver.pick r).den * Q) :
    let t := semXIR I (quotient l) s
    Inv t.M ∧ Result l t.M Q ∧
    ∀ z, 194 < z → Outside (span l) z → rd t.M z = rd s.M z := by
  let u := Solver.pick r
  let e := u.den.natDegree
  obtain ⟨side,v,hi,lead,st,hf,eq⟩ := chooseDen_sem l I s hs r h hw bm bn hd hn (divisionBranch l)
  have size : v.M.size = s.M.size := by
    have := congrArg (fun t : St => t.M.size) eq
    simpa only [size_sem] using this.symm
  have bound : regs ≤ bank side ∧ bank side+2*capacity l < XB.mem6B := by
    fin_cases l <;> cases side <;> decide
  have hi64 : XB.mem6B < 2^64 := by decide
  have hl := bound.1
  have hb : bank side+2*capacity l < 2^64 := by omega
  have hz' : bank side+2*capacity l ≤ v.M.size := by omega
  have small : degree l+2*e < capacity l := by
    change e ≤ rounds l at hd
    rw [capacity,Samples.count_eq]; omega
  let p := bank side
  let n := capacity l
  let d := degree l
  obtain ⟨ht,pref,frame',keep,ptr⟩ := divideLoop_sem p n d e (quotientBody p n e) I v hi
    hl hb hz' small st prod hn rfl hq lead (quotient_step I hl hb hz' small st prod hn rfl hq)
  dsimp only
  rw [quotient,eq]
  refine ⟨ht,⟨quotientAddr p n e d,?_,?_,ptr,?_⟩,?_⟩
  · unfold quotientAddr p; omega
  · have limit : bank side+2*capacity l < 2^33+2^26 := by fin_cases l <;> cases side <;> decide
    unfold quotientAddr p n d; omega
  · intro j hj
    have addr : quotientAddr p n e d+2*(degree l-j) = p+2*(n-1-(j+e)) := by
      unfold quotientAddr p n d; omega
    rw [addr]; exact pref.read j hj
  · intro z hz'' ho
    refine Eq.trans ?_ (hf z hz'')
    by_cases hr : z < regs
    · exact keep z (by omega) hr
    · apply frame' z (by omega)
      intro j hj _
      unfold quotientAddr p n
      unfold Outside span at ho
      cases side <;> omega

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (degree sample domain project received extDomain laneIndex source_index width)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {l : Fin 3} {L : Log} {f : Wire.Front} {M : Mem}
  {x : Samples.Position l → Word} {ys : List (Samples.Position l)}

noncomputable def target (l : Fin 3) (P : Fin (2^rounds l) → Polynomial E2)
    (k : Nat) (hk : k < width l) : K[X] :=
  Solver.component (project l k) (P ⟨laneIndex l k,(source_index l k hk).1⟩)

theorem solve_quotient (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (h : Samples.Batch L f s.M x ys)
    (P : Fin (2^rounds l) → Polynomial E2) (ht : DegLE (degree l) P)
    (miss : ((List.finRange ys.length).toFinset \ agree (extDomain h) P (received L f ys)).card ≤ rounds l)
    (k : Nat) (hk : k < width l) :
    let t := semXIR I (quotient l) (semXIR I (solveRows l k) s)
    Inv t.M ∧ Result l t.M (target l P k hk) ∧
    ∀ z, 196 < z → Outside (span l) z → rd t.M z = rd s.M z := by
  let a := semXIR I (solveRows l k) s
  let q := fun i : Fin ys.length => sample l s.M k i.val
  let r := Solver.run (domain h) q (degree l) (List.finRange ys.length)
  obtain ⟨ha,hb,hw,hf⟩ := solve_sem I s hs hz h k hk
  obtain ⟨hn,hd,hq,prod⟩ := input_product h P ht miss k hk
  have bounds := after_bounds l (domain h) q ys.length h.1.le
  dsimp only [afterRows] at bounds
  rw [List.take_of_length_le (by rw [List.length_finRange])] at bounds
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hi,he,hg⟩ := quotient_sem l I a ha size r hb hw bounds.1 bounds.2.1
    (target l P k hk) hn hd hq prod
  exact ⟨hi,he,fun z hl ho => (hg z (by omega) ho).trans (hf z hl ho)⟩

theorem batch_again (h : Samples.Batch L f M x ys) {N : Mem}
    (keep : ∀ z, regs ≤ z → z < bank false → rd N z = rd M z) :
    Samples.Batch L f N x ys := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  have bound := Rows.quota_bound l
  have hl : regs ≤ Rows.countAddr := by decide
  have hm : Rows.positions+65554 ≤ bank false := by decide
  refine ⟨ha,hb,⟨(keep _ hl (by decide)).trans hc.1,?_⟩,?_,he⟩
  · intro j hj
    have := hc.2 j hj
    have hp : regs ≤ Rows.coords ∧ Rows.coords ≤ Rows.positions := by decide
    have hj' : j < 65554 := (hj.trans_eq ha).trans_le bound
    have right := (Nat.add_lt_add_left hj' Rows.positions).trans_le hm
    rw [keep (Rows.coords+j) (hp.1.trans (Nat.le_add_right _ _))
        ((Nat.add_le_add_right hp.2 j).trans_lt right),
      keep (Rows.positions+j) ((hp.1.trans hp.2).trans (Nat.le_add_right _ _)) right]
    exact this
  · intro j hj hj' k hk
    have low := (Samples.limits l).2.1
    have high := (layout l).2.1
    have step := Samples.start_mono l (Nat.succ_le_of_lt hj')
    rw [Samples.start_step] at step
    unfold Samples.stop at high
    have hl' : regs ≤ Samples.start l j := low.trans (Nat.le_add_right _ _)
    rw [keep (Samples.start l j+k) (hl'.trans (Nat.le_add_right _ _))
      ((Nat.add_lt_add_left hk _).trans_le (step.trans high))]
    exact hd j hj hj' k hk

theorem domain_again (h : Samples.Batch L f M x ys) {N : Mem} (g : Samples.Batch L f N x ys) :
    extDomain h = extDomain g := by
  apply Function.Embedding.ext
  intro i
  have eq := (Samples.coord_at h i).trans (Samples.coord_at g i).symm
  exact congrArg (algebraMap K E2) (congrArg wK eq)

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- The outer component loop supplies the column in register 197. -/
def beginDynamic (l : Fin 3) : XIR := .blk [
  .const 190 (toWord Rows.coords),.const 191 (toWord Samples.base),
  .op .add 191 191 197,.const 195 (toWord (Rows.quota l))]

def solveDynamic (l : Fin 3) : XIR :=
  .seq (seedBanks l) (.seq (beginDynamic l)
    (.loopK 196 195 (toWord (Rows.quota l)) (transition l)))

theorem beginDynamic_eq (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {k : Nat} (hk : rd s.M 197 = toWord k) :
    semXIR I (beginDynamic l) s = semXIR I (beginSamples l k) s := by
  have he : rd (semXIR I (beginDynamic l) s).M = rd (semXIR I (beginSamples l k) s).M := by
    rw [beginDynamic,beginSamples,kc_blk_rd (by simp [Prim.dst]) I s hs.1,
      kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    funext j
    simp [kcEval,kcStep,upd,hk,add_toWord]
    split_ifs <;> rfl
  have hm : (semXIR I (beginDynamic l) s).M = (semXIR I (beginSamples l k) s).M := by
    apply Array.ext (by rw [size_sem,size_sem])
    intro j h1 h2
    simpa only [Lvm.X.rd,Array.getD_eq_getD_getElem?,getElem?_pos,h1,h2,
      Option.getD_some] using congrFun he j
  exact congrArg (fun M => (⟨M,s.o⟩ : St)) hm

theorem solveDynamic_eq (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {k : Nat} (hk : rd s.M 197 = toWord k) :
    semXIR I (solveDynamic l) s = semXIR I (solveRows l k) s := by
  obtain ⟨hw,_,_,_,_,hf⟩ := seed_static l
  have ht := inv_sem I hw hs
  have he := (frame I _ s hw hs 197 (by decide) (hf 197 (by decide))).trans hk
  simp only [solveDynamic,solveRows,interpolate,semXIR_seq,beginDynamic_eq l I _ ht he]

theorem solveDynamic_static (l : Fin 3) :
    WF (solveDynamic l) ∧ NoLoopT (solveDynamic l) ∧ hasOut (solveDynamic l) = false ∧
    sizeIR (solveDynamic l) ≤ 790 ∧ (∀ t, cost (solveDynamic l) t ≤ levelSteps l+2) ∧
    ∀ z, 196 < z → ¬ Writes (solveDynamic l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := seed_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := transition_static l
  have hb : Rows.quota l < 2^64 := by have := Rows.quota_bound l; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [solveDynamic,beginDynamic,WF,Prim.dst,hw,aw,af 196 (by decide),cTmp,regs]
  · simp [solveDynamic,beginDynamic,NoLoopT,hl,al]
  · simp [solveDynamic,beginDynamic,hasOut,ho,ao]
  · simp [solveDynamic,beginDynamic,sizeIR,blkSteps,hz]; omega
  · intro t
    have := Nat.mul_le_mul_left (Rows.quota l)
      (show cost (transition l) t+3 ≤ 112+244*capacity l by have := ac t; omega)
    simp [solveDynamic,beginDynamic,cost,blkSteps,toNat_toWord hb,hc,levelSteps]; omega
  · intro z hz'
    simp [solveDynamic,beginDynamic,Writes,Prim.dst,hf z (by omega),af z (by omega),cTmp]; omega

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Move backwards by one interleaved numerator and denominator pair. -/
def retreat : XIR := .blk [.op .sub 62 62 cOne,.op .sub 62 62 cOne]
def copyCell : XIR :=
  .seq retreat (.seq (.load 65 62) (.seq (.store 198 65) (Samples.inc 198)))

theorem copyCell_static :
    WF copyCell ∧ NoLoopT copyCell ∧ hasOut copyCell = false ∧
    sizeIR copyCell = 13 ∧ (∀ t, cost copyCell t = 12) ∧
    ∀ z, z = 197 ∨ (65 < z ∧ z ≠ 198) → ¬ Writes copyCell z := by
  simp [copyCell,retreat,Samples.inc,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem retreat_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord (p+2)) (hb : p+2 < 2^64) :
    let t := semXIR I retreat s
    Inv t.M ∧ rd t.M 62 = toWord p ∧ ∀ z, z ≠ 62 → rd t.M z = rd s.M z := by
  have hone : rd s.M cOne = 1 := hs.2 0 (by decide)
  have he : XOp.sub.eval (toWord (p+2)) (1#64) = toWord (p+1) := toWord_sub_one (p+1) hb
  have hf : XOp.sub.eval (toWord (p+1)) (1#64) = toWord p := toWord_sub_one p (by omega)
  refine ⟨inv_sem I (by simp [retreat,WF,Prim.dst]) hs,?_⟩
  rw [retreat,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,hp,hone,show cOne ≠ 62 by decide,he,hf]
  · intro z hz; simp [kcEval,kcStep,upd,hz]

theorem copyCell_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 62 = toWord (p+2)) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ p) (hm : p+2 < q) (hb : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I copyCell s
    Inv t.M ∧ rd t.M 62 = toWord p ∧ rd t.M 198 = toWord (q+1) ∧
    rdK t.M q = rdK s.M p ∧
    ∀ z, 65 < z → z ≠ 198 → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I retreat s
  let b := semXIR I (.load 65 62) a
  let c := semXIR I (.store 198 65) b
  obtain ⟨ia,ea,fa⟩ := retreat_sem I s hs hp (by omega)
  obtain ⟨eb,fb,ib⟩ := load_sem I a ia (d := 65) (by decide) (by decide) ea (by omega)
  have size : q < b.M.size := by unfold b a; rw [size_sem,size_sem]; exact hz
  have ptr : rd b.M 198 = toWord q :=
    (fb 198 (by decide)).trans ((fa 198 (by decide)).trans hq)
  obtain ⟨ec,fc,ic⟩ := store_sem I b ib (v := 65) (by decide) (by decide) ptr (by omega) hb size
  unfold regs at hl
  have ptr' : rd c.M 198 = toWord q := (fc 198 (by omega) (by decide)).trans ptr
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I c ic (by decide) (by decide) ptr'
  dsimp only [copyCell,semXIR_seq]
  refine ⟨it,?_,et,?_,?_⟩
  · exact (ft 62 (by decide)).trans ((fc 62 (by omega) (by decide)).trans
      ((fb 62 (by decide)).trans ea))
  · exact congrArg wK ((ft q (by omega)).trans (ec.trans (eb.trans (fa p (by omega)))))
  · intro z h1 h2 h3
    exact (ft z h2).trans ((fc z h3 (by unfold cTmp; omega)).trans
      ((fb z (by omega)).trans (fa z (by omega))))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Samples (degree)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- After division, register 62 points just past the quotient. Reading
the numerator slots backwards yields coefficients in ascending order. -/
def startCopy (l : Fin 3) : XIR := .blk [.const 199 (toWord (degree l+1))]

structure Copying (l : Fin 3) (M : Mem) (base q : Nat) (Q : K[X]) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  src : rd s.M 62 = toWord (base+2*(degree l+1-j))
  dst : rd s.M 198 = toWord (q+j)
  output : ∀ i < j, rdK s.M (q+i) = Q.coeff i
  keep : ∀ z, 65 < z → z ≠ 198 → z ≠ 199 → z ≠ 200 →
    (z < q ∨ q+j ≤ z) → rd s.M z = rd M z

theorem copy_start (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {base q : Nat} (Q : K[X]) (hp : rd s.M 62 = toWord (base+2*(degree l+1)))
    (hq : rd s.M 198 = toWord q) :
    let t := semXIR I (startCopy l) s
    Inv t.M ∧ rd t.M 199 = toWord (degree l+1) ∧
    Copying l s.M base q Q 0 ⟨entryK 200 199 (toWord (degree l+1)) t.M,t.o⟩ := by
  let t := semXIR I (startCopy l) s
  have ht : Inv t.M := inv_sem I (by simp [startCopy,WF,Prim.dst]) hs
  have he : rd t.M 199 = toWord (degree l+1) ∧ ∀ z, z ≠ 199 → rd t.M z = rd s.M z := by
    unfold t startCopy
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [hz]
  refine ⟨ht,he.1,inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,size_sem]
  · rw [entryK_frame _ (by decide) (by decide)]
    exact (he.2 62 (by decide)).trans hp
  · rw [entryK_frame _ (by decide) (by decide)]
    exact (he.2 198 (by decide)).trans hq
  · intro z hz _ h1 h2 _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2 z h1

def copyResult (l : Fin 3) : XIR :=
  .seq (startCopy l) (.loopK 200 199 (toWord (degree l+1)) copyCell)

theorem copyResult_static (l : Fin 3) :
    WF (copyResult l) ∧ NoLoopT (copyResult l) ∧ hasOut (copyResult l) = false ∧
    sizeIR (copyResult l) = 26 ∧ (∀ t, cost (copyResult l) t = 10+15*(degree l+1)) ∧
    ∀ z, z = 197 ∨ 200 < z → ¬ Writes (copyResult l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := copyCell_static
  have hb : degree l + 1 < 2^64 := by fin_cases l <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [copyResult,startCopy,WF,Prim.dst,hw,hf 200 (by decide),cTmp,regs]
  · simp [copyResult,startCopy,NoLoopT,hl]
  · simp [copyResult,startCopy,hasOut,ho]
  · simp [copyResult,startCopy,sizeIR,blkSteps,hz]
  · intro t; simp [copyResult,startCopy,cost,blkSteps,hc,toNat_toWord hb]; omega
  · intro z hz'
    simp [copyResult,startCopy,Writes,Prim.dst,cTmp,hf z (by omega)]; omega

theorem copy_step (l : Fin 3) (I : Array Word) (M : Mem) {base q : Nat} {Q : K[X]}
    (ha : regs ≤ base) (ha' : base+2*(degree l+1) < 2^33+2^26)
    (read : ∀ j ≤ degree l, rdK M (base+2*(degree l-j)) = Q.coeff j)
    (hl : 2^33+2^26 ≤ q) (hb : q+degree l+1 < 2^64) (hz : q+degree l+1 ≤ M.size)
    (j : Nat) (s : St) (hj : j < degree l+1) (h : Copying l M base q Q j s) :
    Copying l M base q Q (j+1) (decS 200 (semXIR I copyCell s)) := by
  let p := base+2*(degree l-j)
  have he : rd s.M 62 = toWord (p+2) := by
    rw [h.src,show base+2*(degree l+1-j) = p+2 by unfold p; omega]
  have hp : regs ≤ p := by unfold p; omega
  have hm : p+2 < q+j := by unfold p; omega
  have size := h.size
  obtain ⟨hi,hs,hd,hq,hf⟩ := copyCell_sem I s h.inv he h.dst hp hm (by omega) (by omega)
  unfold regs at hp
  have old : rdK s.M p = Q.coeff j :=
    (congrArg wK (h.keep p (by omega) (by omega) (by omega) (by omega)
      (.inl (by unfold p; omega)))).trans (read j (by omega))
  refine ⟨inv_decS hi (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),hs,show degree l+1-(j+1) = degree l-j by omega]
  · rw [rd_decS (by decide),hd,Nat.add_assoc]
  · intro i hi'
    have hdec : rdK (decS 200 (semXIR I copyCell s)).M (q+i) =
        rdK (semXIR I copyCell s).M (q+i) := congrArg wK (rd_decS (by omega) _)
    rw [hdec]
    by_cases eq : i = j
    · subst i; exact hq.trans old
    · exact (congrArg wK (hf _ (by omega) (by omega) (by omega))).trans (h.output i (by omega))
  · intro z hz' h1 h2 h3 hout
    exact (rd_decS h3.symm _).trans ((hf z hz' h1 (by omega)).trans
      (h.keep z hz' h1 h2 h3 (by omega)))

theorem copyResult_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {Q : K[X]} (h : Result l s.M Q) {q : Nat} (hq : rd s.M 198 = toWord q)
    (hl : 2^33+2^26 ≤ q) (hb : q+degree l+1 < 2^64) (hz : q+degree l+1 ≤ s.M.size) :
    let t := semXIR I (copyResult l) s
    Inv t.M ∧ rd t.M 198 = toWord (q+(degree l+1)) ∧
    (∀ j ≤ degree l, rdK t.M (q+j) = Q.coeff j) ∧
    ∀ z, 65 < z → z ≠ 198 → z ≠ 199 → z ≠ 200 →
      (z < q ∨ q+(degree l+1) ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨base,ha,ha',hp,read⟩ := h
  obtain ⟨ht,hn,h0⟩ := copy_start l I s hs Q hp hq
  have he := loopK_run I (c := 200) (n := 199) copyCell (Copying l s.M base q Q)
    _ ht (by decide) (by decide) (by decide) hn (by omega) h0
    (copy_step l I s.M ha ha' read hl hb hz)
  exact ⟨he.inv,he.dst,fun j hj => he.output j (by omega),he.keep⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def outputBase : Nat := 2^33+2^26
def destination (l : Fin 3) (k : Nat) := outputBase + k*(Samples.degree l+1)
def openColumns (l : Fin 3) : XIR := .blk [
  .const 197 (toWord 0),.const 198 (toWord outputBase),.const 201 (toWord (Samples.width l))]
def oneColumn (l : Fin 3) : XIR :=
  .seq (solveDynamic l) (.seq (quotient l) (.seq (copyResult l) (Samples.inc 197)))
def columns (l : Fin 3) : XIR :=
  .seq (openColumns l) (.loopK 202 201 (toWord (Samples.width l)) (oneColumn l))

theorem oneColumn_static (l : Fin 3) :
    WF (oneColumn l) ∧ NoLoopT (oneColumn l) ∧ hasOut (oneColumn l) = false ∧
    sizeIR (oneColumn l) ≤ 820+quotientSize l ∧
    (∀ t, cost (oneColumn l) t ≤ levelSteps l+quotientSteps l+16+15*(Samples.degree l+1)) ∧
    ∀ z, 200 < z → ¬ Writes (oneColumn l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := solveDynamic_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := quotient_static l
  obtain ⟨bw,bl,bo,bz,bc,bf⟩ := copyResult_static l
  refine ⟨⟨hw,aw,bw,by simp [Samples.inc,WF,Prim.dst]⟩,
    ⟨hl,al,bl,by simp [Samples.inc,NoLoopT]⟩,?_,?_,?_,?_⟩
  · simp [oneColumn,Samples.inc,hasOut,ho,ao,bo]
  · simp [oneColumn,Samples.inc,sizeIR,blkSteps,bz]; omega
  · intro t
    have := hc t
    have := ac t
    simp [oneColumn,Samples.inc,cost,blkSteps,bc]; omega
  · intro z hz'
    simp [oneColumn,Samples.inc,Writes,Prim.dst,hf z (by omega),af z (by omega),bf z (.inr hz')]
    omega

def columnSteps (l : Fin 3) : Nat :=
  14+Samples.width l*(levelSteps l+quotientSteps l+19+15*(Samples.degree l+1))

theorem columns_static (l : Fin 3) :
    WF (columns l) ∧ NoLoopT (columns l) ∧ hasOut (columns l) = false ∧
    sizeIR (columns l) ≤ 837+quotientSize l ∧
    (∀ t, cost (columns l) t ≤ columnSteps l) ∧
    ∀ z, 202 < z → ¬ Writes (columns l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := oneColumn_static l
  have hb : Samples.width l < 2^64 := by fin_cases l <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [columns,openColumns,WF,Prim.dst,hw,hf 202 (by decide),cTmp,regs]
  · simp [columns,openColumns,NoLoopT,hl]
  · simp [columns,openColumns,hasOut,ho]
  · simp [columns,openColumns,sizeIR,blkSteps]; omega
  · intro t
    have := Nat.mul_le_mul_left (Samples.width l)
      (show cost (oneColumn l) t+3 ≤ levelSteps l+quotientSteps l+19+15*(Samples.degree l+1) by
        have := hc t; omega)
    simp [columns,openColumns,cost,blkSteps,toNat_toWord hb,columnSteps]; omega
  · intro z hz'
    simp [columns,openColumns,Writes,Prim.dst,hf z (by omega),cTmp]; omega

theorem columns_budget (t : Nat) :
    cost (columns 0) t + cost (columns 1) t + cost (columns 2) t ≤ 2229582867954 ∧
    sizeIR (columns 0) + sizeIR (columns 1) + sizeIR (columns 2) ≤ 43866 := by
  obtain ⟨_,_,_,a,b,_⟩ := columns_static 0
  obtain ⟨_,_,_,c,d,_⟩ := columns_static 1
  obtain ⟨_,_,_,e,f,_⟩ := columns_static 2
  exact ⟨(Nat.add_le_add (Nat.add_le_add (b t) (d t)) (f t)).trans (by decide),
    (Nat.add_le_add (Nat.add_le_add a c) e).trans (by decide)⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (degree width extDomain received)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {l : Fin 3} {L : Log} {f : Wire.Front} {M : Mem}
  {x : Samples.Position l → Word} {ys : List (Samples.Position l)}

theorem dest_limits (l : Fin 3) :
    regs ≤ bank false ∧ bank false+span l ≤ bank true ∧ bank true+span l ≤ outputBase ∧
    destination l (width l) < XB.mem6B := by
  fin_cases l <;> decide

theorem dest_step (l : Fin 3) (k : Nat) :
    destination l (k+1) = destination l k + (degree l+1) := by
  unfold destination; rw [Nat.succ_mul,Nat.add_assoc]

theorem dest_mono (l : Fin 3) {j k : Nat} (h : j ≤ k) :
    destination l j ≤ destination l k := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def Preserved (l : Fin 3) (k z : Nat) :=
  202 < z ∧ (z < bank false ∨ destination l k ≤ z)

theorem one_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (h : Samples.Batch L f s.M x ys)
    (P : Fin (2^rounds l) → Polynomial E2) (ht : DegLE (degree l) P)
    (miss : ((List.finRange ys.length).toFinset \ agree (extDomain h) P (received L f ys)).card ≤ rounds l)
    (k : Nat) (hk : k < width l) (hc : rd s.M 197 = toWord k)
    (hp : rd s.M 198 = toWord (destination l k)) :
    let t := semXIR I (oneColumn l) s
    Inv t.M ∧ rd t.M 197 = toWord (k+1) ∧ rd t.M 198 = toWord (destination l (k+1)) ∧
    (∀ j ≤ degree l, rdK t.M (destination l k+j) = (target l P k hk).coeff j) ∧
    ∀ z, 202 < z → Outside (span l) z → (z < destination l k ∨ destination l (k+1) ≤ z) →
      rd t.M z = rd s.M z := by
  let a := semXIR I (quotient l) (semXIR I (solveRows l k) s)
  obtain ⟨ha,hr,hf⟩ := solve_quotient I s hs hz h P ht miss k hk
  have keep (z : Nat) (hl : 196 < z) (hu : z < regs) : rd a.M z = rd s.M z := by
    obtain ⟨lo,mid,_,_⟩ := dest_limits l
    exact hf z hl (by unfold Outside; omega)
  have size : a.M.size = s.M.size := by unfold a; rw [size_sem,size_sem]
  have low : 2^33+2^26 ≤ destination l k := Nat.le_add_right _ _
  have bound := (dest_mono l (Nat.succ_le_of_lt hk)).trans_lt (dest_limits l).2.2.2
  rw [dest_step] at bound
  have lim : XB.mem6B < 2^64 := by decide
  let b := semXIR I (copyResult l) a
  obtain ⟨hb,hq,he,hg⟩ := copyResult_sem l I a ha hr ((keep 198 (by decide) (by decide)).trans hp)
    low (by omega) (by omega)
  have index : rd b.M 197 = toWord k :=
    (hg 197 (by decide) (by decide) (by decide) (by decide) (.inl (by omega))).trans
      ((keep 197 (by decide) (by decide)).trans hc)
  obtain ⟨hi,hn,hh⟩ := Samples.inc_sem I b hb (by decide) (by decide) index
  dsimp only [oneColumn,semXIR_seq]
  rw [solveDynamic_eq l I s hs hc,dest_step]
  refine ⟨hi,hn,(hh 198 (by decide)).trans hq,?_,?_⟩
  · intro j hj
    exact (congrArg wK (hh (destination l k+j) (by omega))).trans (he j hj)
  · intro z hz' ho hu
    exact (hh z (by omega)).trans ((hg z (by omega) (by omega) (by omega) (by omega) hu).trans
      (hf z (by omega) ho))

def Recovered (l : Fin 3) (P : Fin (2^rounds l) → Polynomial E2) (M : Mem) (k : Nat) :=
  ∀ i, i < k → ∀ hi : i < width l, ∀ j ≤ degree l,
    rdK M (destination l i+j) = (target l P i hi).coeff j

structure Collecting (l : Fin 3) (P : Fin (2^rounds l) → Polynomial E2)
    (M : Mem) (k : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  index : rd s.M 197 = toWord k
  dest : rd s.M 198 = toWord (destination l k)
  output : Recovered l P s.M k
  keep : ∀ z, Preserved l k z → rd s.M z = rd M z

theorem columns_entry (l : Fin 3) (P : Fin (2^rounds l) → Polynomial E2)
    (M : Mem) (a : St) (ha : Inv a.M) (size : a.M.size = M.size)
    (he : rd a.M 197 = toWord 0 ∧ rd a.M 198 = toWord (destination l 0) ∧
      rd a.M 201 = toWord (width l) ∧ ∀ z, 202 < z → rd a.M z = rd M z) :
    Collecting l P M 0 ⟨entryK 202 201 (toWord (width l)) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,size]
  · rw [entryK_frame _ (by decide) (by decide)]; exact he.1
  · rw [entryK_frame _ (by decide) (by decide)]; exact he.2.1
  · intro z hz
    have := hz.1
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2.2.2 z this

theorem columns_start (l : Fin 3) (P : Fin (2^rounds l) → Polynomial E2)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    let a := semXIR I (openColumns l) s
    Inv a.M ∧ rd a.M 201 = toWord (width l) ∧
    Collecting l P s.M 0 ⟨entryK 202 201 (toWord (width l)) a.M,a.o⟩ := by
  let a := semXIR I (openColumns l) s
  have ha : Inv a.M := inv_sem I (by simp [openColumns,WF,Prim.dst]) hs
  have he : rd a.M 197 = toWord 0 ∧ rd a.M 198 = toWord (destination l 0) ∧
      rd a.M 201 = toWord (width l) ∧ ∀ z, 202 < z → rd a.M z = rd s.M z := by
    unfold a openColumns
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,destination]
    intro z hz; simp [show z ≠ 197 by omega,show z ≠ 198 by omega,show z ≠ 201 by omega]
  exact ⟨ha,he.2.2.1,columns_entry l P s.M a ha (size_sem I (openColumns l) s) he⟩

theorem columns_step (I : Array Word) (hz : XB.mem6B ≤ M.size)
    (h : Samples.Batch L f M x ys)
    (P : Fin (2^rounds l) → Polynomial E2) (ht : DegLE (degree l) P)
    (miss : ((List.finRange ys.length).toFinset \ agree (extDomain h) P (received L f ys)).card ≤ rounds l)
    (k : Nat) (s : St) (hk : k < width l) (g : Collecting l P M k s) :
    Collecting l P M (k+1) (decS 202 (semXIR I (oneColumn l) s)) := by
  have batch := batch_again h (N := s.M) (fun z hz' hlt =>
    g.keep z ⟨lt_of_lt_of_le (by decide : 202 < regs) hz',.inl hlt⟩)
  rw [domain_again h batch] at miss
  obtain ⟨hi,hc,hp,he,hf⟩ := one_sem I s g.inv (g.size.symm ▸ hz) batch P ht miss k hk g.index g.dest
  obtain ⟨hl,hm,hu,_⟩ := dest_limits l
  have base : 202 < outputBase := by decide
  have low (i : Nat) : outputBase ≤ destination l i := Nat.le_add_right _ _
  refine ⟨inv_decS hi (by decide),?_,(rd_decS (by decide) _).trans hc,
    (rd_decS (by decide) _).trans hp,?_,?_⟩
  · simp only [size_decS,size_sem,g.size]
  · intro i hi' hik j hj
    have hn := low i
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases eq : i = k
    · subst i; exact he j hj
    · have hlt : i < k := by omega
      have prior := dest_mono l (Nat.succ_le_of_lt hlt)
      rw [dest_step] at prior
      rw [hf (destination l i+j) (by omega) (by unfold Outside; omega) (.inl (by omega))]
      exact g.output i hlt hik j hj
  · intro z hz'
    have hstep : destination l k ≤ destination l (k+1) := dest_mono l (Nat.le_succ k)
    have ha := low k
    unfold Preserved at hz'
    rw [rd_decS (by omega)]
    exact (hf z hz'.1 (by unfold Outside; omega) (by omega)).trans
      (g.keep z (by unfold Preserved; omega))

theorem columns_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (h : Samples.Batch L f s.M x ys)
    (P : Fin (2^rounds l) → Polynomial E2) (ht : DegLE (degree l) P)
    (miss : ((List.finRange ys.length).toFinset \ agree (extDomain h) P (received L f ys)).card ≤ rounds l) :
    let t := semXIR I (columns l) s
    Inv t.M ∧ Recovered l P t.M (width l) ∧ ∀ z, Preserved l (width l) z → rd t.M z = rd s.M z := by
  obtain ⟨ha,hn,h0⟩ := columns_start l P I s hs
  have hb : width l < 2^64 := by fin_cases l <;> decide
  have he := loopK_run I (c := 202) (n := 201) (oneColumn l) (Collecting l P s.M)
    _ ha (by decide) (by decide) (by decide) hn hb h0 (columns_step I hz h P ht miss)
  exact ⟨he.inv,he.output,he.keep⟩

theorem columns_ready {c : Digest} {π : Proof} {s v : St} (h : RowFold.Ready c π L s)
    (hv : Inv v.M) (size : v.M.size = s.M.size)
    (he : ∀ z, Preserved l (width l) z → rd v.M z = rd s.M z) :
    RowFold.Ready c π L v := by
  obtain ⟨hl,_,_,hb⟩ := dest_limits l
  refine ⟨hv,size.symm ▸ h.size,(he 209 ⟨by decide,.inl (by decide)⟩).trans h.offset,?_,?_⟩
  · have eq : (fun k => rd v.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact he _ ⟨by unfold XB.mem6B; omega,.inr (by omega)⟩
    rw [eq]; exact h.sorted
  · intro a i
    rw [← h.points a i]
    have hn : Roots.height a ≤ 24 := by fin_cases a <;> decide
    have hs := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨ha,hb',_⟩ := DomainLog.slot_bounds a.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (a.val+1) ≤ bank false := by
      unfold DomainLog.base bank; simp; have := a.isLt; omega
    unfold DomainLog.point
    unfold regs at ha
    rw [he _ ⟨by omega,.inl (by omega)⟩,he _ ⟨by omega,.inl (by omega)⟩]

def recoverLevel (l : Fin 3) := XIR.seq (Samples.extract l) (columns l)

theorem level_budget (t : Nat) :
    cost (recoverLevel 0) t + cost (recoverLevel 1) t + cost (recoverLevel 2) t ≤ 70917568386017 ∧
    sizeIR (recoverLevel 0) + sizeIR (recoverLevel 1) + sizeIR (recoverLevel 2) ≤ 64284 := by
  obtain ⟨ha,hb⟩ := Samples.extract_budget t
  obtain ⟨hc,hd⟩ := columns_budget t
  simp only [recoverLevel,cost,sizeIR]; omega

theorem level_static (l : Fin 3) : WF (recoverLevel l) ∧ NoLoopT (recoverLevel l) ∧
    hasOut (recoverLevel l) = false := by
  obtain ⟨hw,hl,ho⟩ := Samples.extract_static l
  obtain ⟨aw,al,ao,_⟩ := columns_static l
  exact ⟨⟨hw,aw⟩,⟨hl,al⟩,by simp [recoverLevel,hasOut,ho,ao]⟩

/-- The exception set is on selected rows, shared by every component.
Its definition uses the original log and coordinates before extraction. -/
theorem level_sem (vk c : Digest) (π : Proof) (log : Log) (front : Wire.Front)
    (hd : Wire.decode vk c π = some front) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π log)
    (s : St) (h : RowFold.Ready c π log s) (level : Fin 3) (rs : List Lvm6.V.RndF)
    (T : Polynomial E2) (hc : RowFold.Challenges level rs s.M) (ht : RowFold.Table level T s.M)
    (P : Fin (2^rounds level) → Polynomial E2) (hp : DegLE (degree level) P) :
    let ok := Samples.picked level rs T log front s.M
    let x := Rows.coordWord (l := level) s.M
    let xs := List.finRange (2^Roots.height level)
    let ys := Select.pick x ok xs (Rows.quota level)
    let v := semXIR (crTape c π log) (recoverLevel level) s
    Rows.quota level ≤ ((xs.filter ok).toFinset.image x).card →
    ∀ bad : Finset (Fin ys.length), bad.card ≤ rounds level →
    (∀ i, i ∉ bad → ∀ a, (P a).eval (algebraMap K E2 (wK (x (ys.get i)))) =
      received log front ys a i) →
    RowFold.Ready c π log v ∧ Recovered level P v.M (width level) := by
  intro ok x xs ys v enough bad small good
  let I := crTape c π log
  let u := semXIR I (Samples.extract level) s
  obtain ⟨hu,batch,_⟩ := Samples.extract_run vk c π log front hd hlen dom s h level rs T hc ht enough
  have miss : ((List.finRange ys.length).toFinset \ agree (extDomain batch) P
      (received log front ys)).card ≤ rounds level := by
    refine le_trans (Finset.card_le_card ?_) small
    intro i hi
    by_contra hn
    apply (Finset.mem_sdiff.mp hi).2
    apply (mem_agree _ _ _ _).mpr
    intro a
    have eq : extDomain batch i = algebraMap K E2 (wK (x (ys.get i))) :=
      congrArg (algebraMap K E2) (congrArg wK (Samples.coord_at batch i))
    rw [eq]; exact good i hn a
  obtain ⟨hv,out,keep⟩ := columns_sem I u hu.inv hu.size batch P hp miss
  exact ⟨columns_ready hu hv (size_sem I (columns level) u) keep,out⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (horner horner_sum)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- The decoder stores coefficients in ascending order. Walk backwards
from the end, multiplying by the current grid point in register 185. -/
def startEval (p n : Nat) : XIR := .blk [
  .const 32 0, .const 33 (toWord (p+n)), .const 35 (toWord n)]
def stepOps : List SOp := [.op .sub 33 33 cOne, .ld 34 33, .mul 32 32 185, .op .xor 32 32 34]
def scalarEval (p n : Nat) : XIR :=
  .seq (startEval p n) (.loopK 36 35 (toWord n) (sIR stepOps))

theorem step_ok : ∀ o ∈ stepOps, o.Ok := by simp [stepOps,SOp.Ok,Trk,cOne,regs]

theorem scalar_static (p n : Nat) (hn : n < 2^64) :
    WF (scalarEval p n) ∧ NoLoopT (scalarEval p n) ∧ hasOut (scalarEval p n) = false ∧
    sizeIR (scalarEval p n) = 38 ∧ (∀ t, cost (scalarEval p n) t = 14+24*n) ∧
    ∀ z, 36 < z → ¬ Writes (scalarEval p n) z := by
  have hf (z : Nat) (hz : 34 < z) : ¬ Writes (sIR stepOps) z := by
    simp [writes_sIR_iff,stepOps,SOp.Wr,SOp.dst,SOp.isMul]; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [scalarEval,startEval,WF,Prim.dst,wf_sIR _ step_ok,hf 36 (by decide),cTmp,regs]
  · simp [scalarEval,startEval,NoLoopT,noLoopT_sIR]
  · simp [scalarEval,startEval,hasOut,hasOut_sIR]
  · simp [scalarEval,startEval,sizeIR,sizeIR_sIR,stepOps,sSize,blkSteps]
  · intro t; simp [scalarEval,startEval,cost,cost_sIR,stepOps,sCost,blkSteps,toNat_toWord hn]; omega
  · intro z hz; simp [scalarEval,startEval,Writes,Prim.dst,cTmp,hf z (by omega)]; omega

theorem scalar_step (I : Array Word) (s : St) (hs : Inv s.M) {a : Nat}
    (hp : rd s.M 33 = toWord (a+1)) (hl : regs ≤ a) (hb : a+1 < 2^64) :
    let t := semXIR I (sIR stepOps) s
    Inv t.M ∧ rd t.M 33 = toWord a ∧ rd t.M 185 = rd s.M 185 ∧
    rdK t.M 32 = rdK s.M 32 * rdK s.M 185 + rdK s.M a ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have sub : XOp.sub.eval (toWord (a+1)) (toWord 1) = toWord a := sub_toWord hb (by omega)
  have ht := toNat_toWord (by omega : a < 2^64)
  have ld : sLd (rd s.M) stepOps (rd s.M) := by
    simp [stepOps,sLd,SOp.LdOk,SOp.step,hp,hone,sub,ht,hl]
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I _ _ s _ hs step_ok (fun _ _ => rfl) (fun _ _ => rfl) ld
  refine ⟨hi,?_,?_,?_,hf⟩
  · rw [hr 33 (by simp [Trk,regs])]; simp [stepOps,sRun,SOp.step,hp,hone,sub]
  · rw [hr 185 (by simp [Trk,regs])]; simp [stepOps,sRun,SOp.step]
  · unfold Lvm.X.rdK
    rw [hr 32 (by simp [Trk,regs])]
    simp [stepOps,sRun,SOp.step,hp,hone,sub,ht,eval_xor,wK_xor,mulKW_spec]

def Evaluating (p n : Nat) (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 33 = toWord (p+n-j) ∧ rd v.M 185 = rd M 185 ∧
  rdK v.M 32 = horner (fun i => rdK M (p+(n-1-i))) (rdK M 185) j ∧
  ∀ z, regs ≤ z → rd v.M z = rd M z

theorem eval_step (p n : Nat) (M : Mem) (I : Array Word) (hl : regs ≤ p) (hb : p+n < 2^64)
    (j : Nat) (v : St) (hj : j < n) (h : Evaluating p n M j v) :
    Evaluating p n M (j+1) (decS 36 (semXIR I (sIR stepOps) v)) := by
  obtain ⟨hi,hp,hx,he,hf⟩ := h
  rw [show p+n-j = p+(n-1-j)+1 by omega] at hp
  obtain ⟨ht,ha,hg,hk,hw⟩ := scalar_step I v hi hp (by omega) (by omega)
  refine ⟨inv_decS ht (by decide),?_,(rd_decS (by decide) _).trans (hg.trans hx),?_,?_⟩
  · rw [rd_decS (by decide),ha,show p+n-(j+1) = p+(n-1-j) by omega]
  · refine (congrArg wK (rd_decS (by decide : 36 ≠ 32) _)).trans (hk.trans ?_)
    rw [he,show rdK v.M 185 = rdK M 185 from congrArg wK hx,
      show rdK v.M (p+(n-1-j)) = rdK M (p+(n-1-j)) from congrArg wK (hf _ (by omega)),horner]
  · intro z hz
    exact (rd_decS (by unfold regs at hz; omega) _).trans ((hw z hz).trans (hf z hz))

theorem eval_entry (p n : Nat) (M : Mem) (a : St) (ha : Inv a.M)
    (h : rd a.M 32 = 0 ∧ rd a.M 33 = toWord (p+n) ∧ ∀ z, 35 < z → rd a.M z = rd M z) :
    Evaluating p n M 0 ⟨entryK 36 35 (toWord n) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]; exact h.2.1
  · rw [entryK_frame _ (by decide) (by decide)]; exact h.2.2 _ (by decide)
  · rw [Lvm.X.rdK,entryK_frame _ (by decide) (by decide),h.1,horner]; rfl
  · intro z hz
    unfold regs at hz
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact h.2.2 z (by omega)

theorem scalar_sem (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+n < 2^64) (P : K[X]) (hd : P.natDegree < n)
    (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (scalarEval p n) s
    Inv t.M ∧ rdK t.M 32 = P.eval (rdK s.M 185) ∧ ∀ z, 36 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (startEval p n) s
  have ha : Inv a.M := inv_sem I (by simp [startEval,WF,Prim.dst]) hs
  have h : rd a.M 35 = toWord n ∧ rd a.M 32 = 0 ∧ rd a.M 33 = toWord (p+n) ∧
      ∀ z, 35 < z → rd a.M z = rd s.M z := by
    unfold a startEval
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [show z ≠ 32 by omega,show z ≠ 33 by omega,show z ≠ 35 by omega]
  have hn : n < 2^64 := by omega
  obtain ⟨ht,_,_,he,hf⟩ := loopK_run I (c := 36) (n := 35) (sIR stepOps) (Evaluating p n s.M)
    a ha (by decide) (by decide) (by decide) h.1 hn (eval_entry p n s.M a ha h.2)
    (eval_step p n s.M I hl hb)
  refine ⟨ht,he.trans ?_,?_⟩
  · rw [horner_sum,eval_eq_sum_range' hd]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n-1-(n-1-i) = i by omega,hc i this]
  · intro z hz
    by_cases hr : z < regs
    · obtain ⟨hw,_,_,_,_,hk⟩ := scalar_static p n hn
      exact frame I _ s hw hs z hr (hk z hz)
    · exact hf z (by omega)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Lvm6.Subfield32.Machine Lvm6.Subfield32
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def encodedEval (p n : Nat) : XIR := .seq (copyPoint 185 186) (scalarEval p n)

theorem basis_fixed (d : Nat) : ∀ gs, NoLoopT (basisCode d gs)
  | [] => by simp [basisCode,NoLoopT]
  | g::gs => by simp [basisCode,NoLoopT,basis_fixed d gs]

theorem encoded_static (p n : Nat) (hn : n < 2^64) :
    WF (encodedEval p n) ∧ NoLoopT (encodedEval p n) ∧ hasOut (encodedEval p n) = false ∧
    sizeIR (encodedEval p n) = 1914 ∧ (∀ t, cost (encodedEval p n) t = 1890+24*n) ∧
    ∀ z, 185 < z → ¬ Writes (encodedEval p n) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := scalar_static p n hn
  have count : gates.length = 156 := by decide
  refine ⟨⟨copyPoint_wf _ _ (by decide),hw⟩,?_,?_,?_,?_,?_⟩
  · simp [encodedEval,copyPoint,NoLoopT,basis_fixed,hl]
  · simp [encodedEval,copyPoint,hasOut,Lvm6.Subfield32.Frame.basis_free,ho]
  · simp [encodedEval,copyPoint,sizeIR,blkSteps,basis_size,count,hz]
  · intro t; simp [encodedEval,copyPoint,cost,blkSteps,basis_cost,count,hc]; omega
  · intro z hh
    refine not_or.mpr ⟨?_,hf z (by omega)⟩
    simp [copyPoint,Writes,Prim.dst,basis_no_write 185 z (by omega) (by omega) (by omega)]
    omega

theorem encoded_sem (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+n < 2^64) (P : K[X]) (hd : P.natDegree < n)
    (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (encodedEval p n) s
    Inv t.M ∧ rdK t.M 32 = P.eval (Lvm6.Subfield32.point (rd s.M 186).toNat) ∧
    ∀ z, 185 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (copyPoint 185 186) s
  have ha : Inv a.M := inv_sem I (copyPoint_wf _ _ (by decide)) hs
  have hf (z : Nat) (h : 185 < z) : rd a.M z = rd s.M z :=
    copyPoint_frame _ _ _ (by decide) (by decide) (.inr (by omega)) (by omega) I s hs
  have pt : rdK a.M 185 = Lvm6.Subfield32.point (rd s.M 186).toNat :=
    congrArg wK (copyPoint_eq 185 186 (by decide) (by decide) I s hs)
  have hc' (j : Nat) (hj : j < n) : rdK a.M (p+j) = P.coeff j :=
    (congrArg wK (hf _ (by unfold regs at hl; omega))).trans (hc j hj)
  obtain ⟨hi,he,hg⟩ := scalar_sem p n I a ha hl hb P hd hc'
  rw [pt] at he
  rw [encodedEval,semXIR_seq]
  exact ⟨hi,he,fun z hz => (hg z (by omega)).trans (hf z hz)⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Save the evaluation, advance the output pointer and move to the next grid point. -/
def gridStore : XIR := .seq (.store 187 32) (.seq (Samples.inc 187) (Samples.inc 186))

theorem gridStore_static :
    WF gridStore ∧ NoLoopT gridStore ∧ hasOut gridStore = false ∧ sizeIR gridStore = 9 ∧
    (∀ t, cost gridStore t = 8) ∧ ∀ z, 187 < z → ¬ Writes gridStore z := by
  simp [gridStore,Samples.inc,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem gridStore_sem (I : Array Word) (s : St) (hs : Inv s.M) {q i : Nat}
    (hq : rd s.M 187 = toWord q) (hi : rd s.M 186 = toWord i)
    (hl : regs ≤ q) (hb : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I gridStore s
    Inv t.M ∧ rd t.M 187 = toWord (q+1) ∧ rd t.M 186 = toWord (i+1) ∧
    rdK t.M q = rdK s.M 32 ∧ ∀ z, 187 < z → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (.store 187 32) s
  let b := semXIR I (Samples.inc 187) a
  obtain ⟨ea,fa,ia⟩ := store_sem I s hs (v := 32) (by decide) (by decide) hq hl hb hz
  unfold regs at hl
  have ptr : rd a.M 187 = toWord q := (fa 187 (by omega) (by decide)).trans hq
  obtain ⟨ib,eb,fb⟩ := Samples.inc_sem I a ia (by decide) (by decide) ptr
  have idx : rd b.M 186 = toWord i :=
    (fb 186 (by decide)).trans ((fa 186 (by omega) (by decide)).trans hi)
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I b ib (by decide) (by decide) idx
  dsimp only [gridStore,semXIR_seq]
  refine ⟨it,(ft 187 (by decide)).trans eb,et,?_,?_⟩
  · exact congrArg wK ((ft q (by omega)).trans ((fb q (by omega)).trans ea))
  · intro z h1 h2
    exact (ft z (by omega)).trans ((fb z (by omega)).trans (fa z h2 (by unfold cTmp; omega)))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def openGrid (A m : Nat) : XIR := .blk [
  .const 186 (toWord 0),.const 187 (toWord A),.const 188 (toWord m)]
def evaluatePoint (p n : Nat) := XIR.seq (encodedEval p n) gridStore
def grid (p n A m : Nat) : XIR :=
  .seq (openGrid A m) (.loopK 189 188 (toWord m) (evaluatePoint p n))

theorem grid_static (p n A m : Nat) (hn : n < 2^64) (hm : m < 2^64) :
    WF (grid p n A m) ∧ NoLoopT (grid p n A m) ∧ hasOut (grid p n A m) = false ∧
    sizeIR (grid p n A m) = 1941 ∧ (∀ t, cost (grid p n A m) t = 14+m*(1902+24*n)) ∧
    ∀ z, 189 < z → ¬ Writes (grid p n A m) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := encoded_static p n hn
  obtain ⟨aw,al,ao,az,ac,af⟩ := gridStore_static
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [grid,openGrid,evaluatePoint,WF,Prim.dst,hw,aw,Writes,hf 189 (by decide),af 189 (by decide),cTmp,regs]
  · simp [grid,openGrid,evaluatePoint,NoLoopT,hl,al]
  · simp [grid,openGrid,evaluatePoint,hasOut,ho,ao]
  · simp [grid,openGrid,evaluatePoint,sizeIR,blkSteps,hz,az]
  · intro t; simp [grid,openGrid,evaluatePoint,cost,blkSteps,hc,ac,toNat_toWord hm]; ring
  · intro z hz'; simp [grid,openGrid,evaluatePoint,Writes,cTmp,Prim.dst,hf z (by omega),af z (by omega)]; omega

structure GridState (A : Nat) (P : K[X]) (M : Mem) (i : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  point : rd s.M 186 = toWord i
  cursor : rd s.M 187 = toWord (A+i)
  output : ∀ j < i, rdK s.M (A+j) = P.eval (Lvm6.Subfield32.point j)
  keep : ∀ z, 189 < z → (z < A ∨ A+i ≤ z) → rd s.M z = rd M z

theorem grid_entry (A m : Nat) (P : K[X]) (M : Mem) (a : St) (ha : Inv a.M)
    (size : a.M.size = M.size) (hp : rd a.M 186 = toWord 0) (hc : rd a.M 187 = toWord A)
    (hf : ∀ z, 189 < z → rd a.M z = rd M z) :
    GridState A P M 0 ⟨entryK 189 188 (toWord m) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,fun _ hj => False.elim (by omega),?_⟩
  · simp only [size_entryK,size]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hc
  · intro z hz _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]; exact hf z hz

theorem grid_step (p n A m : Nat) (P : K[X]) (M : Mem) (I : Array Word)
    (hl : regs ≤ p) (hp : p+n ≤ A) (hb : A+m < 2^64) (hz : A+m ≤ M.size)
    (hd : P.natDegree < n) (hc : ∀ j < n, rdK M (p+j) = P.coeff j)
    (i : Nat) (s : St) (hi : i < m) (h : GridState A P M i s) :
    GridState A P M (i+1) (decS 189 (semXIR I (evaluatePoint p n) s)) := by
  let a := semXIR I (encodedEval p n) s
  have coeff (j : Nat) (hj : j < n) : rdK s.M (p+j) = P.coeff j :=
    (congrArg wK (h.keep (p+j) (by unfold regs at hl; omega) (.inl (by omega)))).trans (hc j hj)
  obtain ⟨ha,he,hf⟩ := encoded_sem p n I s h.inv hl (by omega) P hd coeff
  have size : a.M.size = M.size := (size_sem I (encodedEval p n) s).trans h.size
  obtain ⟨ht,hq,hx,hv,hg⟩ := gridStore_sem I a ha ((hf 187 (by decide)).trans h.cursor)
    ((hf 186 (by decide)).trans h.point) (by omega) (by omega) (by omega)
  rw [evaluatePoint,semXIR_seq]
  unfold regs at hl
  refine ⟨inv_decS ht (by decide),?_,(rd_decS (by decide) _).trans hx,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),hq,Nat.add_assoc]
  · intro j hj
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases eq : j = i
    · subst j
      have pt : (rd s.M 186).toNat = i := by rw [h.point,toNat_toWord (by omega)]
      rw [pt] at he
      exact hv.trans he
    · rw [hg _ (by omega) (by omega),hf _ (by omega)]
      exact h.output j (by omega)
  · intro z hz' ho
    rw [rd_decS (by omega),hg z (by omega) (by omega),hf z (by omega)]
    exact h.keep z hz' (by omega)

theorem grid_sem (p n A m : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hp : p+n ≤ A) (hb : A+m < 2^64) (hz : A+m ≤ s.M.size)
    (P : K[X]) (hd : P.natDegree < n) (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (grid p n A m) s
    Inv t.M ∧ (∀ j < m, rdK t.M (A+j) = P.eval (Lvm6.Subfield32.point j)) ∧
    ∀ z, 189 < z → (z < A ∨ A+m ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (openGrid A m) s
  have ha : Inv a.M := inv_sem I (by simp [openGrid,WF,Prim.dst]) hs
  have he : rd a.M 186 = toWord 0 ∧ rd a.M 187 = toWord A ∧ rd a.M 188 = toWord m ∧
      ∀ z, 189 < z → rd a.M z = rd s.M z := by
    unfold a openGrid
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz'; simp [show z ≠ 186 by omega,show z ≠ 187 by omega,show z ≠ 188 by omega]
  have h0 := grid_entry A m P s.M a ha (size_sem I (openGrid A m) s) he.1 he.2.1 he.2.2.2
  have h := loopK_run I (c := 189) (n := 188) (evaluatePoint p n) (GridState A P s.M)
    a ha (by decide) (by decide) (by decide) he.2.2.1 (by omega) h0 (grid_step p n A m P s.M I hl hp hb hz hd hc)
  exact ⟨h.inv,h.output,h.keep⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.FD Lvm6.CompactB LeanVM.Parameters
open Lvm6.Subfield32 (Shear gates)
open Lvm6.Subfield32.Machine (basisCode basis_size basis_cost)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Sixteen rows of sixteen normalized basis evaluations. -/
def tableBase : Nat := 2^33 + 2^27
def table : XIR := Lvm6.Subfield32.NTT.wtabNIR 16 tableBase

private theorem table_basis_noLoop (d : Nat) : ∀ gs : List Shear, NoLoopT (basisCode d gs)
  | [] => trivial
  | g :: gs => ⟨trivial, table_basis_noLoop d gs⟩

/-- Each of the sixteen first-row entries runs the 156 elementary
changes of basis and then uses the shared normalized row recurrence. -/
theorem table_static :
    WF table ∧ NoLoopT table ∧ hasOut table = false ∧ sizeIR table = 3040 ∧
    (∀ t, cost table t = 57176) ∧ ∀ z, 202 < z → ¬ Writes table z := by
  have ng : gates.length = 156 := by decide
  refine ⟨Lvm6.Subfield32.Frame.wf_wtabNIR ..,?_,
    Lvm6.Subfield32.Frame.hasOut_wtabNIR' ..,?_,?_,?_⟩
  · simp [table,Lvm6.Subfield32.NTT.wtabNIR,Lvm6.Subfield32.NTT.row0NIR,
      Lvm6.Subfield32.NTT.row0Body,Lvm6.Subfield32.NTT.rowFirst,table_basis_noLoop,
      rowNIR,rowNBody,Lvm.X.invK,Lvm.X.mulK,NoLoopT]
  · simp [table,Lvm6.Subfield32.NTT.wtabNIR,Lvm6.Subfield32.NTT.row0NIR,
      Lvm6.Subfield32.NTT.row0Body,Lvm6.Subfield32.NTT.rowFirst,basis_size,ng,
      rowNIR,rowNBody,Lvm.X.invK,Lvm.X.mulK,sizeIR,len_invKC,len_mulKC,blkSteps]
  · intro t
    simp only [table,Lvm6.Subfield32.NTT.wtabNIR,Lvm6.Subfield32.NTT.row0NIR,
      Lvm6.Subfield32.NTT.row0Body,Lvm6.Subfield32.NTT.rowFirst,basis_cost,ng,
      rowNIR,rowNBody,cost,cost_mulK,cost_invK,blkSteps,List.length_cons,List.length_nil,
      toNat_toWord (by decide : 16 < 2^64),toNat_toWord (by decide : 16-1 < 2^64)] <;> norm_num
  · intro z hz
    exact nw_of_allBelow (by omega : 187 ≤ z) (Lvm6.Subfield32.Frame.allBelow_wtabNIR 16 tableBase)

theorem table_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I table s
    Inv t.M ∧
    (∀ v < 16, ∀ i < 16, rdK t.M (tableBase+16*v+i) = (wRow Lvm6.Subfield32.point 16 v).getD i 0) ∧
    (∀ z, regs ≤ z → (z < tableBase ∨ tableBase+256 ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨ht,hf,hi,_⟩ := Lvm6.Subfield32.NTT.wtabNIR_sem (N := 16) I s hs (by decide) (by decide)
    (tb := tableBase) (by decide) (by decide) (le_trans (by decide) hz)
  exact ⟨hi,ht,hf,frame I table s table_static.1 hs 209 (by decide)
    (table_static.2.2.2.2.2 209 (by decide))⟩

theorem table_normW (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I table s
    ∀ v < 16, ∀ i < 16, rdK t.M (tableBase+16*v+i) =
      Polynomial.eval (Lvm6.Subfield32.point (2^i)) (Lvm.Nb.normW Lvm6.Subfield32.point v) :=
  Lvm6.Subfield32.NTT.wtabNIR_normW (N := 16) I s hs (by decide) (by decide)
    (tb := tableBase) (by decide) (by decide) (le_trans (by decide) hz)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters Lvm6.Subfield32.Whir
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Identify the reference inverse transform's basis with the normalized
basis used by the terminal polynomial commitments. -/
theorem grid_poly {ℓ : Nat} (hℓ : ℓ ≤ 64) (msg : Nat → K) :
    encPoly Lvm6.Subfield32.point (fun j : Fin (2^ℓ) => msg j.val) =
      ∑ j ∈ Finset.range (2^ℓ), C (msg j) * novel j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => C (msg j) * novel j) (2^ℓ),encPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < 2^64 := j.isLt.trans_le (Nat.pow_le_pow_right (by decide) hℓ)
  rw [Lvm6.Subfield32.X.novelX_ptK hj]
  simp

/-- Only the evaluations inside the grid are used. -/
theorem grid_coeffs_of_values {N ℓ : Nat} (hN : N ≤ 64) (hℓ : ℓ ≤ N)
    (P : K[X]) (msg y : Nat → K)
    (hp : P = ∑ j ∈ Finset.range (2^ℓ), C (msg j) * novel j)
    (hy : ∀ i < 2^ℓ, y i = P.eval (Lvm6.Subfield32.point i)) (j : Nat) (hj : j < 2^ℓ) :
    coeffsAt Lvm6.Subfield32.point N ℓ 0 y j = msg j := by
  let c : Fin (2^ℓ) → K := fun i => msg i.val
  have he : encPoly Lvm6.Subfield32.point c = P := (grid_poly (hℓ.trans hN) msg).trans hp.symm
  have hc : ∀ i < 2^ℓ, encN Lvm6.Subfield32.point c i = y i := by
    intro i hi
    rw [← Lvm6.Subfield32.FD.encPoly_eval_K,he,hy i hi]
  exact congrFun (coeffs_unique Lvm6.Subfield32.point_xor (Lvm6.Subfield32.point_injOn_N hN) hℓ y c hc) ⟨j,hj⟩

theorem grid_coeffs {ℓ : Nat} (hℓ : ℓ ≤ 16) (P : K[X]) (msg : Nat → K)
    (hp : P = ∑ j ∈ Finset.range (2^ℓ), C (msg j) * novel j) (j : Nat) (hj : j < 2^ℓ) :
    coeffsAt Lvm6.Subfield32.point 16 ℓ 0 (fun i => P.eval (Lvm6.Subfield32.point i)) j = msg j :=
  grid_coeffs_of_values (by decide) hℓ P msg _ hp (fun _ _ => rfl) j hj

/-- Arbitrary degree-bounded inputs have an exact normalized expansion
given by interpolation on the first additive grid. -/
theorem grid_expansion_of_values {N ℓ : Nat} (hN : N ≤ 64) (hℓ : ℓ ≤ N)
    (P : K[X]) (hp : P.natDegree < 2^ℓ) (y : Nat → K)
    (hy : ∀ i < 2^ℓ, y i = P.eval (Lvm6.Subfield32.point i)) :
    P = ∑ j ∈ Finset.range (2^ℓ), C (coeffsAt Lvm6.Subfield32.point N ℓ 0 y j) * novel j := by
  rw [← grid_poly (hℓ.trans hN) (coeffsAt Lvm6.Subfield32.point N ℓ 0 y)]
  let c := coeffsOfValues Lvm6.Subfield32.point N ℓ y
  change P = encPoly Lvm6.Subfield32.point c
  have hk : 2^ℓ ≤ 2^N := Nat.pow_le_pow_right (by decide) hℓ
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.range (2^ℓ)) (v := Lvm6.Subfield32.point)
    (Lvm6.Subfield32.FD.ptK_injOn_range (hℓ.trans hN)) ?_ ?_ fun i hi => ?_
  · rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  · rw [Finset.card_range]; exact mem_degreeLT.1 (encPoly_mem (Lvm6.Subfield32.point_injOn_N hN) hk c)
  · rw [Lvm6.Subfield32.FD.encPoly_eval_K,← hy i (Finset.mem_range.mp hi)]
    exact (coeffs_spec Lvm6.Subfield32.point_xor (Lvm6.Subfield32.point_injOn_N hN) hℓ y (Finset.mem_range.mp hi)).symm

theorem grid_expansion {ℓ : Nat} (hℓ : ℓ ≤ 16) (P : K[X]) (hp : P.natDegree < 2^ℓ) :
    P = ∑ j ∈ Finset.range (2^ℓ),
      C (coeffsAt Lvm6.Subfield32.point 16 ℓ 0 (fun i => P.eval (Lvm6.Subfield32.point i)) j) * novel j :=
  grid_expansion_of_values (by decide) hℓ P hp _ (fun _ _ => rfl)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Run the inverse additive transform in place using the existing
16-column table. A is the start of the row of evaluation values. -/
def butterfly (ℓ tb A : Nat) : XIR :=
  .seq (.blk [.const rA0 (toWord A)]) (bflyNIR 16 ℓ tb)

theorem butterfly_static (ℓ tb A : Nat) (hl : ℓ ≤ 16) :
    WF (butterfly ℓ tb A) ∧ NoLoopT (butterfly ℓ tb A) ∧ hasOut (butterfly ℓ tb A) = false ∧
    sizeIR (butterfly ℓ tb A) = 122 ∧
    (∀ t, cost (butterfly ℓ tb A) t = 16+ℓ*(291*2^(ℓ-1)+23)) ∧
    ∀ z, 202 < z → ¬ Writes (butterfly ℓ tb A) z := by
  refine ⟨⟨by simp [WF,Prim.dst,rA0],wf_bflyNIR ..⟩,
    ⟨by simp [NoLoopT],noLoopT_bflyNIR ..⟩,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · intro t
    have he : 2^(ℓ-1) < (2:Nat)^64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [butterfly,cost,cost_bflyNIR 16 ℓ tb t (by decide) he (by omega)]
    simp [cost,blkSteps]; omega
  · intro z hz
    exact not_or.mpr ⟨by simp [Writes,Prim.dst,rA0]; omega,
      Lvm6.FD.bflyNIR_nw_hi 16 ℓ tb (by omega)⟩

theorem butterfly_sem (ℓ tb A : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    {Y : Nat → BF64} (hl : ℓ ≤ 16) (htb : regs ≤ tb) (hdisj : tb+16*16 ≤ A)
    (hb : A+2^ℓ ≤ XB.mem6B) (hz : XB.mem6B ≤ s.M.size)
    (hW : ∀ v < 16, ∀ i < 16, rdK s.M (tb+16*v+i) = (wRow Lvm6.Subfield32.point 16 v).getD i 0)
    (hY : ∀ i < 2^ℓ, rdK s.M (A+i) = Y i) :
    let t := semXIR I (butterfly ℓ tb A) s
    Inv t.M ∧ (∀ i < 2^ℓ, rdK t.M (A+i) = coeffsAt Lvm6.Subfield32.point 16 ℓ 0 Y i) ∧
    (∀ z, regs ≤ z → (z < A ∨ A+2^ℓ ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  let u := semXIR I (.blk [.const rA0 (toWord A)]) s
  have hu : Inv u.M := inv_sem I (by simp [WF,Prim.dst,rA0]) hs
  have hsize : u.M.size = s.M.size := size_sem I _ s
  have he : rd u.M rA0 = toWord A ∧ ∀ z, z ≠ rA0 → rd u.M z = rd s.M z := by
    unfold u
    rw [kc_blk_rd (by simp [Prim.dst,rA0]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h; simp [h]
  have heap (z : Nat) (h : regs ≤ z) : rd u.M z = rd s.M z :=
    he.2 z (by unfold regs at h; unfold rA0; omega)
  have bound : XB.mem6B < 2^64 := by decide
  have limit : A < 2^64 := (Nat.le_add_right A (2^ℓ)).trans_lt (hb.trans_lt bound)
  obtain ⟨ht,hf,hi⟩ := Lvm6.Subfield32.NTT.bflyNIR_sem I u hu (N := 16) (Y := Y) (A := A) (tb := tb)
    (by decide) hl (by omega) (by omega) (by omega) htb (by omega) (.inl hdisj) he.1
    (fun v hv i hi => (congrArg wK (heap _ (by omega))).trans (hW v hv i hi))
    (fun i hi => (congrArg wK (heap _ (by omega))).trans (hY i hi))
  obtain ⟨hw,_,_,_,_,hn⟩ := butterfly_static ℓ tb A hl
  exact ⟨hi,fun i h => (ht i h).trans (bflyRun_eq Lvm6.Subfield32.point 16 0 ℓ Y h),
    fun z hr ho => (hf z hr ho).trans (heap z hr),
    frame I _ s hw hs 209 (by decide) (hn 209 (by decide))⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir
open Samples (degree width)
open Decoder (destination)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def bits (l : Fin 3) : Nat := if l = 0 then 16 else if l = 1 then 12 else 8
def dim (l : Fin 3) := 2^bits l
def buffer (l : Fin 3) := 2^33+2^28+l.val*2^20
def slot (l : Fin 3) (k : Nat) := buffer l+k*dim l
def HasTable (M : Mem) := ∀ v < 16, ∀ i < 16,
  rdK M (tableBase+16*v+i) = (wRow Lvm6.Subfield32.point 16 v).getD i 0

theorem limits (l : Fin 3) :
    bits l ≤ 16 ∧ dim l ≤ degree l+1 ∧ degree l+1 < 2^64 ∧
    regs ≤ destination l 0 ∧ destination l (width l) ≤ tableBase ∧
    tableBase+256 ≤ buffer l ∧ slot l (width l) < XB.mem6B := by
  fin_cases l <;> decide

theorem slot_mono (l : Fin 3) {i j : Nat} (h : i ≤ j) :
    slot l i ≤ slot l j := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem slot_step (l : Fin 3) (k : Nat) : slot l (k+1) = slot l k + dim l := by
  unfold slot; rw [Nat.succ_mul,Nat.add_assoc]

def convert (l : Fin 3) (k : Nat) : XIR :=
  .seq (grid (destination l k) (degree l+1) (slot l k) (dim l))
    (butterfly (bits l) tableBase (slot l k))

def conversionCost (l : Fin 3) :=
  31+dim l*(1902+24*(degree l+1))+bits l*(291*2^(bits l-1)+23)

theorem convert_static (l : Fin 3) (k : Nat) :
    WF (convert l k) ∧ NoLoopT (convert l k) ∧ hasOut (convert l k) = false ∧
    sizeIR (convert l k) = 2064 ∧ (∀ t, cost (convert l k) t = conversionCost l) ∧
    ∀ z, 202 < z → ¬ Writes (convert l k) z := by
  obtain ⟨hl,hm,hn,_⟩ := limits l
  obtain ⟨aw,al,ao,az,ac,af⟩ := grid_static (destination l k) _ (slot l k) _ hn (hm.trans_lt hn)
  obtain ⟨hw,hh,ho,hz,hc,hf⟩ := butterfly_static _ tableBase (slot l k) hl
  refine ⟨⟨aw,hw⟩,⟨al,hh⟩,?_,?_,?_,?_⟩
  · simp [convert,hasOut,ao,ho]
  · rw [convert,sizeIR,az,hz]
  · intro t; rw [convert,cost,ac,hc,conversionCost]; omega
  · intro z h; exact not_or.mpr ⟨af z (by omega),hf z h⟩

theorem convert_sem (l : Fin 3) (k : Nat) (hk : k < width l)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hw : HasTable s.M) (P : K[X]) (hd : P.natDegree ≤ degree l)
    (hc : ∀ j ≤ degree l, rdK s.M (destination l k+j) = P.coeff j) :
    let t := semXIR I (convert l k) s
    Inv t.M ∧ (∀ i < dim l, rdK t.M (slot l k+i) =
      coeffsAt Lvm6.Subfield32.point 16 (bits l) 0 (fun j => P.eval (Lvm6.Subfield32.point j)) i) ∧
    (∀ z, regs ≤ z → (z < slot l k ∨ slot l (k+1) ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨hl,_,_,hp,hq,ht,he⟩ := limits l
  have ha := hp.trans (Decoder.dest_mono l (Nat.zero_le k))
  have hb := (Decoder.dest_mono l (Nat.succ_le_of_lt hk)).trans hq
  rw [Decoder.dest_step] at hb
  have hbase : buffer l ≤ slot l k := Nat.le_add_right _ _
  have bound := (slot_mono l (Nat.succ_le_of_lt hk)).trans_lt he
  rw [slot_step] at bound
  have lim : XB.mem6B < 2^64 := by decide
  let a := semXIR I (grid (destination l k) (degree l+1) (slot l k) (dim l)) s
  obtain ⟨hi,hy,hf⟩ := grid_sem (destination l k) (degree l+1) (slot l k) (dim l)
    I s hs ha (by omega) (by omega) (by omega) P (by omega) (fun j hj => hc j (by omega))
  have wa : HasTable a.M := by
    intro v hv i hi'
    have low : 189 < tableBase := by decide
    exact (congrArg wK (hf (tableBase+16*v+i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hu,ho,hg,hr⟩ := butterfly_sem (bits l) tableBase (slot l k) I a hi
    (Y := fun j => P.eval (Lvm6.Subfield32.point j)) hl (by decide) (by omega) bound.le size wa hy
  refine ⟨hu,ho,?_,hr.trans (hf 209 (by decide) (.inl (by have := (show 209 < tableBase by decide); omega)))⟩
  intro z hz' h
  rw [slot_step] at h
  exact (hg z hz' h).trans (hf z (by unfold regs at hz'; omega) h)

def transform (l : Fin 3) : Nat → XIR
  | 0 => table
  | k+1 => .seq (transform l k) (convert l k)

theorem transform_static (l : Fin 3) (k : Nat) :
    WF (transform l k) ∧ NoLoopT (transform l k) ∧ hasOut (transform l k) = false ∧
    sizeIR (transform l k) = 3040+2065*k ∧
    (∀ t, cost (transform l k) t = 57176+k*(conversionCost l+1)) ∧
    ∀ z, 202 < z → ¬ Writes (transform l k) z := by
  induction k with
  | zero => simpa [transform] using table_static
  | succ k ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := convert_static l k
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
    · simp [transform,hasOut,ho,ao]
    · rw [transform,sizeIR,hz,az]; omega
    · intro t; rw [transform,cost,hc,ac,Nat.succ_mul]; omega
    · intro z hh; exact not_or.mpr ⟨hf z hh,af z hh⟩

open RowFold (rounds)
open Decoder (Recovered target)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

def Normalized (l : Fin 3) (P : Fin (2^rounds l) → Polynomial E2) (M : Mem) (k : Nat) :=
  ∀ i, i < k → ∀ hi : i < width l, ∀ j < dim l, rdK M (slot l i+j) =
    coeffsAt Lvm6.Subfield32.point 16 (bits l) 0 (fun z => (target l P i hi).eval (Lvm6.Subfield32.point z)) j

theorem transform_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (P : Fin (2^rounds l) → Polynomial E2) (hd : DegLE (degree l) P)
    (h : Recovered l P s.M (width l)) (k : Nat) (hk : k ≤ width l) :
    let t := semXIR I (transform l k) s
    Inv t.M ∧ HasTable t.M ∧ Normalized l P t.M k ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (z < tableBase ∨ slot l k ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨_,_,_,hp,hq,ht,_⟩ := limits l
  induction k with
  | zero =>
    obtain ⟨hi,hw,hf,hr⟩ := table_sem I s hs hz
    refine ⟨hi,hw,fun _ hj => False.elim (by omega),hr,?_⟩
    intro z hz' ho
    simp [slot] at ho
    exact hf z hz' (by omega)
  | succ k ih =>
    let a := semXIR I (transform l k) s
    obtain ⟨hi,hw,he,hr,hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
    have low := hp.trans (Decoder.dest_mono l (Nat.zero_le k))
    have high := (Decoder.dest_mono l hk).trans hq
    rw [Decoder.dest_step] at high
    have coeff (j : Nat) (hj : j ≤ degree l) :
        rdK a.M (destination l k+j) = (target l P k hk).coeff j :=
      (congrArg wK (hf (destination l k+j) (by omega) (.inl (by omega)))).trans (h k hk hk j hj)
    have deg : (target l P k hk).natDegree ≤ degree l :=
      (Solver.component_deg _ _).trans (hd _)
    obtain ⟨hu,ho,hg,hx⟩ := convert_sem l k hk I a hi size hw _ deg coeff
    have hb : buffer l ≤ slot l k := Nat.le_add_right _ _
    rw [transform,semXIR_seq]
    refine ⟨hu,?_,?_,hx.trans hr,?_⟩
    · intro v hv i hi'
      have hl : regs ≤ tableBase := by decide
      exact (congrArg wK (hg (tableBase+16*v+i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
    · intro i hik hi' j hj
      by_cases eq : i = k
      · subst i; exact ho j hj
      · have prior := slot_mono l (show i+1 ≤ k by omega)
        rw [slot_step] at prior
        have lo : regs ≤ buffer l := by fin_cases l <;> decide
        have hl : buffer l ≤ slot l i := Nat.le_add_right _ _
        exact (congrArg wK (hg (slot l i+j) (by omega) (.inl (by omega)))).trans
          (he i (by omega) hi' j hj)
    · intro z hz' h'
      have hstep : slot l k ≤ slot l (k+1) := slot_mono l (Nat.le_succ k)
      exact (hg z hz' (by omega)).trans (hf z hz' (by omega))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Lvm6.Subfield32.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds Ready)
open Samples (degree width received)
open Decoder (target recoverLevel)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def restore (l : Fin 3) : XIR := .seq (recoverLevel l) (transform l (width l))

theorem restore_static (l : Fin 3) :
    WF (restore l) ∧ NoLoopT (restore l) ∧ hasOut (restore l) = false := by
  obtain ⟨hw,hl,ho⟩ := Decoder.level_static l
  obtain ⟨aw,al,ao,_⟩ := transform_static l (width l)
  exact ⟨⟨hw,aw⟩,⟨hl,al⟩,by simp [restore,hasOut,ho,ao]⟩

theorem restore_budget (t : Nat) :
    cost (restore 0) t + cost (restore 1) t + cost (restore 2) t ≤ 71137752184460 ∧
    sizeIR (restore 0) + sizeIR (restore 1) + sizeIR (restore 2) ≤ 209697 := by
  obtain ⟨ha,hb⟩ := Decoder.level_budget t
  obtain ⟨_,_,_,a,b,_⟩ := transform_static 0 (width 0)
  obtain ⟨_,_,_,c,d,_⟩ := transform_static 1 (width 1)
  obtain ⟨_,_,_,e,f,_⟩ := transform_static 2 (width 2)
  have f0 : cost (transform 0 (width 0)) t = 206731797112 := b t
  have f1 : cost (transform 1 (width 1)) t = 13375702488 := d t
  have f2 : cost (transform 2 (width 2)) t = 76298840 := f t
  have s0 : sizeIR (transform 0 (width 0)) = 7170 := a
  have s1 : sizeIR (transform 1 (width 1)) = 69120 := c
  have s2 : sizeIR (transform 2 (width 2)) = 69120 := e
  simp only [restore,sizeIR,cost]; omega

theorem transform_ready {c : Digest} {π : Proof} {L : Log} {s v : St} (l : Fin 3)
    (h : Ready c π L s) (hv : Inv v.M) (size : v.M.size = s.M.size)
    (offset : rd v.M 209 = rd s.M 209)
    (keep : ∀ z, regs ≤ z → (z < tableBase ∨ slot l (width l) ≤ z) → rd v.M z = rd s.M z) :
    Ready c π L v := by
  have hb := (limits l).2.2.2.2.2.2
  refine ⟨hv,size.symm ▸ h.size,offset.trans h.offset,?_,?_⟩
  · have eq : (fun k => rd v.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact keep _ (by unfold regs XB.mem6B; omega) (.inr (by omega))
    rw [eq]; exact h.sorted
  · intro a i
    rw [← h.points a i]
    have hn : Roots.height a ≤ 24 := by fin_cases a <;> decide
    have hs := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨ha,hb',_⟩ := DomainLog.slot_bounds a.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (a.val+1) ≤ tableBase := by
      unfold DomainLog.base tableBase; have := a.isLt; omega
    unfold DomainLog.point
    rw [keep _ (by omega) (.inl (by omega)),keep _ (by omega) (.inl (by omega))]

/-- The decoder reads only the normalized grid. Higher polynomial terms
need not vanish as polynomials to yield the same consumed coefficients. -/
noncomputable def gridRead (l : Fin 3) (P : Fin (2^rounds l) → E2[X]) (k j : Nat) : K :=
  if hk : k < width l then
    coeffsAt Lvm6.Subfield32.point 16 (bits l) 0
      (fun z => (target l P k hk).eval (Lvm6.Subfield32.point z)) j
  else 0

def Message (l : Fin 3) (P : Fin (2^rounds l) → E2[X]) (msg : Nat → Nat → K) :=
  ∀ k < width l, ∀ j < dim l, gridRead l P k j = msg k j

theorem grid_exists (l : Fin 3) (P : Fin (2^rounds l) → E2[X]) :
    ∃ msg, Message l P msg := ⟨gridRead l P,fun _ _ _ _ => rfl⟩

def Delivered (l : Fin 3) (M : Mem) (msg : Nat → Nat → K) :=
  ∀ k < width l, ∀ j < dim l, rdK M (slot l k+j) = msg k j

theorem delivered {l : Fin 3} {P : Fin (2^rounds l) → Polynomial E2}
    {M : Mem} {msg : Nat → Nat → K} (h : Normalized l P M (width l)) (hm : Message l P msg) :
    Delivered l M msg := by
  intro k hk j hj
  have he := hm k hk j hj
  rw [gridRead,dite_eq_left hk] at he
  exact (h k hk hk j hj).trans he

theorem restore_sem (vk c : Digest) (π : Proof) (log : Log) (front : Wire.Front)
    (hd : Wire.decode vk c π = some front) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π log)
    (s : St) (h : Ready c π log s) (l : Fin 3) (rs : List Lvm6.V.RndF)
    (T : Polynomial E2) (hc : RowFold.Challenges l rs s.M) (ht : RowFold.Table l T s.M)
    (P : Fin (2^rounds l) → Polynomial E2) (hp : DegLE (degree l) P)
    (msg : Nat → Nat → K) (hm : Message l P msg) :
    let ok := Samples.picked l rs T log front s.M
    let x := Rows.coordWord (l := l) s.M
    let xs := List.finRange (2^Roots.height l)
    let ys := Select.pick x ok xs (Rows.quota l)
    let v := semXIR (crTape c π log) (restore l) s
    Rows.quota l ≤ ((xs.filter ok).toFinset.image x).card →
    ∀ bad : Finset (Fin ys.length), bad.card ≤ rounds l →
    (∀ i, i ∉ bad → ∀ a, (P a).eval (algebraMap K E2 (wK (x (ys.get i)))) =
      received log front ys a i) →
    Ready c π log v ∧ Delivered l v.M msg := by
  intro ok x xs ys v enough bad small good
  let I := crTape c π log
  let u := semXIR I (recoverLevel l) s
  obtain ⟨hu,hr⟩ := Decoder.level_sem vk c π log front hd hlen dom s h l rs T hc ht P hp enough bad small good
  obtain ⟨hv,_,out,off,keep⟩ := transform_sem l I u hu.inv hu.size P hp hr _ le_rfl
  exact ⟨transform_ready l hu hv (size_sem I (transform l (width l)) u) off keep,delivered out hm⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Polynomial Lvm6.Subfield32.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- At level zero the component projection reads the real limb, which
is a left inverse to the scalar embedding on every coefficient. -/
theorem project_base (k : Nat) (P : K[X]) :
    Solver.component (Samples.project 0 k) (P.map (algebraMap K E2)) = P := by
  ext j
  rw [Solver.component_coeff,Polynomial.coeff_map]
  simp [Samples.project]

/-- Recover exactly the normalized coefficients of stack slots 30 and 31. -/
theorem child_target (q : Stack) (P : Fin (2^RowFold.rounds 0) → Polynomial E2)
    (hp : ∀ a, P a = ∑ i ∈ Finset.range 65536,
      C (algebraMap K E2 (wK (stW q (a.val*65536+i)))) * (novel i).map (algebraMap K E2))
    (k : Nat) (hk : k < Samples.width 0) :
    Decoder.target 0 P k hk =
      ∑ i ∈ Finset.range 65536, C (wK (stW q ((30+k)*65536+i))) * novel i := by
  rw [Decoder.target,hp]
  refine Eq.trans ?_ (project_base k _)
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_C,Samples.laneIndex,ite_true]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Two consecutive half-slots hold the signed children. -/
def childSource : Nat := 2^33+2^28
def childDest : Nat := colB6 + 30*XB.halfStrideB
def installStart : XIR := .blk [.const 199 (toWord childSource),.const 200 (toWord childDest),
  .const 197 (toWord 131072)]
def installBody : XIR := .seq (.load 198 199) (.seq (.store 200 198) (.seq (inc 199) (inc 200)))
def installChildren : XIR := .seq installStart (.loopK 196 197 (toWord 131072) installBody)

theorem install_static :
    WF installChildren ∧ NoLoopT installChildren ∧ hasOut installChildren = false ∧
    sizeIR installChildren = 28 ∧ (∀ t, cost installChildren t = 1703950) ∧
    ∀ z, 202 < z → ¬ Writes installChildren z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [installChildren,installStart,installBody,inc,WF,Writes,Prim.dst,regs,cTmp]
  · simp [installChildren,installStart,installBody,inc,NoLoopT]
  · rfl
  · rfl
  · intro t
    simp [installChildren,installStart,installBody,inc,cost,blkSteps,
      toNat_toWord (by decide : 131072 < 2^64)]
  · intro z hz
    simp [installChildren,installStart,installBody,inc,Writes,Prim.dst,cTmp]; omega

structure Installing (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  src : rd s.M 199 = toWord (childSource+j)
  dst : rd s.M 200 = toWord (childDest+j)
  written : ∀ i < j, rd s.M (childDest+i) = rd M (childSource+i)
  keep : ∀ z, regs ≤ z → (z < childDest ∨ childDest+j ≤ z) → rd s.M z = rd M z

theorem install_entry (M : Mem) (t : St) (ht : Inv t.M) (hsize : t.M.size = M.size)
    (ha : rd t.M 199 = toWord childSource) (hb : rd t.M 200 = toWord childDest)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd M z) :
    Installing M 0 ⟨entryK 196 197 (toWord 131072) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hsize]
  · rw [entryK_frame _ (by decide) (by decide)]; exact ha
  · rw [entryK_frame _ (by decide) (by decide)]; exact hb
  · intro z hz _
    rw [entryK_frame _ (by unfold regs at hz; omega) (by unfold regs at hz; unfold cTmp; omega)]
    exact hf z hz

theorem install_start (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I installStart s
    Inv t.M ∧ rd t.M 197 = toWord 131072 ∧
    Installing s.M 0 ⟨entryK 196 197 (toWord 131072) t.M,t.o⟩ := by
  let t := semXIR I installStart s
  have ht : Inv t.M := inv_sem I (by simp [installStart,WF,Prim.dst]) hs
  have he : rd t.M 199 = toWord childSource ∧ rd t.M 200 = toWord childDest ∧
      rd t.M 197 = toWord 131072 := by
    unfold t installStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  exact ⟨ht,he.2.2,install_entry s.M t ht (size_sem I installStart s) he.1 he.2.1
    (hframe I installStart s (by simp [installStart,Lo,Prim.dst,regs]))⟩

theorem install_step (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < 131072) (h : Installing M j s) :
    Installing M (j+1) (decS 196 (semXIR I installBody s)) := by
  have hl : regs ≤ childDest := by decide
  have hm : childDest+131072 ≤ childSource := by decide
  have hb : childSource+131072 < XB.mem6B := by decide
  have hh : XB.mem6B < 2^64 := by decide
  let a := semXIR I (.load 198 199) s
  let b := semXIR I (.store 200 198) a
  let c := semXIR I (inc 199) b
  obtain ⟨ea,fa,ia⟩ := load_sem I s h.inv (d := 198) (by decide) (by decide) h.src (by omega)
  have size : a.M.size = M.size := (size_sem I (.load 198 199) s).trans h.size
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 198) (by decide) (by decide)
    ((fa 200 (by decide)).trans h.dst) (Nat.le_add_right_of_le hl) (by omega) (by omega)
  have old := h.keep (childSource+j) (Nat.le_add_right_of_le (by decide : regs ≤ childSource))
    (.inr (Nat.le_trans (Nat.add_le_add_right (by decide : childDest ≤ childSource) j) le_rfl))
  unfold regs at hl
  obtain ⟨ic,ec,fc⟩ := inc_sem I b ib (by decide) (by decide)
    ((fb 199 (by omega) (by decide)).trans ((fa 199 (by decide)).trans h.src))
  obtain ⟨it,et,ft⟩ := inc_sem I c ic (by decide) (by decide)
    ((fc 200 (by decide)).trans ((fb 200 (by omega) (by decide)).trans
      ((fa 200 (by decide)).trans h.dst)))
  let t := decS 196 (semXIR I (inc 200) c)
  have keep (z : Nat) (hr : regs ≤ z) : rd t.M z = rd b.M z := by
    unfold regs at hr
    exact (rd_decS (by omega) _).trans ((ft z (by omega)).trans (fc z (by omega)))
  have same (z : Nat) (hr : regs ≤ z) (ne : z ≠ childDest+j) : rd t.M z = rd s.M z := by
    refine (keep z hr).trans ?_
    unfold regs at hr
    exact (fb z ne (by unfold cTmp; omega)).trans (fa z (by omega))
  rw [installBody,semXIR_seq,semXIR_seq,semXIR_seq]
  refine ⟨inv_decS it (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),ft _ (by decide),ec,Nat.add_assoc]
  · rw [rd_decS (by decide),et,Nat.add_assoc]
  · intro i hi
    have hr : regs ≤ childDest+i := by unfold regs; omega
    by_cases eq : i = j
    · subst i; exact (keep _ hr).trans (eb.trans (ea.trans old))
    · exact (same _ hr (by omega)).trans (h.written i (by omega))
  · intro z hr ho
    exact (same z hr (by omega)).trans (h.keep z hr (by omega))

theorem install_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I installChildren s
    Inv t.M ∧ (∀ j < 131072, rd t.M (childDest+j) = rd s.M (childSource+j)) ∧
    (∀ z, regs ≤ z → (z < childDest ∨ childDest+131072 ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨ht,hn,h0⟩ := install_start I s hs
  have he := loopK_run I (c := 196) (n := 197) installBody (Installing s.M)
    _ ht (by decide) (by decide) (by decide) hn (by decide) h0 (install_step I s.M hz)
  obtain ⟨hw,_,_,_,_,hf⟩ := install_static
  exact ⟨he.inv,he.written,he.keep,frame I _ s hw hs 209 (by decide) (hf 209 (by decide))⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Lvm6.Subfield32.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds Ready)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def childMessage (q : Stack) (k i : Nat) : K := wK (stW q ((30+k)*65536+i))

noncomputable def stackPoly (q : Stack) (a : Fin (2^rounds 0)) : Polynomial E2 :=
  ∑ i ∈ Finset.range 65536,
    C (algebraMap K E2 (wK (stW q (a.val*65536+i)))) * (novel i).map (algebraMap K E2)

theorem stack_degree (q : Stack) : DegLE (Samples.degree 0) (stackPoly q) := by
  intro a
  unfold stackPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have h := Finset.mem_range.mp hj
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_map,natDegree_novel (by omega)]
  exact h.le.trans (by decide)

theorem stack_message (q : Stack) : Message 0 (stackPoly q) (childMessage q) :=
  by
    intro k hk j hj
    rw [gridRead,dite_eq_left hk]
    exact grid_coeffs (limits 0).1 _ _ (child_target q (stackPoly q) (fun _ => rfl) k hk) j hj

theorem child_words (q : Stack) {M : Mem} (h : Delivered 0 M (childMessage q)) (j : Nat)
    (hj : j < 131072) : rd M (childSource+j) = stW q (30*65536+j) := by
  have lane (k i : Nat) (hk : k < 2) (hi : i < 65536) :
      rd M (childSource+k*65536+i) = stW q ((30+k)*65536+i) :=
    wK_inj.mp (h k hk i hi)
  by_cases lo : j < 65536
  · exact lane 0 j (by decide) lo
  · have eq := lane 1 (j-65536) (by decide) (by omega)
    rw [show childSource+1*65536+(j-65536) = childSource+j by omega,
      show (30+1)*65536+(j-65536) = 30*65536+j by omega] at eq
    exact eq

theorem install_children (q : Stack) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (h : Delivered 0 s.M (childMessage q)) :
    Wire.ChildrenAt (semXIR I installChildren s).M q := by
  obtain ⟨_,out,_,_⟩ := install_sem I s hs hz
  intro j hj hj'
  unfold XB.halfStrideB at hj hj'
  have eq := (out (j-30*65536) (by omega)).trans (child_words q h _ (by omega))
  unfold childDest XB.halfStrideB at eq
  rw [show colB6+30*65536+(j-30*65536) = colB6+j by omega,
    show 30*65536+(j-30*65536) = j by omega] at eq
  exact eq

def finishChildren : XIR := .seq (restore 0) installChildren

theorem finish_static : WF finishChildren ∧ NoLoopT finishChildren ∧ hasOut finishChildren = false := by
  obtain ⟨hw,hl,ho⟩ := restore_static 0
  obtain ⟨aw,al,ao,_⟩ := install_static
  exact ⟨⟨hw,aw⟩,⟨hl,al⟩,by simp [finishChildren,hasOut,ho,ao]⟩

theorem children_budget (t : Nat) :
    cost (restore 2) t + cost (restore 1) t + cost finishChildren t ≤ 71137753888411 ∧
    sizeIR (restore 2) + sizeIR (restore 1) + sizeIR finishChildren ≤ 209726 := by
  obtain ⟨ha,hb⟩ := restore_budget t
  obtain ⟨_,_,_,hz,hc,_⟩ := install_static
  simp only [finishChildren,cost,sizeIR,hz,hc]; omega

theorem finish_sem (vk c : Digest) (π : Proof) (log : Log) (front : Wire.Front)
    (hd : Wire.decode vk c π = some front) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π log)
    (s : St) (h : Ready c π log s) (rs : List Lvm6.V.RndF)
    (T : Polynomial E2) (hc : RowFold.Challenges 0 rs s.M) (ht : RowFold.Table 0 T s.M) (q : Stack) :
    let ok := Samples.picked 0 rs T log front s.M
    let x := Rows.coordWord (l := 0) s.M
    let xs := List.finRange (2^Roots.height 0)
    let ys := Select.pick x ok xs (Rows.quota 0)
    let v := semXIR (crTape c π log) finishChildren s
    Rows.quota 0 ≤ ((xs.filter ok).toFinset.image x).card →
    ∀ bad : Finset (Fin ys.length), bad.card ≤ 6 →
    (∀ i, i ∉ bad → ∀ a, (stackPoly q a).eval (algebraMap K E2 (wK (x (ys.get i)))) =
      Samples.received log front ys a i) →
    Wire.ChildrenAt v.M q := by
  intro ok x xs ys v enough bad small good
  let I := crTape c π log
  let u := semXIR I (restore 0) s
  obtain ⟨hu,out⟩ := restore_sem vk c π log front hd hlen dom s h 0 rs T hc ht
    (stackPoly q) (stack_degree q) (childMessage q) (stack_message q) enough bad small good
  exact install_children q I u hu.inv hu.size out

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds Ready)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def body (prep : Fin 3 → XIR) : XIR :=
  .seq (prep 2) (.seq (restore 2) (.seq (prep 1) (.seq (restore 1) (.seq (prep 0) finishChildren))))

/-- Preparations may scan the variable-length log. The bound is required
even on malformed proofs and from any sufficiently large invariant state. -/
def SafeRun (x : XIR) : Prop :=
  ∀ (c : Digest) (π : Proof) (log : Log) (s : St), W.InDomW c π log → Inv s.M →
    XB.mem6B ≤ s.M.size → BoundsOk (crTape c π log) (extractorInput c π log).length x s

theorem SafeRun.fixed {x : XIR} (h : NoLoopT x) : SafeRun x :=
  fun _ _ _ _ _ _ _ => boundsOk_of_noLoopT' h _

theorem SafeRun.seq {x y : XIR} (hx : SafeRun x) (hw : WF x) (hy : SafeRun y) :
    SafeRun (.seq x y) := by
  intro c π log s hd hs hz
  exact ⟨hx c π log s hd hs hz,hy c π log _ hd (inv_sem _ hw hs) (by rw [size_sem]; exact hz)⟩

structure PrepOk (prep : Fin 3 → XIR) : Prop where
  wf : ∀ l, WF (prep l)
  silent : ∀ l, hasOut (prep l) = false
  safe : ∀ l, SafeRun (prep l)
  size : sizeIR (prep 2) + sizeIR (prep 1) + sizeIR (prep 0) ≤ 300000
  steps : ∀ t, cost (prep 2) t + cost (prep 1) t + cost (prep 0) t ≤ 2000000000 + 5534*t

theorem body_ok {prep : Fin 3 → XIR} (h : PrepOk prep) : Index.BodyOk (body prep) := by
  obtain ⟨a,b,c⟩ := restore_static 2
  obtain ⟨d,e,f⟩ := restore_static 1
  obtain ⟨g,i,j⟩ := finish_static
  have safe : SafeRun (body prep) :=
    (h.safe 2).seq (h.wf 2) ((SafeRun.fixed b).seq a
      ((h.safe 1).seq (h.wf 1) ((SafeRun.fixed e).seq d ((h.safe 0).seq (h.wf 0) (SafeRun.fixed i)))))
  refine ⟨⟨h.wf _,a,h.wf _,d,h.wf _,g⟩,?_,?_,?_,?_⟩
  · simp only [body,hasOut,h.silent,c,f,j,Bool.false_or]
  · intro c π log s hd hs hz
    exact safe c π log _ hd (inv_sem _ Index.prefix_static.1 hs)
      (by rw [size_sem]; exact le_trans (Nat.le_add_right _ _) hz)
  · intro t
    have := (children_budget t).1
    have hh := h.steps t
    simp only [body,cost]; omega
  · have := (children_budget 0).2
    have hh := h.size
    simp only [body,sizeIR]; omega

def Matches (l : Fin 3) (front : Wire.Front) (log : Log) (M : Mem)
    (P : Fin (2^rounds l) → Polynomial E2) : Prop :=
  ∃ (rs : List Lvm6.V.RndF) (T : Polynomial E2),
    RowFold.Challenges l rs M ∧ RowFold.Table l T M ∧
    let ok := Samples.picked l rs T log front M
    let x := Rows.coordWord (l := l) M
    let xs := List.finRange (2^Roots.height l)
    let ys := Select.pick x ok xs (Rows.quota l)
    Rows.quota l ≤ ((xs.filter ok).toFinset.image x).card ∧
    ∃ bad : Finset (Fin ys.length), bad.card ≤ rounds l ∧
      ∀ i, i ∉ bad → ∀ a, (P a).eval (algebraMap K E2 (wK (x (ys.get i)))) =
        Samples.received log front ys a i

def Stage (l : Fin 3) (front : Wire.Front) (log : Log) (M : Mem) (msg : Nat → Nat → K) :=
  ∃ P, DegLE (Samples.degree l) P ∧ Message l P msg ∧ Matches l front log M P

theorem run_stage {vk c : Digest} {π : Proof} {log : Log} {front : Wire.Front}
    (hd : Wire.decode vk c π = some front) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π log)
    {s : St} (h : Ready c π log s) {l : Fin 3} {msg : Nat → Nat → K}
    (stage : Stage l front log s.M msg) :
    let v := semXIR (crTape c π log) (restore l) s
    Ready c π log v ∧ Delivered l v.M msg := by
  obtain ⟨P,hp,hm,rs,T,hc,ht,enough,bad,small,good⟩ := stage
  exact restore_sem vk c π log front hd hlen dom s h l rs T hc ht P hp msg hm enough bad small good

/-- Each preparation step consumes only what the preceding stage proves. -/
theorem recovered_of_stages (vk c : Digest) (π : Proof) (log : Log) (front : Wire.Front)
    (hd : Wire.decode vk c π = some front) (hlen : 12082 ≤ π.size)
    (hn : (log.map Prod.fst).Nodup) (prep : Fin 3 → XIR)
    (q : Stack) (x : Hdr) (hx : x.n.toNat = 131072) (hc : x.c' = Wire.digest π 35)
    (hh : x.h = Wire.digest π 3) (hr : Rel (Wire.probe.acc vk) c (XB.witOfB x q))
    (top mid : Nat → Nat → K)
    (start : ∀ s, W.InDomW c π log → Ready c π log s →
      let u := semXIR (crTape c π log) (prep 2) s
      Ready c π log u ∧ Stage 2 front log u.M top)
    (next : ∀ s, W.InDomW c π log → Ready c π log s → Delivered 2 s.M top →
      let u := semXIR (crTape c π log) (prep 1) s
      Ready c π log u ∧ Stage 1 front log u.M mid)
    (last : ∀ s, W.InDomW c π log → Ready c π log s → Delivered 1 s.M mid →
      let u := semXIR (crTape c π log) (prep 0) s
      Ready c π log u ∧ Matches 0 front log u.M (stackPoly q)) :
    Wire.Recovered (DomainLog.recovery (Index.indexed (body prep))) vk c π log := by
  refine ⟨q,x,hx,hc,hh,hr,?_⟩
  intro dom
  obtain ⟨r2,m2⟩ := start _ dom (RowFold.ready_prefix c π log dom hn)
  obtain ⟨s2,o2⟩ := run_stage hd hlen dom r2 m2
  obtain ⟨r1,m1⟩ := next _ dom s2 o2
  obtain ⟨s1,o1⟩ := run_stage hd hlen dom r1 m1
  obtain ⟨r0,rs,T,hs,ht,enough,bad,small,good⟩ := last _ dom s1 o1
  exact finish_sem vk c π log front hd hlen dom _ r0 rs T hs ht q enough bad small good

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis.Zero
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Clear a contiguous scratch span before accumulating a conversion stage. -/
def clearStart (p n : Nat) : XIR := .blk [
  .const 32 0,.const 33 (toWord p),.const 34 (toWord n)]
def clearBody : XIR := .seq (.store 33 32) (inc 33)
def clearTarget (p n : Nat) : XIR :=
  .seq (clearStart p n) (.loopK 35 34 (toWord n) clearBody)

theorem clearTarget_static (p n : Nat) (hb : n < 2^64) :
    WF (clearTarget p n) ∧ NoLoopT (clearTarget p n) ∧ hasOut (clearTarget p n) = false ∧
    sizeIR (clearTarget p n) = 24 ∧ (∀ t, cost (clearTarget p n) t = 14+9*n) ∧
    ∀ z, 35 < z → ¬ Writes (clearTarget p n) z := by
  simp [clearTarget,clearStart,clearBody,inc,WF,Writes,Prim.dst,regs,cTmp,NoLoopT,hasOut,
    sizeIR,cost,blkSteps,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

structure Clearing (p : Nat) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  zero : rd s.M 32 = 0
  ptr : rd s.M 33 = toWord (p+j)
  written : ∀ i < j, rd s.M (p+i) = 0
  keep : ∀ z, 35 < z → (z < p ∨ p+j ≤ z) → rd s.M z = rd M z

theorem clear_entry (p n : Nat) (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (ha : rd t.M 32 = 0) (hb : rd t.M 33 = toWord p)
    (hf : ∀ z, 35 < z → rd t.M z = rd M z) :
    Clearing p M 0 ⟨entryK 35 34 (toWord n) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact ha
  · rw [entryK_frame _ (by decide) (by decide)]; exact hb
  · intro z h _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z h

theorem clear_start (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (clearStart p n) s
    Inv t.M ∧ rd t.M 34 = toWord n ∧
    Clearing p s.M 0 ⟨entryK 35 34 (toWord n) t.M,t.o⟩ := by
  let t := semXIR I (clearStart p n) s
  have ht : Inv t.M := inv_sem I (by simp [clearStart,WF,Prim.dst]) hs
  have he : rd t.M 32 = 0 ∧ rd t.M 33 = toWord p ∧
      rd t.M 34 = toWord n ∧ ∀ z, 35 < z → rd t.M z = rd s.M z := by
    unfold t clearStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h
    simp [show z ≠ 32 by omega,show z ≠ 33 by omega,show z ≠ 34 by omega]
  exact ⟨ht,he.2.2.1,clear_entry p n s.M t ht (size_sem I (clearStart p n) s)
    he.1 he.2.1 he.2.2.2⟩

theorem clear_step (p n : Nat) (hl : regs ≤ p) (hb : p+n ≤ XB.mem6B) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < n) (h : Clearing p M j s) :
    Clearing p M (j+1) (decS 35 (semXIR I clearBody s)) := by
  have hh : XB.mem6B < 2^64 := by decide
  have size := h.size
  let a := semXIR I (.store 33 32) s
  obtain ⟨ea,fa,ia⟩ := store_sem I s h.inv (v := 32) (by decide) (by decide) h.ptr
    (Nat.le_add_right_of_le hl) (by omega) (by omega)
  unfold regs at hl
  obtain ⟨it,et,ft⟩ := inc_sem I a ia (by decide) (by decide)
    ((fa 33 (by omega) (by decide)).trans h.ptr)
  let t := decS 35 (semXIR I (inc 33) a)
  have keep (z : Nat) (hr : 35 < z) : rd t.M z = rd a.M z :=
    (rd_decS (by omega) _).trans (ft z (by omega))
  have same (z : Nat) (hr : 35 < z) (ne : z ≠ p+j) : rd t.M z = rd s.M z :=
    (keep z hr).trans (fa z ne (by unfold cTmp; omega))
  rw [clearBody,semXIR_seq]
  refine ⟨inv_decS it (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),ft _ (by decide),fa _ (by omega) (by decide),h.zero]
  · rw [rd_decS (by decide),et,Nat.add_assoc]
  · intro i hi
    by_cases eq : i = j
    · subst i; exact (keep _ (by omega)).trans (ea.trans h.zero)
    · exact (same _ (by omega) (by omega)).trans (h.written i (by omega))
  · intro z hr ho
    exact (same z hr (by omega)).trans (h.keep z hr (by omega))

theorem clearTarget_words (p n : Nat) (hl : regs ≤ p) (he : p+n ≤ XB.mem6B) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) : Clearing p s.M (n) (semXIR I (clearTarget p n) s) := by
  obtain ⟨ht,hn,h0⟩ := clear_start p n I s hs
  have hb : n < 2^64 := by
    have : XB.mem6B < 2^64 := by decide
    omega
  exact loopK_run I (c := 35) (n := 34) clearBody (Clearing p s.M)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (clear_step p n hl he I s.M hz)

end Lvm6.Balanced.Basis.Zero

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open RowFold (coeffBase terms Table)
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- The Horner table is one of the spans cleared by the same machine loop. -/
def clearTarget (l : Fin 3) : XIR := Zero.clearTarget coeffBase (2*terms l)

theorem clearTarget_static (l : Fin 3) :
    WF (clearTarget l) ∧ NoLoopT (clearTarget l) ∧ hasOut (clearTarget l) = false ∧
    sizeIR (clearTarget l) = 24 ∧ (∀ t, cost (clearTarget l) t = 14+18*terms l) ∧
    ∀ z, 35 < z → ¬ Writes (clearTarget l) z := by
  have hb : 2*terms l < 2^64 := by fin_cases l <;> decide
  simpa only [clearTarget,← Nat.mul_assoc] using Zero.clearTarget_static coeffBase _ hb

theorem clearTarget_words (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) :
    Zero.Clearing coeffBase s.M (2*terms l) (semXIR I (clearTarget l) s) :=
  Zero.clearTarget_words coeffBase (2*terms l) (by decide) (by fin_cases l <;> decide) I s hs hz

theorem clearTarget_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (clearTarget l) s
    Inv t.M ∧ Table l 0 t.M ∧
    (∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*terms l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  have h := clearTarget_words l I s hs hz
  refine ⟨h.inv,⟨?_,?_⟩,fun z hr => h.keep z (by unfold regs at hr; omega),
    h.keep 209 (by decide) (.inl (by decide))⟩
  · rw [Polynomial.natDegree_zero]; fin_cases l <;> decide
  · intro j hj
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [Nat.add_assoc coeffBase,h.written _ (by omega),h.written _ (by omega),Polynomial.coeff_zero]
    rfl

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Subfield32.Whir
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The factor used to normalize the degree 2^v subspace polynomial. -/
def root (v : Nat) : K := vanishingAt v (basisVec v)

theorem root_ne {v : Nat} (hv : v < 64) : root v ≠ 0 :=
  vanishingAt_basisVec_ne_zero hv

/-- The two contributions in the next row of the triangular coefficient
table come from scaling and squaring the preceding row. -/
def weight : Nat → Nat → K
  | 0, d => if d = 0 then 1 else 0
  | v+1, d => weight v d * root v + if d = 0 then 0 else (weight v (d-1))^2

theorem weight_above (v d : Nat) (h : v < d) : weight v d = 0 := by
  induction v generalizing d with
  | zero => simp [weight,show d ≠ 0 by omega]
  | succ v ih =>
    rw [weight,ih d (by omega),ih (d-1) (by omega)]
    simp

theorem weight_top (v : Nat) : weight v v = 1 := by
  induction v with
  | zero => simp [weight]
  | succ v ih => simp [weight,weight_above v (v+1) (by omega),ih]

theorem vanishing_sparse (v : Nat) :
    vanishing v = ∑ d ∈ Finset.range (v+1), C (weight v d) * X^(2^d) := by
  induction v with
  | zero => simp [vanishing_zero,weight]
  | succ v ih =>
    have sq : (vanishing v)^2 =
        ∑ d ∈ Finset.range (v+1+1),
          C (if d = 0 then 0 else (weight v (d-1))^2) * X^(2^d) := by
      rw [Finset.sum_range_succ',← frobenius_def 2,ih,map_sum]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,map_zero,zero_mul,add_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [frobenius_def,mul_pow,← map_pow,← pow_mul,pow_succ (2 : Nat) d]
    have scale : vanishing v * C (root v) =
        ∑ d ∈ Finset.range (v+1+1), C (weight v d * root v) * X^(2^d) := by
      rw [Finset.sum_range_succ,weight_above v (v+1) (by omega),zero_mul,map_zero,zero_mul,add_zero,
        ih,Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul,mul_right_comm]
    rw [vanishing_succ,mul_add,← pow_two,sq,show vanishingAt v (basisVec v) = root v from rfl,
      scale,add_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [weight,map_add,add_mul]

/-- At each merge the scaled row is shared by the real and imaginary limbs. -/
def factor (v d : Nat) : K := weight v d * (root v)⁻¹

theorem normalized_sparse (v : Nat) :
    normVanishing v = ∑ d ∈ Finset.range (v+1), C (factor v d) * X^(2^d) := by
  rw [normVanishing,vanishing_sparse,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [factor,map_mul,← mul_assoc,mul_comm (C (vanishingAt v (basisVec v))⁻¹)]
  rfl

/-- A finite block of normalized coefficients in ascending order. -/
def message (n : Nat) (a : Nat → E2) : E2[X] :=
  ∑ i ∈ Finset.range n, C (a i) * (novel i).map (algebraMap K E2)

theorem message_lt {n : Nat} (hn : 0 < n) (hb : n ≤ 2^64) (a : Nat → E2) :
    (message n a).natDegree < n := by
  have he : (message n a).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have h := Finset.mem_range.mp hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_map,natDegree_novel (h.trans_le hb)]; omega)
  omega

theorem message_join {v : Nat} (hv : v < 64) (a : Nat → E2) :
    message (2^(v+1)) a = message (2^v) a +
      message (2^v) (fun i => a (2^v+i)) * (normVanishing v).map (algebraMap K E2) := by
  unfold message
  rw [pow_succ,mul_two,Finset.sum_range_add,Finset.sum_mul]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Lvm6.Subfield32.X.novel_two_pow_add hv (Finset.mem_range.mp hi),Polynomial.map_mul,mul_assoc]

/-- At stage v both input windows have length 2^v. A shifted high
coefficient is used only when its index lies inside that window. -/
def merge (v : Nat) (lo hi : Nat → E2) (t : Nat) : E2 :=
  (if t < 2^v then lo t else 0) +
    ∑ d ∈ Finset.range (v+1), if 2^d ≤ t ∧ t-2^d < 2^v then
      hi (t-2^d) * algebraMap K E2 (factor v d) else 0

theorem merge_coeff {v : Nat} (L H : E2[X]) (hl : L.natDegree < 2^v)
    (hh : H.natDegree < 2^v) (t : Nat) :
    (L + H * (normVanishing v).map (algebraMap K E2)).coeff t =
      merge v L.coeff H.coeff t := by
  rw [normalized_sparse,Polynomial.map_sum,Finset.mul_sum,coeff_add,finsetSum_coeff,merge]
  refine congrArg₂ (· + ·) ?_ ?_
  · split
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,← mul_assoc,
      coeff_mul_X_pow']
    by_cases h : 2^d ≤ t
    · rw [ite_eq_left h,coeff_mul_C]
      by_cases he : t-2^d < 2^v
      · rw [ite_eq_left ⟨h,he⟩]
      · rw [ite_eq_right (by simp [he]),coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    · rw [ite_eq_right h,ite_eq_right (by simp [h])]

def forward : Nat → (Nat → E2) → Nat → E2
  | 0, a, t => if t = 0 then a 0 else 0
  | v+1, a, t => merge v (forward v a) (forward v (fun i => a (2^v+i))) t

theorem forward_coeff {v : Nat} (hv : v ≤ 64) (a : Nat → E2) (t : Nat) :
    forward v a t = (message (2^v) a).coeff t := by
  induction v generalizing a t with
  | zero => simp [forward,message,novel,coeff_C]
  | succ v ih =>
    have hv' : v < 64 := by omega
    have hb : 2^v ≤ 2^64 := Nat.pow_le_pow_right (by decide) hv'.le
    rw [forward,message_join hv',merge_coeff _ _ (message_lt (by positivity) hb _)
      (message_lt (by positivity) hb _)]
    rw [show forward v a = (message (2^v) a).coeff from funext (ih hv'.le a),
      show forward v (fun i => a (2^v+i)) = (message (2^v) (fun i => a (2^v+i))).coeff
        from funext (ih hv'.le _)]

/-- A merge only needs base-field multiplication, with the same weight
for the two limbs of each extension coefficient. -/
theorem merge_limb (v : Nat) (lo hi : Nat → E2) (t : Nat) (k : Nat) :
    Samples.project 1 k (merge v lo hi t) =
      (if t < 2^v then Samples.project 1 k (lo t) else 0) +
      ∑ d ∈ Finset.range (v+1), if 2^d ≤ t ∧ t-2^d < 2^v then
        Samples.project 1 k (hi (t-2^d)) * factor v d else 0 := by
  rw [merge,map_add,map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · split <;> simp
  · refine Finset.sum_congr rfl fun d _ => ?_
    split <;> simp [Samples.project_linear]

/-- Pad only to the next power of two. No element past the end of the
actual normalized coefficient vector is read. -/
def pad (n : Nat) (a : Nat → E2) (j : Nat) := if j < n then a j else 0

theorem message_pad {n m : Nat} (h : n ≤ m) (a : Nat → E2) :
    message m (pad n a) = message n a := by
  unfold message
  calc
    _ = ∑ i ∈ Finset.range n, C (pad n a i) * (novel i).map (algebraMap K E2) := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      simp [pad,show ¬i < n from fun h' => hi (Finset.mem_range.mpr h')]
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [pad,ite_eq_left (Finset.mem_range.mp hi)]

def stages (l : Fin 3) := bits l + 1
theorem stages_bound (l : Fin 3) :
    stages l ≤ 17 ∧ 0 < RowFold.terms l ∧ RowFold.terms l ≤ 2^stages l ∧
    RowFold.terms l = dim l + RowFold.rounds l := by
  fin_cases l <;> decide

def expanded (l : Fin 3) (a : Nat → E2) : Nat → E2 :=
  forward (stages l) (pad (RowFold.terms l) a)

theorem expanded_coeff (l : Fin 3) (a : Nat → E2) (t : Nat) :
    expanded l a t = (message (RowFold.terms l) a).coeff t := by
  obtain ⟨hl,_,hb,_⟩ := stages_bound l
  rw [expanded,forward_coeff (by omega),message_pad hb]

theorem expanded_degree (l : Fin 3) (a : Nat → E2) :
    (message (RowFold.terms l) a).natDegree < RowFold.terms l := by
  obtain ⟨hl,hp,hb,_⟩ := stages_bound l
  exact message_lt hp (hb.trans (Nat.pow_le_pow_right (by decide) (by omega))) a

theorem expanded_tail (l : Fin 3) (a : Nat → E2) {t : Nat} (ht : RowFold.terms l ≤ t) :
    expanded l a t = 0 := by
  rw [expanded_coeff,coeff_eq_zero_of_natDegree_lt ((expanded_degree l a).trans_le ht)]

/-- Reverse the retained monomial coefficients to feed the Horner evaluator. -/
theorem expanded_table (l : Fin 3) (a : Nat → E2) (M : Mem)
    (h : ∀ j < RowFold.terms l, rdE2 M (RowFold.coeffBase+2*j) =
      expanded l a (RowFold.terms l-1-j)) :
    RowFold.Table l (message (RowFold.terms l) a) M :=
  ⟨expanded_degree l a,fun j hj => (h j hj).trans (expanded_coeff l a _)⟩

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- The three single-block progressive schedules, in transcript order. -/
def wireRounds (f : Wire.Front) (a : Wire.Answers) (l : Fin 3) : List RndF :=
  if l = 0 then
    (Wire.rounds f a 6 (Wire.samples f a 3 6 45 6)
    [(220,0,0,0),(228,1,222,1),(235,1,230,1),(241,1,237,1),(246,1,243,1),(250,1,248,1)]).1
  else if l = 1 then
    (Wire.rounds f a 4 (Wire.samples f a 252 4 282 6)
    [(288,0,0,0),(294,1,290,1),(299,1,296,1),(303,1,301,1)]).1
  else
    (Wire.rounds f a 4 (Wire.samples f a 305 4 335 6)
    [(339,0,0,0),(345,1,341,1),(350,1,347,1),(354,1,352,1)]).1

def drawIndex (l : Fin 3) (j : Nat) : Nat :=
  (if l = 0 then [220,228,235,241,246,250]
   else if l = 1 then [288,294,299,303]
   else [339,345,350,354]).getD j 0

theorem wireRounds_length (f : Wire.Front) (a : Wire.Answers) (l : Fin 3) :
    (wireRounds f a l).length = rounds l := by
  fin_cases l <;> rfl

theorem wireRounds_draw (f : Wire.Front) (a : Wire.Answers) (l : Fin 3)
    {j : Nat} (hj : j < rounds l) :
    (wireRounds f a l |>.getD j default).α = Wire.draw a (drawIndex l j) ∧
    (wireRounds f a l |>.getD j default).β = Wire.draw a (drawIndex l j+1) := by
  fin_cases l
  · change j < 6 at hj
    interval_cases j <;> exact ⟨rfl,rfl⟩
  · change j < 4 at hj
    interval_cases j <;> exact ⟨rfl,rfl⟩
  · change j < 4 at hj
    interval_cases j <;> exact ⟨rfl,rfl⟩

theorem draw_bound (l : Fin 3) {j : Nat} (hj : j < rounds l) : drawIndex l j+1 < 358 := by
  fin_cases l
  · change j < 6 at hj
    interval_cases j <;> decide
  · change j < 4 at hj
    interval_cases j <;> decide
  · change j < 4 at hj
    interval_cases j <;> decide

/-- Four little-endian words per replay digest. Only the first two
words are read for a field draw. -/
def AnswerBuffer (src : Nat) (a : Wire.Answers) (M : Mem) : Prop :=
  a.size = 358 ∧ ∀ k < 358, ∀ b < 2,
    rd M (src+4*k+b) = words (Lvm.digestBytes (a[k]?.getD default)) b

theorem AnswerBuffer.draw {src : Nat} {a : Wire.Answers} {M : Mem}
    (h : AnswerBuffer src a M) {k : Nat} (hk : k < 358) :
    rdE2 M (src+4*k) = FE2.toE2 (Wire.draw a k) := by
  let d := a[k]?.getD default
  have hd : (Lvm.digestBytes d).size = 32 := d.size_toArray
  have h0 := h.2 k hk 0 (by decide)
  have h1 := h.2 k hk 1 (by decide)
  change rd M (src+4*k) = words (Lvm.digestBytes d) 0 at h0
  change rd M (src+4*k+1) = words (Lvm.digestBytes d) 1 at h1
  unfold Lvm6.X.rdE2 Lvm.X.rdK
  rw [h0,h1,word_at _ _ (by omega),word_at _ _ (by omega)]
  rfl

def drawCell (p q : Nat) : XIR := .seq (.blk [.const 88 (toWord p),.const 89 (toWord q)])
  (.seq (.load 90 88) (.store 89 90))

theorem drawCell_static (p q : Nat) :
    WF (drawCell p q) ∧ NoLoopT (drawCell p q) ∧ hasOut (drawCell p q) = false ∧
    sizeIR (drawCell p q) = 11 ∧ (∀ t, cost (drawCell p q) t = 10) ∧
    ∀ z, 90 < z → ¬ Writes (drawCell p q) z := by
  simp [drawCell,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem drawCell_sem (p q : Nat) (I : Array Word) (s : Lvm.X.St) (hs : Inv s.M)
    (hp : regs ≤ p) (hpb : p < 2^64) (hq : regs ≤ q) (hqb : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I (drawCell p q) s
    Inv t.M ∧ rd t.M q = rd s.M p ∧ ∀ z, 90 < z → z ≠ q → rd t.M z = rd s.M z := by
  let drawSetup : XIR := .blk [.const 88 (toWord p),.const 89 (toWord q)]
  let u := semXIR I drawSetup s
  let v := semXIR I (.load 90 88) u
  have hu : Inv u.M := inv_sem I (by simp [drawSetup,WF,Prim.dst]) hs
  have he : rd u.M 88 = toWord p ∧ rd u.M 89 = toWord q ∧ ∀ z, 89 < z → rd u.M z = rd s.M z := by
    unfold u drawSetup
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h; simp [show z ≠ 88 by omega,show z ≠ 89 by omega]
  obtain ⟨hl,hf,hv⟩ := load_sem I u hu (d := 90) (by decide) (by decide) he.1 hpb
  have addr : rd v.M 89 = toWord q := (hf 89 (by decide)).trans he.2.1
  have size : q < v.M.size := by unfold v u; rw [size_sem,size_sem]; exact hz
  obtain ⟨ha,hg,ht⟩ := store_sem I v hv (v := 90) (by decide) (by decide) addr hq hqb size
  refine ⟨ht,ha.trans (hl.trans (he.2.2 p (by unfold regs at hp; omega))),?_⟩
  intro z h hn
  exact (hg z hn (by unfold cTmp; omega)).trans ((hf z (by omega)).trans (he.2.2 z (by omega)))

def drawSource (src : Nat) (l : Fin 3) (z : Nat) :=
  src+4*(drawIndex l (z/4)+z%4/2)+z%2

def drawPrefix (src : Nat) (l : Fin 3) : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (drawPrefix src l n) (drawCell (drawSource src l n) (challenge l 0+n))

def loadChallenges (src : Nat) (l : Fin 3) := drawPrefix src l (4*rounds l)

theorem drawPrefix_static (src : Nat) (l : Fin 3) (n : Nat) :
    WF (drawPrefix src l n) ∧ NoLoopT (drawPrefix src l n) ∧ hasOut (drawPrefix src l n) = false ∧
    sizeIR (drawPrefix src l n) = 1+12*n ∧ (∀ t, cost (drawPrefix src l n) t = 1+11*n) ∧
    ∀ z, 90 < z → ¬ Writes (drawPrefix src l n) z := by
  induction n with
  | zero => simp [drawPrefix,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Writes]
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := drawCell_static (drawSource src l n) (challenge l 0+n)
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
    · simp [drawPrefix,hasOut,ho,ao]
    · rw [drawPrefix,sizeIR,hz,az]; omega
    · intro t; rw [drawPrefix,cost,hc,ac]; omega
    · intro z he; exact not_or.mpr ⟨hf z he,af z he⟩

theorem loadChallenges_static (src : Nat) (l : Fin 3) :
    WF (loadChallenges src l) ∧ NoLoopT (loadChallenges src l) ∧ hasOut (loadChallenges src l) = false ∧
    sizeIR (loadChallenges src l) = 1+48*rounds l ∧
    (∀ t, cost (loadChallenges src l) t = 1+44*rounds l) ∧
    ∀ z, 90 < z → ¬ Writes (loadChallenges src l) z := by
  simpa only [loadChallenges,← Nat.mul_assoc] using drawPrefix_static src l (4*rounds l)

/-- A replay buffer must lie outside the destination for the selected level. -/
def BufferLayout (src : Nat) (l : Fin 3) : Prop :=
  regs ≤ src ∧ src+4*358 ≤ 2^64 ∧
  (src+4*358 ≤ challenge l 0 ∨ challenge l 0+4*rounds l ≤ src)

theorem challenge_range (l : Fin 3) :
    regs ≤ challenge l 0 ∧ challenge l 0+4*rounds l ≤ coeffBase ∧ coeffBase < XB.mem6B := by
  fin_cases l <;> decide

theorem draw_range (src : Nat) (l : Fin 3) {z : Nat} (hz : z < 4*rounds l) :
    src ≤ drawSource src l z ∧ drawSource src l z < src+4*358 := by
  have := draw_bound l (show z/4 < rounds l by omega)
  unfold drawSource
  omega

theorem drawPrefix_sem (src : Nat) (l : Fin 3) (layout : BufferLayout src l)
    (I : Array Word) (s : Lvm.X.St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (n : Nat) (hn : n ≤ 4*rounds l) :
    let t := semXIR I (drawPrefix src l n) s
    Inv t.M ∧ (∀ z < n, rd t.M (challenge l 0+z) = rd s.M (drawSource src l z)) ∧
    ∀ z, 90 < z → (z < challenge l 0 ∨ challenge l 0+n ≤ z) → rd t.M z = rd s.M z := by
  induction n with
  | zero =>
    exact ⟨hs,fun _ h => False.elim (by omega),fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := semXIR I (drawPrefix src l n) s
    obtain ⟨hu,he,hf⟩ := ih (by omega)
    obtain ⟨ha,hb,hc⟩ := challenge_range l
    obtain ⟨hl,hh,ho⟩ := layout
    obtain ⟨hp,hq⟩ := draw_range src l (show n < 4*rounds l by omega)
    have ht : XB.mem6B < 2^64 := by decide
    have size : u.M.size = s.M.size := size_sem ..
    obtain ⟨hi,hg,hk⟩ := drawCell_sem (drawSource src l n) (challenge l 0+n) I u hu
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hr : 90 < regs := by decide
    rw [drawPrefix,semXIR_seq]
    refine ⟨hi,?_,?_⟩
    · intro z h
      by_cases eq : z = n
      · subst z; exact hg.trans (hf _ (by omega) (by omega))
      · exact (hk _ (by omega) (by omega)).trans (he z (by omega))
    · intro z h h'
      exact (hk z h (by omega)).trans (hf z h (by omega))

theorem source_index (src : Nat) (l : Fin 3) (j r b : Nat) (hr : r < 2) (hb : b < 2) :
    drawSource src l (4*j+2*r+b) = src+4*(drawIndex l j+r)+b := by
  unfold drawSource
  rw [show (4*j+2*r+b)/4 = j by omega]
  omega

theorem draw_pair (src : Nat) (l : Fin 3) (M N : Mem)
    (he : ∀ z < 4*rounds l, rd N (challenge l 0+z) = rd M (drawSource src l z))
    (j r : Nat) (hj : j < rounds l) (hr : r < 2) :
    rdE2 N (challenge l j+2*r) = rdE2 M (src+4*(drawIndex l j+r)) := by
  have limb (b : Nat) (hb : b < 2) :
      rd N (challenge l j+2*r+b) = rd M (src+4*(drawIndex l j+r)+b) := by
    rw [show challenge l j+2*r+b = challenge l 0+(4*j+2*r+b) by unfold challenge; omega,
      he _ (by omega),source_index _ _ _ _ _ hr hb]
  apply QuadraticAlgebra.ext
  · exact congrArg wK (limb 0 (by decide))
  · exact congrArg wK (limb 1 (by decide))

def ChallengeFrame (l : Fin 3) (M N : Mem) : Prop :=
  ∀ z, 90 < z → (z < challenge l 0 ∨ challenge l 0+4*rounds l ≤ z) → rd N z = rd M z

theorem loadChallenges_sem (src : Nat) (l : Fin 3) (layout : BufferLayout src l)
    (I : Array Word) (s : Lvm.X.St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (f : Wire.Front) (a : Wire.Answers) (h : AnswerBuffer src a s.M) :
    let t := semXIR I (loadChallenges src l) s
    Inv t.M ∧ Challenges l (wireRounds f a l) t.M ∧
    AnswerBuffer src a t.M ∧ ChallengeFrame l s.M t.M := by
  obtain ⟨hi,he,hf⟩ := drawPrefix_sem src l layout I s hs hz (4*rounds l) le_rfl
  refine ⟨hi,⟨wireRounds_length f a l,?_⟩,⟨h.1,?_⟩,hf⟩
  · intro j hj
    obtain ⟨ha,hb⟩ := wireRounds_draw f a l hj
    have bound := draw_bound l hj
    rw [ha,hb]
    exact ⟨(draw_pair src l _ _ he j 0 hj (by decide)).trans (h.draw (by omega)),
      (draw_pair src l _ _ he j 1 hj (by decide)).trans (h.draw bound)⟩
  · intro k hk b hb
    obtain ⟨hl,_,ho⟩ := layout
    unfold regs at hl
    exact (hf _ (by omega) (by omega)).trans (h.2 k hk b hb)

theorem ChallengeFrame.table {l u : Fin 3} {M N : Mem} (h : ChallengeFrame l M N)
    {P : Polynomial E2} (ht : Table u P M) : Table u P N := by
  have hb := (challenge_range l).2.1
  have hl : 90 < coeffBase := by decide
  refine ⟨ht.1,fun j hj => ?_⟩
  exact (rdE2_of_frame (h _ (by omega) (.inr (by omega)))
    (h _ (by omega) (.inr (by omega)))).trans (ht.2 j hj)

theorem ChallengeFrame.ready {l : Fin 3} {c : Digest} {π : Proof} {L : Log} {s v : Lvm.X.St}
    (h : ChallengeFrame l s.M v.M) (hs : Ready c π L s) (hv : Inv v.M)
    (hz : v.M.size = s.M.size) : Ready c π L v := by
  obtain ⟨hl,hh,hb⟩ := challenge_range l
  have hr : 209 < regs := by decide
  refine ⟨hv,hz.symm ▸ hs.size,(h 209 (by decide) (.inl (by omega))).trans hs.offset,?_,?_⟩
  · have eq : (fun k => rd v.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact h _ (by omega) (.inr (by omega))
    rw [eq]; exact hs.sorted
  · intro u i
    rw [← hs.points u i]
    have hn : Roots.height u ≤ 24 := by fin_cases u <;> decide
    have hi := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨ha,hb',_⟩ := DomainLog.slot_bounds u.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (u.val+1) ≤ challenge l 0 := by
      unfold DomainLog.base challenge; have := u.isLt; omega
    unfold DomainLog.point
    rw [h _ (by omega) (.inl (by omega)),h _ (by omega) (.inl (by omega))]

theorem loadChallenges_ready (src : Nat) (l : Fin 3) (layout : BufferLayout src l)
    (I : Array Word) (s : Lvm.X.St) {c : Digest} {π : Proof} {L : Log} (hs : Ready c π L s)
    (f : Wire.Front) (a : Wire.Answers) (h : AnswerBuffer src a s.M) :
    let t := semXIR I (loadChallenges src l) s
    Ready c π L t ∧ Challenges l (wireRounds f a l) t.M ∧
    AnswerBuffer src a t.M ∧ ChallengeFrame l s.M t.M := by
  obtain ⟨hi,he,ha,hf⟩ := loadChallenges_sem src l layout I s hs.inv hs.size f a h
  exact ⟨hf.ready hs hi (size_sem ..),he,ha,hf⟩

theorem loadChallenges_budget (src t : Nat) :
    sizeIR (loadChallenges src 0) + sizeIR (loadChallenges src 1) + sizeIR (loadChallenges src 2) = 675 ∧
    cost (loadChallenges src 0) t + cost (loadChallenges src 1) t + cost (loadChallenges src 2) t = 619 := by
  have hz (l : Fin 3) := (loadChallenges_static src l).2.2.2.1
  have hc (l : Fin 3) := (loadChallenges_static src l).2.2.2.2.1 t
  rw [hz,hz,hz,hc,hc,hc]
  decide

end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def packedCell (k q : Nat) : XIR :=
  .seq (Header.read3 212 (5+k)) (.seq (.blk [.const 213 (toWord q)]) (.store 213 212))

theorem packedCell_static (k q : Nat) :
    WF (packedCell k q) ∧ NoLoopT (packedCell k q) ∧ hasOut (packedCell k q) = false ∧
    sizeIR (packedCell k q) = 25 ∧ (∀ t, cost (packedCell k q) t = 24) ∧
    ¬ Writes (packedCell k q) 209 := by
  simp [packedCell,Header.read3,Header.align,readAt,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,
    Writes,Prim.dst,rA,cTmp]

theorem packedCell_sem (c : Digest) (π : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (k q : Nat) (hk : k < 1492) (hlen : 12082 ≤ π.size)
    (hq : regs ≤ q) (hb : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR (crTape c π log) (packedCell k q) s
    Inv t.M ∧ rd t.M q = (packBytes (π.data.toList.drop 3)).getD k 0 ∧
    rd t.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → z ≠ q → rd t.M z = rd s.M z := by
  let I := crTape c π log
  let u := semXIR I (Header.read3 212 (5+k)) s
  let put : XIR := .blk [.const 213 (toWord q)]
  let v := semXIR I put u
  have hu : Inv u.M := inv_sem I (Header.wf_read3 _ _ (by decide)) hs
  have hv : Inv v.M := inv_sem I (by simp [put,WF,Prim.dst]) hu
  have addr : rd v.M 213 = toWord q ∧ rd v.M 212 = rd u.M 212 := by
    unfold v put
    rw [kc_blk_rd (by simp [Prim.dst]) I u hu.1]
    simp [kcEval,kcStep,upd]
  have size : q < v.M.size := by unfold v u; rw [size_sem,size_sem]; exact hz
  obtain ⟨eq,hf,ht⟩ := store_sem I v hv (v := 212) (by decide) (by decide) addr.1 hq hb size
  have hh := packedCell_static k q
  refine ⟨ht,eq.trans (addr.2.trans ?_),frame I _ s hh.1 hs _ (by decide) hh.2.2.2.2.2,?_⟩
  · have he := (Header.read3_sem I s hs.1 (d := 212) (k := 5+k) (by decide) (by omega)).1
      212 le_rfl (by decide)
    simp only [ite_true] at he
    exact he.trans (Header.proof_word c π log k (by omega))
  · intro z hr hn
    exact (hf z hn (by unfold regs at hr; unfold cTmp; omega)).trans
      ((hframe I put u (by simp [put,Lo,Prim.dst,regs]) z hr).trans
        (hframe I _ s (Header.lo_read3 _ _ (by decide)) z hr))

def packedPrefix (k q : Nat) : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (packedPrefix k q n) (packedCell (k+n) (q+n))

theorem packedPrefix_static (k q n : Nat) :
    WF (packedPrefix k q n) ∧ NoLoopT (packedPrefix k q n) ∧ hasOut (packedPrefix k q n) = false ∧
    sizeIR (packedPrefix k q n) = 1+26*n ∧ (∀ t, cost (packedPrefix k q n) t = 1+25*n) ∧
    ¬ Writes (packedPrefix k q n) 209 := by
  induction n with
  | zero => simp [packedPrefix,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Writes]
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := packedCell_static (k+n) (q+n)
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,not_or.mpr ⟨hf,af⟩⟩
    · simp [packedPrefix,hasOut,ho,ao]
    · rw [packedPrefix,sizeIR,hz,az]; omega
    · intro t; rw [packedPrefix,cost,hc,ac]; omega

theorem packedPrefix_sem (c : Digest) (π : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (k q n : Nat) (hk : k+n ≤ 1492) (hlen : 12082 ≤ π.size)
    (hq : regs ≤ q) (hb : q+n ≤ 2^64) (hz : q+n ≤ s.M.size) :
    let t := semXIR (crTape c π log) (packedPrefix k q n) s
    Inv t.M ∧ (∀ i < n, rd t.M (q+i) = (packBytes (π.data.toList.drop 3)).getD (k+i) 0) ∧
    rd t.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → (z < q ∨ q+n ≤ z) → rd t.M z = rd s.M z := by
  induction n with
  | zero => exact ⟨hs,fun i hi => False.elim (by omega),rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := semXIR (crTape c π log) (packedPrefix k q n) s
    obtain ⟨hu,he,hr,hf⟩ := ih (by omega) (by omega) (by omega)
    have size : u.M.size = s.M.size := size_sem ..
    obtain ⟨ht,eq,off,keep⟩ := packedCell_sem c π log u hu (k+n) (q+n) (by omega)
      hlen (by omega) (by omega) (by omega)
    rw [packedPrefix,semXIR_seq]
    refine ⟨ht,?_,off.trans hr,?_⟩
    · intro i hi
      by_cases h : i = n
      · subst i; exact eq
      · exact (keep _ (by omega) (by omega)).trans (he i (by omega))
    · intro z h h'
      exact (keep z h (by omega)).trans (hf z h (by omega))

def tapeStart (l : Fin 3) : Nat := if l = 0 then 724 else if l = 1 then 850 else 972
def tapeWords (l : Fin 3) : Nat := if l = 0 then 12 else if l = 1 then 8 else 520
def tapeDest (l : Fin 3) : Nat := 2^33+2^22+(if l = 2 then 0 else 2*dim l)
def loadTarget (l : Fin 3) : XIR := packedPrefix (tapeStart l) (tapeDest l) (tapeWords l)

theorem loadTarget_sem (l : Fin 3) (c : Digest) (π : Proof) (log : Log) (s : St)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (hlen : 12082 ≤ π.size) :
    let t := semXIR (crTape c π log) (loadTarget l) s
    Inv t.M ∧ (∀ i < tapeWords l, rd t.M (tapeDest l+i) =
      (packBytes (π.data.toList.drop 3)).getD (tapeStart l+i) 0) ∧
    rd t.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z →
      (z < tapeDest l ∨ tapeDest l+tapeWords l ≤ z) → rd t.M z = rd s.M z :=
  packedPrefix_sem c π log s hs _ _ _ (by fin_cases l <;> decide) hlen
    (by fin_cases l <;> decide) (by fin_cases l <;> decide)
    (le_trans (by fin_cases l <;> decide) hz)

theorem loadTarget_budget (t : Nat) :
    sizeIR (loadTarget 0) + sizeIR (loadTarget 1) + sizeIR (loadTarget 2) = 14043 ∧
    cost (loadTarget 0) t + cost (loadTarget 1) t + cost (loadTarget 2) t = 13503 := by
  have hz (l : Fin 3) := (packedPrefix_static (tapeStart l) (tapeDest l) (tapeWords l)).2.2.2.1
  have hc (l : Fin 3) := (packedPrefix_static (tapeStart l) (tapeDest l) (tapeWords l)).2.2.2.2.1 t
  unfold loadTarget
  rw [hz,hz,hz,hc,hc,hc]
  decide

theorem loadTarget_ready (l : Fin 3) {c : Digest} {π : Proof} {log : Log} {s : St}
    (h : RowFold.Ready c π log s) (hlen : 12082 ≤ π.size) :
    let t := semXIR (crTape c π log) (loadTarget l) s
    RowFold.Ready c π log t ∧ (∀ i < tapeWords l, rd t.M (tapeDest l+i) =
      (packBytes (π.data.toList.drop 3)).getD (tapeStart l+i) 0) ∧
    ∀ z, regs ≤ z → (z < tapeDest l ∨ tapeDest l+tapeWords l ≤ z) → rd t.M z = rd s.M z := by
  let v := semXIR (crTape c π log) (loadTarget l) s
  obtain ⟨hv,he,off,keep⟩ := loadTarget_sem l c π log s h.inv h.size hlen
  have size : v.M.size = s.M.size := size_sem ..
  have hb : tapeDest l + tapeWords l ≤ XB.mem6B := by fin_cases l <;> decide
  refine ⟨⟨hv,size.symm ▸ h.size,off.trans h.offset,?_,?_⟩,he,keep⟩
  · have eq : (fun k => rd v.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact keep _ (by unfold regs XB.mem6B; omega) (.inr (by omega))
    rw [eq]; exact h.sorted
  · intro a i
    rw [← h.points a i]
    have hn : Roots.height a ≤ 24 := by fin_cases a <;> decide
    have hs := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨ha,hb',_⟩ := DomainLog.slot_bounds a.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (a.val+1) ≤ tapeDest l := by
      apply le_trans (b := 2^33+2^22)
      · clear * - a; unfold DomainLog.base; have := a.isLt; omega
      · exact Nat.le_add_right _ _
    unfold DomainLog.point
    rw [keep _ (by omega) (.inl (by omega)),keep _ (by omega) (.inl (by omega))]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- The selected samples are no longer needed after conversion. Reuse
their buffer for the low message of the next larger level. -/
def lowBase : Nat := 2^33+2^22
def beginLow (l : Fin 3) : XIR := .blk [
  .const 190 (toWord 0),.const 191 (toWord lowBase),.const 192 (toWord (dim l))]
def beginLowRow (l : Fin 3) : XIR := .blk [
  .const 193 (toWord (buffer l)),.op .add 193 193 190,.const 194 (toWord 32)]
def nextLow (l : Fin 3) : XIR := .blk [
  .const 197 (toWord (dim l)),.op .add 193 193 197,.op .add 191 191 cOne]
def lowCell (l : Fin 3) : XIR := .seq (.load 196 193) (.seq (.store 191 196) (nextLow l))
def lowRow (l : Fin 3) : XIR :=
  .seq (beginLowRow l) (.seq (.loopK 195 194 (toWord 32) (lowCell l)) (inc 190))
def interleave (l : Fin 3) : XIR :=
  .seq (beginLow l) (.loopK 198 192 (toWord (dim l)) (lowRow l))

theorem interleave_static (l : Fin 3) :
    WF (interleave l) ∧ NoLoopT (interleave l) ∧ hasOut (interleave l) = false ∧
    sizeIR (interleave l) = 49 ∧ (∀ t, cost (interleave l) t = 14+499*dim l) ∧
    ∀ z, 198 < z → ¬ Writes (interleave l) z := by
  have hb : dim l < 2^64 := by fin_cases l <;> decide
  simp [interleave,beginLow,lowRow,beginLowRow,lowCell,nextLow,inc,WF,Writes,Prim.dst,regs,cTmp,
    NoLoopT,hasOut,sizeIR,cost,blkSteps,toNat_toWord hb,toNat_toWord (by decide : 32 < 2^64)]
  constructor
  · omega
  · intro z hz; omega

theorem low_bounds (l : Fin 3) :
    regs ≤ lowBase ∧ lowBase+32*dim l ≤ buffer l ∧ slot l 32 < XB.mem6B := by
  fin_cases l <;> decide

structure Moved (l : Fin 3) (M : Mem) (msg : Nat → Nat → K) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  dst : rd s.M 191 = toWord (lowBase+j)
  output : ∀ i < dim l, ∀ k < 32, 32*i+k < j → rdK s.M (lowBase+32*i+k) = msg k i
  keep : ∀ z, regs ≤ z → (z < lowBase ∨ lowBase+j ≤ z) → rd s.M z = rd M z

variable {l : Fin 3} {M : Mem} {msg : Nat → Nat → K} {i j k : Nat} {s : St}

theorem Moved.transfer (h : Moved l M msg j s) {t : St} (ht : Inv t.M)
    (hz : t.M.size = s.M.size) (hd : rd t.M 191 = rd s.M 191)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd s.M z) : Moved l M msg j t := by
  have hl := (low_bounds l).1
  exact ⟨ht,hz.trans h.size,hd.trans h.dst,
    fun a ha b hb hc => (congrArg wK (hf _ (by omega))).trans (h.output a ha b hb hc),
    fun z hr ho => (hf z hr).trans (h.keep z hr ho)⟩

theorem Moved.decrement (h : Moved l M msg j s) {c : Nat} (hc : 191 < c) (hb : c < regs) :
    Moved l M msg j (decS c s) :=
  h.transfer (inv_decS h.inv (by omega)) (size_decS ..) (rd_decS (by omega) s)
    (fun z hz => rd_decS (by omega) s)

theorem low_advance (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {p q : Nat} (hp : rd s.M 193 = toWord p) (hq : rd s.M 191 = toWord q) :
    let t := semXIR I (nextLow l) s
    Inv t.M ∧ rd t.M 193 = toWord (p+dim l) ∧ rd t.M 191 = toWord (q+1) ∧
    ∀ z, z ≠ 193 → z ≠ 191 → z ≠ 197 → rd t.M z = rd s.M z := by
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_sem I (by simp [nextLow,WF,Prim.dst]) hs,?_⟩
  rw [nextLow,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,hp,hq,hone,add_toWord,show cOne ≠ 197 by decide,
    show cOne ≠ 193 by decide]
  intro z h1 h2 h3; simp [h1,h2,h3]

def InRow (l : Fin 3) (M : Mem) (msg : Nat → Nat → K) (i k : Nat) (s : St) :=
  Moved l M msg (32*i+k) s ∧ rd s.M 190 = toWord i ∧ rd s.M 193 = toWord (slot l k+i)

theorem low_cell_sem (I : Array Word) (hl : l ≠ 0) (hz : XB.mem6B ≤ M.size)
    (h : Delivered l M msg) (hi : i < dim l) (k : Nat) (s : St) (hk : k < 32)
    (hs : InRow l M msg i k s) :
    InRow l M msg i (k+1) (decS 195 (semXIR I (lowCell l) s)) := by
  obtain ⟨hm,hc,hp⟩ := hs
  obtain ⟨ha,hb,hd⟩ := low_bounds l
  have he := slot_mono l (Nat.succ_le_of_lt hk)
  rw [slot_step] at he
  have hg : buffer l ≤ slot l k := Nat.le_add_right _ _
  have hx : XB.mem6B < 2^64 := by decide
  have src : rdK s.M (slot l k+i) = msg k i :=
    (congrArg wK (hm.keep _ (by omega) (.inr (by omega)))).trans
      (h k (by simpa [Samples.width,hl] using hk) i hi)
  let a := semXIR I (.load 196 193) s
  let b := semXIR I (.store 191 196) a
  obtain ⟨ea,fa,ia⟩ := load_sem I s hm.inv (d := 196) (by decide) (by decide) hp (by omega)
  have size : a.M.size = M.size := (size_sem I (.load 196 193) s).trans hm.size
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 196) (by decide) (by decide)
    ((fa 191 (by decide)).trans hm.dst) (Nat.le_add_right_of_le ha) (by omega) (by omega)
  unfold regs at ha
  have same (z : Nat) (hz' : z ≠ 196) (hn : z ≠ cTmp) (ho : z ≠ lowBase+(32*i+k)) :
      rd b.M z = rd s.M z := (fb z ho hn).trans (fa z hz')
  obtain ⟨ht,ep,eq,ft⟩ := low_advance l I b ib
    ((same 193 (by decide) (by decide) (by omega)).trans hp)
    ((same 191 (by decide) (by decide) (by omega)).trans hm.dst)
  let t := semXIR I (nextLow l) b
  have keep (z : Nat) (hr : regs ≤ z) (ne : z ≠ lowBase+(32*i+k)) :
      rd t.M z = rd s.M z := by
    unfold regs at hr
    exact (ft z (by omega) (by omega) (by omega)).trans
      (same z (by omega) (by unfold cTmp; omega) ne)
  have out : rdK t.M (lowBase+(32*i+k)) = msg k i := by
    have e := ft (lowBase+(32*i+k)) (by omega) (by omega) (by omega)
    exact (congrArg wK (e.trans (eb.trans ea))).trans src
  have moved : Moved l M msg (32*i+(k+1)) t := by
    refine ⟨ht,?_,?_,?_,?_⟩
    · simp only [t,b,a,size_sem,hm.size]
    · rw [show lowBase+(32*i+(k+1)) = lowBase+(32*i+k)+1 by omega]; exact eq
    · intro x hy y hy' hm'
      by_cases en : 32*x+y = 32*i+k
      · have : x = i := by omega
        have : y = k := by omega
        subst x y
        rw [Nat.add_assoc]; exact out
      · exact (congrArg wK (keep _ (by unfold regs; omega) (by omega))).trans
          (hm.output x hy y hy' (by omega))
    · intro z hr ho
      exact (keep z hr (by omega)).trans (hm.keep z hr (by omega))
  rw [lowCell,semXIR_seq,semXIR_seq]
  refine ⟨moved.decrement (by decide) (by decide),?_,?_⟩
  · rw [rd_decS (by decide),ft _ (by decide) (by decide) (by decide)]
    exact (same _ (by decide) (by decide) (by omega)).trans hc
  · rw [rd_decS (by decide),ep,slot_step,show slot l k+i+dim l = slot l k+dim l+i by omega]

def InLow (l : Fin 3) (M : Mem) (msg : Nat → Nat → K) (i : Nat) (s : St) :=
  Moved l M msg (32*i) s ∧ rd s.M 190 = toWord i

theorem low_row_entry (h : InLow l M msg i s) (t : St) (ht : Inv t.M)
    (hz : t.M.size = s.M.size)
    (he : rd t.M 194 = toWord 32 ∧ rd t.M 193 = toWord (buffer l+i) ∧
      ∀ z, z ≠ 193 → z ≠ 194 → rd t.M z = rd s.M z) :
    InRow l M msg i 0 ⟨entryK 195 194 (toWord 32) t.M,t.o⟩ := by
  obtain ⟨hm,hc⟩ := h
  refine ⟨hm.transfer (inv_entryK ht (by decide)) ?_ ?_ ?_,?_,?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]
    exact he.2.2 _ (by decide) (by decide)
  · intro z hz
    unfold regs at hz
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2.2 _ (by omega) (by omega)
  · rw [entryK_frame _ (by decide) (by decide)]
    exact (he.2.2 _ (by decide) (by decide)).trans hc
  · rw [entryK_frame _ (by decide) (by decide)]
    simpa [slot] using he.2.1

theorem low_row_start (I : Array Word) (h : InLow l M msg i s) :
    let t := semXIR I (beginLowRow l) s
    Inv t.M ∧ rd t.M 194 = toWord 32 ∧
    InRow l M msg i 0 ⟨entryK 195 194 (toWord 32) t.M,t.o⟩ := by
  let t := semXIR I (beginLowRow l) s
  obtain ⟨hm,hc⟩ := h
  have ht : Inv t.M := inv_sem I (by simp [beginLowRow,WF,Prim.dst]) hm.inv
  have he : rd t.M 194 = toWord 32 ∧ rd t.M 193 = toWord (buffer l+i) ∧
      ∀ z, z ≠ 193 → z ≠ 194 → rd t.M z = rd s.M z := by
    unfold t beginLowRow
    rw [kc_blk_rd (by simp [Prim.dst]) I s hm.inv.1]
    simp [kcEval,kcStep,upd,hc,add_toWord]
    intro z h1 h2; simp [h1,h2]
  exact ⟨ht,he.1,low_row_entry ⟨hm,hc⟩ t ht (size_sem I (beginLowRow l) s) he⟩

theorem low_row_sem (I : Array Word) (hl : l ≠ 0) (hz : XB.mem6B ≤ M.size)
    (h : Delivered l M msg) (i : Nat) (s : St) (hi : i < dim l) (hs : InLow l M msg i s) :
    InLow l M msg (i+1) (decS 198 (semXIR I (lowRow l) s)) := by
  let a := semXIR I (beginLowRow l) s
  let b := semXIR I (.loopK 195 194 (toWord 32) (lowCell l)) a
  obtain ⟨ha,hn,h0⟩ := low_row_start I hs
  obtain ⟨hm,hc,_⟩ := loopK_run I (c := 195) (n := 194) (lowCell l) (InRow l M msg i)
    a ha (by decide) (by decide) (by decide) hn (by decide) h0 (low_cell_sem I hl hz h hi)
  obtain ⟨ht,he,hf⟩ := inc_sem I b hm.inv (by decide) (by decide) hc
  rw [InLow,lowRow,semXIR_seq,semXIR_seq,show 32*(i+1) = 32*i+32 by omega]
  have next := hm.transfer ht (size_sem I (inc 190) b) (hf 191 (by decide))
    (fun z hr => hf z (by unfold regs at hr; omega))
  exact ⟨next.decrement (by decide) (by decide),(rd_decS (by decide) _).trans he⟩

theorem low_entry (l : Fin 3) (M : Mem) (msg : Nat → Nat → K) (a : St)
    (ha : Inv a.M) (hz : a.M.size = M.size)
    (hi : rd a.M 190 = toWord 0) (hd : rd a.M 191 = toWord lowBase)
    (hf : ∀ z, regs ≤ z → rd a.M z = rd M z) :
    InLow l M msg 0 ⟨entryK 198 192 (toWord (dim l)) a.M,a.o⟩ := by
  refine ⟨⟨inv_entryK ha (by decide),?_,?_,fun _ _ _ _ h => False.elim (by omega),?_⟩,?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hd
  · intro z hr _
    rw [entryK_frame _ (by unfold regs at hr; omega) (by unfold regs at hr; unfold cTmp; omega)]
    exact hf z hr
  · rw [entryK_frame _ (by decide) (by decide)]; exact hi

theorem interleave_sem (l : Fin 3) (hl : l ≠ 0) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {msg : Nat → Nat → K} (h : Delivered l s.M msg) :
    let t := semXIR I (interleave l) s
    Inv t.M ∧ (∀ i < dim l, ∀ k < 32, rdK t.M (lowBase+32*i+k) = msg k i) ∧
    (∀ z, regs ≤ z → (z < lowBase ∨ lowBase+32*dim l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  let a := semXIR I (beginLow l) s
  have ha : Inv a.M := inv_sem I (by simp [beginLow,WF,Prim.dst]) hs
  have he : rd a.M 190 = toWord 0 ∧ rd a.M 191 = toWord lowBase ∧
      rd a.M 192 = toWord (dim l) := by
    unfold a beginLow
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  have h0 := low_entry l s.M msg a ha (size_sem I (beginLow l) s) he.1 he.2.1
    (hframe I (beginLow l) s (by simp [beginLow,Lo,Prim.dst,regs]))
  have hb : dim l < 2^64 := by fin_cases l <;> decide
  obtain ⟨ht,_⟩ := loopK_run I (c := 198) (n := 192) (lowRow l) (InLow l s.M msg)
    a ha (by decide) (by decide) (by decide) he.2.2 hb h0 (low_row_sem I hl hz h)
  obtain ⟨hw,_,_,_,_,hf⟩ := interleave_static l
  exact ⟨ht.inv,fun i hi k hk => ht.output i hi k hk (by omega),ht.keep,
    frame I _ s hw hs 209 (by decide) (hf 209 (by decide))⟩

/-- Pair the real and imaginary words as in the low message consumed
by the next level. -/
def Low (l : Fin 3) (M : Mem) (msg : Nat → Nat → K) :=
  ∀ i < dim l, ∀ k < 16, rdE2 M (lowBase+32*i+2*k) = ⟨msg (2*k) i,msg (2*k+1) i⟩

theorem interleave_ready {c : Digest} {π : Proof} {L : Log} (l : Fin 3) (hl : l ≠ 0)
    (I : Array Word) (s : St) (hs : RowFold.Ready c π L s)
    {msg : Nat → Nat → K} (h : Delivered l s.M msg) :
    let t := semXIR I (interleave l) s
    RowFold.Ready c π L t ∧ Low l t.M msg := by
  obtain ⟨hi,out,keep,off⟩ := interleave_sem l hl I s hs.inv hs.size h
  have hd : dim l ≤ Rows.quota l := by fin_cases l <;> decide
  refine ⟨Samples.frame_ready hs hd hi ⟨size_sem I (interleave l) s,off,?_⟩,?_⟩
  · intro z hr ho
    apply keep z hr
    simpa [Samples.start,Samples.width,hl,lowBase,Samples.base,Nat.mul_comm] using ho
  · intro i hi' k hk
    unfold Lvm6.X.rdE2
    rw [out i hi' _ (by omega),Nat.add_assoc (lowBase+32*i),out i hi' _ (by omega)]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Samples (inc inc_sem)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def lowCount (l : Fin 3) : Nat := if l = 2 then 0 else dim l
def parentLevel (l : Fin 3) : Fin 3 := if l = 0 then 1 else 2
def inputProgram (l : Fin 3) : XIR :=
  if l = 2 then loadTarget l else .seq (interleave (parentLevel l)) (loadTarget l)

def tapePair (π : Proof) (k : Nat) : E2 :=
  let w := packBytes (π.data.toList.drop 3)
  ⟨wK (w.getD k 0),wK (w.getD (k+1) 0)⟩

def inputCoeff (l : Fin 3) (π : Proof) (msg : Nat → Nat → K) (j : Nat) : E2 :=
  if j < lowCount l then ⟨msg (2*(j%16)) (j/16),msg (2*(j%16)+1) (j/16)⟩
  else tapePair π (tapeStart l+2*(j-lowCount l))

theorem input_layout (l : Fin 3) :
    tapeDest l = lowBase+2*lowCount l ∧
    2*RowFold.terms l = 2*lowCount l+tapeWords l ∧
    lowCount l ≤ 16*dim (parentLevel l) := by fin_cases l <;> decide

theorem input_sem (l : Fin 3) {c : Digest} {π : Proof} {log : Log} {s : St}
    (h : RowFold.Ready c π log s) (hlen : 12082 ≤ π.size)
    (msg : Nat → Nat → K) (out : l ≠ 2 → Delivered (parentLevel l) s.M msg) :
    let t := semXIR (crTape c π log) (inputProgram l) s
    RowFold.Ready c π log t ∧ ∀ j < RowFold.terms l,
      rdE2 t.M (lowBase+2*j) = inputCoeff l π msg j := by
  let I := crTape c π log
  let u := if l = 2 then s else semXIR I (interleave (parentLevel l)) s
  have step : RowFold.Ready c π log u ∧ (l ≠ 2 → Low (parentLevel l) u.M msg) := by
    unfold u
    split
    · exact ⟨h,fun hn => False.elim (hn (by assumption))⟩
    · rename_i hn
      obtain ⟨hu,hl⟩ := interleave_ready (parentLevel l) (by unfold parentLevel; split <;> decide)
        I s h (out hn)
      exact ⟨hu,fun _ => hl⟩
  have eq : semXIR I (inputProgram l) s = semXIR I (loadTarget l) u := by
    unfold inputProgram u; split <;> rfl
  change RowFold.Ready c π log (semXIR I (inputProgram l) s) ∧ _
  rw [eq]
  obtain ⟨ht,he,hf⟩ := loadTarget_ready l step.1 hlen
  obtain ⟨hd,hw,hb⟩ := input_layout l
  refine ⟨ht,?_⟩
  intro j hj
  unfold inputCoeff
  split
  · rename_i hj'
    have hn : l ≠ 2 := by intro hl; subst l; simp [lowCount] at hj'
    have hl := step.2 hn (j/16) (by omega) (j%16) (by omega)
    rw [show lowBase+32*(j/16)+2*(j%16) = lowBase+2*j by omega] at hl
    have hr : regs ≤ lowBase := by decide
    unfold Lvm6.X.rdE2 Lvm.X.rdK at hl ⊢
    rw [hf _ (by omega) (.inl (by omega)),hf _ (by omega) (.inl (by omega))]
    exact hl
  · rename_i hj'
    rw [show lowBase+2*j = tapeDest l+2*(j-lowCount l) by omega]
    unfold Lvm6.X.rdE2 Lvm.X.rdK tapePair
    rw [Nat.add_assoc (tapeDest l),he _ (by omega),he _ (by omega),← Nat.add_assoc]

theorem input_static (l : Fin 3) :
    WF (inputProgram l) ∧ NoLoopT (inputProgram l) ∧ hasOut (inputProgram l) = false ∧
    sizeIR (inputProgram l) = 1+26*tapeWords l+(if l = 2 then 0 else 50) ∧
    ∀ t, cost (inputProgram l) t =
      1+25*tapeWords l+(if l = 2 then 0 else 15+499*dim (parentLevel l)) := by
  obtain ⟨a,b,c,d,e,_⟩ := packedPrefix_static (tapeStart l) (tapeDest l) (tapeWords l)
  obtain ⟨f,g,h,i,j,_⟩ := interleave_static (parentLevel l)
  unfold inputProgram loadTarget
  split
  · exact ⟨a,b,c,by omega,fun t => by rw [e]; omega⟩
  · refine ⟨⟨f,a⟩,⟨g,b⟩,by simp [hasOut,h,c],?_,?_⟩
    · rw [sizeIR,i,d]; omega
    · intro t; rw [cost,j,e]; omega

theorem input_budget (t : Nat) :
    sizeIR (inputProgram 0) + sizeIR (inputProgram 1) + sizeIR (inputProgram 2) = 14143 ∧
    cost (inputProgram 0) t + cost (inputProgram 1) t + cost (inputProgram 2) t = 2185181 := by
  have hz (l : Fin 3) := (input_static l).2.2.2.1
  have hc (l : Fin 3) := (input_static l).2.2.2.2 t
  rw [hz,hz,hz,hc,hc,hc]
  decide

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open RowFold (Ready terms)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Clear both words of each missing extension coefficient, preserving
the coefficients already loaded into the low message buffer. -/
def padInput (l : Fin 3) : XIR :=
  Zero.clearTarget (lowBase+2*terms l) (2*(2^stages l-terms l))

theorem padInput_static (l : Fin 3) :
    WF (padInput l) ∧ NoLoopT (padInput l) ∧ hasOut (padInput l) = false ∧
    sizeIR (padInput l) = 24 ∧ (∀ t, cost (padInput l) t = 14+18*(2^stages l-terms l)) ∧
    ∀ z, 35 < z → ¬ Writes (padInput l) z := by
  have hb : 2*(2^stages l-terms l) < 2^64 := by fin_cases l <;> decide
  simpa only [padInput,← Nat.mul_assoc] using Zero.clearTarget_static (lowBase+2*terms l) _ hb

theorem padInput_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (a : Nat → E2)
    (h : ∀ i < terms l, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (padInput l) s
    Inv t.M ∧ (∀ i < 2^stages l, rdE2 t.M (lowBase+2*i) = pad (terms l) a i) ∧
    (∀ z, regs ≤ z → (z < lowBase ∨ lowBase+2*2^stages l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  have hl : regs ≤ lowBase := by decide
  have hb : lowBase+2*2^stages l ≤ XB.mem6B := by fin_cases l <;> decide
  have ht := (stages_bound l).2.2.1
  have he := Zero.clearTarget_words (lowBase+2*terms l) (2*(2^stages l-terms l))
    (by omega) (by omega) I s hs hz
  have hr : 209 < regs := by decide
  refine ⟨he.inv,?_,fun z hz' ho => he.keep z (by omega) (by omega),
    he.keep 209 (by decide) (.inl (by omega))⟩
  intro i hi
  unfold pad
  split
  · rename_i hlt
    exact (rdE2_of_frame (he.keep _ (by omega) (.inl (by omega)))
      (he.keep _ (by omega) (.inl (by omega)))).trans (h i hlt)
  · rename_i hge
    have zero (k : Nat) (hk : k < 2) :
        rd (semXIR I (padInput l) s).M (lowBase+2*i+k) = 0 := by
      rw [show lowBase+2*i+k = lowBase+2*terms l+(2*(i-terms l)+k) by omega]
      exact he.written _ (by omega)
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [zero 1 (by decide),show rd (semXIR I (padInput l) s).M (lowBase+2*i) = 0
      from zero 0 (by decide)]
    rfl

theorem padInput_ready (l : Fin 3) (I : Array Word) {c : Digest} {π : Proof} {log : Log} {s : St}
    (h : Ready c π log s) (a : Nat → E2)
    (ha : ∀ i < terms l, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (padInput l) s
    Ready c π log t ∧ ∀ i < 2^stages l, rdE2 t.M (lowBase+2*i) = pad (terms l) a i := by
  let t := semXIR I (padInput l) s
  obtain ⟨ht,he,hf,ho⟩ := padInput_sem l I s h.inv h.size a ha
  have size : t.M.size = s.M.size := size_sem ..
  have hb : lowBase+2*2^stages l ≤ XB.mem6B := by fin_cases l <;> decide
  refine ⟨⟨ht,size.symm ▸ h.size,ho.trans h.offset,?_,?_⟩,he⟩
  · have eq : (fun k => rd t.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact hf _ (by unfold regs XB.mem6B; omega) (.inr (by omega))
    rw [eq]; exact h.sorted
  · intro u i
    rw [← h.points u i]
    have hn : Roots.height u ≤ 24 := by fin_cases u <;> decide
    have hi := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨hl,hh,_⟩ := DomainLog.slot_bounds u.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (u.val+1) ≤ lowBase := by
      unfold DomainLog.base lowBase; have := u.isLt; omega
    unfold DomainLog.point
    rw [hf _ (by omega) (.inl (by omega)),hf _ (by omega) (.inl (by omega))]

def paddedInput (l : Fin 3) : XIR := .seq (inputProgram l) (padInput l)

theorem paddedInput_sem (l : Fin 3) {c : Digest} {π : Proof} {log : Log} {s : St}
    (h : Ready c π log s) (hlen : 12082 ≤ π.size)
    (msg : Nat → Nat → K) (out : l ≠ 2 → Delivered (parentLevel l) s.M msg) :
    let t := semXIR (crTape c π log) (paddedInput l) s
    Ready c π log t ∧ ∀ i < 2^stages l,
      rdE2 t.M (lowBase+2*i) = pad (terms l) (inputCoeff l π msg) i := by
  obtain ⟨ht,he⟩ := input_sem l h hlen msg out
  exact padInput_ready l (crTape c π log) ht (inputCoeff l π msg) he

theorem paddedInput_static (l : Fin 3) :
    WF (paddedInput l) ∧ NoLoopT (paddedInput l) ∧ hasOut (paddedInput l) = false ∧
    sizeIR (paddedInput l) = sizeIR (inputProgram l)+25 ∧
    ∀ t, cost (paddedInput l) t = cost (inputProgram l) t+15+18*(2^stages l-terms l) := by
  obtain ⟨hw,hl,ho,_,_⟩ := input_static l
  obtain ⟨aw,al,ao,az,ac,_⟩ := padInput_static l
  refine ⟨⟨hw,aw⟩,⟨hl,al⟩,by simp [paddedInput,hasOut,ho,ao],?_,?_⟩
  · rw [paddedInput,sizeIR,az]
  · intro t; rw [paddedInput,cost,ac]; omega

theorem paddedInput_budget (t : Nat) :
    sizeIR (paddedInput 0) + sizeIR (paddedInput 1) + sizeIR (paddedInput 2) = 14218 ∧
    cost (paddedInput 0) t + cost (paddedInput 1) t + cost (paddedInput 2) t = 3442958 := by
  obtain ⟨hz,hc⟩ := input_budget t
  have size (l : Fin 3) := (paddedInput_static l).2.2.2.1
  have steps (l : Fin 3) := (paddedInput_static l).2.2.2.2 t
  have sum : 18*(2^stages 0-terms 0)+18*(2^stages 1-terms 1)+18*(2^stages 2-terms 2) =
      1257732 := by decide
  rw [size,size,size,steps,steps,steps]; omega

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open RowFold (coeffBase terms Table Ready)
open Samples (inc inc_sem)
open Decoder (retreat retreat_sem)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Traverse the input from the end, preserving the order of the two
base-field words within each coefficient. -/
def reverseStart (l : Fin 3) (src : Nat) : XIR := .blk [
  .const 62 (toWord (src+2*terms l)),.const 198 (toWord coeffBase),.const 199 (toWord (terms l))]
def reverseWord (r : Nat) : XIR := .seq (.load 65 r) (.seq (.store 198 65) (inc 198))
def reversePair : XIR := .seq retreat (.seq (.blk [.op .add 63 62 cOne])
  (.seq (reverseWord 62) (reverseWord 63)))
def reverseTarget (l : Fin 3) (src : Nat) : XIR :=
  .seq (reverseStart l src) (.loopK 200 199 (toWord (terms l)) reversePair)

theorem reverseTarget_static (l : Fin 3) (src : Nat) :
    WF (reverseTarget l src) ∧ NoLoopT (reverseTarget l src) ∧
    hasOut (reverseTarget l src) = false ∧ sizeIR (reverseTarget l src) = 42 ∧
    (∀ t, cost (reverseTarget l src) t = 14+26*terms l) ∧
    ∀ z, 200 < z → ¬ Writes (reverseTarget l src) z := by
  have hb : terms l < 2^64 := by have := (RowFold.terms_bound l).1; omega
  simp [reverseTarget,reverseStart,reversePair,retreat,reverseWord,inc,WF,Writes,Prim.dst,regs,cTmp,
    NoLoopT,hasOut,sizeIR,cost,blkSteps,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

theorem reverseWord_sem (I : Array Word) (s : St) (hs : Inv s.M) {r p q : Nat}
    (hp : rd s.M r = toWord p) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ q) (hb : q < 2^64) (hm : p < 2^64) (hz : q < s.M.size) :
    let t := semXIR I (reverseWord r) s
    Inv t.M ∧ rd t.M 198 = toWord (q+1) ∧ rd t.M q = rd s.M p ∧
    ∀ z, 12 ≤ z → z ≠ 65 → z ≠ 198 → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (.load 65 r) s
  let b := semXIR I (.store 198 65) a
  obtain ⟨ea,fa,ia⟩ := load_sem I s hs (d := 65) (by decide) (by decide) hp hm
  have size : q < a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 65) (by decide) (by decide)
    ((fa 198 (by decide)).trans hq) hl hb size
  unfold regs at hl
  obtain ⟨it,et,ft⟩ := inc_sem I b ib (by decide) (by decide)
    ((fb 198 (by omega) (by decide)).trans ((fa 198 (by decide)).trans hq))
  exact ⟨it,et,(ft q (by omega)).trans (eb.trans ea),fun z hz' h1 h2 h3 =>
    (ft z h2).trans ((fb z h3 (by unfold cTmp; omega)).trans (fa z h1))⟩

theorem reversePair_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 62 = toWord (p+2)) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ q) (hm : q+2 ≤ p) (hb : p+2 < 2^64) (hz : q+1 < s.M.size) :
    let t := semXIR I reversePair s
    Inv t.M ∧ rd t.M 62 = toWord p ∧ rd t.M 198 = toWord (q+2) ∧
    rdE2 t.M q = rdE2 s.M p ∧
    ∀ z, regs ≤ z → z ≠ q → z ≠ q+1 → rd t.M z = rd s.M z := by
  let a := semXIR I retreat s
  let addr := XIR.blk [.op .add 63 62 cOne]
  let b := semXIR I addr a
  let c := semXIR I (reverseWord 62) b
  obtain ⟨ia,ea,fa⟩ := retreat_sem I s hs hp hb
  have ib : Inv b.M := inv_sem I (by simp [addr,WF,Prim.dst]) ia
  have hone : rd a.M cOne = toWord 1 := ia.2 0 (by decide)
  have eb : rd b.M 63 = toWord (p+1) ∧ ∀ z, z ≠ 63 → rd b.M z = rd a.M z := by
    unfold b addr
    rw [kc_blk_rd (by simp [Prim.dst]) I a ia.1]
    change rd a.M 62 = _ at ea
    simp [kcEval,kcStep,upd,ea,hone,add_toWord]
    intro z h; simp [h]
  have size : b.M.size = s.M.size := by unfold b a; rw [size_sem,size_sem]
  have eq62 : rd b.M 62 = toWord p := (eb.2 _ (by decide)).trans ea
  have eq198 : rd b.M 198 = toWord q := (eb.2 _ (by decide)).trans ((fa _ (by decide)).trans hq)
  obtain ⟨ic,ec,lc,fc⟩ := reverseWord_sem I b ib eq62 eq198 hl (by omega) (by omega) (by omega)
  have size' : c.M.size = b.M.size := size_sem ..
  have hl' : regs ≤ q+1 := by omega
  unfold regs at hl
  have eq63 : rd c.M 63 = toWord (p+1) :=
    (fc 63 (by decide) (by decide) (by decide) (by omega)).trans eb.1
  obtain ⟨it,et,lt,ft⟩ := reverseWord_sem I c ic eq63 ec hl' (by omega) (by omega) (by omega)
  have fb (z : Nat) (hr : regs ≤ z) : rd b.M z = rd s.M z := by
    unfold regs at hr
    exact (eb.2 z (by omega)).trans (fa z (by omega))
  refine ⟨it,?_,et,?_,?_⟩
  · exact (ft 62 (by decide) (by decide) (by decide) (by omega)).trans
      ((fc 62 (by decide) (by decide) (by decide) (by omega)).trans eq62)
  · apply QuadraticAlgebra.ext <;> apply congrArg wK
    · exact (ft q (by omega) (by omega) (by omega) (by omega)).trans
        (lc.trans (fb p (by unfold regs; omega)))
    · exact lt.trans ((fc (p+1) (by omega) (by omega) (by omega) (by omega)).trans
        (fb _ (by unfold regs; omega)))
  · intro z hr h1 h2
    have := fb z hr
    unfold regs at hr
    exact (ft z (by omega) (by omega) (by omega) h2).trans
      ((fc z (by omega) (by omega) (by omega) h1).trans this)

structure Reversing (l : Fin 3) (src : Nat) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  input : rd s.M 62 = toWord (src+2*(terms l-j))
  output : rd s.M 198 = toWord (coeffBase+2*j)
  copied : ∀ i < j, rdE2 s.M (coeffBase+2*i) = rdE2 M (src+2*(terms l-1-i))
  keep : ∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*j ≤ z) → rd s.M z = rd M z

theorem reverse_entry (l : Fin 3) (src : Nat) (M : Mem) (t : St)
    (ht : Inv t.M) (hz : t.M.size = M.size)
    (hp : rd t.M 62 = toWord (src+2*terms l)) (hq : rd t.M 198 = toWord coeffBase)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd M z) :
    Reversing l src M 0 ⟨entryK 200 199 (toWord (terms l)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z hr _
    rw [entryK_frame _ (by unfold regs at hr; omega) (by unfold regs at hr; unfold cTmp; omega)]
    exact hf z hr

theorem reverse_start (l : Fin 3) (src : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (reverseStart l src) s
    Inv t.M ∧ rd t.M 199 = toWord (terms l) ∧
    Reversing l src s.M 0 ⟨entryK 200 199 (toWord (terms l)) t.M,t.o⟩ := by
  let t := semXIR I (reverseStart l src) s
  have ht : Inv t.M := inv_sem I (by simp [reverseStart,WF,Prim.dst]) hs
  have he : rd t.M 62 = toWord (src+2*terms l) ∧ rd t.M 198 = toWord coeffBase ∧
      rd t.M 199 = toWord (terms l) := by
    unfold t reverseStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  exact ⟨ht,he.2.2,reverse_entry l src s.M t ht (size_sem I (reverseStart l src) s) he.1 he.2.1
    (hframe I (reverseStart l src) s (by simp [reverseStart,Lo,Prim.dst,regs]))⟩

theorem reverse_step (l : Fin 3) (src : Nat) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (hl : coeffBase+2*terms l ≤ src) (hb : src+2*terms l ≤ XB.mem6B)
    (j : Nat) (s : St) (hj : j < terms l) (h : Reversing l src M j s) :
    Reversing l src M (j+1) (decS 200 (semXIR I reversePair s)) := by
  let p := src+2*(terms l-1-j)
  let q := coeffBase+2*j
  have hr : regs ≤ coeffBase := by decide
  have hq : regs ≤ q := Nat.le_add_right_of_le hr
  have hp : rd s.M 62 = toWord (p+2) := by
    rw [h.input,show src+2*(terms l-j) = p+2 by unfold p; omega]
  have hm : q+2 ≤ p := by unfold p q; omega
  have hh : XB.mem6B < 2^64 := by decide
  have ha : p+2 < 2^64 := by unfold p; omega
  have hs : q+1 < s.M.size := by rw [h.size]; unfold q; omega
  obtain ⟨ht,ep,eq,et,hf⟩ := reversePair_sem I s h.inv hp h.output hq hm ha hs
  have old : rdE2 s.M p = rdE2 M p :=
    rdE2_of_frame (h.keep p (by omega) (.inr (by unfold q at hm; omega)))
      (h.keep (p+1) (by omega) (.inr (by unfold q at hm; omega)))
  refine ⟨inv_decS ht (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),ep,show terms l-(j+1) = terms l-1-j by omega]
  · rw [rd_decS (by decide),eq,show coeffBase+2*(j+1) = coeffBase+2*j+2 by omega]
  · intro i hi
    have hu : regs ≤ coeffBase+2*i := Nat.le_add_right_of_le hr
    rw [rdE2_of_frame (rd_decS (by unfold regs at hu; omega : 200 ≠ coeffBase+2*i) _)
      (rd_decS (by unfold regs at hu; omega : 200 ≠ coeffBase+2*i+1) _)]
    by_cases same : i = j
    · subst i; exact et.trans old
    · exact (rdE2_of_frame (hf _ hu (by omega) (by omega))
        (hf _ (by omega) (by omega) (by omega))).trans (h.copied i (by omega))
  · intro z hr' ho
    exact (rd_decS (by unfold regs at hr'; omega) _).trans ((hf z hr' (by omega) (by omega)).trans
      (h.keep z hr' (by omega)))

theorem reverseTarget_sem (l : Fin 3) (src : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (hl : coeffBase+2*terms l ≤ src)
    (hb : src+2*terms l ≤ XB.mem6B) (a : Nat → E2)
    (h : ∀ i < terms l, rdE2 s.M (src+2*i) = expanded l a i) :
    let t := semXIR I (reverseTarget l src) s
    Inv t.M ∧ Table l (message (terms l) a) t.M ∧
    (∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*terms l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨ht,hn,h0⟩ := reverse_start l src I s hs
  have bound : terms l < 2^64 := by have := (RowFold.terms_bound l).1; omega
  have he := loopK_run I (c := 200) (n := 199) reversePair (Reversing l src s.M)
    _ ht (by decide) (by decide) (by decide) hn bound h0 (reverse_step l src I s.M hz hl hb)
  obtain ⟨hw,_,_,_,_,hf⟩ := reverseTarget_static l src
  exact ⟨he.inv,expanded_table l a _ (fun j hj => (he.copied j hj).trans (h _ (by omega))),
    he.keep,frame I _ s hw hs 209 (by decide) (hf 209 (by decide))⟩

theorem reverseTarget_ready (l : Fin 3) (src : Nat) (I : Array Word)
    {c : Digest} {π : Proof} {log : Log} {s : St} (hs : Ready c π log s)
    (hl : coeffBase+2*terms l ≤ src) (hb : src+2*terms l ≤ XB.mem6B) (a : Nat → E2)
    (h : ∀ i < terms l, rdE2 s.M (src+2*i) = expanded l a i) :
    let t := semXIR I (reverseTarget l src) s
    Ready c π log t ∧ Table l (message (terms l) a) t.M ∧
    ∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*terms l ≤ z) → rd t.M z = rd s.M z := by
  let t := semXIR I (reverseTarget l src) s
  obtain ⟨ht,he,keep,off⟩ := reverseTarget_sem l src I s hs.inv hs.size hl hb a h
  have size : t.M.size = s.M.size := size_sem ..
  refine ⟨⟨ht,size.symm ▸ hs.size,off.trans hs.offset,?_,?_⟩,he,keep⟩
  · have eq : (fun k => rd t.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact keep _ (by unfold regs XB.mem6B; omega) (.inr (by omega))
    rw [eq]; exact hs.sorted
  · intro b i
    rw [← hs.points b i]
    have hn : Roots.height b ≤ 24 := by fin_cases b <;> decide
    have hi := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨ha,hb',_⟩ := DomainLog.slot_bounds b.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (b.val+1) ≤ coeffBase := by
      unfold DomainLog.base coeffBase; have := b.isLt; omega
    unfold DomainLog.point
    rw [keep _ (by omega) (.inl (by omega)),keep _ (by omega) (.inl (by omega))]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Both reads precede the write, so this also works when the pointers coincide. -/
def shiftOps (w : K) : List SOp := [
  .ld 88 190,.ld 89 191,.cst 90 (BF64.toBitVec w),.mul 88 88 90,.op .xor 89 89 88]

def shiftCell (w : K) : XIR := .seq (sIR (shiftOps w))
  (.seq (.store 191 89) (.seq (Samples.inc 190) (Samples.inc 191)))

theorem shiftOps_ok (w : K) : ∀ o ∈ shiftOps w, o.Ok := by
  simp [shiftOps,SOp.Ok,Trk,regs]

theorem shiftOps_frame (w : K) (z : Nat) (hz : 90 < z) : ¬ Writes (sIR (shiftOps w)) z := by
  simp [writes_sIR_iff,shiftOps,SOp.Wr,SOp.dst,SOp.isMul]; omega

theorem shiftCell_static (w : K) :
    WF (shiftCell w) ∧ NoLoopT (shiftCell w) ∧ hasOut (shiftCell w) = false ∧
    sizeIR (shiftCell w) = 33 ∧ (∀ t, cost (shiftCell w) t = 32) ∧
    ∀ z, 191 < z → ¬ Writes (shiftCell w) z := by
  refine ⟨⟨wf_sIR _ (shiftOps_ok w),by simp [Samples.inc,WF,Prim.dst,cTmp]⟩,
    ⟨noLoopT_sIR _,by simp [Samples.inc,NoLoopT]⟩,?_,?_,?_,?_⟩
  · simp [shiftCell,Samples.inc,hasOut,hasOut_sIR]
  · simp [shiftCell,Samples.inc,sizeIR,sizeIR_sIR,shiftOps,sSize,blkSteps]
  · intro t; simp [shiftCell,Samples.inc,cost,cost_sIR,shiftOps,sCost,blkSteps]
  · intro z hz
    simp [shiftCell,Samples.inc,Writes,Prim.dst,cTmp,shiftOps_frame w z (by omega)]; omega

theorem shiftOps_sem (w : K) (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (hl : regs ≤ p) (hr : regs ≤ q) (bp : p < 2^64) (bq : q < 2^64) :
    let t := semXIR I (sIR (shiftOps w)) s
    Inv t.M ∧ rdK t.M 89 = rdK s.M q + rdK s.M p * w ∧
    ∀ z, 90 < z → rd t.M z = rd s.M z := by
  have load : sLd (rd s.M) (shiftOps w) (rd s.M) := by
    simp [shiftOps,sLd,SOp.LdOk,SOp.step,hp,hq,toNat_toWord bp,toNat_toWord bq,hl,hr]
  obtain ⟨he,hf,hi,_⟩ := sIR_sem I _ _ s _ hs (shiftOps_ok w)
    (fun _ _ => rfl) (fun _ _ => rfl) load
  refine ⟨hi,?_,?_⟩
  · have enc : wK (BF64.toBitVec w) = w := by
      apply BF64.toBitVec_injective
      rw [wK,BF64.toBitVec_ofBitVec]
    unfold Lvm.X.rdK
    rw [he 89 (by simp [Trk,regs])]
    simp [shiftOps,sRun,SOp.step,hp,hq,toNat_toWord bp,toNat_toWord bq,
      eval_xor,wK_xor,mulKW_spec,enc]
  · intro z hz
    by_cases h : z < regs
    · exact frame I _ s (wf_sIR _ (shiftOps_ok w)) hs z h (shiftOps_frame w z hz)
    · exact hf z (by omega)

theorem shiftCell_sem (w : K) (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (hl : regs ≤ p) (hr : regs ≤ q) (bp : p < 2^64) (bq : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I (shiftCell w) s
    Inv t.M ∧ rd t.M 190 = toWord (p+1) ∧ rd t.M 191 = toWord (q+1) ∧
    rdK t.M q = rdK s.M q + rdK s.M p * w ∧
    ∀ z, 191 < z → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (sIR (shiftOps w)) s
  let b := semXIR I (.store 191 89) a
  let c := semXIR I (Samples.inc 190) b
  obtain ⟨ia,ea,fa⟩ := shiftOps_sem w I s hs hp hq hl hr bp bq
  have ptr : rd a.M 191 = toWord q := (fa 191 (by decide)).trans hq
  have size : q < a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 89) (by decide) (by decide) ptr hr bq size
  unfold regs at hr
  have src : rd b.M 190 = toWord p :=
    (fb 190 (by omega) (by decide)).trans ((fa 190 (by decide)).trans hp)
  obtain ⟨ic,ec,fc⟩ := Samples.inc_sem I b ib (by decide) (by decide) src
  have dst : rd c.M 191 = toWord q :=
    (fc 191 (by decide)).trans ((fb 191 (by omega) (by decide)).trans ptr)
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I c ic (by decide) (by decide) dst
  dsimp only [shiftCell,semXIR_seq]
  refine ⟨it,(ft 190 (by decide)).trans ec,et,?_,?_⟩
  · exact (congrArg wK ((ft q (by omega)).trans ((fc q (by omega)).trans eb))).trans ea
  · intro z h1 h2
    exact (ft z (by omega)).trans ((fc z (by omega)).trans
      ((fb z h2 (by unfold cTmp; omega)).trans (fa z (by omega))))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def shiftStart (a b n : Nat) : XIR := .blk [
  .const 190 (toWord a),.op .add 190 195 190,.const 191 (toWord b),.op .add 191 196 191,
  .const 192 (toWord n)]

def shiftRun (a b n : Nat) (w : K) : XIR :=
  .seq (shiftStart a b n) (.loopK 193 192 (toWord n) (shiftCell w))

theorem shiftRun_static (a b n : Nat) (w : K) (hn : n < 2^64) :
    WF (shiftRun a b n w) ∧ NoLoopT (shiftRun a b n w) ∧ hasOut (shiftRun a b n w) = false ∧
    sizeIR (shiftRun a b n w) = 54 ∧ (∀ t, cost (shiftRun a b n w) t = 18+35*n) ∧
    ∀ z, 193 < z → ¬ Writes (shiftRun a b n w) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := shiftCell_static w
  simp [shiftRun,shiftStart,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp,regs,
    hw,hl,ho,hz,hc,toNat_toWord hn,hf 193 (by decide)]
  constructor
  · omega
  · intro z he; exact ⟨by omega,by omega,by omega,hf z (by omega)⟩

structure Shifting (M : Mem) (p q : Nat) (w : K) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  src : rd s.M 190 = toWord (p+j)
  dst : rd s.M 191 = toWord (q+j)
  out : ∀ i < j, rdK s.M (q+i) = rdK M (q+i) + rdK M (p+i)*w
  keep : ∀ z, 193 < z → (z < q ∨ q+j ≤ z) → rd s.M z = rd M z

theorem shift_begin (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (n p q : Nat) (w : K) (hp : rd t.M 190 = toWord p) (hq : rd t.M 191 = toWord q)
    (hf : ∀ z, 193 < z → rd t.M z = rd M z) :
    Shifting M p q w 0 ⟨entryK 193 192 (toWord n) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z h _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z h

theorem shift_entry (a b n p q : Nat) (w : K) (I : Array Word) (s : St) (hs : Inv s.M)
    (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) :
    let t := semXIR I (shiftStart a b n) s
    Inv t.M ∧ rd t.M 192 = toWord n ∧
    Shifting s.M (p+a) (q+b) w 0 ⟨entryK 193 192 (toWord n) t.M,t.o⟩ := by
  let t := semXIR I (shiftStart a b n) s
  have ht : Inv t.M := inv_sem I (by simp [shiftStart,WF,Prim.dst]) hs
  have he : rd t.M 190 = toWord (p+a) ∧ rd t.M 191 = toWord (q+b) ∧ rd t.M 192 = toWord n ∧
      ∀ z, 193 < z → rd t.M z = rd s.M z := by
    unfold t shiftStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,hp,hq,add_toWord]
    intro z h; simp [show z ≠ 190 by omega,show z ≠ 191 by omega,show z ≠ 192 by omega]
  exact ⟨ht,he.2.2.1,shift_begin s.M t ht (size_sem ..) n _ _ w he.1 he.2.1 he.2.2.2⟩

structure Windows (p q n : Nat) : Prop where
  src : regs ≤ p
  dst : regs ≤ q
  upper : p+n ≤ XB.mem6B
  bound : q+n ≤ XB.mem6B
  apart : p+n ≤ q ∨ q+n ≤ p

theorem shift_step (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    {p q n : Nat} (win : Windows p q n) (w : K)
    (j : Nat) (s : St) (hj : j < n) (h : Shifting M p q w j s) :
    Shifting M p q w (j+1) (decS 193 (semXIR I (shiftCell w) s)) := by
  obtain ⟨hl,hr,bp,bq,sep⟩ := win
  have hh : XB.mem6B < 2^64 := by decide
  have size := h.size
  obtain ⟨ht,sp,sq,eq,hf⟩ := shiftCell_sem w I s h.inv h.src h.dst
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have rg : 193 < regs := by decide
  refine ⟨inv_decS ht (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),sp,Nat.add_assoc]
  · rw [rd_decS (by decide),sq,Nat.add_assoc]
  · intro i hi
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases e : i = j
    · subst i
      exact eq.trans (by unfold Lvm.X.rdK; rw [h.keep (q+j) (by omega) (.inr le_rfl),
        h.keep (p+j) (by omega) (by omega)])
    · rw [hf _ (by omega) (by omega)]
      exact h.out i (by omega)
  · intro z hr ho
    rw [rd_decS (by omega),hf _ (by omega) (by omega),h.keep _ hr (by omega)]

theorem shiftRun_sem (a b n : Nat) (w : K) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {p q : Nat}
    (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) (win : Windows (p+a) (q+b) n) :
    Shifting s.M (p+a) (q+b) w n (semXIR I (shiftRun a b n w) s) := by
  obtain ⟨ht,hn,h0⟩ := shift_entry a b n p q w I s hs hp hq
  have hb : n < 2^64 := by
    have := win.upper
    have : XB.mem6B < 2^64 := by decide
    omega
  exact loopK_run I (c := 193) (n := 192) (shiftCell w) (Shifting s.M (p+a) (q+b) w)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (shift_step I s.M hz win w)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- After n passes, the output contains the low block plus the first
n shifted and scaled copies of the high block. -/
noncomputable def mergePrefix (v : Nat) (lo hi : Nat → E2) (n t : Nat) : E2 :=
  (if t < 2^v then lo t else 0) +
    ∑ d ∈ Finset.range n, if 2^d ≤ t ∧ t-2^d < 2^v then
      hi (t-2^d) * algebraMap K E2 (factor v d) else 0

theorem mergePrefix_zero (v : Nat) (lo hi : Nat → E2) (t : Nat) :
    mergePrefix v lo hi 0 t = if t < 2^v then lo t else 0 := by
  simp [mergePrefix]

theorem mergePrefix_finish (v : Nat) (lo hi : Nat → E2) (t : Nat) :
    mergePrefix v lo hi (v+1) t = merge v lo hi t := rfl

theorem mergePrefix_step (v : Nat) (lo hi : Nat → E2) (n t : Nat) :
    mergePrefix v lo hi (n+1) t = mergePrefix v lo hi n t +
      if 2^n ≤ t ∧ t-2^n < 2^v then hi (t-2^n) * algebraMap K E2 (factor v n) else 0 := by
  rw [mergePrefix,Finset.sum_range_succ,← add_assoc,mergePrefix]

def MergeState (M : Mem) (dst v : Nat) (lo hi : Nat → E2) (n : Nat) : Prop :=
  ∀ t < 2^(v+1), rdE2 M (dst+2*t) = mergePrefix v lo hi n t

/-- The machine updates both base-field limbs using the same scalar.
The frame need only cover the remaining words in the destination block. -/
def Shifted (M N : Mem) (src dst v n : Nat) : Prop :=
  (∀ i < 2*2^v, rdK N (dst+2*2^n+i) =
    rdK M (dst+2*2^n+i) + rdK M (src+2*2^v+i)*factor v n) ∧
  ∀ z, dst ≤ z → z < dst+2*2^(v+1) → (z < dst+2*2^n ∨ dst+2*2^n+2*2^v ≤ z) →
    rd N z = rd M z

variable {M N : Mem} {src dst v n : Nat} {lo hi : Nat → E2}

theorem MergeState.zero (h : ∀ t < 2^(v+1),
    rdE2 M (dst+2*t) = if t < 2^v then lo t else 0) :
    MergeState M dst v lo hi 0 := by
  intro t ht
  rw [mergePrefix_zero,h t ht]

theorem MergeState.finish (h : MergeState M dst v lo hi (v+1)) :
    ∀ t < 2^(v+1), rdE2 M (dst+2*t) = merge v lo hi t := by
  intro t ht
  rw [h t ht,mergePrefix_finish]

theorem Shifted.at_offset (ha : Shifted M N src dst v n) (i : Nat) (hi' : i < 2^v) :
    rdE2 N (dst+2*2^n+2*i) = rdE2 M (dst+2*2^n+2*i) +
      rdE2 M (src+2*2^v+2*i) * algebraMap K E2 (factor v n) := by
  have hr := ha.1 (2*i) (by omega)
  have he := ha.1 (2*i+1) (by omega)
  rw [← Nat.add_assoc,← Nat.add_assoc] at he
  apply QuadraticAlgebra.ext <;> simp [Lvm6.X.rdE2,hr,he]

theorem MergeState.step (h : MergeState M dst v lo hi n)
    (hs : ∀ i < 2^v, rdE2 M (src+2*2^v+2*i) = hi i)
    (ha : Shifted M N src dst v n) :
    MergeState N dst v lo hi (n+1) := by
  intro t ht
  rw [mergePrefix_step,← h t ht]
  split
  next hin =>
    have he := ha.at_offset (t-2^n) hin.2
    rw [hs _ hin.2,show dst+2*2^n+2*(t-2^n) = dst+2*t by omega] at he
    exact he
  next hout =>
    rw [add_zero]
    exact rdE2_of_frame (ha.2 _ (by omega) (by omega) (by omega))
      (ha.2 _ (by omega) (by omega) (by omega))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- After v merge stages each contiguous block is the monomial expansion
of the corresponding block of the original normalized coefficient vector. -/
def Layer (M : Mem) (src h v : Nat) (a : Nat → E2) : Prop :=
  ∀ b < 2^(h-v), ∀ i < 2^v,
    rdE2 M (src+2*(b*2^v+i)) = forward v (fun j => a (b*2^v+j)) i

variable {M : Mem} {src h v : Nat} {a : Nat → E2}

theorem Layer.zero (read : ∀ i < 2^h, rdE2 M (src+2*i) = a i) :
    Layer M src h 0 a := by
  intro b hb i hi
  have he : i = 0 := by simpa using hi
  subst i
  simpa [forward] using read b hb

theorem Layer.finish (layer : Layer M src h h a) :
    ∀ i < 2^h, rdE2 M (src+2*i) = forward h a i := by
  intro i hi
  simpa using layer 0 (by simp) i hi

theorem Layer.total (hv : v < h) :
    2^(h-(v+1))*(2*2^(v+1)) = 2*2^h := by
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hv]

theorem Layer.block_bound (hv : v < h) (b : Nat) (hb : b < 2^(h-(v+1))) :
    b*(2*2^(v+1))+2*2^(v+1) ≤ 2*2^h := by
  rw [← Nat.succ_mul,← Layer.total hv]
  exact Nat.mul_le_mul_right _ hb

/-- Consecutive source blocks 2b and 2b+1 share one destination
window. The two right sides are exactly the inputs to forward at v+1. -/
theorem Layer.pair (layer : Layer M src h v a) (hv : v < h)
    (b : Nat) (hb : b < 2^(h-(v+1))) :
    let p := src+2*(b*2^(v+1))
    let lo := forward v (fun j => a (b*2^(v+1)+j))
    let hi := forward v (fun j => a (b*2^(v+1)+(2^v+j)))
    (∀ i < 2^v, rdE2 M (p+2*i) = lo i) ∧
    (∀ i < 2^v, rdE2 M (p+2*2^v+2*i) = hi i) := by
  have he : 2^(h-v) = 2^(h-(v+1))*2 := by
    rw [← pow_succ,show h-(v+1)+1 = h-v by omega]
  have h0 : (2*b)*2^v = b*2^(v+1) := by rw [pow_succ]; ring
  have h1 : (2*b+1)*2^v = b*2^(v+1)+2^v := by rw [Nat.succ_mul,h0]
  constructor
  · intro i hi
    have e := layer (2*b) (by omega) i hi
    rw [h0,mul_add,← Nat.add_assoc] at e
    exact e
  · intro i hi
    have e := layer (2*b+1) (by omega) i hi
    rw [h1,mul_add,mul_add] at e
    simpa only [Nat.add_assoc] using e

/-- The blockwise merge equations suffice for the next layer without
any assumption on cells outside the destination. -/
theorem Layer.of_merges (read : ∀ b < 2^(h-(v+1)),
    let p := src+2*(b*2^(v+1))
    let lo := forward v (fun j => a (b*2^(v+1)+j))
    let hi := forward v (fun j => a (b*2^(v+1)+(2^v+j)))
    ∀ i < 2^(v+1), rdE2 M (p+2*i) = merge v lo hi i) :
    Layer M src h (v+1) a := by
  intro b hb i hi
  rw [mul_add,← Nat.add_assoc,forward]
  exact read b hb i hi

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open LeanVM.Parameters Lvm6.Subfield32.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000

/-- The subfield basis changes the initial row. Each later step uses
the same vanishing-polynomial recurrence as the reference table. -/
def subfieldRow (n : Nat) : Nat → List K
  | 0 => (List.range n).map basisVec
  | i+1 => QC.wStep i (subfieldRow n i)

theorem subfieldRow_length (n : Nat) : ∀ i, (subfieldRow n i).length = n
  | 0 => by simp [subfieldRow]
  | i+1 => by simp [subfieldRow,QC.wStep,subfieldRow_length n i]

theorem subfieldRow_getD (n : Nat) : ∀ i, i ≤ n → ∀ j < n,
    (subfieldRow n i).getD j 0 = vanishingAt i (basisVec j)
  | 0, _, j, hj => by
    rw [subfieldRow,QC.getD_map_lt _ _ 0 _ (by simpa using hj),
      ← eval_vanishing,vanishing_zero,Polynomial.eval_X]
    simp [List.getD_eq_getElem?_getD,hj]
  | i+1, hi, j, hj => by
    rw [subfieldRow,QC.wStep,QC.getD_map_lt _ _ 0 _ (by rw [subfieldRow_length]; exact hj),
      QC.wMul,subfieldRow_getD n i (by omega) j hj,subfieldRow_getD n i (by omega) i (by omega),
      vanishingAt_succ]
    ring

/-- Advance both the values on the basis vectors and the coefficients of
the sparse polynomial. Each step reads the preceding rows only once. -/
def factorRows (n : Nat) : Nat → List K × List K
  | 0 => (subfieldRow n 0, (List.range n).map fun d => if d = 0 then 1 else 0)
  | v+1 =>
    let rows := factorRows n v
    let r := rows.1.getD v 0
    (QC.wStep v rows.1, (List.range n).map fun d =>
      rows.2.getD d 0 * r + if d = 0 then 0 else (rows.2.getD (d-1) 0)^2)

theorem factorRows_spec (n v : Nat) (hv : v ≤ n) :
    (factorRows n v).1 = subfieldRow n v ∧
    ∀ d < n, (factorRows n v).2.getD d 0 = weight v d := by
  induction v with
  | zero =>
    refine ⟨rfl,fun d hd => ?_⟩
    simp [factorRows,weight,List.getD_eq_getElem?_getD,hd]
  | succ v ih =>
    obtain ⟨hr,hc⟩ := ih (by omega)
    rw [factorRows]
    dsimp only
    rw [hr,subfieldRow_getD n v (by omega) v (by omega)]
    refine ⟨rfl,fun d hd => ?_⟩
    rw [QC.getD_map_lt _ _ 0 _ (by simpa using hd),
      show (List.range n).getD d 0 = d by simp [List.getD_eq_getElem?_getD,hd],
      hc d hd,hc (d-1) (by omega),weight,root]

/-- At most 17 entries per row for all passes used by the extractor. -/
def fastFactor (v d : Nat) : K :=
  let rows := factorRows (max v d + 1) v
  rows.2.getD d 0 * (rows.1.getD v 0)⁻¹

theorem fastFactor_eq (v d : Nat) : fastFactor v d = factor v d := by
  obtain ⟨hr,hc⟩ := factorRows_spec (max v d + 1) v (by omega)
  unfold fastFactor
  dsimp only
  rw [hr,hc d (by omega),subfieldRow_getD _ v (by omega) v (by omega),factor,root]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters BinaryField
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000


/-- The first pass copies the low half into an empty window. Subsequent
passes add the high half shifted by each power of two in the sparse basis. -/
def passes (v : Nat) : Nat → XIR
  | 0 => shiftRun 0 0 (2*2^v) 1
  | n+1 => .seq (passes v n) (shiftRun (2*2^v) (2*2^n) (2*2^v) (fastFactor v n))

theorem passes_static (v n : Nat) (hv : v < 17) :
    WF (passes v n) ∧ NoLoopT (passes v n) ∧ hasOut (passes v n) = false ∧
    sizeIR (passes v n) = 54+55*n ∧
    (∀ t, cost (passes v n) t = 18+35*(2*2^v)+n*(19+35*(2*2^v))) ∧
    ∀ z, 193 < z → ¬ Writes (passes v n) z := by
  have hb : 2*2^v < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv.le
    omega
  induction n with
  | zero =>
    simpa [passes] using shiftRun_static 0 0 (2*2^v) 1 hb
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := shiftRun_static (2*2^v) (2*2^n) (2*2^v) (fastFactor v n) hb
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,fun z hz => not_or.mpr ⟨hf z hz,af z hz⟩⟩
    · simp [passes,hasOut,ho,ao]
    · rw [passes,sizeIR,hz,az]; omega
    · intro t; rw [passes,cost,hc,ac,Nat.succ_mul n]; omega

structure BlockState (M : Mem) (p q v : Nat) (lo hi : Nat → E2) (n : Nat) (s : St) : Prop where
  inv : Inv s.M
  state : MergeState s.M q v lo hi n
  keep : ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd s.M z = rd M z

theorem block_init (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q)
    (win : Windows p q (2*2^(v+1))) (lo hi : Nat → E2)
    (read : ∀ i < 2^v, rdE2 s.M (p+2*i) = lo i)
    (empty : ∀ i < 2*2^(v+1), rd s.M (q+i) = 0) :
    BlockState s.M p q v lo hi 0 (semXIR I (passes v 0) s) := by
  obtain ⟨hl,hr,bp,bq,sep⟩ := win
  have pow : 2^(v+1) = 2^v*2 := pow_succ _ _
  have rg : 193 < regs := by decide
  have h := shiftRun_sem 0 0 (2*2^v) 1 I s hs hz hp hq
    ⟨hl,hr,by omega,by omega,by omega⟩
  let t := semXIR I (passes v 0) s
  have cell (i : Nat) (hi' : i < 2*2^v) : rdK t.M (q+i) = rdK s.M (p+i) := by
    refine (h.out i hi').trans ?_
    simp only [Nat.add_zero,mul_one]
    rw [Lvm.X.rdK,empty i (by omega)]
    exact zero_add _
  refine ⟨h.inv,MergeState.zero ?_,fun z he ho => h.keep z he (by omega)⟩
  intro i hi'
  split
  · rw [← read i (by omega)]
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc q,Nat.add_assoc p,cell _ (by omega),cell _ (by omega)]
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [passes,Nat.add_assoc q,h.keep _ (by omega) (.inr (by omega)),h.keep _ (by omega) (.inr (by omega)),
      empty _ (by omega),empty _ (by omega)]
    rfl

theorem passes_sem (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q)
    (win : Windows p q (2*2^(v+1))) (lo hi : Nat → E2)
    (read : ∀ i < 2^v, rdE2 s.M (p+2*i) = lo i)
    (upper : ∀ i < 2^v, rdE2 s.M (p+2*2^v+2*i) = hi i)
    (empty : ∀ i < 2*2^(v+1), rd s.M (q+i) = 0) (n : Nat) (hn : n ≤ v+1) :
    BlockState s.M p q v lo hi n (semXIR I (passes v n) s) := by
  induction n with
  | zero => exact block_init v I s hs hz hp hq win lo hi read empty
  | succ n ih =>
    let u := semXIR I (passes v n) s
    have h := ih (by omega)
    obtain ⟨hl,hr,bp,bq,sep⟩ := win
    have pow : 2^(v+1) = 2^v*2 := pow_succ _ _
    have rg : 196 < regs := by decide
    have off := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ v by omega)
    have size : u.M.size = s.M.size := size_sem ..
    have shift := shiftRun_sem (2*2^v) (2*2^n) (2*2^v) (factor v n) I u h.inv (size.symm ▸ hz)
      ((h.keep 195 (by decide) (.inl (by omega))).trans hp)
      ((h.keep 196 (by decide) (.inl (by omega))).trans hq)
      ⟨by omega,by omega,by omega,by omega,by omega⟩
    rw [passes,semXIR_seq,fastFactor_eq]
    refine ⟨shift.inv,h.state.step (src := p) ?_ ⟨shift.out,fun z he _ ho => shift.keep z (by omega) ho⟩,?_⟩
    · intro i hi'
      rw [← upper i hi']
      unfold Lvm6.X.rdE2 Lvm.X.rdK
      rw [h.keep _ (by omega) (by omega),h.keep _ (by omega) (by omega)]
    · intro z he ho
      exact (shift.keep z he (by omega)).trans (h.keep z he ho)
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

/-- Local interface for a merge on two adjacent source halves. -/
structure BlockOk (v : Nat) (x : XIR) : Prop where
  wf : WF x
  loop : NoLoopT x
  silent : hasOut x = false
  writes : ∀ z, 193 < z → ¬ Writes x z
  run : ∀ (I : Array Word) (s : St), Inv s.M → XB.mem6B ≤ s.M.size →
    ∀ (p q : Nat), rd s.M 195 = toWord p → rd s.M 196 = toWord q →
    regs ≤ p → regs ≤ q → p+2*2^(v+1) ≤ XB.mem6B → q+2*2^(v+1) ≤ XB.mem6B →
    (p+2*2^(v+1) ≤ q ∨ q+2*2^(v+1) ≤ p) →
    ∀ (lo hi : Nat → E2), (∀ i < 2^v, rdE2 s.M (p+2*i) = lo i) →
    (∀ i < 2^v, rdE2 s.M (p+2*2^v+2*i) = hi i) →
    (∀ i < 2*2^(v+1), rd s.M (q+i) = 0) →
    let t := semXIR I x s
    Inv t.M ∧ (∀ i < 2^(v+1), rdE2 t.M (q+2*i) = merge v lo hi i) ∧
    ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd t.M z = rd s.M z

def stageStart (src dst h v : Nat) : XIR := .blk [
  .const 195 (toWord src),.const 196 (toWord dst),.const 197 (toWord (2^(h-(v+1))))]
def stageAdvance (v : Nat) : XIR := .blk [
  .const 194 (toWord (2*2^(v+1))),.op .add 195 195 194,.op .add 196 196 194]
def stageWalk (src dst h v : Nat) (x : XIR) : XIR :=
  .seq (stageStart src dst h v)
    (.loopK 198 197 (toWord (2^(h-(v+1)))) (.seq x (stageAdvance v)))

theorem stage_count (h v : Nat) (hh : h ≤ 17) : 2^(h-(v+1)) < (2:Nat)^64 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem stageWalk_static (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hh : h ≤ 17) :
    WF (stageWalk src dst h v x) ∧ NoLoopT (stageWalk src dst h v x) ∧
    hasOut (stageWalk src dst h v x) = false ∧
    sizeIR (stageWalk src dst h v x) = 23+sizeIR x ∧
    (∀ t, cost (stageWalk src dst h v x) t = 14+2^(h-(v+1))*(cost x t+9)) ∧
    ∀ z, 198 < z → ¬ Writes (stageWalk src dst h v x) z := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [stageWalk,stageStart,stageAdvance,WF,Prim.dst,ok.wf,Writes,
      ok.writes 198 (by decide),cTmp,regs]
  · simp [stageWalk,stageStart,stageAdvance,NoLoopT,ok.loop]
  · simp [stageWalk,stageStart,stageAdvance,hasOut,ok.silent]
  · simp [stageWalk,stageStart,stageAdvance,sizeIR,blkSteps]; omega
  · intro t
    simp [stageWalk,stageStart,stageAdvance,cost,blkSteps,toNat_toWord (stage_count h v hh)]
    ring
  · intro z hz
    simp [stageWalk,stageStart,stageAdvance,Writes,Prim.dst,ok.writes z (by omega),cTmp]; omega

structure StageWalkInv (M : Mem) (src dst v : Nat) (a : Nat → E2) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  read : rd s.M 195 = toWord (src+j*(2*2^(v+1)))
  write : rd s.M 196 = toWord (dst+j*(2*2^(v+1)))
  out : ∀ b < j, ∀ i < 2^(v+1),
    rdE2 s.M (dst+b*(2*2^(v+1))+2*i) = forward (v+1) (fun u => a (b*2^(v+1)+u)) i
  keep : ∀ z, 198 < z → (z < dst ∨ dst+j*(2*2^(v+1)) ≤ z) → rd s.M z = rd M z

theorem stageAdvance_sem (v : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    {p q : Nat} (hp : rd s.M 195 = toWord p) (hq : rd s.M 196 = toWord q) :
    let t := semXIR I (stageAdvance v) s
    Inv t.M ∧ rd t.M 195 = toWord (p+2*2^(v+1)) ∧ rd t.M 196 = toWord (q+2*2^(v+1)) ∧
    ∀ z, 196 < z → rd t.M z = rd s.M z := by
  refine ⟨inv_sem I (by simp [stageAdvance,WF,Prim.dst]) hs,?_⟩
  rw [stageAdvance,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,hp,hq,add_toWord]
  intro z hz
  simp [show z ≠ 194 by omega,show z ≠ 195 by omega,show z ≠ 196 by omega]

theorem stageWalk_entry (src dst h v : Nat) (a : Nat → E2) (M : Mem) (s : St)
    (hs : Inv s.M) (hz : s.M.size = M.size)
    (hp : rd s.M 195 = toWord src) (hq : rd s.M 196 = toWord dst)
    (hf : ∀ z, 198 < z → rd s.M z = rd M z) :
    StageWalkInv M src dst v a 0 ⟨entryK 198 197 (toWord (2^(h-(v+1)))) s.M,s.o⟩ := by
  refine ⟨inv_entryK hs (by decide),?_,?_,?_,fun _ hb => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide),zero_mul,Nat.add_zero,hp]
  · rw [entryK_frame _ (by decide) (by decide),zero_mul,Nat.add_zero,hq]
  · intro z he _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega),hf z he]

theorem stageWalk_start (src dst h v : Nat) (a : Nat → E2) (I : Array Word) (s : St)
    (hs : Inv s.M) :
    let t := semXIR I (stageStart src dst h v) s
    Inv t.M ∧ rd t.M 197 = toWord (2^(h-(v+1))) ∧
    StageWalkInv s.M src dst v a 0 ⟨entryK 198 197 (toWord (2^(h-(v+1)))) t.M,t.o⟩ := by
  let t := semXIR I (stageStart src dst h v) s
  have ht : Inv t.M := inv_sem I (by simp [stageStart,WF,Prim.dst]) hs
  have he : rd t.M 195 = toWord src ∧ rd t.M 196 = toWord dst ∧
      rd t.M 197 = toWord (2^(h-(v+1))) ∧ ∀ z, 198 < z → rd t.M z = rd s.M z := by
    unfold t stageStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz
    simp [show z ≠ 195 by omega,show z ≠ 196 by omega,show z ≠ 197 by omega]
  exact ⟨ht,he.2.2.1,stageWalk_entry src dst h v a s.M t ht (size_sem I _ s) he.1 he.2.1 he.2.2.2⟩

theorem stageWalk_block (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hv : v < h)
    (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer M src h v a) (zero : ∀ i < 2*2^h, rd M (dst+i) = 0)
    (j : Nat) (s : St) (hj : j < 2^(h-(v+1))) (hs : StageWalkInv M src dst v a j s) :
    let q := dst+j*(2*2^(v+1))
    let t := semXIR I x s
    Inv t.M ∧ (∀ i < 2^(v+1), rdE2 t.M (q+2*i) = forward (v+1) (fun u => a (j*2^(v+1)+u)) i) ∧
    ∀ z, 193 < z → (z < q ∨ q+2*2^(v+1) ≤ z) → rd t.M z = rd s.M z := by
  have bound := Layer.block_bound hv j hj
  let p := src+j*(2*2^(v+1))
  let q := dst+j*(2*2^(v+1))
  have read (k : Nat) (hk : k < 2*2^(v+1)) :
      rd s.M (p+k) = rd M (p+k) := by
    unfold regs at ls
    unfold p
    exact hs.keep _ (by omega) (by omega)
  have he (k : Nat) (hk : k+1 < 2*2^(v+1)) :
      rdE2 s.M (p+k) = rdE2 M (p+k) := by
    apply rdE2_of_frame (read k (by omega))
    rw [Nat.add_assoc]; exact read (k+1) hk
  have clear (k : Nat) (hk : k < 2*2^(v+1)) : rd s.M (q+k) = 0 := by
    unfold regs at ld
    unfold q
    rw [hs.keep _ (by omega) (by omega),Nat.add_assoc]
    exact zero _ (by omega)
  obtain ⟨hl,hr⟩ := ha.pair hv j hj
  have hp : p = src+2*(j*2^(v+1)) := by unfold p; rw [Nat.mul_left_comm j]
  have hw : 2^(v+1) = 2^v*2 := pow_succ _ _
  have hs' : XB.mem6B ≤ s.M.size := hz.trans_eq hs.size.symm
  have low (i : Nat) (hi : i < 2^v) :
      rdE2 s.M (p+2*i) = forward v (fun u => a (j*2^(v+1)+u)) i := by
    rw [he _ (by omega),hp]; exact hl i hi
  have high (i : Nat) (hi : i < 2^v) :
      rdE2 s.M (p+2*2^v+2*i) = forward v (fun u => a (j*2^(v+1)+(2^v+u))) i := by
    rw [Nat.add_assoc,he _ (by omega),hp,← Nat.add_assoc]; exact hr i hi
  obtain ⟨ht,out,keep⟩ := ok.run I s hs.inv hs' p q hs.read hs.write
    (by unfold p; omega) (by unfold q; omega) (by unfold p; omega) (by unfold q; omega)
    (by unfold p q; omega) _ _ low high clear
  refine ⟨ht,fun i hi => ?_,keep⟩
  rw [forward]
  exact out i hi

theorem stageWalk_step (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hv : v < h)
    (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer M src h v a) (zero : ∀ i < 2*2^h, rd M (dst+i) = 0)
    (j : Nat) (s : St) (hj : j < 2^(h-(v+1))) (hs : StageWalkInv M src dst v a j s) :
    StageWalkInv M src dst v a (j+1) (decS 198 (semXIR I (.seq x (stageAdvance v)) s)) := by
  let t := semXIR I x s
  obtain ⟨ht,out,keep⟩ := stageWalk_block src dst h v x ok hv I M hz ls ld bs bd sep a ha zero j s hj hs
  unfold regs at ld
  have hp := (keep 195 (by decide) (by omega)).trans hs.read
  have hq := (keep 196 (by decide) (by omega)).trans hs.write
  obtain ⟨hu,hr,hw,hf⟩ := stageAdvance_sem v I t ht hp hq
  let w := decS 198 (semXIR I (stageAdvance v) t)
  have same (z : Nat) (he : 198 < z) : rd w.M z = rd t.M z :=
    (rd_decS (by omega) _).trans (hf _ (by omega))
  rw [semXIR_seq]
  refine ⟨inv_decS hu (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,hs.size]
  · rw [rd_decS (by decide),hr,Nat.succ_mul j,Nat.add_assoc]
  · rw [rd_decS (by decide),hw,Nat.succ_mul j,Nat.add_assoc]
  · intro b hb i hi
    have hu' := rdE2_of_frame (same (dst+b*(2*2^(v+1))+2*i) (by omega))
      (same _ (by omega))
    refine hu'.trans ?_
    by_cases he : b = j
    · subst b; exact out i hi
    · have hbj : b < j := by omega
      have bound := Nat.mul_le_mul_right (2*2^(v+1)) (Nat.succ_le_of_lt hbj)
      rw [Nat.succ_mul] at bound
      exact (rdE2_of_frame (keep _ (by omega) (by omega)) (keep _ (by omega) (by omega))).trans
        (hs.out b hbj i hi)
  · intro z he ho
    rw [Nat.succ_mul] at ho
    exact (same z he).trans ((keep z (by omega) (by omega)).trans (hs.keep z he (by omega)))

theorem stageWalk_sem (src dst h v : Nat) (x : XIR) (ok : BlockOk v x) (hh : h ≤ 17)
    (hv : v < h) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ls : regs ≤ src) (ld : regs ≤ dst)
    (bs : src+2*2^h ≤ XB.mem6B) (bd : dst+2*2^h ≤ XB.mem6B)
    (sep : src+2*2^h ≤ dst ∨ dst+2*2^h ≤ src)
    (a : Nat → E2) (ha : Layer s.M src h v a) (zero : ∀ i < 2*2^h, rd s.M (dst+i) = 0) :
    let t := semXIR I (stageWalk src dst h v x) s
    Inv t.M ∧ Layer t.M dst h (v+1) a ∧
    ∀ z, 198 < z → (z < dst ∨ dst+2*2^h ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hu,hn,h0⟩ := stageWalk_start src dst h v a I s hs
  have he := loopK_run I (c := 198) (n := 197) (.seq x (stageAdvance v))
    (StageWalkInv s.M src dst v a) _ hu (by decide) (by decide) (by decide) hn
    (stage_count h v hh) h0 (stageWalk_step src dst h v x ok hv I s.M hz ls ld bs bd sep a ha zero)
  refine ⟨he.inv,?_,?_⟩
  · intro b hb i hi
    rw [mul_add,← Nat.add_assoc,Nat.mul_left_comm 2 b]
    exact he.out b hb i hi
  · intro z he' ho
    exact he.keep z he' (by rw [Layer.total hv]; exact ho)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open RowFold (Ready)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- The even stages reuse the low buffer. The odd stages use a second
buffer beyond the largest conversion window of 2^18 base-field words. -/
def bankAt (v : Nat) := if v%2 = 0 then lowBase else lowBase+2^19

theorem bank_limits (h v : Nat) (hh : h ≤ 17) :
    regs ≤ bankAt v ∧ lowBase ≤ bankAt v ∧ bankAt v ≤ lowBase+2^19 ∧
    bankAt v+2*2^h ≤ XB.mem6B := by
  have ha : regs ≤ lowBase := by decide
  have hb : lowBase+2^19+2*2^17 ≤ XB.mem6B := by decide
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  unfold bankAt; split <;> omega

theorem bank_disjoint (h v : Nat) (hh : h ≤ 17) :
    bankAt v+2*2^h ≤ bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ bankAt v := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  unfold bankAt; split_ifs <;> omega

theorem bank_windows (h v : Nat) (hh : h ≤ 17) :
    Windows (bankAt v) (bankAt (v+1)) (2*2^h) := by
  obtain ⟨hl,_,_,hu⟩ := bank_limits h v hh
  obtain ⟨hr,_,_,hb⟩ := bank_limits h (v+1) hh
  exact ⟨hl,hr,hu,hb,bank_disjoint h v hh⟩

theorem bank_target (l : Fin 3) (v : Nat) :
    RowFold.coeffBase + 2*RowFold.terms l ≤ bankAt v ∧
    bankAt v + 2*RowFold.terms l ≤ XB.mem6B := by
  obtain ⟨_,hl,_,hb⟩ := bank_limits 17 v le_rfl
  have ha : RowFold.coeffBase + 2*RowFold.terms l ≤ lowBase := by fin_cases l <;> decide
  have := (RowFold.terms_bound l).1
  exact ⟨ha.trans hl,by omega⟩

def layers (x : Nat → Nat → Nat → XIR) (h : Nat) : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (layers x h n) (x n (bankAt n) (bankAt (n+1)))

def LayerOk (x : Nat → Nat → Nat → XIR) (h : Nat) : Prop :=
  ∀ v < h, ∀ (I : Array Word) (s : St) (a : Nat → E2), Inv s.M → XB.mem6B ≤ s.M.size →
    Layer s.M (bankAt v) h v a →
    let t := semXIR I (x v (bankAt v) (bankAt (v+1))) s
    Inv t.M ∧ Layer t.M (bankAt (v+1)) h (v+1) a ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (z < bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ z) → rd t.M z = rd s.M z

theorem layers_static (x : Nat → Nat → Nat → XIR) (h n : Nat) {D C : Nat} (hn : n ≤ h)
    (hx : ∀ v < h, let p := x v (bankAt v) (bankAt (v+1))
      WF p ∧ NoLoopT p ∧ hasOut p = false ∧ sizeIR p ≤ D ∧ ∀ t, cost p t ≤ C) :
    WF (layers x h n) ∧ NoLoopT (layers x h n) ∧ hasOut (layers x h n) = false ∧
    sizeIR (layers x h n) ≤ 1+n*(D+1) ∧ ∀ t, cost (layers x h n) t ≤ 1+n*(C+1) := by
  induction n with
  | zero => simp [layers,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc⟩ := ih (by omega)
    obtain ⟨aw,al,ao,az,ac⟩ := hx n hn
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_⟩
    · simp [layers,hasOut,ho,ao]
    · rw [layers,sizeIR,Nat.succ_mul]; omega
    · intro t
      have := hc t
      have := ac t
      rw [layers,cost,Nat.succ_mul]; omega

theorem layers_sem (x : Nat → Nat → Nat → XIR) (h n : Nat) (hn : n ≤ h)
    (hx : LayerOk x h) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (a : Nat → E2) (read : ∀ i < 2^h, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (layers x h n) s
    Inv t.M ∧ Layer t.M (bankAt n) h n a ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (∀ v < n, z < bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ z) →
      rd t.M z = rd s.M z := by
  induction n with
  | zero => exact ⟨hs,Layer.zero read,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := semXIR I (layers x h n) s
    obtain ⟨hi,hl,ho,hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
    obtain ⟨ht,he,hr,hg⟩ := hx n hn I u a hi size hl
    exact ⟨ht,he,hr.trans ho,fun z hz' hout => (hg z hz' (hout n (by omega))).trans
      (hf z hz' (fun v hv => hout v (by omega)))⟩

theorem layers_ready (x : Nat → Nat → Nat → XIR) (h : Nat) (hh : h ≤ 17)
    (hx : LayerOk x h) (I : Array Word) {c : Digest} {π : Proof} {log : Log} {s : St}
    (hs : Ready c π log s) (a : Nat → E2)
    (read : ∀ i < 2^h, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (layers x h h) s
    Ready c π log t ∧ (∀ i < 2^h, rdE2 t.M (bankAt h+2*i) = forward h a i) ∧
    ∀ z, regs ≤ z → (z < lowBase ∨ lowBase+2^19+2*2^h ≤ z) → rd t.M z = rd s.M z := by
  let t := semXIR I (layers x h h) s
  obtain ⟨ht,hl,ho,hf⟩ := layers_sem x h h le_rfl hx I s hs.inv hs.size a read
  have keep (z : Nat) (hz : regs ≤ z) (hout : z < lowBase ∨ lowBase+2^19+2*2^h ≤ z) :
      rd t.M z = rd s.M z := by
    refine hf z hz (fun v _ => ?_)
    obtain ⟨_,ha,hb,_⟩ := bank_limits h (v+1) hh
    omega
  have size : t.M.size = s.M.size := size_sem ..
  refine ⟨⟨ht,size.symm ▸ hs.size,ho.trans hs.offset,?_,?_⟩,hl.finish,keep⟩
  · have hb : lowBase+2^19+2*2^h ≤ XB.mem6B := (bank_limits h 1 hh).2.2.2
    have eq : (fun k => rd t.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact keep _ (by unfold regs XB.mem6B; omega) (.inr (by omega))
    rw [eq]; exact hs.sorted
  · intro b i
    rw [← hs.points b i]
    have hn : Roots.height b ≤ 24 := by fin_cases b <;> decide
    have hi := i.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    obtain ⟨ha,hb,_⟩ := DomainLog.slot_bounds b.isLt (show i.val/4 < 2^22 by omega)
    have hc : DomainLog.base (b.val+1) ≤ lowBase := by
      unfold DomainLog.base lowBase; have := b.isLt; omega
    unfold DomainLog.point
    rw [keep _ (by omega) (.inl (by omega)),keep _ (by omega) (.inl (by omega))]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


theorem block_ok (v : Nat) (hv : v < 17) : BlockOk v (passes v (v+1)) := by
  obtain ⟨hw,hl,ho,_,_,hf⟩ := passes_static v (v+1) hv
  refine ⟨hw,hl,ho,hf,?_⟩
  intro I s hs hz p q hp hq ls ld bs bd sep lo hi read upper empty
  have h := passes_sem v I s hs hz hp hq ⟨ls,ld,bs,bd,sep⟩ lo hi read upper empty _ le_rfl
  exact ⟨h.inv,h.state.finish,h.keep⟩

def forwardStage (h v src dst : Nat) : XIR :=
  .seq (Zero.clearTarget dst (2*2^h)) (stageWalk src dst h v (passes v (v+1)))

theorem passes_cost (h v t : Nat) (hh : h ≤ 17) (hv : v < h) :
    2^(h-(v+1)) * (cost (passes v (v+1)) t+9) ≤ 805*2^h := by
  have hv' : v < 17 := by omega
  have he := (passes_static v (v+1) hv').2.2.2.2.1 t
  have ha := Nat.mul_le_mul_right (19+35*(2*2^v)) (show v+1 ≤ 17 by omega)
  have hp : 0 < (2:Nat)^v := by positivity
  have hb : cost (passes v (v+1)) t+9 ≤ 805*2^(v+1) := by
    rw [pow_succ]; omega
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hv]

theorem forwardStage_static (h : Nat) (hh : h ≤ 17) (v : Nat) (hv : v < h) (src dst : Nat) :
    WF (forwardStage h v src dst) ∧ NoLoopT (forwardStage h v src dst) ∧
    hasOut (forwardStage h v src dst) = false ∧ sizeIR (forwardStage h v src dst) ≤ 1037 ∧
    ∀ t, cost (forwardStage h v src dst) t ≤ 29+823*2^h := by
  have hv' : v < 17 := by omega
  have hb : 2*2^h < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  obtain ⟨a,b,c,d,e,_⟩ := Zero.clearTarget_static dst _ hb
  obtain ⟨f,g,j,k,m,_⟩ := stageWalk_static src dst h v _ (block_ok v hv') hh
  have hs := (passes_static v (v+1) hv').2.2.2.1
  refine ⟨⟨a,f⟩,⟨b,g⟩,by simp [forwardStage,hasOut,c,j],?_,?_⟩
  · rw [forwardStage,sizeIR,d,k,hs]; omega
  · intro t
    have := passes_cost h v t hh hv
    rw [forwardStage,cost,e,m]; omega

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


theorem forwardStage_ok (h : Nat) (hh : h ≤ 17) : LayerOk (forwardStage h) h := by
  intro v hv I s a hs hz read
  obtain ⟨ls,ld,bs,bd,sep⟩ := bank_windows h v hh
  let src := bankAt v
  let dst := bankAt (v+1)
  let u := semXIR I (Zero.clearTarget dst (2*2^h)) s
  have clear := Zero.clearTarget_words dst _ ld bd I s hs hz
  have size : XB.mem6B ≤ u.M.size := clear.size.symm ▸ hz
  have hu : Layer u.M src h v a := by
    intro b hb i hi
    have bound : b*2^v+i < 2^h := by
      have hh' := Nat.mul_le_mul_right (2^v) hb
      rw [Nat.succ_mul b,← pow_add,Nat.sub_add_cancel hv.le] at hh'
      omega
    rw [← read b hb i hi]
    have rg : 35 < regs := by decide
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    unfold src dst at *
    rw [clear.keep _ (by omega) (by omega),clear.keep _ (by omega) (by omega)]
  obtain ⟨ht,out,keep⟩ := stageWalk_sem src dst h v _ (block_ok v (by omega)) hh hv
    I u clear.inv size ls ld bs bd sep a hu clear.written
  have rg : 209 < regs := by decide
  refine ⟨ht,out,?_,?_⟩
  · exact (keep 209 (by decide) (.inl (by unfold dst; omega))).trans
      (clear.keep 209 (by decide) (.inl (by omega)))
  · intro z hr ho
    exact (keep z (by omega) ho).trans (clear.keep z (by omega) ho)

def convertTarget (h : Nat) : XIR := layers (forwardStage h) h h

theorem convertTarget_static (h : Nat) (hh : h ≤ 17) :
    WF (convertTarget h) ∧ NoLoopT (convertTarget h) ∧ hasOut (convertTarget h) = false ∧
    sizeIR (convertTarget h) ≤ 1+h*1038 ∧
    ∀ t, cost (convertTarget h) t ≤ 1+h*(29+823*2^h+1) :=
  layers_static (forwardStage h) h h (D := 1037) (C := 29+823*2^h) le_rfl
    (fun v hv => forwardStage_static h hh v hv _ _)

def buildTarget (l : Fin 3) : XIR :=
  .seq (paddedInput l) (.seq (convertTarget (stages l)) (reverseTarget l (bankAt (stages l))))

theorem buildTarget_sem (l : Fin 3) {c : Digest} {π : Proof} {log : Log} {s : St}
    (h : RowFold.Ready c π log s) (hlen : 12082 ≤ π.size)
    (msg : Nat → Nat → K) (out : l ≠ 2 → Delivered (parentLevel l) s.M msg) :
    let t := semXIR (crTape c π log) (buildTarget l) s
    RowFold.Ready c π log t ∧ RowFold.Table l (message (RowFold.terms l) (inputCoeff l π msg)) t.M := by
  let I := crTape c π log
  obtain ⟨hh,_,hb,_⟩ := stages_bound l
  obtain ⟨hu,ha⟩ := paddedInput_sem l h hlen msg out
  obtain ⟨hv,he,_⟩ := layers_ready (forwardStage (stages l)) _ hh (forwardStage_ok _ hh)
    I hu _ ha
  obtain ⟨hl,hr⟩ := bank_target l (stages l)
  obtain ⟨ht,table,_⟩ := reverseTarget_ready l _ I hv hl hr (inputCoeff l π msg)
    (fun i hi => he i (hi.trans_le hb))
  exact ⟨ht,table⟩

theorem buildTarget_static (l : Fin 3) :
    WF (buildTarget l) ∧ NoLoopT (buildTarget l) ∧ hasOut (buildTarget l) = false ∧
    sizeIR (buildTarget l) ≤ sizeIR (paddedInput l) + (45+stages l*1038) ∧
    ∀ t, cost (buildTarget l) t ≤ cost (paddedInput l) t +
      (17+stages l*(30+823*2^stages l)+26*RowFold.terms l) := by
  obtain ⟨a,b,c,_,_⟩ := paddedInput_static l
  obtain ⟨d,e,f,g,j⟩ := convertTarget_static _ (stages_bound l).1
  obtain ⟨k,m,n,o,p,_⟩ := reverseTarget_static l (bankAt (stages l))
  refine ⟨⟨a,d,k⟩,⟨b,e,m⟩,by simp [buildTarget,hasOut,c,f,n],?_,?_⟩
  · rw [buildTarget,sizeIR,sizeIR,o]; omega
  · intro t
    have hc := j t
    rw [show 29+823*2^stages l+1 = 30+823*2^stages l by omega] at hc
    rw [buildTarget,cost,cost,p]; omega

theorem buildTarget_budget (t : Nat) :
    sizeIR (buildTarget 0) + sizeIR (buildTarget 1) + sizeIR (buildTarget 2) ≤ 54835 ∧
    cost (buildTarget 0) t + cost (buildTarget 1) t + cost (buildTarget 2) t ≤ 1930528575 := by
  obtain ⟨hz,hc⟩ := paddedInput_budget t
  have hs (l : Fin 3) := (buildTarget_static l).2.2.2.1
  have ht (l : Fin 3) := (buildTarget_static l).2.2.2.2 t
  have add6 (a b c d e f g h i : Nat) (ha : a ≤ d+g) (hb : b ≤ e+h) (hc : c ≤ f+i) :
      a+b+c ≤ d+e+f+(g+h+i) := by omega
  constructor
  · refine (add6 _ _ _ _ _ _ _ _ _ (hs 0) (hs 1) (hs 2)).trans ?_
    rw [hz]; decide
  · refine (add6 _ _ _ _ _ _ _ _ _ (ht 0) (ht 1) (ht 2)).trans ?_
    rw [hc]; decide
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds Ready)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
open RowFold (loadChallenges Table Challenges AnswerBuffer wireRounds)

/-- Rebuild the answer buffer from the log immediately before consuming
it. No assumption about replay scratch surviving polynomial recovery. -/
def prepareLevel (replay : XIR) (l : Fin 3) : XIR :=
  .seq (buildTarget l) (.seq replay (loadChallenges ansB l))

structure ReplayOk (x : XIR) : Prop where
  wf : WF x
  silent : hasOut x = false
  safe : SafeRun x
  size : sizeIR x ≤ 80000
  steps : ∀ t, cost x t ≤ 150520 + 240*t

theorem prepare_ok {x : XIR} (h : ReplayOk x) : PrepOk (prepareLevel x) where
  wf l := ⟨(buildTarget_static l).1,h.wf,(RowFold.loadChallenges_static ansB l).1⟩
  silent l := by
    simp [prepareLevel,hasOut,h.silent,(buildTarget_static l).2.2.1,
      (RowFold.loadChallenges_static ansB l).2.2.1]
  safe l := (SafeRun.fixed (buildTarget_static l).2.1).seq (buildTarget_static l).1
    (h.safe.seq h.wf (SafeRun.fixed (RowFold.loadChallenges_static ansB l).2.1))
  size := by
    have := (buildTarget_budget 0).1
    have := (RowFold.loadChallenges_budget ansB 0).1
    have := h.size
    simp only [prepareLevel,sizeIR]; omega
  steps t := by
    have := (buildTarget_budget t).2
    have := (RowFold.loadChallenges_budget ansB t).2
    have := h.steps t
    simp only [prepareLevel,cost]; omega

theorem prepared_body_ok {x : XIR} (h : ReplayOk x) : Index.BodyOk (body (prepareLevel x)) :=
  body_ok (prepare_ok h)

def Replays (x : XIR) (c : Digest) (π : Proof) (log : Log) (a : Wire.Answers) :=
  ∀ (s : St), Ready c π log s →
    let t := semXIR (crTape c π log) x s
    Ready c π log t ∧ AnswerBuffer ansB a t.M ∧
    ∀ l P, Table l P s.M → Table l P t.M

theorem prepare_sem {x : XIR} (l : Fin 3) {c : Digest} {π : Proof} {log : Log} {s : St}
    (h : Ready c π log s) (hlen : 12082 ≤ π.size)
    (f : Wire.Front) (a : Wire.Answers) (hx : Replays x c π log a)
    (msg : Nat → Nat → K) (out : l ≠ 2 → Delivered (parentLevel l) s.M msg) :
    let t := semXIR (crTape c π log) (prepareLevel x l) s
    Ready c π log t ∧ Challenges l (wireRounds f a l) t.M ∧
      Table l (message (RowFold.terms l) (inputCoeff l π msg)) t.M := by
  obtain ⟨hu,table⟩ := buildTarget_sem l h hlen msg out
  obtain ⟨hv,buf,keep⟩ := hx _ hu
  have layout : RowFold.BufferLayout ansB l := by unfold RowFold.BufferLayout; fin_cases l <;> decide
  obtain ⟨ht,hc,_,hf⟩ := RowFold.loadChallenges_ready ansB l layout (crTape c π log) _ hv f a buf
  exact ⟨ht,hc,hf.table (keep _ _ table)⟩
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Wire
open RecursionFast
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {L : Log}

/-- Every parent uses two 32-byte digests, including any sibling read from the proof. -/
theorem parents_bytes (p : ByteArray) (done : Nat → Nodes → OProg Bool)
    (n : Nat) (ns : Nodes) (off : Nat) (out : Nodes)
    (h : (parents p done n ns off out).runLog L = some true) :
    ∃ o os, (done o os).runLog L = some true ∧
      off+64*os.length = o+32*ns.length+64*out.length ∧ os.length ≤ ns.length+out.length := by
  induction n generalizing ns off out with
  | zero =>
    cases ns with
    | nil => exact ⟨off,out.reverse,h,by simp,by simp⟩
    | cons => simp [parents,OProg.runLog] at h
  | succ n ih =>
    cases ns with
    | nil => exact ⟨off,out.reverse,h,by simp,by simp⟩
    | cons e more =>
      obtain ⟨j,d⟩ := e
      rw [parents] at h
      by_cases paired : (j%2 == 0 && more.head?.map Prod.fst == some (j+1)) = true
      · obtain ⟨he,hhead⟩ := Bool.and_eq_true_iff.mp paired
        have even := eq_of_beq he
        cases more with
        | nil => simp at hhead
        | cons f tail =>
          obtain ⟨k,u⟩ := f
          have hk : k = j+1 := by simpa using hhead
          subst k
          simp only [even,beq_self_eq_true,List.head?_cons,Option.map_some,Bool.and_self,
            ↓reduceIte,Option.getD_some,List.drop_succ_cons,List.drop_zero] at h
          split at h
          next =>
            obtain ⟨v,_,hr⟩ := Merkle.query_hit h
            obtain ⟨o,os,hd,he,hb⟩ := ih _ _ _ hr
            refine ⟨o,os,hd,?_,?_⟩ <;> simp only [List.length_cons] at he hb ⊢ <;> omega
          next => simp [OProg.runLog] at h
      · simp only [paired,Bool.false_eq_true,↓reduceIte] at h
        split at h
        next =>
          obtain ⟨v,_,hr⟩ := Merkle.query_hit h
          obtain ⟨o,os,hd,he,hb⟩ := ih _ _ _ hr
          refine ⟨o,os,hd,?_,?_⟩ <;> simp only [List.length_cons] at he hb ⊢ <;> omega
        next => simp [OProg.runLog] at h

theorem path_bytes (p : ByteArray) (root : Digest) (done : Nat → OProg Bool)
    (n off : Nat) (ns : Nodes) (h : (path p root done n off ns).runLog L = some true) :
    ∃ o, (done o).runLog L = some true ∧ 0 < ns.length ∧ off+32*(n+1) ≤ o+32*ns.length := by
  induction n generalizing off ns with
  | zero =>
    rw [path] at h
    split at h
    next he =>
      have eq := eq_of_beq he
      subst ns
      exact ⟨off,h,by simp,by simp⟩
    next => simp [OProg.runLog] at h
  | succ n ih =>
    rw [path] at h
    obtain ⟨u,os,hr,he,hb⟩ := parents_bytes _ _ _ _ _ _ h
    obtain ⟨o,hd,hpos,hb'⟩ := ih _ _ hr
    simp only [List.length_nil] at he hb
    exact ⟨o,hd,by omega,by omega⟩

theorem leaves_bytes (p : ByteArray) (i w : Nat) (done : Nat → Nodes → Rows → OProg Bool)
    (js : List Nat) (off : Nat) (ns : Nodes) (rs : Rows)
    (h : (leaves p i w done js off ns rs).runLog L = some true) :
    ∃ o os rows, (done o os rows).runLog L = some true ∧ off+w*os.length = o+w*ns.length := by
  induction js generalizing off ns rs with
  | nil => exact ⟨off,ns.reverse,rs.reverse,h,by simp⟩
  | cons j js ih =>
    rw [leaves] at h
    split at h
    next =>
      obtain ⟨d,_,hr⟩ := Merkle.query_hit h
      obtain ⟨o,os,rows,hd,he⟩ := ih _ _ _ hr
      rw [List.length_cons,Nat.mul_succ] at he
      exact ⟨o,os,rows,hd,by omega⟩
    next => simp [OProg.runLog] at h

theorem domain_bytes (i : Nat) (rs : Rows) (done : Opened → OProg Bool)
    (js : List Nat) (out : Opened) (h : (domain i rs done js out).runLog L = some true) :
    ∃ ys, (done ys).runLog L = some true := by
  induction js generalizing out with
  | nil => exact ⟨out.reverse,h⟩
  | cons j js ih =>
    rw [domain] at h
    cases he : rs.lookup j with
    | none => simp [he,OProg.runLog] at h
    | some row =>
      simp only [he] at h
      obtain ⟨d,_,hr⟩ := Merkle.query_hit h
      exact ih _ hr

theorem level_bytes (p : Proof) (a : Answers) (i k n m w off : Nat) (root : Digest)
    (done : Nat → Opened → OProg Bool) (hw : 32 ≤ w)
    (h : (level p a i k n m w off root done).runLog L = some true) :
    ∃ o ys, (done o ys).runLog L = some true ∧ off+32*n+w ≤ o := by
  unfold level at h
  obtain ⟨u,ns,rs,hp,he⟩ := leaves_bytes _ _ _ _ _ _ _ _ h
  obtain ⟨o,hr,hn,hb⟩ := path_bytes _ _ _ _ _ _ hp
  obtain ⟨ys,hd⟩ := domain_bytes _ _ _ _ _ hr
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at he
  have ht := Nat.mul_le_mul_left (w-32) (show 1 ≤ ns.length from hn)
  rw [Nat.mul_one,Nat.sub_mul] at ht
  have hb' := Nat.mul_le_mul_right ns.length hw
  exact ⟨o,ys,hd,by omega⟩

theorem accepted_bytes (check : Decision) (vk c : Digest) (p : Proof) (log : Log)
    (h : (verify check vk c p).runLog log = some true) : 14946 ≤ p.size := by
  rw [verify] at h
  cases he : decode vk c p with
  | none => simp [he,OProg.runLog] at h
  | some f =>
    simp only [he] at h
    obtain ⟨a,_,_,h0⟩ := Merkle.chain_hit _ _ _ _ _ _ h
    obtain ⟨o,r,h1,hr⟩ := level_bytes _ _ _ _ _ _ _ _ _ _ (by decide) h0
    obtain ⟨u,s,h2,hs⟩ := level_bytes _ _ _ _ _ _ _ _ _ _ (by decide) h1
    obtain ⟨v,t,h3,ht⟩ := level_bytes _ _ _ _ _ _ _ _ _ _ (by decide) h2
    have hv : v = p.size := eq_of_beq (Bool.and_eq_true_iff.mp (Option.some.inj h3)).1
    omega

theorem minimum_size (check : Decision) (vk c : Digest) (p : Proof) (log : Log)
    (h : (verify check vk c p).runLog log = some true) : 14200 ≤ p.size :=
  le_trans (by decide) (accepted_bytes check vk c p log h)

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Merkle
open RecursionFast Lvm.X Wire
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Only the seed is independent of the preceding answer. -/
def chainTarget (f : Front) (p : Nat) (st : Digest) : ByteArray :=
  if p = 0 then Wire.seed else bytes st ++ (f.msgs[p]?.getD .empty)

def ChainCap (f : Front) : Prop :=
  ∀ p : Nat, 0 < p → 32 + (f.msgs[p]?.getD ByteArray.empty).size ≤ queryCap

theorem chainCap_of_log {f : Front} {L : Log} {a : Answers}
    (size : f.msgs.size = 358) (cap : ∀ e ∈ L, e.1.size ≤ queryCap)
    (hit : replay L f 358 0 .empty #[] = some a) : ChainCap f := by
  intro p hp
  by_cases he : p < 358
  · obtain ⟨st,d,mem⟩ := replay_record _ _ _ _ _ _ hit p hp he
    have hs := cap _ mem
    change (bytes st ++ (f.msgs[p]?.getD .empty)).size ≤ queryCap at hs
    rw [ByteArray.size_append,show (bytes st).size = 32 from st.size_toArray] at hs
    exact hs
  · rw [Array.getElem?_eq_none (by omega)]
    decide

theorem chain_state {f : Front} (cap : ChainCap f) (p : Nat) (st : Digest) (hp : 0 < p) :
    stateIn (chainTarget f p st) = some st := by
  have hd : (chainTarget f p st).data.toList =
      st.toList ++ (f.msgs[p]?.getD ByteArray.empty).data.toList := by
    rw [chainTarget,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append]; rfl
  have hz : (chainTarget f p st).size = 32 + (f.msgs[p]?.getD ByteArray.empty).size := by
    rw [chainTarget,ite_eq_right hp.ne',ByteArray.size_append,show (bytes st).size = 32 from st.size_toArray]
  have hl : (chainTarget f p st).data.toList.length = (chainTarget f p st).size := Array.length_toList
  rw [stateIn,ite_eq_left ⟨by omega,hz.trans_le (cap p hp)⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn,List.getD_eq_getElem _ _ (by omega),List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega),Vector.getElem_toList]

/-- Every replayed digest is the first log answer for the corresponding
chain target. This statement does not need the state-hit exclusion. -/
theorem replay_fm (f : Front) (L : Log) (st₀ : Digest)
    (seed : f.msgs[0]? = some Wire.seed) (n k : Nat) (st : Digest) (a z : Answers)
    (prev : fmPrev (chainTarget f) st₀ L k = some st) (size : a.size = k)
    (earlier : ∀ i < k, a[i]? = fmAns (chainTarget f) st₀ L i)
    (hit : replay L f n k (if k = 0 then .empty else bytes st) a = some z) :
    z.size = k+n ∧ ∀ i < k+n, z[i]? = fmAns (chainTarget f) st₀ L i := by
  induction n generalizing k st a with
  | zero =>
    rw [replay,Option.some.injEq] at hit
    subst z
    exact ⟨size,earlier⟩
  | succ n ih =>
    rw [replay,Option.bind_eq_some_iff] at hit
    obtain ⟨e,he,hr⟩ := hit
    have eq : (if k = 0 then ByteArray.empty else bytes st) ++ (f.msgs[k]?.getD .empty) =
        chainTarget f k st := by
      by_cases h : k = 0
      · rw [h,chainTarget,ite_eq_left rfl,ite_eq_left rfl,seed]; rfl
      · simp [chainTarget,h]
    rw [eq] at he
    have ans : fmAns (chainTarget f) st₀ L k = some e.2 := by
      rw [fmAns_eq,prev,Option.bind_some,he]; rfl
    have step : ∀ i < k+1, (a.push e.2)[i]? = fmAns (chainTarget f) st₀ L i := by
      intro i hi
      by_cases hk : i = k
      · subst i
        rw [Array.getElem?_push,size,ite_eq_left rfl,ans]
      · rw [Array.getElem?_push,ite_eq_right (by omega),earlier i (by omega)]
    have res := ih (k+1) e.2 (a.push e.2) ans (by rw [Array.size_push,size]) step
      (by rw [ite_eq_right (by omega)]; exact hr)
    rwa [show k+(n+1) = k+1+n by omega]

theorem scan_answers (f : Front) (L : Log) (st₀ : Digest) (a : Answers)
    (seed : f.msgs[0]? = some Wire.seed) (cap : ChainCap f) (clean : ¬ StateHit L)
    (hit : replay L f 358 0 .empty #[] = some a) :
    let scan := scanC (chainTarget f) 358 st₀ L
    a.size = 358 ∧ scan.1 = 358 ∧ ∀ k < 358, scan.2.2[k]? = a[k]? := by
  let scan := scanC (chainTarget f) 358 st₀ L
  have inv : ScanInv (chainTarget f) 358 st₀ L scan := scanC_fm (chain_state cap) clean
  obtain ⟨size,all⟩ := replay_fm f L st₀ seed 358 0 st₀ #[] a rfl rfl (by simp) hit
  change a.size = 358 at size
  have same (k : Nat) (hk : k < 358) : scan.2.2[k]? = a[k]? :=
    (inv.2.2.2 k hk).trans (all k hk).symm
  refine ⟨size,le_antisymm inv.2.1 ?_,same⟩
  by_contra! h
  have e := same scan.1 h
  rw [List.getElem?_eq_none inv.1.le,Array.getElem?_eq_getElem (h.trans_eq size.symm)] at e
  contradiction

theorem chain_answers {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size+7)/8 = pL) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c π L).length ≤ 2^64)
    (f : Front) (st₀ : Digest) (a : Answers)
    (seed : f.msgs[0]? = some Wire.seed) (cap : ChainCap f) (clean : ¬ StateHit L)
    (hit : replay L f 358 0 .empty #[] = some a)
    {tab : List Word} {sd : XIR}
    (hT : TabW (extractorInput c π L).toArray (chainTarget f) 358 tab)
    (hsd : SeedOK sd (extractorInput c π L).toArray Wire.seed)
    (s : St) (hM : Inv s.M) (hz : chEnd ≤ s.M.size) :
    let t := semXIR (extractorInput c π L).toArray (chainIR pL 358 tab sd) s
    RowFold.AnswerBuffer ansB a t.M ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨size,len,same⟩ := scan_answers f L st₀ a seed cap clean hit
  obtain ⟨_,read,keep⟩ := chainIR_sem c π L hs hq ht (st₀ := st₀)
    (by decide : 358 < 2^11) hT hsd (by rfl) s hM hz
  refine ⟨⟨size,fun k hk b hb => ?_⟩,keep⟩
  rw [read k (hk.trans_eq len.symm) b (by omega),
    List.getD_eq_getElem?_getD (l := (scanC (chainTarget f) 358 st₀ L).2.2),same k hk]
  rfl

end Lvm6.Balanced.Merkle

/- Adapted from the pinned recursion.fast submission's ShortFrontBMachine.lean,
which credits ShortFrontMachine, ShortFrontDenseIO, ShortFrontChain and
SmallCapsVirtualTape. Balanced uses a 14,408-byte logical prefix. The
scratch layout, chain seed and dynamic physical log offset are unchanged. -/
namespace Lvm6.Balanced.Dense
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Lvm6.CompactB (DenseScratchZero address_index boundsOk_of_noLoopT' denseBase
  denseRegion_high last_pred_zero loadPL loadPL_eq_const_val mem_eq_of_reads
  noLoop_loadPL noLoop_startDyn noTape_ans noTape_stores pLSlot
  rDenseAux rDensePos rDenseTmp rd_setScratch_other read_scratch_pos
  read_scratch_tmp reset_after_write sem_other_tape separate setScratch
  startDyn tape_length_eq wf_loadPL wf_startDyn)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

abbrev denseWordsB : Nat := 1775
abbrev logicalFrontB : Nat := 14200

/-- Redirect tape reads in `[5, 5 + denseWordsB)` to RAM `[denseBase, denseBase + denseWordsB)`. -/
def denseInput (dst addr : Nat) : XIR :=
  .seq (.blk [.const rDenseTmp 5, .op .sub rDensePos addr rDenseTmp,
      .const rDenseTmp (toWord denseWordsB), .op .ltu rDenseTmp rDensePos rDenseTmp])
    (.seq (.ite rDenseTmp
      (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
        (.load dst rDensePos))
      (.input dst addr))
      (.blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]))

def denseQuery : XIR :=
  .seq (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh])
    (.seq (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4))
        (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) (denseInput rE rAd4)))
      (.blk [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]))

def denseWord (N : Nat) : XIR :=
  .seq (denseInput rWd rWp) (.seq (.blk [.const rKd 0, .op .eq rZ rEo rKd])
    (.seq (.ite rZ lenIR (.seq (.blk [.op .ltu rZ rQw rEo]) (.ite rZ (ansIR N) denseQuery)))
      (.blk [.op .add rWp rWp cOne])))

def denseCntBody : XIR :=
  .seq (denseInput rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
    .op .add rP rP rKc]))

theorem wf_denseInput (d a : Nat) (hd : 4 ≤ d) : WF (denseInput d a) := by
  simp +decide [denseInput, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux, hd]

theorem noLoop_denseInput (d a : Nat) : NoLoopT (denseInput d a) := by
  simp [denseInput, NoLoopT]

theorem wf_denseCntBody : WF denseCntBody :=
  ⟨wf_denseInput _ _ (by decide), by simp +decide [WF]⟩

theorem wf_denseWord (N : Nat) : WF (denseWord N) := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, WF, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0,
    rS1, rS2, rS3, rKd, rMk5, rKc, rT2, rDensePos, rDenseTmp, rDenseAux]

theorem not_writes_denseWord_rCC (N : Nat) : ¬ Writes (denseWord N) Lvm.X.rCC := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, Writes, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0, rS1,
    rS2, rS3, rKd, rMk5, rKc, rT2, Lvm.X.rCC, rDensePos, rDenseTmp, rDenseAux]

private theorem denseStores_noOut : ∀ (b : ℕ) (ws : List Word), hasOut (storesIR b ws) = false
  | _, [] => rfl
  | b, _ :: ws => by simp only [storesIR, hasOut, denseStores_noOut (b + 1) ws, Bool.or_false]

def DenseTape (physical virtual : Array Word) (s : St) : Prop :=
  ∀ a : Word, virtual.getD a.toNat 0 =
    if 5 ≤ a.toNat ∧ a.toNat < 5 + denseWordsB then
      Lvm.X.rd s.M (denseBase + (a.toNat - 5))
    else physical.getD a.toNat 0

theorem logical_address (a : Word) :
    (a - 5).toNat < denseWordsB ↔ 5 ≤ a.toNat ∧ a.toNat < 5 + denseWordsB := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 5 + a.toNat) % 2 ^ 64 < denseWordsB ↔ _
  have hUpper := a.isLt
  simp only [denseWordsB] at *
  by_cases hLow : 5 ≤ a.toNat
  · have cut : 2 ^ 64 - 5 + a.toNat = 2 ^ 64 + (a.toNat - 5) := by omega
    rw [cut, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), and_iff_right hLow]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem DenseTape.transfer {physical virtual : Array Word} {a b : St}
    (h : DenseTape physical virtual a)
    (keep : ∀ j < denseWordsB, Lvm.X.rd b.M (denseBase + j) = Lvm.X.rd a.M (denseBase + j)) :
    DenseTape physical virtual b := by
  intro address
  rw [h address]
  split
  · rename_i fit
    rw [keep _ (by omega)]
  · rfl

private theorem nat_registers (s : St) (h : Inv s.M) :
    rDensePos < s.M.size ∧ rDenseTmp < s.M.size ∧ rDenseAux < s.M.size := by
  have hSz := h.1
  change 256 ≤ s.M.size at hSz
  unfold rDensePos rDenseTmp rDenseAux
  omega

theorem dense_prepare (physical : Array Word) (s : St) (a : Nat) (hInv : Inv s.M)
    (ha : separate a) (hz : DenseScratchZero s) :
    let j := Lvm.X.rd s.M a - 5
    let flag := XOp.ltu.eval j (toWord denseWordsB)
    semXIR physical (.blk [.const rDenseTmp 5, .op .sub rDensePos a rDenseTmp,
      .const rDenseTmp (toWord denseWordsB), .op .ltu rDenseTmp rDensePos rDenseTmp]) s =
      ⟨setScratch s.M j flag 0, s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  obtain ⟨hApos, hAtmp, hAaux⟩ := ha
  have hPt : rDensePos ≠ rDenseTmp := by decide
  have hTp : rDenseTmp ≠ rDensePos := by decide
  have hAT : rDenseAux ≠ rDenseTmp := by decide
  have hAP : rDenseAux ≠ rDensePos := by decide
  have hPA : rDensePos ≠ rDenseAux := by decide
  have hTA : rDenseTmp ≠ rDenseAux := by decide
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, rd_set_self hTmp,
    XOp.eval, St.mk.injEq]
  change _ = setScratch s.M _ _ _ ∧ _
  constructor
  · apply mem_eq_of_reads (by simp)
    intro i
    have hzA := hz.2.2
    by_cases hs1 : i = rDensePos
    · subst i
      simp [setScratch, hPos, hTmp, hTp, hAP, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs2 : i = rDenseTmp
    · subst i
      simp [setScratch, hPos, hTmp, hTp, hAT, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs3 : i = rDenseAux
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hTp, hPA, hTA, hzA]
    · simp [setScratch, rd_set_ne (Ne.symm hs1), rd_set_ne (Ne.symm hs2), rd_set_ne (Ne.symm hs3)]
  · trivial

theorem offset_base_value (j : Word) (fit : j.toNat < denseWordsB) :
    (j + toWord denseBase).toNat = denseBase + j.toNat := by
  rw [BitVec.toNat_add, toNat_toWord (by decide), Nat.mod_eq_of_lt]
  · omega
  · change j.toNat + 33488896 < 2 ^ 64
    unfold denseWordsB at fit
    omega

private theorem reset_blocks (I : Array Word) (s : St) :
    semXIR I (.blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]) s =
      ⟨setScratch s.M 0 0 0, s.o⟩ := rfl

private theorem select_scratch (M : Mem) (p q r x y : Word) :
    ((setScratch M p q r).setIfInBounds rDenseAux y).setIfInBounds rDensePos x =
      setScratch M x q y := by
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases hp : i = rDensePos
  · subst i
    by_cases fit : 212 < M.size <;> simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux, fit]
  by_cases hq : i = rDenseTmp
  · subst i
    simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux]
  by_cases hr : i = rDenseAux
  · subst i
    simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux]
  · simp [setScratch, Ne.symm hp, Ne.symm hq, Ne.symm hr]

theorem dense_load (I : Array Word) (s : St) (j : Word) (d : Nat)
    (hInv : Inv s.M) (hIdx : j.toNat < denseWordsB) :
    semXIR I (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
      (.load d rDensePos)) ⟨setScratch s.M j 1 0, s.o⟩ =
      ⟨(setScratch s.M (j + toWord denseBase) 1 (toWord denseBase)).setIfInBounds
        d (Lvm.X.rd s.M (denseBase + j.toNat)), s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have hsep : separate (denseBase + j.toNat) := by
    unfold separate rDensePos rDenseTmp rDenseAux denseBase
    omega
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
    rd_set_ne (show rDenseAux ≠ rDensePos by decide), read_scratch_pos _ _ _ _ hPos,
    rd_set_self (show rDenseAux < (setScratch s.M j 1 0).size by simpa using hAux), XOp.eval,
    select_scratch]
  rw [offset_base_value _ hIdx, rd_setScratch_other _ _ _ _ _ hsep]

theorem denseInput_exact (physical virtual : Array Word) (s : St) (d a : Nat)
    (hInv : Inv s.M) (hTape : DenseTape physical virtual s) (hZero : DenseScratchZero s)
    (hd : separate d) (ha : separate a) :
    semXIR physical (denseInput d a) s = semXIR virtual (.input d a) s := by
  let address := Lvm.X.rd s.M a
  let j := address - 5
  have hj : j.toNat < denseWordsB ↔ 5 ≤ address.toNat ∧ address.toNat < 5 + denseWordsB :=
    logical_address address
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have flag : XOp.ltu.eval j (toWord denseWordsB) = if j.toNat < denseWordsB then 1 else 0 := by
    simp only [XOp.eval, BitVec.lt_def, toNat_toWord (by decide : denseWordsB < 2 ^ 64)]
  unfold denseInput
  rw [semXIR_seq, dense_prepare physical s a hInv ha hZero]
  change semXIR physical _ ⟨setScratch s.M j (XOp.ltu.eval j (toWord denseWordsB)) 0, s.o⟩ = _
  rw [flag]
  by_cases fits : j.toNat < denseWordsB
  · rw [ite_eq_left fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp,
      ite_eq_right (by decide : (1 : Word) ≠ 0), dense_load physical s j d hInv fits, reset_blocks]
    simp only [reset_after_write s.M d _ _ _ _ hZero hd, semXIR]
    have hFit := hj.mp fits
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, ite_eq_left hFit, address_index address hFit.1]
  · rw [ite_eq_right fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp, ite_eq_left rfl, reset_blocks]
    simp only [semXIR, rd_setScratch_other _ _ _ _ _ ha]
    rw [reset_after_write s.M d _ _ _ _ hZero hd]
    have hn : ¬ (5 ≤ address.toNat ∧ address.toNat < 5 + denseWordsB) := fun h => fits (hj.mpr h)
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, ite_eq_right hn]

/-! ## 5. `denseChain` exact equivalence with `chainIR` on virtual tape -/

structure DenseState (physical virtual : Array Word) (s : St) : Prop where
  inv : Inv s.M
  tape : DenseTape physical virtual s
  scratch : DenseScratchZero s

theorem DenseState.frame {physical virtual : Array Word} {s : St} {p : XIR}
    (h : DenseState physical virtual s) (wf : WF p) (lo : Lo p)
    (hPos : ¬ Writes p rDensePos) (hTmp : ¬ Writes p rDenseTmp) (hAux : ¬ Writes p rDenseAux) :
    DenseState physical virtual (semXIR virtual p s) := by
  refine ⟨inv_sem _ wf h.inv, h.tape.transfer (fun i _ => hframe virtual p s lo _ (denseRegion_high i)), ?_⟩
  obtain ⟨a, b, c⟩ := h.scratch
  refine ⟨?_, ?_, ?_⟩
  · exact (Lvm.X.frame virtual p s wf h.inv rDensePos (by decide) hPos).trans a
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseTmp (by decide) hTmp).trans b
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseAux (by decide) hAux).trans c
theorem DenseState.input {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d a : Nat) (hd : separate d) (ha : separate a)
    (lo : d < regs) (hw : 4 ≤ d) :
    DenseState physical virtual (semXIR physical (denseInput d a) s) := by
  rw [denseInput_exact physical virtual s d a h.inv h.tape h.scratch hd ha]
  rcases hd with ⟨hp, ht, hA⟩
  exact h.frame hw lo (Ne.symm hp) (Ne.symm ht) (Ne.symm hA)


theorem DenseState.block {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (ps : List Prim)
    (regsOnly : ∀ p ∈ ps, 4 ≤ p.dst ∧ p.dst < regs ∧ separate p.dst) :
    DenseState physical virtual (semXIR virtual (.blk ps) s) := by
  apply h.frame
  · intro p mem; exact (regsOnly p mem).1
  · intro p mem; exact (regsOnly p mem).2.1
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.1 eq
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.2.1 eq
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.2.2 eq

theorem denseQuery_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseQuery s = semXIR virtual qryIR s := by
  let pred : List Prim := [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]
  let qPos : List Prim := [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]
  let header : XIR := .seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4)
  let tail : List Prim := [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]
  let entry := semXIR virtual (.blk pred) s
  have hs : DenseState physical virtual entry := h.block pred (by
    simp +decide [pred, Prim.dst, separate, rKj, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hr : DenseState physical virtual (semXIR virtual (.blk qPos) entry) := hs.block qPos (by
    simp +decide [qPos, Prim.dst, separate, rAd4, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (denseInput rE rAd4))) (.blk tail))) s =
    semXIR virtual (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (.input rE rAd4))) (.blk tail))) s
  simp only [semXIR_seq, sem_other_tape physical virtual (.blk pred) trivial,
    sem_other_tape physical virtual (.blk tail) trivial, semXIR_ite]
  change semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR physical (denseInput rE rAd4) (semXIR physical (.blk qPos) entry)
    else semXIR physical header entry) =
    semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR virtual (.input rE rAd4) (semXIR virtual (.blk qPos) entry)
    else semXIR virtual header entry)
  rw [sem_other_tape physical virtual (.blk qPos) trivial,
    denseInput_exact physical virtual _ _ _ hr.inv hr.tape hr.scratch (by unfold separate; decide) (by unfold separate; decide),
    sem_other_tape physical virtual header (by exact ⟨trivial, trivial⟩)]

theorem denseWord_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (h : DenseState physical virtual s) :
    semXIR physical (denseWord n) s = semXIR virtual (wordIR n) s := by
  let flag : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let lt : List Prim := [.op .ltu rZ rQw rEo]
  let inc : List Prim := [.op .add rWp rWp cOne]
  let s0 := semXIR virtual (.input rWd rWp) s
  let entry := semXIR virtual (.blk flag) s0
  let body := semXIR virtual (.blk lt) entry
  have d : separate rWd := by unfold separate; decide
  have a : separate rWp := by unfold separate; decide
  have h0 : DenseState physical virtual s0 := by
    unfold s0
    rw [← denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a]
    exact h.input rWd rWp d a (by decide) (by decide)
  have hEntry : DenseState physical virtual entry := h0.block flag (by
    simp +decide [flag, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hBody : DenseState physical virtual body := hEntry.block lt (by
    simp +decide [lt, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (denseInput rWd rWp) (.seq (.blk flag)
    (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) denseQuery))) (.blk inc)))) s =
    semXIR virtual (.seq (.input rWd rWp) (.seq (.blk flag)
      (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) qryIR))) (.blk inc)))) s
  simp only [semXIR_seq, semXIR_ite, denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a,
    sem_other_tape physical virtual (.blk flag) trivial, sem_other_tape physical virtual (.blk lt) trivial,
    sem_other_tape physical virtual (.blk inc) trivial, sem_other_tape physical virtual lenIR trivial,
    sem_other_tape physical virtual (ansIR n) (noTape_ans n)]
  rw [denseQuery_exact physical virtual body hBody]

theorem DenseState.record {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) (p : Nat)
    (hp : p + 1 < 2 ^ 11) (hIndex : Lvm.X.rd s.M rPi = toWord p) :
    DenseState physical virtual (semXIR virtual recIR s) := by
  obtain ⟨_, _, _, _, heap, regsStable, inv⟩ := recIR_sem virtual s h.inv hp hIndex size
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    rw [heap _ (denseRegion_high j)]
    have absent : ¬ (ansB + 4 * p ≤ denseBase + j ∧ denseBase + j < ansB + 4 * p + 4) := by
      unfold ansB denseBase; omega
    have absent' : ¬ (hB ≤ denseBase + j ∧ denseBase + j < hB + 4) := by
      unfold hB denseBase; omega
    rw [ite_eq_right absent, ite_eq_right absent']
  · refine ⟨?_, ?_, ?_⟩
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.2

theorem DenseState.last {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (lastIR n) s) := by
  let initial := semXIR virtual (.blk (lastPs n)) s
  have initialGood : DenseState physical virtual initial := h.block _ (by
    simp +decide [lastPs, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have initialSz : chEnd ≤ initial.M.size := by
    rw [show initial.M.size = s.M.size from size_sem ..]; exact hs
  have index : Lvm.X.rd initial.M rPi = Lvm.X.rd s.M rPi := by
    unfold initial
    apply Lvm.X.frame virtual _ s
    · simp +decide [lastPs, WF, Prim.dst, rKd, rZ]
    · exact h.inv
    · decide
    · simp +decide [lastPs, Writes, Prim.dst, rKd, rZ, rPi]
  rw [lastIR_eq, semXIR_seq, semXIR_seq, semXIR_ite]
  change DenseState physical virtual (semXIR virtual (.blk [.const rEo 0])
    (if Lvm.X.rd initial.M rZ = 0 then semXIR virtual (.blk []) initial else semXIR virtual recIR initial))
  split
  · exact initialGood.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · rename_i hz
    let p := (Lvm.X.rd s.M rPi).toNat
    have hp : p < n := by
      by_contra no
      exact hz (last_pred_zero h.inv n (by omega) (by omega))
    have hIdx : Lvm.X.rd initial.M rPi = toWord p := by
      rw [index]; simp [p, toWord]
    exact (initialGood.record initialSz p (by omega) hIdx).block _ (by
      simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])

theorem DenseState.answers {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (ansIR n) s) := by
  let start := semXIR virtual (.blk ansPs) s
  have state : DenseState physical virtual start := h.block _ (by
    simp +decide [ansPs, setSPs, Prim.dst, separate, rKd, rZ, rKj, rMk5, rS0, rS1, rS2, rS3,
      regs, rDensePos, rDenseTmp, rDenseAux])
  have size : chEnd ≤ start.M.size := by
    rw [show start.M.size = s.M.size from size_sem ..]; exact hs
  rw [ansIR, semXIR_seq, semXIR_ite]
  split
  · exact state.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · exact state.last size n hn

theorem DenseState.word {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (wordIR n) s) := by
  let initialLoad := semXIR virtual (.input rWd rWp) s
  let w2 : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let check : List Prim := [.op .ltu rZ rQw rEo]
  let upd : List Prim := [.op .add rWp rWp cOne]
  have good : DenseState physical virtual initialLoad := h.frame
    (by simp +decide [WF]) (by simp +decide [Lo])
    (by simp +decide [Writes]) (by simp +decide [Writes])
    (by simp +decide [Writes])
  let before := semXIR virtual (.blk w2) initialLoad
  let after := semXIR virtual (.blk check) before
  have next : DenseState physical virtual before := good.block _ (by
    simp +decide [w2, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have checked : DenseState physical virtual after := next.block _ (by
    simp +decide [check, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have afterSize : chEnd ≤ after.M.size := by
    dsimp only [after, before, initialLoad]; simp only [size_sem]; exact hs
  change DenseState physical virtual
    (semXIR virtual (.seq (.input rWd rWp) (.seq (.blk w2)
      (.seq (.ite rZ lenIR (.seq (.blk check) (.ite rZ (ansIR n) qryIR))) (.blk upd)))) s)
  simp only [semXIR_seq, semXIR_ite]
  apply DenseState.block
  · split
    · split
      · exact checked.frame wf_qryIR lo_qryIR
          (by simp +decide [qryIR, Writes, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDensePos])
          (by simp +decide [qryIR, Writes, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseTmp])
          (by simp +decide [qryIR, Writes, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseAux])
      · exact checked.answers afterSize n hn
    · exact next.frame wf_lenIR lo_lenIR
        (by simp +decide [lenIR, ceil8Ps, Writes, rQw, rT2, rMt, rEo, rDensePos])
        (by simp +decide [lenIR, ceil8Ps, Writes, rQw, rT2, rMt, rEo, rDenseTmp])
        (by simp +decide [lenIR, ceil8Ps, Writes, rQw, rT2, rMt, rEo, rDenseAux])
  · simp +decide [upd, Prim.dst, separate, rWp, regs, rDensePos, rDenseTmp, rDenseAux]

theorem DenseState.keepRegister {physical virtual : Array Word} {s s' : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) (size : s'.M.size = s.M.size)
    (same : ∀ i, c ≠ i → Lvm.X.rd s'.M i = Lvm.X.rd s.M i) : DenseState physical virtual s' := by
  refine ⟨⟨by rw [size]; exact h.inv.1, ?_⟩, h.tape.transfer ?_, ?_⟩
  · intro i hi'; rw [same i (by omega)]; exact h.inv.2 i hi'
  · intro j _; exact same _ (by have hh := denseRegion_high j; omega)
  · exact ⟨(same _ sep.1).trans h.scratch.1, (same _ sep.2.1).trans h.scratch.2.1,
      (same _ sep.2.2).trans h.scratch.2.2⟩

theorem DenseState.dec {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual (decS c s) :=
  h.keepRegister c lo hi sep (size_decS c s) (fun _ h => rd_decS h s)

theorem DenseState.enter {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c n : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual ⟨entryT c n s.M, s.o⟩ :=
  h.keepRegister c lo hi sep (size_entryT c n s.M) (fun _ h => entryT_frame s.M h)

theorem denseLoop_exact (physical virtual : Array Word) (dense plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (eq : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      semXIR physical dense s = semXIR virtual plain s)
    (keep : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      iterL (semXIR physical dense) c bound s = iterL (semXIR virtual plain) c bound s := by
  induction bound with
  | zero => intros; rfl
  | succ bound ih =>
    intro s good size
    simp only [iterL, eq s good size]
    apply ih
    · exact (keep s good size).dec c lo hi sep
    · simpa only [size_decS, size_sem] using size

theorem denseWords_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (hn : n < 2 ^ 11) (good : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    semXIR physical (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord n)) s =
      semXIR virtual (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR n)) s := by
  have sep : separate Lvm.X.rCC := by unfold separate; decide
  simp only [semXIR]
  apply denseLoop_exact physical virtual _ _ Lvm.X.rCC (by decide) (by decide) sep
  · exact fun s h _ => denseWord_exact physical virtual s n h
  · exact fun s h hs => h.word hs n hn
  · exact good.enter Lvm.X.rCC rCn5 (by decide) (by decide) sep
  · simpa only [size_entryT] using size

theorem keepLoop {physical virtual : Array Word} (plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (keep : ∀ s : St, DenseState physical virtual s → DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s →
      DenseState physical virtual (iterL (semXIR virtual plain) c bound s) := by
  induction bound with
  | zero => intro s h; exact h
  | succ n ih => intro s h; exact ih _ ((keep s h).dec c lo hi sep)

theorem DenseState.readAt {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d pos : Nat) (hd : separate d)
    (lo : 4 ≤ d) (hi : d < regs) :
    DenseState physical virtual (semXIR virtual (Lvm.X.readAt d pos) s) := by
  unfold Lvm.X.readAt
  rw [semXIR_seq]
  have next := h.block [.const rA (toWord pos)] (by
    simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  exact next.frame lo hi (Ne.symm hd.1) (Ne.symm hd.2.1) (Ne.symm hd.2.2)

theorem denseCntBody_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseCntBody s = semXIR virtual cntBody s := by
  rw [denseCntBody, cntBody, semXIR_seq, semXIR_seq,
    denseInput_exact physical virtual s rQL rP h.inv h.tape h.scratch
      (by unfold separate; decide) (by unfold separate; decide)]
  let b : XIR := .blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5, .op .add rP rP rKc])
  exact congrFun (sem_other_tape physical virtual b trivial) _

theorem DenseState.cntBody {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) : DenseState physical virtual (semXIR virtual Lvm.X.cntBody s) := by
  unfold Lvm.X.cntBody
  rw [semXIR_seq]
  have next : DenseState physical virtual (semXIR virtual (.input rQL rP) s) := h.frame
    (by simp +decide [WF]) (by simp +decide [Lo])
    (by simp +decide [Writes]) (by simp +decide [Writes])
    (by simp +decide [Writes])
  apply next.block
  simp +decide [ceil8Ps, Prim.dst, separate, rT1, rT2, rP, rKc, regs, rDensePos, rDenseTmp, rDenseAux]

theorem DenseState.stores {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (tab : List Word) (cap : tab.length ≤ 8192)
    (size : chEnd ≤ s.M.size) : DenseState physical virtual (semXIR virtual (storesIR chB tab) s) := by
  have hs : chB + tab.length ≤ s.M.size := by unfold chB chEnd at *; omega
  have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
  obtain ⟨_, preserves, inv, _⟩ := storesIR_sem virtual tab chB s h.inv (by decide) hs hw
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserves
    · unfold denseBase cTmp; omega
    · unfold denseBase rAd4; omega
    · unfold denseBase rKd; omega
    · right; unfold denseBase chB; omega
  · exact ⟨(preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.2⟩

theorem DenseState.seed {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    DenseState physical virtual (semXIR virtual Lvm6.X.sd6 s) := by
  have preserve := ((Lvm6.X.seedOK_sd6 virtual).2.2 s h.inv size).2.2
  have eq (r : Nat) (hlo : r < regs) (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) :=
    Lvm.X.frame virtual Lvm6.X.sd6 s Lvm6.X.wf_sd6 h.inv r hlo (Lvm6.X.nw_sd6 r h1 h2 h3)
  refine ⟨inv_sem _ Lvm6.X.wf_sd6 h.inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserve _ (denseRegion_high j)
    right; unfold hB denseBase; omega
  · exact ⟨(eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.2⟩

private theorem pack_word_at (bytes : List UInt8) {w : Nat} (hw : w < (bytes.length + 7) / 8) :
    (packBytes bytes).getD w 0 = toWord (ofLE ((bytes.drop (8 * w)).take 8)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [packBytes_length] using hw)]
  simp [packBytes]

private theorem probe_shared_suffix (c : Digest) (p v : Proof) (L : Log)
    (hs : v.size = p.size) (tail : v.data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB)
    (j : Nat) (hstart : denseWordsB ≤ j) (hstop : j < (p.size + 7) / 8) :
    (extractorInput c v L).getD (5 + j) 0 = (extractorInput c p L).getD (5 + j) 0 := by
  have hvirt : j < (v.size + 7) / 8 := by rw [hs]; exact hstop
  have ha := tape_getD_proof c v L hvirt
  have hr := tape_getD_proof c p L hstop
  rw [ha, hr, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hvirt),
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hstop)]
  have cut : logicalFrontB + (8 * j - logicalFrontB) = 8 * j := by
    unfold logicalFrontB denseWordsB at *; omega
  rw [← cut, ← List.drop_drop, tail, List.drop_drop]

theorem tape_outside_prefix (c : Digest) (p v : Proof) (L : Log)
    (hv : v.size = p.size) (tail : v.data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB)
    (index : Nat) (hout : ¬ (5 ≤ index ∧ index < 5 + denseWordsB)) :
    (extractorInput c v L).toArray.getD index 0 =
      (extractorInput c p L).toArray.getD index 0 := by
  rw [getD_toArray, getD_toArray]
  by_cases low : index < 5
  · have headV := tape_len5 c v
    have headP := tape_len5 c p
    rw [tape_eq c v L, tape_eq c p L,
      List.append_assoc (packBytes c.toList ++ [toWord v.size]) (packBytes v.data.toList) (logWords L),
      List.append_assoc (packBytes c.toList ++ [toWord p.size]) (packBytes p.data.toList) (logWords L)]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord p.size]).length by rwa [headP]), hv]
  · let j := index - 5
    have eq : index = 5 + j := by dsimp [j]; omega
    by_cases beforeLog : j < (p.size + 7) / 8
    · rw [eq]
      exact probe_shared_suffix c p v L hv tail j (by omega) beforeLog
    · let pv := (packBytes c.toList ++ [toWord v.size]) ++ packBytes v.data.toList
      let pp := (packBytes c.toList ++ [toWord p.size]) ++ packBytes p.data.toList
      have hV : pv.length = 5 + (p.size + 7) / 8 := by
        unfold pv
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data, hv]
      have hP : pp.length = 5 + (p.size + 7) / 8 := by
        unfold pp
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data]
      have left : extractorInput c v L = pv ++ logWords L := tape_eq c v L
      have right : extractorInput c p L = pp ++ logWords L := tape_eq c p L
      rw [left, right]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : pv.length ≤ index),
        List.getElem?_append_right (by omega : pp.length ≤ index), hV, hP]

def prefixWords (s : St) : List Word :=
  (List.range denseWordsB).map fun j => rd s.M (denseBase + j)

def virtualOf (p : Proof) (s : St) : Proof :=
  bArr (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFrontB)

theorem prefixWords_length (s : St) : (prefixWords s).length = denseWordsB := by
  simp [prefixWords]

theorem virtualOf_size {p : Proof} (s : St) (h : logicalFrontB ≤ p.size) :
    (virtualOf p s).size = p.size := by
  simp only [virtualOf, bArr, ByteArray.size, List.size_toArray, List.length_append,
    wordsBytes_length, prefixWords_length, List.length_drop, Array.length_toList] at h ⊢
  unfold logicalFrontB denseWordsB at *
  omega

theorem virtualOf_tail (p : Proof) (s : St) :
    (virtualOf p s).data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB := by
  simp only [virtualOf, bArr, List.toList_toArray]
  have h : (wordsBytes (prefixWords s)).length = logicalFrontB := by
    rw [wordsBytes_length, prefixWords_length]; decide
  rw [← h, List.drop_append_of_le_length (by omega)]
  simp [h]

theorem virtualOf_word {p : Proof} {s : St} (_h : logicalFrontB ≤ p.size) {j : Nat} (hj : j < denseWordsB) :
    (packBytes (virtualOf p s).data.toList).getD j 0 = rd s.M (denseBase + j) := by
  change (packBytes (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFrontB)).getD j 0 = _
  rw [packBytes_appendK _ _ (k := denseWordsB) (by rw [wordsBytes_length, prefixWords_length]),
    packBytes_wordsBytes, ite_eq_left hj]
  simp only [prefixWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

theorem virtualOf_model (c : Digest) (p : Proof) (L : Log) (s : St)
    (h : logicalFrontB ≤ p.size) (inv : Inv s.M) (scratch : DenseScratchZero s) :
    DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s := by
  refine ⟨inv, ?_, scratch⟩
  intro a
  split
  · rename_i inside
    let j := a.toNat - 5
    have eq : a.toNat = 5 + j := by unfold j; omega
    have hj : j < denseWordsB := by unfold j; omega
    have hw : j < ((virtualOf p s).size + 7) / 8 := by
      rw [virtualOf_size s h]
      unfold logicalFrontB denseWordsB at *; omega
    rw [eq, getD_toArray, tape_getD_proof c (virtualOf p s) L hw,
      ← List.getD_eq_getElem _ 0, virtualOf_word h hj, Nat.add_sub_cancel_left]
  · exact tape_outside_prefix c p _ L (virtualOf_size s h) (virtualOf_tail p s) _ (by assumption)

theorem noLoop_denseCntBody : NoLoopT denseCntBody :=
  ⟨noLoop_denseInput .., trivial⟩

theorem noLoop_denseWord (n : Nat) : NoLoopT (denseWord n) := by
  simp [denseWord, denseQuery, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR,
    nextPre, stNext, NoLoopT, noLoop_denseInput]

private theorem between_tapes_loop_bound (I J : Array Word) (t c n : Nat)
    (cap : Aff) (p q : XIR) (s : St) (loopBound : BoundsOk J t (.loopT c n cap q) s)
    (h : NoLoopT p) :
    BoundsOk I t (.loopT c n cap p) s :=
  ⟨loopBound.1, fun _ _ => boundsOk_of_noLoopT' h _⟩

/-- Dynamic-`pL` dense tape read at `M[pLSlot]` into `d`. -/
def denseReadAtDyn (d : Nat) : XIR :=
  .seq (loadPL rA) (denseInput d rA)

/-- Dynamic-`pL` log word counter reading `pL` from `M[pLSlot]`. -/
def denseCntDyn : XIR :=
  .seq (.seq (.seq (.seq (loadPL rP) (.blk [.op .add rP rP cOne])) (denseReadAtDyn rN))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody))
    (.seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd]))

/-- Dynamic-`pL` dense chain scan (replaces fixed-`pL` `denseChain` with zero bucket cloning). -/
def denseChainDyn (N : Nat) (tab : List Word) (sd : XIR) : XIR :=
  .seq (.seq denseCntDyn (.seq (storesIR chB tab) (.seq sd startDyn)))
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))

theorem wf_denseReadAtDyn (d : Nat) (hd : 4 ≤ d) : WF (denseReadAtDyn d) :=
  ⟨wf_loadPL rA (by decide), wf_denseInput d rA hd⟩

theorem wf_denseCntDyn : WF denseCntDyn := by
  unfold denseCntDyn
  refine ⟨⟨⟨⟨wf_loadPL rP (by decide), by simp +decide [WF]⟩,
    wf_denseReadAtDyn rN (by decide)⟩, ⟨by decide, by decide, by decide⟩,
    by decide, ?_, wf_denseCntBody⟩, wf_loadPL rKd (by decide), by simp +decide [WF]⟩
  simp +decide [denseCntBody, denseInput, ceil8Ps, Writes, rCW,
    rP, rQL, rT1, rT2, rKc, rDensePos, rDenseTmp, rDenseAux]

theorem wf_denseChainDyn (n : Nat) (table : List Word) : WF (denseChainDyn n table sd6) :=
  ⟨⟨wf_denseCntDyn, wf_storesIR _ _, wf_sd6, wf_startDyn⟩,
    ⟨by decide, by decide, by decide⟩, by decide, not_writes_denseWord_rCC n, wf_denseWord n⟩

theorem hasOut_denseChainDyn (n : Nat) (table : List Word) : hasOut (denseChainDyn n table sd6) = false := by
  simp [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, hasOut, denseStores_noOut, lenIR, ansIR, lastIR, recIR, recPre, st4IR,
    nextIR, nextPre, stNext, sd6]

theorem outs_denseChainDyn (n : Nat) (table : List Word) (t : Nat) :
    outs (denseChainDyn n table sd6) t = 0 := by
  simp [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, outs, outs_storesIR, lenIR, ansIR, lastIR, recIR, recPre, st4IR,
    nextIR, nextPre, stNext, sd6]

theorem cost_denseChainDyn_le (n : Nat) (table : List Word) (t : Nat) :
    cost (denseChainDyn n table sd6) t ≤ 200 + 9 * table.length + 240 * t := by
  simp only [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR,
    nextIR, nextPre, nextPs, stNext, ceil8Ps, sd6, cost, cost_storesIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append, Aff.eval, Nat.one_mul, Nat.div_one]
  norm_num; omega

theorem size_denseChainDyn_le (n : Nat) (table : List Word) :
    sizeIR (denseChainDyn n table sd6) ≤ 580 + 10 * table.length := by
  simp only [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR,
    nextIR, nextPre, nextPs, stNext, ceil8Ps, sd6, sizeIR, size_storesIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append]
  norm_num; omega

private theorem const_add_one_eq (I J : Array Word) (s : St) (d pL : Nat) (hInv : Inv s.M)
    (hd1 : 4 ≤ d) (hd2 : d < regs) :
    semXIR I (.seq (.blk [.const d (toWord pL)]) (.blk [.op .add d d cOne])) s =
      semXIR J (.blk [.const d (toWord (pL + 1))]) s := by
  have hs := hInv.1; simp only [regs] at hs hd2
  have hc1 : rd s.M cOne = 1 := hInv.2 0 (by decide)
  have hne : d ≠ cOne := by unfold cOne; omega
  have hdlt : d < s.M.size := by omega
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  congr 1
  rw [rd_set_self hdlt, rd_set_ne hne, hc1, add_one_toWord]
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases hid : i = d
  · subst i; rw [rd_set_self (by simpa only [size_set] using hdlt), rd_set_self hdlt]
  · rw [rd_set_ne (Ne.symm hid), rd_set_ne (Ne.symm hid), rd_set_ne (Ne.symm hid)]

private theorem loadPL_add1_blk (I J : Array Word) (s : St) (d pL : Nat) (ps : List Prim)
    (hInv : Inv s.M) (hZero : DenseScratchZero s) (hd1 : 4 ≤ d) (hd2 : d < regs)
    (hdP : d ≠ rDensePos) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR I (.seq (loadPL d) (.blk (.op .add d d cOne :: ps))) s =
      semXIR J (.blk (.const d (toWord (pL + 1)) :: ps)) s := by
  have h1 : semXIR I (.seq (loadPL d) (.blk (.op .add d d cOne :: ps))) s =
      semXIR I (.blk ps) (semXIR I (.seq (loadPL d) (.blk [.op .add d d cOne])) s) := by
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil]
  have h2 : semXIR J (.blk (.const d (toWord (pL + 1)) :: ps)) s =
      semXIR I (.blk ps) (semXIR J (.blk [.const d (toWord (pL + 1))]) s) := by
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil]
  rw [h1, h2]
  congr 1
  rw [semXIR_seq, loadPL_eq_const_val I I s d pL hInv hZero hdP hPL, ← semXIR_seq]
  exact const_add_one_eq I J s d pL hInv hd1 hd2

theorem noLoop_denseReadAtDyn (d : Nat) : NoLoopT (denseReadAtDyn d) :=
  ⟨noLoop_loadPL rA, noLoop_denseInput ..⟩

theorem denseReadAtDyn_exact (physical virtual : Array Word) (s : St) (d pL : Nat)
    (h : DenseState physical virtual s) (hd : separate d) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical (denseReadAtDyn d) s = semXIR virtual (readAt d pL) s := by
  unfold denseReadAtDyn
  rw [semXIR_seq, loadPL_eq_const_val physical virtual s rA pL h.inv h.scratch (by decide) hPL]
  have hGood : DenseState physical virtual (semXIR virtual (.blk [.const rA (toWord pL)]) s) :=
    h.block _ (by simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  rw [denseInput_exact physical virtual _ d rA hGood.inv hGood.tape hGood.scratch hd (by unfold separate; decide)]
  rfl

set_option maxHeartbeats 1500000 in
theorem denseCntDyn_model (physical virtual : Array Word) (s : St) (pL : Nat)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size)
    (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical denseCntDyn s = semXIR virtual (cntIR pL) s ∧
      DenseState physical virtual (semXIR virtual (cntIR pL) s) ∧
      rd (semXIR virtual (cntIR pL) s).M pLSlot = toWord pL := by
  let startDyn0 : XIR := .seq (loadPL rP) (.blk [.op .add rP rP cOne])
  let start : XIR := .blk [.const rP (toWord (pL + 1))]
  let lastDyn : XIR := .seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd])
  let last : XIR := .blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd]
  have hstartEq : semXIR physical startDyn0 s = semXIR virtual start s :=
    loadPL_add1_blk physical virtual s rP pL [] h.inv h.scratch (by decide) (by decide) (by decide) hPL
  let s0 := semXIR virtual start s
  have valid0 : DenseState physical virtual s0 := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have hPL0 : rd s0.M pLSlot = toWord pL := by
    rw [show s0 = semXIR virtual start s from rfl,
      hframe virtual start s (by simp +decide [start, Lo, Prim.dst, regs, rP]) pLSlot (by decide), hPL]
  have rNSep : separate rN := by unfold separate; decide
  let s1 := semXIR virtual (readAt rN pL) s0
  have valid1 : DenseState physical virtual s1 := valid0.readAt rN pL rNSep (by decide) (by decide)
  have hPL1 : rd s1.M pLSlot = toWord pL := by
    rw [show s1 = semXIR virtual (readAt rN pL) s0 from rfl,
      hframe virtual (readAt rN pL) s0 (by simp +decide [readAt, Lo, Prim.dst, regs, rA, rN]) pLSlot (by decide), hPL0]
  have separateCount : separate rCW := by unfold separate; decide
  let loopStart : St := ⟨entryT rCW rN s1.M, s1.o⟩
  let count := (Lvm.X.rd loopStart.M rCW).toNat
  have validLoop : DenseState physical virtual loopStart :=
    valid1.enter rCW rN (by decide) (by decide) separateCount
  have sizeLoop : chEnd ≤ loopStart.M.size := by
    simpa only [loopStart, s1, s0, size_entryT, size_sem] using size
  have same := denseLoop_exact physical virtual denseCntBody cntBody rCW (by decide) (by decide)
    separateCount count (fun ss hh _ => denseCntBody_exact physical virtual ss hh)
    (fun ss hh _ => hh.cntBody) loopStart validLoop sizeLoop
  have keep := keepLoop cntBody rCW (by decide) (by decide) separateCount count
    (fun ss hh => hh.cntBody) loopStart validLoop
  have hloCntBody : Lo cntBody := by
    simp +decide [cntBody, ceil8Ps, Lo, rQL, rT1, rT2, rP, rKc]
  have hPLLoop : rd (iterL (semXIR virtual cntBody) rCW count loopStart).M pLSlot = toWord pL := by
    have hloIter : ∀ (m : Nat) (st : St),
        rd (iterL (semXIR virtual cntBody) rCW m st).M pLSlot = rd st.M pLSlot := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro st
        rw [iterL, ih, rd_decS (by decide), hframe virtual cntBody st hloCntBody pLSlot (by decide)]
    rw [hloIter, show rd loopStart.M pLSlot = rd s1.M pLSlot from entryT_frame s1.M (by decide), hPL1]
  have sameRead := denseReadAtDyn_exact physical virtual s0 rN pL valid0 rNSep hPL0
  have sameLoop : semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody) s1 =
      semXIR virtual (.loopT rCW rN ⟨0, 1, 5⟩ cntBody) s1 := by
    simpa only [semXIR] using same
  set s2 := semXIR virtual (.loopT rCW rN ⟨0, 1, 5⟩ cntBody) s1
  have valid2 : DenseState physical virtual s2 := keep
  have hPL2 : rd s2.M pLSlot = toWord pL := hPLLoop
  have hlastEq : semXIR physical lastDyn s2 = semXIR virtual last s2 :=
    loadPL_add1_blk physical virtual s2 rKd pL [.op .sub rCn5 rP rKd] valid2.inv valid2.scratch
      (by decide) (by decide) (by decide) hPL2
  have hceq : semXIR physical denseCntDyn s = semXIR virtual (cntIR pL) s := by
    calc semXIR physical denseCntDyn s
        = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)
            (semXIR physical (denseReadAtDyn rN) (semXIR physical startDyn0 s))) := by rfl
      _ = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)
            (semXIR physical (denseReadAtDyn rN) s0)) := by rw [hstartEq]
      _ = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody) s1) := by rw [sameRead]
      _ = semXIR physical lastDyn s2 := by rw [sameLoop]
      _ = semXIR virtual last s2 := hlastEq
      _ = semXIR virtual (cntIR pL) s := rfl
  refine ⟨hceq, ?_, ?_⟩
  · change DenseState physical virtual (semXIR virtual last s2)
    exact valid2.block _ (by simp +decide [Prim.dst, separate, rKd, rCn5, regs, rDensePos, rDenseTmp, rDenseAux])
  · change rd (semXIR virtual last s2).M pLSlot = toWord pL
    rw [hframe virtual last s2 (by simp +decide [last, Lo, Prim.dst, regs, rKd, rCn5]) pLSlot (by decide), hPL2]

set_option maxHeartbeats 1500000 in
theorem denseChainDyn_exact (physical virtual : Array Word) (s : St) (pL n : Nat) (tab : List Word)
    (hn : n < 2 ^ 11) (hTab : tab.length ≤ 8192) (h : DenseState physical virtual s)
    (size : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical (denseChainDyn n tab Lvm6.X.sd6) s =
      semXIR virtual (chainIR pL n tab Lvm6.X.sd6) s := by
  obtain ⟨countEq, countState, hPL1⟩ := denseCntDyn_model physical virtual s pL h size hPL
  let afterCnt := semXIR virtual (cntIR pL) s
  let afterTable := semXIR virtual (storesIR chB tab) afterCnt
  let afterSeed := semXIR virtual Lvm6.X.sd6 afterTable
  let start := semXIR virtual (.blk (startPs pL)) afterSeed
  have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
  have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
  have hPL2 : rd afterTable.M pLSlot = toWord pL := by
    have hs : chB + tab.length ≤ afterCnt.M.size := by unfold chB chEnd at *; omega
    have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
    obtain ⟨_, preserves, _, _⟩ := storesIR_sem virtual tab chB afterCnt countState.inv (by decide) hs hw
    rw [preserves pLSlot (by decide) (by decide) (by decide) (Or.inr (by unfold pLSlot denseBase chB; omega)), hPL1]
  have hPL3 : rd afterSeed.M pLSlot = toWord pL := by
    have preserve := ((Lvm6.X.seedOK_sd6 virtual).2.2 afterTable (countState.stores tab hTab hC).inv hT).2.2
    rw [preserve pLSlot (by decide) (Or.inr (by unfold pLSlot denseBase hB; omega)), hPL2]
  have seed := (countState.stores tab hTab hC).seed hT
  have hstartEq : semXIR physical startDyn afterSeed = start :=
    loadPL_add1_blk physical virtual afterSeed rWp pL
      [.const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1, .const rTo 0, .const rMt 0]
      seed.inv seed.scratch (by decide) (by decide) (by decide) hPL3
  have good : DenseState physical virtual start := seed.block _ (by
    simp +decide [startPs, Prim.dst, separate, rWp, rEo, rPi, rTl, rTh, rTo, rMt, regs,
      rDensePos, rDenseTmp, rDenseAux])
  have hFinal : chEnd ≤ start.M.size := by simpa only [start, afterSeed, size_sem] using hT
  unfold denseChainDyn chainIR
  have hpre : semXIR physical (.seq denseCntDyn (.seq (storesIR chB tab) (.seq Lvm6.X.sd6 startDyn))) s = start := by
    calc semXIR physical (.seq denseCntDyn (.seq (storesIR chB tab) (.seq Lvm6.X.sd6 startDyn))) s
        = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 (semXIR physical (storesIR chB tab) (semXIR physical denseCntDyn s))) := by rfl
      _ = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 (semXIR physical (storesIR chB tab) afterCnt)) := by rw [countEq]
      _ = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 afterTable) := by rw [sem_other_tape physical virtual (storesIR chB tab) (noTape_stores chB tab)]
      _ = semXIR physical startDyn afterSeed := by rw [sem_other_tape physical virtual Lvm6.X.sd6 ⟨trivial, trivial⟩]
      _ = start := hstartEq
  rw [semXIR_seq (I := physical), hpre]
  exact denseWords_exact physical virtual start n hn good hFinal

theorem bounds_denseChainDyn (c : Digest) (p : Proof) (L : Log) (N : Nat) (tab : List Word)
    (hTab : tab.length ≤ 8192)
    (hs : logicalFrontB ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (s : St)
    (h : DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s)
    (size : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL p.size)) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (denseChainDyn N tab sd6) s := by
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  let t := (extractorInput c p L).length
  let pos := posL p.size
  have vt : (extractorInput c v L).length = t := tape_length_eq c p v L (virtualOf_size s hs)
  have loc : 5 + (v.size + 7) / 8 = pos := by rw [virtualOf_size s hs]; rfl
  have top : (extractorInput c v L).length ≤ 2 ^ 64 := vt.trans_le ht
  have wf : WF (chainIR pos N tab sd6) :=
    wf_chainIR pos N tab wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  have safe := safe_chainIR c v L loc hq top N tab (sd := sd6)
    ⟨trivial, trivial⟩ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  rw [vt] at safe
  have ref := boundsOk_of_safe safe wf s h.inv
  let startDyn0 : XIR := .seq (loadPL rP) (.blk [.op .add rP rP cOne])
  let start : XIR := .blk [.const rP (toWord (pos + 1))]
  let lastDyn : XIR := .seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd])
  let tailDyn : XIR := .seq (storesIR chB tab) (.seq sd6 startDyn)
  let tail : XIR := .seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))
  have hstartEq : semXIR I startDyn0 s = semXIR J start s :=
    loadPL_add1_blk I J s rP pos [] h.inv h.scratch (by decide) (by decide) (by decide) hPL
  have startState : DenseState I J (semXIR J start s) := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have hPL0 : rd (semXIR J start s).M pLSlot = toWord pos := by
    rw [hframe J start s (by simp +decide [start, Lo, Prim.dst, regs, rP]) pLSlot (by decide), hPL]
  have eqStart :
      semXIR I (.seq startDyn0 (denseReadAtDyn rN)) s =
        semXIR J (.seq start (readAt rN pos)) s := by
    calc semXIR I (.seq startDyn0 (denseReadAtDyn rN)) s
        = semXIR I (denseReadAtDyn rN) (semXIR I startDyn0 s) := rfl
      _ = semXIR I (denseReadAtDyn rN) (semXIR J start s) := by rw [hstartEq]
      _ = semXIR J (readAt rN pos) (semXIR J start s) :=
          denseReadAtDyn_exact I J _ rN pos startState (by unfold separate; decide) hPL0
      _ = semXIR J (.seq start (readAt rN pos)) s := rfl
  obtain ⟨countEq, countState, hPL1⟩ := denseCntDyn_model I J s pos h size hPL
  have eqPre :
      semXIR I (.seq denseCntDyn tailDyn) s = semXIR J (.seq (cntIR pos) tail) s := by
    let afterCnt := semXIR J (cntIR pos) s
    let afterTable := semXIR J (storesIR chB tab) afterCnt
    let afterSeed := semXIR J sd6 afterTable
    have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
    have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
    have hPL2 : rd afterTable.M pLSlot = toWord pos := by
      have hs' : chB + tab.length ≤ afterCnt.M.size := by unfold chB chEnd at *; omega
      have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
      obtain ⟨_, preserves, _, _⟩ := storesIR_sem J tab chB afterCnt countState.inv (by decide) hs' hw
      rw [preserves pLSlot (by decide) (by decide) (by decide) (Or.inr (by unfold pLSlot denseBase chB; omega)), hPL1]
    have hPL3 : rd afterSeed.M pLSlot = toWord pos := by
      have preserve := ((Lvm6.X.seedOK_sd6 J).2.2 afterTable (countState.stores tab hTab hC).inv hT).2.2
      rw [preserve pLSlot (by decide) (Or.inr (by unfold pLSlot denseBase hB; omega)), hPL2]
    have seed := (countState.stores tab hTab hC).seed hT
    have hstartTail : semXIR I startDyn afterSeed = semXIR J (.blk (startPs pos)) afterSeed :=
      loadPL_add1_blk I J afterSeed rWp pos
        [.const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1, .const rTo 0, .const rMt 0]
        seed.inv seed.scratch (by decide) (by decide) (by decide) hPL3
    change semXIR I (.seq (storesIR chB tab) (.seq sd6 startDyn)) (semXIR I denseCntDyn s) =
      semXIR J (.seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))) (semXIR J (cntIR pos) s)
    rw [countEq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
      sem_other_tape I J (storesIR chB tab) (noTape_stores chB tab),
      sem_other_tape I J sd6 (by exact ⟨trivial, trivial⟩), hstartTail]
  change BoundsOk J t (.seq (.seq (cntIR pos) tail) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR N))) s at ref
  change BoundsOk I t (.seq (.seq denseCntDyn tailDyn) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, between_tapes_loop_bound I J _ _ _ _ _ _ _ ref.2 (noLoop_denseWord _)⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOk_of_noLoopT'
    (show NoLoopT tailDyn from ⟨noLoopT_storesIR .., ⟨trivial, trivial⟩, noLoop_startDyn⟩) _⟩
  change BoundsOk I t (.seq (.seq (.seq startDyn0 (denseReadAtDyn rN))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)) lastDyn) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk J t (cntIR pos) s := ref.1.1
  refine ⟨⟨boundsOk_of_noLoopT' (show NoLoopT (.seq startDyn0 (denseReadAtDyn rN)) from
    ⟨⟨noLoop_loadPL rP, trivial⟩, noLoop_denseReadAtDyn ..⟩) _, between_tapes_loop_bound I J _ _ _ _ _ _ _ ct.1.2
      noLoop_denseCntBody⟩, boundsOk_of_noLoopT' (show NoLoopT lastDyn from ⟨noLoop_loadPL rKd, trivial⟩) _⟩

end Lvm6.Balanced.Dense

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open RowFold (Ready)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Save the offset established by the indexed log prefix and clear
the three registers used by the dense replay machine. -/
def replaySetup : XIR := .seq (.blk [.const rDensePos (toWord pLSlot)])
  (.seq (.store rDensePos 209) resetDenseB)

/-- Read the saved offset directly into its register. -/
def restoreOffset : XIR := .seq (.blk [.const 209 (toWord pLSlot)]) (.load 209 209)

theorem replaySetup_static :
    WF replaySetup ∧ NoLoopT replaySetup ∧ hasOut replaySetup = false ∧
    sizeIR replaySetup = 13 ∧ (∀ t, cost replaySetup t = 12) ∧ ¬ Writes replaySetup 209 := by
  simp [replaySetup,resetDenseB,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Writes,Prim.dst,
    cTmp,rDensePos,rDenseTmp,rDenseAux]

theorem restoreOffset_static :
    WF restoreOffset ∧ NoLoopT restoreOffset ∧ hasOut restoreOffset = false ∧
    sizeIR restoreOffset = 3 ∧ (∀ t, cost restoreOffset t = 3) ∧
    ∀ z, z ≠ 209 → ¬ Writes restoreOffset z := by
  simp [restoreOffset,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Writes,Prim.dst]
  intro z hz; omega

theorem replaySetup_run (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (p : Nat) (hp : rd s.M 209 = toWord p) :
    let t := semXIR I replaySetup s
    Inv t.M ∧ rd t.M pLSlot = toWord p ∧ DenseScratchZero t ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → z ≠ pLSlot → rd t.M z = rd s.M z := by
  let addr := XIR.blk [.const rDensePos (toWord pLSlot)]
  let a := semXIR I addr s
  let b := semXIR I (.store rDensePos 209) a
  have ia : Inv a.M := inv_sem I (by simp [addr,WF,Prim.dst,rDensePos]) hs
  have ha : rd a.M rDensePos = toWord pLSlot ∧ rd a.M 209 = rd s.M 209 := by
    unfold a addr
    rw [kc_blk_rd (by simp [Prim.dst,rDensePos]) I s hs.1]
    simp [kcEval,kcStep,upd,rDensePos]
  have size : pLSlot < a.M.size := by
    unfold a; rw [size_sem]; exact lt_of_lt_of_le (by decide) hz
  obtain ⟨hb,fb,ib⟩ := store_sem I a ia (v := 209) (by decide) (by decide) ha.1
    (by decide) (by decide) size
  obtain ⟨hw,_,_,_,_,hf⟩ := replaySetup_static
  refine ⟨inv_sem I hw hs,?_,resetScratchB I b ib,frame I _ s hw hs 209 (by decide) hf,?_⟩
  · exact (resetHeapB I b pLSlot (by decide)).trans (hb.trans (ha.2.trans hp))
  · intro z hr hn
    exact (resetHeapB I b z hr).trans ((fb z hn (by unfold regs at hr; unfold cTmp; omega)).trans
      (hframe I addr s (by simp [addr,Lo,Prim.dst,regs,rDensePos]) z hr))

theorem replaySetup_sem (I : Array Word) {c : Digest} {π : Proof} {log : Log} {s : St}
    (h : Ready c π log s) :
    let t := semXIR I replaySetup s
    Ready c π log t ∧ rd t.M pLSlot = toWord (posL π.size) ∧ DenseScratchZero t ∧
    rd t.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → z ≠ pLSlot → rd t.M z = rd s.M z := by
  let t := semXIR I replaySetup s
  obtain ⟨hi,he,hd,ho,hf⟩ := replaySetup_run I s h.inv h.size _ h.offset
  have size : t.M.size = s.M.size := size_sem ..
  refine ⟨⟨hi,size.symm ▸ h.size,ho.trans h.offset,?_,?_⟩,he,hd,ho,hf⟩
  · have eq : (fun k => rd t.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact hf _ (Nat.le_add_right_of_le (by decide : regs ≤ XB.mem6B))
        (ne_of_gt (lt_of_lt_of_le (by decide : pLSlot < XB.mem6B) (Nat.le_add_right _ _)))
    rw [eq]; exact h.sorted
  · intro l i
    rw [← h.points l i]
    have low : pLSlot < 2^32 := by decide
    have big : regs ≤ 2^32 := by decide
    have bound : 2^32 ≤ DomainLog.slot l.val (i.val/4) := by
      unfold DomainLog.slot DomainLog.base; omega
    unfold DomainLog.point
    rw [hf _ (by omega) (by omega),hf _ (by omega) (by omega)]

theorem restoreOffset_sem (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I restoreOffset s
    Inv t.M ∧ rd t.M 209 = rd s.M pLSlot ∧ ∀ z, z ≠ 209 → rd t.M z = rd s.M z := by
  let a := semXIR I (.blk [.const 209 (toWord pLSlot)]) s
  have ia : Inv a.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have ha : rd a.M 209 = toWord pLSlot ∧ ∀ z, z ≠ 209 → rd a.M z = rd s.M z := by
    unfold a
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [hz]
  obtain ⟨he,hf,hi⟩ := load_sem I a ia (d := 209) (by decide) (by decide) ha.1 (by decide)
  exact ⟨hi,he.trans (ha.2 _ (by decide)),fun z hz => (hf z hz).trans (ha.2 z hz)⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


def lengthTest : XIR := .seq (readAt 222 4)
  (.blk [.const 223 (toWord 14200),.op .ltu 223 222 223])

theorem lengthTest_static : WF lengthTest ∧ Lo lengthTest ∧ NoLoopT lengthTest ∧
    hasOut lengthTest = false ∧ sizeIR lengthTest = 7 ∧ ∀ t, cost lengthTest t = 7 := by
  simp [lengthTest,readAt,WF,Lo,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,regs,rA]

theorem lengthTest_sem (c : Digest) (π : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : π.size < 2^64) :
    let t := semXIR (crTape c π log) lengthTest s
    Inv t.M ∧ (rd t.M 223 = 0 ↔ 14200 ≤ π.size) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π log
  obtain ⟨hw,hl,_⟩ := lengthTest_static
  refine ⟨inv_sem _ hw hs,?_,hframe _ _ _ hl⟩
  obtain ⟨he,_,hz⟩ := kc_readAt I s hs.1 (d := 222) (pos := 4) (by decide) (by decide)
  have he' : I.getD 4 0 = toWord π.size := (getD_toArray _ _).trans (tape_getD4 c π log)
  rw [he'] at he
  rw [lengthTest,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hz,he]
  simp [kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord hp,
    toNat_toWord (by decide : 14200 < 2^64)]

/-- Recompute the tape offset independently of the caller's registers. -/
def startReplay : XIR := .seq Index.addressLog replaySetup

theorem startReplay_static : WF startReplay ∧ NoLoopT startReplay ∧ hasOut startReplay = false ∧
    sizeIR startReplay = 37 ∧ ∀ t, cost startReplay t = 36 := by
  obtain ⟨a,_,b,c,d,e⟩ := Index.address_static
  obtain ⟨f,g,h,i,j,_⟩ := replaySetup_static
  exact ⟨⟨a,f⟩,⟨b,g⟩,by simp [startReplay,hasOut,c,h],by simp [startReplay,sizeIR,d,i],
    by simp [startReplay,cost,e,j]⟩

theorem startReplay_sem (c : Digest) (π : Proof) (log : Log) (s : St)
    (hd : W.InDomW c π log) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π log) startReplay s
    Inv t.M ∧ rd t.M pLSlot = toWord (posL π.size) ∧ DenseScratchZero t ∧
    ∀ z, regs ≤ z → z ≠ pLSlot → rd t.M z = rd s.M z := by
  let I := crTape c π log
  let u := semXIR I Index.addressLog s
  have hu : Inv u.M := inv_sem I Index.address_static.1 hs
  obtain ⟨hi,off,zero,_,keep⟩ := replaySetup_run I u hu (by unfold u; rw [size_sem]; exact hz)
    _ (Index.address_sem c π log s hs (Index.offset_bound hd).2)
  exact ⟨hi,off,zero,fun z hr he => (keep z hr he).trans (hframe I _ s Index.address_static.2.1 z hr)⟩
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

open RowFold (AnswerBuffer Ready Table)

def scanReplay (tab : List Word) : XIR :=
  .seq startReplay (.seq (Dense.denseChainDyn 358 tab sd6) restoreOffset)

def guardedScan (tab : List Word) : XIR :=
  .seq lengthTest (.ite 223 (.blk []) (scanReplay tab))

theorem guarded_static (tab : List Word) (ht : tab.length = 1436) :
    WF (guardedScan tab) ∧ hasOut (guardedScan tab) = false ∧ sizeIR (guardedScan tab) ≤ 15513 ∧
    ∀ t, cost (guardedScan tab) t ≤ 13642 + 240*t := by
  obtain ⟨a,_,_,b,c,d⟩ := lengthTest_static
  obtain ⟨e,_,f,g,j⟩ := startReplay_static
  obtain ⟨k,_,m,n,o,_⟩ := restoreOffset_static
  have hw := Dense.wf_denseChainDyn 358 tab
  have hs := Dense.hasOut_denseChainDyn 358 tab
  have hz := Dense.size_denseChainDyn_le 358 tab
  refine ⟨⟨a,by simp [WF,scanReplay,e,k,hw]⟩,?_,?_,?_⟩
  · simp [guardedScan,scanReplay,hasOut,b,f,m,hs]
  · simp only [guardedScan,scanReplay,sizeIR,c,g,n,blkSteps,List.length_nil,ite_true]; omega
  · intro t
    have := Dense.cost_denseChainDyn_le 358 tab t
    simp only [guardedScan,scanReplay,cost,d,j,o,blkSteps,List.length_nil,ite_true]; omega

theorem guarded_safe (tab : List Word) (ht : tab.length = 1436) : SafeRun (guardedScan tab) := by
  intro c π log s hd hs hz
  let I := crTape c π log
  let u := semXIR I lengthTest s
  obtain ⟨hu,short,_⟩ := lengthTest_sem c π log s hs (Index.offset_bound hd).2
  rw [guardedScan,BoundsOk]
  refine ⟨boundsOk_of_noLoopT' lengthTest_static.2.2.1 _,?_⟩
  rw [BoundsOk]
  split
  next he =>
    have len : 14200 ≤ π.size := short.mp he
    have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
    obtain ⟨hv,off,zero,_⟩ := startReplay_sem c π log u hd hu size
    let v := semXIR I startReplay u
    have sz : chEnd ≤ v.M.size := by
      unfold v; rw [size_sem]; exact le_trans (by decide) size
    exact ⟨boundsOk_of_noLoopT' startReplay_static.2.1 _,
      Dense.bounds_denseChainDyn c π log 358 tab (by omega) len hd.2.1 hd.2.2 v
        (Dense.virtualOf_model c π log v len hv zero) sz off,
      boundsOk_of_noLoopT' restoreOffset_static.2.1 _⟩
  next => trivial

theorem virtual_eq (π : Proof) {s t : St}
    (keep : ∀ i < 1775, rd t.M (denseBase+i) = rd s.M (denseBase+i)) :
    Dense.virtualOf π t = Dense.virtualOf π s := by
  have eq : Dense.prefixWords t = Dense.prefixWords s := by
    unfold Dense.prefixWords
    exact List.map_congr_left (fun i hi => keep i (List.mem_range.mp hi))
  rw [Dense.virtualOf,Dense.virtualOf,eq]

theorem scan_chain (c : Digest) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (hd : W.InDomW c π log) (len : 14200 ≤ π.size)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f) (clean : ¬ StateHit log)
    (hit : Merkle.replay log f 358 0 .empty #[] = some a)
    (tab : List Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (off : rd s.M pLSlot = toWord (posL π.size)) (zero : DenseScratchZero s)
    (hT : TabW (crTape c (Dense.virtualOf π s) log) (Merkle.chainTarget f) 358 tab) :
    let t := semXIR (crTape c π log) (Dense.denseChainDyn 358 tab sd6) s
    Inv t.M ∧ AnswerBuffer ansB a t.M ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → rd t.M z = rd s.M z := by
  let v := Dense.virtualOf π s
  have hv : v.size = π.size := Dense.virtualOf_size s len
  have sz : chEnd ≤ s.M.size := le_trans (by decide) hz
  have ht := hT.1
  have eq := Dense.denseChainDyn_exact _ _ s _ 358 tab (by decide) (by omega)
    (Dense.virtualOf_model c π log s len hs zero) sz off
  refine ⟨inv_sem _ (Dense.wf_denseChainDyn _ _) hs,?_⟩
  rw [eq]
  have hsd : SeedOK sd6 (crTape c v log) Wire.seed := seedOK_sd6 _
  exact Merkle.chain_answers c v log (by rw [hv]; rfl) hd.2.1
    (by rw [tape_length_eq c π v log hv]; exact hd.2.2) f default a seed cap clean hit hT hsd s hs sz

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

open RowFold (AnswerBuffer Ready Table)

theorem guarded_sem (c : Digest) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (hd : W.InDomW c π log) (len : 14200 ≤ π.size)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f) (clean : ¬ StateHit log)
    (hit : Merkle.replay log f 358 0 .empty #[] = some a)
    (tab : List Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hT : TabW (crTape c (Dense.virtualOf π s) log) (Merkle.chainTarget f) 358 tab) :
    let t := semXIR (crTape c π log) (guardedScan tab) s
    Inv t.M ∧ AnswerBuffer ansB a t.M ∧ rd t.M 209 = toWord (posL π.size) ∧
    ∀ z, 2^32 ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π log
  let u := semXIR I lengthTest s
  let v := semXIR I startReplay u
  let r := semXIR I (Dense.denseChainDyn 358 tab sd6) v
  obtain ⟨hu,short,fu⟩ := lengthTest_sem c π log s hs (Index.offset_bound hd).2
  obtain ⟨hv,off,zero,fv⟩ := startReplay_sem c π log u hd hu (by unfold u; rw [size_sem]; exact hz)
  have size : XB.mem6B ≤ v.M.size := by unfold v u; rw [size_sem,size_sem]; exact hz
  have eq : Dense.virtualOf π v = Dense.virtualOf π s := by
    apply virtual_eq
    intro i _
    have hl := denseRegion_high i
    exact (fv _ hl (by unfold pLSlot denseBase; omega)).trans (fu _ hl)
  rw [← eq] at hT
  obtain ⟨hr,ans,fr⟩ := scan_chain c π log f a hd len seed cap clean hit tab v hv size off zero hT
  obtain ⟨ht,addr,ft⟩ := restoreOffset_sem I r hr
  rw [guardedScan,semXIR_seq,semXIR,ite_eq_left (short.mpr len)]
  refine ⟨ht,⟨ans.1,?_⟩,addr.trans ((fr pLSlot (by decide) (.inr (by decide))).trans off),?_⟩
  · intro k hk b hb
    exact (ft _ (by unfold ansB; omega)).trans (ans.2 k hk b hb)
  · intro z hz'
    have low : regs ≤ z := le_trans (by decide) hz'
    exact (ft _ (by omega)).trans ((fr z low (.inr (le_trans (by decide) hz'))).trans
      ((fv z low (by unfold pLSlot denseBase; omega)).trans (fu z low)))

theorem replay_frame {c : Digest} {π : Proof} {log : Log} {s t : St}
    (h : Ready c π log s) (ht : Inv t.M) (size : t.M.size = s.M.size)
    (off : rd t.M 209 = toWord (posL π.size)) (keep : ∀ z, 2^32 ≤ z → rd t.M z = rd s.M z) :
    Ready c π log t ∧ ∀ l P, Table l P s.M → Table l P t.M := by
  refine ⟨⟨ht,size.symm ▸ h.size,off,?_,?_⟩,?_⟩
  · have eq : (fun k => rd t.M (XB.mem6B+k)) = (fun k => rd s.M (XB.mem6B+k)) := by
      funext k
      exact keep _ (Nat.le_add_right_of_le (by decide))
    rw [eq]; exact h.sorted
  · intro l i
    rw [← h.points l i]
    unfold DomainLog.point
    rw [keep _ (by unfold DomainLog.slot DomainLog.base; omega),
      keep _ (by unfold DomainLog.slot DomainLog.base; omega)]
  · intro l P table
    refine ⟨table.1,fun j hj => ?_⟩
    exact (rdE2_of_frame (keep _ (by unfold RowFold.coeffBase; omega))
      (keep _ (by unfold RowFold.coeffBase; omega))).trans (table.2 j hj)

theorem replay_ok {fill : XIR} (tab : List Word) (ht : tab.length = 1436)
    (hw : WF fill) (hl : NoLoopT fill) (ho : hasOut fill = false)
    (hs : sizeIR fill ≤ 61000) (hc : ∀ t, cost fill t ≤ 136877) :
    ReplayOk (.seq fill (guardedScan tab)) := by
  obtain ⟨a,b,d,e⟩ := guarded_static tab ht
  refine ⟨⟨hw,a⟩,by simp [hasOut,ho,b],(SafeRun.fixed hl).seq hw (guarded_safe tab ht),?_,?_⟩
  · rw [sizeIR]; omega
  · intro t
    have := hc t
    have := e t
    rw [cost]; omega
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Merkle
open RecursionFast Lvm Lvm.X Wire
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def replayLength (p : Nat) : Nat := (Wire.schedule[p]?.getD (0,0,0)).1

def replayWords (p : Nat) : Nat := (replayLength p - 32) / 8

def replayOffset (p : Nat) : Nat := ∑ k ∈ Finset.range p, replayWords k

theorem replayOffset_succ (p : Nat) :
    replayOffset (p+1) = replayOffset p + replayWords p :=
  Finset.sum_range_succ _ _

theorem replayOffset_mono : Monotone replayOffset :=
  monotone_nat_of_le_succ fun p => by rw [replayOffset_succ]; exact Nat.le_add_right _ _

def replayEntry (p : Nat) : List Word :=
  [toWord (replayLength p), toWord (5 + replayOffset p), 0, 0]

def replayTab : List Word := (List.range 359).flatMap replayEntry

theorem replayEntry_length (p : Nat) : (replayEntry p).length = 4 := rfl

theorem replayTab_length : replayTab.length = 1436 := by
  have h : ∀ n : Nat, ((List.range n).flatMap replayEntry).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [replayEntry_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_comm _ _
  exact h 359

structure ReplayLayout (f : Front) : Prop where
  total : replayOffset 358 ≤ 1775
  aligned : ∀ p : Nat, 0 < p → p < 358 → replayLength p = 32 + 8 * replayWords p
  slices : ∀ p : Nat, 0 < p → p < 358 →
    f.msgs[p]?.getD .empty = f.raw.extract (8 * replayOffset p) (8 * replayOffset p + 8 * replayWords p)

private theorem replaySlice (v : Proof) {a n : Nat} (h : a+n ≤ 14200) :
    (v.extract 0 14200).extract a (a+n) = v.extract a (a+n) := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.data_extract, Array.size_extract]
    omega
  · intro i hi1 hi2
    simp only [ByteArray.data_extract, Array.getElem_extract, Nat.zero_add]

theorem replayTab_spec (c : Digest) (v : Proof) (L : Log) {f : Front}
    (layout : ReplayLayout f) (hv : 14200 ≤ v.size) (prefixEq : v.extract 0 14200 = f.raw) :
    TabW (crTape c v L) (chainTarget f) 358 replayTab := by
  refine ⟨replayTab_length, fun p hp hpN => ?_⟩
  have addr := getD_flatMap4 replayEntry replayEntry_length 359 p 1 (by omega) (by decide)
  change replayTab.getD (4*p+1) 0 = toWord (5 + replayOffset p) at addr
  have bound := (replayOffset_mono hpN).trans layout.total
  rw [addr, toNat_toWord (by omega)]
  refine ⟨by omega, fun hlt st => ?_⟩
  have len := getD_flatMap4 replayEntry replayEntry_length 359 p 0 (by omega) (by decide)
  change replayTab.getD (4*p) 0 = toWord (replayLength p) at len
  have endBound := (replayOffset_mono (Nat.succ_le_of_lt hlt)).trans layout.total
  rw [replayOffset_succ] at endBound
  have he : 8 * replayOffset p + 8 * replayWords p ≤ 14200 := by omega
  have msg := layout.slices p hp hlt
  rw [← prefixEq, replaySlice v he] at msg
  have sz : (chainTarget f p st).size = 32 + 8 * replayWords p := by
    rw [chainTarget, ite_eq_right hp.ne', ByteArray.size_append,
      show (bytes st).size = 32 from st.size_toArray, msg, extract_size v (he.trans hv)]
  rw [len, layout.aligned p hp hlt, sz]
  refine ⟨rfl, by omega, fun j hj => ?_⟩
  rw [chainTarget, ite_eq_right hp.ne', msg, ByteArray.data_append, Array.toList_append,
    show (bytes st).data.toList = st.toList from rfl, packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · rw [crTape, getD_toArray, Nat.add_assoc, tape_getD_proof c v L (by omega),
      ← List.getD_eq_getElem _ 0, extract_words v (he.trans hv) (by omega)]

end Lvm6.Balanced.Merkle

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.X
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

inductive Source where
  | literal (w : Word)
  | disk (k : Nat)
  | nonce (bit width : Nat)

def Source.Valid : Source → Prop
  | .literal _ => True
  | .disk k => k < 1492
  | .nonce bit width => 0 < width ∧ width < 64 ∧ bit + width ≤ 1144

instance (s : Source) : Decidable s.Valid := by
  cases s <;> unfold Source.Valid <;> infer_instance

def layoutHeader : List Source :=
  [.literal (toWord (Wire.le Wire.magic 0 8)), .literal 1, .literal 131072] ++
    (List.range 12).map Source.disk ++ List.replicate 86 (.literal 0) ++ [.disk 12, .disk 13]

/-- Number of implicit zeros before logical word j in the message stream. -/
def layoutZeros (j : Nat) : Nat := min 4 (j-553) + min 4 (j-718)

def layoutData (j k i : Nat) : Source :=
  if (553 ≤ j+i ∧ j+i < 557) ∨ (718 ≤ j+i ∧ j+i < 722) then .literal 0
  else .disk (k+i-(layoutZeros (j+i) - layoutZeros j))

def layoutMessages : List (Nat × Nat × Nat) → Nat → Nat → Nat → List Source
  | [], _, _, _ => []
  | (n,w,_)::rest, j, k, bit =>
    let count := (n-32)/8 - (if w == 0 then 0 else 1)
    let extra := if w > 0 then [Source.nonce bit w] else []
    (List.range count).map (layoutData j k) ++ extra ++
      layoutMessages rest (j+count+extra.length)
        (k+count-(layoutZeros (j+count) - layoutZeros j)) (bit+w)

def layout : List Source :=
  layoutHeader ++ layoutMessages (Wire.schedule.toList.drop 2) 103 14 0

theorem layout_length : layout.length = 1775 := by decide

theorem layout_valid : ∀ s ∈ layout, Source.Valid s := by
  have h : layout.all (fun s => decide s.Valid) = true := by decide
  intro s hs
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

structure CellOk (cell : Source → Nat → XIR) (value : Proof → Source → Word) : Prop where
  static : ∀ src, src.Valid → ∀ dst, let x := cell src dst
    WF x ∧ NoLoopT x ∧ hasOut x = false ∧ sizeIR x ≤ 75 ∧ ∀ t, cost x t ≤ 75
  sem : ∀ src, src.Valid → ∀ dst, regs ≤ dst → dst < XB.mem6B →
    ∀ (c : Digest) (π : Proof) (log : Log) (s : St), Inv s.M → XB.mem6B ≤ s.M.size →
      14200 ≤ π.size →
      let t := semXIR (crTape c π log) (cell src dst) s
      Inv t.M ∧ rd t.M dst = value π src ∧
        ∀ z, regs ≤ z → z ≠ dst → rd t.M z = rd s.M z

def fill (cell : Source → Nat → XIR) : List Source → Nat → XIR
  | [], _ => .blk []
  | src::xs, dst => .seq (cell src dst) (fill cell xs (dst+1))

def replayFill (cell : Source → Nat → XIR) : XIR := fill cell layout denseBase

variable {cell : Source → Nat → XIR} {value : Proof → Source → Word}

theorem fill_static (h : CellOk cell value) (xs : List Source) (dst : Nat)
    (hv : ∀ src ∈ xs, Source.Valid src) :
    let x := fill cell xs dst
    WF x ∧ NoLoopT x ∧ hasOut x = false ∧ sizeIR x ≤ 1+76*xs.length ∧
      ∀ t, cost x t ≤ 1+76*xs.length := by
  induction xs generalizing dst with
  | nil => simp [fill,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | cons src xs ih =>
    obtain ⟨hw,hl,ho,hz,hc⟩ := h.static src (hv src List.mem_cons_self) dst
    obtain ⟨aw,al,ao,az,ac⟩ := ih (dst+1) (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_⟩
    · simp [fill,hasOut,ho,ao]
    · rw [fill,sizeIR,List.length_cons]; omega
    · intro t
      have := hc t
      have := ac t
      rw [fill,cost,List.length_cons]; omega

theorem fill_sem (h : CellOk cell value) (xs : List Source) (dst : Nat)
    (hv : ∀ src ∈ xs, Source.Valid src) (hl : regs ≤ dst) (hu : dst+xs.length ≤ XB.mem6B)
    (c : Digest) (π : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (hlen : 14200 ≤ π.size) :
    let t := semXIR (crTape c π log) (fill cell xs dst) s
    Inv t.M ∧ (∀ i (hi : i < xs.length), rd t.M (dst+i) = value π xs[i]) ∧
      ∀ z, regs ≤ z → (z < dst ∨ dst+xs.length ≤ z) → rd t.M z = rd s.M z := by
  induction xs generalizing dst s with
  | nil => exact ⟨hs,fun i hi => by simp at hi,fun _ _ _ => rfl⟩
  | cons src xs ih =>
    rw [List.length_cons] at hu
    let u := semXIR (crTape c π log) (cell src dst) s
    obtain ⟨hi,hr,hf⟩ := h.sem src (hv src List.mem_cons_self) dst hl (by omega)
      c π log s hs hz hlen
    have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
    obtain ⟨ht,ha,hg⟩ := ih (dst+1) (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      (by omega) (by omega) u hi size
    refine ⟨ht,?_,?_⟩
    · intro i hi'
      cases i with
      | zero => exact (hg dst hl (.inl (by omega))).trans hr
      | succ i =>
        rw [List.length_cons] at hi'
        rw [List.getElem_cons_succ,show dst+i.succ = dst+1+i by omega]
        exact ha i (by omega)
    · intro z hz' hout
      rw [List.length_cons] at hout
      exact (hg z hz' (by omega)).trans (hf z hz' (by omega))

theorem replayFill_static (h : CellOk cell value) :
    WF (replayFill cell) ∧ NoLoopT (replayFill cell) ∧ hasOut (replayFill cell) = false ∧
      sizeIR (replayFill cell) ≤ 136877 ∧ ∀ t, cost (replayFill cell) t ≤ 136877 := by
  have a := fill_static h layout denseBase layout_valid
  dsimp only at a
  rw [layout_length] at a
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1.trans (by decide),fun t => (a.2.2.2.2 t).trans (by decide)⟩

theorem replayFill_sem (h : CellOk cell value) (c : Digest) (π : Proof) (log : Log)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (hlen : 14200 ≤ π.size) :
    let t := semXIR (crTape c π log) (replayFill cell) s
    Inv t.M ∧ Dense.prefixWords t = layout.map (value π) ∧
      ∀ z, regs ≤ z → (z < denseBase ∨ denseBase+1775 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨ht,hr,hf⟩ := fill_sem h layout denseBase layout_valid (by decide)
    (by rw [layout_length]; decide) c π log s hs hz hlen
  rw [layout_length] at hf
  refine ⟨ht,?_,hf⟩
  apply List.ext_getElem
  · rw [Dense.prefixWords_length,List.length_map,layout_length]
  · intro i hi hj
    rw [List.length_map] at hj
    simp only [Dense.prefixWords,List.getElem_map,List.getElem_range]
    exact hr i hj

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 10000

def nonceWord (π : Proof) (bit width : Nat) : Word :=
  let w := packBytes (π.data.toList.drop 3)
  let k := 1492 + bit/64
  (((w.getD k 0) >>> (bit%64)) ||| ((w.getD (k+1) 0) <<< (64-bit%64))) &&&
    toWord (2^width-1)

/-- XIR masks shift counts modulo 64. Splitting the high shift in two
also handles a field starting exactly at a word boundary. -/
def nonceOps (bit width dst : Nat) : List Prim :=
  [.const 214 (toWord (bit%64)), .op .shr 212 212 214,
   .const 214 1, .op .shl 213 213 214,
   .const 214 (toWord (63-bit%64)), .op .shl 213 213 214,
   .op .or 212 212 213, .const 214 (toWord (2^width-1)),
   .op .and 212 212 214, .const 213 (toWord dst)]

def nonceCell (bit width dst : Nat) : XIR :=
  let k := 1492 + bit/64
  .seq (Header.read3 212 (5+k)) (.seq (Header.read3 213 (5+(k+1)))
    (.seq (.blk (nonceOps bit width dst)) (.store 213 212)))

theorem nonceCell_static (bit width dst : Nat) :
    WF (nonceCell bit width dst) ∧ NoLoopT (nonceCell bit width dst) ∧
    hasOut (nonceCell bit width dst) = false ∧ sizeIR (nonceCell bit width dst) = 61 ∧
    (∀ t, cost (nonceCell bit width dst) t = 60) ∧
    ¬ Writes (nonceCell bit width dst) 209 := by
  simp [nonceCell,nonceOps,Header.read3,Header.align,readAt,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,
    Writes,Prim.dst,rA,cTmp]

theorem nonceCell_sem (c : Digest) (π : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (bit width dst : Nat) (hlen : 14200 ≤ π.size)
    (hb : bit+width ≤ 1144) (_hw : 0 < width) (_hu : width < 64)
    (hd : regs ≤ dst) (hm : dst < XB.mem6B) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π log) (nonceCell bit width dst) s
    Inv t.M ∧ rd t.M dst = nonceWord π bit width ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → z ≠ dst → rd t.M z = rd s.M z := by
  let I := crTape c π log
  let k := 1492 + bit/64
  let a := semXIR I (Header.read3 212 (5+k)) s
  let b := semXIR I (Header.read3 213 (5+(k+1))) a
  let u := semXIR I (.blk (nonceOps bit width dst)) b
  have ha : Inv a.M := inv_sem I (Header.wf_read3 _ _ (by decide)) hs
  have hB : Inv b.M := inv_sem I (Header.wf_read3 _ _ (by decide)) ha
  have hu : Inv u.M := inv_sem I (by simp [nonceOps,WF,Prim.dst]) hB
  have hk : k ≤ 1510 := by unfold k; omega
  have e1 := (Header.read3_sem I s hs.1 (d := 212) (k := 5+k) (by decide) (by omega)).1
  have e2 := (Header.read3_sem I a ha.1 (d := 213) (k := 5+(k+1)) (by decide) (by omega)).1
  have lo : rd b.M 212 = (packBytes (π.data.toList.drop 3)).getD k 0 := by
    unfold b
    rw [e2 _ (by decide) (by decide),ite_eq_right (by decide)]
    unfold a
    rw [e1 _ (by decide) (by decide),ite_eq_left rfl]
    exact Header.proof_word c π log k (by omega)
  have hi : rd b.M 213 = (packBytes (π.data.toList.drop 3)).getD (k+1) 0 := by
    unfold b
    rw [e2 _ (by decide) (by decide),ite_eq_left rfl]
    exact Header.proof_word c π log (k+1) (by omega)
  have hOps : rd u.M 213 = toWord dst ∧ rd u.M 212 = nonceWord π bit width := by
    unfold u
    rw [kc_blk_rd (by simp [nonceOps,Prim.dst]) I b hB.1]
    simp only [nonceOps,kcEval,List.foldl_cons,List.foldl_nil,kcStep]
    simp [upd,XOp.eval,lo,hi,nonceWord,k,toNat_toWord (show bit%64 < 2^64 by omega),
      toNat_toWord (show 63-bit%64 < 2^64 by omega),Nat.mod_eq_of_lt (show 63-bit%64 < 64 by omega),
      BitVec.shiftLeft_add,show 64-bit%64 = 1+(63-bit%64) by omega]
  have size : dst < u.M.size := by unfold u b a; simp only [size_sem]; omega
  obtain ⟨eq,hf,ht⟩ := store_sem I u hu (v := 212) (by decide) (by decide) hOps.1 hd
    (lt_trans hm (by decide)) size
  have hh := nonceCell_static bit width dst
  refine ⟨ht,eq.trans hOps.2,frame I _ s hh.1 hs _ (by decide) hh.2.2.2.2.2,?_⟩
  intro z hr hn
  exact (hf z hn (by unfold regs at hr; unfold cTmp; omega)).trans
    ((hframe I (.blk (nonceOps bit width dst)) b (by simp [nonceOps,Lo,Prim.dst,regs]) z hr).trans
      ((hframe I _ a (Header.lo_read3 _ _ (by decide)) z hr).trans
        (hframe I _ s (Header.lo_read3 _ _ (by decide)) z hr)))

private theorem wire_le_step (π : Proof) (a n : Nat) :
    Wire.le π a (n+1) = 2^(8*n) * (π[a+n]?.getD 0).toNat + Wire.le π a n := by
  simp only [Wire.le, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one]
  change (List.range' 0 (n+1)).foldl (fun x j => x + ((π[a+j]?.getD 0).toNat <<< (8*j))) 0 =
    2^(8*n) * (π[a+n]?.getD 0).toNat +
      (List.range' 0 n).foldl (fun x j => x + ((π[a+j]?.getD 0).toNat <<< (8*j))) 0
  rw [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.zero_add,
    Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm]

private theorem wire_le_bits (π : Proof) (a n : Nat) :
    Wire.le π a n < 2^(8*n) ∧ ∀ j < 8*n, (Wire.le π a n).testBit j =
      (π[a+j/8]?.getD 0).toNat.testBit (j%8) := by
  induction n with
  | zero => exact ⟨by simp [Wire.le,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]; rfl,by omega⟩
  | succ n ih =>
    rw [wire_le_step]
    constructor
    · have h : (π[a+n]?.getD 0).toNat < 256 := UInt8.toNat_lt _
      rw [Nat.mul_succ,pow_add]
      exact lt_of_lt_of_le (Nat.add_lt_add_left ih.1 _) (by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ h)
    · intro j hj
      rw [Nat.testBit_two_pow_mul_add _ ih.1]
      split
      · exact ih.2 _ (by omega)
      · rw [show j/8 = n by omega,show j%8 = j-8*n by omega]

theorem nonceWord_wire (π : Proof) (bit width : Nat) (hw : width < 64) :
    (nonceWord π bit width).toNat =
      (Wire.le π (11939+bit/8) ((bit%8+width+7)/8) >>> (bit%8)) % (2^width) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BitVec.testBit_toNat,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  unfold nonceWord
  dsimp only
  rw [BitVec.getLsbD_and,toWord,BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < width
  · have hj64 : j < 64 := by omega
    simp only [hj,hj64,decide_true,Bool.true_and,Bool.and_true]
    rw [(wire_le_bits π (11939+bit/8) ((bit%8+width+7)/8)).2 (bit%8+j) (by omega),
      BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
    by_cases h : j < 64-bit%64
    · simp only [hj64,h,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.or_false]
      rw [kc_getLsbD_packBytes _ _ (by omega),kc_getLsbD_byte,List.getD_eq_getElem?_getD,
        List.getElem?_drop,Array.getElem?_toList,
        show 3+(8*(1492+bit/64)+(bit%64+j)/8) = 11939+bit/8+(bit%8+j)/8 by omega,
        show (bit%64+j)%8 = (bit%8+j)%8 by omega]
      rfl
    · rw [BitVec.getLsbD_of_ge _ (bit%64+j) (by omega)]
      simp only [hj64,h,decide_true,decide_false,Bool.not_false,Bool.true_and,Bool.false_or]
      rw [kc_getLsbD_packBytes _ _ (by omega),kc_getLsbD_byte,List.getD_eq_getElem?_getD,
        List.getElem?_drop,Array.getElem?_toList,
        show 3+(8*(1492+bit/64+1)+(j-(64-bit%64))/8) = 11939+bit/8+(bit%8+j)/8 by omega,
        show (j-(64-bit%64))%8 = (bit%8+j)%8 by omega]
      rfl
  · simp [hj]
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


def putLiteral (w : Word) (dst : Nat) : XIR :=
  .seq (.blk [.const 212 w,.const 213 (toWord dst)]) (.store 213 212)

def replayCell : Source → Nat → XIR
  | .literal w => putLiteral w
  | .disk k => packedCell k
  | .nonce bit width => nonceCell bit width

def replayValue (π : Proof) : Source → Word
  | .literal w => w
  | .disk k => (packBytes (π.data.toList.drop 3)).getD k 0
  | .nonce bit width => nonceWord π bit width

theorem putLiteral_sem (w : Word) (dst : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ dst) (hm : dst < XB.mem6B) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (putLiteral w dst) s
    Inv t.M ∧ rd t.M dst = w ∧ ∀ z, regs ≤ z → z ≠ dst → rd t.M z = rd s.M z := by
  let initWords : XIR := .blk [.const 212 w,.const 213 (toWord dst)]
  let u := semXIR I initWords s
  have hu : Inv u.M := inv_sem I (by simp [initWords,WF,Prim.dst]) hs
  have he : rd u.M 212 = w ∧ rd u.M 213 = toWord dst := by
    unfold u initWords
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  have size : u.M.size = s.M.size := size_sem ..
  obtain ⟨eq,keep,ht⟩ := store_sem I u hu (v := 212) (by decide) (by decide) he.2 hl
    (hm.trans (by decide)) (by omega)
  refine ⟨ht,eq.trans he.1,?_⟩
  intro z hr hn
  exact (keep z hn (by unfold regs at hr; unfold cTmp; omega)).trans
    (hframe I initWords s (by simp [initWords,Lo,Prim.dst,regs]) z hr)

theorem replayCell_ok : CellOk replayCell replayValue where
  static src _ dst := by
    cases src with
    | literal w => simp [replayCell,putLiteral,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,cTmp]
    | disk k =>
      obtain ⟨a,b,c,d,e,_⟩ := packedCell_static k dst
      exact ⟨a,b,c,d.trans_le (by decide),fun t => (e t).trans_le (by decide)⟩
    | nonce bit width =>
      obtain ⟨a,b,c,d,e,_⟩ := nonceCell_static bit width dst
      exact ⟨a,b,c,d.trans_le (by decide),fun t => (e t).trans_le (by decide)⟩
  sem src valid dst hl hm c π log s hs hz len := by
    cases src with
    | literal w => exact putLiteral_sem w dst _ s hs hl hm hz
    | disk k =>
      obtain ⟨a,b,_,d⟩ := packedCell_sem c π log s hs k dst valid (by omega)
        hl (hm.trans (by decide)) (hm.trans_le hz)
      exact ⟨a,b,d⟩
    | nonce bit width =>
      obtain ⟨hw,hu,hb⟩ := valid
      obtain ⟨a,b,_,d⟩ := nonceCell_sem c π log s hs bit width dst len hb hw hu hl hm hz
      exact ⟨a,b,d⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

open RowFold (AnswerBuffer Ready Table)
open Merkle (replayTab replayTab_length)

def expandFront (π : Proof) : ByteArray :=
  bArr (wordsBytes (layout.map (replayValue π)))

def replayProgram : XIR := .seq (replayFill replayCell) (guardedScan replayTab)

/-- The common cell estimate overcharges the 1492 packed words. -/
def cellBound : Source → Nat
  | .disk _ => 26
  | _ => 76

theorem fill_size (xs : List Source) (dst : Nat) (hv : ∀ src ∈ xs, Source.Valid src) :
    sizeIR (fill replayCell xs dst) ≤ 1 + (xs.map cellBound).sum := by
  induction xs generalizing dst with
  | nil => simp [fill,sizeIR,blkSteps]
  | cons src xs ih =>
    have step : sizeIR (replayCell src dst) + 1 ≤ cellBound src := by
      have h := (replayCell_ok.static src (hv src List.mem_cons_self) dst).2.2.2.1
      cases src with
      | disk k => rw [replayCell,(packedCell_static k dst).2.2.2.1]; exact le_rfl
      | literal w => exact Nat.succ_le_succ h
      | nonce b n => exact Nat.succ_le_succ h
    have tail := ih (dst+1) (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    rw [fill,sizeIR,List.map_cons,List.sum_cons]
    omega

theorem replay_fill_size : sizeIR (replayFill replayCell) ≤ 61000 := by
  have count : 1 + (layout.map cellBound).sum ≤ 61000 := by decide +kernel
  exact (fill_size layout denseBase layout_valid).trans count

theorem replayProgram_ok : ReplayOk replayProgram := by
  obtain ⟨hw,hl,ho,_,hc⟩ := replayFill_static replayCell_ok
  exact replay_ok _ replayTab_length hw hl ho replay_fill_size hc

theorem replayProgram_budget (t : Nat) :
    sizeIR replayProgram ≤ 80000 ∧ cost replayProgram t ≤ 150520 + 240*t := by
  obtain ⟨_,_,_,_,hc⟩ := replayFill_static replayCell_ok
  obtain ⟨_,_,hs,hb⟩ := guarded_static _ replayTab_length
  have := replay_fill_size
  have := hc t
  have := hb t
  rw [replayProgram,sizeIR,cost]; omega

theorem virtual_prefix (π : Proof) (s : St)
    (he : Dense.prefixWords s = layout.map (replayValue π)) :
    (Dense.virtualOf π s).extract 0 14200 = expandFront π := by
  have h : (wordsBytes (Dense.prefixWords s)).length = 14200 := by
    rw [wordsBytes_length,Dense.prefixWords_length]; decide
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Dense.virtualOf,expandFront,bArr,ByteArray.data_extract,Array.toList_extract,List.extract,
    List.toList_toArray,Nat.sub_zero,List.drop_zero,← he]
  rw [← h,List.take_left]

theorem after_fill (c : Digest) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (hd : W.InDomW c π log) (len : 14200 ≤ π.size)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f) (clean : ¬ StateHit log)
    (hit : Merkle.replay log f 358 0 .empty #[] = some a)
    (slices : Merkle.ReplayLayout f) (raw : expandFront π = f.raw)
    (u : St) (hu : Inv u.M) (hz : XB.mem6B ≤ u.M.size)
    (he : Dense.prefixWords u = layout.map (replayValue π)) :
    let t := semXIR (crTape c π log) (guardedScan replayTab) u
    Inv t.M ∧ AnswerBuffer ansB a t.M ∧ rd t.M 209 = toWord (posL π.size) ∧
    ∀ z, 2^32 ≤ z → rd t.M z = rd u.M z := by
  have hv : 14200 ≤ (Dense.virtualOf π u).size := by rw [Dense.virtualOf_size u len]; exact len
  have ht := Merkle.replayTab_spec c _ log slices hv ((virtual_prefix π u he).trans raw)
  exact guarded_sem c π log f a hd len seed cap clean hit replayTab u hu hz ht

theorem from_fill (c : Digest) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (hd : W.InDomW c π log) (len : 14200 ≤ π.size)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f) (clean : ¬ StateHit log)
    (hit : Merkle.replay log f 358 0 .empty #[] = some a)
    (slices : Merkle.ReplayLayout f) (raw : expandFront π = f.raw) :
    ∀ fill : XIR, (∀ s : St, Inv s.M → XB.mem6B ≤ s.M.size →
      let u := semXIR (crTape c π log) fill s
      Inv u.M ∧ Dense.prefixWords u = layout.map (replayValue π) ∧
        ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 1775 ≤ z) → rd u.M z = rd s.M z) →
    Replays (.seq fill (guardedScan replayTab)) c π log a := by
  intro fill spec s h
  dsimp only [semXIR_seq]
  let I := crTape c π log
  let u := semXIR I fill s
  obtain ⟨hu,he,keep⟩ := spec s h.inv h.size
  have hz : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact h.size
  obtain ⟨hi,buf,off,hf⟩ := after_fill c π log f a hd len seed cap clean hit slices raw u hu hz he
  have sz : (semXIR I (guardedScan replayTab) u).M.size = s.M.size := by
    unfold u; rw [size_sem,size_sem]
  obtain ⟨ready,frame⟩ := replay_frame h hi sz off (fun z hb =>
    (hf z hb).trans (keep z (le_trans (by decide) hb) (.inr (le_trans (by decide) hb))))
  exact ⟨ready,buf,frame⟩

theorem replayProgram_sem (c : Digest) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (hd : W.InDomW c π log) (len : 14200 ≤ π.size)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f) (clean : ¬ StateHit log)
    (hit : Merkle.replay log f 358 0 .empty #[] = some a)
    (slices : Merkle.ReplayLayout f) (raw : expandFront π = f.raw) :
    Replays replayProgram c π log a := by
  exact from_fill c π log f a hd len seed cap clean hit slices raw (replayFill replayCell)
    (fun s hs hz => replayFill_sem replayCell_ok c π log s hs hz len)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
open Lvm6.Cert (DD)
open Lvm6.Balanced.Basis (body prepareLevel replayProgram)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 30000

def balancedBody : XIR := body (prepareLevel replayProgram)
def balancedSolve : XIR := Index.indexed balancedBody
def balancedRecovery : XIR := DomainLog.recovery balancedSolve
def balancedDecoder : XIR := decoder balancedRecovery

theorem balancedBody_ok : Index.BodyOk balancedBody := Basis.prepared_body_ok Basis.replayProgram_ok

theorem balancedBody_budget (t : Nat) :
    sizeIR balancedBody ≤ 510000 ∧ cost balancedBody t ≤ 71139684869176 + 720*t := by
  obtain ⟨hc,hs⟩ := Basis.children_budget t
  obtain ⟨hb,hd⟩ := Basis.buildTarget_budget t
  obtain ⟨he,hf⟩ := RowFold.loadChallenges_budget ansB t
  obtain ⟨hg,hi⟩ := Basis.replayProgram_budget t
  simp only [balancedBody,body,prepareLevel,sizeIR,cost]
  constructor <;> omega

theorem balancedRecovery_ok : RecoveryOk balancedRecovery :=
  DomainLog.recovery_ok (Index.indexed_ok balancedBody_ok)

theorem balancedDecoder_ok : DecOkBC balancedDecoder := decoder_ok balancedRecovery_ok

def balanced : Submission :=
  candidate (extractWith balancedDecoder) (extXU2C DD balancedDecoder)

theorem balanced_queries (H : ByteArray → Digest) (vk c : Digest) (p : Proof) :
    ((balanced.V vk c p).queries H).length ≤ qVlvm := queries_probe H vk c p

theorem balanced_computes : Computes balanced.ext balanced.E balanced.fuel :=
  machine_computes balancedDecoder balancedDecoder_ok

theorem balanced_size : balanced.ext.body.size ≤ progCap :=
  machine_size balancedDecoder (decoder_size balancedRecovery_ok)

theorem balanced_certificate (bound : CleanBound balancedSolve residual) :
    CertificateR XB.declared6B balanced :=
  certificate_of_indexed balancedBody balancedBody_ok bound

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Merkle
open Wire
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

-- A linear scan avoids reducing a fresh array lookup for every prefix index.
def prefixWords (n : Nat) : Nat :=
  ((Wire.schedule.toList.take n).map fun s => (s.1 - 32) / 8).sum

theorem prefixWords_eq (n : Nat) : prefixWords n = replayOffset n := by
  induction n with
  | zero => simp [prefixWords,replayOffset]
  | succ n ih =>
    rw [replayOffset_succ,← ih,prefixWords,List.take_add_one,List.map_append,List.sum_append]
    unfold prefixWords replayWords replayLength
    rw [Array.getElem?_toList]
    cases Wire.schedule[n]? <;> simp

theorem schedule_mem {p start : Nat} (lo : start ≤ p) (hi : p < 358) :
    Wire.schedule[p]?.getD (0,0,0) ∈ Wire.schedule.toList.drop start := by
  have size : Wire.schedule.size = 358 := by decide
  have h : p - start < (Wire.schedule.toList.drop start).length := by
    rw [List.length_drop,Array.length_toList,size]; omega
  have atIndex := List.getElem?_eq_getElem h
  rw [List.getElem?_drop,Nat.add_sub_of_le lo,Array.getElem?_toList] at atIndex
  rw [atIndex]
  exact List.getElem_mem h

theorem replayOffset_total : replayOffset 358 = 1775 := by
  rw [← prefixWords_eq]
  decide +kernel

theorem replayLength_aligned (p : Nat) (hp : 0 < p) (hlt : p < 358) :
    replayLength p = 32 + 8 * replayWords p := by
  have check : ∀ s ∈ Wire.schedule.toList.drop 1, s.1 = 32 + 8 * ((s.1 - 32) / 8) := by
    decide +kernel
  exact check _ (schedule_mem hp hlt)

end Lvm6.Balanced.Merkle

namespace Lvm6.Balanced.Merkle
open RecursionFast Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

private abbrev FrontState := Nat × Nat × ByteArray × Array ByteArray
private theorem found {α β : Type} {x : Option α} {y : β} {f : α → Option β} :
    (x >>= f) = some y ↔ ∃ z, x = some z ∧ f z = some y := Option.bind_eq_some_iff

private theorem message_count (xs : List Nat)
    (step : Nat → FrontState → Option (ForInStep FrontState))
    (pushed : ∀ k s u, step k s = some u →
      ∃ t : FrontState, u = .yield t ∧ ∃ q, t.2.2.2 = s.2.2.2.push q)
    (s t : FrontState) (hs : s.2.2.2[0]? = some Wire.seed)
    (h : forIn xs s step = some t) :
    t.2.2.2[0]? = some Wire.seed ∧ t.2.2.2.size = s.2.2.2.size + xs.length := by
  induction xs generalizing s with
  | nil =>
    rw [List.forIn_nil] at h
    have eq : s = t := Option.some.inj h
    subst t; exact ⟨hs,rfl⟩
  | cons k ks ih =>
    rw [List.forIn_cons,found] at h
    obtain ⟨u,hu,rest⟩ := h
    obtain ⟨v,rfl,q,hq⟩ := pushed k s u hu
    have nz : 0 ≠ s.2.2.2.size := by
      intro he
      rw [Array.getElem?_eq_none he.ge] at hs
      contradiction
    have hv : v.2.2.2[0]? = some Wire.seed := by
      rw [hq,Array.getElem?_push,ite_eq_right nz,hs]
    obtain ⟨hh,hc⟩ := ih v hv rest
    refine ⟨hh,?_⟩
    rw [hc,hq,Array.size_push,List.length_cons]; omega

theorem decoded_messages {vk c : Digest} {π : Proof} {f : Front}
    (hd : decode vk c π = some f) :
    f.msgs[0]? = some Wire.seed ∧ f.msgs.size = 358 := by
  rw [decode,Option.bind_eq_some_iff] at hd
  obtain ⟨g,hg,he⟩ := hd
  split at he
  next =>
    obtain rfl := Option.some.inj he
    rw [unpackFront] at hg
    iterate 4 (rw [found] at hg; obtain ⟨_,_,hg⟩ := hg)
    rw [found] at hg
    obtain ⟨t,loop,hg⟩ := hg
    rw [found] at hg
    obtain ⟨_,_,hg⟩ := hg
    obtain rfl := Option.some.inj hg
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
    suffices h : t.2.2.2[0]? = some Wire.seed ∧ t.2.2.2.size = 2 + (List.range' 2 356).length by
      simpa only [List.length_range'] using h
    refine message_count _ _ ?_ _ t ?_ loop
    · intro k s u h
      dsimp only at h
      rw [found] at h
      obtain ⟨r,_,h⟩ := h
      split at h <;> exact ⟨_,(Option.some.inj h).symm,_,rfl⟩
    · rfl
  next => contradiction

theorem replay_bounds {vk c : Digest} {π : Proof} {f : Front} {log : Log} {a : Answers}
    (hd : decode vk c π = some f) (hit : replay log f 358 0 .empty #[] = some a)
    (cap : ∀ e ∈ log, e.1.size ≤ queryCap) :
    f.msgs[0]? = some Wire.seed ∧ ChainCap f := by
  obtain ⟨seedEq,size⟩ := decoded_messages hd
  exact ⟨seedEq,chainCap_of_log size cap hit⟩

/-- The replay layout itself also suffices when the log only comes
with a machine-word bound on query lengths. -/
theorem layout_bounds {vk c : Digest} {π : Proof} {f : Front}
    (hd : decode vk c π = some f) (slices : ReplayLayout f) :
    f.msgs[0]? = some Wire.seed ∧ ChainCap f := by
  obtain ⟨seedEq,size⟩ := decoded_messages hd
  refine ⟨seedEq,fun p hp => ?_⟩
  by_cases he : p < 358
  · have bound := (replayOffset_mono (Nat.succ_le_of_lt he)).trans slices.total
    rw [replayOffset_succ] at bound
    rw [slices.slices p hp he]
    simp only [ByteArray.size_extract,queryCap]
    omega
  · rw [Array.getElem?_eq_none (by omega)]
    decide

theorem accepted_replay {vk c : Digest} {π : Proof} {log : Log} {check : Decision}
    (accept : (verify check vk c π).runLog log = some true)
    (cap : ∀ e ∈ log, e.1.size ≤ queryCap) :
    ∃ f a, decode vk c π = some f ∧ replay log f 358 0 .empty #[] = some a ∧
      a.size = 358 ∧ f.msgs[0]? = some Wire.seed ∧ ChainCap f := by
  rw [verify] at accept
  cases hd : decode vk c π with
  | none => simp [hd,OProg.runLog] at accept
  | some f =>
    simp only [hd] at accept
    obtain ⟨a,hit,len,_⟩ := chain_hit _ _ _ _ _ _ accept
    exact ⟨f,a,rfl,hit,len,replay_bounds hd hit cap⟩

end Lvm6.Balanced.Merkle

namespace Lvm6.Balanced.Merkle
open RecursionFast Lvm Lvm.X Wire
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

private abbrev SliceState := Nat × Nat × ByteArray × Array ByteArray

private theorem sliceBind {α β : Type} {x : Option α} {y : β} {f : α → Option β} :
    (x >>= f) = some y ↔ ∃ z, x = some z ∧ f z = some y := Option.bind_eq_some_iff

private theorem nonce_space (k : Nat) (hk : k < 358) :
    0 < (Wire.schedule[k]?.getD (0,0,0)).2.1 → 0 < replayWords k := by
  have check : ∀ s ∈ Wire.schedule.toList, 0 < s.2.1 → 0 < (s.1 - 32) / 8 := by
    decide +kernel
  exact check _ (schedule_mem (Nat.zero_le k) hk)

private structure Growth (a b : ByteArray) (n : Nat) : Prop where
  bound : b.size ≤ a.size + 8*n
  keep : ∀ i j, j ≤ a.size → b.extract i j = a.extract i j

private theorem growth_append (a b : ByteArray) (hb : b.size ≤ 8) : Growth a (a ++ b) 1 := by
  refine ⟨by rw [ByteArray.size_append]; omega,fun i j hj => ?_⟩
  rw [ByteArray.extract_append,Nat.sub_eq_zero_of_le hj,
    show b.extract (i-a.size) 0 = .empty from ByteArray.extract_eq_empty_iff.mpr (by omega),ByteArray.append_empty]

private theorem growth_word (a : ByteArray) (x : Nat) : Growth a (pushU64 a x) 1 := by
  have e : pushU64 a x = a ++ (⟨(enc64 x).toArray⟩ : ByteArray) := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [pushU64_data,ByteArray.data_append,Array.toList_append,List.toList_toArray]
  rw [e]
  exact growth_append _ _ (by simp [ByteArray.size,enc64])

private theorem Growth.next {a b c : ByteArray} {m n : Nat}
    (h : Growth a b m) (g : Growth b c n) (hb : a.size ≤ b.size) : Growth a c (m+n) := by
  refine ⟨by have := h.bound; have := g.bound; omega,fun i j hj => ?_⟩
  rw [g.keep _ _ (hj.trans hb),h.keep _ _ hj]

private theorem data_growth (xs : List Nat)
    (step : Nat → Nat × ByteArray → Option (ForInStep (Nat × ByteArray)))
    (ok : ∀ k s u, step k s = some u → ∃ t : Nat × ByteArray,
      u = .yield t ∧ Growth s.2 t.2 1 ∧ s.2.size ≤ t.2.size)
    (s t : Nat × ByteArray) (h : forIn xs s step = some t) :
    Growth s.2 t.2 xs.length ∧ s.2.size ≤ t.2.size := by
  induction xs generalizing s with
  | nil =>
    rw [List.forIn_nil] at h
    obtain rfl := Option.some.inj h
    exact ⟨⟨by simp,fun _ _ _ => rfl⟩,le_rfl⟩
  | cons k ks ih =>
    rw [List.forIn_cons,sliceBind] at h
    obtain ⟨u,hu,rest⟩ := h
    obtain ⟨v,rfl,b,le⟩ := ok k s u hu
    obtain ⟨b',le'⟩ := ih v rest
    rw [List.length_cons,Nat.add_comm]
    exact ⟨b.next b' le,le.trans le'⟩

private structure PartialSlices (k : Nat) (s : SliceState) : Prop where
  count : s.2.2.2.size = k
  bound : s.2.2.1.size ≤ 8 * replayOffset k
  slices : s.2.2.1.size = 8 * replayOffset k → ∀ p : Nat, 0 < p → p < k →
    s.2.2.2[p]?.getD .empty =
      s.2.2.1.extract (8 * replayOffset p) (8 * replayOffset p + 8 * replayWords p)

private theorem PartialSlices.next {s t : SliceState} {k : Nat}
    (h : PartialSlices k s) (g : Growth s.2.2.1 t.2.2.1 (replayWords k))
    (pushed : t.2.2.2 = s.2.2.2.push (t.2.2.1.extract s.2.2.1.size t.2.2.1.size)) :
    PartialSlices (k+1) t := by
  have hb := g.bound
  have hs := h.bound
  refine ⟨by rw [pushed,Array.size_push,h.count],by rw [replayOffset_succ]; omega,?_⟩
  intro eq p hp hpk
  rw [replayOffset_succ] at eq
  have full : s.2.2.1.size = 8 * replayOffset k := by omega
  rw [pushed,Array.getElem?_push,h.count]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hpk with lt | rfl
  · have hm := replayOffset_mono (Nat.succ_le_of_lt lt)
    rw [replayOffset_succ] at hm
    rw [ite_eq_right lt.ne,h.slices full p hp lt,g.keep _ _ (by omega)]
  · rw [ite_eq_left rfl,Option.getD_some,full,eq,Nat.mul_add]

private theorem slice_loop (k n : Nat)
    (step : Nat → SliceState → Option (ForInStep SliceState))
    (ok : ∀ i s u, i < 358 → step i s = some u →
      ∃ t : SliceState, u = .yield t ∧ Growth s.2.2.1 t.2.2.1 (replayWords i) ∧
        t.2.2.2 = s.2.2.2.push (t.2.2.1.extract s.2.2.1.size t.2.2.1.size))
    (s t : SliceState) (hs : PartialSlices k s) (hk : k+n = 358)
    (h : forIn (List.range' k n) s step = some t) : PartialSlices 358 t := by
  induction n generalizing k s with
  | zero =>
    rw [List.range'_zero,List.forIn_nil] at h
    obtain rfl := Option.some.inj h
    exact hk ▸ hs
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons,sliceBind] at h
    obtain ⟨u,hu,rest⟩ := h
    obtain ⟨v,rfl,b,p⟩ := ok k s u (by omega) hu
    exact ih (k+1) v (hs.next b p) (by omega) rest

private theorem first_slices (hdr : ByteArray) (hb : hdr.size ≤ 824) :
    PartialSlices 2 (115,0,hdr,#[Wire.seed,hdr]) := by
  have a : replayOffset 1 = 0 := by rw [replayOffset,Finset.sum_range_one]; decide
  have b : replayWords 1 = 103 := by decide
  have c : replayOffset 2 = 103 := by rw [replayOffset_succ,a,b]
  refine ⟨rfl,by rw [c]; exact hb,?_⟩
  intro full p hp hp2
  obtain rfl : p = 1 := by omega
  change hdr.size = _ at full
  rw [c] at full
  rw [a,b]
  change hdr = hdr.extract 0 (8*103)
  rw [← full,ByteArray.extract_zero_size]

/-- The decoder may append fewer than eight bytes for a short extract.
Its final size check forces every message to occupy all scheduled words. -/
theorem decoded_layout {vk c : Digest} {π : Proof} {f : Front}
    (hd : decode vk c π = some f) : ReplayLayout f := by
  refine ⟨replayOffset_total.le,replayLength_aligned,?_⟩
  rw [decode,Option.bind_eq_some_iff] at hd
  obtain ⟨g,hg,he⟩ := hd
  split at he
  next =>
    obtain rfl := Option.some.inj he
    rw [unpackFront] at hg
    iterate 4 (rw [sliceBind] at hg; obtain ⟨_,_,hg⟩ := hg)
    rw [sliceBind] at hg
    obtain ⟨t,loop,hg⟩ := hg
    rw [sliceBind] at hg
    obtain ⟨_,guardEq,hg⟩ := hg
    obtain rfl := Option.some.inj hg
    have full : t.2.2.1.size = 14200 := by
      by_contra hn
      simp [guard,hn] at guardEq
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
    suffices h : PartialSlices 358 t from h.slices (by rw [replayOffset_total,full])
    refine slice_loop 2 356 _ ?_ _ t (first_slices _ ?_) rfl loop
    · intro k s u hk h
      dsimp only at h
      rw [sliceBind] at h
      obtain ⟨r,inner,h⟩ := h
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at inner
      have ⟨g,le⟩ := data_growth _ _ (by
        intro i z y hy
        split at hy
        · refine ⟨_,(Option.some.inj hy).symm,growth_word _ _,?_⟩
          dsimp only
          rw [WitnessSending.size_eq_length (pushU64 z.2 0),pushU64_data,List.length_append,
            ← WitnessSending.size_eq_length]
          omega
        · refine ⟨_,(Option.some.inj hy).symm,growth_append _ _ (by rw [ByteArray.size_extract]; omega),?_⟩
          dsimp only
          rw [ByteArray.size_append]; omega) _ _ inner
      simp only [List.length_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one] at g
      split at h
      · rename_i hw
        refine ⟨_,(Option.some.inj h).symm,?_,rfl⟩
        have nz := nonce_space k hk hw
        have w0 : (Wire.schedule[k]?.getD (0,0,0)).2.1 ≠ 0 := Nat.ne_of_gt hw
        simp only [beq_eq_false_iff_ne.mpr w0,Bool.false_eq_true,ite_false] at g
        rw [← Nat.sub_add_cancel nz]
        exact g.next (growth_word _ _) le
      · rename_i hw
        refine ⟨_,(Option.some.inj h).symm,?_,rfl⟩
        have w0 : (Wire.schedule[k]?.getD (0,0,0)).2.1 = 0 := Nat.eq_zero_of_not_pos hw
        simp only [w0,beq_self_eq_true,ite_true,Nat.sub_zero] at g
        exact g
    · simp only [ByteArray.size_append,ByteArray.size_extract]
      have h : (pushU64 (pushU64 magic 1) 131072).size = 24 := by decide
      have h' : (⟨Array.replicate 688 0⟩ : ByteArray).size = 688 := by decide
      omega
  next => contradiction

end Lvm6.Balanced.Merkle

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X
open Lvm.Replay (bl bl_append bl_extract ba_ext size_bl)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

def layoutBytes (π : Proof) (xs : List Source) := wordsBytes (xs.map (replayValue π))

theorem layoutBytes_append (π : Proof) (xs ys : List Source) :
    layoutBytes π (xs ++ ys) = layoutBytes π xs ++ layoutBytes π ys := by
  simp [layoutBytes,wordsBytes]

theorem layoutBytes_single (π : Proof) (x : Source) :
    layoutBytes π [x] = wordBytes (replayValue π x) := by
  simp [layoutBytes,wordsBytes]

theorem layoutBytes_size (π : Proof) (xs : List Source) :
    (layoutBytes π xs).length = 8 * xs.length := by
  rw [layoutBytes,wordsBytes_length,List.length_map]

theorem bl_push_word (raw : ByteArray) (w : Word) :
    bl (pushU64 raw w.toNat) = bl raw ++ wordBytes w := by
  simp [Replay.bl,pushU64,wordBytes,enc64,List.ofFn_succ]

theorem bl_push_nonce (π : Proof) (raw : ByteArray) (bit width : Nat) (hw : width < 64) :
    bl (pushU64 raw ((Wire.le π (11939+bit/8) ((bit%8+width+7)/8) >>> (bit%8)) % (2^width))) =
      bl raw ++ layoutBytes π [.nonce bit width] := by
  rw [← nonceWord_wire π bit width hw,bl_push_word,layoutBytes_single]; rfl

theorem bl_disk (π : Proof) (k : Nat) (hlen : 12082 ≤ π.size) (hk : k < 1492) :
    bl (π.extract (3+8*k) (3+8*k+8)) = layoutBytes π [.disk k] := by
  rw [layoutBytes_single,replayValue,packBytes_getDX,bl_extract,Nat.add_sub_cancel_left]
  change ((π.data.toList.drop (3+8*k)).take 8) = _
  have hs : π.data.size = π.size := rfl
  rw [ite_eq_left (by rw [List.length_drop,Array.length_toList]; omega),List.drop_drop]
  exact (Lvm6.VTw.eN_ofLE (by rw [List.length_take,List.length_drop,Array.length_toList]; omega)).symm

theorem bl_disks (π : Proof) (k n : Nat) (hlen : 12082 ≤ π.size) (hk : k+n ≤ 1492) :
    bl (π.extract (3+8*k) (3+8*(k+n))) =
      layoutBytes π ((List.range' k n).map Source.disk) := by
  induction n with
  | zero => rw [bl_extract]; simp [layoutBytes,wordsBytes]
  | succ n ih =>
    rw [List.range'_1_concat,List.map_append,List.map_singleton,layoutBytes_append,
      ← ih (by omega),← bl_disk π (k+n) hlen (by omega)]
    simp only [bl_extract,Nat.add_sub_cancel_left]
    rw [show 3+8*(k+n) = 3+8*k+8*n by omega,
      show 3+8*(k+n.succ)-(3+8*k) = 8*n+8 by omega,Nat.add_sub_cancel_left]
    rw [List.take_add,List.drop_drop]

def parseHdr (π : Proof) : ByteArray :=
  pushU64 (pushU64 Wire.magic 1) 131072 ++ π.extract 3 99 ++
    (⟨Array.replicate 688 0⟩ : ByteArray) ++ π.extract 99 115

theorem parseHdr_bytes (π : Proof) (hlen : 12082 ≤ π.size) :
    bl (parseHdr π) = layoutBytes π layoutHeader := by
  have ha : bl (π.extract 3 99) = layoutBytes π ((List.range 12).map Source.disk) := by
    exact bl_disks π 0 12 hlen (by decide)
  have hb : bl (π.extract 99 115) = layoutBytes π [.disk 12,.disk 13] :=
    bl_disks π 12 2 hlen (by decide)
  rw [parseHdr,bl_append,bl_append,bl_append,layoutHeader,layoutBytes_append,
    layoutBytes_append,layoutBytes_append,ha,hb]
  have hc : bl (pushU64 (pushU64 Wire.magic 1) 131072) =
      layoutBytes π [.literal (toWord (Wire.le Wire.magic 0 8)),.literal 1,.literal 131072] := by
    simp only [layoutBytes,List.map_cons,List.map_nil,replayValue]
    simp only [Wire.le, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl, pure_bind, Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one]
    decide
  have hd : bl (⟨Array.replicate 688 0⟩ : ByteArray) =
      layoutBytes π (List.replicate 86 (.literal 0)) := by
    simp only [layoutBytes,List.map_replicate,replayValue]
    decide
  rw [hc,hd]

def parseData (π : Proof) (s : Nat × ByteArray) (_ : Nat) : Nat × ByteArray :=
  let j := s.2.size / 8
  if (553 ≤ j ∧ j < 557) ∨ (718 ≤ j ∧ j < 722) then (s.1,pushU64 s.2 0)
  else (s.1+8,s.2 ++ π.extract s.1 (s.1+8))

def parseDataFn (π : Proof) (_ : Nat) (s : Nat × ByteArray) :
    Option (ForInStep (Nat × ByteArray)) :=
  let j := s.2.size / 8
  if (553 ≤ j ∧ j < 557) ∨ (718 ≤ j ∧ j < 722) then pure (.yield (s.1,pushU64 s.2 0))
  else pure (.yield (s.1+8,s.2 ++ π.extract s.1 (s.1+8)))

def parseWords (π : Proof) (raw : ByteArray) (data n : Nat) :=
  (List.range' 0 n).foldl (parseData π) (data,raw)

theorem parseData_fold (π : Proof) (raw : ByteArray) (data n : Nat) :
    forIn [:n] (data,raw) (parseDataFn π) = some (parseWords π raw data n) := by
  have he : parseDataFn π = fun i s => pure (.yield (parseData π s i)) := by
    funext i s
    unfold parseDataFn parseData
    dsimp only
    split <;> rfl
  rw [he,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  rfl

theorem layoutZeros_step (j : Nat) :
    layoutZeros (j+1) = layoutZeros j +
      (if (553 ≤ j ∧ j < 557) ∨ (718 ≤ j ∧ j < 722) then 1 else 0) := by
  unfold layoutZeros
  split <;> omega

theorem layoutZeros_bounds (j n : Nat) :
    layoutZeros j ≤ layoutZeros (j+n) ∧ layoutZeros (j+n) ≤ layoutZeros j + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,layoutZeros_step]
    split <;> omega

theorem parseWords_bytes (π : Proof) (raw : ByteArray) (j k n : Nat)
    (hlen : 12082 ≤ π.size) (hs : raw.size = 8*j)
    (hv : ∀ src ∈ (List.range n).map (layoutData j k), Source.Valid src) :
    let t := parseWords π raw (3+8*k) n
    t.1 = 3+8*(k+n-(layoutZeros (j+n) - layoutZeros j)) ∧
    bl t.2 = bl raw ++ layoutBytes π ((List.range n).map (layoutData j k)) := by
  induction n with
  | zero => simp [parseWords,layoutBytes,wordsBytes]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton] at hv
    obtain ⟨hd,hb⟩ := ih (fun x hx => hv x (List.mem_append_left _ hx))
    have valid := hv (layoutData j k n) (List.mem_append_right _ List.mem_cons_self)
    let u := parseWords π raw (3+8*k) n
    have hu : u.2.size/8 = j+n := by
      rw [size_bl,show bl u.2 = _ from hb,List.length_append,layoutBytes_size,
        List.length_map,List.length_range,← size_bl,hs]
      omega
    have step : parseWords π raw (3+8*k) (n+1) = parseData π u n := by
      unfold u parseWords
      rw [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.zero_add]
    dsimp only
    rw [step]
    change (parseData π u n).1 = _ ∧ bl (parseData π u n).2 = _
    rw [List.range_succ,List.map_append,List.map_singleton,layoutBytes_append,← List.append_assoc]
    unfold parseData
    simp only [hu]
    unfold layoutData at valid
    split
    next h =>
      rw [ite_eq_left h] at valid
      rw [layoutData,ite_eq_left h]
      refine ⟨?_,?_⟩
      · change u.1 = _
        rw [show u.1 = _ from hd]
        have hbound := layoutZeros_bounds j n
        rw [← Nat.add_assoc j n 1,layoutZeros_step,ite_eq_left h]
        omega
      · change bl (pushU64 u.2 (0 : Word).toNat) = _
        rw [bl_push_word,show bl u.2 = _ from hb,layoutBytes_single]; rfl
    next h =>
      rw [ite_eq_right h] at valid
      rw [layoutData,ite_eq_right h]
      refine ⟨?_,?_⟩
      · change u.1+8 = _
        rw [show u.1 = _ from hd]
        have hbound := layoutZeros_bounds j n
        rw [← Nat.add_assoc j n 1,layoutZeros_step,ite_eq_right h]
        omega
      · change bl (u.2 ++ π.extract u.1 (u.1+8)) = _
        rw [bl_append,show bl u.2 = _ from hb,show u.1 = _ from hd,bl_disk π _ hlen valid]

abbrev ParseState := Nat × Nat × ByteArray × Array ByteArray

def parseItem (i : Nat) := Wire.schedule[i]?.getD (0,0,0)

def parseStep (π : Proof) (item : Nat × Nat × Nat) (s : ParseState) :
    Option (ForInStep ParseState) := do
  let (n,w,_) := item
  let count := (n-32)/8 - (if w == 0 then 0 else 1)
  let d ← forIn [:count] (s.1,s.2.2.1) (parseDataFn π)
  let done := fun (bits : Nat) (raw : ByteArray) =>
    pure (ForInStep.yield (d.1,bits,raw,s.2.2.2.push (raw.extract s.2.2.1.size raw.size)))
  if w > 0 then
    let nonce := (Wire.le π (11939+s.2.1/8) ((s.2.1%8+w+7)/8) >>> (s.2.1%8)) % (2^w)
    done (s.2.1+w) (pushU64 d.2 nonce)
  else done s.2.1 d.2

def parseMsgFn (π : Proof) (i : Nat) := parseStep π (parseItem i)

def parseExtra (bit w : Nat) : List Source := if w > 0 then [.nonce bit w] else []

theorem parseStep_bytes (π : Proof) (raw : ByteArray) (msgs : Array ByteArray)
    (j k bit n w q : Nat) (hlen : 12082 ≤ π.size) (hs : raw.size = 8*j)
    (count : Nat) (hc : count = (n-32)/8 - (if w == 0 then 0 else 1))
    (hv : ∀ src ∈ (List.range count).map (layoutData j k) ++ parseExtra bit w, Source.Valid src) :
    ∃ r ms, parseStep π (n,w,q) (3+8*k,bit,raw,msgs) =
        some (.yield (3+8*(k+count-(layoutZeros (j+count)-layoutZeros j)),bit+w,r,ms)) ∧
      bl r = bl raw ++ layoutBytes π ((List.range count).map (layoutData j k) ++ parseExtra bit w) := by
  obtain ⟨hd,hb⟩ := parseWords_bytes π raw j k count hlen hs
    (fun src hm => hv src (List.mem_append_left _ hm))
  unfold parseStep
  dsimp only
  rw [← hc,parseData_fold,layoutBytes_append,← List.append_assoc]
  simp only [Bind.bind,Option.bind,hd]
  by_cases hw : 0 < w
  · have valid := hv (.nonce bit w) (List.mem_append_right _ (by simp [parseExtra,hw]))
    rw [ite_eq_left hw]
    refine ⟨_,_,rfl,?_⟩
    rw [bl_push_nonce π _ bit w valid.2.1,hb,parseExtra,ite_eq_left hw]
  · have eq : w = 0 := by omega
    rw [ite_eq_right hw,eq,Nat.add_zero]
    refine ⟨_,_,rfl,?_⟩
    simpa [parseExtra,layoutBytes,wordsBytes] using hb

theorem parseLoop_bytes (π : Proof) (indices : List Nat) (raw : ByteArray) (msgs : Array ByteArray)
    (j k bit : Nat) (hlen : 12082 ≤ π.size) (hs : raw.size = 8*j)
    (hv : ∀ src ∈ layoutMessages (indices.map parseItem) j k bit, Source.Valid src)
    (t : ParseState) (run : forIn indices (3+8*k,bit,raw,msgs) (parseMsgFn π) = some t) :
    bl t.2.2.1 = bl raw ++ layoutBytes π (layoutMessages (indices.map parseItem) j k bit) := by
  induction indices generalizing raw msgs j k bit with
  | nil =>
    rw [List.forIn_nil] at run
    have eq := Option.some.inj run
    subst t
    simp [layoutMessages,layoutBytes,wordsBytes]
  | cons i rest ih =>
    obtain ⟨n,w,q,hi⟩ : ∃ n w q, parseItem i = (n,w,q) :=
      ⟨_,_,_,rfl⟩
    rw [List.map_cons,hi,layoutMessages] at hv ⊢
    let count := (n-32)/8 - (if w == 0 then 0 else 1)
    let extra := parseExtra bit w
    let chunk := (List.range count).map (layoutData j k) ++ extra
    let j' := j+count+extra.length
    let k' := k+count-(layoutZeros (j+count)-layoutZeros j)
    change ∀ src ∈ chunk ++ layoutMessages (rest.map parseItem) j' k' (bit+w), Source.Valid src at hv
    obtain ⟨r,ms,he,hb⟩ := parseStep_bytes π raw msgs j k bit n w q hlen hs count rfl
      (fun src hm => hv src (List.mem_append_left _ hm))
    rw [List.forIn_cons] at run
    have step : parseMsgFn π i (3+8*k,bit,raw,msgs) =
        some (.yield (3+8*k',bit+w,r,ms)) := by rw [parseMsgFn,hi]; exact he
    rw [step] at run
    have sz : r.size = 8*j' := by
      rw [size_bl,hb,List.length_append,← size_bl,hs,layoutBytes_size,List.length_append,
        List.length_map,List.length_range]
      unfold j' extra
      omega
    have tail := ih r ms j' k' (bit+w) sz (fun src hm => hv src (List.mem_append_right _ hm)) run
    change bl t.2.2.1 = bl raw ++ layoutBytes π (chunk ++ layoutMessages (rest.map parseItem) j' k' (bit+w))
    rw [layoutBytes_append π chunk _,tail,hb,List.append_assoc]

theorem parseItems : (List.range' 2 356).map parseItem = Wire.schedule.toList.drop 2 := by
  have hs : Wire.schedule.size = 358 := by decide
  apply List.ext_getElem
  · rw [List.length_map,List.length_range',List.length_drop,Array.length_toList,hs]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range',List.getElem_drop,Array.getElem_toList,parseItem,
      Nat.one_mul,Array.getElem?_eq_getElem (by rw [List.length_drop,Array.length_toList] at hj; omega)]
    rfl

theorem unpack_raw {vk c : Digest} {π : Proof} {f : Wire.Front}
    (h : Wire.unpackFront vk c π = some f) : f.raw = expandFront π := by
  unfold Wire.unpackFront at h
  obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
  have hlen : 12082 ≤ π.size := by
    by_contra hn
    simp [guard,hn] at hg
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,run,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp h
  have eq : (⟨t.2.2.1,t.2.2.2⟩ : Wire.Front) = f := Option.some.inj he
  subst f
  change forIn [2:358] (115,0,parseHdr π,#[Wire.seed,parseHdr π]) (parseMsgFn π) = some t at run
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  have hh := parseHdr_bytes π hlen
  have hs : (parseHdr π).size = 8*103 := by
    rw [size_bl,hh,layoutBytes_size,show layoutHeader.length = 103 by decide]
  have hv : ∀ src ∈ layoutMessages ((List.range' 2 356).map parseItem) 103 14 0, Source.Valid src := by
    rw [parseItems]
    exact fun src hm => layout_valid src (List.mem_append_right _ hm)
  have tail := parseLoop_bytes π (List.range' 2 356) (parseHdr π) #[Wire.seed,parseHdr π]
    103 14 0 hlen hs hv t run
  apply ba_ext
  change bl t.2.2.1 = layoutBytes π layout
  rw [tail,hh,parseItems,layout,layoutBytes_append]

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds Ready)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
open RowFold (wireRounds)
noncomputable section

def logged {l : Fin 3} (log : Log) (i : Fin (2^Roots.height l)) : Option Nat :=
  (DomainLog.lookup log l.val (i.val/4)).map (fun e => Wire.le (Wire.bytes e.2) (8*(i.val%4)) 8)

def loggedX {l : Fin 3} (log : Log) (i : Fin (2^Roots.height l)) : Word :=
  toWord ((logged log i).getD 0)

open scoped Classical in
def retained (l : Fin 3) (f : Wire.Front) (a : Wire.Answers) (log : Log)
    (T : Polynomial E2) (i : Fin (2^Roots.height l)) : Bool :=
  if Rows.shape l (Rows.atRow log f i) ∧ (logged log i).isSome = true then
    decide (RowFold.folded l (wireRounds f a l) (loggedX log i) (RowFold.payload log f i) =
      T.eval (algebraMap K E2 (wK (loggedX log i))))
  else false

def LogMatches (l : Fin 3) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (input : Nat → Nat → K) (P : Fin (2^rounds l) → Polynomial E2) : Prop :=
  let T := message (RowFold.terms l) (inputCoeff l π input)
  let ok := retained l f a log T
  let x := loggedX (l := l) log
  let xs := List.finRange (2^Roots.height l)
  let ys := Select.pick x ok xs (Rows.quota l)
  Rows.quota l ≤ ((xs.filter ok).toFinset.image x).card ∧
  ∃ bad : Finset (Fin ys.length), bad.card ≤ rounds l ∧
    ∀ i, i ∉ bad → ∀ r, (P r).eval (algebraMap K E2 (wK (x (ys.get i)))) =
      Samples.received log f ys r i

theorem log_matches {c : Digest} {π : Proof} {log : Log} {s : St} (l : Fin 3)
    (h : Ready c π log s) (f : Wire.Front) (a : Wire.Answers) (input : Nat → Nat → K)
    (P : Fin (2^rounds l) → Polynomial E2)
    (hc : RowFold.Challenges l (wireRounds f a l) s.M)
    (ht : RowFold.Table l (message (RowFold.terms l) (inputCoeff l π input)) s.M)
    (hm : LogMatches l π log f a input P) : Matches l f log s.M P := by
  let T := message (RowFold.terms l) (inputCoeff l π input)
  have ex : Rows.coordWord (l := l) s.M = loggedX log := by
    funext i; rw [Rows.coordWord,h.points]; rfl
  have ep : Samples.picked l (wireRounds f a l) T log f s.M = retained l f a log T := by
    funext i
    simp only [Samples.picked,Rows.matchesAt,Rows.Visible,RowFold.agrees,retained,ex]
    have e : DomainLog.point s.M l.val i.val = logged log i := h.points l i
    have same (p q : Prop) (dp : Decidable p) (dq : Decidable q) (b : Bool) (eq : p ↔ q) :
        (@ite Bool p dp b false) = (@ite Bool q dq b false) := by
      by_cases hh : p
      · rw [ite_eq_left hh, ite_eq_left (eq.mp hh)]
      · rw [ite_eq_right hh, ite_eq_right (mt eq.mpr hh)]
    classical
    apply same
    exact and_congr_right (fun _ => by rw [e])
  refine ⟨_,T,hc,ht,?_⟩
  rw [ep,ex]
  exact hm

def LogStage (l : Fin 3) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (input output : Nat → Nat → K) : Prop :=
  ∃ P, DegLE (Samples.degree l) P ∧ Message l P output ∧ LogMatches l π log f a input P

theorem prepared_stage {c : Digest} {π : Proof} {log : Log} {s : St} (l : Fin 3)
    (h : Ready c π log s) (hlen : 12082 ≤ π.size)
    (f : Wire.Front) (a : Wire.Answers) (hx : Replays replayProgram c π log a)
    (input output : Nat → Nat → K) (out : l ≠ 2 → Delivered (parentLevel l) s.M input)
    (stage : LogStage l π log f a input output) :
    let t := semXIR (crTape c π log) (prepareLevel replayProgram l) s
    Ready c π log t ∧ Stage l f log t.M output := by
  obtain ⟨ht,hc,hp⟩ := prepare_sem l h hlen f a hx input out
  obtain ⟨P,hd,hm,hl⟩ := stage
  exact ⟨ht,P,hd,hm,log_matches l ht f a input P hc hp hl⟩

theorem decoded_raw {vk c : Digest} {π : Proof} {f : Wire.Front}
    (hd : Wire.decode vk c π = some f) : expandFront π = f.raw := by
  rw [Wire.decode,Option.bind_eq_some_iff] at hd
  obtain ⟨g,hg,he⟩ := hd
  split at he
  · obtain rfl := Option.some.inj he
    exact (unpack_raw hg).symm
  · contradiction

/-- The remaining hypotheses describe log data, polynomials and the
statement relation. No intermediate extractor memory is supplied. -/
theorem recovered_from_log (vk c : Digest) (π : Proof) (log : Log)
    (accept : (Wire.verify Wire.decision vk c π).runLog log = some true)
    (hn : (log.map Prod.fst).Nodup) (clean : ¬ Merkle.Bad log)
    (f : Wire.Front) (a : Wire.Answers) (hd : Wire.decode vk c π = some f)
    (hit : Merkle.replay log f 358 0 .empty #[] = some a)
    (q : Stack) (x : Hdr) (hx : x.n.toNat = 131072) (hc : x.c' = Wire.digest π 35)
    (hh : x.h = Wire.digest π 3) (hr : Rel (Wire.probe.acc vk) c (XB.witOfB x q))
    (top mid : Nat → Nat → K)
    (h2 : LogStage 2 π log f a (fun _ _ => 0) top)
    (h1 : LogStage 1 π log f a top mid)
    (h0 : LogMatches 0 π log f a mid (stackPoly q)) :
    Wire.Recovered Wire.balancedRecovery vk c π log := by
  have slices := Merkle.decoded_layout hd
  have raw := decoded_raw hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd slices
  have len := Wire.minimum_size _ _ _ _ _ accept
  have hlen : 12082 ≤ π.size := by omega
  have replay (dom : W.InDomW c π log) := replayProgram_sem c π log f a dom len seed cap
    (Lvm6.BipBridge.notStateHit_of_notFullBad (fun h => clean (.inl h))) hit slices raw
  apply recovered_of_stages vk c π log f hd hlen hn (prepareLevel replayProgram) q x hx hc hh hr top mid
  · intro s dom ready
    exact prepared_stage 2 ready hlen f a (replay dom) _ top (fun h => False.elim (h rfl)) h2
  · intro s dom ready out
    exact prepared_stage 1 ready hlen f a (replay dom) top mid (fun _ => out) h1
  · intro s dom ready out
    obtain ⟨ht,hh',hp⟩ := prepare_sem 0 ready hlen f a (replay dom) mid (fun _ => out)
    exact ⟨ht,log_matches 0 ht f a mid _ hh' hp h0⟩

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds Ready)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
open RowFold (wireRounds)
noncomputable section

theorem finish_grid {vk c : Digest} {π : Proof} {log : Log} {front : Wire.Front}
    (hd : Wire.decode vk c π = some front) (hlen : 12082 ≤ π.size) (dom : W.InDomW c π log)
    {s : St} (h : Ready c π log s) (q : Stack)
    (stage : Stage 0 front log s.M (childMessage q)) :
    Wire.ChildrenAt (semXIR (crTape c π log) finishChildren s).M q := by
  obtain ⟨hu,out⟩ := run_stage hd hlen dom h stage
  exact install_children q (crTape c π log) (semXIR (crTape c π log) (restore 0) s) hu.inv hu.size out

/-- The base decoder installs only the two child messages. The interpolant
may have additional high coefficients that vanish on the message grid. -/
theorem recovered_of_grid_stages (vk c : Digest) (π : Proof) (log : Log) (front : Wire.Front)
    (hd : Wire.decode vk c π = some front) (hlen : 12082 ≤ π.size)
    (hn : (log.map Prod.fst).Nodup) (prep : Fin 3 → XIR)
    (q : Stack) (x : Hdr) (hx : x.n.toNat = 131072) (hc : x.c' = Wire.digest π 35)
    (hh : x.h = Wire.digest π 3) (hr : Rel (Wire.probe.acc vk) c (XB.witOfB x q))
    (top mid : Nat → Nat → K)
    (start : ∀ s, W.InDomW c π log → Ready c π log s →
      let u := semXIR (crTape c π log) (prep 2) s
      Ready c π log u ∧ Stage 2 front log u.M top)
    (next : ∀ s, W.InDomW c π log → Ready c π log s → Delivered 2 s.M top →
      let u := semXIR (crTape c π log) (prep 1) s
      Ready c π log u ∧ Stage 1 front log u.M mid)
    (last : ∀ s, W.InDomW c π log → Ready c π log s → Delivered 1 s.M mid →
      let u := semXIR (crTape c π log) (prep 0) s
      Ready c π log u ∧ Stage 0 front log u.M (childMessage q)) :
    Wire.Recovered (DomainLog.recovery (Index.indexed (body prep))) vk c π log := by
  refine ⟨q,x,hx,hc,hh,hr,?_⟩
  intro dom
  obtain ⟨r2,m2⟩ := start _ dom (RowFold.ready_prefix c π log dom hn)
  obtain ⟨s2,o2⟩ := run_stage hd hlen dom r2 m2
  obtain ⟨r1,m1⟩ := next _ dom s2 o2
  obtain ⟨s1,o1⟩ := run_stage hd hlen dom r1 m1
  obtain ⟨r0,m0⟩ := last _ dom s1 o1
  exact finish_grid hd hlen dom r0 q m0

theorem recovered_from_grid (vk c : Digest) (π : Proof) (log : Log)
    (accept : (Wire.verify Wire.decision vk c π).runLog log = some true)
    (hn : (log.map Prod.fst).Nodup) (clean : ¬ Merkle.Bad log)
    (f : Wire.Front) (a : Wire.Answers) (hd : Wire.decode vk c π = some f)
    (hit : Merkle.replay log f 358 0 .empty #[] = some a)
    (q : Stack) (x : Hdr) (hx : x.n.toNat = 131072) (hc : x.c' = Wire.digest π 35)
    (hh : x.h = Wire.digest π 3) (hr : Rel (Wire.probe.acc vk) c (XB.witOfB x q))
    (top mid : Nat → Nat → K)
    (h2 : LogStage 2 π log f a (fun _ _ => 0) top)
    (h1 : LogStage 1 π log f a top mid)
    (h0 : LogStage 0 π log f a mid (childMessage q)) :
    Wire.Recovered Wire.balancedRecovery vk c π log := by
  have slices := Merkle.decoded_layout hd
  have raw := decoded_raw hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd slices
  have len := Wire.minimum_size _ _ _ _ _ accept
  have hlen : 12082 ≤ π.size := by omega
  have replay (dom : W.InDomW c π log) := replayProgram_sem c π log f a dom len seed cap
    (Lvm6.BipBridge.notStateHit_of_notFullBad (fun h => clean (.inl h))) hit slices raw
  apply recovered_of_grid_stages vk c π log f hd hlen hn (prepareLevel replayProgram) q x hx hc hh hr top mid
  · intro s dom ready
    exact prepared_stage 2 ready hlen f a (replay dom) _ top (fun h => False.elim (h rfl)) h2
  · intro s dom ready out
    exact prepared_stage 1 ready hlen f a (replay dom) top mid (fun _ => out) h1
  · intro s dom ready out
    exact prepared_stage 0 ready hlen f a (replay dom) mid (childMessage q) (fun _ => out) h0

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable (l : Fin 3) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (input : Nat → Nat → K)

def rowTarget := message (RowFold.terms l) (inputCoeff l π input)

def accessibleRows : Finset (Position l) :=
  ((List.finRange (2^Roots.height l)).filter (retained l f a log (rowTarget l π input))).toFinset

def selectedRows : List (Position l) :=
  Select.pick (loggedX log) (retained l f a log (rowTarget l π input))
    (List.finRange (2^Roots.height l)) (Rows.quota l)

def EnoughRows : Prop :=
  Rows.quota l ≤ ((accessibleRows l π log f a input).image (loggedX log)).card

/-- Only accessible agreeing positions must expose their true coordinate.
Missing log entries can all carry the same default word. -/
theorem erased_enough (w : Position l → Word) (few : ¬ Repeats 16 w)
    (seen : ∀ i ∈ accessibleRows l π log f a input, loggedX log i = w i)
    (A : Finset (Position l)) (b : Nat)
    (lost : (A \ accessibleRows l π log f a input).card ≤ b)
    (many : Rows.quota l + 15 + b ≤ A.card) : EnoughRows l π log f a input := by
  unfold EnoughRows
  rw [image_congr seen]
  exact Select.enough_visible w _ _ _ b few A lost many

variable {l π log f a input}

theorem selected_spec (h : EnoughRows l π log f a input) :
    let ys := selectedRows l π log f a input
    (ys.map (loggedX log)).Nodup ∧ ys.length = Rows.quota l ∧
      ∀ i ∈ ys, i ∈ accessibleRows l π log f a input := by
  obtain ⟨hn,hs,hm⟩ := Select.pick_spec (loggedX (l := l) log)
    (retained l f a log (rowTarget l π input)) (List.finRange _) (Rows.quota l) h
  exact ⟨hn,hs,fun i hi => List.mem_toFinset.mpr (List.mem_filter.mpr (hm i hi))⟩

def selectedDomain (h : EnoughRows l π log f a input) :
    Fin (selectedRows l π log f a input).length ↪ E2 where
  toFun i := algebraMap K E2 (wK (loggedX log ((selectedRows l π log f a input).get i)))
  inj' := by
    intro i j he
    exact (Select.points (loggedX log) _ (selected_spec h).1).injective
      (wK_inj.mp ((algebraMap K E2).injective he))

theorem logMatches_miss {P : Fin (2^rounds l) → Polynomial E2}
    (h : EnoughRows l π log f a input) (hm : LogMatches l π log f a input P) :
    (univ \ agree (selectedDomain h) P (Samples.received log f (selectedRows l π log f a input))).card
      ≤ rounds l := by
  obtain ⟨_,bad,hb,ok⟩ := hm
  refine (card_le_card ?_).trans hb
  intro i hi
  by_contra hn
  exact (mem_sdiff.mp hi).2 ((mem_agree _ _ _ _).mpr (ok i hn))

/-- The selected word fixes every bounded-degree lane uniquely. All
lanes share the row error budget. No agreement outside the sample is used. -/
theorem logMatches_unique {P Q : Fin (2^rounds l) → Polynomial E2}
    (hp : DegLE (Samples.degree l) P) (hq : DegLE (Samples.degree l) Q)
    (mp : LogMatches l π log f a input P) (mq : LogMatches l π log f a input Q) : P = Q := by
  have h : EnoughRows l π log f a input := mp.1
  have ep := logMatches_miss h mp
  have eq := logMatches_miss h mq
  have many : Samples.degree l + 2 * rounds l <
      (univ : Finset (Fin (selectedRows l π log f a input).length)).card := by
    rw [card_univ, Fintype.card_fin, (selected_spec h).2.1, Samples.count_eq]
    exact Nat.lt_succ_self _
  obtain ⟨E,N,fit⟩ := Locate.locator_exists _ hp ep
  funext r
  exact (Locate.exact_recovery _ hp ep many fit r).symm.trans
    (Locate.exact_recovery _ hq eq many fit r)

theorem selected_fold (h : EnoughRows l π log f a input)
    (i : Fin (selectedRows l π log f a input).length) :
    let j := (selectedRows l π log f a input).get i
    RowFold.folded l (wireRounds f a l) (loggedX log j) (RowFold.payload log f j) =
      (rowTarget l π input).eval (selectedDomain h i) := by
  have ha := (selected_spec h).2.2 _ (List.get_mem _ i)
  have he := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
  unfold retained at he
  split at he
  · exact of_decide_eq_true he
  · contradiction

/-- An affine descent may be performed on any embedded domain covering
the rows that the extractor actually picked. The map into that domain
is automatically injective. No constraints are needed on erased rows. -/
theorem logMatches_of_lift (h : EnoughRows l π log f a input)
    {n : Nat} (dom : Fin n ↪ E2)
    (atSite : Fin (selectedRows l π log f a input).length → Fin n)
    (sites : ∀ i, dom (atSite i) = selectedDomain h i)
    (lanes : Fin (2^rounds l) → Fin (rounds l) → Bool)
    {base : Wd E2 n (rounds l)} {current : Wd E2 n 0}
    {B : Tup E2 (rounds l) → Prop} {C : Tup E2 0 → Prop}
    (lift : Locate.Lift dom base (Samples.degree l) B current C (rounds l))
    (good : ¬ C (fun _ => rowTarget l π input))
    (source : ∀ i r, base (lanes r) (atSite i) =
      Samples.received log f (selectedRows l π log f a input) r i)
    (fold : ∀ i v, current v (atSite i) =
      let j := (selectedRows l π log f a input).get i
      RowFold.folded l (wireRounds f a l) (loggedX log j) (RowFold.payload log f j)) :
    ∃ T : Tup E2 (rounds l), DegLE (Samples.degree l) T ∧ ¬ B T ∧
      LogMatches l π log f a input (T ∘ lanes) := by
  let U : Tup E2 0 := fun _ => rowTarget l π input
  have degree : DegLE (Samples.degree l) U := by
    intro v
    have pos : 0 < RowFold.terms l := by unfold RowFold.terms; split_ifs <;> decide
    have bound := (RowFold.terms_bound l).1
    exact Nat.le_sub_one_of_lt (message_lt pos (by omega) (inputCoeff l π input))
  let S := univ.image atSite
  have sub : S ⊆ agree dom U current := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    apply (mem_agree _ _ _ _).mpr
    intro v
    rw [sites,fold]
    exact (selected_fold h i).symm
  obtain ⟨T,ht,miss,hb⟩ := lift U S 0 degree
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  rw [zero_add] at miss
  let bad := univ.filter (fun i => atSite i ∉ agree dom T base)
  have hinj : Function.Injective atSite := by
    intro i j eq
    exact (selectedDomain h).injective (by rw [← sites,← sites,eq])
  have count : bad.card ≤ rounds l := by
    refine le_trans (card_le_card_of_injOn atSite ?_ hinj.injOn) miss
    intro i hi
    exact mem_sdiff.mpr ⟨mem_image_of_mem atSite (mem_univ i),(mem_filter.mp hi).2⟩
  suffices right : ∀ i, i ∉ bad → ∀ r, (T (lanes r)).eval (selectedDomain h i) =
      Samples.received log f (selectedRows l π log f a input) r i from
    ⟨T,ht,hb,h,bad,count,right⟩
  intro i hi r
  have ok : atSite i ∈ agree dom T base := by
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ i,hn⟩)
  have eq := (mem_agree _ _ _ _).mp ok (lanes r)
  rw [sites,source] at eq
  exact eq

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (wireRounds rounds)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {L R D : Log} {l : Fin 3} {f : Wire.Front} {a : Wire.Answers} {T : Polynomial E2}
variable {i : Fin (2^Roots.height l)}

/-- Both lookup directions use the first matching record. Appending entries
therefore preserves all successful lookups, even for a non-unique log. -/
theorem descend_prefix (hp : R <+: L) (n : Nat) (root : Digest) (p : Nat) {d : Digest}
    (h : xDescend R n root p = some d) : xDescend L n root p = some d := by
  obtain ⟨tail,rfl⟩ := hp
  induction n generalizing root with
  | zero => exact h
  | succ n ih =>
    rw [xDescend,Option.bind_eq_some_iff] at h
    obtain ⟨e,he,hnext⟩ := h
    rw [xDescend,xFindA,List.find?_append,show R.find? _ = some e from he]
    change (if e.1.size = 64 then _ else none) = _
    split at hnext
    next hs => rw [ite_eq_left hs]; exact ih _ hnext
    next => contradiction

theorem rowAt_prefix (hp : R <+: L) (n : Nat) (root : Digest) (p : Nat) {r : List UInt8}
    (h : Merkle.rowAt R n root p = some r) : Merkle.rowAt L n root p = some r := by
  rw [Merkle.rowAt,Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,hr⟩ := h
  rw [Merkle.rowAt,descend_prefix hp n root p hd,Option.bind_some]
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨tail,rfl⟩ := hp
  rw [xFindA,List.find?_append,show R.find? _ = some e from he]
  rfl

theorem atRow_prefix (hp : R <+: L) (h : Rows.shape l (Rows.atRow R f i)) :
    Rows.atRow L f i = Rows.atRow R f i := by
  unfold Rows.atRow at h ⊢
  cases he : Merkle.rowAt R (Roots.height l) (Roots.root f l) i.val with
  | none => simp [he,Rows.shape] at h; omega
  | some r => rw [rowAt_prefix hp _ _ _ he]

theorem logged_prefix (hp : D <+: L) (h : (logged D i).isSome = true) :
    logged L i = logged D i := by
  obtain ⟨tail,rfl⟩ := hp
  unfold logged DomainLog.lookup at h ⊢
  rw [List.find?_append]
  cases he : D.find? (fun e => decide (e.1 = DomainLog.request l.val (i.val/4))) with
  | none => simp [he] at h
  | some => rfl

/-- A row and its coordinate may be observed at different times. Both
must have been queried. The default word of a missing request does not count. -/
def Accessible (l : Fin 3) (f : Wire.Front) (a : Wire.Answers) (R D : Log)
    (T : Polynomial E2) (i : Fin (2^Roots.height l)) : Prop :=
  Rows.shape l (Rows.atRow R f i) ∧ (logged D i).isSome = true ∧
  RowFold.folded l (wireRounds f a l) (loggedX D i) (RowFold.payload R f i) =
    T.eval (algebraMap K E2 (wK (loggedX D i)))

theorem retained_iff : retained l f a L T i = true ↔ Accessible l f a L L T i := by
  unfold retained Accessible
  split
  next h => simp [h.1,h.2]
  next h => simp only [Bool.false_eq_true,false_iff]; tauto

theorem Accessible.persist (h : Accessible l f a R D T i) (hr : R <+: L) (hd : D <+: L) :
    retained l f a L T i = true ∧ loggedX L i = loggedX D i ∧
      RowFold.payload L f i = RowFold.payload R f i := by
  have er := atRow_prefix hr h.1
  have ed := logged_prefix hd h.2.1
  have ex : loggedX L i = loggedX D i := by rw [loggedX,loggedX,ed]
  have ep : RowFold.payload L f i = RowFold.payload R f i := by rw [RowFold.payload,RowFold.payload,er]
  refine ⟨retained_iff.mpr ?_,ex,ep⟩
  unfold Accessible
  rw [er,ed,ex,ep]
  exact h

theorem retained_prefix (hp : R <+: L) (h : retained l f a R T i = true) :
    retained l f a L T i = true ∧ loggedX L i = loggedX R i ∧
      RowFold.payload L f i = RowFold.payload R f i :=
  (retained_iff.mp h).persist hp hp

def available (l : Fin 3) (f : Wire.Front) (a : Wire.Answers) (L : Log) (T : Polynomial E2) :=
  ((List.finRange (2^Roots.height l)).filter (retained l f a L T)).toFinset.image (loggedX L)

theorem mem_available (h : retained l f a L T i = true) : loggedX L i ∈ available l f a L T :=
  Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange i,h⟩),rfl⟩

theorem available_prefix (hp : R <+: L) : available l f a R T ⊆ available l f a L T := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hr,he,_⟩ := retained_prefix hp (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
  rw [← he]
  exact mem_available hr

theorem available_count (hp : R <+: L) :
    (available l f a R T).card ≤ (available l f a L T).card :=
  Finset.card_le_card (available_prefix hp)

/-- Each position may use its own pair of prefix times. The lower bound
counts distinct words, so repeated coordinates are counted once. -/
theorem accessible_count (A : Finset (Fin (2^Roots.height l))) (x : Fin (2^Roots.height l) → Word)
    (h : ∀ i ∈ A, ∃ r d : Nat, Accessible l f a (L.take r) (L.take d) T i ∧
      loggedX (L.take d) i = x i) :
    (A.image x).card ≤ (available l f a L T).card := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r,d,hj,he⟩ := h j hj
  obtain ⟨hr,hx,_⟩ := hj.persist (List.take_prefix r L) (List.take_prefix d L)
  rw [← he,← hx]
  exact mem_available hr

/-- The repeat hypothesis is about the full domain x. Missing log entries
are never assigned zero when counting repeats. -/
theorem accessible_quota (A G : Finset (Fin (2^Roots.height l)))
    (x : Fin (2^Roots.height l) → Word) (b : Nat) (hx : ¬ Repeats 16 x)
    (miss : (A \ G).card ≤ b) (size : Rows.quota l + 15 + b ≤ A.card)
    (h : ∀ i ∈ G, ∃ r d : Nat, Accessible l f a (L.take r) (L.take d) T i ∧
      loggedX (L.take d) i = x i) :
    Rows.quota l ≤ (available l f a L T).card := by
  apply le_trans _ (accessible_count G x h)
  simpa using Select.enough_visible x (fun _ => true) G.toList (Rows.quota l) b hx A
    (by simpa using miss) size

/-- Newly visible rows may change which positions are selected. Bounding
bad coordinates among all final retained rows handles this without
assuming that the prefix selection survives. -/
theorem logMatches_of_available (π : Proof) (input : Nat → Nat → K)
    (P : Fin (2^rounds l) → Polynomial E2) (B : Finset Word)
    (hb : B.card ≤ rounds l)
    (enough : Rows.quota l ≤
      (available l f a L (message (RowFold.terms l) (inputCoeff l π input))).card)
    (correct : ∀ i, retained l f a L (message (RowFold.terms l) (inputCoeff l π input)) i = true →
      loggedX L i ∉ B → ∀ r, (P r).eval (algebraMap K E2 (wK (loggedX L i))) =
        FE2.toE2 (Wire.lane l.val (RowFold.payload L f i) r.val)) :
    LogMatches l π L f a input P := by
  let ok := retained l f a L (message (RowFold.terms l) (inputCoeff l π input))
  let x := loggedX (l := l) L
  let xs := List.finRange (2^Roots.height l)
  let ys := Select.pick x ok xs (Rows.quota l)
  obtain ⟨hd,_,hsel⟩ := Select.pick_spec x ok xs (Rows.quota l) enough
  let bad := Finset.univ.filter (fun i : Fin ys.length => x (ys.get i) ∈ B)
  refine ⟨enough,bad,?_,?_⟩
  · have inj := (Select.points x ys hd).injective
    refine le_trans (Finset.card_le_card_of_injOn (fun i => x (ys.get i)) ?_ ?_) hb
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · exact fun _ _ _ _ he => inj he
  · intro j hj
    have hgood : x (ys.get j) ∉ B := fun hmem =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem⟩)
    exact correct (ys.get j) (hsel _ (List.get_mem ys j)).2 hgood

theorem logged_iff_request :
    (logged L i).isSome = true ↔ DomainLog.request l.val (i.val/4) ∈ L.map Prod.fst := by
  unfold logged DomainLog.lookup
  cases he : L.find? (fun e => decide (e.1 = DomainLog.request l.val (i.val/4))) with
  | none =>
    have hn := List.find?_eq_none.mp he
    simp only [Option.map_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    intro hm
    obtain ⟨e,hm,eq⟩ := List.mem_map.mp hm
    simpa [eq] using hn e hm
  | some e =>
    exact iff_of_true rfl (List.mem_map.mpr
      ⟨e,List.mem_of_find?_eq_some he,by simpa using List.find?_some he⟩)

def agreementFloor (l : Fin 3) : Nat := if l = 0 then 280000 else if l = 1 then 23500 else 2080
def missingBudget (l : Fin 3) : Nat := if l = 0 then 214431 else if l = 1 then 19377 else 1797

/-- Count matching positions whose four-coordinate request is absent.
A single missing request may cost up to four positions. -/
def missingPoints (L : Log) (A : Finset (Fin (2^Roots.height l))) :=
  A.filter fun i => DomainLog.request l.val (i.val/4) ∉ L.map Prod.fst

/-- A prefix can fix the Merkle payload before the corresponding domain
request appears. Agreement is evaluated against a full domain x that
extends the actually logged coordinates on A. -/
theorem quota_of_prefix_agreement (hp : R <+: L) (A : Finset (Fin (2^Roots.height l)))
    (x : Fin (2^Roots.height l) → Word) (hx : ¬ Repeats 16 x)
    (size : agreementFloor l ≤ A.card)
    (agree : ∀ i ∈ A, Rows.shape l (Rows.atRow R f i) ∧
      RowFold.folded l (wireRounds f a l) (x i) (RowFold.payload R f i) =
        T.eval (algebraMap K E2 (wK (x i))))
    (consistent : ∀ i ∈ A, (logged L i).isSome = true → loggedX L i = x i)
    (miss : (missingPoints L A).card ≤ missingBudget l) :
    Rows.quota l ≤ (available l f a L T).card := by
  let G := A \ missingPoints L A
  have hsize : Rows.quota l + 15 + missingBudget l = agreementFloor l := by
    fin_cases l <;> decide
  refine accessible_quota A G x (missingBudget l) hx ?_ (hsize ▸ size) ?_
  · apply le_trans _ miss
    apply Finset.card_le_card
    intro j hj
    obtain ⟨ha,hg⟩ := Finset.mem_sdiff.mp hj
    exact of_not_not fun hn => hg (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
  · intro j hj
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hj
    have hl : (logged L j).isSome = true := logged_iff_request.mpr
      (of_not_not fun hm => hn (Finset.mem_filter.mpr ⟨ha,hm⟩))
    obtain ⟨hs,he⟩ := agree j ha
    have ex := consistent j ha hl
    have hret : Accessible l f a R L T j := ⟨hs,hl,by rw [ex]; exact he⟩
    refine ⟨L.length,L.length,?_⟩
    rw [List.take_length]
    exact ⟨retained_iff.mp (hret.persist hp (List.prefix_refl _)).1,ex⟩

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.LatePoint
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- Symbolic version of the verifier's affine folding of a single committed row.
The indeterminate is the domain coordinate, not a fold challenge. -/
def foldPoly : Nat → List RndF → (Nat → E2[X]) → Nat → E2[X]
  | 0, _, p => p
  | n+1, rs, p =>
    let r := rs.headD default
    let a := C r.α.toE2 + C r.β.toE2 * X
    foldPoly n rs.tail fun j => p (2*j+1) + a * p (2*j)

theorem foldPoly_degree (n : Nat) (rs : List RndF) (p : Nat → E2[X]) (k : Nat)
    (hp : ∀ i, (p i).natDegree ≤ k) (j : Nat) :
    (foldPoly n rs p j).natDegree ≤ k+n := by
  induction n generalizing rs p k with
  | zero => exact hp j
  | succ n ih =>
    rw [foldPoly,show k+n.succ = (k+1)+n by omega]
    apply ih
    intro i
    refine (natDegree_add_le _ _).trans (max_le ((hp _).trans (by omega)) ?_)
    refine natDegree_mul_le.trans ?_
    have ha := natDegree_add_le (C (rs.headD default).α.toE2) (C (rs.headD default).β.toE2 * X)
    have hb := natDegree_C_mul_le (rs.headD default).β.toE2 X
    rw [natDegree_C] at ha
    rw [natDegree_X] at hb
    have := hp (2*i)
    omega

theorem foldPoly_eval (n : Nat) (rs : List RndF) (p : Nat → E2[X]) (z : FE2)
    (v : Nat → FE2) (h : ∀ i, (p i).eval z.toE2 = (v i).toE2) (j : Nat) :
    (foldPoly n rs p j).eval z.toE2 = (foldRowF z n rs v j).toE2 := by
  induction n generalizing rs p v with
  | zero => exact h _
  | succ n ih =>
    rw [foldPoly,foldRowF]
    apply ih
    intro i
    simp only [eval_add,eval_mul,eval_C,eval_X,h,toE2_add',toE2_mul']

def rowPoly (l : Fin 3) (rs : List RndF) (row : ByteArray) : E2[X] :=
  foldPoly rs.length rs (fun i => C (Wire.lane l.val row i).toE2) 0

theorem rowPoly_degree (l : Fin 3) (rs : List RndF) (row : ByteArray) :
    (rowPoly l rs row).natDegree ≤ rs.length := by
  simpa only [rowPoly,Nat.zero_add] using foldPoly_degree rs.length rs
    (fun i => C (Wire.lane l.val row i).toE2) 0 (by simp) 0

theorem rowPoly_eval (l : Fin 3) (rs : List RndF) (row : ByteArray) (x : Word) :
    (rowPoly l rs row).eval (algebraMap K E2 (wK x)) = RowFold.folded l rs x row := by
  rw [rowPoly,RowFold.folded,foldRowFB_eq,
    show algebraMap K E2 (wK x) = (RowFold.pointF x).toE2 from (toE2_ofK' ⟨UInt64.ofBitVec x⟩).symm]
  exact foldPoly_eval _ _ _ _ _ (by simp) _

abbrev Coordinate := Fin (2^64)

def point : Coordinate ↪ E2 where
  toFun x := algebraMap K E2 (wK (BitVec.ofFin x))
  inj' := by
    intro x y he
    exact BitVec.ofFin.inj (wK_inj.mp ((algebraMap K E2).injective he))

def lanes (a : Digest) (i : Fin 4) : Coordinate := ((packBytes a.toList).getD i 0).toFin

theorem lanes_injective : Function.Injective lanes := by
  intro a b eq
  apply packBytes_digest_inj
  have ha : (packBytes a.toList).length = 4 := by simp [packBytes_length]
  have hb : (packBytes b.toList).length = 4 := by simp [packBytes_length]
  refine List.ext_getElem (ha.trans hb.symm) ?_
  intro i hi hj
  rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hj]
  exact BitVec.toFin_inj.mp (congrFun eq ⟨i,by omega⟩)

theorem answer_count (J : Finset (Fin 4)) (S : Fin 4 → Finset Coordinate) (d : Nat)
    (hs : ∀ i ∈ J, (S i).card ≤ d) (A : Finset Digest)
    (ha : ∀ a ∈ A, ∀ i ∈ J, lanes a i ∈ S i) :
    A.card ≤ d ^ J.card * (2^64)^(4-J.card) := by
  let T (i : Fin 4) : Finset Coordinate := if i ∈ J then S i else Finset.univ
  have h : A.card ≤ (Fintype.piFinset T).card := by
    refine Finset.card_le_card_of_injOn lanes ?_ lanes_injective.injOn
    intro a h
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ J
    · simpa only [T,ite_eq_left hi] using ha a h i hi
    · simp [T,hi]
  rw [Fintype.card_piFinset] at h
  refine h.trans ((Finset.prod_le_prod (g := fun i => if i ∈ J then d else 2^64) ?_).trans ?_)
  · intro i _
    by_cases hi : i ∈ J
    · simpa only [T,ite_eq_left hi] using hs i hi
    · simp [T,hi,Coordinate]
  · rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => i ∈ J)
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin] at hc ⊢
    rw [show (Finset.univ.filter fun i => i ∉ J).card = 4-J.card by omega]

/-- A fresh domain request fixes all four coordinates. Later queries cannot
change the answer used by the extractor, even for an arbitrary continuation. -/
theorem logged_lane {l : Fin 3} (pre post : Log) (g : Nat) (a : Digest)
    (fresh : DomainLog.request l.val g ∉ pre.map Prod.fst)
    (j : Fin (2^Roots.height l)) (hj : j.val/4 = g) (i : Fin 4) (hi : j.val%4 = i.val) :
    Basis.loggedX (pre ++ (DomainLog.request l.val g,a)::post) j = BitVec.ofFin (lanes a i) := by
  have none : DomainLog.lookup pre l.val g = none := by
    apply List.find?_eq_none.mpr
    intro e he heq
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true heq⟩)
  unfold DomainLog.lookup at none
  simp only [Basis.loggedX,Basis.logged,DomainLog.lookup,hj,hi,List.find?_append,none]
  simp [← DomainLog.answer_word a i i.isLt,toWord,lanes]

/-- At one fixed prefix, choose the lanes, rows, fold challenges, and
target before the new answer. The exception excludes identities, which
pass at every point. Only the continuation can depend on the answer. -/
theorem fresh_group {l : Fin 3} (pre : Log) (g : Nat)
    (fresh : DomainLog.request l.val g ∉ pre.map Prod.fst)
    (J : Finset (Fin 4)) (j : Fin 4 → Fin (2^Roots.height l))
    (index : ∀ i ∈ J, (j i).val/4 = g ∧ (j i).val%4 = i.val)
    (row : Fin 4 → ByteArray) (rs : List RndF) (T : E2[X]) (d : Nat)
    (hr : rs.length ≤ d) (ht : T.natDegree ≤ d)
    (hne : ∀ i ∈ J, rowPoly l rs (row i) ≠ T)
    (A : Finset Digest)
    (pass : ∀ a ∈ A, ∃ post : Log, ∀ i ∈ J,
      let x := Basis.loggedX (pre ++ (DomainLog.request l.val g,a)::post) (j i)
      RowFold.folded l rs x (row i) = T.eval (algebraMap K E2 (wK x))) :
    A.card ≤ d ^ J.card * (2^64)^(4-J.card) := by
  let D := fun i => rowPoly l rs (row i) - T
  let S := fun i => Finset.univ.filter fun x => (D i).eval (point x) = 0
  apply answer_count J S d _ A
  · intro a ha i hi
    obtain ⟨post,ok⟩ := pass a ha
    have e := ok i hi
    dsimp only at e
    rw [logged_lane pre post g a fresh (j i) (index i hi).1 i (index i hi).2] at e
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [show D i = _ from rfl,eval_sub]
    exact sub_eq_zero.mpr ((rowPoly_eval l rs _ _).trans e)
  · intro i hi
    have hn : D i ≠ 0 := sub_ne_zero.mpr (hne i hi)
    have hd : (D i).natDegree ≤ d := (natDegree_sub_le _ _).trans
      (max_le ((rowPoly_degree _ _ _).trans hr) ht)
    exact (card_filter_eval_eq_zero_le point hn (S i) fun x hx =>
      (Finset.mem_filter.mp hx).2).trans hd

/-- Different continuations may give different transcripts. For this
bound they must induce the same fold rounds and the same selected row
payloads as the prefix witnesses. The target is also fixed outside A. -/
theorem retained_group {l : Fin 3} (pre : Log) (g : Nat)
    (fresh : DomainLog.request l.val g ∉ pre.map Prod.fst)
    (J : Finset (Fin 4)) (j : Fin 4 → Fin (2^Roots.height l))
    (index : ∀ i ∈ J, (j i).val/4 = g ∧ (j i).val%4 = i.val)
    (row : Fin 4 → ByteArray) (rs : List RndF) (T : E2[X]) (d : Nat)
    (hr : rs.length ≤ d) (ht : T.natDegree ≤ d)
    (hne : ∀ i ∈ J, rowPoly l rs (row i) ≠ T)
    (A : Finset Digest)
    (pass : ∀ a ∈ A, ∃ (post : Log) (f : Wire.Front) (ans : Wire.Answers),
      let log := pre ++ (DomainLog.request l.val g,a)::post
      RowFold.wireRounds f ans l = rs ∧ ∀ i ∈ J,
        RowFold.payload log f (j i) = row i ∧ Basis.retained l f ans log T (j i) = true) :
    A.card ≤ d ^ J.card * (2^64)^(4-J.card) := by
  apply fresh_group pre g fresh J j index row rs T d hr ht hne A
  intro a ha
  obtain ⟨post,f,ans,hrs,all⟩ := pass a ha
  refine ⟨post,fun i hi => ?_⟩
  obtain ⟨hrow,ok⟩ := all i hi
  unfold Basis.retained at ok
  split at ok
  · rw [decide_eq_true_eq,hrs,hrow] at ok
    exact ok
  · contradiction

end
end Lvm6.Balanced.LatePoint

namespace Lvm6.Balanced.LatePoint
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- Count completions by a witness set of b distinct positions. Different
positions can have different sets of accepting values. -/
theorem completion_count {ι : Type} [Fintype ι] (S : ι → Finset Coordinate)
    (b d : Nat) (hs : ∀ i, (S i).card ≤ d) (A : Finset (ι → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card) :
    A.card ≤ (Fintype.card ι).choose b * (d^b * (2^64)^(Fintype.card ι-b)) := by
  let T (J : Finset ι) (i : ι) := if i ∈ J then S i else univ
  let B (J : Finset ι) := Fintype.piFinset (T J)
  have cover : A ⊆ (powersetCard b univ).biUnion B := by
    intro x hx
    obtain ⟨J,hJ,hb⟩ := exists_subset_card_eq (ha x hx)
    refine mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hb⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ J
    · simpa only [T,ite_eq_left hi] using (mem_filter.mp (hJ hi)).2
    · simp [T,hi]
  have bound (J : Finset ι) (hj : J ∈ powersetCard b univ) :
      (B J).card ≤ d^b * (2^64)^(Fintype.card ι-b) := by
    have hc := (mem_powersetCard.mp hj).2
    unfold B
    rw [Fintype.card_piFinset]
    refine (prod_le_prod (g := fun i => if i ∈ J then d else 2^64) ?_).trans ?_
    · intro i _
      by_cases hi : i ∈ J
      · simpa only [T,ite_eq_left hi] using hs i
      · simp [T,hi,Coordinate]
    · rw [prod_ite,prod_const,prod_const]
      have h := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ J)
      simp only [filter_mem_eq_inter,univ_inter,card_univ,hc] at h ⊢
      rw [show (univ.filter fun i => i ∉ J).card = Fintype.card ι-b by omega]
  have hu := sum_le_card_nsmul _ (fun J => (B J).card) _ bound
  rw [card_powersetCard,card_univ,smul_eq_mul] at hu
  exact (card_le_card cover).trans (card_biUnion_le.trans hu)

/-- A domain request reveals all four of its coordinates in the final log. -/
abbrev Hidden (l : Fin 3) (log : Log) :=
  {i : Fin (2^Roots.height l) // DomainLog.lookup log l.val (i.val/4) = none}

def hiddenHits (l : Fin 3) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (T : E2[X]) (x : Hidden l log → Coordinate) : Finset (Hidden l log) :=
  let rs := RowFold.wireRounds f a l
  univ.filter fun i =>
    let row := RowFold.payload log f i.val
    rowPoly l rs row ≠ T ∧
      RowFold.folded l rs (BitVec.ofFin (x i)) row = T.eval (point (x i))

def hiddenTail (l : Fin 3) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (T : E2[X]) (b : Nat) : Finset (Hidden l log → Coordinate) :=
  univ.filter fun x => b ≤ (hiddenHits l log f a T x).card

/-- Conditional counting at a fixed final log. The transcript, rows, and
target may depend on the log, but cannot depend on the hidden assignment. -/
theorem hidden_count (l : Fin 3) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (T : E2[X]) (b d : Nat) (hr : (RowFold.wireRounds f a l).length ≤ d)
    (ht : T.natDegree ≤ d) :
    let n := Fintype.card (Hidden l log)
    (hiddenTail l log f a T b).card ≤ n.choose b * (d^b * (2^64)^(n-b)) := by
  let rs := RowFold.wireRounds f a l
  let row := fun i : Hidden l log => RowFold.payload log f i.val
  let D := fun i => rowPoly l rs (row i) - T
  let S := fun i => univ.filter fun z => D i ≠ 0 ∧ (D i).eval (point z) = 0
  refine completion_count S b d ?_ _ ?_
  · intro i
    by_cases hn : D i = 0
    · simp [S,hn]
    have hd : (D i).natDegree ≤ d := (natDegree_sub_le _ _).trans
      (max_le ((rowPoly_degree _ _ _).trans hr) ht)
    exact (card_filter_eval_eq_zero_le point hn (S i) fun x hx =>
      (mem_filter.mp hx).2.2).trans hd
  · intro x hx
    refine (mem_filter.mp hx).2.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hne,he⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mpr hne,?_⟩⟩
    rw [show D i = _ from rfl,eval_sub]
    exact sub_eq_zero.mpr ((rowPoly_eval l rs _ _).trans he)

/-- The probability of b or more accidental agreements is at most
2^(-24b) in every Balanced level. Twelve hits cost at most 2^(-288). -/
theorem hidden_tail (l : Fin 3) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (T : E2[X]) (b : Nat) (ht : T.natDegree < RowFold.terms l) :
    (hiddenTail l log f a T b).card * (Nat.factorial b * 2^(23*b)) ≤
      Fintype.card (Hidden l log → Coordinate) := by
  let n := Fintype.card (Hidden l log)
  have hn : n ≤ 2^24 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fin]
    fin_cases l <;> decide
  have hr : (RowFold.wireRounds f a l).length ≤ 2^17 := by
    rw [RowFold.wireRounds_length]
    fin_cases l <;> decide
  have hd : T.natDegree ≤ 2^17 := by have := (RowFold.terms_bound l).1; omega
  have h := hidden_count l log f a T b (2^17) hr hd
  rw [Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  change n.choose b * ((2^17)^b * (2^64)^(n-b)) * (Nat.factorial b * 2^(23*b)) ≤ (2^64)^n
  by_cases hb : b ≤ n
  · have hcf : n.choose b * Nat.factorial b ≤ n ^ b := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n b
    have hc := hcf.trans (Nat.pow_le_pow_left hn b)
    have hmul : n.choose b * ((2^17)^b * (2^64)^(n-b)) * (Nat.factorial b * 2^(23*b)) =
        (n.choose b * Nat.factorial b) * ((2^17)^b * (2^64)^(n-b) * 2^(23*b)) := by ring
    rw [hmul]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul,zero_mul]
    exact Nat.zero_le _

/-- The target used in LogMatches, with the input coefficients fixed
independently of the completion of the final log. -/
theorem hidden_message (l : Fin 3) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (π : Proof) (input : Nat → Nat → K) (b : Nat) :
    let T := Basis.message (RowFold.terms l) (Basis.inputCoeff l π input)
    (hiddenTail l log f a T b).card * (Nat.factorial b * 2^(23*b)) ≤
      Fintype.card (Hidden l log → Coordinate) := by
  apply hidden_tail
  exact Basis.message_lt (by fin_cases l <;> decide) (by fin_cases l <;> decide) _

end
end Lvm6.Balanced.LatePoint

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {l : Fin 3} {π : Proof} {log : Log} {f : Wire.Front} {a : Wire.Answers}
    {x y u v : Nat → Nat → K}

/-- The normalized grid determines exactly the part of a message that
is passed down to the next level. -/
theorem Message.unique {P : Fin (2^rounds l) → Polynomial E2}
    (hu : Message l P u) (hv : Message l P v) :
    ∀ k < Samples.width l, ∀ j < dim l, u k j = v k j := by
  intro k hk j hj
  exact (hu k hk j hj).symm.trans (hv k hk j hj)

theorem logMatches_congr_target {P : Fin (2^rounds l) → Polynomial E2}
    (e : rowTarget l π x = rowTarget l π y) :
    LogMatches l π log f a x P ↔ LogMatches l π log f a y P := by
  unfold rowTarget at e
  unfold LogMatches
  rw [e]

theorem LogStage.output_unique (hx : LogStage l π log f a x u)
    (hy : LogStage l π log f a y v) (e : rowTarget l π x = rowTarget l π y) :
    ∀ k < Samples.width l, ∀ j < dim l, u k j = v k j := by
  obtain ⟨P,hp,hu,mp⟩ := hx
  obtain ⟨Q,hq,hv,mq⟩ := hy
  have eq := logMatches_unique hp hq ((logMatches_congr_target e).mp mp) mq
  subst Q
  exact hu.unique hv

theorem child_target_unique (hx : LogStage (parentLevel l) π log f a x u)
    (hy : LogStage (parentLevel l) π log f a y v)
    (e : rowTarget (parentLevel l) π x = rowTarget (parentLevel l) π y) :
    rowTarget l π u = rowTarget l π v := by
  have same := hx.output_unique hy e
  have width : Samples.width (parentLevel l) = 32 := by unfold parentLevel; split <;> decide
  have bound := (input_layout l).2.2
  unfold rowTarget
  apply congrArg (message (RowFold.terms l))
  funext j
  unfold inputCoeff
  split
  · rw [same _ (by omega) _ (by omega), same _ (by omega) _ (by omega)]
  · rfl

def UpperStages (l : Fin 3) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (input : Nat → Nat → K) : Prop :=
  if l = 2 then input = fun _ _ => 0
  else if l = 1 then LogStage 2 π log f a (fun _ _ => 0) input
  else ∃ top, LogStage 2 π log f a (fun _ _ => 0) top ∧ LogStage 1 π log f a top input

theorem UpperStages.unique (hu : UpperStages l π log f a u) (hv : UpperStages l π log f a v) :
    rowTarget l π u = rowTarget l π v := by
  fin_cases l
  · change ∃ top, LogStage 2 π log f a (fun _ _ => 0) top ∧ LogStage 1 π log f a top u at hu
    change ∃ top, LogStage 2 π log f a (fun _ _ => 0) top ∧ LogStage 1 π log f a top v at hv
    obtain ⟨x,hx,hu⟩ := hu
    obtain ⟨y,hy,hv⟩ := hv
    exact child_target_unique (l := 0) hu hv (child_target_unique (l := 1) hx hy rfl)
  · exact child_target_unique (l := 1) (x := fun _ _ => 0) (y := fun _ _ => 0) hu hv rfl
  · have eq : u = v := Eq.trans (show u = fun _ _ => 0 from hu)
      (show v = fun _ _ => 0 from hv).symm
    rw [eq]

/-- A fixed target for each final transcript, also defined when an upper
stage failed. Only successful upper stages constrain its value. -/
def fixedTarget (l : Fin 3) (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers) :
    Polynomial E2 :=
  rowTarget l π (Classical.epsilon (UpperStages l π log f a))

theorem fixedTarget_eq (h : UpperStages l π log f a u) :
    fixedTarget l π log f a = rowTarget l π u :=
  UpperStages.unique (Classical.epsilon_spec (Exists.intro _ h)) h

theorem fixedTarget_two (π : Proof) (log : Log) (f : Wire.Front) (a : Wire.Answers) :
    fixedTarget 2 π log f a = rowTarget 2 π (fun _ _ => 0) :=
  fixedTarget_eq (by exact rfl)

theorem fixedTarget_one (h : LogStage 2 π log f a (fun _ _ => 0) u) :
    fixedTarget 1 π log f a = rowTarget 1 π u :=
  fixedTarget_eq h

theorem fixedTarget_zero (h : LogStage 2 π log f a (fun _ _ => 0) u)
    (g : LogStage 1 π log f a u v) : fixedTarget 0 π log f a = rowTarget 0 π v :=
  fixedTarget_eq (show UpperStages 0 π log f a v from Exists.intro u ⟨h,g⟩)

theorem fixedTarget_degree (l : Fin 3) (π : Proof) (log : Log) (f : Wire.Front)
    (a : Wire.Answers) : (fixedTarget l π log f a).natDegree ≤ Samples.degree l := by
  have pos : 0 < RowFold.terms l := by unfold RowFold.terms; split_ifs <;> decide
  have bound := (RowFold.terms_bound l).1
  unfold fixedTarget rowTarget
  exact Nat.le_sub_one_of_lt (message_lt pos (by omega) _)

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial
open Lvm6.Subfield32.Whir
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

theorem message_lower (n j : Nat) (a : Nat → E2) (hb : n ≤ 2^64)
    (hj : j < n) (ha : a j ≠ 0) : j ≤ (message n a).natDegree := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : a n = 0
    · have h : j < n := by
        have : j ≠ n := fun e => ha (e.symm ▸ hz)
        omega
      rw [message,Finset.sum_range_succ,hz,map_zero,zero_mul,add_zero]
      exact ih (by omega) h
    · by_cases hn : n = 0
      · omega
      have deg : (C (a n) * (novel n).map (algebraMap K E2)).natDegree = n := by
        rw [natDegree_C_mul hz,natDegree_map,natDegree_novel (by omega)]
      have lt := message_lt (show 0 < n by omega) (by omega) a
      rw [message,Finset.sum_range_succ,natDegree_add_eq_right_of_natDegree_lt
        (by rw [deg]; exact lt),deg]
      omega

private theorem high_word (p : Proof) (hlen : 12082 ≤ p.size) (k : Nat) (hk : k < 1492) :
    (packBytes (p.data.toList.drop 3)).getD k 0 = toWord (Wire.le p (3+8*k) 8) := by
  have he : p.data.size = p.size := rfl
  rw [packBytes_getDX,ite_eq_left (by rw [List.length_drop,Array.length_toList]; omega),
    List.drop_drop,DomainLog.le8 _ _ (by omega)]

theorem high_pair (p : Proof) (hlen : 12082 ≤ p.size) (k m : Nat) (hk : k+2*m ≤ 1492)
    (h : Wire.highBlock p k m = true) : ∃ j < m, tapePair p (k+2*j) ≠ 0 := by
  obtain ⟨j,hj,hb⟩ := List.any_eq_true.mp h
  have jm := List.mem_range.mp hj
  refine ⟨j,jm,?_⟩
  intro eq
  have re := congrArg QuadraticAlgebra.re eq
  have im := congrArg QuadraticAlgebra.im eq
  have r := wK_inj.mp (show wK ((packBytes (p.data.toList.drop 3)).getD (k+2*j) 0) = wK 0 from re)
  have i := wK_inj.mp (show wK ((packBytes (p.data.toList.drop 3)).getD (k+2*j+1) 0) = wK 0 from im)
  rw [high_word p hlen _ (by omega)] at r i
  rw [show 3+8*(k+2*j+1) = 3+8*(k+2*j)+8 by omega] at i
  simp [r,i] at hb

def highStart (l : Fin 3) : Nat := if l = 2 then 256 else lowCount l

theorem high_degree (l : Fin 3) (p : Proof) (hlen : 12082 ≤ p.size)
    (guard : Wire.highGuard p = true) (u : Nat → Nat → K) :
    RowFold.rounds l < (rowTarget l p u).natDegree := by
  let k := tapeStart l + 2*(highStart l - lowCount l)
  have hk : k + 2*RowFold.rounds l ≤ 1492 := by fin_cases l <;> decide
  have hb : Wire.highBlock p k (RowFold.rounds l) = true := by
    obtain ⟨⟨a,b⟩,c⟩ := (Bool.and_eq_true_iff.mp guard).imp_left Bool.and_eq_true_iff.mp
    fin_cases l
    · exact a
    · exact b
    · exact c
  obtain ⟨j,hj,hn⟩ := high_pair p hlen k _ hk hb
  have shape : lowCount l ≤ highStart l ∧ RowFold.rounds l < highStart l ∧
      highStart l + RowFold.rounds l = RowFold.terms l ∧ RowFold.terms l ≤ 2^64 := by
    fin_cases l <;> decide
  apply lt_of_lt_of_le (show RowFold.rounds l < highStart l+j by omega)
  apply message_lower _ _ _ shape.2.2.2 (by omega)
  rw [inputCoeff,ite_eq_right (by omega),show tapeStart l + 2*(highStart l+j-lowCount l) =
    k+2*j by unfold k; omega]
  exact hn

theorem row_ne_target (l : Fin 3) (p : Proof) (hlen : 12082 ≤ p.size)
    (guard : Wire.highGuard p = true) (L : Log) (f : Wire.Front) (a : Wire.Answers) (row : ByteArray) :
    LatePoint.rowPoly l (RowFold.wireRounds f a l) row ≠ fixedTarget l p L f a := by
  intro he
  have hb := LatePoint.rowPoly_degree l (RowFold.wireRounds f a l) row
  rw [he,RowFold.wireRounds_length] at hb
  exact (high_degree l p hlen guard _).not_ge hb

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Lvm6.Balanced.Basis
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped NNReal NNRat
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def LogEvidence (vk c : Digest) (p : Proof) (L : Log) (f : Front) (a : Answers) : Prop :=
  ∃ (q : Stack) (x : Hdr), x.n.toNat = 131072 ∧ x.c' = digest p 35 ∧ x.h = digest p 3 ∧
    Rel (probe.acc vk) c (XB.witOfB x q) ∧ ∃ top mid : Nat → Nat → K,
    LogStage 2 p L f a (fun _ _ => 0) top ∧ LogStage 1 p L f a top mid ∧
    LogStage 0 p L f a mid (childMessage q)

def LogFailure (vk c : Digest) (p : Proof) (L : Log) : Prop :=
  ¬ Merkle.Bad L ∧ isS p = true ∧
  ((tag p = true ∧ 12082 ≤ p.size ∧ p.size ≤ 50674 ∧ digest p 67 = vk ∧ highGuard p = true ∧
    (verify decision vk c p).runLog L = some true ∧
    ∃ f a, decode vk c p = some f ∧ Merkle.replay L f 358 0 .empty #[] = some a ∧
      a.size = 358 ∧ ¬ LogEvidence vk c p L f a) ∨
   (tag p = false ∧ p.size = pz6F ∧ (Cert.VSc6 vk c p).runLog L = some true ∧
    ¬ ∃ w, FallbackE balancedRecovery c p L = some w ∧ Rel (probe.acc vk) c w))

theorem log_failure {vk c : Digest} {p : Proof} {L : Log}
    (hn : (L.map Prod.fst).Nodup) (clean : ¬ Merkle.Bad L) (fail : Failure balancedRecovery vk c p L) :
    LogFailure vk c p L := by
  refine ⟨clean,fail.1,Or.imp_left ?_ fail.2⟩
  rintro ⟨tagged,lo,hi,key,hg,ok,bad⟩
  refine ⟨tagged,lo,hi,key,hg,ok,?_⟩
  have acc := ok
  rw [verify] at acc
  cases hd : decode vk c p with
  | none => simp [hd,OProg.runLog] at acc
  | some f =>
    simp only [hd] at acc
    obtain ⟨a,hit,len,_⟩ := Merkle.chain_hit _ _ _ _ _ _ acc
    refine ⟨f,a,rfl,hit,len,?_⟩
    rintro ⟨q,x,hx,hc',hh,hr,top,mid,h2,h1,h0⟩
    exact bad (recovered_from_grid vk c p L ok hn clean f a hd hit
      q x hx hc' hh hr top mid h2 h1 h0)

def LogBound : Prop :=
  ∀ (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat),
    (∀ H, (A.queries H).length ≤ Q) → Q + probe.qV ≤ logCap →
    prob (fun x L => LogFailure vk x.1 x.2 L)
      (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
        (Q + probe.qV) * residual

theorem certificate_of_log (bound : LogBound) : CertificateR XB.declared6B balanced := by
  apply balanced_certificate
  intro vk A Q ha hq
  rw [DomainLog.restrict_logs _ _ [] (by simp)]
  refine le_trans (prob_mono ?_ _ _) (bound vk A Q ha hq)
  exact fun _ _ h => log_failure h.1 h.2.1 h.2.2

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.LatePoint
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Polynomial Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- Missing digest queries at a level, indexed by the group encoded in
the last eight bytes of the request. -/
abbrev HiddenGroup (l : Fin 3) (log : Log) :=
  {g : Fin (2^Roots.height l / 4) // DomainLog.lookup log l.val g.val = none}

theorem domain_groups (l : Fin 3) : 4 * (2^Roots.height l / 4) = 2^Roots.height l := by
  fin_cases l <;> decide

def hiddenKey {l : Fin 3} {log : Log} (g : HiddenGroup l log) : ByteArray :=
  DomainLog.request l.val g.val.val

theorem hiddenKey_missing {l : Fin 3} {log : Log} (g : HiddenGroup l log) :
    hiddenKey g ∉ log.map Prod.fst := by
  intro h
  obtain ⟨e,he,hq⟩ := List.mem_map.mp h
  exact List.find?_eq_none.mp g.property e he (decide_eq_true hq)

theorem hiddenKey_injective {l : Fin 3} {log : Log} :
    Function.Injective (hiddenKey (l := l) (log := log)) := by
  intro g h e
  have eq := congrArg (fun q : ByteArray => (packBytes q.data.toList).getD 1 0) e
  unfold hiddenKey at eq
  rw [(DomainLog.request_words _ _).2,(DomainLog.request_words _ _).2] at eq
  have bound : 2^Roots.height l / 4 ≤ 2^64 := by fin_cases l <;> decide
  have he := congrArg BitVec.toNat eq
  rw [toNat_toWord (lt_of_lt_of_le g.val.isLt bound),
    toNat_toWord (lt_of_lt_of_le h.val.isLt bound)] at he
  exact Subtype.ext (Fin.ext he)

def hiddenSplit (l : Fin 3) (log : Log) :
    Hidden l log ≃ HiddenGroup l log × Fin 4 where
  toFun i := (⟨⟨i.val.val/4,by have := domain_groups l; omega⟩,i.property⟩,
    ⟨i.val.val%4,by omega⟩)
  invFun x := ⟨⟨4*x.1.val.val+x.2.val,by have := domain_groups l; omega⟩,by
    dsimp only
    rw [show (4*x.1.val.val+x.2.val)/4 = x.1.val.val by omega]
    exact x.1.property⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; dsimp only; omega
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext; apply Fin.ext; dsimp only; omega
    · apply Fin.ext; dsimp only; omega

theorem hidden_card (l : Fin 3) (log : Log) :
    Fintype.card (Hidden l log) = Fintype.card (HiddenGroup l log) * 4 := by
  rw [Fintype.card_congr (hiddenSplit l log),Fintype.card_prod,Fintype.card_fin]

private theorem lane_card : Fintype.card Digest = Fintype.card (Fin 4 → Coordinate) := by
  calc
    _ = 2^256 := fintype_card_digest
    _ = (2^64)^4 := by rw [← pow_mul]
    _ = Fintype.card Coordinate ^ Fintype.card (Fin 4) :=
      congrArg₂ (fun x y : Nat => x^y) (Fintype.card_fin (2^64)).symm (Fintype.card_fin 4).symm
    _ = _ := Fintype.card_fun.symm

def digestLanes : Digest ≃ (Fin 4 → Coordinate) :=
  Equiv.ofBijective lanes ((Fintype.bijective_iff_injective_and_card lanes).mpr
    ⟨lanes_injective,lane_card⟩)

/-- The actual little-endian decoder, applied to all missing digests,
is a bijection onto the assignments counted in hidden_count. -/
def digestCompletion (l : Fin 3) (log : Log) :
    (HiddenGroup l log → Digest) ≃ (Hidden l log → Coordinate) :=
  ((Equiv.refl (HiddenGroup l log)).arrowCongr digestLanes).trans
    ((Equiv.curry _ _ _).symm.trans ((hiddenSplit l log).symm.arrowCongr (Equiv.refl _)))

theorem digestCompletion_apply {l : Fin 3} {log : Log}
    (a : HiddenGroup l log → Digest) (i : Hidden l log) :
    (digestCompletion l log a i).val =
      Wire.le (Wire.bytes (a (hiddenSplit l log i).1)) (8*(i.val.val%4)) 8 :=
  DomainLog.answer_word _ _ (by omega)

theorem digestCompletion_count (l : Fin 3) (log : Log) (S : Finset (Hidden l log → Coordinate)) :
    (univ.filter fun a => digestCompletion l log a ∈ S).card = S.card := by
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr ((digestCompletion l log).subtypeEquiv
    (q := fun x => x ∈ S) (fun _ => Iff.rfl))).trans (Fintype.card_coe S)

theorem hidden_digest_tail (l : Fin 3) (log : Log) (f : Wire.Front) (a : Wire.Answers)
    (T : E2[X]) (b : Nat) (ht : T.natDegree < RowFold.terms l) :
    (univ.filter fun y => digestCompletion l log y ∈ hiddenTail l log f a T b).card * (Nat.factorial b * 2^(23*b)) ≤
      Fintype.card (HiddenGroup l log → Digest) := by
  rw [digestCompletion_count,Fintype.card_congr (digestCompletion l log)]
  exact hidden_tail l log f a T b ht

end
end Lvm6.Balanced.LatePoint

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open Samples (Position)
open RowFold (wireRounds)
open LatePoint (Hidden Coordinate hiddenHits hiddenTail)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def hiddenCompletion (l : Fin 3) (L : Log) (x : Position l → Word) :
    Hidden l L → Coordinate := fun i => (x i.val).toFin

variable {l : Fin 3} {π : Proof} {L R : Log} {f : Wire.Front} {a : Wire.Answers}
  {input : Nat → Nat → K}

/-- The fixed transcript determines both the folded target and the row at
each position. Every missing match is a nonidentity polynomial hit on a
hidden coordinate of the final log. -/
theorem missingPoints_hits (hu : UpperStages l π L f a input) (hlen : 12082 ≤ π.size)
    (guard : Wire.highGuard π = true) (hp : R <+: L)
    (A : Finset (Position l)) (x : Position l → Word)
    (agree : ∀ i ∈ A, Rows.shape l (Rows.atRow R f i) ∧
      RowFold.folded l (wireRounds f a l) (x i) (RowFold.payload R f i) =
        (rowTarget l π input).eval (algebraMap K E2 (wK (x i)))) :
    missingPoints L A ⊆
      (hiddenHits l L f a (fixedTarget l π L f a) (hiddenCompletion l L x)).image Subtype.val := by
  intro i hi
  obtain ⟨ha,hm⟩ := mem_filter.mp hi
  have none : DomainLog.lookup L l.val (i.val/4) = none := by
    apply List.find?_eq_none.mpr
    intro e he
    have ne : e.1 ≠ DomainLog.request l.val (i.val/4) := fun eq => hm (List.mem_map.mpr ⟨e,he,eq⟩)
    simp [ne]
  obtain ⟨hs,hf⟩ := agree i ha
  have ep : RowFold.payload L f i = RowFold.payload R f i := by
    rw [RowFold.payload,RowFold.payload,atRow_prefix hp hs]
  refine mem_image.mpr ⟨⟨i,none⟩,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
  · exact row_ne_target l π hlen guard L f a _
  · change RowFold.folded l (wireRounds f a l) (x i) (RowFold.payload L f i) =
      (fixedTarget l π L f a).eval (algebraMap K E2 (wK (x i)))
    rw [ep,fixedTarget_eq hu]
    exact hf

theorem missingPoints_lt (hu : UpperStages l π L f a input) (hlen : 12082 ≤ π.size)
    (guard : Wire.highGuard π = true) (hp : R <+: L)
    (A : Finset (Position l)) (x : Position l → Word)
    (agree : ∀ i ∈ A, Rows.shape l (Rows.atRow R f i) ∧
      RowFold.folded l (wireRounds f a l) (x i) (RowFold.payload R f i) =
        (rowTarget l π input).eval (algebraMap K E2 (wK (x i))))
    {b : Nat} (tail : hiddenCompletion l L x ∉ hiddenTail l L f a (fixedTarget l π L f a) b) :
    (missingPoints L A).card < b := by
  have le := (card_le_card (missingPoints_hits hu hlen guard hp A x agree)).trans card_image_le
  exact lt_of_le_of_lt le (lt_of_not_ge fun h => tail (mem_filter.mpr ⟨mem_univ _,h⟩))

/-- At most eleven hidden matches and fifteen repeated positions can be
lost. The consistency assumption is needed only for queried matches. -/
theorem enoughRows_of_hidden (hu : UpperStages l π L f a input) (hlen : 12082 ≤ π.size)
    (guard : Wire.highGuard π = true) (hp : R <+: L)
    (A : Finset (Position l)) (x : Position l → Word) (hx : ¬ Repeats 16 x)
    (size : Rows.quota l + 26 ≤ A.card)
    (agree : ∀ i ∈ A, Rows.shape l (Rows.atRow R f i) ∧
      RowFold.folded l (wireRounds f a l) (x i) (RowFold.payload R f i) =
        (rowTarget l π input).eval (algebraMap K E2 (wK (x i))))
    (consistent : ∀ i ∈ A, (logged L i).isSome = true → loggedX L i = x i)
    (tail : hiddenCompletion l L x ∉ hiddenTail l L f a (fixedTarget l π L f a) 12) :
    EnoughRows l π L f a input := by
  have miss := missingPoints_lt hu hlen guard hp A x agree tail
  let G := A \ missingPoints L A
  change Rows.quota l ≤ (available l f a L (rowTarget l π input)).card
  refine accessible_quota A G x 11 hx ?_ (by omega) ?_
  · refine le_trans (card_le_card ?_) (show (missingPoints L A).card ≤ 11 by omega)
    intro i hi
    obtain ⟨ha,hg⟩ := mem_sdiff.mp hi
    exact of_not_not fun hn => hg (mem_sdiff.mpr ⟨ha,hn⟩)
  · intro i hi
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hi
    have hl : (logged L i).isSome = true := logged_iff_request.mpr
      (of_not_not fun hm => hn (mem_filter.mpr ⟨ha,hm⟩))
    obtain ⟨hs,he⟩ := agree i ha
    have ex := consistent i ha hl
    have hh : Accessible l f a R L (rowTarget l π input) i := ⟨hs,hl,by rw [ex]; exact he⟩
    refine ⟨L.length,L.length,?_⟩
    rw [List.take_length]
    exact ⟨retained_iff.mp (hh.persist hp (List.prefix_refl _)).1,ex⟩

theorem enoughRows_of_floor (hu : UpperStages l π L f a input) (hlen : 12082 ≤ π.size)
    (guard : Wire.highGuard π = true) (hp : R <+: L)
    (A : Finset (Position l)) (x : Position l → Word) (hx : ¬ Repeats 16 x)
    (size : agreementFloor l ≤ A.card)
    (agree : ∀ i ∈ A, Rows.shape l (Rows.atRow R f i) ∧
      RowFold.folded l (wireRounds f a l) (x i) (RowFold.payload R f i) =
        (rowTarget l π input).eval (algebraMap K E2 (wK (x i))))
    (consistent : ∀ i ∈ A, (logged L i).isSome = true → loggedX L i = x i)
    (tail : hiddenCompletion l L x ∉ hiddenTail l L f a (fixedTarget l π L f a) 12) :
    EnoughRows l π L f a input :=
  enoughRows_of_hidden hu hlen guard hp A x hx
    (le_trans (show Rows.quota l + 26 ≤ agreementFloor l by fin_cases l <;> decide) size)
    agree consistent tail

end
end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Deferred
open RecursionFast Lvm.FS RecursionFast.PaperTheorem Finset LatePoint
open scoped NNReal NNRat Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section

/-- Only the analysis samples anything after termination. The extractor
runs on L alone, including any domain responses obtained by the verifier. -/
def payoff {α : Type} (b : α → Log → ℝ≥0) : OProg α → Log → ℝ≥0
  | .ret x, L => b x L
  | .query q k, L => match L.find? fun e => e.1 = q with
    | some e => payoff b (k e.2) L
    | none => (2 ^ 256)⁻¹ * ∑ a : Digest, payoff b (k a) (L ++ [(q,a)])

theorem terminal_bound {α : Type} (B : α → Log → Prop) (b : α → Log → ℝ≥0)
    (δ : ℝ≥0) (h : ∀ x L, B x L → 1 ≤ b x L + δ) :
    ∀ (p : OProg α) (L : Log), prob B p L ≤ payoff b p L + δ
  | .ret x,L => by
    rw [prob,payoff]
    split
    · exact h x L ‹_›
    · exact bot_le
  | .query q k,L => by
    rw [prob,payoff]
    split
    · rename_i e he
      rw [he]
      exact terminal_bound B b δ h (k e.2) L
    · rename_i he
      rw [he]
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
        (fun a _ => terminal_bound B b δ h (k a) (L ++ [(q,a)]))) bot_le) ?_
      rw [sum_add_distrib,mul_add,avg_const]

abbrev Block (l : Fin 3) (L : Log) := Hidden l L → Coordinate
abbrev Completion (L : Log) := Block 0 L × Block 1 L × Block 2 L

def tailSet (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers) (l : Fin 3) :=
  hiddenTail l L f a (Basis.fixedTarget l p L f a) 12

def tails (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers) : Finset (Completion L) :=
  (tailSet p L f a 0 ×ˢ (univ ×ˢ univ)) ∪
  (univ ×ˢ (tailSet p L f a 1 ×ˢ univ)) ∪
  (univ ×ˢ (univ ×ˢ tailSet p L f a 2))

theorem tails_card (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers) :
    (tails p L f a).card * 2^288 ≤ 3 * Fintype.card (Completion L) := by
  have one (l : Fin 3) : (tailSet p L f a l).card * 2^288 ≤ Fintype.card (Block l L) := by
    have hf : (2:Nat)^288 ≤ Nat.factorial 12 * 2^(23*12) := by
      rw [show (288 : Nat) = 12 + 23*12 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (by decide : 2^12 ≤ Nat.factorial 12)
    exact (Nat.mul_le_mul_left _ hf).trans (hidden_message l L f a p _ 12)
  unfold tails
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L) * Fintype.card (Block 2 L)) (one 0)
  have o := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 2 L)) (one 1)
  have t := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 1 L)) (one 2)
  convert Nat.add_le_add (Nat.add_le_add z o) t using 1 <;> ring

def density {ι : Type} [Fintype ι] (s : Finset ι) : ℝ≥0 :=
  (s.card : ℝ≥0) / Fintype.card ι

def slack : ℝ≥0 := 3 / 2^288

theorem cover (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers)
    (bad : Finset (Completion L)) (h : ∀ x, x ∉ tails p L f a → x ∈ bad) :
    1 ≤ density bad + slack := by
  have sub : (univ : Finset (Completion L)) ⊆ bad ∪ tails p L f a :=
    fun x _ => mem_union.mpr (or_iff_not_imp_right.mpr (h x))
  have hs := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at hs
  have ht := tails_card p L f a
  have hp : (0 : ℝ≥0) < Fintype.card (Completion L) := by exact_mod_cast Fintype.card_pos
  unfold density slack
  rw [div_add_div _ _ hp.ne' (by positivity),le_div_iff₀ (by positivity),one_mul]
  have hsum := Nat.mul_le_mul_right (2^288) hs
  rw [Nat.add_mul] at hsum
  have total := hsum.trans (Nat.add_le_add (le_refl _) ht)
  rw [Nat.mul_comm 3] at total
  exact_mod_cast total

end
end Lvm6.Balanced.Deferred

namespace Lvm6.Balanced.Deferred
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial Finset
open Lvm6.Balanced.Basis
open RowFold (rounds wireRounds)
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped NNReal NNRat Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section

/-- Only prefix-authenticated rows count. Coordinates can be revealed at
any time through the end of verification, or supplied by the completion. -/
def Coverage (l : Fin 3) (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers)
    (u : Nat → Nat → K) (z : Block l L) : Prop :=
  ∃ (R : Log) (A : Finset (Samples.Position l)) (x : Samples.Position l → Word),
    R <+: L ∧ ¬ Repeats 16 x ∧ Rows.quota l + 26 ≤ A.card ∧
    (∀ i ∈ A, Rows.shape l (Rows.atRow R f i) ∧
      RowFold.folded l (wireRounds f a l) (x i) (RowFold.payload R f i) =
        (rowTarget l p u).eval (algebraMap K E2 (wK (x i)))) ∧
    (∀ i ∈ A, (logged L i).isSome = true → loggedX L i = x i) ∧ hiddenCompletion l L x = z

def ErasedRows (l : Fin 3) (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers)
    (u : Nat → Nat → K) (z : Block l L) (P : Fin (2^rounds l) → E2[X]) : Prop :=
  Coverage l p L f a u z ∧
  let ys := selectedRows l p L f a u
  ∃ bad : Finset (Fin ys.length), bad.card ≤ rounds l ∧
    ∀ i, i ∉ bad → ∀ r, (P r).eval (algebraMap K E2 (wK (loggedX L (ys.get i)))) =
      Samples.received L f ys r i

theorem matches_of_erased {l : Fin 3} {p : Proof} {L : Log} {f : Wire.Front} {a : Wire.Answers}
    {u : Nat → Nat → K} {z : Block l L} {P : Fin (2^rounds l) → E2[X]}
    (hlen : 12082 ≤ p.size) (guard : Wire.highGuard p = true)
    (hu : UpperStages l p L f a u) (ok : z ∉ tailSet p L f a l)
    (h : ErasedRows l p L f a u z P) : LogMatches l p L f a u P := by
  obtain ⟨⟨R,A,x,hp,hx,n,hit,seen,rfl⟩,miss⟩ := h
  have enough := enoughRows_of_hidden hu hlen guard hp A x hx n hit seen ok
  exact ⟨enough,miss⟩

def Stage (l : Fin 3) (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers)
    (u v : Nat → Nat → K) (z : Block l L) : Prop :=
  ∃ P, DegLE (Samples.degree l) P ∧ Message l P v ∧ ErasedRows l p L f a u z P

def Evidence (vk c : Digest) (p : Proof) (L : Log) (f : Wire.Front) (a : Wire.Answers)
    (z : Completion L) : Prop :=
  ∃ (q : Stack) (x : Hdr), x.n.toNat = 131072 ∧ x.c' = Wire.digest p 35 ∧ x.h = Wire.digest p 3 ∧
    Rel (Wire.probe.acc vk) c (XB.witOfB x q) ∧ ∃ top mid : Nat → Nat → K,
    Stage 2 p L f a (fun _ _ => 0) top z.2.2 ∧ Stage 1 p L f a top mid z.2.1 ∧
    Stage 0 p L f a mid (childMessage q) z.1

theorem evidence_to_log {vk c : Digest} {p : Proof} {L : Log} {f : Wire.Front} {a : Wire.Answers}
    {z : Completion L} (hlen : 12082 ≤ p.size) (guard : Wire.highGuard p = true)
    (ok : z ∉ tails p L f a) (h : Evidence vk c p L f a z) : Wire.LogEvidence vk c p L f a := by
  obtain ⟨q,x,hx,hc,hh,hr,top,mid,⟨P,d,m,b⟩,⟨Q,e,n,t⟩,⟨R,dR,mR,u⟩⟩ := h
  simp only [tails,mem_union,mem_product,mem_univ,true_and,and_true,not_or] at ok
  have h2 : LogStage 2 p L f a (fun _ _ => 0) top :=
    ⟨P,d,m,matches_of_erased hlen guard rfl ok.2 b⟩
  have h1 : LogStage 1 p L f a top mid :=
    ⟨Q,e,n,matches_of_erased hlen guard h2 ok.1.2 t⟩
  exact ⟨q,x,hx,hc,hh,hr,top,mid,h2,h1,
    ⟨R,dR,mR,matches_of_erased hlen guard (show UpperStages 0 p L f a mid from Exists.intro top ⟨h2,h1⟩) ok.1.1 u⟩⟩

open Lvm6.Balanced.Wire

def Failure (vk c : Digest) (p : Proof) (L : Log) (z : Completion L) : Prop :=
  ¬ Merkle.Bad L ∧ isS p = true ∧
  ((tag p = true ∧ 12082 ≤ p.size ∧ p.size ≤ 50674 ∧ digest p 67 = vk ∧ highGuard p = true ∧
    (verify decision vk c p).runLog L = some true ∧
    ∃ f a, decode vk c p = some f ∧ Merkle.replay L f 358 0 .empty #[] = some a ∧
      a.size = 358 ∧ ¬ Evidence vk c p L f a z) ∨
   (tag p = false ∧ p.size = pz6F ∧ (Cert.VSc6 vk c p).runLog L = some true ∧
    ¬ ∃ w, FallbackE balancedRecovery c p L = some w ∧ Rel (probe.acc vk) c w))

def loss (vk : Digest) (y : Digest × Proof) (L : Log) : ℝ≥0 :=
  density (univ.filter (Failure vk y.1 y.2 L))

theorem leaf_bound (vk : Digest) (y : Digest × Proof) (L : Log)
    (h : LogFailure vk y.1 y.2 L) : 1 ≤ loss vk y L + slack := by
  obtain ⟨clean,hs,hb⟩ := h
  rcases hb with ⟨tagged,lo,hi,key,hg,ok,f,a,hd,hr,len,missing⟩ | fallback
  · unfold loss
    refine cover y.2 L f a (univ.filter (Failure vk y.1 y.2 L)) ?_
    intro z hz
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨clean,hs,Or.inl ⟨tagged,lo,hi,key,hg,ok,f,a,hd,hr,len,
      fun he => missing (evidence_to_log lo hg hz he)⟩⟩
  · have he : univ.filter (Failure vk y.1 y.2 L) = univ :=
      filter_true_of_mem fun z _ => ⟨clean,hs,Or.inr fallback⟩
    unfold loss density
    rw [he,card_univ,div_self (by exact_mod_cast Fintype.card_ne_zero)]
    exact le_add_of_nonneg_right bot_le

def rate : ℝ≥0 := 2022 / 2^139

def ErasedBound : Prop :=
  ∀ (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat),
    (∀ H, (A.queries H).length ≤ Q) → Q + probe.qV ≤ logCap →
    payoff (loss vk) (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
      (Q + probe.qV) * rate

theorem budget (Q : Nat) : ((Q : ℝ≥0) + probe.qV) * rate + slack ≤
    ((Q : ℝ≥0) + probe.qV) * Wire.residual := by
  have hp : (1 : ℝ≥0) ≤ probe.qV := by
    exact_mod_cast (show 1 ≤ probe.qV by decide)
  have ht : (1 : ℝ≥0) ≤ (Q : ℝ≥0) + probe.qV := hp.trans (by rw [add_comm]; exact le_add_of_nonneg_right bot_le)
  have hu : rate + slack ≤ Wire.residual := by
    unfold rate slack Wire.residual
    rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (show 0 ≤ (Q : ℝ≥0) + probe.qV from bot_le))
  rw [mul_add]
  exact add_le_add (le_refl _) (by simpa using mul_le_mul_of_nonneg_right ht (show 0 ≤ slack from bot_le))

theorem certificate_of_erased (bound : ErasedBound) : CertificateR XB.declared6B balanced := by
  apply certificate_of_log
  intro vk A Q ha hq
  exact (terminal_bound _ (loss vk) slack (leaf_bound vk) _ _).trans
    ((add_le_add (bound vk A Q ha hq) (le_refl _)).trans (budget Q))

end
end Lvm6.Balanced.Deferred

namespace Lvm6.Balanced.OpeningDraw
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000
noncomputable section

def low (d : Digest) := Wire.le (Wire.bytes d) 0 16
def grind (d : Digest) := Wire.le (Wire.bytes d) 16 8
def tailWord (d : Digest) := Wire.le (Wire.bytes d) 24 8

private def step (b : ByteArray) (k x j : Nat) :=
  x + ((b[k+j]?.getD 0).toNat <<< (8*j))

private theorem le_fold (b : ByteArray) (k n : Nat) :
    Wire.le b k n = (List.range' 0 [:n].size).foldl (step b k) 0 := by
  simp only [Wire.le,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind]
  rfl

private theorem scale_fold (b : ByteArray) (xs : List Nat) (x y : Nat) :
    (xs.map (8+·)).foldl (step b 0) (x + 2^64*y) =
      x + 2^64 * xs.foldl (step b 8) y := by
  induction xs generalizing y with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.map_cons,List.foldl_cons]
    have eq : step b 0 (x + 2^64*y) (8+j) = x + 2^64 * step b 8 y j := by
      simp only [step,Nat.zero_add,Nat.shiftLeft_eq,Nat.mul_add,pow_add]
      ring
    rw [eq,ih]

theorem split_low (d : Digest) : low d =
    Wire.le (Wire.bytes d) 0 8 + 2^64 * Wire.le (Wire.bytes d) 8 8 := by
  have eq : List.range' 0 [:16].size =
      List.range' 0 [:8].size ++ (List.range' 0 [:8].size).map (8+·) := by decide
  rw [low,le_fold,le_fold,le_fold,eq,List.foldl_append]
  simpa only [Nat.mul_zero,Nat.add_zero] using
    scale_fold (Wire.bytes d) (List.range' 0 [:8].size)
      ((List.range' 0 [:8].size).foldl (step (Wire.bytes d) 0) 0) 0

theorem lane_eq (d : Digest) (i : Fin 4) :
    (LatePoint.lanes d i).val = Wire.le (Wire.bytes d) (8*i.val) 8 :=
  DomainLog.answer_word d i i.isLt

theorem low_lanes (d : Digest) : low d =
    (LatePoint.lanes d 0).val + 2^64 * (LatePoint.lanes d 1).val := by
  rw [lane_eq,lane_eq]; exact split_low d

theorem low_bound (d : Digest) : low d < 2^128 := by
  have a := (LatePoint.lanes d 0).isLt
  have b := (LatePoint.lanes d 1).isLt
  rw [low_lanes]
  omega

theorem digest_inj {a b : Digest} (h : low a = low b) (g : grind a = grind b)
    (t : tailWord a = tailWord b) : a = b := by
  have a0 := (LatePoint.lanes a 0).isLt
  have b0 := (LatePoint.lanes b 0).isLt
  rw [low_lanes,low_lanes] at h
  apply LatePoint.lanes_injective
  funext i
  apply Fin.ext
  fin_cases i
  · exact show (LatePoint.lanes a 0).val = (LatePoint.lanes b 0).val by omega
  · exact show (LatePoint.lanes a 1).val = (LatePoint.lanes b 1).val by omega
  · rw [lane_eq,lane_eq]; exact g
  · rw [lane_eq,lane_eq]; exact t

def digit (h x i : Nat) := (x >>> (h*i)) % (2^h)

theorem digit_inj (h r x y : Nat) (top : x / 2^(h*r) = y / 2^(h*r))
    (eq : ∀ i < r, digit h x i = digit h y i) : x = y := by
  induction r with
  | zero => simpa using top
  | succ r ih =>
    rw [Nat.mul_succ,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at top
    have e := eq r (Nat.lt_succ_self _)
    rw [digit,digit,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at e
    apply ih _ (fun i hi => eq i (by omega))
    exact (Nat.mod_add_div _ (2^h)).symm.trans
      (by rw [e,top,Nat.mod_add_div])

def allowed (h r T : Nat) (S : Finset Nat) : Finset Digest :=
  univ.filter fun d => grind d < T ∧ ∀ i < r, digit h (low d) i ∈ S

theorem allowed_card (h r T : Nat) (S : Finset Nat) (fit : h*r ≤ 128) :
    (allowed h r T S).card ≤ S.card^r * (2^(128-h*r) * (T * 2^64)) := by
  let A := allowed h r T S
  have top (d : Digest) : low d / 2^(h*r) < 2^(128-h*r) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel fit]
    exact low_bound d
  have tail (d : Digest) : tailWord d < 2^64 := by
    exact show Wire.le (Wire.bytes d) (8*(3 : Fin 4).val) 8 < 2^64 by
      rw [← lane_eq]; exact (LatePoint.lanes d 3).isLt
  let enc : A → (Fin r → ↥S) × Fin (2^(128-h*r)) × Fin T × Fin (2^64) :=
    fun d => ((fun i => ⟨digit h (low d) i,(mem_filter.mp d.property).2.2 i i.isLt⟩),
      ⟨_,top d⟩,⟨grind d,(mem_filter.mp d.property).2.1⟩,⟨_,tail d⟩)
  have he : Function.Injective enc := by
    intro x y heq
    apply Subtype.ext
    apply digest_inj
    · apply digit_inj h r
      · exact congrArg (fun z => z.2.1.val) heq
      · intro i hi
        exact congrArg (fun z => (z.1 ⟨i,hi⟩).val) heq
    · exact congrArg (fun z => z.2.2.1.val) heq
    · exact congrArg (fun z => z.2.2.2.val) heq
  simpa only [A,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective enc he

def start (l : Fin 3) : Nat := if l = 0 then 282 else if l = 1 then 335 else 356
def draws (l : Fin 3) : Nat := if l = 0 then 18 else if l = 1 then 13 else 10
def blocks (l : Fin 3) : Nat := if l = 0 then 5 else if l = 1 then 3 else 2
def threshold (l : Fin 3) : Nat := (Wire.schedule[start l]?.getD (0,0,0)).2.2
def used (l : Fin 3) (i : Fin (blocks l)) : Nat := min 5 (draws l - 5*i.val)
def limit (l : Fin 3) (i : Fin (blocks l)) : Nat := if i.val = 0 then threshold l else 2^64

theorem frozen (l : Fin 3) :
    128 / Roots.height l = 5 ∧ Roots.height l ≤ 24 ∧ 0 < blocks l ∧
    0 < threshold l ∧ (∑ i, used l i) = draws l := by
  fin_cases l <;> decide +kernel

theorem limits_product (l : Fin 3) :
    (∏ i, limit l i) * 2^64 = threshold l * (2^64)^blocks l := by
  fin_cases l <;> decide +kernel

theorem single_bound (l : Fin 3) (i : Fin (blocks l)) (S : Finset Nat) :
    (allowed (Roots.height l) (used l i) (limit l i) S).card * (2^Roots.height l)^used l i ≤
      S.card^used l i * (2^192 * limit l i) := by
  have fit : Roots.height l * used l i ≤ 128 :=
    (Nat.mul_le_mul (frozen l).2.1 (min_le_left 5 _)).trans (by decide)
  refine (Nat.mul_le_mul_right _ (allowed_card _ _ _ S fit)).trans_eq ?_
  rw [← pow_mul]
  have e : 2^(128-Roots.height l * used l i) * 2^(Roots.height l * used l i) = (2:Nat)^128 := by
    rw [← pow_add,Nat.sub_add_cancel fit]
  rw [show (2:Nat)^192 = 2^128 * 2^64 by decide, ← e]
  ac_rfl

abbrev Answers (l : Fin 3) := Fin (blocks l) → Digest

def drawsOK (l : Fin 3) (S : Finset Nat) : Finset (Answers l) :=
  Fintype.piFinset fun i => allowed (Roots.height l) (used l i) (limit l i) S

theorem drawsOK_bound (l : Fin 3) (S : Finset Nat) :
    (drawsOK l S).card * (2^Roots.height l)^draws l * 2^64 ≤
      S.card^draws l * (threshold l * (2^256)^blocks l) := by
  have hp := prod_le_prod (s := (univ : Finset (Fin (blocks l))))
    (fun i _ => single_bound l i S)
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hp
  simp only [Finset.prod_pow_eq_pow_sum,
    (frozen l).2.2.2.2] at hp
  rw [drawsOK,Fintype.card_piFinset]
  refine (Nat.mul_le_mul_right _ hp).trans_eq ?_
  rw [show (2:Nat)^256 = 2^192 * 2^64 by decide,mul_pow]
  calc
    _ = S.card^draws l * ((2^192)^blocks l * ((∏ i, limit l i) * 2^64)) := by rw [mul_assoc,mul_assoc]
    _ = _ := by rw [limits_product,mul_left_comm (((2:Nat)^192) ^ blocks l)]

theorem positions_ok {l : Fin 3} {S : Finset Nat} (x : Answers l) (a : Wire.Answers)
    (read : ∀ i, a[start l + i.val]?.getD default = x i)
    (pass : grind (x ⟨0,(frozen l).2.2.1⟩) < threshold l)
    (inside : ∀ j ∈ Wire.positions a (start l) (Roots.height l) (draws l), j ∈ S) :
    x ∈ drawsOK l S := by
  apply Fintype.mem_piFinset.mpr
  intro i
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · unfold limit
    split
    · rename_i h
      rw [show i = ⟨0,(frozen l).2.2.1⟩ from Fin.ext h]
      exact pass
    · exact show Wire.le (Wire.bytes (x i)) (8*(2 : Fin 4).val) 8 < 2^64 by
        rw [← lane_eq]; exact (LatePoint.lanes (x i) 2).isLt
  · intro j hj
    unfold used at hj
    apply inside
    refine List.mem_map.mpr ⟨5*i.val+j,List.mem_range.mpr (by omega),?_⟩
    dsimp only
    rw [(frozen l).1,show (5*i.val+j)/5 = i.val by omega,
      show (5*i.val+j)%5 = j by omega,read i]
    rfl

/-- Count independent uniform digest strings. The transcript outside the
draw segment may depend arbitrarily on the answers. The acceptable set
is fixed across the strings, and repeated sampled indices are allowed. -/
theorem opening_count (l : Fin 3) (S : Finset Nat) (A : Finset (Answers l))
    (ok : ∀ x ∈ A, ∃ a : Wire.Answers,
      (∀ i, a[start l + i.val]?.getD default = x i) ∧
      grind (x ⟨0,(frozen l).2.2.1⟩) < threshold l ∧
      ∀ j ∈ Wire.positions a (start l) (Roots.height l) (draws l), j ∈ S) :
    A.card * (2^Roots.height l)^draws l * 2^64 ≤
      S.card^draws l * (threshold l * (2^256)^blocks l) := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card ?_)))
    (drawsOK_bound l S)
  intro x hx
  obtain ⟨a,read,pass,inside⟩ := ok x hx
  exact positions_ok x a read pass inside

open scoped NNReal in
theorem opening_probability (l : Fin 3) (S : Finset Nat) (A : Finset (Answers l))
    (ok : ∀ x ∈ A, ∃ a : Wire.Answers,
      (∀ i, a[start l + i.val]?.getD default = x i) ∧
      grind (x ⟨0,(frozen l).2.2.1⟩) < threshold l ∧
      ∀ j ∈ Wire.positions a (start l) (Roots.height l) (draws l), j ∈ S) :
    (A.card : ℝ≥0) / Fintype.card (Answers l) ≤
      (threshold l / (2:ℝ≥0)^64) * (S.card / (2:ℝ≥0)^Roots.height l)^draws l := by
  rw [Fintype.card_fun,Fintype.card_fin,fintype_card_digest,div_pow,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((2:ℝ≥0)^64),
    ← mul_assoc,mul_comm (threshold l : ℝ≥0),mul_assoc ((S.card : ℝ≥0)^draws l)]
  exact_mod_cast opening_count l S A ok

end
end Lvm6.Balanced.OpeningDraw

namespace Lvm6.Balanced.OpeningDraw
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

def ceilingRows (l : Fin 3) : Nat := Basis.agreementFloor l + RowFold.rounds l + 14

def glue (l : Fin 3) : Nat := if l = 0 then 66 else if l = 1 then 48 else 0

/-- Arithmetic only. The glue term is a reserved allowance, whose
probabilistic justification remains a separate obligation. -/
theorem frozen_budget (l : Fin 3) :
    threshold l * ((ceilingRows l)^draws l * 2^128 + glue l * (2^Roots.height l)^draws l) * 2^139 ≤
      2022 * (2^64 * ((2^Roots.height l)^draws l * 2^128)) := by
  fin_cases l <;> decide +kernel

theorem opening_budget (l : Fin 3) (S : Finset Nat) (A : Finset (Answers l))
    (small : S.card ≤ ceilingRows l)
    (ok : ∀ x ∈ A, ∃ a : Wire.Answers,
      (∀ i, a[start l + i.val]?.getD default = x i) ∧
      grind (x ⟨0,(frozen l).2.2.1⟩) < threshold l ∧
      ∀ j ∈ Wire.positions a (start l) (Roots.height l) (draws l), j ∈ S) :
    (A.card : ℝ≥0) / Fintype.card (Answers l) +
      (threshold l / (2:ℝ≥0)^64) * (glue l / (2:ℝ≥0)^128) ≤ 2022 / 2^139 := by
  refine le_trans (add_le_add (opening_probability l S A ok) (le_refl _)) ?_
  rw [← mul_add,div_pow,div_add_div _ _ (by positivity) (by positivity),
    div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := frozen_budget l
  have sm := Nat.pow_le_pow_left small (draws l)
  have hc := (Nat.mul_le_mul_right (2^139) (Nat.mul_le_mul_left (threshold l)
    (Nat.add_le_add (Nat.mul_le_mul_right (2^128) sm) (le_refl _)))).trans h
  rw [mul_comm (((2:ℝ≥0)^Roots.height l) ^ draws l) (glue l : ℝ≥0)]
  exact_mod_cast hc

end Lvm6.Balanced.OpeningDraw

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

abbrev Draw (n : Nat) := Fin n → Digest

def sectionAt {n : Nat} (A : Finset (Draw (n+1))) (d : Digest) : Finset (Draw n) :=
  univ.filter fun y => Fin.cons (α := fun _ => Digest) d y ∈ A

theorem section_sum {n : Nat} (A : Finset (Draw (n+1))) :
    ∑ d, (sectionAt A d).card = A.card := by
  let e : (Digest × Draw n) ≃ Draw (n+1) := Fin.consEquiv (fun _ => Digest)
  let f := fun x : Draw (n+1) => if x ∈ A then 1 else 0
  have eq := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at eq
  simpa only [e,f,sectionAt,← sum_filter,sum_const,smul_eq_mul,mul_one,
    filter_mem_eq_inter,univ_inter,Fin.consEquiv,Equiv.coe_fn_mk] using eq

theorem section_density {n : Nat} (A : Finset (Draw (n+1))) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d, Deferred.density (sectionAt A d) = Deferred.density A := by
  simp only [Deferred.density,← Finset.sum_div,← Nat.cast_sum,section_sum,
    Fintype.card_fun,Fintype.card_fin,fintype_card_digest,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ _ n,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

def Recorded (L : Log) (q : ByteArray) : {n : Nat} → Draw n → Prop
  | 0, _ => True
  | _+1, x => (q,x 0) ∈ L ∧ Recorded L (Wire.bytes (x 0)) (Fin.tail x)

def Seen {n : Nat} (q : ByteArray) (A : Finset (Draw n)) (L : Log) : Prop :=
  ¬ FullBad L ∧ ∃ x ∈ A, Recorded L q x

def Fresh (q : ByteArray) (L : Log) := ¬ FullBad L → q ∉ L.map Prod.fst

theorem fresh_next (L : Log) (q : ByteArray) (d : Digest) :
    Fresh (Wire.bytes d) (L ++ [(q,d)]) := by
  intro clean
  apply find_none_fresh
  apply find?_state_none (Lvm6.BipBridge.notStateHit_of_notFullBad clean)
  change stateIn (Wire.bytes d) = some d
  rw [stateIn,ite_eq_left (by rw [show (Wire.bytes d).size = 32 from d.size_toArray]; decide)]
  apply congrArg some
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn,List.getD_eq_getElem _ _ (by simp [Wire.bytes]; omega)]
  rfl

theorem seen_next {n : Nat} {L R : Log} {q : ByteArray} {d : Digest} {A : Finset (Draw (n+1))}
    (hp : L ++ [(q,d)] <+: R) (h : Seen q A R) : Seen (Wire.bytes d) (sectionAt A d) R := by
  obtain ⟨clean,x,hx,recx⟩ := h
  rw [Recorded] at recx
  have hu : (R.map Prod.fst).Nodup := of_not_not fun hn => clean (.inl hn)
  have he : x 0 = d := congrArg Prod.snd
    (List.inj_on_of_nodup_map hu recx.1 (hp.subset (List.mem_append_right _ (List.mem_singleton_self _))) rfl)
  refine ⟨clean,Fin.tail x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [← he,Fin.cons_self_tail]; exact hx
  · rw [← he]; exact recx.2

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

theorem prefix_mono {α : Type} {L : Log} {B C : α → Log → Prop}
    (h : ∀ x R, L <+: R → B x R → C x R) (p : OProg α) :
    prob B p L ≤ prob C p L :=
  prob_mono_of_inv (fun R => L <+: R)
    (fun R _ _ hp _ => hp.trans (List.prefix_append R _)) h p (List.prefix_refl _)

theorem fresh_other {L : Log} {q t : ByteArray} {d : Digest} (h : Fresh q L)
    (ne : t ≠ q) : Fresh q (L ++ [(t,d)]) := by
  intro clean
  simp only [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
  exact not_or.mpr ⟨h (not_fullBad_of_append clean),Ne.symm ne⟩

/-- An adaptive continuation may interleave arbitrary other queries,
stop early, or read cached responses. A successful clean continuation
must still obtain the entire specified sequence. -/
theorem watched {α : Type} : ∀ (p : OProg α) (L : Log) (q : ByteArray)
    {n : Nat} (A : Finset (Draw n)), Fresh q L →
    prob (fun _ R => Seen q A R) p L ≤ Deferred.density A
  | .ret _,L,q,n,A,h => by
    rw [prob]
    split
    next hs =>
      obtain ⟨clean,x,hx,recx⟩ := hs
      cases n with
      | zero =>
        have hc : Fintype.card (Draw 0) = 1 := by rw [Fintype.card_fun,Fintype.card_fin,pow_zero]
        rw [Deferred.density,hc,Nat.cast_one,div_one]
        exact_mod_cast (show 1 ≤ A.card from card_pos.mpr ⟨x,hx⟩)
      | succ k =>
        rw [Recorded] at recx
        exact False.elim (h clean (List.mem_map.mpr ⟨_,recx.1,rfl⟩))
    next => exact bot_le
  | .query t k,L,q,n,A,h => by
    rw [prob]
    split
    next e _ => exact watched (k e.2) L q A h
    next hf =>
      by_cases he : t = q
      · subst t
        cases n with
        | zero =>
          rw [← avg_const (Deferred.density A)]
          apply mul_le_mul_of_nonneg_left _ bot_le
          apply sum_le_sum
          intro d _
          refine le_trans (prob_mono ?_ (k d) _) (watched (k d) _ (Wire.bytes d) A (fresh_next L q d))
          rintro _ R ⟨clean,x,hx,_⟩
          exact ⟨clean,x,hx,by rw [Recorded]; trivial⟩
        | succ m =>
          rw [← section_density A]
          apply mul_le_mul_of_nonneg_left _ bot_le
          apply sum_le_sum
          intro d _
          refine le_trans (prefix_mono ?_ (k d)) (watched (k d) _ (Wire.bytes d)
            (sectionAt A d) (fresh_next L q d))
          intro _ R hp hs
          exact seen_next hp hs
      · exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
          (fun a _ => watched (k a) (L ++ [(t,a)]) q A (fresh_other h he))) bot_le)
          (avg_const _).le

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS RecursionFast.PaperTheorem Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- All choices can depend on the complete prior history and the current
request. The answer to that request is unavailable at selection time. -/
structure Attempt where
  count : Nat
  accept : Finset (Draw count)

abbrev Plan := Log → ByteArray → Attempt

def Hit (P : Plan) (start : Nat) (R : Log) : Prop :=
  ∃ i : Nat, start ≤ i ∧ ∃ hi : i < R.length,
    Seen R[i].1 (P (R.take i) R[i].1).accept R

theorem hit_split {P : Plan} {L R : Log} {q : ByteArray} {d : Digest}
    (hp : L ++ [(q,d)] <+: R) (h : Hit P L.length R) :
    Seen q (P L q).accept R ∨ Hit P (L.length+1) R := by
  obtain ⟨i,hi,lt,s⟩ := h
  rcases Nat.eq_or_lt_of_le hi with eq|gt
  · subst i
    obtain ⟨t,rfl⟩ := hp
    have e : (L ++ [(q,d)] ++ t)[L.length] = (q,d) := by
      rw [List.getElem_append_left (by simp),List.getElem_concat_length rfl]
    have et : (L ++ [(q,d)] ++ t).take L.length = L := by
      rw [List.append_assoc,List.take_left]
    rw [e,et] at s
    exact Or.inl s
  · exact Or.inr ⟨i,gt,lt,s⟩

theorem retry_bound {α : Type} (P : Plan) (rate : ℝ≥0)
    (budget : ∀ L q, Deferred.density (P L q).accept ≤ rate) :
    ∀ (p : OProg α) (N : Nat) (L : Log),
    (∀ H, Consistent H L → (p.queries H).length ≤ N) →
    prob (fun _ R => Hit P L.length R) p L ≤ N * rate
  | .ret _,_,L,_ => by
    have no : ¬ Hit P L.length L := by rintro ⟨i,hi,lt,_⟩; omega
    simp [prob,no]
  | .query _ _,0,_,h => (bound_zero h).elim
  | .query q k,N+1,L,h => by
    cases he : L.find? (fun e => decide (e.1 = q)) with
    | some e =>
      rw [prob,he]
      exact (retry_bound P rate budget _ N L (bound_found he h)).trans (by gcongr; omega)
    | none =>
      let C := fun (_ : α) R => Seen q (P L q).accept R
      let D := fun (_ : α) R => Hit P (L.length+1) R
      have splitHit : prob (fun _ R => Hit P L.length R) (.query q k) L ≤
          prob (fun x R => C x R ∨ D x R) (.query q k) L := by
        rw [prob,prob,he]
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply sum_le_sum
        intro a _
        exact prefix_mono (fun _ _ hp hb => hit_split hp hb) (k a)
      refine (splitHit.trans (prob_or_le C D _ _)).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((N : ℝ≥0) * rate) rate]
      apply add_le_add
      · exact (watched (.query q k) L q (P L q).accept (fun _ => find_none_fresh he)).trans (budget L q)
      · rw [prob,he,← avg_const ((N : ℝ≥0) * rate)]
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply sum_le_sum
        intro a _
        simpa only [D,List.length_append,List.length_singleton] using
          retry_bound P rate budget (k a) N (L ++ [(q,a)]) (bound_fresh he h a)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Wire (Answers Front bytes chain schedule)
open OpeningDraw (grind threshold blocks start)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def ans (a : Answers) (j : Nat) := a[j]?.getD default
def previous (a : Answers) (j : Nat) : ByteArray :=
  if j = 0 then .empty else bytes (ans a (j-1))
def request (f : Front) (a : Answers) (j : Nat) :=
  previous a j ++ f.msgs[j]?.getD ByteArray.empty

def Entry (L : Log) (f : Front) (a : Answers) (j : Nat) : Prop :=
  (request f a j,ans a j) ∈ L ∧
  let t := (schedule[j]?.getD (0,0,0)).2.2
  t = 0 ∨ grind (ans a j) < t

theorem chain_trace (L : Log) (f : Front) (done : Answers → OProg Bool)
    (n k : Nat) (a z : Answers) (size : a.size = k)
    (run : (chain f done n k (previous a k) a).runLog L = some true)
    (rep : Merkle.replay L f n k (previous a k) a = some z) :
    (∀ i < k, z[i]? = a[i]?) ∧ ∀ i, k ≤ i → i < k+n → Entry L f z i := by
  induction n generalizing k a with
  | zero =>
    rw [Merkle.replay] at rep
    obtain rfl := Option.some.inj rep
    exact ⟨fun _ _ => rfl,fun _ _ _ => by omega⟩
  | succ n ih =>
    rw [Merkle.replay,Option.bind_eq_some_iff] at rep
    obtain ⟨e,he,hr⟩ := rep
    rw [chain,OProg.runLog,he,Option.bind_some] at run
    split at run
    next pass =>
      have st : previous (a.push e.2) (k+1) = bytes e.2 := by
        rw [previous,ite_eq_right (by omega),ans,Nat.add_sub_cancel,Array.getElem?_push,size,ite_eq_left rfl]; rfl
      rw [← st] at run hr
      obtain ⟨old,new⟩ := ih (k+1) (a.push e.2) (by simp [size]) run hr
      have pre (i : Nat) (hi : i < k) : z[i]? = a[i]? := by
        rw [old i (by omega),Array.getElem?_push,ite_eq_right (by omega)]
      refine ⟨pre,?_⟩
      intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with eq|lt
      · subst i
        have atK : ans z k = e.2 := by
          rw [ans,old k (by omega),Array.getElem?_push,size,ite_eq_left rfl]; rfl
        have before : previous z k = previous a k := by
          cases k with
          | zero => rfl
          | succ j => simp [previous,ans,pre j (by omega)]
        have key : e.1 = request f a k := by simpa [request] using List.find?_some he
        unfold Entry request
        rw [atK,before]
        refine ⟨?_,?_⟩
        · change (request f a k,e.2) ∈ L
          rw [← key]; exact List.mem_of_find?_eq_some he
        · simpa [grind] using pass
      · exact new i lt (by omega)
    next => simp [OProg.runLog] at run

theorem verified_trace {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a) :
    ∀ j < 358, Entry L f a j := by
  rw [Wire.verify,hd] at ok
  have t := chain_trace L f _ 358 0 #[] a rfl ok rep
  exact fun j hj => t.2 j (Nat.zero_le _) hj

theorem squeeze_layout (l : Fin 3) : start l + blocks l ≤ 358 ∧
    ∀ i : Fin (blocks l), 0 < i.val → Merkle.replayWords (start l+i.val) = 0 := by
  fin_cases l <;> decide +kernel

theorem squeeze_empty {f : Front} (layout : Merkle.ReplayLayout f)
    (l : Fin 3) (i : Nat) (hi : 0 < i) (hb : i < blocks l) :
    f.msgs[start l+i]?.getD .empty = .empty := by
  have hh := squeeze_layout l
  have hz := hh.2 ⟨i,hb⟩ hi
  change Merkle.replayWords (start l+i) = 0 at hz
  rw [layout.slices _ (by omega) (by omega),hz,Nat.mul_zero,Nat.add_zero]
  exact ByteArray.extract_eq_empty_iff.mpr (by omega)

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem
open Wire (Answers Front bytes)
open OpeningDraw (blocks start)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The prior transcript, newest record first. The current request is
known and its response is excluded. -/
inductive History (R : Log) : ByteArray → Log → Prop where
  | seed : History R Wire.seed []
  | next {q p : ByteArray} {d : Digest} {t : Log} :
      stateIn q = some d → (p,d) ∈ R → History R p t → History R q ((p,d)::t)

theorem History.unique {R : Log} (hu : (R.map Prod.snd).Nodup)
    {q : ByteArray} {x y : Log} (hx : History R q x) (hy : History R q y) : x = y := by
  induction hx generalizing y with
  | seed =>
    cases hy with
    | seed => rfl
    | next hit _ _ => rw [show stateIn Wire.seed = none by decide] at hit; contradiction
  | @next q p d t hd hm _ ih =>
    cases hy with
    | seed => rw [show stateIn Wire.seed = none by decide] at hd; contradiction
    | @next _ p' d' t' hd' hm' ht' =>
      have eq : d = d' := Option.some.inj (hd.symm.trans hd')
      obtain rfl := eq
      have ep : p = p' := congrArg Prod.fst (List.inj_on_of_nodup_map hu hm hm' rfl)
      obtain rfl := ep
      rw [ih ht']

def history (R : Log) (q : ByteArray) : Log :=
  if h : ∃ t, History R q t then h.choose else []

def past (f : Front) (a : Answers) : Nat → Log
  | 0 => []
  | n+1 => (request f a n,ans a n) :: past f a n

theorem past_length (f : Front) (a : Answers) (n : Nat) : (past f a n).length = n := by
  induction n <;> simp_all [past]

theorem past_history {L : Log} {f : Front} {a : Answers} (clean : ¬ FullBad L)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f)
    (records : ∀ j < 358, Entry L f a j) (n : Nat) (hn : n < 358)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = request f a n)
    (m : Nat) (hm : i ≤ m) : History (L.take m) (request f a n) (past f a n) := by
  induction n generalizing i with
  | zero =>
    rw [past,request,previous,ite_eq_left rfl,seed,Option.getD_some,ByteArray.empty_append]
    exact .seed
  | succ n ih =>
    have st : stateIn (request f a (n+1)) = some (ans a n) := by
      rw [request,previous,ite_eq_right (by omega),Nat.add_sub_cancel]
      exact Merkle.chain_state cap (n+1) (ans a n) (by omega)
    obtain ⟨j,hj,hrec⟩ := List.mem_iff_getElem.mp (records n (by omega)).1
    have lt : j < i := by
      by_contra! h
      apply Lvm6.BipBridge.notStateHit_of_notFullBad clean
      refine ⟨i,j,h,hj,?_⟩
      rw [eq,hrec]; exact st
    rw [past]
    refine .next st ?_ (ih (by omega) j hj (congrArg Prod.fst hrec) (by omega))
    exact List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,by rw [List.getElem_take,hrec]⟩

theorem history_eq {L : Log} {f : Front} {a : Answers} (clean : ¬ FullBad L)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f)
    (records : ∀ j < 358, Entry L f a j) (n : Nat) (hn : n < 358)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = request f a n) :
    history (L.take i) L[i].1 = past f a n := by
  have hh := past_history clean seed cap records n hn i hi eq i le_rfl
  have hu : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inr (.inl h))
  have ok : ((L.take i).map Prod.snd).Nodup := by rw [List.map_take]; exact hu.take
  rw [eq,history,dite_eq_left (show ∃ t, History (L.take i) (request f a n) t from ⟨_,hh⟩)]
  exact History.unique ok (Exists.choose_spec _) hh

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem
open Wire (Answers Front bytes)
open OpeningDraw (blocks start threshold grind draws)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def segment (a : Answers) (j n : Nat) : Draw n := fun i => ans a (j+i.val)

theorem segment_recorded {L : Log} {f : Front} {a : Answers}
    (records : ∀ j < 358, Entry L f a j)
    (n j : Nat) (bound : j+n ≤ 358)
    (empty : ∀ i, 0 < i → i < n → f.msgs[j+i]?.getD .empty = .empty) :
    Recorded L (request f a j) (segment a j n) := by
  induction n generalizing j with
  | zero => rw [Recorded]; trivial
  | succ n ih =>
    rw [Recorded]
    refine ⟨(records j (by omega)).1,?_⟩
    have same : Fin.tail (segment a j (n+1)) = segment a (j+1) n := by
      funext i
      change ans a (j+(i.val+1)) = ans a (j+1+i.val)
      rw [show j+(i.val+1) = j+1+i.val by omega]
    rw [same]
    cases n with
    | zero => rw [Recorded]; trivial
    | succ k =>
      have key : request f a (j+1) = bytes (segment a j (k+1+1) 0) := by
        rw [request,empty 1 (by decide) (by omega),ByteArray.append_empty,previous,
          ite_eq_right (by omega),Nat.add_sub_cancel]
        rfl
      rw [← key]
      apply ih _ (by omega)
      intro i hi hb
      rw [Nat.add_assoc]
      exact empty _ (by omega) (by omega)

theorem verified_segment {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a) (l : Fin 3) :
    Recorded L (request f a (start l)) (segment a (start l) (blocks l)) ∧
    grind (ans a (start l)) < threshold l := by
  have all := verified_trace ok hd rep
  have layout := Merkle.decoded_layout hd
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  refine ⟨segment_recorded all _ _ bound (squeeze_empty layout l),?_⟩
  have t := (all (start l) (by omega)).2
  exact Or.resolve_left t (Nat.ne_of_gt (OpeningDraw.frozen l).2.2.2.1)

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Wire (Answers Front bytes)
open OpeningDraw (blocks start threshold grind draws ceilingRows)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- Inputs in order: level, entire log before this request, reverse
chain history, request bytes. There is no input for the response. -/
abbrev Sites := Fin 3 → Log → Log → ByteArray → Finset Nat

def Inside (l : Fin 3) (a : Answers) (S : Finset Nat) :=
  ∀ j ∈ Wire.positions a (start l) (Roots.height l) (draws l), j ∈ S

def accepted (l : Fin 3) (S : Finset Nat) : Finset (Draw (blocks l)) :=
  univ.filter fun x => S.card ≤ ceilingRows l ∧ ∃ a : Answers,
    (∀ i, a[start l + i.val]?.getD default = x i) ∧
    grind (x ⟨0,(OpeningDraw.frozen l).2.2.1⟩) < threshold l ∧ Inside l a S

theorem accepted_rate (l : Fin 3) (S : Finset Nat) :
    Deferred.density (accepted l S) ≤ Deferred.rate := by
  by_cases hs : S.card ≤ ceilingRows l
  · have h := OpeningDraw.opening_budget l S (accepted l S) hs
      (fun _ hx => (mem_filter.mp hx).2.2)
    exact le_trans (le_add_of_nonneg_right bot_le) h
  · simp [Deferred.density,accepted,hs]

def level (k : Nat) : Fin 3 := if k = 282 then 0 else if k = 335 then 1 else 2

theorem level_start (l : Fin 3) : level (start l) = l := by fin_cases l <;> decide

def openingPlan (s : Sites) (R : Log) (q : ByteArray) : Attempt :=
  let t := history R q
  let l := level t.length
  ⟨blocks l,accepted l (s l R t q)⟩

/-- The probability statement ranges over all accepted transcripts
consistent with the log, including a proof chosen after all retries. -/
def Escape (s : Sites) (L : Log) : Prop :=
  ¬ FullBad L ∧ ∃ (vk c : Digest) (p : Proof) (f : Front) (a : Answers) (l : Fin 3)
    (i : Nat) (hi : i < L.length),
    (Wire.verify Wire.decision vk c p).runLog L = some true ∧
    Wire.decode vk c p = some f ∧ Merkle.replay L f 358 0 .empty #[] = some a ∧
    L[i].1 = request f a (start l) ∧
    let S := s l (L.take i) (past f a (start l)) L[i].1
    S.card ≤ ceilingRows l ∧ Inside l a S

theorem escape_hit {s : Sites} {L : Log} (h : Escape s L) : Hit (openingPlan s) 0 L := by
  obtain ⟨clean,vk,c,p,f,a,l,i,hi,ok,hd,rep,eq,small,inside⟩ := h
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have all := verified_trace ok hd rep
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  have hist := history_eq clean seed cap all (start l) (by omega) i hi eq
  have sel : openingPlan s (L.take i) L[i].1 =
      ⟨blocks l,accepted l (s l (L.take i) (past f a (start l)) L[i].1)⟩ := by
    unfold openingPlan
    rw [hist]
    dsimp only
    rw [past_length,level_start]
  refine ⟨i,Nat.zero_le _,hi,?_⟩
  rw [sel]
  obtain ⟨recx,gr⟩ := verified_segment ok hd rep l
  refine ⟨clean,segment a (start l) (blocks l),?_,?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,small,a,fun _ => rfl,gr,inside⟩
  · rw [eq]; exact recx

theorem adaptive_opening {α : Type} (s : Sites) (p : OProg α) (N : Nat)
    (queries : ∀ H, (p.queries H).length ≤ N) :
    prob (fun _ L => Escape s L) p [] ≤ N * Deferred.rate := by
  refine le_trans (prob_mono (fun _ _ h => escape_hit h) _ _) ?_
  exact retry_bound (openingPlan s) Deferred.rate (fun _ _ => accepted_rate _ _) p N [] (fun H _ => queries H)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Table
open RecursionFast Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- A fixed finite subfamily of oracle inputs, such as the public domain
requests. The actual program need never ask for the whole family. -/
abbrev Assignment (D : Finset ByteArray) := ↥D → Digest
variable {D : Finset ByteArray} {α : Type}

def answer (L : Log) (q : ByteArray) := L.find? fun e => e.1 = q

def complete (L : Log) (u : Assignment D) : Assignment D :=
  fun i => ((answer L i.val).map Prod.snd).getD (u i)

def rest (D : Finset ByteArray) (L : Log) := L.filter fun e => e.1 ∉ D

def frozen (u : Assignment D) : OProg α → OProg α
  | .ret x => .ret x
  | .query q k =>
    if h : q ∈ D then frozen u (k (u ⟨q,h⟩))
    else .query q fun d => frozen u (k d)

theorem frozen_queries (u : Assignment D) (H : ByteArray → Digest) (p : OProg α) :
    ((frozen u p).queries H).length ≤
      (p.queries (fun q => if h : q ∈ D then u ⟨q,h⟩ else H q)).length := by
  induction p with
  | ret => simp [frozen,OProg.queries]
  | query q k ih =>
    rw [frozen,OProg.queries,List.length_cons]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · rw [OProg.queries,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem answer_rest (L : Log) {q : ByteArray} (hq : q ∉ D) :
    answer (rest D L) q = answer L q := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.1 ∈ D
    · have he : e.1 ≠ q := by intro eq; exact hq (eq ▸ h)
      simpa [answer,rest,List.filter_cons,h,List.find?_cons,he] using ih
    · simp only [rest,List.filter_cons,decide_eq_true_eq,h,not_false_eq_true,ite_true,
        answer,List.find?_cons] at *
      rw [ih]

theorem complete_other (L : Log) (u : Assignment D) {q : ByteArray} (d : Digest) (hq : q ∉ D) :
    complete (L ++ [(q,d)]) u = complete L u := by
  funext i
  have hn : q ≠ i.val := by intro e; exact hq (e.symm ▸ i.property)
  simp [complete,answer,List.find?_append,hn]

theorem complete_fresh (L : Log) (u : Assignment D) (i : ↥D) (d : Digest)
    (fresh : answer L i.val = none) :
    complete (L ++ [(i.val,d)]) u = complete L (Function.update u i d) := by
  funext j
  by_cases eq : j = i
  · subst j
    unfold answer at fresh
    simp [complete,answer,List.find?_append,fresh]
  · have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h.symm)
    simp [complete,answer,List.find?_append,ne,Function.update_of_ne eq]

def exchange (i : ↥D) : (Assignment D × Digest) ≃ (Assignment D × Digest) where
  toFun x := (Function.update x.1 i x.2,x.1 i)
  invFun x := (Function.update x.1 i x.2,x.1 i)
  left_inv x := by simp
  right_inv x := by simp

theorem swap_average (i : ↥D) (f : Assignment D → ℝ≥0) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, ∑ u : Assignment D, f (Function.update u i d) = ∑ u, f u := by
  rw [sum_comm]
  have hs := Fintype.sum_equiv (exchange i) (fun x => f (Function.update x.1 i x.2))
    (fun x => f x.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  rw [hs,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  exact avg_const (f u)

end
end Lvm6.Balanced.Table

namespace Lvm6.Balanced.Table
open RecursionFast Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {D : Finset ByteArray} {α : Type}

def total (B : Assignment D → α → Log → Prop) (x : α) (R : Log) : ℝ≥0 :=
  ∑ u : Assignment D, if B (complete R u) x (rest D R) then 1 else 0

/-- Preassigning a finite public table and running the residual oracle
is equivalent to completing just the unseen keys at the end. The program
may choose its next request after observing every preceding answer. -/
theorem coupling (B : Assignment D → α → Log → Prop) (p : OProg α) (L : Log) :
    Deferred.payoff (total B) p L =
      ∑ u : Assignment D, prob (B (complete L u)) (frozen (complete L u) p) (rest D L) := by
  induction p generalizing L with
  | ret x => simp only [Deferred.payoff,total,frozen,prob]
  | query q k ih =>
    rw [Deferred.payoff]
    by_cases h : q ∈ D
    · simp only [frozen,dite_eq_left h]
      cases he : answer L q with
      | some e =>
        have val (u : Assignment D) : complete L u ⟨q,h⟩ = e.2 := by rw [complete,he]; rfl
        simp only [answer] at he
        simp only [he,val]
        exact ih _ _
      | none =>
        have val (u : Assignment D) : complete L u ⟨q,h⟩ = u ⟨q,h⟩ := by rw [complete,he]; rfl
        have eq (d : Digest) (u : Assignment D) :
            complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,h⟩ d) :=
          complete_fresh L u ⟨q,h⟩ d he
        have drop (d : Digest) : rest D (L ++ [(q,d)]) = rest D L := by simp [rest,h]
        unfold answer at he
        simp only [he,ih,eq,drop,val]
        let F := fun u : Assignment D =>
          prob (B (complete L u)) (frozen (complete L u) (k (u ⟨q,h⟩))) (rest D L)
        simpa only [F,Function.update_self] using swap_average (D := D) ⟨q,h⟩ F
    · have eq := answer_rest L h
      unfold answer at eq
      simp only [frozen,dite_eq_right h,prob,eq]
      split
      next e he =>
        simp only [he]
        exact ih _ _
      next he =>
        have drop (d : Digest) : rest D (L ++ [(q,d)]) = rest D L ++ [(q,d)] := by simp [rest,h]
        simp only [he,ih,complete_other _ _ _ h,drop]
        rw [sum_comm (s := univ) (t := univ),Finset.mul_sum]

theorem average_bound (B : Assignment D → α → Log → Prop) (p : OProg α)
    (b : ℝ≥0) (h : ∀ u, prob (B u) (frozen u p) [] ≤ b) :
    Deferred.payoff (total B) p [] ≤ Fintype.card (Assignment D) * b := by
  rw [coupling]
  have eq (u : Assignment D) : complete [] u = u := by funext i; rfl
  simp only [eq,rest,List.filter_nil]
  simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ
    (fun u => prob (B u) (frozen u p) []) b (fun u _ => h u)

end
end Lvm6.Balanced.Table

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Finset
open Wire (Answers Front bytes)
open Table (rest)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def keys : Finset ByteArray :=
  univ.biUnion fun l : Fin 3 =>
    (range (2^Roots.height l / 4)).image (DomainLog.request l.val)

theorem mem_keys (l : Fin 3) (g : Nat) (hg : g < 2^Roots.height l / 4) :
    DomainLog.request l.val g ∈ keys :=
  mem_biUnion.mpr ⟨l,mem_univ _,mem_image.mpr ⟨g,mem_range.mpr hg,rfl⟩⟩

theorem key_size {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  obtain ⟨l,_,h⟩ := mem_biUnion.mp hq
  obtain ⟨g,_,rfl⟩ := mem_image.mp h
  exact DomainLog.length_request _ _

theorem chain_outside {f : Front} (seed : f.msgs[0]? = some Wire.seed)
    (a : Answers) (j : Nat) : request f a j ∉ keys := by
  intro h
  have he := key_size h
  cases j with
  | zero =>
    rw [request,previous,ite_eq_left rfl,seed,Option.getD_some,ByteArray.empty_append] at he
    exact (by decide : Wire.seed.size ≠ 16) he
  | succ j =>
    rw [request,previous,ite_eq_right (by omega),ByteArray.size_append,
      show (bytes (ans a (j+1-1))).size = 32 from (ans a (j+1-1)).size_toArray] at he
    omega

theorem sublog_clean {L R : Log} (clean : ¬ FullBad L) (sub : R.Sublist L) : ¬ FullBad R := by
  have hu : (L.map Prod.fst).Nodup := of_not_not fun h => clean (.inl h)
  have hv : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inr (.inl h))
  rintro (ha|hb|⟨i,j,hij,hj,ht⟩)
  · exact ha (hu.sublist (sub.map _))
  · exact hb (hv.sublist (sub.map _))
  rcases Nat.eq_or_lt_of_le hij with eq|lt
  · subst i
    obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp (sub.subset (List.getElem_mem hj))
    apply clean
    refine Or.inr (Or.inr ⟨k,k,le_rfl,hk,?_⟩)
    rw [h]; exact ht
  · have good : L.Pairwise (fun e d => ¬ InTgt d.2 e.1) :=
      List.pairwise_iff_getElem.mpr fun k t _ hkt hlt hit =>
        clean (.inr (.inr ⟨k,t,hlt.le,hkt,hit⟩))
    exact List.pairwise_iff_getElem.mp (good.sublist sub) i j (by omega) hj lt ht

theorem rest_entry {L : Log} {f : Front} {a : Answers} {j : Nat}
    (seed : f.msgs[0]? = some Wire.seed) (h : Entry L f a j) : Entry (rest keys L) f a j :=
  ⟨List.mem_filter.mpr ⟨h.1,decide_eq_true (chain_outside seed a j)⟩,h.2⟩

theorem rest_index (L : Log) (i : Nat) (hi : i < L.length) (h : L[i].1 ∉ keys) :
    ∃ j, ∃ hj : j < (rest keys L).length, (rest keys L)[j] = L[i] ∧
      (rest keys L).take j = rest keys (L.take i) := by
  have e : rest keys L = rest keys (L.take i) ++ L[i] :: rest keys (L.drop (i+1)) := by
    conv => lhs; rw [← List.take_append_drop i L,List.drop_eq_getElem_cons hi]
    simp only [rest,List.filter_append,List.filter_cons,decide_eq_true h,ite_true]
  refine ⟨(rest keys (L.take i)).length,by rw [e]; simp,?_,?_⟩
  · simp only [e,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  · rw [e,List.take_left]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Table (rest Assignment complete frozen total)
open OpeningDraw (blocks start threshold grind draws ceilingRows)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def restricted (s : Sites) : Sites := fun l R t q => s l (rest keys R) t q

theorem escape_rest {s : Sites} {L : Log} (h : Escape (restricted s) L) :
    Hit (openingPlan s) 0 (rest keys L) := by
  obtain ⟨clean,vk,c,p,f,a,l,i,hi,ok,hd,rep,eq,small,inside⟩ := h
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have all := verified_trace ok hd rep
  have prior : ∀ j < 358, Entry (rest keys L) f a j := fun j hj => rest_entry seed (all j hj)
  have nd : ¬FullBad (rest keys L) := sublog_clean clean List.filter_sublist
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [eq]; exact chain_outside seed a _)
  have key : (rest keys L)[k].1 = request f a (start l) := (congrArg Prod.fst hq).trans eq
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  have hist := history_eq nd seed cap prior (start l) (by omega) k hk key
  have sel : openingPlan s ((rest keys L).take k) (rest keys L)[k].1 =
      ⟨blocks l,accepted l (s l (rest keys (L.take i)) (past f a (start l)) L[i].1)⟩ := by
    unfold openingPlan
    rw [hist]
    dsimp only
    rw [past_length,level_start,hpre,hq]
  refine ⟨k,Nat.zero_le _,hk,?_⟩
  rw [sel]
  have gr := (verified_segment ok hd rep l).2
  refine ⟨nd,segment a (start l) (blocks l),?_,?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,small,a,fun _ => rfl,gr,inside⟩
  · rw [key]; exact segment_recorded prior _ _ bound (squeeze_empty layout l)

theorem scale_mono {α : Type} (b c : α → Log → ℝ≥0) (k : ℝ≥0)
    (pt : ∀ x L, k * b x L ≤ c x L) (p : OProg α) (L : Log) :
    k * Deferred.payoff b p L ≤ Deferred.payoff c p L := by
  induction p generalizing L with
  | ret x => exact pt x L
  | query q f ih =>
    rw [Deferred.payoff,Deferred.payoff]
    split
    · exact ih _ _
    · rw [mul_left_comm,Finset.mul_sum]
      exact mul_le_mul_right (sum_le_sum (fun a _ => ih a _)) _

def tableLoss (s : Assignment keys → Sites) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, if Escape (restricted (s (complete L u))) L then (1:ℝ≥0) else 0) /
    Fintype.card (Assignment keys)

theorem domain_opening {α : Type} (s : Assignment keys → Sites) (p : OProg α) (N : Nat)
    (queries : ∀ H, (p.queries H).length ≤ N) :
    Deferred.payoff (fun _ L => tableLoss s L) p [] ≤ N * Deferred.rate := by
  let B := fun u (_ : α) R => Hit (openingPlan (s u)) 0 R
  have risk (u) : prob (B u) (frozen u p) [] ≤ N * Deferred.rate :=
    retry_bound (openingPlan (s u)) Deferred.rate (fun _ _ => accepted_rate _ _) _ N []
      (fun H _ => (Table.frozen_queries u H p).trans (queries _))
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (scale_mono _ (total B) _ ?_ p []) (Table.average_bound B p _ risk)
  intro x L
  dsimp only [tableLoss,total]
  rw [mul_comm,div_mul_cancel₀ _ hp.ne']
  apply sum_le_sum
  intro u _
  split
  next h => exact le_of_eq (ite_eq_left (show B _ x _ from escape_rest h)).symm
  next => exact bot_le

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Wire
open RecursionFast Adaptive
open scoped NNReal
set_option autoImplicit false

theorem combined_opening (s : Table.Assignment keys → Sites) (vk : Digest)
    (A : OProg (Digest × Proof)) (Q : Nat) (ha : ∀ H, (A.queries H).length ≤ Q) :
    Deferred.payoff (fun _ L => tableLoss s L)
      (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
      (Q + probe.qV) * Deferred.rate := by
  rw [← Nat.cast_add]
  apply domain_opening
  intro H
  rw [RecursionFast.OProg.queries_bind,RecursionFast.OProg.queries_bind,List.length_append,List.length_append]
  exact Nat.add_le_add (ha H) (queries_probe H vk _ _)

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

abbrev Missing (L : Log) := HiddenGroup 0 L ⊕ HiddenGroup 1 L ⊕ HiddenGroup 2 L

def groupKey {l : Fin 3} {L : Log} (g : HiddenGroup l L) : ↥keys :=
  ⟨hiddenKey g,mem_keys l _ g.val.isLt⟩

theorem group_level {l m : Fin 3} {L : Log} {g : HiddenGroup l L} {h : HiddenGroup m L}
    (e : groupKey g = groupKey h) : l = m := by
  have t := congrArg (fun q : ↥keys => (packBytes q.val.data.toList).getD 0 0) e
  dsimp only [groupKey,hiddenKey] at t
  rw [(DomainLog.request_words _ _).1,(DomainLog.request_words _ _).1] at t
  fin_cases l <;> fin_cases m <;> first | rfl | exact absurd t (by decide)

def missingKey (L : Log) : Missing L → ↥keys :=
  Sum.elim groupKey (Sum.elim groupKey groupKey)

theorem missing_inj (L : Log) : Function.Injective (missingKey L) := by
  rintro (a|a|a) (b|b|b) h <;> dsimp only [missingKey,Sum.elim] at h
  all_goals first
    | exact absurd (group_level h) (by decide)
    | have he := hiddenKey_injective (congrArg Subtype.val h)
      subst b
      rfl

theorem complete_group {l : Fin 3} {L : Log} (g : HiddenGroup l L) (u : Assignment keys) :
    Table.complete L u (groupKey g) = u (groupKey g) := by
  have e : answer L (groupKey g).val = none := by
    apply List.find?_eq_none.mpr
    intro x hx h
    exact hiddenKey_missing g (List.mem_map.mpr ⟨x,hx,of_decide_eq_true h⟩)
  simp [Table.complete,e]

def takeMissing (L : Log) (u : Assignment keys) : Missing L → Digest := u ∘ missingKey L

theorem take_complete (L : Log) (u : Assignment keys) :
    takeMissing L (Table.complete L u) = takeMissing L u := by
  funext i
  rcases i with a|a|a <;> exact complete_group a u

def toBlocks (L : Log) : (Missing L → Digest) ≃ Completion L where
  toFun v := (digestCompletion 0 L (fun i => v (.inl i)),
    digestCompletion 1 L (fun i => v (.inr (.inl i))),digestCompletion 2 L (fun i => v (.inr (.inr i))))
  invFun z := Sum.elim ((digestCompletion 0 L).symm z.1)
    (Sum.elim ((digestCompletion 1 L).symm z.2.1) ((digestCompletion 2 L).symm z.2.2))
  left_inv v := by funext i; rcases i with a|a|a <;> simp
  right_inv z := by simp

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Finset LatePoint Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def overlay {I K : Type} (e : I → K) (u : K → Digest) (v : I → Digest) (k : K) :=
  if h : ∃ i, e i = k then v h.choose else u k

theorem overlay_apply {I K : Type} (e : I → K) (he : Function.Injective e)
    (u : K → Digest) (v : I → Digest) : (overlay e u v) ∘ e = v := by
  funext i
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  simp only [Function.comp_apply,overlay,dite_eq_left h]
  exact congrArg v (he h.choose_spec)

def replaceMissing (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    Assignment keys := overlay (missingKey L) u v

theorem restrict_replace (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    takeMissing L (replaceMissing L u v) = v :=
  overlay_apply _ (missing_inj L) u v

theorem replace_twice (L : Log) (u : Assignment keys) (v : Missing L → Digest) :
    replaceMissing L (replaceMissing L u v) (takeMissing L u) = u := by
  funext k
  by_cases h : ∃ i, missingKey L i = k
  · simp only [replaceMissing,overlay,dite_eq_left h,takeMissing,Function.comp_apply,h.choose_spec]
  · simp only [replaceMissing,overlay,dite_eq_right h]

abbrev Pairing (L : Log) := Assignment keys × (Missing L → Digest)

def swapMissing (L : Log) : Pairing L ≃ Pairing L where
  toFun x := (replaceMissing L x.1 x.2,takeMissing L x.1)
  invFun x := (replaceMissing L x.1 x.2,takeMissing L x.1)
  left_inv x := by simp [replace_twice,restrict_replace]
  right_inv x := by simp [replace_twice,restrict_replace]

def projected (L : Log) (u : Assignment keys) : Completion L :=
  toBlocks L (takeMissing L (complete L u))

theorem uniform_projection (L : Log) (f : Completion L → ℝ≥0) :
    (∑ u : Assignment keys, f (projected L u)) / Fintype.card (Assignment keys) =
    (∑ z, f z) / Fintype.card (Completion L) := by
  have hs := Fintype.sum_equiv (swapMissing L) (fun x => f (toBlocks L x.2))
    (fun x => f (projected L x.1)) (by
      intro x
      simp only [projected,take_complete,swapMissing,Equiv.coe_fn_mk,restrict_replace])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  have ht := Fintype.sum_equiv (toBlocks L) (fun z => f (toBlocks L z)) f (fun _ => rfl)
  simp only [ht,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,
    Fintype.card_congr (toBlocks L)] at hs
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero),mul_comm,mul_comm (∑ z, f z)]
  exact hs.symm

theorem loss_projection (vk : Digest) (y : Digest × Proof) (L : Log) :
    loss vk y L = (∑ u : Assignment keys,
      if Failure vk y.1 y.2 L (projected L u) then (1:ℝ≥0) else 0) /
        Fintype.card (Assignment keys) := by
  rw [uniform_projection L (fun z => if Failure vk y.1 y.2 L z then 1 else 0)]
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- All causes assigned to one request must share a single acceptance set.
A domain on which no estimate is available can be charged at cost one. -/
structure Joint (vk : Digest) where
  plan : Assignment keys → Plan
  cost : Assignment keys → ℝ≥0
  avg : (∑ u, cost u) ≤ Fintype.card (Assignment keys) * rate
  localBound : ∀ u, cost u < 1 → ∀ R q, density (plan u R q).accept ≤ cost u
  covers : ∀ (y : Digest × Proof) L u, Failure vk y.1 y.2 L (projected L u) →
    1 ≤ cost (complete L u) ∨ Hit (plan (complete L u)) 0 (rest keys L)

variable {vk : Digest}

def charged (J : Joint vk) (u : Assignment keys) (_ : Digest × Proof) (R : Log) : Prop :=
  1 ≤ J.cost u ∨ Hit (J.plan u) 0 R

theorem leaf_charge (J : Joint vk) (y : Digest × Proof) (L : Log) :
    (Fintype.card (Assignment keys) : ℝ≥0) * loss vk y L ≤ total (charged J) y L := by
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  rw [loss_projection,mul_comm,div_mul_cancel₀ _ hp.ne']
  apply sum_le_sum
  intro u _
  split
  next h => exact le_of_eq (ite_eq_left (show charged J _ y _ from J.covers y L u h)).symm
  next => exact bot_le

theorem joint_bound (J : Joint vk) (p : OProg (Digest × Proof)) (N : Nat)
    (pos : 1 ≤ N) (queries : ∀ H, (p.queries H).length ≤ N) :
    payoff (loss vk) p [] ≤ N * rate := by
  have per (u : Assignment keys) : prob (charged J u) (frozen u p) [] ≤ N * J.cost u := by
    by_cases h : 1 ≤ J.cost u
    · exact (prob_le_one _ _ _).trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast pos) h)
    refine le_trans (prob_mono (B' := fun _ R => Hit (J.plan u) 0 R)
      (fun _ _ hc => Or.resolve_left hc h) _ _) ?_
    exact retry_bound _ _ (J.localBound u (lt_of_not_ge h)) _ N []
      (fun H _ => (frozen_queries u H p).trans (queries _))
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (scale_mono _ _ _ (leaf_charge J) p []) ?_
  rw [coupling]
  have eq (u : Assignment keys) : complete [] u = u := by funext i; rfl
  simp only [eq,rest,List.filter_nil]
  refine le_trans (sum_le_sum (fun u _ => per u)) ?_
  rw [← Finset.mul_sum,mul_left_comm (Fintype.card (Assignment keys) : ℝ≥0)]
  exact mul_le_mul_of_nonneg_left J.avg bot_le

theorem erased_of_joint (plans : ∀ vk, Nonempty (Joint vk)) : ErasedBound := by
  intro vk A Q ha _
  obtain ⟨J⟩ := plans vk
  rw [← Nat.cast_add]
  apply joint_bound J
  · have h : 1 ≤ Wire.probe.qV := by decide
    omega
  · intro H
    rw [RecursionFast.OProg.queries_bind,RecursionFast.OProg.queries_bind,List.length_append,List.length_append]
    exact Nat.add_le_add (ha H) (Wire.queries_probe H vk _ _)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred Lvm6.Balanced.Basis
open Samples (Position)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def pointKey {l : Fin 3} (i : Position l) : ↥keys :=
  ⟨DomainLog.request l.val (i.val/4),mem_keys l _ (by have := domain_groups l; omega)⟩

def point (l : Fin 3) (u : Assignment keys) (i : Position l) : Word :=
  (packBytes (u (pointKey i)).toList).getD (i.val%4) 0

theorem point_logged {l : Fin 3} {L : Log} (u : Assignment keys) (i : Position l)
    (h : (logged L i).isSome = true) :
    loggedX L i = point l (Table.complete L u) i := by
  have he : Table.answer L (pointKey i).val = DomainLog.lookup L l.val (i.val/4) := rfl
  unfold loggedX logged point Table.complete
  rw [he]
  cases e : DomainLog.lookup L l.val (i.val/4) with
  | none => simp [logged,e] at h
  | some d =>
    simp only [Option.map_some,Option.getD_some,← DomainLog.answer_word d.2 (i.val%4) (by omega)]
    simp [toWord]

theorem point_hidden (l : Fin 3) (L : Log) (u : Assignment keys) :
    hiddenCompletion l L (point l u) =
      digestCompletion l L (fun g => u (groupKey g)) := by
  funext i
  apply Fin.ext
  rw [digestCompletion_apply]
  exact DomainLog.answer_word _ _ (by omega)

def blockAt (l : Fin 3) {L : Log} (z : Completion L) : Block l L :=
  match l with
  | 0 => z.1
  | 1 => z.2.1
  | 2 => z.2.2

theorem point_block (l : Fin 3) (L : Log) (u : Assignment keys) :
    hiddenCompletion l L (point l (Table.complete L u)) = blockAt l (projected L u) := by
  rw [point_hidden]
  fin_cases l <;> rfl

theorem point_coverage {l : Fin 3} {L R : Log} {p : Proof} {f : Wire.Front} {a : Wire.Answers}
    {v : Nat → Nat → K} (u : Assignment keys) (hp : R <+: L)
    (hr : ¬ Repeats 16 (point l (Table.complete L u)))
    (A : Finset (Position l)) (hn : Rows.quota l + 26 ≤ A.card)
    (hits : ∀ i ∈ A, Rows.shape l (Rows.atRow R f i) ∧
      RowFold.folded l (RowFold.wireRounds f a l) (point l (Table.complete L u) i)
        (RowFold.payload R f i) =
      (rowTarget l p v).eval (algebraMap K E2 (wK (point l (Table.complete L u) i)))) :
    Coverage l p L f a v (blockAt l (projected L u)) :=
  ⟨R,A,_,hp,hr,hn,hits,fun i _ => point_logged u i,point_block l L u⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred
open Samples (Position)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section

def emptyPoints (l : Fin 3) : Block l [] ≃ (Position l → Word) where
  toFun z i := BitVec.ofFin (z ⟨i,rfl⟩)
  invFun x := Basis.hiddenCompletion l [] x
  left_inv _ := rfl
  right_inv _ := rfl

theorem point_empty (l : Fin 3) (u : Assignment keys) :
    emptyPoints l (blockAt l (projected [] u)) = point l u := by
  rw [← point_block]
  exact (emptyPoints l).apply_symm_apply _

def collisionSet (l : Fin 3) : Finset (Block l []) :=
  univ.filter fun z => Repeats 16 (emptyPoints l z)

theorem collision_count (l : Fin 3) :
    (collisionSet l).card * 2^288 ≤ Fintype.card (Block l []) := by
  let eqv : Word ≃ Coordinate := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv Coordinate eqv.symm
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr eqv).trans (Fintype.card_fin _)
  have h := repeat_16 (2^Roots.height l) (by fin_cases l <;> decide) Word hw
  have e := Equiv.subtypeEquiv (emptyPoints l)
    (p := fun z => Repeats 16 (emptyPoints l z)) (q := fun w => Repeats 16 w) (fun _ => Iff.rfl)
  rw [collisionSet,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (emptyPoints l),
    Fintype.card_fun,Fintype.card_fin]
  exact h

def three (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L)) : Finset (Completion L) :=
  (a ×ˢ (univ ×ˢ univ)) ∪ (univ ×ˢ (b ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ c))

abbrev collisions := three [] (collisionSet 0) (collisionSet 1) (collisionSet 2)

theorem triple_count (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L))
    (ha : a.card * 2^288 ≤ Fintype.card (Block 0 L))
    (hb : b.card * 2^288 ≤ Fintype.card (Block 1 L))
    (hc : c.card * 2^288 ≤ Fintype.card (Block 2 L)) :
    (three L a b c).card * 2^288 ≤ 3 * Fintype.card (Completion L) := by
  unfold three
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L) * Fintype.card (Block 2 L)) ha
  have o := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 2 L)) hb
  have t := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 1 L)) hc
  convert Nat.add_le_add (Nat.add_le_add z o) t using 1 <;> ring

theorem rare_event {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^288 ≤ 3 * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ slack := by
  have hq : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    slack,div_le_div_iff₀ hq (by positivity)]
  exact_mod_cast h

theorem projected_rare (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^288 ≤ 3 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if projected L u ∈ s then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * slack := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm,← div_le_iff₀ hp]
  have hh := uniform_projection L (fun z => if z ∈ s then 1 else 0)
  exact hh.le.trans (rare_event s h)

def badProjection (L : Log) (s : Finset (Completion L)) (u : Assignment keys) : Prop :=
  projected L u ∈ s

theorem badProjection_bound (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^288 ≤ 3 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if badProjection L s u then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * slack := by
  apply le_trans _ (projected_rare L s h)
  apply sum_le_sum
  intro u _
  by_cases hu : projected L u ∈ s
  · rw [ite_eq_left hu,ite_eq_left (show badProjection L s u from hu)]
  · rw [ite_eq_right hu,ite_eq_right (show ¬badProjection L s u from hu)]

abbrev crowded := badProjection [] collisions

theorem sparse {u : Assignment keys} (h : ¬ crowded u) (l : Fin 3) :
    ¬ Repeats 16 (point l u) := by
  rw [← point_empty]
  unfold crowded badProjection collisions three collisionSet at h
  simp only [mem_union,mem_product,mem_univ,mem_filter,true_and,and_true] at h
  fin_cases l
  · exact fun hr => h (.inl (.inl hr))
  · exact fun hr => h (.inl (.inr hr))
  · exact fun hr => h (.inr hr)

theorem crowded_bound :
    (∑ u : Assignment keys, if crowded u then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * slack := by
  have h := triple_count [] (collisionSet 0) (collisionSet 1) (collisionSet 2)
    (collision_count 0) (collision_count 1) (collision_count 2)
  exact badProjection_bound [] (three [] (collisionSet 0) (collisionSet 1) (collisionSet 2)) h

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.OpeningDraw
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

/-- Arithmetic only. The glue term is a reserved allowance, whose
probabilistic justification remains a separate obligation. -/
theorem strict_budget (l : Fin 3) :
    threshold l * ((ceilingRows l)^draws l * 2^128 + glue l * (2^Roots.height l)^draws l) * 2^235 ≤
      160199344603842490614145867579391 * (2^64 * ((2^Roots.height l)^draws l * 2^128)) := by
  fin_cases l <;> decide +kernel

theorem strict_opening (l : Fin 3) (S : Finset Nat) (A : Finset (Answers l))
    (small : S.card ≤ ceilingRows l)
    (ok : ∀ x ∈ A, ∃ a : Wire.Answers,
      (∀ i, a[start l + i.val]?.getD default = x i) ∧
      grind (x ⟨0,(frozen l).2.2.1⟩) < threshold l ∧
      ∀ j ∈ Wire.positions a (start l) (Roots.height l) (draws l), j ∈ S) :
    (A.card : ℝ≥0) / Fintype.card (Answers l) +
      (threshold l / (2:ℝ≥0)^64) * (glue l / (2:ℝ≥0)^128) ≤ 160199344603842490614145867579391 / 2^235 := by
  refine le_trans (add_le_add (opening_probability l S A ok) (le_refl _)) ?_
  rw [← mul_add,div_pow,div_add_div _ _ (by positivity) (by positivity),
    div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := strict_budget l
  have sm := Nat.pow_le_pow_left small (draws l)
  have hc := (Nat.mul_le_mul_right (2^235) (Nat.mul_le_mul_left (threshold l)
    (Nat.add_le_add (Nat.mul_le_mul_right (2^128) sm) (le_refl _)))).trans h
  rw [mul_comm (((2:ℝ≥0)^Roots.height l) ^ draws l) (glue l : ℝ≥0)]
  exact_mod_cast hc

end Lvm6.Balanced.OpeningDraw

namespace Lvm6.Balanced.Adaptive
open RecursionFast Finset Table Deferred
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section

def regularRate : ℝ≥0 := 160199344603842490614145867579391 / 2^235

theorem regular_budget : regularRate + slack ≤ rate := by
  unfold regularRate slack rate
  rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

theorem opening_regular (l : Fin 3) (S : Finset Nat) :
    density (accepted l S) ≤ regularRate := by
  by_cases hs : S.card ≤ OpeningDraw.ceilingRows l
  · have h := OpeningDraw.strict_opening l S (accepted l S) hs
      (fun _ hx => (mem_filter.mp hx).2.2)
    exact le_trans (le_add_of_nonneg_right bot_le) h
  · simp [density,accepted,hs]

def domainCost (u : Assignment keys) : ℝ≥0 := if crowded u then 1 else regularRate

theorem domain_avg : (∑ u, domainCost u) ≤ Fintype.card (Assignment keys) * rate := by
  have step (u : Assignment keys) :
      domainCost u ≤ regularRate + (if crowded u then (1:ℝ≥0) else 0) := by
    unfold domainCost
    split
    · exact le_add_of_nonneg_left bot_le
    · exact le_add_of_nonneg_right bot_le
  refine le_trans (sum_le_sum (fun u _ => step u)) ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine le_trans (add_le_add (le_refl _) crowded_bound) ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left regular_budget bot_le

-- Avoid expanding the multi-million-point table in the binder-name linter.
set_option linter.constructorNameAsVariable false in
def withDomain {vk : Digest} (strategy : Assignment keys → Plan)
    (bound : ∀ u, ¬ crowded u → ∀ R q, density (strategy u R q).accept ≤ regularRate)
    (cover : ∀ (y : Digest × Proof) L u, Failure vk y.1 y.2 L (projected L u) →
      ¬ crowded (complete L u) → Hit (strategy (complete L u)) 0 (rest keys L)) : Joint vk where
  plan := strategy
  cost := domainCost
  avg := domain_avg
  localBound := fun u hu => by
    by_cases h : crowded u
    · simp [domainCost,h] at hu
    · rw [domainCost,ite_eq_right h]; exact bound u h
  covers := fun y L u h => by
    by_cases hc : crowded (complete L u)
    · exact Or.inl (by simp [domainCost,hc])
    · exact Or.inr (cover y L u h hc)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X Finset
open Wire (Answers Front bytes)
open Table (rest)
open OpeningDraw (start)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

theorem transfer_row {R L : Log} (unique : (R.map Prod.snd).Nodup)
    (keep : ∀ e ∈ L, e.1.size ≠ 16 → e ∈ R) (n p : Nat) (root : Digest)
    {r : List UInt8} (size : r.length ≠ 16) (h : Merkle.rowAt L n root p = some r) :
    Merkle.rowAt R n root p = some r := by
  have found {d : Digest} {e : ByteArray × Digest} (he : xFindA L d = some e)
      (hs : e.1.size ≠ 16) : xFindA R d = some e := by
    have eq : e.2 = d := by simpa [xFindA] using List.find?_some he
    rw [← eq]
    exact Merkle.reverse_hit unique (keep _ (List.mem_of_find?_eq_some he) hs)
  induction n generalizing root with
  | zero =>
    simp only [Merkle.rowAt,xDescend,Option.bind_some,Option.map_eq_some_iff] at h ⊢
    obtain ⟨e,he,rfl⟩ := h
    exact ⟨e,found he (by simpa [xQb] using size),rfl⟩
  | succ n ih =>
    rw [Merkle.rowAt,xDescend,Option.bind_assoc,Option.bind_eq_some_iff] at h
    obtain ⟨e,he,ht⟩ := h
    split at ht
    next hs =>
      rw [Merkle.rowAt,xDescend,found he (by omega),Option.bind_some,ite_eq_left hs]
      exact ih _ ht
    next => simp at ht

theorem History.entries {R t : Log} {q : ByteArray} (h : History R q t) :
    ∀ e ∈ t, e ∈ R := by
  induction h with
  | seed => simp
  | next _ mem _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|ht
    · exact mem
    · exact ih _ ht

theorem past_entry (f : Front) (a : Answers) {j n : Nat} (h : j < n) :
    (request f a j,ans a j) ∈ past f a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [past,List.mem_cons]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|lt
    · exact Or.inl rfl
    · exact Or.inr (ih lt)

def rootStep (l : Fin 3) : Nat := if l = 0 then 2 else if l = 1 then 252 else 305
def rootOffset (l : Fin 3) : Nat := if l = 0 then 16 else if l = 1 then 96 else 64

theorem root_data (f : Front) (l : Fin 3) :
    0 < rootStep l ∧ rootStep l < start l ∧ rootOffset l ∈ Merkle.offsets 0 ∧
    0 < Roots.height l ∧ 1 + Roots.width l ≠ 16 ∧
    Roots.root f l = Wire.digest (f.msgs[rootStep l]?.getD .empty) (rootOffset l) := by
  fin_cases l <;> exact ⟨by decide,by decide,by decide,by decide,by decide,rfl⟩

theorem prior_row {L : Log} {f : Front} {a : Answers} {l : Fin 3} {i : Nat}
    (clean : ¬ Merkle.Bad L) (hist : History (L.take i) (request f a (start l)) (past f a (start l)))
    (p : Nat) {r : List UInt8}
    (h : Merkle.rowAt L (Roots.height l) (Roots.root f l) p = some r) :
    Merkle.rowAt (L.take i) (Roots.height l) (Roots.root f l) p = some r := by
  obtain ⟨hp,lt,off,pos,_,hr⟩ := root_data f l
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hist.entries _ (past_entry f a lt))
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  refine Merkle.earlier_row (fun h => clean (.inl h)) _ _ _ ?_ h
  intro e hm eq hs
  obtain ⟨k,hk,hkj,ek⟩ := Merkle.earlier_root (fun h => clean (.inr h))
    (i := j) (by omega) off hm (hs pos) (by
      rw [he,eq,hr]
      simp only [request,previous,ite_eq_right (Nat.ne_of_gt hp),Merkle.root_window])
  exact ⟨k,hk,by omega,ek⟩

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset Deferred
open Samples (Position)
open Wire (Answers Front)
open OpeningDraw (start ceilingRows)
open Table (rest Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {l : Fin 3} {L : Log} {i : Nat} {f : Front} {a : Answers}

theorem shaped_row (L : Log) (f : Front) (p : Position l)
    (h : Rows.shape l (Rows.atRow L f p)) :
    Merkle.rowAt L (Roots.height l) (Roots.root f l) p.val = some (Rows.atRow L f p) := by
  unfold Rows.atRow at h ⊢
  cases he : Merkle.rowAt L (Roots.height l) (Roots.root f l) p.val with
  | none => simp [he,Rows.shape] at h; omega
  | some r => rfl

theorem prefix_bytes (clean : ¬ Merkle.Bad L)
    (hist : History (L.take i) (request f a (start l)) (past f a (start l))) (p : Position l)
    (h : Rows.shape l (Rows.atRow L f p) ∨ Rows.shape l (Rows.atRow (rest keys (L.take i)) f p)) :
    Rows.atRow (rest keys (L.take i)) f p = Rows.atRow L f p := by
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  have sub : (rest keys (L.take i)).Sublist L :=
    List.filter_sublist.trans (List.take_sublist _ _)
  have size := (root_data f l).2.2.2.2.1
  rcases h with left | right
  · have old := prior_row clean hist _ (shaped_row L f p left)
    have hit := transfer_row (uniq.sublist (sub.map _))
      (fun e he hs => List.mem_filter.mpr ⟨he,decide_eq_true fun h => hs (key_size h)⟩)
      _ _ _ (by rw [left.1]; exact size) old
    unfold Rows.atRow at *
    rw [hit]; rfl
  · have hit := transfer_row uniq (fun _ he _ => sub.subset he) _ _ _
      (by rw [right.1]; exact size) (shaped_row _ _ _ right)
    unfold Rows.atRow at *
    rw [hit]; rfl

def agreements (l : Fin 3) (u : Assignment keys) (R : Log) (f : Front) (a : Answers)
    (T : E2[X]) : Finset (Position l) :=
  univ.filter fun p => Rows.shape l (Rows.atRow R f p) ∧
    RowFold.folded l (RowFold.wireRounds f a l) (point l u p) (RowFold.payload R f p) =
      T.eval (algebraMap K E2 (wK (point l u p)))

theorem prefix_agreement (clean : ¬ Merkle.Bad L)
    (hist : History (L.take i) (request f a (start l)) (past f a (start l)))
    (u : Assignment keys) (T : E2[X]) :
    agreements l u (rest keys (L.take i)) f a T = agreements l u L f a T := by
  apply Finset.ext
  intro p
  unfold agreements
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,RowFold.payload]
  constructor
  · intro h
    rw [← prefix_bytes clean hist p (.inr h.1)]
    exact h
  · intro h
    rw [prefix_bytes clean hist p (.inl h.1)]
    exact h

def indices {l : Fin 3} (A : Finset (Position l)) : Finset Nat := A.image Fin.val

theorem large_coverage {p : Proof} {v : Nat → Nat → K} (u : Assignment keys)
    (hd : ¬ crowded (Table.complete L u))
    (large : ceilingRows l < (indices (agreements l (Table.complete L u) L f a (Basis.rowTarget l p v))).card) :
    Coverage l p L f a v (blockAt l (projected L u)) := by
  have hn : Rows.quota l + 26 ≤ ceilingRows l + 1 := by fin_cases l <;> decide
  refine point_coverage u (List.prefix_refl L) (sparse hd l)
    (agreements l (Table.complete L u) L f a (Basis.rowTarget l p v))
    (hn.trans (Nat.le_trans large card_image_le)) ?_
  exact fun _ h => (mem_filter.mp h).2

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X LeanVM.Parameters Finset Deferred
open Table (rest Assignment complete)
open OpeningDraw (start ceilingRows)
open Wire (Answers Front)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The selected set must be reproducible without the current response.
Equality is required only on the accepted execution being analyzed. -/
theorem coverage_or_hit {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    {l : Fin 3} {v : Nat → Nat → K}
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (complete L u))
    (rule : Sites) (i : Nat) (hi : i < L.length)
    (eq : L[i].1 = request f a (start l))
    (fixed : rule l (rest keys (L.take i)) (past f a (start l)) L[i].1 =
      indices (agreements l (complete L u) (rest keys (L.take i)) f a (Basis.rowTarget l p v)))
    (opened : Inside l a (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v)))) :
    Coverage l p L f a v (blockAt l (projected L u)) ∨
    Hit (openingPlan rule) 0 (rest keys L) := by
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  have nd : ¬ FullBad L := fun h => clean (.inl h)
  have hist := past_history nd seed cap (verified_trace ok hd rep) (start l)
    (by omega) i hi eq i le_rfl
  rw [prefix_agreement clean hist] at fixed
  by_cases small : (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v))).card ≤
      ceilingRows l
  · right
    apply escape_rest
    refine ⟨nd,vk,c,p,f,a,l,i,hi,ok,hd,rep,eq,?_⟩
    dsimp only [restricted]
    rw [fixed]
    exact ⟨small,opened⟩
  · exact Or.inl (large_coverage u good (lt_of_not_ge small))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset
open Lvm6.Balanced.Basis Merkle
open Wire (Front)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def targetStep (l : Fin 3) : Nat := if l = 0 then 252 else if l = 1 then 305 else 356


def diskIndex : Source → Nat
  | .disk j => j+1
  | _ => 0

theorem target_layout (l : Fin 3) :
    0 < targetStep l ∧ targetStep l < 358 ∧ targetStep l ≤ OpeningDraw.start l ∧
    tapeWords l ≤ replayWords (targetStep l) ∧
    ((layout.drop (replayOffset (targetStep l))).take (tapeWords l)).map diskIndex =
      List.range' (tapeStart l+1) (tapeWords l) := by
  rw [← prefixWords_eq]
  fin_cases l <;> decide +kernel

theorem disk_slot (l : Fin 3) {j : Nat} (hj : j < tapeWords l) :
    layout[replayOffset (targetStep l) + j]? = some (.disk (tapeStart l+j)) := by
  have he := congrArg (fun xs : List Nat => xs[j]?) (target_layout l).2.2.2.2
  simp only [List.getElem?_map,List.getElem?_take_of_lt hj,List.getElem?_drop,
    List.getElem?_range' hj] at he
  cases h : layout[replayOffset (targetStep l)+j]? with
  | none => rw [h] at he; contradiction
  | some x =>
    rw [h,Option.map_some] at he
    cases x <;> simp [diskIndex] at he ⊢ <;> omega

theorem target_word {vk c : Digest} {p : Proof} {f : Front} (hd : Wire.decode vk c p = some f)
    (l : Fin 3) {j : Nat} (hj : j < tapeWords l) :
    (packBytes (f.msgs[targetStep l]?.getD .empty).data.toList).getD j 0 =
      (packBytes (p.data.toList.drop 3)).getD (tapeStart l+j) 0 := by
  have lay := decoded_layout hd
  obtain ⟨pos,lt,_,size,_⟩ := target_layout l
  have hi := (replayOffset_mono lt).trans lay.total
  rw [replayOffset_succ] at hi
  have sz : (expandFront p).size = 14200 := by
    change (wordsBytes (layout.map (replayValue p))).toArray.size = _
    rw [List.size_toArray,wordsBytes_length,List.length_map,layout_length]
  rw [lay.slices _ pos lt,← decoded_raw hd,extract_words _ (by omega) (hj.trans_le size)]
  rw [expandFront,bArr, List.toList_toArray,packBytes_wordsBytes,List.getD_eq_getElem?_getD,
    List.getElem?_map,disk_slot l hj]
  rfl

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Finset
open Lvm6.Balanced.Basis RowFold
open Wire (Answers Front bytes)
open OpeningDraw (start)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

structure View (n : Nat) (f : Front) (a : Answers) (g : Front) (b : Answers) : Prop where
  prior : past f a n = past g b n
  key : request f a n = request g b n

variable {n : Nat} {f g : Front} {a b : Answers} {l : Fin 3}

theorem past_eq {j : Nat} (h : past f a n = past g b n) (lt : j < n) :
    request f a j = request g b j ∧ ans a j = ans b j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [past,past,List.cons.injEq,Prod.mk.injEq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|e
    · exact h.1
    · exact ih h.2 e

theorem View.bytes_eq (h : View n f a g b) {j : Nat} (le : j ≤ n) :
    f.msgs[j]?.getD .empty = g.msgs[j]?.getD .empty := by
  have eq : request f a j = request g b j := by
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact h.key
    · exact (past_eq h.prior lt).1
  have prev : previous a j = previous b j := by
    by_cases hj : j = 0
    · simp [previous,hj]
    · simp only [previous,ite_eq_right hj,(past_eq h.prior (show j-1 < n by omega)).2]
  rw [request,request,prev] at eq
  have he := congrArg ByteArray.data eq
  rw [ByteArray.data_append,ByteArray.data_append] at he
  have ht := congrArg Array.toList he
  rw [Array.toList_append,Array.toList_append,List.append_cancel_left_eq] at ht
  exact ByteArray.ext (Array.toList_inj.mp ht)

theorem View.root_eq (h : View (start l) f a g b) : Roots.root f l = Roots.root g l := by
  rw [(root_data f l).2.2.2.2.2,(root_data g l).2.2.2.2.2,
    h.bytes_eq (root_data f l).2.1.le]

def roundSlots (l : Fin 3) : List (Nat × Nat) :=
  if l = 0 then [(220,0),(228,1),(235,1),(241,1),(246,1),(250,1)]
  else if l = 1 then [(288,0),(294,1),(299,1),(303,1)]
  else [(339,0),(345,1),(350,1),(354,1)]

def roundAt (f : Front) (a : Answers) (s : Nat × Nat) : RndF :=
  ⟨Wire.msg f s.1 s.2,Wire.msg f s.1 (s.2+1),Wire.msg f s.1 (s.2+2),
    Wire.msg f s.1 (s.2+3),Wire.draw a s.1,Wire.draw a (s.1+1)⟩

theorem wire_slots (l : Fin 3) (f : Front) (a : Answers) :
    wireRounds f a l = (roundSlots l).map (roundAt f a) := by fin_cases l <;> rfl

theorem slot_before (l : Fin 3) : ∀ s ∈ roundSlots l, s.1+1 < start l := by
  fin_cases l <;> decide

theorem View.rounds_eq (h : View (start l) f a g b) :
    wireRounds f a l = wireRounds g b l := by
  rw [wire_slots,wire_slots]
  refine List.map_congr_left fun s hs => ?_
  have hb := slot_before l s hs
  have ha := (past_eq h.prior hb).2
  have hc := (past_eq h.prior (show s.1 < start l by omega)).2
  unfold ans at ha hc
  simp only [roundAt,Wire.msg,Wire.draw,ha,hc,h.bytes_eq (show s.1 ≤ start l by omega)]

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset
open Lvm6.Balanced.Basis RowFold
open Wire (Answers Front)
open OpeningDraw (start)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

abbrev Input := Nat → Nat → K

def SameLow (l : Fin 3) (v w : Input) : Prop :=
  ∀ j < lowCount l, v (2*(j%16)) (j/16) = w (2*(j%16)) (j/16) ∧
    v (2*(j%16)+1) (j/16) = w (2*(j%16)+1) (j/16)

theorem top_low (v w : Input) : SameLow 2 v w := by
  intro j hj
  exact False.elim (Nat.not_lt_zero j hj)

variable {f g : Front} {a b : Answers} {l : Fin 3} {p q : Proof} {vk c vk' c' : Digest}

theorem View.word_eq (h : View (start l) f a g b) (hd : Wire.decode vk c p = some f)
    (he : Wire.decode vk' c' q = some g) {j : Nat} (hj : j < tapeWords l) :
    (packBytes (p.data.toList.drop 3)).getD (tapeStart l+j) 0 =
    (packBytes (q.data.toList.drop 3)).getD (tapeStart l+j) 0 := by
  rw [← target_word hd l hj,← target_word he l hj,h.bytes_eq (target_layout l).2.2.1]

theorem View.target_eq (h : View (start l) f a g b) (hd : Wire.decode vk c p = some f)
    (he : Wire.decode vk' c' q = some g) {v w : Input} (lo : SameLow l v w) :
    rowTarget l p v = rowTarget l q w := by
  unfold rowTarget message
  refine sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  have eq : inputCoeff l p v j = inputCoeff l q w j := by
    by_cases small : j < lowCount l
    · simp only [inputCoeff,ite_eq_left small,(lo j small).1,(lo j small).2]
    · have layout := (input_layout l).2.1
      have u := h.word_eq hd he (show 2*(j-lowCount l) < tapeWords l by omega)
      have t := h.word_eq hd he (show 2*(j-lowCount l)+1 < tapeWords l by omega)
      simp only [inputCoeff,ite_eq_right small,tapePair,Nat.add_assoc,u,t]
  rw [eq]

theorem View.agreement_eq (h : View (start l) f a g b) (hd : Wire.decode vk c p = some f)
    (he : Wire.decode vk' c' q = some g) {v w : Input} (lo : SameLow l v w)
    (u : Assignment keys) (R : Log) :
    agreements l u R f a (rowTarget l p v) = agreements l u R g b (rowTarget l q w) := by
  apply Finset.ext
  intro x
  unfold agreements
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [RowFold.payload,Rows.atRow,h.root_eq,h.rounds_eq,h.target_eq hd he lo]

structure Transcript where
  vk : Digest
  c : Digest
  p : Proof
  f : Front
  a : Answers
  decoded : Wire.decode vk c p = some f

def Represents (l : Fin 3) (t : Log) (q : ByteArray) (x : Transcript) : Prop :=
  past x.f x.a (start l) = t ∧ request x.f x.a (start l) = q

abbrev LowRule := Fin 3 → Log → Log → ByteArray → Input

def sitesFor (u : Assignment keys) (low : LowRule) : Sites := fun l R t q =>
  if h : ∃ x, Represents l t q x then
    let x := h.choose
    indices (agreements l u R x.f x.a (rowTarget l x.p (low l R t q)))
  else ∅

theorem sites_fixed (hd : Wire.decode vk c p = some f) (a : Answers)
    (u : Assignment keys) (low : LowRule) (l : Fin 3) (R : Log) {v : Input}
    (lo : SameLow l (low l R (past f a (start l)) (request f a (start l))) v) :
    sitesFor u low l R (past f a (start l)) (request f a (start l)) =
      indices (agreements l u R f a (rowTarget l p v)) := by
  have h : ∃ x, Represents l (past f a (start l)) (request f a (start l)) x :=
    ⟨⟨vk,c,p,f,a,hd⟩,rfl,rfl⟩
  have ve : View (start l) h.choose.f h.choose.a f a := ⟨h.choose_spec.1,h.choose_spec.2⟩
  rw [sitesFor,dite_eq_left h]
  exact congrArg indices (ve.agreement_eq h.choose.decoded hd lo u R)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X LeanVM.Parameters Finset Deferred
open Table (rest Assignment complete)
open OpeningDraw (start)
open Wire (Answers Front)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}

theorem coverage_of_low (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (complete L u))
    (low : LowRule) (l : Fin 3) (v : Input)
    (fixed : ∀ i, ∀ hi : i < L.length, L[i].1 = request f a (start l) →
      SameLow l (low l (rest keys (L.take i)) (past f a (start l)) L[i].1) v)
    (opened : Inside l a (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v)))) :
    Coverage l p L f a v (blockAt l (projected L u)) ∨
    Hit (openingPlan (sitesFor (complete L u) low)) 0 (rest keys L) := by
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (verified_trace ok hd rep (start l) (by omega)).1
  have eq : L[i].1 = request f a (start l) := congrArg Prod.fst he
  refine coverage_or_hit clean ok hd rep u good _ i hi eq ?_ opened
  have hv := fixed i hi eq
  rw [eq] at hv ⊢
  exact sites_fixed hd a _ low l _ hv

theorem top_coverage (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (complete L u))
    (low : LowRule)
    (opened : Inside 2 a (indices (agreements 2 (complete L u) L f a
      (Basis.rowTarget 2 p (fun _ _ => 0))))) :
    Coverage 2 p L f a (fun _ _ => 0) (projected L u).2.2 ∨
    Hit (openingPlan (sitesFor (complete L u) low)) 0 (rest keys L) :=
  coverage_of_low clean ok hd rep u good low 2 _ (fun _ _ _ => top_low _ _) opened

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Wire
open Merkle (replay chain_hit leaves_hit path_hit Covered opened_leaf)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log}

/-- Sampling directly from the oracle log does not require the machine
tape length precondition. A missing group cannot produce an opening. -/
def LoggedSample (L : Log) (root : Digest) (l : Fin 3) (j : Nat) (r : Nat × ByteArray) :=
  ∃ h : j < 2^Roots.height l, Basis.logged (l := l) L ⟨j,h⟩ = some r.1 ∧
    r.2.size = Roots.width l ∧
    xLeafBytesG (Roots.height l) 0 L [root] j =
      some (xQb ((ByteArray.empty.push l.val.toUInt8) ++ r.2))

theorem logged_samples (l : Fin 3) (rs : Wire.Rows) (done : Opened → OProg Bool)
    (js : List Nat) (out : Opened) (root : Digest)
    (ok : ∀ j ∈ js, ∀ row, rs.lookup j = some row →
      j < 2^Roots.height l ∧ row.size = Roots.width l ∧
      xLeafBytesG (Roots.height l) 0 L [root] j =
        some (xQb ((ByteArray.empty.push l.val.toUInt8) ++ row)))
    (h : (Wire.domain l.val rs done js out).runLog L = some true) :
    ∃ ys, (done (out.reverse ++ ys)).runLog L = some true ∧ List.Forall₂ (LoggedSample L root l) js ys := by
  induction js generalizing out with
  | nil => exact ⟨[],by simpa [Wire.domain] using h,.nil⟩
  | cons j js ih =>
    rw [Wire.domain] at h
    cases he : rs.lookup j with
    | none => simp [he,OProg.runLog] at h
    | some row =>
      simp only [he,OProg.runLog,Option.bind_eq_some_iff] at h
      obtain ⟨d,hd,tail⟩ := h
      obtain ⟨ys,hy,hs⟩ := ih _ (fun k hk => ok k (List.mem_cons_of_mem _ hk)) tail
      obtain ⟨lt,sz,leaf⟩ := ok j List.mem_cons_self _ he
      refine ⟨(le (bytes d.2) (8*(j%4)) 8,row)::ys,by simpa using hy,
        .cons ⟨lt,?_,sz,leaf⟩ hs⟩
      change DomainLog.lookup L l.val (j/4) = some d at hd
      rw [Basis.logged,hd]
      rfl

theorem logged_level (b : Proof) (unique : (L.map Prod.snd).Nodup)
    (a : Answers) (l : Fin 3) (off : Nat) (root : Digest) (done : Nat → Opened → OProg Bool)
    (h : (Wire.level b a l.val (OpeningDraw.start l) (Roots.height l)
      (OpeningDraw.draws l) (Roots.width l) off root done).runLog L = some true) :
    ∃ o ys, (done o ys).runLog L = some true ∧
      List.Forall₂ (LoggedSample L root l)
        (positions a (OpeningDraw.start l) (Roots.height l) (OpeningDraw.draws l)) ys := by
  unfold Wire.level at h
  obtain ⟨u,ns,rs,hp,hl⟩ := leaves_hit _ _ _ _ _ _ _ _ (by simp [Merkle.linked]) h
  obtain ⟨o,hr,hc⟩ := path_hit unique _ _ _ _ _ _ hp
  refine ⟨o,logged_samples l rs (done o) _ [] root ?_ hr⟩
  intro j hm row he
  have hj : j < 2^Roots.height l := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
    exact Nat.mod_lt _ (by positivity)
  have hc' : Covered L j 0 (xDescend L (Roots.height l) root j) ns := by simpa using hc j 0
  exact ⟨hj,opened_leaf unique hl hc' he hj⟩

def Openings (L : Log) (f : Front) (a : Answers) (l : Fin 3) (xs : Opened) :=
  List.Forall₂ (LoggedSample L (Roots.root f l) l)
    (positions a (OpeningDraw.start l) (Roots.height l) (OpeningDraw.draws l)) xs

theorem accepted_openings {vk c : Digest} {b : Proof} {f : Front} {a : Answers}
    (unique : (L.map Prod.snd).Nodup) (hd : decode vk c b = some f)
    (rep : replay L f 358 0 .empty #[] = some a)
    (h : (verify decision vk c b).runLog L = some true) :
    ∃ x y z, decision f a x y z = true ∧ Openings L f a 0 x ∧ Openings L f a 1 y ∧
      Openings L f a 2 z := by
  rw [verify,hd] at h
  obtain ⟨a',ha,_,h0⟩ := chain_hit _ _ _ _ _ _ h
  obtain rfl := Option.some.inj (rep.symm.trans ha)
  obtain ⟨o,r,h1,hr⟩ := logged_level b unique _ 0 _ _ _ h0
  obtain ⟨u,s,h2,hs⟩ := logged_level b unique _ 1 _ _ _ h1
  obtain ⟨v,t,h3,ht⟩ := logged_level b unique _ 2 _ _ _ h2
  exact ⟨r,s,t,(Bool.and_eq_true_iff.mp (Option.some.inj h3)).2,hr,hs,ht⟩

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open Wire (Answers Front Opened)
open Table (Assignment)
open OpeningDraw (start draws)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {f : Front} {a : Answers} {l : Fin 3}

theorem sample_bytes {j : Nat} {r : Nat × ByteArray}
    (hs : LoggedSample L (Roots.root f l) l j r) (u : Assignment keys) :
    ∃ hj : j < 2^Roots.height l,
      Rows.shape l (Rows.atRow L f (l := l) ⟨j,hj⟩) ∧
      RowFold.payload L f (l := l) ⟨j,hj⟩ = r.2 ∧
      point l (Table.complete L u) ⟨j,hj⟩ = toWord r.1 := by
  obtain ⟨hj,hx,sz,leaf⟩ := hs
  have eq : Rows.atRow L f (l := l) ⟨j,hj⟩ =
      xQb ((ByteArray.empty.push l.val.toUInt8) ++ r.2) := by
    simp only [xLeafBytesG,Nat.sub_zero,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,
      List.getElem?_cons_zero,Option.bind_some] at leaf
    unfold Rows.atRow Merkle.rowAt
    rw [leaf]
    rfl
  have head : xQb ((ByteArray.empty.push l.val.toUInt8) ++ r.2) =
      l.val.toUInt8 :: r.2.data.toList := by simp [xQb,ByteArray.data_append]
  refine ⟨hj,?_,?_,?_⟩
  · rw [eq]
    refine ⟨?_,Rows.tag_word l r.2⟩
    rw [head,List.length_cons,Array.length_toList,Nat.add_comm]
    exact congrArg (1+·) sz
  · rw [RowFold.payload,eq,head,List.drop_succ_cons,List.drop_zero,Array.toArray_toList]
  · rw [← point_logged u _ (by rw [hx]; rfl),Basis.loggedX,hx]
    rfl

def Matches (l : Fin 3) (f : Front) (a : Answers) (T : E2[X]) (r : Nat × ByteArray) :=
  RowFold.folded l (RowFold.wireRounds f a l) (toWord r.1) r.2 =
    T.eval (algebraMap K E2 (wK (toWord r.1)))

theorem paired_entry {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, P x y := by
  induction h with
  | nil => simp at hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl|ht
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨y,hy,hxy⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,hxy⟩

theorem inside_logged {xs : Opened} (hx : Openings L f a l xs)
    (u : Assignment keys) (T : E2[X]) (ok : ∀ r ∈ xs, Matches l f a T r) :
    Inside l a (indices (agreements l (Table.complete L u) L f a T)) := by
  intro j hj
  obtain ⟨r,hr,hs⟩ := paired_entry hx hj
  obtain ⟨lt,shape,pl,pt⟩ := sample_bytes hs u
  refine mem_image.mpr ⟨⟨j,lt⟩,mem_filter.mpr ⟨mem_univ _,shape,?_⟩,rfl⟩
  rw [pt,pl]
  exact ok r hr

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open Wire (Answers Front Opened)
open Table (Assignment)
open OpeningDraw (start draws)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {f : Front} {a : Answers} {x y z : Opened}

def finalValue (f : Front) (t : FE2) : FE2 :=
  Wire.contract ((Wire.factors t).take 9) ((List.range 260).map (Wire.msg f 356)).toArray

def lastChecks (f : Front) (a : Answers) : List Wire.Check :=
  (Wire.rounds f a 4 (Wire.samples f a 305 4 335 6)
    [(339,0,0,0),(345,1,341,1),(350,1,347,1),(354,1,352,1)]).2

theorem final_checks (ok : Wire.decision f a x y z = true) :
    ∀ c ∈ lastChecks f a ++ Wire.rowChecks 2 (RowFold.wireRounds f a 2) z,
      c.y = finalValue f c.z := by
  unfold Wire.decision at ok
  cases he : Wire.front f a with
  | none => rw [he] at ok; contradiction
  | some base =>
    simp only [he,Id.run,pure,Bool.and_eq_true_iff] at ok
    have h : ((lastChecks f a ++ Wire.rowChecks 2 (RowFold.wireRounds f a 2) z).all
        fun c => c.y == finalValue f c.z) = true := ok.1
    exact fun c hc => eq_of_beq (List.all_eq_true.mp h c hc)

theorem final_row (ok : Wire.decision f a x y z = true) (r : Nat × ByteArray) (hr : r ∈ z) :
    RowFold.folded 2 (RowFold.wireRounds f a 2) (toWord r.1) r.2 =
      (finalValue f (RowFold.pointF (toWord r.1))).toE2 := by
  have hh := final_checks ok _ (List.mem_append_right _ (List.mem_map_of_mem
    (f := fun t : Nat × ByteArray =>
      let v := FE2.ofK ⟨t.1.toUInt64⟩
      (⟨v,[],foldRowFB v (RowFold.wireRounds f a 2).length
        (RowFold.wireRounds f a 2) (Wire.lane 2 t.2) 0⟩ : Wire.Check)) hr))
  exact congrArg FE2.toE2 hh

def FinalEval (f : Front) (p : Proof) : Prop :=
  ∀ w : Word, (finalValue f (RowFold.pointF w)).toE2 =
    (Basis.rowTarget 2 p (fun _ _ => 0)).eval (algebraMap K E2 (wK w))

theorem verified_top {vk c : Digest} {p : Proof}
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (Table.complete L u))
    (low : LowRule) (eval : FinalEval f p) :
    Deferred.Coverage 2 p L f a (fun _ _ => 0) (projected L u).2.2 ∨
    Hit (openingPlan (sitesFor (Table.complete L u) low)) 0 (Table.rest keys L) := by
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  obtain ⟨x,y,z,dec,_,_,hz⟩ := accepted_openings uniq hd rep ok
  refine top_coverage clean ok hd rep u good low (inside_logged hz u _ ?_)
  exact fun r hr => (final_row dec r hr).trans (eval _)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Finset
open Lvm6.Balanced.Basis RowFold Merkle
open Wire (Front)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {vk c : Digest} {p : Proof} {f : Front}

theorem target_size (hd : Wire.decode vk c p = some f) (l : Fin 3) :
    8 * tapeWords l ≤ (f.msgs[targetStep l]?.getD .empty).size := by
  have lay := decoded_layout hd
  obtain ⟨pos,lt,_,size,_⟩ := target_layout l
  have hi := (replayOffset_mono lt).trans lay.total
  rw [replayOffset_succ] at hi
  have sz : (expandFront p).size = 14200 := by
    change (wordsBytes (layout.map (replayValue p))).toArray.size = _
    rw [List.size_toArray,wordsBytes_length,List.length_map,layout_length]
  rw [lay.slices _ pos lt,← decoded_raw hd,extract_size _ (by omega)]
  omega

theorem target_value (hd : Wire.decode vk c p = some f) (l : Fin 3)
    {j : Nat} (hj : 2*j+1 < tapeWords l) :
    (Wire.msg f (targetStep l) j).toE2 = tapePair p (tapeStart l+2*j) := by
  have sz := target_size hd l
  have lo := target_word hd l (show 2*j < tapeWords l by omega)
  have hi := target_word hd l hj
  change words (f.msgs[targetStep l]?.getD .empty) (2*j) = _ at lo
  change words (f.msgs[targetStep l]?.getD .empty) (2*j+1) = _ at hi
  rw [Wire.msg,tapePair,Nat.add_assoc,← lo,← hi]
  simp only [FE2.toE2,fe2At]
  rw [word_at _ (2*j) (by omega),word_at _ (2*j+1) (by omega),
    show 8*(2*j) = 16*j by omega,show 8*(2*j+1) = 16*j+8 by omega]

theorem top_value (hd : Wire.decode vk c p = some f) {j : Nat} (hj : j < 260) :
    (Wire.msg f 356 j).toE2 = inputCoeff 2 p (fun _ _ => 0) j := by
  have ht := target_value hd 2 (j := j) (by change 2*j+1 < 520; omega)
  exact ht

theorem top_array (hd : Wire.decode vk c p = some f) (j : Nat) :
    (((List.range 260).map (Wire.msg f 356)).toArray[j]?.getD 0).toE2 =
      if j < 260 then inputCoeff 2 p (fun _ _ => 0) j else 0 := by
  rw [List.getElem?_toArray,List.getElem?_map]
  by_cases hj : j < 260
  · rw [List.getElem?_range hj,Option.map_some,Option.getD_some,ite_eq_left hj]
    exact top_value hd hj
  · rw [List.getElem?_eq_none (by simp; omega),Option.map_none,Option.getD_none,ite_eq_right hj]
    rfl

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def pairAt (s : Array FE2) (w : FE2) (j : Nat) :=
  s[2*j]?.getD 0 + m2B w (s[2*j+1]?.getD 0)

def shrink (s : Array FE2) (w : FE2) : Array FE2 :=
  (List.range' 0 ((s.size+1)/2)).foldl (fun t i => t.push (pairAt s w i))
    (Array.emptyWithCapacity ((s.size+1)/2))

theorem contract_fold (ws : List FE2) (s : Array FE2) :
    Wire.contract ws s = (ws.foldl shrink s)[0]?.getD 0 := by
  simp only [Wire.contract,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  rfl

theorem build_array (n cap : Nat) (f : Nat → FE2) :
    (List.range' 0 n).foldl (fun t i => t.push (f i)) (Array.emptyWithCapacity cap) =
      ((List.range n).map f).toArray := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      Nat.zero_add,List.range_succ,List.map_append,List.map_singleton]
    simp

theorem shrink_get (s : Array FE2) (w : FE2) (j : Nat) :
    ((shrink s w)[j]?.getD 0).toE2 =
      (s[2*j]?.getD 0).toE2 + w.toE2 * (s[2*j+1]?.getD 0).toE2 := by
  rw [shrink,build_array,List.getElem?_toArray,List.getElem?_map]
  by_cases hj : j < (s.size+1)/2
  · rw [List.getElem?_range hj,Option.map_some,Option.getD_some,pairAt,m2B_mul,
      toE2_add',toE2_mul']
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega),
      Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
    simp

def collapse : List FE2 → (Nat → E2) → Nat → E2
  | [], v => v
  | w::ws, v => collapse ws fun j => v (2*j) + w.toE2 * v (2*j+1)

theorem contract_collapse (ws : List FE2) (s : Array FE2) :
    (Wire.contract ws s).toE2 = collapse ws (fun j => (s[j]?.getD 0).toE2) 0 := by
  rw [contract_fold]
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih,collapse]
    simp only [shrink_get]

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Finset
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def bitWeight (ws : List FE2) (j : Nat) : E2 :=
  ∏ i ∈ range ws.length, if j.testBit i then (ws.getD i 0).toE2 else 1

theorem weight_cons (w : FE2) (ws : List FE2) (j : Nat) :
    bitWeight (w::ws) j =
      (if j%2 = 1 then w.toE2 else 1) * bitWeight ws (j/2) := by
  rw [bitWeight,List.length_cons,prod_range_succ',bitWeight]
  simp [Nat.testBit_succ,Nat.testBit_zero,List.getD_eq_getElem?_getD,mul_comm]

theorem pair_sum (n : Nat) (f : Nat → E2) :
    (∑ j ∈ range (2*n), f j) = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

theorem collapse_sum (ws : List FE2) (v : Nat → E2) :
    collapse ws v 0 = ∑ j ∈ range (2^ws.length), v j * bitWeight ws j := by
  induction ws generalizing v with
  | nil => simp [collapse,bitWeight]
  | cons w ws ih =>
    rw [collapse,ih,List.length_cons,pow_succ',pair_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [weight_cons,weight_cons,show 2*j%2 = 0 by omega,show (2*j+1)%2 = 1 by omega,
      show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega]
    simp only [zero_ne_one,ite_false,ite_true,one_mul]
    ring

theorem contract_sum (ws : List FE2) (s : Array FE2) :
    (Wire.contract ws s).toE2 =
      ∑ j ∈ range (2^ws.length), (s[j]?.getD 0).toE2 * bitWeight ws j := by
  rw [contract_collapse,collapse_sum]

end
end Lvm6.Balanced.Adaptive
