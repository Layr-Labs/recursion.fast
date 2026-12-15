-- End-to-end `CertificateR` for `081-43L-23` (`P17` fallback + compact `M = 22` Shape B,
-- `43` lanes, `W = h42`, `ht = [26, 25, 23]`, `q = [21, 16, 14]`, `tail = 0`) over bipartite 224-bit `Lvm.Bip` + tag-0
-- 228-bit P17 (`εFSBip ≤ 2^-128`, `εIB = 2047·2^-139`, `progCap ≤ 2^20`, `fuel = 2^48 + 8192·t`).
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
open Lvm.Bip (BadBip ExBip VBip μBip εFSBip logicalAnswerBip nodup_snd_of_not_badBip
  nodup_logicalBip_of_not_badBip muBip_lt_one final_good_bip final_law_bip
  kstate_of_kcert_bip εFSBip_le_128)
open Lvm6.BipBridge (mode3 rowsBBip notStateHit_of_notBadBip front_histB_bip exBip_runB
  VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 leafShapesOK_scheme3 g6_of_avail3_bip)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal

theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExBip (schemeBU Φ vk P₂' ok₂') (fun _ => .bip224) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ BadBip L) (hp : Lvm6.Subfield32.Deployed.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 22)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h)
    (hgw : Lvm6.Subfield32.Deployed.GWB cl h) :
    Inv (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M ∧
      (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBC Lvm6.CombinedCert.descBcC (extractorInput c π L)).M
        (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  have hNodup : (L.map logicalAnswerBip).Nodup := nodup_logicalBip_of_not_badBip hBad
  obtain ⟨hc, hcm, hfor⟩ := front_histB_bip Φ vk P₂' ok₂' (nodup_snd_of_not_badBip hBad) hF hQ hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC (c := c) hNodup hπ hexp hM hDom.2.1 hDom.2.2
    (notStateHit_of_notBadBip hBad)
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
  have hRows : RowsDB (fillStBC c π L).M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBBip i L (XB.capB raw i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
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
  have hSeg : Lvm6.Subfield32.XB.FrontSegB (fillStBC c π L).M h :=
    Lvm6.Subfield32.XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (c := c) hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor f1 m5 hr he)
  have hN := Lvm6.Subfield32.XB.n0_eqB hfor h1
  rw [hN] at hs
  have hsz : 2 ^ 35 ≤ (fillStBC c π L).M.size := by
    simp only [fillStBC, frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hMach := Lvm6.Subfield32.XB.mach_ofB (extractorInput c π L).toArray FDep XGB.cellsOK (fillStBC c π L) f3 hsz _ _
    (Lvm6.Subfield32.XB.frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ :=
    Lvm6.Subfield32.XB.chainDB _ (Lvm6.Subfield32.Desc.LvB FDep) 86 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz)
  rw [Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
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
    (hok : ok₂ vk c x = true) (hE : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c
      (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, pB, hlen, hS, hTG, hA⟩ := hE
  obtain ⟨hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB Lvm6.CombinedWire.VSBcompact vk c (hdrView P17B x) q hc hvk hb hx ⟨pB, hlen, hS, hTG, hA⟩

private theorem εIB_add_εL6_lt_one : Params17BS.εIB + εL6 < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB, εL6]
  norm_num

set_option maxRecDepth 4000 in
/-- Abstracted over `P` so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk)) :=
  kcertOfInv (S := schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (εI := Params17BS.εIB) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
    SI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εIB_add_εL6_lt_one
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ Lvm6.CombinedCert.extractB_compact hB vk
      ((ok_schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))

theorem ext_of_avail_compactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (vk : Digest)
    (L : Log) (c : Digest) (raw : Proof) (x : List UInt8) (h : List Ev) (hb : isB raw = true)
    (hμ : μBip mode3 (K3 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk (Lvm6.CombinedCert.KBcompactG P SI hF hB vk)) L < 1)
    (hacc : (VBip (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3 c raw).runLog L = some true)
    (hE : ExBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .bip224) (fun _ x h => (x, h)) c raw L = some (x, h)) :
    Lvm6.Subfield32.Deployed.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 22 ∧
      (∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h) ∧
      Lvm6.Subfield32.Deployed.GWB cl h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ :=
    final_good_bip (S := scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3 _
      (leafShapesOK_scheme3 (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF)
      L c raw hμ hacc
  have hFB : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
    fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  have hE3 := (ExBip3_on (V.Φ6 V.base6 hB) vk P (ok₂ vk) hFB
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = true := by
    rw [(exBip_runB _ _ _ _ hE).1, isBH_take raw 824 (by decide)]; exact hb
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
        (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : QLenAll P)
    (hRep : ∀ (hB : V.staticOk6 V.base6 = true) vk L c π,
      (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true →
      π.size ∈ sizesBC ∧
        ∃ front raw : Proof,
          expandFront π = some front ∧
          isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
          FrontMatches front raw ∧
          (VBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .bip224) c raw).runLog L = some true) :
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
      set K := K3 hg Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KBc
      have hε : εFSBip K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
        refine εFSBip_le_128 K ?_
        have he1 : K.ε = 0 := by
          show max (K0 hg Lvm6.CombinedWire.VSBcompact vk).ε KBc.ε = 0
          rw [K0_ε_eq hg Lvm6.CombinedWire.VSBcompact vk, show KBc.ε = 0 from rfl, max_self]
        have he2 : K.εB = Params17BS.εIB := by
          show max (K0 hg Lvm6.CombinedWire.VSBcompact vk).εB KBc.εB = _
          rw [K0_εB_eq hg Lvm6.CombinedWire.VSBcompact vk, show KBc.εB = Params17BS.εIB + 0 from rfl,
            add_zero, max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast [εI6, Params17BS.εIB]; norm_num)]
          exact add_zero _
        rw [he1, he2, zero_add]
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      have hNoFS := noMerkleFS_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) hF
      have hLeaf := leafShapesOK_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) hF
      change KS (Rel ((submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).acc vk))
        ((submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).V vk)
        (submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).E
        (submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).ε
        (submissionOf (VScU3 Lvm6.CombinedWire.VSBcompact) EX extX).qV
      rw [submissionOf_acc, submissionOf_ε]
      have k := (KState.congr (kstate_of_kcert_bip mode3 K hNoFS hLeaf)
        (V' := Vwith (VScU3 Lvm6.CombinedWire.VSBcompact) vk) (E' := EX) (by
        intro L c π hl hμ hacc
        cases hS : isS π
        · left
          obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 Lvm6.CombinedWire.VSBcompact) vk c π hS hacc
          exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
        · rw [V_S (VScU3 Lvm6.CombinedWire.VSBcompact) vk c π hS] at hacc
          cases hb : isB π
          · left
            rw [VScU3_not_isB Lvm6.CombinedWire.VSBcompact vk c π hb] at hacc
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
            change μBip mode3 K L < 1 at hμ
            obtain ⟨w, hw, hR⟩ :=
              final_law_bip (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 K hLeaf L c raw hμ hacc3
            have hw' := (ExBip_map_pair (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 K.ext c raw L).symm.trans hw
            obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
            have hp : ExBip (schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (fun _ => .tag228)
                (fun _ x h => (x, h)) c raw L = some (x, h) :=
              (ExBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
                (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hbRaw).symm.trans hp3
            have hxb : isBH x = false := by
              rw [(ExBip_hdr hp).1, show V.hdrLen (toV P17) = 824 from rfl, isBH_take raw 824 (by norm_num)]
              exact hbRaw
            by_cases hD : W.InDomW c π L
            · have hG := g6_of_avail3_bip hg Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk hF KBc hbRaw hμ hacc3 hp
              obtain ⟨hI, hO, hH⟩ := descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg) hp
                hszπ hD.2.1 hD.2.2 (muBip_lt_one (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 hμ).1 hG
              have hEq := ex6F_some_memB (accV (VScU3 Lvm6.CombinedWire.VSBcompact))
                (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) (Whir.I6 P17) hS hszπ hD hp hI hO hH
              rw [K3_ext_off hg Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk KBc c x h hxb] at hR
              exact ⟨ExtSpec6F (Whir.I6 P17) c x h, hEq, hR⟩
            · have hkRaw : X.hdrKey6 raw = vk := hdrKey6_of_ExBip hp
              have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_fallback hszπ).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 Lvm6.CombinedWire.VSBcompact) vk) c w
              rw [show EX c π L = search (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
          · left
            rw [VScU3_isB Lvm6.CombinedWire.VSBcompact vk c π hb] at hacc
            obtain ⟨hπsz, front, raw, hexp, hSraw, hBraw, hrawSz, hFM, haccBU⟩ := hRep hg vk L c π hacc
            have hacc3 : (VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L = some true := by
              rw [VBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC c raw hBraw]
              exact haccBU
            change μBip mode3 K L < 1 at hμ
            obtain ⟨w, hw, hR⟩ :=
              final_law_bip (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 K hLeaf L c raw hμ hacc3
            have hw' := (ExBip_map_pair (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 K.ext c raw L).symm.trans hw
            obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
            have hp : ExBip (schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk)) (fun _ => .bip224)
                (fun _ x h => (x, h)) c raw L = some (x, h) :=
              (ExBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC
                (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans hp3
            have hxb : isBH x = true := by
              rw [(exBip_runB _ _ _ _ hp).1, isBH_take raw 824 (by norm_num)]
              exact hBraw
            have hK3 : K.ext c x h = witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
              have e := UB.kcert3_ext (S₀ := schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (p := isBH) (P₂ := P)
                (ok₂ := ok₂ vk) (c₃ := V.capOfL Cert.levs3) (o₃ := V.occL Cert.levs3) (r₃ := Cert.r3)
                (cB := V.capOfL (levsB P17B)) (oB := V.occL (levsB P17B))
                (rB := fun _ => some (V.rwOf (sched6B P17B))) (K0 hg Lvm6.CombinedWire.VSBcompact vk) KBc c x h
              simp only [hxb, ↓reduceIte] at e
              exact e
            by_cases hD : W.InDomW c π L
            · obtain ⟨hpin, cl, hma, htie, hgw⟩ :=
                Lvm6.CombinedCert.ext_of_avail_compactG P (hSIB hg) hF hg vk L c raw x h hBraw hμ hacc3 hp
              obtain ⟨hI, hO, hH⟩ := Lvm6.CombinedCert.descendsBC (V.Φ6 V.base6 hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
                hπsz hexp hFM hD (muBip_lt_one (S := scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 hμ).1 hpin hma htie hgw
              have hTape := hdrTapeBC (c := c) (L := L) (sizesBC_ok _ hπsz).1 hexp hFM (exBip_runB _ _ _ _ hp).1
              have hEq := extEqBC_tape (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD
                (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
              rw [hK3] at hR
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
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩)).mono hε
      exact k.ks fun H c π => V_queries_le (VScU3 Lvm6.CombinedWire.VSBcompact) H (hq H) vk c π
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
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`.** -/
theorem certifiedCompact : CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  Lvm6.CombinedCert.certifiedCompactG P₂ SIB followsP₂ qlenAll_P₂
    (fun hB vk L c π => Lvm6.CombinedWire.VSBcompact_replays (V.Φ6 V.base6 hB) L vk c π)

end Lvm6.CombinedCert
