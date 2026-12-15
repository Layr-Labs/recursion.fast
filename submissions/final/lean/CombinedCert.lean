-- End-to-end `CertificateR` for Wave 5B `A3b-MCHG` (`P17` fallback `0x02` + `Pure-Leaf_16` `0x04` +
-- Dynamic-`pL` compact `M = 21` / `M_32 = 22` `GF(2^32)` Shape B `0x03`, `64` `u32`-lanes `256 B` `2p` L0,
-- `D = 4, S = 6` `080` `9`-rd sponge, `W = h31` `13` planes, `ht = [26, 26, 25]`, `q = [21, 15, 13]`, `tail = 0`)
-- over MCHG-Merkle `28/26/25/24 B` + tag-0 228-bit `P17` / `Pure-Leaf_16`
-- (`εFSMchg ≤ 2047·2^-139`, `BadOff ≤ 1·2^-139`, `εIB = 2046·2^-139`, total `≤ 2^-128`,
-- `progCap ≤ 2^20`, `fuel = 2^48 + 8192·t`).
import CombinedBudget
import CombinedWire
import Subfield32GlueXBClose
import Subfield32GlueXBInd
import LvmFSGen

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000

namespace Lvm6.CombinedCert

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ qTag qTagLen)
open Lvm6.Whir (ASpec)
open Lvm6.BipBridge (mode4 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip4_off ExBip4_off VBip4_leaf ExBip4_leaf VBip4_on ExBip4_on ExBip_map_pair ExBip_hdr ExBip_hdr_leaf
  ExBip_ok hdrKey6_of_ExBip noMerkleFS_scheme4 mchgProgOK_scheme4 commitsTagOK0_scheme4
  segLensOp isNodeP17_follow_seg isNodeMchg_follow_seg mchgBridge_follow_seg steps_follow_seg hdr6_length
  commitsTagOK0_of_follows)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU4 scheme4 schemeBU K0 K4 K0L KLeafU
  K4_ε_eq K4_εB_eq K4_ext_off K4_ext_leaf K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU4_other VScU4_isLeaf VScU4_isB VSc6_replays VSc6_off ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal

/-! ## 1. Compact Shape-B descent & extraction -/

theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8}
    {h h_rep : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExBip (schemeBU Φ vk P₂' ok₂') (fun _ => .mchg) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hsnq : SameNQ h h_rep)
    (hπ : isSizeBC π.size = true) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hFB : ¬ FullBad L)
    (hp : Lvm6.Subfield32.Deployed.IDB.pinned h_rep) {cl : StackClaim6}
    (hma : cl.Multiaffine 22)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h_rep, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h_rep)
    (hgw : Lvm6.Subfield32.Deployed.GWB cl h_rep) :
    Inv (preOutBC frontAllBCDyn Lvm6.CombinedCert.descBcC (extractorInput c π L)).M ∧
      (preOutBC frontAllBCDyn Lvm6.CombinedCert.descBcC (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBCDyn Lvm6.CombinedCert.descBcC (extractorInput c π L)).M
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
    rw [frontStBC, size_sem, initStBC, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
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
    Lvm6.Subfield32.XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (_c := c) hfor' f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor' f1 m5 hr he)
  have hN := Lvm6.Subfield32.XB.n0_eqB hfor' h1
  rw [hN] at hs
  have hsz : 2 ^ 36 ≤ (fillStBC c π L).M.size := by
    simp only [fillStBC, frontStBC, initStBC, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hMach := Lvm6.Subfield32.XB.mach_ofB (extractorInput c π L).toArray FDep XGB.cellsOK (fillStBC c π L) f3 hsz _ _
    (Lvm6.Subfield32.XB.frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ :=
    Lvm6.Subfield32.XB.chainDB _ (Lvm6.Subfield32.Desc.LvB FDep) 100 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz)
  rw [Lvm6.BipBridge.SameNQ.pick6_IDB hsnq, Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBC frontAllBCDyn Lvm6.CombinedCert.descBcC (extractorInput c π L) =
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

theorem extractB_compact (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true)
    (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c
      (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, hGood⟩ := hE
  obtain ⟨hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB hG Lvm6.CombinedWire.VSBcompact vk c (hdrView P17B x) q hc hvk hb hx hGood

/-! ## 2. `Pure-Leaf_16` size, header key, and standalone MCHG-harness soundness -/

set_option maxRecDepth 250000 in
private theorem opB_P17L_val :
    Lvm6.opB (V.capOfL P17L.levs) (V.occL P17L.levs) Lvm6.Leaf.X.tPLeaf []
      (V.widths (sched6L P17L)) (opsOf P17L.levs (sched6L P17L)) = 139800 := by
  decide +kernel

private theorem bodyLenL_P17L_val : bodyLenL P17L = 139800 := by decide +kernel

theorem opB_P17L :
    Lvm6.opB (V.capOfL P17L.levs) (V.occL P17L.levs) Lvm6.Leaf.X.tPLeaf []
      (V.widths (sched6L P17L)) (opsOf P17L.levs (sched6L P17L)) = bodyLenL P17L :=
  opB_P17L_val.trans bodyLenL_P17L_val.symm

theorem VLeaf_size_eq {vk c : Digest} {π : Proof} {L : Log}
    (hacc : ((Lvm6.Leaf.schemeLeaf vk).V c π).runLog L = some true) :
    π.size = Lvm6.Leaf.X.pzLeaf := by
  set S := Lvm6.Leaf.schemeLeaf vk with hS
  rw [Scheme.runLog_V] at hacc
  rcases hx : S.hdr π with _ | ⟨x, body⟩
  · rw [hx] at hacc; simp at hacc
  · rw [hx] at hacc
    simp only at hacc
    split at hacc
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hacc
      obtain ⟨e₀, -, e₁, -, ⟨b, h'⟩, hr, hb⟩ := hacc
      simp only at hb
      subst hb
      have hrw : ∀ k, (S.atS x).rw (Lvm.FS.nReads [] + k) = (V.widths (sched6L P17L)).getD k 8 := fun k => by
        rw [Lvm.FS.nReads_nil, Nat.zero_add]; rfl
      have hlen := Lvm6.Len.trun_len (S.atS x) L Lvm6.Leaf.X.tPLeaf (Lvm6.Leaf.progLeaf x)
        (opsOf P17L.levs (sched6L P17L)) (V.widths (sched6L P17L)) e₁.2 [] [] body [] h'
        (Lvm6.Leaf.progLeaf_follows x) (Lvm6.Leaf.X.qlen_progLeaf x) hrw hr
      have hcap : (S.atS x).capOf = V.capOfL P17L.levs := rfl
      have hocc : (S.atS x).occ = V.occL P17L.levs := rfl
      rw [hcap, hocc] at hlen
      have hB : body.length = bodyLenL P17L := hlen.trans opB_P17L
      have hx' : V.hdr6 (toVL P17L) π = some (x, body) := hx
      unfold V.hdr6 at hx'
      split at hx'
      · rename_i hle
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hx')
        rw [List.length_drop, Array.length_toList] at hB
        have hp : piLenOfL P17L = Lvm6.Leaf.X.pzLeaf := Lvm6.Leaf.X.pzLeaf_eq.symm
        have hsz : π.size = π.data.size := rfl
        unfold piLenOfL at hp
        have h1 : V.hdrLen (toVL P17L) = hdrLen P17L := rfl
        rw [h1] at hle hB
        omega
      · simp at hx'
    · simp at hacc

theorem hdrKey6_of_ExBip_leaf {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hp : ExBip (Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) (fun _ x h => (x, h)) c π L = some (x, h)) :
    X.hdrKey6 π = vk := by
  have hok : V.hdrOkWithM magicLeaf leafStmt nodeStmt (2 ^ 17) vk c ⟨x.toArray⟩ = true := by
    rw [← Lvm6.Leaf.ok_schemeLeaf]; exact ExBip_ok hp
  obtain ⟨hx, -⟩ := ExBip_hdr_leaf hp
  simp only [V.hdrOkWithM, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hdig : Lvm.digestAt ⟨x.toArray⟩ 88 = vk := hok.1.1.1.1.2
  rw [X.hdrKey6, show hdrLen P17 = 824 from rfl, ← hx]
  show Lvm6.rdD x 88 = vk
  rw [← hdig]
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, Lvm6.rdD, Lvm.FS.dg, Vector.getElem_ofFn, Lvm.Replay.get!_bl,
    Lvm.Replay.bl, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem VBip_tag228 (S : Scheme) (c : Digest) (π : Proof) :
    VBip S (fun _ => .tag228) c π = S.V c π := by
  unfold VBip Scheme.V
  cases S.hdr π with
  | none => rfl
  | some p =>
    dsimp only
    split_ifs
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Lvm.Bip.runWBip_tag228 (S.atS p.1) 0 (S.P p.1) st [] [] p.2
    · rfl

theorem segLens_schemeLeaf_ok :
    (segLensOp (V.capOfL P17L.levs) (V.widths (sched6L P17L)) 0 (opsOf P17L.levs (sched6L P17L))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  decide +kernel

theorem leafTags_schemeLeaf_ok :
    (opsOf P17L.levs (sched6L P17L)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL P17L.levs ht w) w) = 0)
      | _ => true) = true := by
  decide +kernel

theorem noMerkleFS_schemeLeaf (vk : Digest) :
    NoMerkleFS (Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) := by
  set S := Lvm6.Leaf.schemeLeaf vk
  have hInit : ∀ x, Lvm.Bip.ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true :=
    fun x _ => ⟨opsOf P17L.levs (sched6L P17L), V.widths (sched6L P17L),
      Lvm6.Leaf.progLeaf_follows x, fun _ => rfl, segLens_schemeLeaf_ok⟩
  intro L q hqtag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, -, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 824 := hdr6_length hhdr
    have hsz : (S.seedQ a₀ x).size = 856 := by
      rw [Scheme.seedQ_size]; show 32 + x.length = 856; omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨i, I₀, msg, k, hs, hb, caps, ⟨hI, ⟨qi, ai, -, rfl⟩, -, hst⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeP17_follow_seg S (fun _ => .tag228) hInit hI
    obtain ⟨os₂, ws₂, buf₂, hF₂, -, hlen, hseg⟩ :=
      steps_follow_seg (S.atS I₀.x) (Lvm.Bip.wordOfP17 S L) hst os₁ ws₁ 0 hF₁ hrw₁
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
    obtain ⟨h1, -⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
      have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [Lvm.FS.size_toQ]
      exact hqtag (by unfold qTag; rw [hsz, ← hlen]; exact hall₁.1)
  · rintro ⟨x, ⟨-, hmx, -⟩⟩
    cases hmx
  · rintro ⟨i, I₀, msg, k', h', caps', jcs', ⟨hI, ⟨qi, ai, -, rfl⟩, -, hb⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeMchg_follow_seg S (fun _ => .tag228) hInit hI
    obtain ⟨_, _, _, _, hseg⟩ := mchgBridge_follow_seg S L L.length hb hF₁ hrw₁
    rw [hseg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
    have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [Lvm.FS.size_toQ]
    exact hqtag (by unfold qTag; rw [hsz]; exact hall₁.1)

theorem commitsTagOK0_schemeLeaf (vk : Digest) :
    ∀ x, Lvm.Bip.ValidStmt (Lvm6.Leaf.schemeLeaf vk) x → (fun _ => Lvm.Bip.BipMode.tag228) x = .tag228 →
      CommitsTagOK0 (Lvm6.Leaf.schemeLeaf vk) ((Lvm6.Leaf.schemeLeaf vk).P x) := fun x _ _ =>
  commitsTagOK0_of_follows (Lvm6.Leaf.schemeLeaf vk) (Lvm6.Leaf.progLeaf x)
    (opsOf P17L.levs (sched6L P17L)) (Lvm6.Leaf.progLeaf_follows x) fun ht w hmem =>
      of_decide_eq_true (List.all_eq_true.mp leafTags_schemeLeaf_ok (.cap ht w) hmem)

theorem mchgProgOK_schemeLeaf (vk : Digest) :
    MchgProgOK (Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (intro _ _ hmx; cases hmx)

noncomputable def KMleaf (vk : Digest) (R : Digest → Wit → Prop)
    (hLeafR : ∀ c xs, xs.length ≤ leafCap → c = leafStmt (dataRoot xs) xs.length → R c (.leaf xs)) :
    KCertMchg (Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) R where
  K0 := Lvm6.Leaf.KLeaf vk R hLeafR
  εM := 0
  εM_lt_one := by norm_num
  PostM := fun _ _ _ => False
  specM := fun _ _ hmx => by cases hmx
  extM := fun _ _ _ => .leaf []
  extractM := fun _ _ hmx _ _ => by cases hmx

/-! ## 3. Knowledge certificates (`KBcompactG`, `KBfail`, `KMcompactG`, `KMfail`) -/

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
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true) (vk : Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk)) :=
  kcertOfInv (S := schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (εI := Params17BS.εIB) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
    SI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εIB_add_εL6_lt_one
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ Lvm6.CombinedCert.extractB_compact hB hG vk
      ((ok_schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))

/-- Vacuous Shape-B `KCert` on `.fail` (used when `guard6 = true` and `guardLeaf = false`, where `VSBcompact = VSoff`). -/
noncomputable def KBfail (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk (fun _ => .fail) (ok₂ vk))
      (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk)) :=
  kcertOfInv (S := schemeBU (V.Φ6 V.base6 hB) vk (fun _ => .fail) (ok₂ vk)) (εI := 0) (εL := 0)
    (Ext := fun _ _ ↦ False)
    (fun _ => Spec.fail) zero_le (fun _ _ hr => reach_grindBits (show VerifierProgram.fail.NoGrind from trivial) hr)
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    (by norm_num)
    (fun _ _ _ ↦ .leaf [])
    (fun _ _ _ hE _ _ ↦ False.elim hE)

set_option maxRecDepth 4000 in
/-- Unified MCHG + P17 + Pure-Leaf_16 knowledge certificate (`KCertMchg`) for the 3-shape union scheme. -/
noncomputable def KMcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIM : ∀ x, ASpec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true) (vk : Digest) :
    KCertMchg (scheme4 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode4
      (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk)) where
  K0 := K4 hB Lvm6.CombinedWire.VSBcompact P (ok₂ vk) vk (KBcompactG P SI hF hB hG vk)
  εM := Params17BS.εIB
  εM_lt_one := εIB_lt_one
  PostM := fun x b h => b = true →
    Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h
  specM := fun x _ hmx => by
    have hxb : isBH x = true := by
      unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    have hP : (scheme4 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).P x = P x := by
      show (if isBH x = true then P x else _) = _; rw [hxb]; rfl
    rw [hP]
    exact hSIM x
  extM := fun _ x h => witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)
  extractM := fun {c x h_act h_rep} hpre _ hmx hsnq hpost => by
    have hxb : isBH x = true := by
      unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    have hok0 : (scheme4 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).ok c x = true :=
      (Bool.and_eq_true _ _ |>.mp hpre).1
    have hok : ok₂ vk c x = true := by
      change (if isBH x = true then ok₂ vk c x else _) = true at hok0
      rwa [hxb, ite_eq_left rfl] at hok0
    have hE_act : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h_act :=
      (Lvm6.BipBridge.SameNQ.extB_iff (V.iBdep (hdrView P17B x)) hsnq).mpr (hpost rfl).1
    exact Lvm6.CombinedCert.extractB_compact hB hG vk hok hE_act

/-- Vacuous MCHG `KCertMchg` on `.fail` (used when `guard6 = true` and `guardLeaf = false`). -/
noncomputable def KMfail (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCertMchg (scheme4 (V.Φ6 V.base6 hB) vk (fun _ => .fail) (ok₂ vk)) mode4
      (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk)) where
  K0 := K4 hB Lvm6.CombinedWire.VSBcompact (fun _ => .fail) (ok₂ vk) vk (KBfail hB vk)
  εM := 0
  εM_lt_one := by norm_num
  PostM := fun _ _ _ => False
  specM := fun x _ hmx => by
    have hxb : isBH x = true := by
      unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    have hP : (scheme4 (V.Φ6 V.base6 hB) vk (fun _ => .fail) (ok₂ vk)).P x = VerifierProgram.fail := by
      show (if isBH x = true then VerifierProgram.fail else _) = _; rw [hxb]; rfl
    rw [hP]
    exact Lvm6.Whir.ASpec.fail
  extM := fun _ _ _ => .leaf []
  extractM := fun _ _ _ _ hpost => False.elim hpost

private theorem mchgProgOK_scheme4_fail (Φ : Phases) (vk : Digest) (ok₂ : Digest → List UInt8 → Bool) :
    MchgProgOK (scheme4 Φ vk (fun _ => .fail) ok₂) mode4 := by
  have hP : ∀ x, mode4 x = .mchg → (scheme4 Φ vk (fun _ => .fail) ok₂).P x = VerifierProgram.fail := fun x hmx => by
    have hxb : isBH x = true := by unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    show (if isBH x = true then VerifierProgram.fail else _) = _; rw [hxb]; rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro x _ hmx h b k ha
    rw [hP x hmx] at ha
    cases h <;> simp [VerifierProgram.after] at ha
  · intro x _ hmx h _ ht w k _ ha
    rw [hP x hmx] at ha
    cases h <;> simp [VerifierProgram.after] at ha
  · intro x _ hmx h _ i ps k _ ha
    rw [hP x hmx] at ha
    cases h <;> simp [VerifierProgram.after] at ha
  · intro x _ hmx h _ i ps k _ ha
    rw [hP x hmx] at ha
    cases h <;> simp [VerifierProgram.after] at ha

/-! ## 4. Deployed submission & end-to-end `CertificateR` -/

def submissionCompact : Submission :=
  { XB.submissionOfB (VScU4 Lvm6.CombinedWire.VSBcompact)
      (EXU4C (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC))
      (extXU4C DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC)) with
    V := VTw.VwithS (VScU4 Lvm6.CombinedWire.VSBcompact) }

theorem submissionCompact_eq :
    Lvm6.CombinedCert.submissionCompact = XB.submissionOfB (VScU4 Lvm6.CombinedWire.VSBcompact)
      (EXU4C (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC))
      (extXU4C DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC)) := by
  simp only [Lvm6.CombinedCert.submissionCompact, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

private theorem ks_of_KM4 (hg : V.staticOk6 V.base6 = true) (vk : Digest)
    (P' : List UInt8 → VerifierProgram Bool)
    (hF' : ∀ x, Follows (P' x) (opsOf (levsB P17B) (sched6B P17B)))
    (hProg' : MchgProgOK (scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4)
    (KBc : KCert (schemeBU (V.Φ6 V.base6 hg) vk P' (ok₂ vk))
      (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk)))
    (KM : KCertMchg (scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4
      (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk)))
    (hK0 : KM.K0 = K4 hg Lvm6.CombinedWire.VSBcompact P' (ok₂ vk) vk KBc)
    (hε1 : KBc.ε = 0) (hε2 : KBc.εB ≤ Params17BS.εIB) (hεM : KM.εM ≤ Params17BS.εIB)
    (hBbranch : ∀ L c π, isS π = true → isB π = true → ¬ BadOff L →
      μMchg (S := scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 KM L < 1 →
      (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true →
      ∃ w, EXU4C (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD
          (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) c π L = some w ∧
        Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c w) :
    KS (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk))
      (Vwith (VScU4 Lvm6.CombinedWire.VSBcompact) vk)
      (EXU4C (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC))
      ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  set EX := EXU4C (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC)
  have hq : ∀ H vk' c π, isS π = true → ((VScU4 Lvm6.CombinedWire.VSBcompact vk' c π).queries H).length ≤ qVlvm :=
    fun H vk' c π _ => Cert.queries_VScU4 Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.queries_VSBcompact H vk' c π
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU4C _ _ _
  have hε : εFSMchg (S := scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 KM ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
    unfold εFSMchg
    have he1 : KM.K0.ε = 0 := by rw [hK0, K4_ε_eq, hε1, max_self]
    have he2 : KM.K0.εB ≤ Params17BS.εIB := by
      rw [hK0, K4_εB_eq, add_zero]
      exact max_le (by rw [← NNReal.coe_le_coe]; push_cast [εI6, Params17BS.εIB]; norm_num) hε2
    rw [he1, zero_add]
    have hmax : max KM.K0.εB KM.εM ≤ Params17BS.εIB := max_le he2 hεM
    refine max_le ?_ (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
    refine (add_le_add hmax le_rfl).trans ?_
    rw [← NNReal.coe_le_coe]
    push_cast [Params17BS.εIB, fullBadCount]
    norm_num
  have hNoFS := noMerkleFS_scheme4 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P' (ok₂ vk) hF'
  have hTag0 := commitsTagOK0_scheme4 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P' (ok₂ vk)
  refine ks_of_kcert_mchg (S := scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 KM hNoFS hProg' hε
    (fun H c π => V_queries_le (VScU4 Lvm6.CombinedWire.VSBcompact) H (hq H) vk c π) ?_
  intro L c π _ hoff hμ hacc
  obtain ⟨hbm, -, -⟩ := muMchg_lt_one (S := scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 hoff hμ
  have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
  have hp17 : ¬ BadP17 L := fun h => hbm (Or.inr (Or.inl h))
  cases hS : isS π
  · obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU4 Lvm6.CombinedWire.VSBcompact) vk c π hS hacc
    exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
  · rw [V_S (VScU4 Lvm6.CombinedWire.VSBcompact) vk c π hS] at hacc
    cases hb : isB π
    · cases hlf : Lvm6.Leaf.isLeaf π
      · rw [VScU4_other Lvm6.CombinedWire.VSBcompact vk c π hb hlf] at hacc
        obtain ⟨hszπ, haccP17⟩ := VSc6_replays hg vk c π L hacc
        let raw := π.extract 0 rawBytes
        have h7eq : raw.data.getD 7 0 = π.data.getD 7 0 := by
          have h7 : 7 < rawBytes := by decide
          have h7π : 7 < π.size := by rw [hszπ]; decide
          have h7ex : 7 < (π.data.extract 0 rawBytes).size := by
            rw [Array.size_extract]; change 7 < min rawBytes π.size - 0; omega
          rw [show raw.data = π.data.extract 0 rawBytes from ByteArray.data_extract,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7ex, Option.getD_some,
            Array.getElem_extract,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7π, Option.getD_some]
        have hbRaw : isB raw = false := by unfold isB at hb ⊢; rwa [h7eq]
        have hlRaw : Lvm6.Leaf.isLeaf raw = false := by unfold Lvm6.Leaf.isLeaf at hlf ⊢; rwa [h7eq]
        have hacc4 : (VBip (scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 c raw).runLog L = some true := by
          rw [VBip4_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P' (ok₂ vk) c raw hbRaw hlRaw]
          exact haccP17
        obtain ⟨x, h, hpre, -, hEx, hcase⟩ :=
          final_good_mchg (S := scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 KM hNoFS hProg' hTag0
            L c raw hoff hμ hacc4
        have hp : ExBip (schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (fun _ => .tag228)
            (fun _ x h => (x, h)) c raw L = some (x, h) :=
          (ExBip4_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P' (ok₂ vk)
            (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hbRaw hlRaw).symm.trans
            (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
        have hxb : isBH x = false := by
          rw [(ExBip_hdr hp).1, show V.hdrLen (toV P17) = 824 from rfl, isBH_take raw 824 (by norm_num)]
          exact hbRaw
        have hxl : Lvm6.Leaf.isLeafH x = false := by
          rw [(ExBip_hdr hp).1, show V.hdrLen (toV P17) = 824 from rfl, Lvm6.Leaf.isLeafH_take raw 824 (by norm_num)]
          exact hlRaw
        have hmx : mode4 x = .tag228 := by simp [mode4, hxb]
        rcases hcase with ⟨_, hr, ha, hBd, hBp, hDp⟩ | ⟨hmchg, _⟩
        · have hok4 : (scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)).ok c x = true :=
            (Bool.and_eq_true _ _ |>.mp hpre).1
          have hR : Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c (KM.K0.ext c x h) :=
            KM.K0.extract hok4 hr ha hBd hBp hDp
          rw [hK0, K4_ext_off hg Lvm6.CombinedWire.VSBcompact P' (ok₂ vk) vk KBc c x h hxb hxl] at hR
          by_cases hD : W.InDomW c π L
          · have hG : X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hg x) q) x h := by
              rw [hK0] at hBd
              change (if isBH x = true then _ else if Lvm6.Leaf.isLeafH x = true then _ else
                ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).Reachable h at hr
              change (if isBH x = true then _ else if Lvm6.Leaf.isLeafH x = true then _ else
                ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).after h = some (.ret true) at ha
              change ¬ (if isBH x = true then _ else if Lvm6.Leaf.isLeafH x = true then _ else
                (K0 hg Lvm6.CombinedWire.VSBcompact vk).B x h) at hBd
              simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte] at hr ha hBd
              have hD0 : (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).D [] h := by
                by_contra hD0; exact hBd (Or.inl hD0)
              exact (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).post
                (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
            obtain ⟨hI, hO, hH⟩ := descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg) hp
              hszπ hD.2.1 hD.2.2 hfb hp17 hG
            have hEq := ex6F_some_memB (accV (VScU4 Lvm6.CombinedWire.VSBcompact))
              (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) (Whir.I6 P17) hS hszπ hD hp hI hO hH
            exact ⟨ExtSpec6F (Whir.I6 P17) c x h, hEq, hR⟩
          · have hkRaw : X.hdrKey6 raw = vk := hdrKey6_of_ExBip hp
            have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_fallback hszπ).trans hkRaw
            change ∃ w, EX c π L = some w ∧ Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c w
            rw [show EX c π L = search (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
              unfold EX EXU4C; rw [ite_eq_left hS, ite_eq_right hD], hkPi]
            exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
        · rw [hmx] at hmchg; cases hmchg
      · rw [VScU4_isLeaf Lvm6.CombinedWire.VSBcompact vk c π hlf] at hacc
        have haccL := Lvm6.Leaf.VLeaf_refines vk L c π hacc
        have hszπ : π.size = Lvm6.Leaf.X.pzLeaf := VLeaf_size_eq haccL
        have hacc4 : (VBip (scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 c π).runLog L = some true := by
          rw [VBip4_leaf (V.Φ6 V.base6 hg) vk P' (ok₂ vk) c π hlf]
          exact haccL
        obtain ⟨x, h, hpre, -, hEx, hcase⟩ :=
          final_good_mchg (S := scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)) mode4 KM hNoFS hProg' hTag0
            L c π hoff hμ hacc4
        have hp : ExBip (Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228)
            (fun _ x h => (x, h)) c π L = some (x, h) :=
          (ExBip4_leaf (V.Φ6 V.base6 hg) vk P' (ok₂ vk)
            (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hlf).symm.trans
            (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
        have hxl : Lvm6.Leaf.isLeafH x = true := by
          rw [(ExBip_hdr_leaf hp).1, Lvm6.Leaf.isLeafH_take π 824 (by norm_num)]
          exact hlf
        have hxb : isBH x = false := by
          rw [(ExBip_hdr_leaf hp).1, isBH_take π 824 (by norm_num)]
          exact hb
        have hmx : mode4 x = .tag228 := by simp [mode4, hxb]
        rcases hcase with ⟨_, hr, ha, hBd, hBp, hDp⟩ | ⟨hmchg, _⟩
        · have hok4 : (scheme4 (V.Φ6 V.base6 hg) vk P' (ok₂ vk)).ok c x = true :=
            (Bool.and_eq_true _ _ |>.mp hpre).1
          have hR : Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c (KM.K0.ext c x h) :=
            KM.K0.extract hok4 hr ha hBd hBp hDp
          rw [hK0, K4_ext_leaf hg Lvm6.CombinedWire.VSBcompact P' (ok₂ vk) vk KBc c x h hxl] at hR
          by_cases hD : W.InDomW c π L
          · have hGL : Lvm6.Leaf.ExtLeaf x h ∧ Lvm6.Leaf.RGLeaf h := by
              rw [hK0] at hBd
              change (if isBH x = true then _ else if Lvm6.Leaf.isLeafH x = true then Lvm6.Leaf.progLeaf x else
                _).Reachable h at hr
              change (if isBH x = true then _ else if Lvm6.Leaf.isLeafH x = true then Lvm6.Leaf.progLeaf x else
                _).after h = some (.ret true) at ha
              change ¬ (if isBH x = true then _ else if Lvm6.Leaf.isLeafH x = true then
                (KLeafU hg Lvm6.CombinedWire.VSBcompact vk).B x h else _) at hBd
              simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte] at hr ha hBd
              have hD0 : (Lvm6.Leaf.specLeafG x).D [] h := by
                by_contra hD0; exact hBd (Or.inl hD0)
              exact (Lvm6.Leaf.specLeafG x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
            obtain ⟨⟨-, hpin, -⟩, cl, hma, htie, hgw⟩ := hGL
            have hEq := exLeaf_some_memB (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD
              (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) hS hszπ hD hp hfb hp17 hpin hma htie hgw
            exact ⟨.leaf (Lvm6.blocksOfAt 17 (pick6 Lvm6.Leaf.IDLeaf h)), hEq, hR⟩
          · have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_leaf hszπ).trans (hdrKey6_of_ExBip_leaf hp)
            change ∃ w, EX c π L = some w ∧ Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c w
            rw [show EX c π L = search (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
              unfold EX EXU4C; rw [ite_eq_left hS, ite_eq_right hD], hkPi]
            exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
        · rw [hmx] at hmchg; cases hmchg
    · rw [VScU4_isB Lvm6.CombinedWire.VSBcompact vk c π hb] at hacc
      exact hBbranch L c π hS hb hoff hμ hacc

set_option maxRecDepth 4000 in
/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`** (abstracted over `P` so Lean never
unfolds `progB`). -/
theorem certifiedCompactG (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ (_hB : V.staticOk6 V.base6 = true) (_hG : Lvm6.Leaf.Asm.guardLeaf = true), ∀ x,
      Spec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIBM : ∀ (_hB : V.staticOk6 V.base6 = true) (_hG : Lvm6.Leaf.Asm.guardLeaf = true), ∀ x,
      ASpec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : QLenAll P)
    (hProgAll : ∀ (hB : V.staticOk6 V.base6 = true) vk,
      MchgProgOK (scheme4 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode4)
    (hRep : ∀ (hB : V.staticOk6 V.base6 = true) vk L c π,
      (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true →
      isSizeBC π.size = true ∧
        ∃ front raw : Proof,
          expandFront π = some front ∧
          isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
          FrontMatches front raw ∧
          (VBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L = some true) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact := by
  rw [Lvm6.CombinedCert.submissionCompact_eq]
  set EX := EXU4C (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC)
  set extX := extXU4C DD (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC)
  have hq : ∀ H vk c π, isS π = true → ((VScU4 Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU4 Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.queries_VSBcompact H vk c π
  have hc : Computes extX EX XB.fuel6B := Lvm6.CombinedCert.computesU4C (accV (VScU4 Lvm6.CombinedWire.VSBcompact))
  have hsz : extX.body.size ≤ progCap := Lvm6.CombinedCert.sizeU4C
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU4C _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · change KS (Rel ((submissionOf (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).acc vk))
      ((submissionOf (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).V vk)
      (submissionOf (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).E
      (submissionOf (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).ε
      (submissionOf (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).qV
    rw [submissionOf_acc, submissionOf_ε]
    by_cases hg : V.guard6 = true
    · by_cases hgl : Lvm6.Leaf.Asm.guardLeaf = true
      · set KBc := Lvm6.CombinedCert.KBcompactG P (hSIB hg hgl) hF hg hgl vk
        set KM := Lvm6.CombinedCert.KMcompactG P (hSIB hg hgl) (hSIBM hg hgl) hF hg hgl vk
        have hFC : ∀ x, isBH x = true →
            CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
          fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
        have hNoFS := noMerkleFS_scheme4 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) hF
        have hProg := hProgAll hg vk
        have hTag0 := commitsTagOK0_scheme4 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
        exact ks_of_KM4 hg vk P hF hProg KBc KM rfl rfl
          (by show Params17BS.εIB + 0 ≤ Params17BS.εIB; rw [add_zero]) le_rfl
          fun L c π hS hb hoff hμ hacc => by
            obtain ⟨hbm, -, -⟩ := muMchg_lt_one (S := scheme4 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode4 hoff hμ
            have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
            obtain ⟨hπsz, front, raw, hexp, hSraw, hBraw, hrawSz, hFM, haccBU⟩ := hRep hg vk L c π hacc
            have hacc4 : (VBip (scheme4 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode4 c raw).runLog L = some true := by
              rw [VBip4_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC c raw hBraw]
              exact haccBU
            obtain ⟨x, h, hpre, hvx, hEx, hcase⟩ :=
              final_good_mchg (S := scheme4 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode4 KM hNoFS hProg hTag0
                L c raw hoff hμ hacc4
            have hp : ExBip (schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk)) (fun _ => .mchg)
                (fun _ x h => (x, h)) c raw L = some (x, h) :=
              (ExBip4_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC
                (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans
                (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
            have hxb : isBH x = true := by
              rw [(exBip_runB _ _ _ _ hp).1, isBH_take raw 824 (by norm_num)]
              exact hBraw
            have hmx : mode4 x = .mchg := by simp [mode4, hxb]
            rcases hcase with ⟨htag, _⟩ | ⟨_, h_rep, hsnq, hpost⟩
            · rw [hmx] at htag; cases htag
            · have hR : Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c
                  (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) :=
                KM.extractM hpre hvx hmx hsnq hpost
              by_cases hD : W.InDomW c π L
              · obtain ⟨⟨hpin, -⟩, cl, hma, htie, hgw⟩ := hpost rfl
                obtain ⟨hI, hO, hH⟩ := Lvm6.CombinedCert.descendsBC (V.Φ6 V.base6 hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
                  hsnq hπsz hexp hFM hD hfb hpin hma htie hgw
                have hTape := hdrTapeBC (c := c) (L := L) ((sizeBC_iff _).mp hπsz) hexp hFM (exBip_runB _ _ _ _ hp).1
                have hEq := extEqBC_tape (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD
                  (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
                exact ⟨witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h), hEq, hR⟩
              · have hok : ok₂ vk c x = true :=
                  (ok_schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk) c x).symm.trans (ExBip_ok hp)
                have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.1
                have hkRaw : X.hdrKey6 raw = vk := by
                  have hx : x = raw.data.toList.take (hdrLen P17) := (exBip_runB _ _ _ _ hp).1
                  rw [X.hdrKey6, ← hx]; exact hkey
                have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_of_front hπsz hexp hFM).trans hkRaw
                change ∃ w, EX c π L = some w ∧ Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c w
                rw [show EX c π L = search (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
                  unfold EX EXU4C; rw [ite_eq_left hS, ite_eq_right hD], hkPi]
                exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
      · exact ks_of_KM4 hg vk (fun _ => .fail) (fun _ => trivial)
          (mchgProgOK_scheme4_fail (V.Φ6 V.base6 hg) vk (ok₂ vk))
          (KBfail hg vk) (KMfail hg vk) rfl rfl
          (by show (0 : ℝ≥0) + 0 ≤ Params17BS.εIB; rw [add_zero]; exact zero_le) zero_le
          fun L c π _ _ _ _ hacc => by
            rw [Lvm6.CombinedWire.VSBcompact_off_leaf hgl] at hacc
            simp [W.VSoff, OProg.runLog] at hacc
    · -- `guard6 = false`: `VSBcompact = VSoff` and `VSc6 = VSoff`, so only `Pure-Leaf_16` (`VLeaf`) can accept.
      set KM := KMleaf vk (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk)) (fun _ _ hlen hc => ⟨hlen, hc⟩)
      have hε : εFSMchg (S := Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) KM ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
        unfold εFSMchg
        have he1 : KM.K0.ε = 0 := rfl
        have he2 : KM.K0.εB = εI6 := by show εI6 + 0 = εI6; rw [add_zero]
        have heM : KM.εM = 0 := rfl
        rw [he1, he2, heM, zero_add, max_eq_left zero_le]
        refine max_le ?_ (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
        rw [← NNReal.coe_le_coe]
        push_cast [εI6, fullBadCount]
        norm_num
      have hNoFS := noMerkleFS_schemeLeaf vk
      have hProg := mchgProgOK_schemeLeaf vk
      have hTag0 := commitsTagOK0_schemeLeaf vk
      change KS (Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk))
        (Vwith (VScU4 Lvm6.CombinedWire.VSBcompact) vk) EX ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm
      refine ks_of_kcert_mchg (S := Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) KM hNoFS hProg hε
        (fun H c π => V_queries_le (VScU4 Lvm6.CombinedWire.VSBcompact) H (hq H) vk c π) ?_
      intro L c π _ hoff hμ hacc
      obtain ⟨hbm, -, -⟩ := muMchg_lt_one (S := Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) hoff hμ
      have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
      have hp17 : ¬ BadP17 L := fun h => hbm (Or.inr (Or.inl h))
      cases hS : isS π
      · obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU4 Lvm6.CombinedWire.VSBcompact) vk c π hS hacc
        exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
      · rw [V_S (VScU4 Lvm6.CombinedWire.VSBcompact) vk c π hS] at hacc
        cases hb : isB π
        · cases hlf : Lvm6.Leaf.isLeaf π
          · rw [VScU4_other Lvm6.CombinedWire.VSBcompact vk c π hb hlf, VSc6_off hg] at hacc
            simp [W.VSoff, OProg.runLog] at hacc
          · rw [VScU4_isLeaf Lvm6.CombinedWire.VSBcompact vk c π hlf] at hacc
            have haccL := Lvm6.Leaf.VLeaf_refines vk L c π hacc
            have hszπ : π.size = Lvm6.Leaf.X.pzLeaf := VLeaf_size_eq haccL
            have haccB : (VBip (Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) c π).runLog L = some true := by
              rw [VBip_tag228]; exact haccL
            obtain ⟨x, h, hpre, -, hEx, hcase⟩ :=
              final_good_mchg (S := Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228) KM hNoFS hProg hTag0
                L c π hoff hμ haccB
            have hp : ExBip (Lvm6.Leaf.schemeLeaf vk) (fun _ => .tag228)
                (fun _ x h => (x, h)) c π L = some (x, h) :=
              hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h))
            rcases hcase with ⟨_, hr, ha, hBd, hBp, hDp⟩ | ⟨hmchg, _⟩
            · have hokL : (Lvm6.Leaf.schemeLeaf vk).ok c x = true :=
                (Bool.and_eq_true _ _ |>.mp hpre).1
              have hR : Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c (KM.K0.ext c x h) :=
                KM.K0.extract hokL hr ha hBd hBp hDp
              by_cases hD : W.InDomW c π L
              · have hD0 : (Lvm6.Leaf.specLeafG x).D [] h := by
                  by_contra hD0; exact hBd (Or.inl hD0)
                obtain ⟨⟨-, hpin, -⟩, cl, hma, htie, hgw⟩ :=
                  (Lvm6.Leaf.specLeafG x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
                have hEq := exLeaf_some_memB (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) DD
                  (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) hS hszπ hD hp hfb hp17 hpin hma htie hgw
                exact ⟨.leaf (Lvm6.blocksOfAt 17 (pick6 Lvm6.Leaf.IDLeaf h)), hEq, hR⟩
              · have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_leaf hszπ).trans (hdrKey6_of_ExBip_leaf hp)
                change ∃ w, EX c π L = some w ∧ Rel (accV (VScU4 Lvm6.CombinedWire.VSBcompact) vk) c w
                rw [show EX c π L = search (accV (VScU4 Lvm6.CombinedWire.VSBcompact)) (hdrKey6C π) c by
                  unfold EX EXU4C; rw [ite_eq_left hS, ite_eq_right hD], hkPi]
                exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
            · cases hmchg
        · rw [VScU4_isB Lvm6.CombinedWire.VSBcompact vk c π hb, Lvm6.CombinedWire.VSBcompact_off hg] at hacc
          simp [W.VSoff, OProg.runLog] at hacc
  · rw [show (XB.submissionOfB (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).δ = 0 from
      submissionOf_δ (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX]
    exact complete (VScU4 Lvm6.CombinedWire.VSBcompact) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX).δ = 0 from
        submissionOf_δ (VScU4 Lvm6.CombinedWire.VSBcompact) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`.** -/
theorem certifiedCompact : CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  Lvm6.CombinedCert.certifiedCompactG P₂ SIB SIBMchg followsP₂ qlenAll_P₂
    (fun hB vk => mchgProgOK_scheme4 (V.Φ6 V.base6 hB) vk (ok₂ vk))
    (fun hB vk L c π => Lvm6.CombinedWire.VSBcompact_replays (V.Φ6 V.base6 hB) L vk c π)

end Lvm6.CombinedCert
