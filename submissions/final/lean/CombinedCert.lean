-- End-to-end `CertificateR` for the unified 2-format submission:
--   * Step-16 `1-SP` (`0x03`, `T0-3L-S6D4-Mid`, `M_32 = 21`, `S = 6, D = 4` `eqMask29`, `W-9-PLANES`,
--     `ht = [25, 24, 24]`, `q = [22, 17, 13]`, DIET-Wire v2 + MCHG-Merkle + `DirectDot7`), AND
--   * 3-mode 4-ary `lv = 6` `VInner4` (`0x02`, `Leaf4` `b = 0` + Step-2 `Pure4` `b = 1` + Steps-3..15 `Pure4` `b = 2`,
--     `ht = [22, 20]`, `fold = [7, 5]`, `κ = [14, 9]`, `q = [27, 20]`).
-- Unified joint supermartingale `μUnified` (`≤ 2047·2^-139` + `1·2^-139` `BadOff` = `2^-128` at BOTH
-- `logCap = 2^96` and `logCap = 2^120`), unified XRAM extractor `extXFinal` (`≤ 2^20` stmts, `fuel = 2^48 + 8192·t`).
-- ZERO legacy 3L / P17 / Pure-Leaf_16 / SmallCaps imports!
import CombinedBudget
import CombinedWire
import Lvm6UnifiedPot
import Lvm6VS1W
import Lvm6NodeBThm
import LvmInvCert
import Subfield32GlueXBClose
import Subfield32GlueXBInd

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000

namespace Lvm6.CombinedCert

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (BadOff ExBip VBip KCertMchg NoMerkleFS MchgProgOK SameNQ qTag qTagLen
  nodup_snd_of_not_fullBad)
open Lvm6.Whir (ASpec)
open Lvm6.BipBridge (rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB ExBip_ok noMerkleFS_schemeB16 mchgProgOK_schemeB16)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Subfield32.Snd (P₂ ok₂ schemeB16 ok_schemeB16 atS_schemeB16 isBH_of_hdr_schemeB16
  specB specBMchg followsP₂ qlenAll_P₂ hdrB_of_ok hngOf QLenAll)
open Lvm6.CombinedWire (VSBcompact VScFinal VScFinal_isB VScFinal_notB queries_VScFinal VSBcompact_replays)
open Lvm6.UnifiedPot (μUnified εUnified muUnified_lt_one final_good_unified_mchg ks_of_unified
  not_fullBad4_of_not_fullBad ε4_plus_fullBad_le)
open Lvm6.Inner4Ary (VInner4Fast guardGate4 modeHdrLen4 VInner4Fast_guardGate_accept
  magicInner4 hdrOkWith4 hdrLen4 walk4 stepItem4 repStep4 drawStep4 rdStep4 posRest4
  openN4W climbN4W absorbCapChunks4 capChunkCount4 capChunkRoots4 NS4 NV4 Lev4 Item4 NStep4
  AllLeavesFalse)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 tiPure4Of tiLeaf4Of layLeaf4 layPure4
  guardInner4All guardInner4All_ok tiPure4Of_ok)
open Lvm6.Inner4Ary.Rel (Inner4ModeWitness)
open Lvm6.Inner4Ary.Phases (FInner4)
open Lvm6.Inner4Ary.Whir4Ext (fLeaf4Concrete fPure4Concrete μI_inner4 μI_inner4_extract_rich)
open Lvm6.Inner4Ary.Node (FInner4Concrete VInner4Acc ksRegAffInner4B inner4B34Obligations)
open Lvm6.Inner4Ary.XDesc (decInner4 decInner4_sem)
open scoped NNReal ENNReal

/-! ## 1. Child acceptance monotonicity (`VInner4Acc → accV VScFinal`) & `ksRegAffInner4B` extraction -/

private theorem extract_getBang_lt {π : ByteArray} {n i : ℕ} (hi : i < n) (hn : n ≤ π.size) :
    (π.extract 0 n).get! i = π.data.getD i 0 := by
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hn]
  have h2 : i < (π.extract 0 n).data.size := by change i < (π.extract 0 n).size; omega
  have h3 : i < π.data.size := by change i < π.size; omega
  show (π.extract 0 n).data.getD i 0 = π.data.getD i 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3, Option.getD_some]
  simp [ByteArray.getElem_extract]

private theorem isS_and_not_isB_of_hdrOkWith4 {vk c : Digest} {π : Proof}
    (hsz : modeHdrLen4 π ≤ π.size)
    (hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true) :
    isS π = true ∧ Lvm6.Cert.isB π = false := by
  have h8 : 8 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
  unfold hdrOkWith4 at hhdr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hhdr
  have hmag := hhdr.1.1
  have h0 : π.data.getD 0 0 = magicInner4.getD 0 0 := by
    have := hmag 0 (by decide)
    rwa [extract_getBang_lt (by omega) hsz] at this
  have h7 : π.data.getD 7 0 = magicInner4.getD 7 0 := by
    have := hmag 7 (by decide)
    rwa [extract_getBang_lt (by omega) hsz] at this
  constructor
  · simp [isS, h0, magicInner4, sByte]
  · simp [Lvm6.Cert.isB, h7, magicInner4]

private theorem vInner4_runSeq_accept_hdr {F : ByteArray → List NV4 → Bool} {vk c : Digest}
    {π : Proof} {tr : Trace} (h : (VInner4Fast F vk c π).runSeq tr = some true) :
    modeHdrLen4 π ≤ π.size ∧
      hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true := by
  have hretF : (OProg.ret false).runSeq tr ≠ some true := by
    cases tr <;> simp [OProg.runSeq]
  unfold VInner4Fast at h; dsimp only at h
  by_cases h16 : π.size < 16
  · rw [ite_eq_left h16] at h; exact absurd h hretF
  · rw [ite_eq_right h16] at h
    have hml : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
    rw [hml] at h
    by_cases hsz : π.size < modeHdrLen4 π
    · rw [ite_eq_left hsz] at h; exact absurd h hretF
    · rw [ite_eq_right hsz] at h
      cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π))
      · rw [hhdr] at h; simp only [Bool.not_false, ↓reduceIte] at h; exact absurd h hretF
      · exact ⟨Nat.le_of_not_lt hsz, rfl⟩

/-- Every child proof accepted by `VInner4Acc vk` has magic `'S'`/`0x02`, hence is accepted by `accV VScFinal vk`! -/
theorem accV_VScFinal_of_VInner4Acc (vk c : Digest) (p : Signed)
    (h : VInner4Acc vk c p = true) : accV VScFinal vk c p = true := by
  have hseq : (VInner4Fast (guardGate4 FInner4Concrete) vk c p.π).runSeq p.tr = some true := by
    unfold VInner4Acc accWith at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨hsz, hhdr⟩ := vInner4_runSeq_accept_hdr hseq
  obtain ⟨hS, hNotB⟩ := isS_and_not_isB_of_hdrOkWith4 hsz hhdr
  unfold accV
  have hVeq : Vwith VScFinal vk c p.π = VInner4Fast (guardGate4 FInner4Concrete) vk c p.π := by
    rw [V_S VScFinal vk c p.π hS, VScFinal_notB vk c p.π hNotB]
  simpa only [VInner4Acc, hVeq] using h

private theorem allLeavesFalse_absorbCapChunks4' (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ s o, AllLeavesFalse (k s o)) → AllLeavesFalse (absorbCapChunks4 π rem st off k)
  | 0, st, off, k, hk => hk st off
  | rem + 1, st, off, k, hk => by
    unfold absorbCapChunks4; dsimp only; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_absorbCapChunks4' π rem a (off + 32 * capChunkRoots4) k hk

private theorem allLeavesFalse_climbN4W' (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ d' o, AllLeavesFalse (k d' o)) → AllLeavesFalse (climbN4W π rem d q off k)
  | 0, d, _, off, k, hk => hk d off
  | rem + 1, d, q, off, k, hk => by
    unfold climbN4W; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_climbN4W' π rem a (q / 4) (off + 96) k hk

private theorem allLeavesFalse_openN4W' (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (∀ o os, AllLeavesFalse (k o os)) → AllLeavesFalse (openN4W π co ht lv lb ps off k)
  | [], off, k, hk => hk off []
  | p :: ps, off, k, hk => by
    unfold openN4W; split
    · exact .ret
    · exact .query _ _ fun d₀ =>
        allLeavesFalse_climbN4W' π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) _ fun top off' => by
          split
          · exact allLeavesFalse_openN4W' π co ht lv lb ps off' _ fun off'' os => hk off'' (off :: os)
          · exact .ret

private theorem allLeavesFalse_posRest4' (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (posRest4 π ht cs ns k)
  | [], ns, k, hk => hk ns
  | c :: cs, ns, k, hk => by
    unfold posRest4; split
    · exact .query _ _ fun a => allLeavesFalse_posRest4' π ht cs _ k hk
    · exact .ret

private theorem allLeavesFalse_rdStep4' (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (rdStep4 π w ns k) := by
  unfold rdStep4; split; exact .ret; exact hk _

private theorem allLeavesFalse_drawStep4' (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (drawStep4 chk upd ns k) := by
  unfold drawStep4; split
  · exact .query _ _ fun a => by dsimp only; split; exact hk _; exact .ret
  · exact .ret

private theorem allLeavesFalse_repStep4' (f : NStep4)
    (hf : ∀ ns k, (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (f ns k)) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (repStep4 f m ns k)
  | 0, ns, _k, hk => hk ns
  | m + 1, ns, k, hk => hf ns _ fun ns' => allLeavesFalse_repStep4' f hf m ns' k hk

private theorem allLeavesFalse_stepItem4' (π : ByteArray) (L : List Lev4) (it : Item4) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (stepItem4 π L it ns k) := by
  cases it with
  | E m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_rdStep4' π 16) m ns k hk
  | K m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_rdStep4' π 8) m ns k hk
  | cap4 i =>
    unfold stepItem4; dsimp only; split
    · exact .ret
    · exact allLeavesFalse_absorbCapChunks4' π capChunkCount4 ns.st ns.off _ fun _ _ => hk _
  | G g =>
    exact allLeavesFalse_rdStep4' π 8 ns _ fun ns' => allLeavesFalse_drawStep4' (Lvm6.V.pw g) Lvm6.V.keepPs ns' k hk
  | D m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_drawStep4' Lvm6.V.tt Lvm6.V.keepPs) m ns k hk
  | B => exact allLeavesFalse_drawStep4' Lvm6.V.tt Lvm6.V.keepPs ns k hk
  | pos i g =>
    unfold stepItem4; dsimp only
    exact allLeavesFalse_rdStep4' π 8 _ _ fun ns' =>
      allLeavesFalse_drawStep4' (Lvm6.V.pw g) _ ns' _ fun ns'' => allLeavesFalse_posRest4' π _ _ ns'' k hk
  | open4 i =>
    unfold stepItem4; dsimp only
    cases ns.caps[i]? with
    | none => exact .ret
    | some c =>
      rcases c with ⟨co, ht, lv, lb⟩; dsimp only; split
      · exact allLeavesFalse_openN4W' π co ht lv lb ns.ps ns.off _ fun _ _ => hk _
      · exact .ret

private theorem allLeavesFalse_walk4' (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (walk4 π L s ns k)
  | [], ns, _k, hk => hk ns
  | it :: r, ns, k, hk =>
    allLeavesFalse_stepItem4' π L it ns _ fun ns' => allLeavesFalse_walk4' π L r ns' k hk

private theorem ksRegAffInner4B_of_accept_final {vk c : Digest} {π : Proof} {L : Log}
    (h : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ksRegAffInner4B = true := by
  by_contra hf
  have hfalse : ksRegAffInner4B = false := Bool.eq_false_iff.mpr hf
  have hleaf : AllLeavesFalse (VInner4Fast (guardGate4 FInner4Concrete) vk c π) := by
    unfold VInner4Fast; dsimp only
    by_cases h16 : π.size < 16
    · simp only [h16, ↓reduceIte]; exact .ret
    · simp only [h16, ↓reduceIte]
      set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
      by_cases hsz : π.size < hlen
      · simp only [hsz, ↓reduceIte]; exact .ret
      · simp only [hsz, ↓reduceIte]
        cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
        · simp only [Bool.not_false, ↓reduceIte]; exact .ret
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine .query _ _ fun _ => .query _ _ fun _ => ?_
          have hfin : ∀ ns' : NS4, AllLeavesFalse (.ret (guardGate4 FInner4Concrete π ns'.acc && decide (π.size ≤ ns'.off))) :=
            fun ns' => by simp only [guardGate4, FInner4Concrete, hfalse, Bool.false_and, Bool.and_false]; exact .ret
          by_cases hb0 : (Lvm.u64At π 8 == 0) = true
          · simp only [ite_eq_left hb0]; exact allLeavesFalse_walk4' π _ _ _ _ hfin
          · simp only [ite_eq_right hb0]
            by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
            · simp only [ite_eq_left hb12]; exact allLeavesFalse_walk4' π _ _ _ _ hfin
            · simp only [ite_eq_right hb12]; exact .ret
  exact hleaf.runLog_ne_true h

private theorem sFits_accV_final {vk c : Digest} {p : Signed} (h : accV VScFinal vk c p = true) :
    SFits p := by
  have hacc : (XB.submissionOfB VScFinal (EXFinal (accV VScFinal)) extXFinal).acc vk c p = true := by
    have heq : (XB.submissionOfB VScFinal (EXFinal (accV VScFinal)) extXFinal).acc = accV VScFinal :=
      acc_eq VScFinal _ rfl rfl
    rwa [heq]
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) hacc

/-! ## 2. Step-16 `1-SP` (`0x03`) compact descent, extraction & MCHG `KCertMchg` -/

theorem descendsBC (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8}
    {h h_rep : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExBip (schemeB16 vk P₂' ok₂') (fun _ => .mchg) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hsnq : SameNQ h h_rep)
    (hπ : isSizeBC π.size = true) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : InDomFinal c π L) (hFB : ¬ FullBad L)
    (hp : Lvm6.Subfield32.Deployed.IDB.pinned h_rep) {cl : StackClaim6}
    (hma : cl.Multiaffine 21)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h_rep, cl.Holds 21 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h_rep)
    (hgw : Lvm6.Subfield32.Deployed.GWB cl h_rep) :
    let sPre := semXIR (extractorInput c π L).toArray descBcC
      (semXIR (extractorInput c π L).toArray frontAllBCDyn (initStFinal (extractorInput c π L)))
    Inv sPre.M ∧ sPre.o = #[] ∧
      HeapHoldsB sPre.M (pick6 Lvm6.Subfield32.Deployed.IDB h) := by
  intro sPre
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  obtain ⟨hSep, hc, hcm, hfor⟩ := front_histB_mchg (vk := vk) (P₂ := P₂') (ok₂ := ok₂')
    (nodup_snd_of_not_fullBad hFB) hF hQ hE
  set I := (extractorInput c π L).toArray
  set sInit := initStFinal (extractorInput c π L)
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC sInit (initStFinal_inv _) (initStFinal_o _) (initStFinal_size _)
    hπ hexp hM hDom.2.1 hDom.2.2 (notStateHit_of_notFullBad hFB) hSep
  set sFront := semXIR I frontAllBCDyn sInit
  set sFill := semXIR I fillIRBC sFront
  have hfor' : List.Forall₂ (XB.EvSrcB ((schemeB16 vk P₂' ok₂').atS x) raw L) XB.srcsB h_rep :=
    Lvm6.BipBridge.SameNQ.evSrcB hfor hsnq
  have hcm' : commits h_rep = (List.range 3).map (fun i =>
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++
        rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
          (XB.capB raw i) p)) :=
    (SameNQ.commits_eq hsnq).symm.trans hcm
  have hszF : 67108864 ≤ sFront.M.size := by
    rw [show sFront.M.size = sInit.M.size from size_sem .., initStFinal_size]
    simp only [XB.mem6B]; omega
  have hnodup : (fillTabBC.map fun e => e.2.2).Nodup := by
    rw [fillTabBC_facts.2.1]; exact fill_okB.2.1
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem I 33554432 67108864 fillTabBC sFront m1 hszF
    fillTabBC_facts.1 hnodup
  have hnotin : ∀ {y : Nat}, (y < 33554432 ∨ 67108864 ≤ y) → y ∉ fillTabBC.map fun e => e.2.2 := fun hy => by
    rw [fillTabBC_facts.2.1]; exact XB.notin_dstsB hy
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd sFill.M y = rd sFront.M y := fun y hy hy' => f2 y hy (hnotin hy')
  have hRows : RowsDB sFill.M h_rep := by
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
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [wBB]
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK sFront.M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
        Nat.add_sub_cancel_left]
  have hSeg : Lvm6.Subfield32.XB.FrontSegB sFill.M h_rep :=
    Lvm6.Subfield32.XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (_c := c) hfor' f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor' f1 m5 hr he)
  have hN := Lvm6.Subfield32.XB.n0_eqB hfor' h1
  rw [hN] at hs
  have hsz : 2 ^ 36 ≤ sFill.M.size := by
    rw [show sFill.M.size = sFront.M.size from size_sem ..,
      show sFront.M.size = sInit.M.size from size_sem .., initStFinal_size]
    simp only [XB.mem6B]; omega
  have hMach := Lvm6.Subfield32.XB.mach_ofB I FDep XGB.cellsOK sFill f3 hsz _ _
    (Lvm6.Subfield32.XB.frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ :=
    Lvm6.Subfield32.XB.chainDB _ (Lvm6.Subfield32.Desc.LvB FDep) 128 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := Lvm6.Subfield32.XB.finOutB FDep I _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz)
  rw [Lvm6.BipBridge.SameNQ.pick6_IDB hsnq, Lvm6.Subfield32.XB.pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : sPre = semXIR I (Lvm6.Subfield32.Desc.descB FDep) sFill :=
    semXIR_seq I fillIRBC (Lvm6.Subfield32.Desc.descB FDep) sFront
  have hdesc : ∀ (s : St),
      semXIR I (Lvm6.Subfield32.Desc.descB FDep) s =
        semXIR I XB.finXB (Lvm6.Subfield32.XGB.lvRun I (Lvm6.Subfield32.Desc.LvB FDep) s 3) := fun s => by
    unfold Lvm6.Subfield32.Desc.descB Lvm6.Subfield32.Desc.descX6
    rw [semXIR_seq, semXIR_seq, semXIR_seq]
    rfl
  rw [hpre, hdesc]
  exact ⟨y1, y2, y3⟩

theorem extractB_compact (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (hB0 : V.regBoundsChkB 0 tiPure4 = true) (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true)
    (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV VScFinal vk) c (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, hGood⟩ := hE
  obtain ⟨_, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q :=
    Lvm6.Subfield32.Deployed.IDB.pinned_sub h hp (pick6_mem ⟨q, hq⟩) hq
  rw [hpick]
  exact Lvm6.NodeB.nodeB hGuard hKs (V.regBoundsChkB_sound hB0) (V.regBoundsChkB_sound hB1)
    (accV_VScFinal_of_VInner4Acc vk) (hdrView P17B x) q hc hvk hx hGood

private theorem staticB_any (hG : guardInner4All = true)
    (hB0 : V.regBoundsChkB 0 tiPure4 = true) (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true)
    (x : List UInt8) :
    PhB.StaticB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1 (V.iBdep (hdrView P17B x)).acc := by
  have hSL := (guardInner4All_ok hG).1
  have hSP := (guardInner4All_ok hG).2.1
  have hOk0 : tiPure4.Ok := by
    change (tiPure4Of layLeaf4 layPure4).Ok; exact tiPure4Of_ok hSP
  have hOk1 : tiLeaf4Copy1.Ok := by
    have hlay : tiLeaf4Copy1.lay = (tiLeaf4Of layLeaf4).lay := rfl
    have hQ : tiLeaf4Copy1.Q = (tiLeaf4Of layLeaf4).Q := rfl
    refine ⟨by rw [hlay, hQ]; exact hSL.lay, ?_⟩
    have hsrc : ∀ y, tiLeaf4Copy1.src? y = (tiLeaf4Of layLeaf4).src? y := fun y => by
      unfold Lvm6.Ty.TInst6.src?; rw [hlay]
    simpa only [hlay, hsrc] using hSL.one
  have hlen : (hdrView P17B x).accIn.1.length = Lvm6.Inner4Ary.Ty2.phiVarsBoth := by
    simp [hdrView, P17B, Lvm6.Inner4Ary.Ty2.phiVarsBoth]
  exact ⟨hOk0, hOk1, hlen, V.regBoundsChkB_sound hB0, V.regBoundsChkB_sound hB1⟩

private theorem esc_of_forall_final {D : List Ev → Prop} (hD : ∀ h, D h) :
    ∀ (p : VerifierProgram Bool) (h : List Ev), esc D h p = 0
  | .ret true, h => by simp [esc, hD h]
  | .ret false, h => by simp [esc]
  | .fail, h => by simp [esc]
  | .read _, h => by simp [esc, hD h]
  | .grind _ _, h => by simp [esc, hD h]
  | .commit _ _ _, h => by simp [esc, hD h]
  | .sample k, h => by simp [esc, esc_of_forall_final hD (k _)]
  | .query _ _ _, h => by
    simp only [esc]
    split
    · exact esc_of_forall_final hD _ _
    · rfl

private theorem εIB_nn_lt_one : Params17BS.εIB < 1 := by
  rw [← NNReal.coe_lt_coe]
  unfold Params17BS.εIB Params17BS.epsIBNum Params17BS.fullBadUnits Params17BS.logCapBits
  push_cast; norm_num

private noncomputable def KMB16G (P : List UInt8 → VerifierProgram Bool)
    (hSI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIM : ∀ x, ASpec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (hB0 : V.regBoundsChkB 0 tiPure4 = true) (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true)
    (vk : Digest) :
    KCertMchg (schemeB16 vk P (ok₂ vk)) (fun _ => .mchg) (Rel (accV VScFinal vk)) where
  K0 := kcertOfInv (S := schemeB16 vk P (ok₂ vk)) (εI := Params17BS.εIB) (εL := 0)
    (Ext := fun x h ↦ Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
    hSI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall_final (fun _ => not_false)]; exact zero_le)
    (by simpa [add_zero] using εIB_nn_lt_one)
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_compact hGuard hKs hB0 hB1 vk
      ((ok_schemeB16 vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))
  εM := Params17BS.εIB
  εM_lt_one := εIB_nn_lt_one
  PostM := fun x b h => b = true →
    Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h
  specM := fun x _ _ => hSIM x
  extM := fun _ x h => witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)
  extractM := fun {c x h_act h_rep} hpre _ _ hsnq hpost => by
    have hok : ok₂ vk c x = true := (Bool.and_eq_true _ _ |>.mp hpre).1
    have hE_act : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h_act :=
      (Lvm6.BipBridge.SameNQ.extB_iff (V.iBdep (hdrView P17B x)) hsnq).mpr (hpost rfl).1
    exact extractB_compact hGuard hKs hB0 hB1 vk hok hE_act

private theorem εUnified_le_of_le_εIB {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    (K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R) (hK : K.εM ≤ Params17BS.εIB) :
    εUnified K ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold εUnified
  refine max_le ?_ le_rfl
  by_cases hmx : K.εM ≤ Lvm6.Inner4Ary.Whir4Ext.ε4_nn
  · rw [max_eq_right hmx]; exact ε4_plus_fullBad_le
  · rw [max_eq_left (le_of_not_ge hmx)]
    refine (add_le_add hK le_rfl).trans ?_
    rw [← NNReal.coe_le_coe]
    have hlog : (logCap : ℝ) ≤ (Lvm.Bip.logCapBound : ℝ) := by exact_mod_cast Lvm.Bip.logCap_le_bound
    have hfb : (Lvm.FS.fullBadCount : ℝ) ≤ 19 * (Lvm.Bip.logCapBound : ℝ) := by
      unfold Lvm.FS.fullBadCount; push_cast; linarith
    have hdiv : (Lvm.FS.fullBadCount : ℝ) / (2 : ℝ) ^ 256 ≤
        19 * (Lvm.Bip.logCapBound : ℝ) / (2 : ℝ) ^ 256 :=
      div_le_div_of_nonneg_right hfb (by positivity)
    have hbound : (Params17BS.εIB : ℝ) + 19 * (Lvm.Bip.logCapBound : ℝ) / (2 : ℝ) ^ 256 ≤
        2047 * (2 : ℝ)⁻¹ ^ 139 := by
      unfold Params17BS.εIB Params17BS.epsIBNum Params17BS.fullBadUnits
        Lvm.Bip.logCapBound Params17BS.logCapBits
      push_cast; norm_num
    push_cast at hbound ⊢; linarith

private noncomputable def KMfailB16 (vk : Digest) :
    KCertMchg (schemeB16 vk (fun _ => .fail) (ok₂ vk)) (fun _ => .mchg) (Rel (accV VScFinal vk)) where
  K0 :=
    { cert := fun _ => Cert.none .fail
      ε := 0
      cert_ε := fun _ _ _ _ hD => hD.elim
      ε_lt_one := zero_lt_one
      B := fun _ _ => False
      εB := 0
      εB_lt_one := zero_lt_one
      B_nil := fun _ => not_false
      B_read := fun _ _ _ _ => not_false
      B_commit := fun _ _ _ _ _ => not_false
      B_group := fun {_ h p} _ _ ha hk _ => by
        change VerifierProgram.fail.after h = some p at ha
        cases h with
        | nil =>
          simp only [VerifierProgram.after, Option.some.injEq] at ha
          subst ha
          rcases hk with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
        | cons e es => cases e <;> simp [VerifierProgram.after] at ha
      ext := fun _ _ _ => .leaf []
      extract := fun {_ _ h} _ _ ha _ _ _ => by
        change VerifierProgram.fail.after h = some (.ret true) at ha
        cases h <;> simp [VerifierProgram.after] at ha }
  εM := 0
  εM_lt_one := zero_lt_one
  PostM := fun _ _ _ => False
  specM := fun _ _ _ => Lvm6.Whir.ASpec.fail
  extM := fun _ _ _ => .leaf []
  extractM := fun _ _ _ _ hpost => False.elim hpost

private theorem mchgBridge_fail_false {S : Scheme} {Lc : Log} {j : ℕ} {I : Lvm.Bip.MchgNI S}
    {msg : Bytes} {k' : E → VerifierProgram Bool} {h' : List Ev} {caps' : List CapI} {jcs' : List ℕ}
    (hp : I.p = .fail) (hB : Lvm.Bip.MchgBridge S Lc j I msg k' h' caps' jcs') : False := by
  unfold Lvm.Bip.MchgBridge at hB
  split_ifs at hB with hm
  · rw [hp] at hB; cases hB.1
  · rw [hp] at hB; dsimp only at hB
    rcases Relation.ReflTransGen.cases_head hB with heq | ⟨_, hstep, _⟩
    · cases heq
    · cases hstep

private theorem isNodeP17_mchg_false {S : Scheme} {L : Log} {j : ℕ} {I : S.NI}
    (hI : Lvm.Bip.IsNodeP17 S (fun _ => .mchg) L j I) : False := by
  induction hI with
  | seed _ _ hm => cases hm
  | child _ _ _ _ _ _ ih => exact ih

private theorem isNodeMchg_fail_p {vk : Digest} {L : Log} {j : ℕ}
    {I : Lvm.Bip.MchgNI (schemeB16 vk (fun _ => .fail) (ok₂ vk))}
    (hI : Lvm.Bip.IsNodeMchg (schemeB16 vk (fun _ => .fail) (ok₂ vk)) (fun _ => .mchg) L j I) :
    I.p = .fail := by
  induction hI with
  | seed => rfl
  | child _ _ _ _ _ hBr ih => exact (mchgBridge_fail_false ih hBr).elim

private theorem noMerkleFS_schemeB16_fail (vk : Digest) :
    NoMerkleFS (schemeB16 vk (fun _ => .fail) (ok₂ vk)) (fun _ => .mchg) := by
  intro L q hqtag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, hm, _⟩; cases hm
  · rintro ⟨_, _, _, _, _, _, _, hI, _⟩; exact isNodeP17_mchg_false hI
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, -, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 840 := (isBH_of_hdr_schemeB16 hhdr).2
    have hsz : ((schemeB16 vk (fun _ => .fail) (ok₂ vk)).seedQ a₀ x).size = 872 := by
      rw [Scheme.seedQ_size]; show 32 + x.length = 872; omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨_, _, _, _, _, _, _, hI, _, _, hBr⟩
    exact mchgBridge_fail_false (isNodeMchg_fail_p hI) hBr

private theorem mchgProgOK_schemeB16_fail (vk : Digest) :
    MchgProgOK (schemeB16 vk (fun _ => .fail) (ok₂ vk)) (fun _ => .mchg) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h _ _ ha
    change VerifierProgram.fail.after h = _ at ha
    cases h <;> simp [VerifierProgram.after] at ha
  · intro _ _ _ h _ _ _ _ _ ha
    change VerifierProgram.fail.after h = _ at ha
    cases h <;> simp [VerifierProgram.after] at ha
  · intro _ _ _ h _ _ _ _ _ ha
    change VerifierProgram.fail.after h = _ at ha
    cases h <;> simp [VerifierProgram.after] at ha
  · intro _ _ _ h _ _ _ _ _ ha
    change VerifierProgram.fail.after h = _ at ha
    cases h <;> simp [VerifierProgram.after] at ha

/-! ## 3. Shared `VInner4` (`0x02`) branch extractor (in-domain `decInner4_sem` + out-of-domain `search`) -/

private theorem rel_of_inner4ModeWitness {vk c : Digest} {hdr : ByteArray} {b : ℕ} {w : Wit}
    (h : Inner4ModeWitness (VInner4Acc vk) c hdr b w) :
    Rel (accV VScFinal vk) c w := by
  cases b with
  | zero =>
    cases w with
    | leaf xs => exact ⟨h.2.1, h.2.2.2⟩
    | node _ _ _ _ => exact h.elim
  | succ b' =>
    cases b' with
    | zero =>
      cases w with
      | leaf _ => exact h.elim
      | node c₁ c₂ p₁ p₂ =>
        exact ⟨h.2.2.1, accV_VScFinal_of_VInner4Acc vk c₁ p₁ h.2.2.2.1,
          accV_VScFinal_of_VInner4Acc vk c₂ p₂ h.2.2.2.2⟩
    | succ b'' =>
      cases b'' with
      | zero =>
        cases w with
        | leaf _ => exact h.elim
        | node c₁ c₂ p₁ p₂ =>
          exact ⟨h.2.2.1, accV_VScFinal_of_VInner4Acc vk c₁ p₁ h.2.2.2.1,
            accV_VScFinal_of_VInner4Acc vk c₂ p₂ h.2.2.2.2⟩
      | succ _ => cases w <;> exact h.elim

private theorem digestAt_88_extract {π : Proof} (hsz : modeHdrLen4 π ≤ π.size) :
    Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 = Lvm.digestAt π 88 := by
  have h120 : 120 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, Vector.getElem_ofFn]
  rw [extract_getBang_lt (by omega) hsz]
  rfl

private theorem inner4_branch_extract {vk c : Digest} {π : Proof} {L : Log}
    (hlen : L.length ≤ logCap) (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hS : isS π = true) (hNotB : Lvm6.Cert.isB π = false)
    (hacc : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ∃ w, EXFinal (accV VScFinal) c π L = some w ∧ Rel (accV VScFinal vk) c w := by
  have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept_final hacc
  have hGateEq : guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
    funext π' acc; simp [guardGate4, FInner4Concrete, hKs]
  have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
    have h := hacc
    rwa [hGateEq] at h
  obtain ⟨h16, hszHdr, hhdr, hbMode, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
  have hfb4 := not_fullBad4_of_not_fullBad hfb
  obtain ⟨-, -, -, -, nsFin, hEv, hExt, hRG, hW⟩ := μI_inner4_extract_rich hfb4 hμ4 hacc'
  by_cases hD : InDomFinal c π L
  · rw [exFinal_4_eq (accV VScFinal) hS hNotB (by omega) hD]
    exact decInner4_sem (accV_VScFinal_of_VInner4Acc vk) hGuard hKs hbMode rfl h16 hszHdr hhdr
      hExt hRG hW hfb hD.2.1 hD.2.2 (initStFinal _) (initStFinal_inv _) (initStFinal_o _)
      (le_of_eq (initStFinal_size _).symm)
  · have hvk : hdrKeyFinal π = vk := by
      unfold hdrKeyFinal; rw [ite_eq_right (by simp [hNotB])]
      have hvkE : Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 = vk := by
        unfold hdrOkWith4 at hhdr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
        exact hhdr.1.2
      exact (digestAt_88_extract hszHdr).symm.trans hvkE
    have hSL := (guardInner4All_ok hGuard).1
    have hSP := (guardInner4All_ok hGuard).2.1
    have hEx : ∃ w, Rel (accV VScFinal vk) c w := by
      let hob := inner4B34Obligations vk
      rcases hbMode with hb0 | hb1 | hb2
      · have hhdr0 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 43)) = true := by
          simpa [modeHdrLen4, hb0] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.leafCase L c π hlen hfb4 hμ4 hSL hhdr0 hb0 hacc
        exact ⟨w, rel_of_inner4ModeWitness hMw⟩
      · have hhdr1 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true := by
          simpa [modeHdrLen4, hb1] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.step2Case L c π hlen hfb4 hμ4 hSL hSP hhdr1 hb1 hacc
        exact ⟨w, rel_of_inner4ModeWitness hMw⟩
      · have hhdr2 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true := by
          simpa [modeHdrLen4, hb2] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.recCase L c π hlen hfb4 hμ4 hSL hSP hhdr2 hb2 hacc
        exact ⟨w, rel_of_inner4ModeWitness hMw⟩
    rw [EXFinal, ite_eq_left hS, ite_eq_right hD, hvk]
    exact search_spec_acc (fun _ _ hp' => sFits_accV_final hp') hEx

/-! ## 4. Deployed submission (`submissionCompact`) & end-to-end `CertificateR` (`certifiedCompact`) -/

/-- **The deployed unified 2-format submission** (`VScFinal` behind byte-level `VTw.VwithS`,
unified extractor `EXFinal`/`extXFinal`, `fuel = 2^48 + 8192·t`). -/
def submissionCompact : Submission :=
  { XB.submissionOfB VScFinal (EXFinal (accV VScFinal)) extXFinal with
    V := VTw.VwithS VScFinal }

theorem submissionCompact_eq :
    submissionCompact = XB.submissionOfB VScFinal (EXFinal (accV VScFinal)) extXFinal := by
  simp only [submissionCompact, VTw.VwithS_eq, VTw.VwithT_eq]
  rfl

set_option maxRecDepth 4000 in
/-- **End-to-end `CertificateR` for `submissionCompact`** (abstracted over `P` so Lean never unfolds `progB`). -/
theorem certifiedCompactG (P : List UInt8 → VerifierProgram Bool)
    (hSI : ∀ (hG : guardInner4All = true) (hB0 : V.regBoundsChkB 0 tiPure4 = true)
        (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true) (x : List UInt8),
      Spec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIM : ∀ (hG : guardInner4All = true) (hB0 : V.regBoundsChkB 0 tiPure4 = true)
        (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true) (x : List UInt8),
      ASpec (P x) (fun h ↦ h = [])
        (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
        ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : QLenAll P)
    (hProgAll : ∀ vk, MchgProgOK (schemeB16 vk P (ok₂ vk)) (fun _ => .mchg))
    (hRep : ∀ L vk c π,
      (VSBcompact vk c π).runLog L = some true →
      V.flagB = true ∧ isSizeBC π.size = true ∧
        ∃ front raw : Proof,
          expandFront π = some front ∧
          isS raw = true ∧ Lvm6.Cert.isB raw = true ∧ raw.size = XB.pzB ∧
          FrontMatches front raw ∧
          (VBip (schemeB16 vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L = some true) :
    CertificateR XB.declared6B submissionCompact := by
  rw [submissionCompact_eq]
  set EX := EXFinal (accV VScFinal)
  have hq : ∀ H vk c π, isS π = true → ((VScFinal vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => queries_VScFinal H vk c π
  have hc : Computes extXFinal EX XB.fuel6B := computesFinal (accV VScFinal)
  have hsz : extXFinal.body.size ≤ progCap := sizeFinal
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · change KS (Rel ((XB.submissionOfB VScFinal EX extXFinal).acc vk))
      ((XB.submissionOfB VScFinal EX extXFinal).V vk)
      (XB.submissionOfB VScFinal EX extXFinal).E
      (XB.submissionOfB VScFinal EX extXFinal).ε
      (XB.submissionOfB VScFinal EX extXFinal).qV
    have haccEq : (XB.submissionOfB VScFinal EX extXFinal).acc = accV VScFinal := acc_eq VScFinal _ rfl rfl
    have hεEq : (XB.submissionOfB VScFinal EX extXFinal).ε = (2 : ℝ≥0)⁻¹ ^ 128 := submissionOf_ε VScFinal EX extXFinal
    rw [haccEq, hεEq]
    change KS (Rel (accV VScFinal vk)) (Vwith VScFinal vk) EX ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm
    by_cases hfl : V.flagB = true
    · have hf' : (guardInner4All && ksRegAffInner4B &&
          V.regChkB tiPure4 tiLeaf4Copy1 &&
          V.ksConstChkB tiPure4 && V.ksConstChkB tiLeaf4Copy1 &&
          V.regBoundsChkB 0 tiPure4 && V.regBoundsChkB 1 tiLeaf4Copy1) = true := hfl
      simp only [Bool.and_eq_true] at hf'
      obtain ⟨⟨⟨⟨⟨⟨hGuard, hKs⟩, _⟩, _⟩, _⟩, hB0⟩, hB1⟩ := hf'
      set KM := KMB16G P (hSI hGuard hB0 hB1) (hSIM hGuard hB0 hB1) hF hGuard hKs hB0 hB1 vk
      have hNoFS := noMerkleFS_schemeB16 vk P (ok₂ vk) hF
      have hProg := hProgAll vk
      have hε : εUnified KM ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := εUnified_le_of_le_εIB KM le_rfl
      refine ks_of_unified KM hNoFS hProg hε (fun H c π => V_queries_le VScFinal H (hq H) vk c π) ?_
      intro L c π hlen hoff hμ hacc
      obtain ⟨hbm, -, -, -, hμ4⟩ := muUnified_lt_one hoff hμ
      have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
      cases hS : isS π
      · obtain ⟨w, hw, hR⟩ := V_W_runLog VScFinal vk c π hS hacc
        exact ⟨w, by dsimp only [EX]; rw [wBranchFinal _ c π L hS, hw], hR⟩
      · rw [V_S VScFinal vk c π hS] at hacc
        cases hb : Lvm6.Cert.isB π
        · rw [VScFinal_notB vk c π hb] at hacc
          exact inner4_branch_extract hlen hfb hμ4 hS hb hacc
        · rw [VScFinal_isB vk c π hb] at hacc
          obtain ⟨-, hπsz, front, raw, hexp, _, _, _, hFM, haccB⟩ := hRep L vk c π hacc
          obtain ⟨x, h, hpre, hvx, hEx, h_rep, hsnq, hpost⟩ :=
            final_good_unified_mchg KM hNoFS hProg L c raw hoff hμ haccB
          have hp : ExBip (schemeB16 vk P (ok₂ vk)) (fun _ => .mchg)
              (fun _ x h => (x, h)) c raw L = some (x, h) :=
            hEx (fun _ x h => (x, h))
          have hR : Rel (accV VScFinal vk) c (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) :=
            KM.extractM hpre hvx rfl hsnq hpost
          by_cases hD : InDomFinal c π L
          · obtain ⟨⟨hpin, -⟩, cl, hma, htie, hgw⟩ := hpost rfl
            obtain ⟨hI, hO, hH⟩ := descendsBC vk P (ok₂ vk) (hF x) (hQ.q x) hp hsnq hπsz hexp hFM
              hD hfb hpin hma htie hgw
            have hTape := hdrTapeBC (c := c) (L := L) ((sizeBC_iff _).mp hπsz) hexp hFM (exBip_runB vk P (ok₂ vk) hp).1
            exact ⟨witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h),
              exFinal_B_some (accV VScFinal) (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x)
                hTape hS hb hπsz hD _ rfl hI hO hH, hR⟩
          · have hok : ok₂ vk c x = true :=
              (ok_schemeB16 vk P (ok₂ vk) c x).symm.trans (ExBip_ok hp)
            have hkey : (hdrView P17B x).vk = vk := (hdrB_of_ok hok).2.2.1
            have hkPi : hdrKeyFinal π = vk := by
              unfold hdrKeyFinal; rw [ite_eq_left hb]
              exact (hdrKey6BC_eq_of_front hπsz hexp hFM).trans (by rw [← (exBip_runB vk P (ok₂ vk) hp).1]; exact hkey)
            rw [show EX c π L = search (accV VScFinal) (hdrKeyFinal π) c by
              unfold EX EXFinal; rw [ite_eq_left hS, ite_eq_right hD], hkPi]
            exact search_spec_acc (fun _ _ hp' => sFits_accV_final hp') ⟨_, hR⟩
    · set KM := KMfailB16 vk
      have hNoFS := noMerkleFS_schemeB16_fail vk
      have hProg := mchgProgOK_schemeB16_fail vk
      have hε : εUnified KM ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := εUnified_le_of_le_εIB KM zero_le
      refine ks_of_unified KM hNoFS hProg hε (fun H c π => V_queries_le VScFinal H (hq H) vk c π) ?_
      intro L c π hlen hoff hμ hacc
      obtain ⟨hbm, -, -, -, hμ4⟩ := muUnified_lt_one hoff hμ
      have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
      cases hS : isS π
      · obtain ⟨w, hw, hR⟩ := V_W_runLog VScFinal vk c π hS hacc
        exact ⟨w, by dsimp only [EX]; rw [wBranchFinal _ c π L hS, hw], hR⟩
      · rw [V_S VScFinal vk c π hS] at hacc
        cases hb : Lvm6.Cert.isB π
        · rw [VScFinal_notB vk c π hb] at hacc
          exact inner4_branch_extract hlen hfb hμ4 hS hb hacc
        · rw [VScFinal_isB vk c π hb] at hacc
          exact absurd (hRep L vk c π hacc).1 hfl
  · rw [show (XB.submissionOfB VScFinal EX extXFinal).δ = 0 from submissionOf_δ VScFinal EX extXFinal]
    exact complete VScFinal _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB VScFinal EX extXFinal).ε = (2 : ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε VScFinal EX extXFinal]; rfl,
      by rw [show (XB.submissionOfB VScFinal EX extXFinal).δ = 0 from
        submissionOf_δ VScFinal EX extXFinal]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, submissionOf, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **End-to-end `CertificateR` for `Lvm6.CombinedCert.submissionCompact`.** -/
theorem certifiedCompact : CertificateR XB.declared6B submissionCompact :=
  certifiedCompactG P₂
    (fun hG hB0 hB1 x =>
      (specB V.iBdep x (staticB_any hG hB0 hB1 x)).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge le_rfl le_rfl)
    (fun hG hB0 hB1 x =>
      (specBMchg V.iBdep x (staticB_any hG hB0 hB1 x)).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge)
    followsP₂ qlenAll_P₂
    (fun vk => mchgProgOK_schemeB16 vk (ok₂ vk))
    (fun L vk c π => VSBcompact_replays L vk c π)

end Lvm6.CombinedCert
