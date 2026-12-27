import PackedCertificate
import Lvm6UnifiedPot
import PackedBundle0049
import Lvm6NodeBThm
import PackedBundle0124
import PackedBundle0296

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
namespace Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.UnifiedPot (not_fullBad4_of_not_fullBad)
open Lvm6.CombinedWire (VScFinal_notB)
-- Adapted from #674 CombinedCert for the packed parent and extractor.
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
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
private theorem extract_getBang_lt {π : ByteArray} {n i : ℕ} (hi : i < n) (hn : n ≤ π.size) :
    (π.extract 0 n).get! i = π.data.getD i 0 := by
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hn]
  have h2 : i < (π.extract 0 n).data.size := by change i < (π.extract 0 n).size; omega
  have h3 : i < π.data.size := by change i < π.size; omega
  show (π.extract 0 n).data.getD i 0 = π.data.getD i 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3, Option.getD_some]
  simp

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
  · simp only [ite_eq_right h16] at h
    have hml : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
    rw [hml] at h
    by_cases hsz : π.size < modeHdrLen4 π
    · rw [ite_eq_left hsz] at h; exact absurd h hretF
    · rw [ite_eq_right hsz] at h
      cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π))
      · rw [hhdr] at h; simp only [Bool.not_false, ↓reduceIte] at h; exact absurd h hretF
      · exact ⟨Nat.le_of_not_lt hsz, rfl⟩

/-- Every child proof accepted by `VInner4Acc vk` has magic `'S'`/`0x02`, hence is accepted by `accV succinct vk`! -/
theorem accV_succinct_of_VInner4Acc (vk c : Digest) (p : Signed)
    (h : VInner4Acc vk c p = true) : accV succinct vk c p = true := by
  have hseq : (VInner4Fast (guardGate4 FInner4Concrete) vk c p.π).runSeq p.tr = some true := by
    unfold VInner4Acc accWith at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨hsz, hhdr⟩ := vInner4_runSeq_accept_hdr hseq
  obtain ⟨hS, hNotB⟩ := isS_and_not_isB_of_hdrOkWith4 hsz hhdr
  unfold accV
  have hVeq : Vwith succinct vk c p.π = VInner4Fast (guardGate4 FInner4Concrete) vk c p.π := by
    rw [V_S succinct vk c p.π hS, inner_unchanged vk c p.π hNotB, VScFinal_notB vk c p.π hNotB]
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

theorem sFits_accV_final {vk c : Digest} {p : Signed} (h : accV succinct vk c p = true) :
    SFits p := by
  have hacc : (XB.submissionOfB succinct (EXFinal (accV succinct)) extXFinal).acc vk c p = true := by
    have heq : (XB.submissionOfB succinct (EXFinal (accV succinct)) extXFinal).acc = accV succinct :=
      acc_eq succinct _ rfl rfl
    rwa [heq]
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) hacc

theorem inner_eq (terminal : XIR) (A : Digest → Digest → Signed → Bool) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = false) (hpos : 0 < π.size)
    (hD : InDomFinal c π L) :
    extractor terminal A c π L =
      decodeWit (semXIR (extractorInput c π L).toArray decInner4
        (initStFinal (extractorInput c π L))).o.toList := by
  rw [extractor, ite_eq_left hS, ite_eq_left hD]
  exact inner_den terminal decInner4 hS hB hpos
    (lt_of_le_of_lt hD.1 (by unfold outCap; decide))
/-! ## 3. Shared `VInner4` (`0x02`) branch extractor (in-domain `decInner4_sem` + out-of-domain `search`) -/

private theorem rel_of_inner4ModeWitness {vk c : Digest} {hdr : ByteArray} {b : ℕ} {w : Wit}
    (h : Inner4ModeWitness (VInner4Acc vk) c hdr b w) :
    Rel (accV succinct vk) c w := by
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
        exact ⟨h.2.2.1, accV_succinct_of_VInner4Acc vk c₁ p₁ h.2.2.2.1,
          accV_succinct_of_VInner4Acc vk c₂ p₂ h.2.2.2.2⟩
    | succ b'' =>
      cases b'' with
      | zero =>
        cases w with
        | leaf _ => exact h.elim
        | node c₁ c₂ p₁ p₂ =>
          exact ⟨h.2.2.1, accV_succinct_of_VInner4Acc vk c₁ p₁ h.2.2.2.1,
            accV_succinct_of_VInner4Acc vk c₂ p₂ h.2.2.2.2⟩
      | succ _ => cases w <;> exact h.elim

private theorem digestAt_88_extract {π : Proof} (hsz : modeHdrLen4 π ≤ π.size) :
    Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 = Lvm.digestAt π 88 := by
  have h120 : 120 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, Vector.getElem_ofFn]
  rw [extract_getBang_lt (by omega) hsz]
  rfl

theorem inner4_branch_extract (terminal : XIR) {vk c : Digest} {π : Proof} {L : Log}
    (hlen : L.length ≤ logCap) (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hS : isS π = true) (hNotB : Lvm6.Cert.isB π = false)
    (hacc : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ∃ w, extractor terminal (accV succinct) c π L = some w ∧ Rel (accV succinct vk) c w := by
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
  · rw [inner_eq terminal (accV succinct) hS hNotB (by omega) hD]
    exact decInner4_sem (accV_succinct_of_VInner4Acc vk) hGuard hKs hbMode rfl h16 hszHdr hhdr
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
    have hEx : ∃ w, Rel (accV succinct vk) c w := by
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
    rw [extractor, ite_eq_left hS, ite_eq_right hD, hvk]
    exact search_spec_acc (fun _ _ hp' => sFits_accV_final hp') hEx

end Packed674.Machine
