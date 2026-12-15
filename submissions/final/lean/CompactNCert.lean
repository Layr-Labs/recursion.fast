-- Short-nonce Shape-B extractor (`frontIRBN`, `fillIRBN`, `descBcN`, `extXU3N`, `EXU3N`) and
-- full end-to-end `CertificateR declared6 submissionShort` for `VSBshort`: `CompactBCert` with the short proof's
-- front (`CompactNFront`: the plain runs' offset map, the trailers, the chain with trailers).
import CompactNFront

set_option autoImplicit false

namespace Lvm6.CompactN

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB FrontSegB frontHeapB pick6_eq_decDB BackB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU ΦU K0 K1 K3 εFS_K3 V3_off V3_v2 V3_on Ex3_off Ex3_on
  extA3 isBH isB isBH_take Rel_mono3 DD VScU3_not_isB VScU3_isB VSc6_isF VScU_not_isF refA
  esc_of_forall commitsIn_of_follows)
open Lvm6.VB (P₂ ok₂ SIB followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf K0_εB_eq)
open scoped NNReal ENNReal

open Lvm6.CompactB (regions frontBytes payloadBytes)

attribute [local irreducible] nvTabBN

/-! ## The short front and fill -/

/-- Short cap tape words `5 + mapRawOffN (8 * (capWB i - 5)) / 8`. -/
def capWBN : Nat → Nat
  | 0 => 194
  | 1 => 3974
  | 2 => 4025
  | _ => 4072

def readsIRBN : XIR :=
  .seq (XB.readGB 0 bXB pLBN (capWBN 0) (wBB 0))
    (.seq (XB.readGB 1 bXB pLBN (capWBN 1) (wBB 1))
      (.seq (XB.readGB 2 bXB pLBN (capWBN 2) (wBB 2))
        (XB.readGB 3 bXB pLBN (capWBN 3) (wBB 3))))

/-- The short front: the log index, the trailers, the chain, the four caps' rows. -/
def frontIRBN : XIR := .seq (idxIR4 bXB pLBN) (.seq (nvIR nvTabBN) (.seq chainBN readsIRBN))

/-- Map a `fillTabB` copy entry: memory copies (`true`) stay unchanged; proof-tape copies (`false`) remap through `mapRawOffN`. -/
def mapFillEntN (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (false, 5 + mapRawOffN (8 * (e.2.1 - 5)) / 8, e.2.2)

def fillTabBN : List (Bool × Nat × Nat) := fillTabB.map mapFillEntN

def fillIRBN : XIR := cpsIR fillTabBN

def descBcN : XIR := .seq fillIRBN (descB FDep)

/-! ## Decided static facts of the short front & fill -/

theorem fillReqs_inRegionN :
    reqsB.all (fun r =>
      match XB.srcsB.getD r.1 default with
      | .rd off w => inRegion8N off w && decide (mapRawOffN (off + 8) = mapRawOffN off + 8)
      | _ => true) = true := by
  decide +kernel

theorem fillTabBN_facts :
    fillTabBN.all (cpOK 33554432 67108864) = true ∧
    (fillTabBN.map fun e => e.2.2) = (fillTabB.map fun e => e.2.2) ∧
    fillTabBN.length = 230 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fillTabBN, List.all_map, List.all_eq_true]
    intro e he
    have hok := List.all_eq_true.mp fill_okB.1 e he
    simp only [Function.comp_apply, mapFillEntN]
    rcases e with ⟨b, src, dst⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, cpOK, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      have hm := mapRawOffN_le (8 * (src - 5))
      have hsrc : 5 + mapRawOffN (8 * (src - 5)) / 8 < 2 ^ 64 := by
        have hdiv : mapRawOffN (8 * (src - 5)) / 8 ≤ max (src - 5) (wBytes / 8) := by
          rcases le_total (8 * (src - 5)) wBytes with hle | hle
          · rw [max_eq_right hle] at hm
            exact le_trans (Nat.div_le_div_right (c := 8) hm) (le_max_right _ _)
          · rw [max_eq_left hle] at hm
            have h8 : (8 * (src - 5)) / 8 = src - 5 := by omega
            have hle' := Nat.div_le_div_right (c := 8) hm
            rw [h8] at hle'
            exact le_trans hle' (le_max_left _ _)
        unfold wBytes at hdiv
        have hlt : src < 2 ^ 64 := hok.2
        omega
      exact ⟨hok.1, hsrc⟩
    · exact hok
  · unfold fillTabBN mapFillEntN
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨b, src, dst⟩ _
    cases b <;> rfl
  · rw [fillTabBN, List.length_map]; exact fill_okB.2.2.2.2.2.2

/-! ## Short front & fill semantics -/

theorem read_stepBN {c : Digest} {π raw : Proof} {L : Log}
    (hπ : π.size = pzBN) (hM : ShortMatches π raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hInv : Inv s.M) (hsz : bXB + L.length + L.length ≤ s.M.size)
    {i : Nat} (hi : i < 4) (s₂ : St) (hInv₂ : Inv s₂.M) (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s).M (bXB + a)) :
    (∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBN (capWBN i) (wBB i)) s₂).M
        (wBB i + occB i * p + t) = (XB.rowsB i L (XB.capB raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBN (capWBN i) (wBB i)) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBN (capWBN i) (wBB i)) s₂).M
      (bXB + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s).M (bXB + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBN (capWBN i) (wBB i)) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBN (capWBN i) (wBB i)) s₂).M.size = s.M.size := by
  have hnum : inRegion8N (8 * (capWB i - 5)) (32 * 2 ^ XB.lvB i) = true ∧
      5 + mapRawOffN (8 * (capWB i - 5)) / 8 = capWBN i ∧
      8 * (capWB i - 5) + 32 * 2 ^ XB.lvB i ≤ pzB ∧
      capWBN i + 4 * 2 ^ XB.lvB i < 2 ^ 62 ∧ regs ≤ wBB i ∧ wBB i + occB i * 2 ^ htB i ≤ bXB := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      refine ⟨by decide +kernel, by decide +kernel,
        by norm_num [capWB, XB.lvB, pzB],
        by norm_num [capWBN, XB.lvB],
        by norm_num [regs, wBB],
        by norm_num [wBB, occB, htB, bXB]⟩
  obtain ⟨hreg, hcwEq, n1, n2, n3, n4⟩ := hnum
  have hcap : ∀ e (he : e < (XB.capB raw i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capWBN i + 4 * e + m) 0 =
        (packBytes (XB.capB raw i)[e].toList).getD m 0 := by
    intro e he m hm
    have hlen : (XB.capB raw i).length = 2 ^ XB.lvB i := capOf6_length _ _ _
    have hpos : 0 < 32 * 2 ^ XB.lvB i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hlt : 8 * (4 * e + m) < 32 * 2 ^ XB.lvB i := by omega
    have hw := tape_word_eq_of_frontN (c := c) (L := L) hM hreg hpos (k := 4 * e + m) hlt
    rw [hcwEq, show 8 * (capWB i - 5) / 8 = capWB i - 5 by omega,
        show 5 + (capWB i - 5) = capWB i by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide] at hw
    rw [show capWBN i + 4 * e + m = capWBN i + (4 * e + m) by omega, hw]
    have hr := capOf6_tape c raw L (a := capWB i - 5) (lv := XB.lvB i) (by rw [hM.2.1]; exact n1) e he m hm
    have h5 : 5 ≤ capWB i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
    rw [show capWB i + (4 * e + m) = 5 + (capWB i - 5) + 4 * e + m by omega]
    exact hr
  obtain ⟨r1, r2, r3, r4⟩ := XB.readGB_sem (i := i) (bX := bXB) (pL := pLBN) (by simp [regs, bXB])
    (by simp [bXB]) (by simp [pLBN]) c π L (by rw [hπ]; rfl) hq ht s hInv hsz s₂ hInv₂ (by rw [hsz₂]; omega) hX₂
    (capOf6_length _ _ _) n2 hcap n3 n4
  exact ⟨r1, r2, fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

/-! ## Compact union extractor (`extIRU3N`, `extXU3N`, `EXU3N`) -/

def elseBN (decB : XIR) : XIR := .seq (parseIR pzBN) (.ite rIsSz decB (.blk []))

def decUIR3C (DD decG decB : XIR) : XIR :=
  .ite rIsSz (dec6 DD) (.seq (parseIR pzG) (.ite rIsSz decG (elseBN decB)))

def extIRU3N (DD decG decB : XIR) : XIR := .seq (parseIR pz6) (.ite rIsK (decUIR3C DD decG decB) wIR)

def extXU3N (DD decG decB : XIR) : XProg := toProg mem6 mpwX (extIRU3N DD decG decB)

def EXU3N (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) :
    Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden mem6 mpwX (extIRU3N DD decG decB) c π L else search A (hdrKey6 π) c)
  else decode π

structure DecOkBN (decB : XIR) : Prop where
  wf : WF decB
  safe : ∀ c (π : Proof) (L : Log), π.size = pzBN → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 →
    Safe (extractorInput c π L).toArray (extractorInput c π L).length decB
  cost : ∀ t, cost decB t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t
  outs : ∀ t, outs decB t ≤ outCap

def frontStBN (inp : List Word) : St :=
  semXIR inp.toArray frontIRBN (semXIR inp.toArray (parseIR pzBN) (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length)))))

def preOutBN (frontB descB : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR pzBN)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length))))))

def fillStBN (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRBN (frontStBN (extractorInput c π L))

theorem hasOut_frontIRBN : hasOut frontIRBN = false := by
  simp only [frontIRBN, readsIRBN, XB.readGB, chainBN, N.chainIR, hasOut, hasOut_storesIR, hasOut_nvIR]
  decide

theorem wf_chainBN : WF chainBN := N.wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

theorem wf_readsIRBN : WF readsIRBN := ⟨wf_readGIR .., wf_readGIR .., wf_readGIR .., wf_readGIR ..⟩

theorem noLoopT_readsIRBN : NoLoopT readsIRBN :=
  ⟨noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR ..⟩

theorem wf_frontIRBN : WF frontIRBN :=
  And.intro (wf_idxIR4 _ _) (And.intro (wf_nvIR nvTabBN) (And.intro wf_chainBN wf_readsIRBN))

theorem cost_readsIRBN (t : Nat) : cost readsIRBN t = 2373284003896 + 3 := by
  simp only [readsIRBN, cost, XB.cost_readGB]
  norm_num [htB, XB.lvB, occB]

theorem descOkGBcN : XB.DescOkGB descBcN := by
  have hp : PartOk fillIRBN 4834 := by
    have hl := fillTabBN_facts.2.2
    unfold fillIRBN
    generalize fillTabBN = tab at hl ⊢
    have h := partOk_cpsIR tab
    rw [hl] at h
    norm_num at h
    exact h
  exact XB.descOkGB FDep hp (by norm_num)

theorem decOkBN_main : DecOkBN (XB.decBOf frontIRBN descBcN) where
  wf := ⟨wf_frontIRBN, descOkGBcN.wf, XB.wf_nodeOutIRB⟩
  safe c π L hs hq ht := by
    refine .seq (.seq ?_ (.seq (safe_of_noLoopT (P := nvIR nvTabBN) (noLoopT_nvIR nvTabBN)) (.seq ?_ (safe_of_noLoopT noLoopT_readsIRBN))))
      (.seq (safe_of_noLoopT descOkGBcN.noLoopT) (safe_of_noLoopT XB.noLoopT_nodeOutIRB))
    · exact safe_idxIR4 _ _ (by simp only [pLBN]; norm_num) (tape_count_le4 c π L (by rw [hs]; rfl) ht)
    · exact N.safe_chainIR c π L (by rw [hs]; rfl) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
        (nw_sd6 _ (by decide) (by decide) (by decide))
  cost t := by
    have hr := cost_readsIRBN t
    have hd := descOkGBcN.cost t
    have hc : cost chainBN t = 34 + 9 * tabBN.length + cost sd6 t + t / 5 * 24 + t * 168 := N.cost_chainIR _ _ _ _ _
    rw [cost_sd6, tabBN_length, chainOKB.2.1] at hc
    have hn : cost (nvIR nvTabBN) t ≤ 12954 := by
      have := cost_nvIR t nvTabBN
      rw [nvTabBN_facts.2.2] at this
      exact this
    have e : cost (XB.decBOf frontIRBN descBcN) t = cost (idxIR4 bXB pLBN) t +
        (cost (nvIR nvTabBN) t + (cost chainBN t + cost readsIRBN t + 1) + 1) +
        1 + (cost descBcN t + cost XB.nodeOutIRB t + 1) + 1 := rfl
    rw [e, cost_idxIR4, hr, XB.cost_nodeOutIRB, hc]
    generalize cost (nvIR nvTabBN) t = cn at hn ⊢
    have h47 : (2 : Nat) ^ 47 - 2 ^ 32 = 140733193388032 := by norm_num
    have h47b : (2 : Nat) ^ 47 - 2 ^ 42 = 136339441844224 := by norm_num
    rw [h47]
    rw [h47b] at hd
    generalize cost descBcN t = cd at hd ⊢
    omega
  outs t := by
    have h1 := XB.outs_nodeOutIRB t
    simp only [XB.decBOf, frontIRBN, readsIRBN, XB.readGB, chainBN, outs, outs_idxIR4, outs_readGIR, descOkGBcN.outs,
      outs_nvIR, N.outs_chainIR _ _ t _ (show outs sd6 t = 0 by simp [sd6, outs]), outCap]
    omega

theorem sizeIR_decBN : sizeIR (XB.decBOf frontIRBN descBcN) ≤ 386100 := by
  have h1 : sizeIR fillIRBN ≤ 4834 := by
    have h := sizeIR_cpsIR fillTabBN
    rw [fillTabBN_facts.2.2] at h
    exact h
  have h2 := sizeIR_descB_FDep
  have hdesc : sizeIR descBcN ≤ 300000 := by
    rw [descBcN, sizeIR_seq]
    generalize sizeIR fillIRBN = a at h1 ⊢
    generalize sizeIR (descB FDep) = b at h2 ⊢
    omega
  have hc : sizeIR chainBN ≤ 27500 := by
    have hn := chainOKB.2.1
    rw [chainBN, N.sizeIR_chainIR, tabBN_length, hn]
    have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
    omega
  have hr : sizeIR readsIRBN = 2255 := by simp only [readsIRBN, XB.readGB, sizeIR, sizeIR_readGIR]
  have hi : sizeIR (idxIR4 bXB pLBN) = 294 := by
    simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
      List.length_cons, List.length_nil, List.length_append]
    norm_num
  have hnv : sizeIR (nvIR nvTabBN) ≤ 12954 := by
    have := sizeIR_nvIR nvTabBN
    rw [nvTabBN_facts.2.2] at this
    exact this
  rw [XB.decBOf, frontIRBN, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, hr, XB.sizeIR_nodeOutIRB, hi]
  generalize sizeIR (nvIR nvTabBN) = nv at hnv ⊢
  generalize sizeIR chainBN = c at hc ⊢
  generalize sizeIR descBcN = d at hdesc ⊢
  omega

theorem wf_extIRU3N {DD decG decB : XIR} (h6 : WF (dec6 DD)) (hG : WF decG) (hB : WF decB) :
    WF (extIRU3N DD decG decB) :=
  ⟨wf_parseIR _, ⟨h6, wf_parseIR _, hG, wf_parseIR _, hB, by simp [WF]⟩, wf_wIR⟩

theorem fuel_coversU3N {DD decG decB : XIR} (h6 : ∀ t, cost (dec6 DD) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (hG : ∀ t, cost decG t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t) (hB : ∀ t, cost decB t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (t : Nat) : mem6 + mpwX * t + cost (extIRU3N DD decG decB) t + 8 ≤ fuel6 t := by
  have a := h6 t; have b := hG t; have b' := hB t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  simp only [extIRU3N, decUIR3C, elseBN, cost, cost_parseIR, cost_wIR, List.length_nil, mem6, mpwX, fuel6] at *
  generalize blkSteps 0 = z at e
  (clear * - a b b' e; omega)

theorem sizeU3N_gen {DD decG decB : XIR} (h : sizeIR (dec6 DD) + sizeIR decG + sizeIR decB ≤ 2 ^ 20 - 512) :
    (extXU3N DD decG decB).body.size ≤ progCap := by
  rw [extXU3N, body_size_toProg]
  have e : sizeIR (extIRU3N DD decG decB) = 3 * sizeIR (parseIR 0) + sizeIR (dec6 DD) + sizeIR decG +
      sizeIR decB + sizeIR (.blk []) + sizeIR wIR + 7 := by
    simp only [extIRU3N, decUIR3C, elseBN, sizeIR_seq, sizeIR, sizeIR_parseIR pzG, sizeIR_parseIR pz6,
      sizeIR_parseIR pzBN]
    omega
  have hw : sizeIR wIR + sizeIR (parseIR 0) + 3 + sizeIR (.blk []) = 53 := by
    have := sizeIR_extIRWith 0 (.blk [])
    simp only [extIRWith, sizeIR_seq, sizeIR] at this ⊢
    omega
  have hp : sizeIR (parseIR 0) ≤ 53 := by omega
  rw [e]
  simp only [progCap]
  omega

theorem sizeU3N :
    (extXU3N DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN)).body.size ≤ progCap := by
  refine sizeU3N_gen ?_
  have h1 := sizeIR_dec6_le DD
  have h2 : sizeIR DD = sizeIR fillIR + sizeIR (descX6 (LvD FDep) finX) + 1 := sizeIR_seq _ _
  have h2a := sizeIR_fillIR
  have h2b := XB.sizeIR_descX6D
  have h3 := sizeIR_decGOf_le XG.descG
  have h4 := XG.sizeIR_descG
  have h4a := XG.sizeIR_fillIR
  have h4b := XG.sizeIR_descX6G
  have h4e : sizeIR XG.descG = sizeIR XG.fillIR + sizeIR (XG.descX6 (XG.LvD FDep) XG.finX) + 1 := by rw [XG.descG, sizeIR_seq]
  have h5 := sizeIR_decBN
  generalize sizeIR (dec6 DD) = a at h1 ⊢
  generalize sizeIR DD = b at h1 h2
  generalize sizeIR (decGOf frontIRG XG.descG) = g at h3 ⊢
  generalize sizeIR XG.descG = gd at h3 h4 h4e
  generalize sizeIR (XB.decBOf frontIRBN descBcN) = decb at h5 ⊢
  omega

theorem o_elseBN (decB : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 4 0 ≠ BitVec.ofNat 64 pzBN) : (semXIR I (elseBN decB) s).o = s.o := by
  rw [elseBN, semXIR_seq, semXIR_ite, parse_regs pzBN I s hM, if_neg h, if_pos rfl]
  simp only [semXIR, runPrims_nil, parse_o]

theorem o_extIRU3N (DD decG decB : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 5 0 &&& 0xFF = kindS → I.getD 4 0 ≠ BitVec.ofNat 64 pzBN) :
    (semXIR I (extIRU3N DD decG decB) s).o = (semXIR I (extIRU DD decG) s).o := by
  have hk5 := Lvm6.W.parse_isK pz6 I s hM
  have h1 : Inv (semXIR I (parseIR pz6) s).M := inv_sem I (wf_parseIR _) hM
  rw [extIRU3N, extIRU, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
  generalize semXIR I (parseIR pz6) s = s1 at hk5 h1
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, decUIR3C, decUIR, semXIR_ite, semXIR_ite]
    by_cases hz : rd s1.M rIsSz = 0
    · rw [if_pos hz, if_pos hz, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
      have hK : I.getD 5 0 &&& 0xFF = kindS := by
        by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
      have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
      generalize semXIR I (parseIR pzG) s1 = s2 at h2
      by_cases hz2 : rd s2.M rIsSz = 0
      · rw [if_pos hz2, if_pos hz2, o_elseBN decB I s2 h2 (h hK)]
        simp only [semXIR, runPrims_nil]
      · rw [if_neg hz2, if_neg hz2]
    · rw [if_neg hz, if_neg hz]

theorem EXU3N_eq (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) {c : Digest} {π : Proof} {L : Log}
    (hπ : π.size < 2 ^ 64) (hs : π.size ≠ pzBN) : EXU3N A DD decG decB c π L = EXU A DD decG c π L := by
  unfold EXU3N EXU
  by_cases hS : isS π = true
  · rw [if_pos hS, if_pos hS]
    by_cases hD : W.InDomW c π L
    · rw [if_pos hD, if_pos hD, Eden, Eden, den, den]
      have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
      rw [o_extIRU3N DD decG decB _ _ (inv_initSt (Nat.le_add_right_of_le hreg)) fun _ => by
        rw [getD_toArray, tape_getD4]
        intro he
        exact hs (toWord_inj_lt hπ (by simp only [pzBN, frontN, wBytes, naBytes, payloadBytes]; norm_num) he)]
    · rw [if_neg hD, if_neg hD]
  · rw [if_neg hS, if_neg hS]

theorem wBranchU3N (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXU3N A DD decG decB c π L = decode π := by
  rw [EXU3N, if_neg (by simp [hW])]

theorem edenU3N_W (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden mem6 mpwX (extIRU3N DD decG decB) c π L = decode π := by
  rw [← edenU_W DD decG c π L hπ hW, Eden, Eden, den, den]
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  rw [o_extIRU3N DD decG decB _ _ (inv_initSt (Nat.le_add_right_of_le hreg)) fun hK he => ?_]
  rw [getD_toArray, tape_getD4] at he
  have hsz := toWord_inj_lt hπ (by simp only [pzBN, frontN, wBytes, naBytes, payloadBytes]; norm_num) he
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    rw [← this, hsz]; decide
  have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
  have h2 := congrArg BitVec.toNat hK
  rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
  have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
  have hg : π.data.getD 0 0 = sByte := by
    rw [Array.getD_eq_getD_getElem?, h0]; exact hb
  simp [isS, hg] at hW

theorem haltsU3N {DD decG decB : XIR} (hD : DescOk6 DD) (hG : DecOkG decG) (hB : DecOkBN decB) (c : Digest)
    (π : Proof) (L : Log) (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extXU3N DD decG decB).run (extractorInput c π L) (fuel6 (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRU3N (wf_dec6 hD) hG.wf hB.wf
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  generalize hs0 : initSt (mem6 + mpwX * inp.length) = s0 at h0
  generalize hI : inp.toArray = I at h4
  have hsz : ∀ (pz : Nat) (s : St), Inv s.M → pz < 2 ^ 64 → rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0 →
      π.size = pz := by
    intro pz s hs hpz h
    rw [parse_regs pz I s hs, h4] at h
    by_contra hne
    refine h (if_neg fun he => hne (toWord_inj_lt (by (clear * - ha; omega)) hpz he))
  have h1 : Inv (semXIR I (parseIR pz6) s0).M := inv_sem I (wf_parseIR _) h0
  have hpo : (semXIR I (parseIR pz6) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  have hpi := hsz pz6 s0 h0 (by simp only [pz6]; norm_num)
  generalize hs1 : semXIR I (parseIR pz6) s0 = s1 at h1 hpi hpo
  have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
  have hpG := hsz pzG s1 h1 (by simp only [pzG]; norm_num)
  have hpo2 : (semXIR I (parseIR pzG) s1).o = #[] := by rw [parse_o, hpo]
  generalize hs2 : semXIR I (parseIR pzG) s1 = s2 at h2 hpG hpo2
  have h3 : Inv (semXIR I (parseIR pzBN) s2).M := inv_sem I (wf_parseIR _) h2
  have hpB := hsz pzBN s2 h2 (by simp only [pzBN, frontN, wBytes, naBytes, payloadBytes]; norm_num)
  have hpo3 : (semXIR I (parseIR pzBN) s2).o = #[] := by rw [parse_o, hpo2]
  generalize hs3 : semXIR I (parseIR pzBN) s2 = s3 at h3 hpB hpo3
  have hB' : BoundsOk I inp.length (extIRU3N DD decG decB) s0 := by
    rw [extIRU3N, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz6 _ _) (wf_parseIR _) _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [if_pos hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) wf_wIR _ h1
    · rw [if_neg hk, decUIR3C, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [if_pos hz, boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_parseIR pzG _ _) (wf_parseIR _) _ h1, ?_⟩
        rw [hs2, boundsOk_ite]
        by_cases hz2 : rd s2.M rIsSz = 0
        · rw [if_pos hz2, elseBN, boundsOk_seq]
          refine ⟨boundsOk_of_safe (safe_parseIR pzBN _ _) (wf_parseIR _) _ h2, ?_⟩
          rw [hs3, boundsOk_ite]
          by_cases hz3 : rd s3.M rIsSz = 0
          · rw [if_pos hz3]; trivial
          · rw [if_neg hz3, ← hI]
            exact boundsOk_of_safe (hB.safe c π L (hpB hz3) hq ht) hB.wf _ h3
        · rw [if_neg hz2, ← hI]
          exact boundsOk_of_safe (hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1
  have hrun := run_toProg (P := extIRU3N DD decG decB) (input := inp) (f := fuel6 inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB') (fuel_coversU3N (cost_dec6_le hD) hG.cost hB.cost _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRU3N DD decG decB) s0 = semXIR I wIR s1 := by
      rw [extIRU3N, semXIR_seq, hs1, semXIR_ite, if_pos hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hz2 : rd s2.M rIsSz = 0
      · by_cases hz3 : rd s3.M rIsSz = 0
        · have e : semXIR I (extIRU3N DD decG decB) s0 = semXIR I (.blk []) s3 := by
            rw [extIRU3N, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseBN, semXIR_seq, hs3, semXIR_ite, if_pos hz3]
          have hl : (semXIR I (extIRU3N DD decG decB) s0).o.toList.length = 0 := by
            rw [e]; simp [semXIR, hpo3]
          rw [hl]; exact Nat.zero_le _
        · have e : semXIR I (extIRU3N DD decG decB) s0 = semXIR I decB s3 := by
            rw [extIRU3N, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseBN, semXIR_seq, hs3, semXIR_ite, if_neg hz3]
          have := outs_le (I := I) inp.length decB _ hB.wf h3
            (boundsOk_of_safe (hI ▸ hB.safe c π L (hpB hz3) hq ht) hB.wf _ h3)
          rw [hpo3, ← e] at this
          have h3' := hB.outs inp.length
          simp only [Array.size_empty, Nat.zero_add] at this
          rw [Array.length_toList]; exact this.trans h3'
      · have e : semXIR I (extIRU3N DD decG decB) s0 = semXIR I decG s2 := by
          rw [extIRU3N, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
            semXIR_ite, if_neg hz2]
        have := outs_le (I := I) inp.length decG _ hG.wf h2
          (boundsOk_of_safe (hI ▸ hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2)
        rw [hpo2, ← e] at this
        have h3' := hG.outs inp.length
        simp only [Array.size_empty, Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h3'
    · have e : semXIR I (extIRU3N DD decG decB) s0 = semXIR I (dec6 DD) s1 := by
        rw [extIRU3N, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_neg hz]
      have := outs_le (I := I) inp.length (dec6 DD) _ (wf_dec6 hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1)
      rw [hpo, ← e] at this
      have h3' := outs_dec6 hD inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3'

theorem computesU3N (A : Digest → Digest → Signed → Bool) :
    Computes (extXU3N DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN))
      (EXU3N A DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN)) fuel6 := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU3N X.descOk6_FDep (X.decOkG_of XG.descOkG) decOkBN_main c π L h1 h2 h3
  have hwf := wf_extIRU3N (wf_dec6 X.descOk6_FDep) (X.decOkG_of XG.descOkG).wf decOkBN_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, mem6]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU3N, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU3N, if_neg hS, ← edenU3N_W _ _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

theorem extEqBN_tape (A : Digest → Digest → Signed → Bool) (DD decG : XIR) {frontB descB : XIR} (q : Stack)
    {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTape (extractorInput c π L).toArray x) (hS : isS π = true)
    (hlen : π.size = pzBN) (hD : W.InDomW c π L)
    (hI : Inv (preOutBN frontB descB (extractorInput c π L)).M)
    (hO : (preOutBN frontB descB (extractorInput c π L)).o = #[])
    (hH : HeapHoldsB (preOutBN frontB descB (extractorInput c π L)).M q) :
    EXU3N A DD decG (XB.decBOf frontB descB) c π L = some (witOfB x q) := by
  obtain ⟨-, t7, t8, t12⟩ := hT
  rw [EXU3N, if_pos hS, if_pos hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz6) h0
  have hzG := parse_regs pzG inp.toArray _ h1
  have h2 := inv_sem inp.toArray (wf_parseIR pzG) h1
  have hzB := parse_regs pzBN inp.toArray _ h2
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    rw [← this, hlen]; decide
  have hb0 : π.data[0]? = some sByte := by
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pzBN := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by rw [hZ]; decide
  have hZG : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pzG := by rw [hZ]; decide
  rw [if_pos hK5] at hk5
  rw [if_neg hZ6] at hz5
  rw [if_neg hZG] at hzG
  rw [if_pos hZ] at hzB
  rw [extIRU3N, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR3C, semXIR_ite, if_pos hz5, semXIR_seq,
    semXIR_ite, if_pos hzG, elseBN, semXIR_seq, semXIR_ite, if_neg (by rw [hzB]; decide), XB.decBOf, semXIR_seq,
    semXIR_seq]
  rw [show semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR pzBN)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length))))))
      = preOutBN frontB descB inp from rfl]
  rw [(XB.nodeOutIRB_sem inp.toArray _ hI x.c' x.h x.n.toNat t12 t8 t7 (UInt64.toNat_lt _)).1, hO, Array.toList_empty,
    List.nil_append, XB.out_witOfB hH]
  exact XB.decodeWit_witOfB x q

/-! ## Compact front + fill + descent on `(c, π, L)` matching `raw` -/


theorem front_semBN {c : Digest} {π raw : Proof} {L : Log}
    (hπ : π.size = pzBN) (hM : ShortMatches π raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStBN (extractorInput c π L)).M ∧ (frontStBN (extractorInput c π L)).o = #[] ∧
    (∀ i < 4, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (frontStBN (extractorInput c π L)).M (wBB i + occB i * p + t) = (XB.rowsB i L (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (frontStBN (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (frontStBN (extractorInput c π L)).o = #[] := by
    rw [frontStBN, sem_o _ _ _ hasOut_frontIRBN, parse_o, parse_o, parse_o, initSt_o]
  suffices H : Inv (frontStBN (extractorInput c π L)).M ∧
      (∀ i < 4, ∀ p < 2 ^ htB i, ∀ t < occB i,
        rdK (frontStBN (extractorInput c π L)).M (wBB i + occB i * p + t) = (XB.rowsB i L (XB.capB raw i) p).getD t 0) ∧
      (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd (frontStBN (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀a := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6) h0
  have hM₀b := inv_sem (extractorInput c π L).toArray (wf_parseIR pzG) hM₀a
  have hM₀ := inv_sem (extractorInput c π L).toArray (wf_parseIR pzBN) hM₀b
  have hz₀ : (semXIR (extractorInput c π L).toArray (parseIR pzBN) (semXIR (extractorInput c π L).toArray
      (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
      (initSt (mem6 + mpwX * (extractorInput c π L).length))))).M.size =
      mem6 + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [frontStBN, frontIRBN, readsIRBN]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pzBN) (semXIR (extractorInput c π L).toArray
    (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
    (initSt (mem6 + mpwX * (extractorInput c π L).length)))) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bXB + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [mem6, bXB, mpwX]; omega
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bXB pLBN) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bXB pLBN) s₀
  -- the trailers
  have hdst : ∀ y ∈ nvTabBN.map (fun e => e.1), N.nvB ≤ y ∧ y < N.nvB + 1024 := fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    have := List.all_eq_true.mp nvTabBN_facts.1 e he
    simp only [nvOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.2, this.1.1.2⟩
  obtain ⟨nA, nK, hMn, -, hzn⟩ := nvIR_sem (extractorInput c π L).toArray N.nvB (N.nvB + 1024) nvTabBN _ hM₁
    (by rw [hz₁, hz₀]; simp only [N.nvB, mem6]; omega) nvTabBN_facts.1 (nodup_of_sortedLt nvTabBN_facts.2.1)
  have hXn : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (nvIR nvTabBN)
      (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s₀)).M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s₀).M (bXB + a) := fun a _ =>
    nK _ (by simp only [regs, bXB]; omega) (fun hy => by
      have := hdst _ hy; simp only [N.nvB, bXB] at this; omega)
  obtain ⟨cA, cK⟩ := chainBN_sem c π raw L hM hq ht hS _ hMn
    (by rw [hzn, hz₁, hz₀]; simp only [chEnd, mem6]; omega) nA
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chainBN hMn
  have hz₂ : (semXIR (extractorInput c π L).toArray chainBN
      (semXIR (extractorInput c π L).toArray (nvIR nvTabBN)
      (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s₀))).M.size = s₀.M.size := by
    rw [size_sem, size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray chainBN
      (semXIR (extractorInput c π L).toArray (nvIR nvTabBN)
      (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s₀))).M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s₀).M (bXB + a) := fun a ha =>
    (cK _ (by simp only [regs, bXB]; omega) (Or.inr (by simp only [chEnd, bXB]; omega))).trans (hXn a ha)
  generalize semXIR (extractorInput c π L).toArray chainBN
    (semXIR (extractorInput c π L).toArray (nvIR nvTabBN)
    (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBN) s₀)) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  obtain ⟨a0, f0, x0, m0, z0⟩ := read_stepBN hπ hM hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 0 bXB pLBN (capWBN 0) (wBB 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read_stepBN hπ hM hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 1 bXB pLBN (capWBN 1) (wBB 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read_stepBN hπ hM hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 2 bXB pLBN (capWBN 2) (wBB 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  obtain ⟨a3, f3, -, m3, -⟩ := read_stepBN hπ hM hq ht s₀ hM₀ hsz (i := 3) (by norm_num) t2 m2 z2 x2
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 3 bXB pLBN (capWBN 3) (wBB 3)) t2 = t3
    at a3 f3 m3 ⊢
  have k1 : ∀ y, regs ≤ y → y < wBB 1 → rd t3.M y = rd t0.M y := fun y hy hy' => by
    rw [f3 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)),
      f2 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wBB 2 → rd t3.M y = rd t1.M y := fun y hy hy' => by
    rw [f3 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)), f2 y hy (Or.inl hy')]
  have k3 : ∀ y, regs ≤ y → y < wBB 3 → rd t3.M y = rd t2.M y := fun y hy hy' => f3 y hy (Or.inl hy')
  refine ⟨m3, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_⟩
  · have hy : ∀ k, i < k → k < 4 → wBB i + occB i * p + t < wBB k := by
      intro k hik hk
      have hpt : occB i * p + t < occB i * 2 ^ htB i := by
        calc occB i * p + t < occB i * p + occB i := by omega
          _ = occB i * (p + 1) := by ring
          _ ≤ occB i * 2 ^ htB i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
        simp only [wBB, occB, htB] at hpt ⊢ <;> omega
    have hr : regs ≤ wBB i + occB i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp only [wBB, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · rw [k3 _ hr (hy 3 (by norm_num) (by norm_num))]; exact a2 p hp t htt
    · exact a3 p hp t htt
  · have hn := chainOKB.2.1
    norm_num at hn
    have hy : ansB + 4 * p + m < wBB 0 := by simp only [ansB, wBB]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm


theorem req_smpBN {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {raw : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (XB.EvSrcB S raw L) XB.srcsB h)
    (hfill : ∀ e ∈ fillTabBN, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : Nat} (hr : (n, dst) ∈ reqsB) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := XB.ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  unfold reqOKB at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (XB.srcsB.getD n default) dst, mapFillEntN e ∈ fillTabBN := fun e he' =>
    List.mem_map.2 ⟨e, List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩, rfl⟩
  revert hev hok hmem
  cases XB.srcsB.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [mapFillEntN, cpV, if_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem req_rdBN {Mf M : Mem} {S : Scheme} {c : Digest} {π raw : Proof} {L : Log} {h : List Ev}
    (hS : S.decE = Lvm.FS.eOfBytes) (hπ : π.size = pzBN)
    (hM : ShortMatches π raw)
    (hf : List.Forall₂ (XB.EvSrcB S raw L) XB.srcsB h)
    (hfill : ∀ e ∈ fillTabBN, rd M e.2.2 = cpV (extractorInput c π L).toArray Mf e)
    {n dst : Nat} (hr : (n, dst) ∈ reqsB) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := XB.ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  have hregA := List.all_eq_true.1 fillReqs_inRegionN _ hr
  unfold reqOKB at hok
  simp only at hok hregA
  have hmem : ∀ e ∈ cpOf (XB.srcsB.getD n default) dst, mapFillEntN e ∈ fillTabBN := fun e he' =>
    List.mem_map.2 ⟨e, List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩, rfl⟩
  revert hev hok hregA hmem
  cases XB.srcsB.getD n default with
  | rd off w =>
    intro hev hok hregA hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok hregA
    obtain ⟨hregA, hmap8⟩ := hregA
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((raw.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [mapFillEntN, cpV, Bool.false_eq_true, if_false] at w0 w1
    have h8a : 8 * (5 + off / 8 - 5) = off := by omega
    have h8b : 8 * (5 + off / 8 + 1 - 5) = off + 8 := by omega
    rw [h8a] at w0
    rw [h8b] at w1
    obtain ⟨⟨start, stop, dest⟩, hmemR, h1, h2, -, -, hmap, hm8, hfb⟩ := mapRawOffN_spec_pos hregA (by decide)
    dsimp only at h1 h2 hmap
    rw [hmap8, show (mapRawOffN off + 8) / 8 = mapRawOffN off / 8 + 1 by omega] at w1
    have tw0 := tape_word_eq_of_frontN (c := c) (L := L) hM hregA (by decide) (k := 0) (by decide)
    have tw1 := tape_word_eq_of_frontN (c := c) (L := L) hM hregA (by decide) (k := 1) (by decide)
    simp only [Nat.add_zero] at tw0
    rw [show 5 + (mapRawOffN off / 8 + 1) = 5 + mapRawOffN off / 8 + 1 by omega] at w1
    rw [tw0] at w0
    rw [tw1] at w1
    have hszR : raw.size = pzB := hM.2.1
    have hpl : (packBytes raw.data.toList).length = (raw.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : (extractorInput c raw L).toArray.getD (5 + off / 8) 0 = (packBytes raw.data.toList).getD (off / 8) 0 := by
      rw [getD_toArray, tape_getD_proof c raw L (by rw [hszR]; omega), ← List.getD_eq_getElem _ 0]
    have t1 : (extractorInput c raw L).toArray.getD (5 + off / 8 + 1) 0 = (packBytes raw.data.toList).getD (off / 8 + 1) 0 := by
      rw [getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c raw L (by rw [hszR]; omega), ← List.getD_eq_getElem _ 0]
    have k0 : Lvm.FS.kOfBytes ((raw.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (raw.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (raw.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, t0, t1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

set_option maxRecDepth 8000 in
theorem descendsBN (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : (schemeBU Φ vk P₂' ok₂').Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size = pzBN) (hM : ShortMatches π raw)
    (hDom : W.InDomW c π L) (hBad : ¬ Lvm.FS.Bad L) (hp : Whir.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h)
    (hgw : Whir.GWB cl h) :
    Inv (preOutBN frontIRBN descBcN (extractorInput c π L)).M ∧
      (preOutBN frontIRBN descBcN (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBN frontIRBN descBcN (extractorInput c π L)).M (pick6 Whir.IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  obtain ⟨hc, hcm, hfor⟩ := XB.front_histB Φ vk P₂' ok₂' hF hQ hE
  obtain ⟨m1, m2, m3, m4⟩ := front_semBN (c := c) hπ hM hDom.2.1 hDom.2.2 (notStateHit_of_notBad6 hBad)
  have hszF : 67108864 ≤ (frontStBN (extractorInput c π L)).M.size := by
    rw [frontStBN, size_sem, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [mem6]; omega
  have hnodup : (fillTabBN.map fun e => e.2.2).Nodup := by
    rw [fillTabBN_facts.2.1]; exact fill_okB.2.1
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTabBN _ m1 hszF
    fillTabBN_facts.1 hnodup
  have hnotin : ∀ {y : Nat}, (y < 33554432 ∨ 67108864 ≤ y) → y ∉ fillTabBN.map fun e => e.2.2 := fun hy => by
    rw [fillTabBN_facts.2.1]; exact XB.notin_dstsB hy
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillStBN c π L).M y = rd (frontStBN (extractorInput c π L)).M y := fun y hy hy' =>
    f2 y hy (hnotin hy')
  have hRows : RowsDB (fillStBN c π L).M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ XB.rowsB i L (XB.capB raw i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw : 134217728 ≤ wBB i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          norm_num [wBB]
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (frontStBN (extractorInput c π L)).M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]
  have hSeg : FrontSegB (fillStBN c π L).M h :=
    XB.frontSeg_ofB (fun n dst hr cc he => req_smpBN (c := c) hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdBN (c := c) rfl hπ hM hfor f1 hr he)
  have hN := XB.n0_eqB hfor h1
  rw [hN] at hs
  have hsz : 2 ^ 31 ≤ (fillStBN c π L).M.size := by
    simp only [fillStBN, frontStBN, size_sem, initSt, size_runPrims, Array.size_replicate, mem6]
    omega
  have hMach := XB.mach_ofB (extractorInput c π L).toArray FDep XG.cellsOK (fillStBN c π L) f3 hsz _ _
    (frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := XB.chainDB _ (XB.LvB FDep) 32 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [XGB.lvRun_size]; exact hsz)
  rw [pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBN frontIRBN descBcN (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (descB FDep) (fillStBN c π L) := by
    unfold preOutBN descBcN fillStBN frontStBN
    rw [semXIR_seq]
  rw [hpre, descB, XGB.semXIR_descX6]
  exact ⟨y1, y2, y3⟩

/-! ## Compact knowledge certificate and final `CertificateR` -/

theorem extractB_short (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV (VScU3 VSBshort) vk) c (witOfB (hdrView P17B x) (pick6 Whir.IDB h)) := by
  obtain ⟨hp, q, hq, pB, hlen, hS, ⟨_hτ, hTG⟩, hA⟩ := hE
  obtain ⟨hcap, hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Whir.IDB h = q := Cert.pick6_eq (I := Whir.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB hcap VSBshort vk c (hdrView P17B x) q hc hvk hb hx ⟨pB, hlen, hS, hTG, hA⟩

set_option maxRecDepth 4000 in
/-- Abstracted over `P` (like `Lvm6.VB.KBg`) so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBshortG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSBshort) vk)) :=
  kcertOfInv (S := schemeBU (ΦU hB) vk P (ok₂ vk)) (εI := εI6) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
    SI zero_le_εI6 (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εI6_add_εL6_lt_one (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Whir.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_short hB vk ((ok_schemeBU (ΦU hB) vk P (ok₂ vk) c x).symm.trans hok)
      (And.left hE))

theorem ext_of_avail_shortG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (vk : Digest)
    (L : Log) (c : Digest) (raw : Proof) (x : List UInt8) (h : List Ev) (hb : isB raw = true)
    (hμ : Scheme.μ (K3 hB VSBshort P (ok₂ vk) vk (KBshortG P SI hF hB vk)) L < 1)
    (hacc : ((scheme3 (ΦU hB) vk P (ok₂ vk)).V c raw).runLog L = some true)
    (hE : (schemeBU (ΦU hB) vk P (ok₂ vk)).Ex (fun _ x h => (x, h)) c raw L = some (x, h)) :
    Whir.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
      (∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h) ∧ Whir.GWB cl h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ := Scheme.final_good _ L c raw hμ hacc
  have hFB : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
    fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  have hE3 := (Ex3_on (ΦU hB) vk P (ok₂ vk) hFB
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = true := by
    rw [(Cert.Ex_hdrB (Φ := ΦU hB) (vk := vk) (P₂ := P) (ok₂ := ok₂ vk) hE).1, isBH_take raw _ (by decide)]; exact hb
  change (if isBH x = true then P x else _).Reachable h at hr
  change (if isBH x = true then P x else _).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then (KBshortG P SI hF hB vk).B x h else _) at hBd
  rw [hxb] at hr ha hBd
  simp only [↓reduceIte] at hr ha hBd
  have hD : (SI x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  obtain ⟨⟨hp, -⟩, hrg⟩ := (SI x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  exact ⟨hp, hrg⟩

theorem hdr824_eq_of_frontN {π raw : Proof} (hπ : π.size = pzBN)
    (hM : ShortMatches π raw) :
    π.data.toList.take 824 = raw.data.toList.take 824 := by
  have hreg : inRegion8N 0 824 = true := by decide +kernel
  have hex := extract_eq_of_frontN hM hreg (by decide)
  have hmap : mapRawOffN 0 = 0 := by decide +kernel
  rw [hmap, Nat.zero_add] at hex
  have := congrArg (fun b : ByteArray => b.data.toList) hex
  simpa [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop] using this

theorem hdrTapeBN {c : Digest} {π raw : Proof} {L : Log} {x : List UInt8}
    (hπ : π.size = pzBN) (hM : ShortMatches π raw)
    (hx : x = raw.data.toList.take (V.hdrLen (toV P17))) :
    HdrTape (extractorInput c π L).toArray (hdrView P17B x) := by
  have hhl : V.hdrLen (toV P17) = 824 := rfl
  have htake : x = π.data.toList.take (V.hdrLen (toV P17)) := by
    rw [hx, hhl, ← hdr824_eq_of_frontN hπ hM]
  have hH : V.hdrLen (toV P17) ≤ π.size := by rw [hπ, hhl]; decide
  rw [htake]
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact X.tape_u64 (o := 8) (by norm_num) (by rw [hhl]; decide) hH
  · exact X.tape_u64 (o := 16) (by norm_num) (by rw [hhl]; decide) hH
  · exact X.tape_digest (o := 24) (by norm_num) (by rw [hhl]; decide) hH hi
  · have hl : (packBytes (hdrView P17B (π.data.toList.take (V.hdrLen (toV P17)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact X.tape_digest (o := 56) (by norm_num) (by rw [hhl]; decide) hH (by simpa using h1)

theorem hdrKey6_eq_of_frontN {π raw : Proof} (hπ : π.size = pzBN)
    (hM : ShortMatches π raw) :
    X.hdrKey6 π = X.hdrKey6 raw := by
  unfold X.hdrKey6
  have hhl : hdrLen P17 = 824 := rfl
  rw [hhl, hdr824_eq_of_frontN hπ hM]

/-- **The short Shape-B submission** (`P17` + compact `P17B` with pruned 32-byte multiproofs and short nonces). -/
def submissionShort : Submission :=
  { submissionOf (VScU3 VSBshort)
      (EXU3N (accV (VScU3 VSBshort)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN))
      (extXU3N DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN)) with
    V := VTw.VwithS (VScU3 VSBshort) }

theorem submissionShort_eq :
    submissionShort = submissionOf (VScU3 VSBshort)
      (EXU3N (accV (VScU3 VSBshort)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN))
      (extXU3N DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN)) := by
  simp only [submissionShort, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

theorem hEA_U3N :
    ∀ c π L, π.size = X.pz6 →
      EXU3N (accV (VScU3 VSBshort)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN) c π L =
        EX6D (accV (VScU3 VSBshort)) DD c π L := fun c π L hs => by
  rw [EXU3N_eq _ _ _ _ (by rw [hs]; simp only [X.pz6]; norm_num) (by rw [hs]; simp only [X.pz6, pzBN, frontN, wBytes, naBytes, payloadBytes]; omega)]
  exact X.EXU_P17 _ _ _ hs

/-- **End-to-end `CertificateR` for `submissionShort`** (abstracted over `P` so Lean never unfolds `progB`). -/
theorem certifiedShortG (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
        ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : Lvm6.VB.QLenAll P)
    (hRef : ∀ (hB : V.staticOk6 V.base6 = true) vk L c raw,
      isS raw = true → isB raw = true → (Lvm6.VB.VSB vk c raw).runLog L = some true →
      ((schemeBU (ΦU hB) vk P (ok₂ vk)).V c raw).runLog L = some true) :
    CertificateR declared6 submissionShort := by
  rw [submissionShort_eq]
  set EX := EXU3N (accV (VScU3 VSBshort)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN)
  set extX := extXU3N DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBN descBcN)
  have hq : ∀ H vk c π, isS π = true → ((VScU3 VSBshort vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 VSBshort queries_VSBshort H vk c π
  have hc : Computes extX EX fuel6 := computesU3N (accV (VScU3 VSBshort))
  have hsz : extX.body.size ≤ progCap := sizeU3N
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU3N _ _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · -- Knowledge soundness for `VScU3 VSBshort` under key `vk`
    by_cases hg : V.guard6 = true
    · set KBc := KBshortG P (hSIB hg) hF hg vk
      set K := K3 hg VSBshort P (ok₂ vk) vk KBc
      have hε1 : KBc.ε ≤ (K0 hg VSBshort vk).ε := by show (0 : ℝ≥0) ≤ _; exact zero_le
      have hε2 : KBc.εB ≤ (K0 hg VSBshort vk).εB := by
        have e1 : KBc.εB = εI6 + εL6 := rfl
        have e2 : (K0 hg VSBshort vk).εB = εI6 + εL6 := rfl
        rw [e1, e2]
      have hε : Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
        εFS_K3 hg VSBshort P (ok₂ vk) vk KBc hε1 hε2
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      rw [submissionOf_acc, submissionOf_ε]
      have k := (KState.congr (Scheme.kstate_of_kcert K) (V' := Vwith (VScU3 VSBshort) vk) (E' := EX) (by
        intro L c π hl hμ hacc
        cases hS : isS π
        · left
          obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 VSBshort) vk c π hS hacc
          exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
        · rw [V_S (VScU3 VSBshort) vk c π hS] at hacc
          cases hb : isB π
          · rw [VScU3_not_isB VSBshort vk c π hb] at hacc
            cases hf : V.isF π
            · have hv : ((scheme3 (ΦU hg) vk P (ok₂ vk)).V c π).runLog L = some true := by
                rw [V3_off (ΦU hg) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf]
                exact refA hg vk L c π hS hf (by rw [VScU_not_isF vk c π hf]; exact hacc)
              rcases extA3 hg VSBshort P (ok₂ vk) vk KBc EX hEA_U3N L c π hS hb hf hμ hv with hw | he
              · exact .inl hw
              · exact .inr ⟨hv, he⟩
            · rw [VSc6_isF vk c π hf] at hacc
              cases L <;> simp [OProg.runLog] at hacc
          · -- Compact Shape-B branch: replay to `raw`, extract from `π` directly (`Or.inl`)!
            left
            rw [VScU3_isB VSBshort vk c π hb] at hacc
            obtain ⟨hπsz, raw, hSraw, hBraw, hrawSz, hFM, hdep⟩ := VSBshort_replays L vk c π hacc
            have hvb : (Lvm6.VB.VSB vk c raw).runLog L = some true := by
              rw [← Lvm6.VB.VSBdeployed_VSB]; exact hdep
            have haccBU : ((schemeBU (ΦU hg) vk P (ok₂ vk)).V c raw).runLog L = some true :=
              hRef hg vk L c raw hSraw hBraw hvb
            have hacc3 : ((scheme3 (ΦU hg) vk P (ok₂ vk)).V c raw).runLog L = some true := by
              rwa [V3_on (ΦU hg) vk P (ok₂ vk) hFC c raw hBraw]
            obtain ⟨w, hw, hR⟩ := Scheme.final_law K L c raw hμ hacc3
            have hw' := hw
            rw [X.Ex_map] at hw'
            obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
            have hp : (schemeBU (ΦU hg) vk P (ok₂ vk)).Ex (fun _ x h => (x, h)) c raw L = some (x, h) :=
              (Ex3_on (ΦU hg) vk P (ok₂ vk) hFC (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans hp3
            have hxb : isBH x = true := by
              rw [(Cert.Ex_hdrB (ΦU hg) vk P (ok₂ vk) hp).1, isBH_take raw _ (by simp only [V.hdrLen]; omega)]
              exact hBraw
            have hK3 : K.ext c x h = witOfB (hdrView P17B x) (pick6 Whir.IDB h) := by
              have e := UB.kcert3_ext (S₀ := Cert.schemeU1 (ΦU hg) vk) (p := isBH) (P₂ := P) (ok₂ := ok₂ vk)
                (c₃ := V.capOfL Cert.levs3) (o₃ := V.occL Cert.levs3) (r₃ := Cert.r3 (ΦU hg) vk)
                (cB := V.capOfL (levsB P17B)) (oB := V.occL (levsB P17B))
                (rB := fun _ => some (V.rwOf (sched6B P17B))) (K1 hg VSBshort vk) KBc c x h
              simp only [hxb, ↓reduceIte] at e
              exact e
            by_cases hD : W.InDomW c π L
            · obtain ⟨hpin, cl, hma, htie, hgw⟩ :=
                ext_of_avail_shortG P (hSIB hg) hF hg vk L c raw x h hBraw hμ hacc3 hp
              obtain ⟨hI, hO, hH⟩ := descendsBN (ΦU hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
                hπsz hFM hD (Scheme.mu_lt_one hμ).1 hpin hma htie hgw
              have hTape := hdrTapeBN (c := c) (L := L) hπsz hFM (Cert.Ex_hdrB (ΦU hg) vk P (ok₂ vk) hp).1
              have hEq := extEqBN_tape (accV (VScU3 VSBshort)) DD (decGOf frontIRG XG.descG)
                (pick6 Whir.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
              rw [hK3] at hR
              exact ⟨witOfB (hdrView P17B x) (pick6 Whir.IDB h), hEq, hR⟩
            · have hok : ok₂ vk c x = true :=
                (ok_schemeBU (ΦU hg) vk P (ok₂ vk) c x).symm.trans (X.Ex_ok hp)
              have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.2.1
              have hkRaw : X.hdrKey6 raw = vk := by
                have hx : x = raw.data.toList.take (hdrLen P17) := (Cert.Ex_hdrB (ΦU hg) vk P (ok₂ vk) hp).1
                rw [X.hdrKey6, ← hx]; exact hkey
              have hkPi : X.hdrKey6 π = vk := (hdrKey6_eq_of_frontN hπsz hFM).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSBshort) vk) c w
              rw [show EX c π L = search (accV (VScU3 VSBshort)) (hdrKey6 π) c by
                unfold EX EXU3N; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩)).mono hε
      exact k.ks fun H c π => V_queries_le (VScU3 VSBshort) H (hq H) vk c π
    · have hoff : VScU3 VSBshort = W.VSoff := Cert.VScU3_off VSBshort hg (VSBshort_off hg)
      have hS := W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) hEW vk hS
  · rw [submissionOf_δ]; exact complete (VScU3 VSBshort) _ rfl rfl rfl vk
  · refine ⟨by rw [submissionOf_ε]; rfl, by rw [submissionOf_δ]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [submissionOf, fuel6, extractorBudget]; omega
  · refine ⟨?_, by simp [submissionOf, declared6], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [submissionOf, declared6]; push_cast; norm_num
    · simp [submissionOf, declared6, fuel6]
    · simp only [declared6, extractorBudget]; omega

/-- **End-to-end `CertificateR` for `submissionShort`.** -/
theorem certifiedShort : CertificateR declared6 submissionShort :=
  certifiedShortG P₂ SIB followsP₂ qlenAll_P₂ (fun hB vk => Lvm6.VB.refB (ΦU hB) vk)

end Lvm6.CompactN
