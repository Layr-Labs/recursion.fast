-- Compact Shape-B extractor (`dec6F`, `frontAllBC`, `fillIRBC`, `nodeOutIRBC`, `extXU2C`, `EXU2C`)
-- for 43L-ZeroQ-MCHG (`26x25x23-MCHG-OPT-A`, `M = 22`, Dynamic-pL `tightExact`, bipartite MCHG `Lvm.Bip` +
-- tag-0 252-bit P17 `BipartiteRead`, `mem6B = 2^35`, `fuel6B t = 2^48 + 8192 * t`).
import CompactBVerify
import ShortFrontBMachine
import BipartiteBridge
import Lvm6XBClose
import SmallCapsOutputWitness
import SmallCapsResource
import Lvm6XIndOpen18
import Lvm6XIndOk18

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (idxIR4T wf_idxIR4T outs_idxIR4T hasOut_idxIR4T sizeIR_idxIR4T_val cost_idxIR4T
  safe_idxIR4T idxIR4TDyn wf_idxIR4TDyn outs_idxIR4TDyn hasOut_idxIR4TDyn sizeIR_idxIR4TDyn_le
  cost_idxIR4TDyn idxIR4TDyn_eq_and_bounds
  read6IRT rows6T wf_read6IRT noLoopT_read6IRT outs_read6IRT hasOut_read6IRT
  sizeIR_read6IRT readSize6T cost_read6IRT readCost6T read6IRT_sem
  projectedReadMIRMchgDyn projectedReadMIRMchgDyn_sem wf_projectedReadMIRMchgDyn
  noLoop_projectedReadMIRMchgDyn outs_projectedReadMIRMchgDyn hasOut_projectedReadMIRMchgDyn
  size_projectedReadMIRMchgDyn cost_projectedReadMIRMchgDyn
  lookSepDynSize lookSepDynCost walkMchgSize walkMchgCost readLeafMchgSize readLeafMchgCost
  P17ProjInj p17ProjInj_of_not_badP17 BadP17 ExBip nodup_snd_of_not_fullBad qTag)
open Lvm6.BipBridge (notStateHit_of_notFullBad front6_hist_bip hdrTape6_bip rowsBMchg sepChainIdx sepIdxOf)
open Multiproof.SmallCaps (answerFallbackBytes rawBytes layeredOut wf_layeredOut noLoop_layeredOut
  size_layeredOut layered_out_bounds layeredOut_held layeredWitFits canonicalBase streamWords
  storedLeft physicalWord)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (DD ExtSpec6F)
open scoped NNReal ENNReal

private theorem wf_parseIR (pz : Nat) : WF (parseIR pz) :=
  (wf_extIRWith (pz := pz) (dec := .blk []) (by simp [WF])).1

private theorem wf_wIR : WF wIR :=
  (wf_extIRWith (pz := 0) (dec := .blk []) (by simp [WF])).2.2

private theorem cost_parseIR (pz t : Nat) : cost (parseIR pz) t = 19 := by
  simp +decide only [parseIR, readAt, kindPs, cost, blkSteps, List.length_cons, List.length_nil]

private theorem cost_wIR (t : Nat) : cost wIR t = 23 + 8 * t := by
  simp +decide only [wIR, wPre, readAt, wCntPs, wBody, cost, blkSteps, List.length_cons, List.length_nil,
    Aff.eval, Nat.div_one, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.zero_add, Nat.one_mul]
  omega

private theorem sizeIR_parseIR (pz : Nat) : sizeIR (parseIR pz) = sizeIR (parseIR 0) := by
  simp only [parseIR, readAt, kindPs, sizeIR, blkSteps, List.length_cons, List.length_nil]

private theorem toWord_inj_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : toWord a = BitVec.ofNat 64 b) : a = b := by
  have h1 := congrArg BitVec.toNat h
  change (toWord a).toNat = (toWord b).toNat at h1
  rwa [toNat_toWord ha, toNat_toWord hb] at h1

/-! ## P17 fallback branch (`dec6F`: direct `frontIR6F` at `pL6F`, `DD`, `SmallCaps.layeredOut`) -/

/-- P17 fallback proof size (`answerFallbackBytes = 281,976`). -/
def pz6F : Nat := answerFallbackBytes

/-- Tape word of the log count on a P17 fallback proof (`posL 281976 = 35,252`). -/
def pL6F : Nat := posL pz6F

/-- The three P17 tag-0 252-bit Merkle inversions at `pL6F`. -/
def readsIR6F : XIR :=
  .seq (read6IRT 0 bX6 pL6F (capW6 0) (wB6 0))
    (.seq (read6IRT 1 bX6 pL6F (capW6 1) (wB6 1))
      (read6IRT 2 bX6 pL6F (capW6 2) (wB6 2)))

/-- Direct P17 fallback front: tagged log index, chain scan at `pL6F`, and 3 Merkle inversions. -/
def frontIR6F : XIR := .seq (idxIR4T bX6 pL6F) (.seq (chain6At P17 pL6F) readsIR6F)

/-- The P17 fallback branch: `frontIR6F ; descX ; SmallCaps.layeredOut`. -/
def dec6F (descX : XIR) : XIR := .seq frontIR6F (.seq descX layeredOut)

theorem wf_readsIR6F : WF readsIR6F :=
  ⟨wf_read6IRT .., wf_read6IRT .., wf_read6IRT ..⟩

theorem noLoopT_readsIR6F : NoLoopT readsIR6F :=
  ⟨noLoopT_read6IRT .., noLoopT_read6IRT .., noLoopT_read6IRT ..⟩

theorem wf_chain6F : WF (chain6At P17 pL6F) :=
  wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

theorem wf_frontIR6F : WF frontIR6F := ⟨wf_idxIR4T _ _, wf_chain6F, wf_readsIR6F⟩

theorem wf_dec6F {descX : XIR} (hD : DescOk6 descX) : WF (dec6F descX) :=
  ⟨wf_frontIR6F, hD.wf, wf_layeredOut⟩

theorem hasOut_frontIR6F : hasOut frontIR6F = false := by
  simp only [frontIR6F, hasOut, hasOut_idxIR4T, chain6At, chainIR, hasOut_storesIR,
    readsIR6F, hasOut_read6IRT]
  decide

theorem cost_readsIR6F (t : Nat) : cost readsIR6F t = 245808627754 + 2 := by
  simp only [readsIR6F, cost, cost_read6IRT]
  decide +kernel

theorem cost_dec6F_le {descX : XIR} (hD : DescOk6 descX) (t : Nat) :
    cost (dec6F descX) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t := by
  have hr := cost_readsIR6F t
  have hidx := cost_idxIR4T bX6 pL6F t
  have hd := hD.cost t
  have hc := cost_chain6At P17 pL6F t
  have hn := chainOK6_P17.nCh
  have hdl := descCost6_le
  have ho := (layered_out_bounds t).1
  rw [cost_sd6] at hc
  have e : cost (dec6F descX) t = cost (idxIR4T bX6 pL6F) t + (cost (chain6At P17 pL6F) t + cost readsIR6F t + 1) + 1 +
      (cost descX t + cost layeredOut t + 1) + 1 := rfl
  rw [e, hr, hc]
  have h47 : (2 : Nat) ^ 47 - 2 ^ 32 = 140733193388032 := by norm_num
  have h45 : (2 : Nat) ^ 45 = 35184372088832 := by norm_num
  have h43 : (2 : Nat) ^ 43 = 8796093022208 := by norm_num
  have h11 : (2 : Nat) ^ 11 = 2048 := by norm_num
  rw [h47]
  rw [h45] at hdl
  rw [h43] at hd
  rw [h11] at hn
  generalize cost (idxIR4T bX6 pL6F) t = ci at hidx ⊢
  generalize descCost6 = D at hd hdl
  generalize nCh6 P17 = N at hn ⊢
  generalize cost descX t = cd at hd ⊢
  generalize cost layeredOut t = co at ho ⊢
  omega

theorem outs_dec6F {descX : XIR} (hD : DescOk6 descX) (t : Nat) : outs (dec6F descX) t ≤ outCap := by
  have h1 := (layered_out_bounds t).2
  simp only [dec6F, frontIR6F, readsIR6F, chain6At, outs, outs_idxIR4T, outs_read6IRT, hD.outs,
    outs_chainIR _ _ t _ (show outs sd6 t = 0 by simp [sd6, outs]), outCap]
  omega

theorem safe_dec6F {descX : XIR} (hD : DescOk6 descX) (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz6F)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length (dec6F descX) := by
  refine .seq (.seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_readsIR6F)))
    (.seq (safe_of_noLoopT hD.noLoopT) (safe_of_noLoopT noLoop_layeredOut))
  · exact safe_idxIR4T _ _ (by simp only [pL6F, pz6F, posL, answerFallbackBytes]; norm_num)
      (tape_count_le4 c π L (hs_posL hs) ht)
  · exact safe_chainIR c π L (hs_posL hs) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
      (nw_sd6 _ (by decide) (by decide) (by decide))

theorem sizeIR_readsIR6F : sizeIR readsIR6F = 15892 := by
  simp only [readsIR6F, sizeIR, sizeIR_read6IRT]
  decide +kernel

theorem sizeIR_idxIR6F : sizeIR (idxIR4T bX6 pL6F) = 468 := by
  rw [sizeIR_idxIR4T_val]; decide +kernel

/-- Size of the direct P17 fallback branch (`≤ 419,000` statements; reuses `XB.sizeIR_descX6D`). -/
theorem sizeIR_dec6F_DD : sizeIR (dec6F DD) ≤ 428000 := by
  have hn : nCh6 P17 = 1046 := nCh6_P17
  have hc : sizeIR (chain6At P17 pL6F) ≤ 42700 := by
    rw [chain6At, sizeIR_chainIR, tab6_length, hn]
    have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
    generalize sizeIR sd6 = D at hs ⊢
    omega
  have h2 : sizeIR DD = sizeIR fillIR + sizeIR (descX6 (LvD FDep) finX) + 1 := sizeIR_seq _ _
  have h2a := sizeIR_fillIR
  have h2b := XB.sizeIR_descX6D
  have ho := size_layeredOut
  rw [dec6F, frontIR6F, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_readsIR6F, sizeIR_idxIR6F]
  generalize sizeIR (chain6At P17 pL6F) = C at hc ⊢
  generalize sizeIR DD = b at h2 ⊢
  generalize sizeIR fillIR = fl at h2 h2a
  generalize sizeIR (descX6 (LvD FDep) finX) = dx at h2 h2b
  generalize sizeIR layeredOut = lo at ho ⊢
  omega

/-! ## Prefix equivalence for `π` (`|π| = pz6F`) and `raw = π.extract 0 rawBytes` (`|raw| = pz6`) -/

theorem raw_extract_size {π : Proof} (hs : π.size = pz6F) : (π.extract 0 rawBytes).size = pz6 := by
  rw [ByteArray.size_extract]
  change min rawBytes π.size - 0 = pz6
  rw [hs]
  decide

theorem extract_data_getD {π : Proof} {n k : Nat} (hk : k < n) (hn : n ≤ π.size) :
    (π.extract 0 n).data.toList.getD k 0 = π.data.toList.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getElem?_toList,
    ByteArray.data_extract]
  have h1 : k < (π.data.extract 0 n).size := by
    rw [Array.size_extract]; change k < min n π.size - 0; omega
  have h2 : k < π.data.size := by change k < π.size; omega
  rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Array.getElem_extract]
  simp

theorem cap6_extract {π : Proof} (hs : π.size = pz6F) {i : Nat} (hi : i < 3) :
    cap6 π i = cap6 (π.extract 0 rawBytes) i := by
  have hnum : 8 * (capW6 i - 5) + 32 * 2 ^ lv6 i ≤ rawBytes := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have hle : rawBytes ≤ π.size := by rw [hs]; decide
  unfold cap6 capOf6
  refine List.map_congr_left fun e he => ?_
  rw [List.mem_range] at he
  apply Vector.ext
  intro k hk
  simp only [xWin, xDg, xQb, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hlt : 8 * (capW6 i - 5) + 32 * e + k < rawBytes := by
    have : 32 * (e + 1) ≤ 32 * 2 ^ lv6 i := Nat.mul_le_mul_left _ he
    omega
  exact (extract_data_getD hlt hle).symm

theorem fmAns_extract_eq {π : Proof} (hs : π.size = pz6F) (L : Log) :
    ∀ p < nCh6 P17, fmAns (fsQ6 P17 π) zeroDL L p = fmAns (fsQ6 P17 (π.extract 0 rawBytes)) zeroDL L p
  | 0, _ => by simp only [fmAns, fsQ6, if_pos]
  | p + 1, hp => by
    have hle : piLenOf P17 ≤ π.size := by rw [piLen_P17, hs]; decide
    have hraw : piLenOf P17 = rawBytes := piLen_P17
    show (fmAns (fsQ6 P17 π) zeroDL L p).bind _ = (fmAns (fsQ6 P17 (π.extract 0 rawBytes)) zeroDL L p).bind _
    rw [fmAns_extract_eq hs L p (by omega)]
    cases fmAns (fsQ6 P17 (π.extract 0 rawBytes)) zeroDL L p with
    | none => rfl
    | some st =>
      simp only [Option.bind_some]
      have hq := fsQ6_extract_eq P17 chainOK6_P17 hle hp st
      rw [hraw] at hq
      rw [hq]

theorem tape_word_extract {c : Digest} {π : Proof} {L : Log} (hs : π.size = pz6F)
    {j : Nat} (hj : 8 * (j + 1) ≤ rawBytes) :
    (extractorInput c π L).toArray.getD (5 + j) 0 =
      (extractorInput c (π.extract 0 rawBytes) L).toArray.getD (5 + j) 0 := by
  have hle : rawBytes ≤ π.size := by rw [hs]; decide
  have hr : (π.extract 0 rawBytes).size = rawBytes := by
    rw [raw_extract_size hs]; rfl
  rw [tape_word (by omega), tape_word (by rw [hr]; exact hj)]
  refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [extract_data_getD (by omega) hle]

/-- State after `parseIR pz6F ; frontIR6F` on `XB.mem6B` heap. -/
def frontSt6F (inp : List Word) : St :=
  semXIR inp.toArray frontIR6F (semXIR inp.toArray (parseIR pz6F) (initSt (XB.mem6B + mpwX * inp.length)))

/-- State after `parseIR pz6F ; frontIR6F ; descX` on `XB.mem6B` heap. -/
def preOut6F (descX : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descX (frontSt6F inp)

/-- State after `parseIR pz6F ; frontIR6F ; fillIR` on `XB.mem6B` heap. -/
def fillSt6F (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIR (frontSt6F (extractorInput c π L))

theorem read6F_step {c : Digest} {π : Proof} {L : Log}
    (hlabels : P17ProjInj L) (hs : π.size = pz6F)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX6 + L.length + L.length ≤ s.M.size)
    {i : Nat} (hi : i < 3) (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s).M (bX6 + a)) :
    (∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (semXIR (extractorInput c π L).toArray (read6IRT i bX6 pL6F (capW6 i) (wB6 i)) s₂).M
        (wB6 i + occ6 i * p + t) = (rows6T i L (cap6 (π.extract 0 rawBytes) i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB6 i ∨ wB6 i + occ6 i * 2 ^ ht6 i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (read6IRT i bX6 pL6F (capW6 i) (wB6 i)) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (read6IRT i bX6 pL6F (capW6 i) (wB6 i)) s₂).M
      (bX6 + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s).M (bX6 + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read6IRT i bX6 pL6F (capW6 i) (wB6 i)) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (read6IRT i bX6 pL6F (capW6 i) (wB6 i)) s₂).M.size = s.M.size := by
  have h5 := (levD hi).2.2
  have hnum : 8 * (capW6 i - 5) + 32 * 2 ^ lv6 i ≤ pz6F ∧ capW6 i + 4 * 2 ^ lv6 i < 2 ^ 62 ∧ regs ≤ wB6 i ∧
      wB6 i + occ6 i * 2 ^ ht6 i ≤ bX6 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp only [capW6, lv6, ht6, occ6, wB6, bX6, pz6F, answerFallbackBytes, regs] <;> norm_num
  obtain ⟨n1, n2, n3, n4⟩ := hnum
  have hcap : ∀ e (he : e < (cap6 π i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW6 i + 4 * e + m) 0 = (packBytes (cap6 π i)[e].toList).getD m 0 := by
    intro e he m hm
    have := capOf6_tape c π L (a := capW6 i - 5) (lv := lv6 i) (by rw [hs]; exact n1) e he m hm
    rw [show capW6 i = 5 + (capW6 i - 5) by omega]
    exact this
  obtain ⟨r1, r2, r3, r4⟩ := read6IRT_sem (i := i) (bX := bX6) (pL := pL6F) (by simp [regs, bX6])
    (by simp [bX6]) (by simp [pL6F, pz6F, posL, answerFallbackBytes]) c π L hlabels (hs_posL hs) hq ht
    s hM hsz s₂ hM₂ (by rw [hsz₂]; omega) hX₂ (capOf6_length _ _ _) n2 hcap n3 n4
  change ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
    rdK (semXIR (extractorInput c π L).toArray (read6IRT i bX6 pL6F (capW6 i) (wB6 i)) s₂).M (wB6 i + occ6 i * p + t) =
      (rows6T i L (cap6 π i) p).getD t 0 at r1
  rw [cap6_extract hs hi] at r1
  exact ⟨r1, r2, fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

theorem front6F_sem {c : Digest} {π : Proof} {L : Log}
    (hlabels : P17ProjInj L) (hs : π.size = pz6F)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontSt6F (extractorInput c π L)).M ∧ (frontSt6F (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (frontSt6F (extractorInput c π L)).M (wB6 i + occ6 i * p + t) =
        (rows6T i L (cap6 (π.extract 0 rawBytes) i) p).getD t 0) ∧
    (∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 (π.extract 0 rawBytes)) zeroDL L p = some a → ∀ m < 4,
      rd (frontSt6F (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (frontSt6F (extractorInput c π L)).o = #[] := by
    rw [frontSt6F, sem_o _ _ _ hasOut_frontIR6F, parse_o, initSt_o]
  suffices H : Inv (frontSt6F (extractorInput c π L)).M ∧
      (∀ i < 3, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
        rdK (frontSt6F (extractorInput c π L)).M (wB6 i + occ6 i * p + t) =
          (rows6T i L (cap6 (π.extract 0 rawBytes) i) p).getD t 0) ∧
      (∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 (π.extract 0 rawBytes)) zeroDL L p = some a → ∀ m < 4,
        rd (frontSt6F (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀ := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6F) h0
  have hz₀ := size_sem (extractorInput c π L).toArray (parseIR pz6F)
    (initSt (XB.mem6B + mpwX * (extractorInput c π L).length))
  rw [initSt_M, size_runPrims, Array.size_replicate] at hz₀
  rw [frontSt6F, frontIR6F, readsIR6F]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz6F)
    (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bX6 + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [XB.mem6B, bX6, mpwX]; omega
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4T bX6 pL6F) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀
  obtain ⟨cA, cK⟩ := chain6At_sem P17 chainOK6_P17 (pz := pz6F)
    (by rw [piLen_P17]; decide) c π L hs hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; simp only [chEnd, XB.mem6B]; omega)
  change ∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 π) zeroDL L p = some a → ∀ m < 4,
    rd (semXIR (extractorInput c π L).toArray (chain6At P17 pL6F)
      (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀)).M (ansB + 4 * p + m) =
      (packBytes a.toList).getD m 0 at cA
  change ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
    rd (semXIR (extractorInput c π L).toArray (chain6At P17 pL6F)
      (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀)).M y =
      rd (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀).M y at cK
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chain6F hM₁
  have hz₂ : (semXIR (extractorInput c π L).toArray (chain6At P17 pL6F)
      (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀)).M.size = s₀.M.size := by
    rw [size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (chain6At P17 pL6F)
      (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀)).M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀).M (bX6 + a) := fun a _ =>
    cK _ (by simp only [regs, bX6]; omega) (Or.inr (by simp only [chEnd, bX6]; omega))
  generalize semXIR (extractorInput c π L).toArray (chain6At P17 pL6F)
    (semXIR (extractorInput c π L).toArray (idxIR4T bX6 pL6F) s₀) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  obtain ⟨a0, f0, x0, m0, z0⟩ := read6F_step hlabels hs hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (read6IRT 0 bX6 pL6F (capW6 0) (wB6 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read6F_step hlabels hs hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (read6IRT 1 bX6 pL6F (capW6 1) (wB6 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read6F_step hlabels hs hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (read6IRT 2 bX6 pL6F (capW6 2) (wB6 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  have k1 : ∀ y, regs ≤ y → y < wB6 1 → rd t2.M y = rd t0.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wB6 2 → rd t2.M y = rd t1.M y := fun y hy hy' =>
    f2 y hy (Or.inl hy')
  refine ⟨m2, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_⟩
  · have hy : ∀ k, i < k → k < 3 → wB6 i + occ6 i * p + t < wB6 k := by
      intro k hik hk
      have hpt : occ6 i * p + t < occ6 i * 2 ^ ht6 i := by
        calc occ6 i * p + t < occ6 i * p + occ6 i := by omega
          _ = occ6 i * (p + 1) := by ring
          _ ≤ occ6 i * 2 ^ ht6 i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simp only [wB6, occ6, ht6] at hpt ⊢ <;> omega
    have hr : regs ≤ wB6 i + occ6 i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp only [wB6, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · exact a2 p hp t htt
  · have hn := chainOK6_P17.nCh
    norm_num at hn
    have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a (by rwa [fmAns_extract_eq hs L p hp]) m hm

theorem req_smp_fallback {I : Array Word} {Mf M : Mem} {S : Scheme} {raw : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrc S P17 raw L) srcsD h)
    (hfill : ∀ e ∈ fillTab, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 raw) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : Nat} (hr : (n, dst) ∈ reqs) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    rdE2 M dst = e2OfE cc := by
  have hev := ev_at hf he
  have hok := List.all_eq_true.1 fill_ok.2.2.1 _ hr
  unfold reqOK at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsD.getD n default) dst, e ∈ fillTab := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsD.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, if_true] at w0 w1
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

theorem req_rd_fallback {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}
    (hS : S.decE = Lvm.FS.eOfBytes) (hs : π.size = pz6F)
    (hf : List.Forall₂ (EvSrc S P17 (π.extract 0 rawBytes) L) srcsD h)
    (hfill : ∀ e ∈ fillTab, rd M e.2.2 = cpV (extractorInput c π L).toArray Mf e)
    {n dst : Nat} (hr : (n, dst) ∈ reqs) {x : E} (he : h[n]? = some (Ev.read x)) :
    rdE2 M dst = e2OfE x := by
  let raw := π.extract 0 rawBytes
  have hrawSz : raw.size = pz6 := raw_extract_size hs
  have hev := ev_at hf he
  have hok := List.all_eq_true.1 fill_ok.2.2.1 _ hr
  unfold reqOK at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsD.getD n default) dst, e ∈ fillTab := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsD.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((raw.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, if_false] at w0 w1
    have hpl : (packBytes raw.data.toList).length = (raw.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : (extractorInput c π L).toArray.getD (5 + off / 8) 0 =
        (packBytes raw.data.toList).getD (off / 8) 0 := by
      rw [tape_word_extract hs (j := off / 8) (by unfold rawBytes pz6 at *; omega),
        getD_toArray, tape_getD_proof c raw L (by rw [hrawSz]; omega), ← List.getD_eq_getElem _ 0]
    have t1 : (extractorInput c π L).toArray.getD (5 + off / 8 + 1) 0 =
        (packBytes raw.data.toList).getD (off / 8 + 1) 0 := by
      rw [show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_word_extract hs (j := off / 8 + 1) (by unfold rawBytes pz6 at *; omega),
        getD_toArray, tape_getD_proof c raw L (by rw [hrawSz]; omega), ← List.getD_eq_getElem _ 0]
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

set_option maxRecDepth 12000 in
theorem descendsD_fallback {Φ : Phases} (hPF : PhasesFollow Φ P17) (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExBip (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) (fun _ x h => (x, h)) c (π.extract 0 rawBytes) L =
      some (x, h))
    (hs : π.size = pz6F) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hFB : ¬ FullBad L) (hP17 : ¬ BadP17 L) (hG : G6 SGood TGood x h) :
    Inv (preOut6F DD (extractorInput c π L)).M ∧
      (preOut6F DD (extractorInput c π L)).o = #[] ∧
      HeapHolds (preOut6F DD (extractorInput c π L)).M (pick6 (Whir.I6 P17) h) := by
  obtain ⟨hX, hR⟩ := hG
  obtain ⟨cl, hma, hgw, htie⟩ := RG.mem_cands hR
  obtain ⟨N₀, -, h1, hsem⟩ := hgw openKey_P17
  obtain ⟨-, hcm, hfor⟩ := front6_hist_bip hPF (qlen_whirAt hw) (nodup_snd_of_not_fullBad hFB) hE
  obtain ⟨m1, m2, m3, m4⟩ := front6F_sem (c := c) (p17ProjInj_of_not_badP17 hP17) hs hq ht
    (notStateHit_of_notFullBad hFB)
  have hszF : 67108864 ≤ (frontSt6F (extractorInput c π L)).M.size := by
    rw [frontSt6F, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [XB.mem6B]; omega
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTab _ m1 hszF
    fill_ok.1 fill_ok.2.1
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillSt6F c π L).M y = rd (frontSt6F (extractorInput c π L)).M y := fun y hy hy' =>
    f2 y hy (notin_dsts hy')
  have hRows : RowsD (fillSt6F c π L).M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6T i L (cap6 (π.extract 0 rawBytes) i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw6 : 134217728 ≤ wB6 i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp only [wB6] <;> omega
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (frontSt6F (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
        Nat.add_sub_cancel_left]
  have hSeg : FrontSeg (fillSt6F c π L).M h :=
    frontSeg_of (fun n dst hr cc he => req_smp_fallback hfor f1 m4 hr he)
      (fun n dst hr x he => req_rd_fallback rfl hs hfor f1 hr he)
  have hN := n0_eq hfor h1
  rw [hN] at hsem
  have hsz : 2 ^ 31 ≤ (fillSt6F c π L).M.size := by
    simp only [fillSt6F, frontSt6F, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hM := mach_of (extractorInput c π L).toArray FDep cellsOK (fillSt6F c π L) f3 hsz _ _ (frontHeap hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainD _ (LvD FDep) 64 bDep _ cl hma _ _ hsem hM
  obtain ⟨y1, y2, y3⟩ := finOut FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [lvRun_size]; exact hsz)
  rw [pick6_eq_decD hX.1 htie ⟨hU, hA, hW⟩]
  have hpre : preOut6F DD (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (descX6 (LvD FDep) finX) (fillSt6F c π L) :=
    semXIR_seq (extractorInput c π L).toArray fillIR (descX6 (LvD FDep) finX) (frontSt6F (extractorInput c π L))
  rw [hpre, semXIR_descX6]
  exact ⟨y1, y2, y3⟩

theorem hdrTape6_fallback {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk : Digest}
    (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List Ev) (hs : π.size = pz6F)
    (hE : ExBip (schemeOf prog P17 vk) (fun _ => .tag228) (fun _ x h => (x, h)) c (π.extract 0 rawBytes) L =
      some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17 x) := by
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape6_bip c (π.extract 0 rawBytes) L x h hE
  have hw : ∀ j < 16, (extractorInput c π L).toArray.getD (5 + j) 0 =
      (extractorInput c (π.extract 0 rawBytes) L).toArray.getD (5 + j) 0 := fun j hj =>
    tape_word_extract hs (by unfold rawBytes; omega)
  refine ⟨by rw [show (6 : Nat) = 5 + 1 from rfl, hw 1 (by omega)]; exact t6,
    by rw [show (7 : Nat) = 5 + 2 from rfl, hw 2 (by omega)]; exact t7,
    fun i hi => by rw [show 8 + i = 5 + (3 + i) by omega, hw (3 + i) (by omega),
      show 5 + (3 + i) = 8 + i by omega]; exact t8 i hi, ?_⟩
  rw [← t12]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  rw [show 12 + j = 5 + (7 + j) by omega, hw (7 + j) (by omega), show 5 + (7 + j) = 12 + j by omega]

/-! ## Offset mapping from raw `P17B` (`pzB`) to logical front (`frontBytes`) -/

/-- Map a raw `P17B` byte offset in one of the 4 non-opening regions to its logical offset in `front`. -/
def mapRawOff (off : Nat) : Nat :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | some (start, _, dest) => dest + (off - start)
  | none => off

/-- True when `[off, off + size)` lies inside a single non-opening region, with `off` and `size` 8-byte aligned. -/
def inRegion8 (off size : Nat) : Bool :=
  regions.any fun (start, stop, _) =>
    decide (start ≤ off ∧ off + size ≤ stop ∧ off % 8 = 0 ∧ size % 8 = 0)

theorem sizeBC_lt {n : Nat} (h : SizeBC n) : n < 2 ^ 64 := by
  have := h.2
  unfold pzBC shortFrontBytes payloadBytes at this
  omega

theorem sizeBC_ne {n : Nat} (h : SizeBC n) : n ≠ pz6F ∧ n ≠ 0 := by
  have h1 := h.1; have h2 := h.2
  unfold logicalFrontB pzBC shortFrontBytes payloadBytes pz6F answerFallbackBytes at *
  omega

theorem isSizeBC_iff (n : Nat) : isSizeBC n = true ↔ SizeBC n := by
  simp [isSizeBC, SizeBC]

/-- Compact chain table entry: maps every message offset through `mapRawOff` into the virtual dense prefix. -/
def tabEntBC (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + mapRawOff (msgB p).1 / 8), 0, 0]

def tabBC : List Word := (List.range (nChB + 1)).flatMap tabEntBC

/-- Dynamic-`pL` compact range guard: sets `rIsSz := 1` iff `logicalFrontB ≤ I[4] ≤ pzBC` (`SizeBC`). -/
def sizeCheckBC : XIR :=
  .seq (readAt rLen 4)
    (.blk [.const rA (toWord logicalFrontB),
           .op .sub rLen rLen rA,
           .const rA (toWord (pzBC - logicalFrontB + 1)),
           .op .ltu rIsSz rLen rA])

def chainBCDyn : XIR := denseChainDyn nChB tabBC sd6

def readPBC (i : Nat) : XIR :=
  projectedReadMIRMchgDyn i (ansB + 4 * sepChainIdx i) bXB pLSlot
    (denseBase + capFrontWord i) (wBB i) (2 ^ htB i) (htB i) 0 (occB i)

def readsIRBCDyn : XIR :=
  .seq (readPBC 0) (.seq (readPBC 1) (readPBC 2))

/-- Dynamic-`pL` Shape-B front body (`pLSlot` computed once before indexing and refreshed before dense chain/reads). -/
def frontBodyBC : XIR :=
  .seq dynPLIR (.seq (idxIR4TDyn bXB pLSlot) (.seq recoverPrefixB
    (.seq dynPLIR (.seq resetDenseB (.seq chainBCDyn readsIRBCDyn)))))

/-- Range-guarded Dynamic-`pL` MCHG Shape-B front (`~68,600` XIR statements, zero bucket cloning). -/
def frontAllBC : XIR :=
  .seq sizeCheckBC (.ite rIsSz frontBodyBC (.blk []))

/-- Map a `fillTabB` copy entry: memory copies (`true`) stay unchanged; proof-tape copies (`false`)
read from the restored logical front in RAM at `denseBase + mapRawOff / 8`. -/
def mapFillEnt (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true, denseBase + mapRawOff (8 * (e.2.1 - 5)) / 8, e.2.2)

def fillTabBC : List (Bool × Nat × Nat) := fillTabB.map mapFillEnt

def fillIRBC : XIR := cpsIR fillTabBC

/-! ## Decided static facts of the compact front & fill -/

theorem msgsB_inRegion : msgsB.all (fun m => inRegion8 m.1 m.2) = true := by
  unfold msgsB inRegion8
  decide +kernel

theorem srcsB_inRegion :
    XB.srcsB.all (fun s => match s with | .rd off w => inRegion8 off w | _ => true) = true := by
  decide +kernel

theorem fillReqs_inRegion :
    reqsB.all (fun r =>
      match XB.srcsB.getD r.1 default with
      | .rd off w => inRegion8 off w
      | _ => true) = true := by
  rw [List.all_eq_true]
  intro r _
  rw [List.getD_eq_getElem?_getD]
  cases h : XB.srcsB[r.1]? with
  | none => rfl
  | some s =>
    have hmem := List.mem_of_getElem? h
    exact List.all_eq_true.mp srcsB_inRegion s hmem

private theorem mapRawOff_le {off : Nat} (h : off ≤ pzB) : mapRawOff off ≤ pzB := by
  unfold mapRawOff
  cases hf : regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | none => exact h
  | some r =>
    rcases r with ⟨start, stop, dest⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> dsimp only <;> unfold pzB <;> omega

private theorem fillTabB_rd_le {e : Bool × Nat × Nat} (he : e ∈ fillTabB) (hb : e.1 = false) :
    8 * (e.2.1 - 5) ≤ pzB := by
  rw [fillTabB, List.mem_flatMap] at he
  obtain ⟨r, hr, hcp⟩ := he
  have hok := List.all_eq_true.mp fill_okB.2.2.1 r hr
  unfold reqOKB at hok
  generalize XB.srcsB.getD r.1 default = s at hok hcp
  cases s with
  | smp p =>
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at hcp
    rcases hcp with rfl | rfl <;> simp at hb
  | rd off w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at hcp
    rcases hcp with rfl | rfl <;> dsimp only <;> omega
  | cap => cases hok
  | opn => cases hok

theorem fillTabBC_facts :
    fillTabBC.all (cpOK 33554432 67108864) = true ∧
    (fillTabBC.map fun e => e.2.2) = (fillTabB.map fun e => e.2.2) ∧
    fillTabBC.length = 596 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fillTabBC, List.all_eq_true]
    intro e he
    rw [List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hok := List.all_eq_true.mp fill_okB.1 e₀ he₀
    cases hb : e₀.1 with
    | true =>
      simpa [mapFillEnt, hb] using hok
    | false =>
      have hle := mapRawOff_le (fillTabB_rd_le he₀ hb)
      simp only [mapFillEnt, hb, Bool.false_eq_true, ↓reduceIte, cpOK, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_true, false_or, decide_eq_true_eq] at hok ⊢
      unfold regs denseBase pzB at *
      omega
  · unfold fillTabBC mapFillEnt
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨b, src, dst⟩ _
    cases b <;> rfl
  · rw [fillTabBC, List.length_map]; exact fill_okB.2.2.2.2.2.2

theorem tabEntBC_length (p : Nat) : (tabEntBC p).length = 4 := by unfold tabEntBC; split <;> rfl

theorem tabBC_length : tabBC.length = 4 * (nChB + 1) := by
  have h : ∀ n : Nat, ((List.range n).flatMap tabEntBC).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    have e : ∀ p, (tabEntBC p).length = 4 := tabEntBC_length
    simp only [e, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

theorem tabBC_getD {p k : Nat} (hp : p ≤ nChB) (hk : k < 4) :
    tabBC.getD (4 * p + k) 0 = (tabEntBC p).getD k 0 :=
  getD_flatMap4 tabEntBC tabEntBC_length _ p k (by omega) hk

/-! ## Logical front-to-raw extraction bridge -/

theorem mapRawOff_spec_pos {off size : Nat} (h : inRegion8 off size = true) (hpos : 0 < size) :
    ∃ r ∈ regions, r.1 ≤ off ∧ off + size ≤ r.2.1 ∧ off % 8 = 0 ∧ size % 8 = 0 ∧
      mapRawOff off = r.2.2 + (off - r.1) ∧ mapRawOff off % 8 = 0 ∧
      mapRawOff off + size ≤ frontBytes := by
  unfold inRegion8 at h
  obtain ⟨r, hmem, hp⟩ := List.any_eq_true.mp h
  obtain ⟨start, stop, dest⟩ := r
  simp only [decide_eq_true_eq] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hlt : off < stop := by omega
  have hdisj : ∀ r' ∈ regions, r'.1 ≤ off → off < r'.2.1 → r' = (start, stop, dest) := by
    intro ⟨s', e', d'⟩ hr' a b
    dsimp only at a b
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem hr'
    rcases hmem with hE | hE | hE | hE <;> cases hE <;>
    rcases hr' with hF | hF | hF | hF <;> cases hF <;> first | rfl | omega
  have hdest : dest % 8 = 0 ∧ start % 8 = 0 ∧ dest + (stop - start) ≤ frontBytes := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hfind : regions.find? (fun (s, e, _) => decide (s ≤ off ∧ off < e)) = some (start, stop, dest) := by
    cases hf : regions.find? (fun (s, e, _) => decide (s ≤ off ∧ off < e)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf (start, stop, dest) hmem
      simp [h1, hlt] at hnone
    | some r' =>
      have hm' := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      simp only [decide_eq_true_eq] at hp'
      rw [hdisj r' hm' hp'.1 hp'.2]
  have hmap : mapRawOff off = dest + (off - start) := by unfold mapRawOff; rw [hfind]
  refine ⟨(start, stop, dest), hmem, h1, h2, h3, h4, hmap, ?_, ?_⟩
  · rw [hmap]; omega
  · rw [hmap]; unfold frontBytes logicalFrontB at *; omega

theorem extract_eq_of_front {front raw : Proof} (hM : FrontMatches front raw) {off size : Nat}
    (hreg : inRegion8 off size = true) (hpos : 0 < size) :
    front.extract (mapRawOff off) (mapRawOff off + size) = raw.extract off (off + size) := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, -, -, hmap, -, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ XB.pzB := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hdest : dest + (stop - start) ≤ frontBytes := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have heq := hM.2.2 (start, stop, dest) hmem
  have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
    have := ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
    simpa [Nat.add_sub_of_le h1] using this
  have hex2 : (front.extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
      front.extract (dest + (off - start)) (dest + (off - start) + size) := by
    have := ByteArray.extract_extract front dest (off - start) (dest + (stop - start)) size
      (by omega) (by rw [hM.1]; exact hdest)
    simpa [Nat.add_assoc] using this
  rw [hmap, ← hex2, ← heq, hex1]

theorem front_word_eq_raw {front raw : Proof} (hM : FrontMatches front raw)
    {off size : Nat} (hreg : inRegion8 off size = true) (hpos : 0 < size)
    {k : Nat} (hk : 8 * k < size) :
    (packBytes front.data.toList).getD (mapRawOff off / 8 + k) 0 =
      (packBytes raw.data.toList).getD (off / 8 + k) 0 := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, ho8, hs8, hmap, hm8, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ XB.pzB := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hex := extract_eq_of_front hM hreg hpos
  have hf8 : 8 * (mapRawOff off / 8 + k) + 8 ≤ front.size := by rw [hM.1]; omega
  have hr8 : 8 * (off / 8 + k) + 8 ≤ raw.size := by rw [hM.2.1]; omega
  rw [alignedWord front hf8, alignedWord raw hr8]
  have hL := ByteArray.extract_extract front (mapRawOff off) (8 * k) (mapRawOff off + size) 8
    (by omega) (by rw [hM.1]; exact hfb)
  have hR := ByteArray.extract_extract raw off (8 * k) (off + size) 8
    (by omega) (by rw [hM.2.1]; omega)
  have eL : mapRawOff off + 8 * k = 8 * (mapRawOff off / 8 + k) := by omega
  have eR : off + 8 * k = 8 * (off / 8 + k) := by omega
  rw [eL] at hL
  rw [eR] at hR
  rw [← hL, hex, hR]

/-! ## Compact front semantics -/

theorem tabWBC (c : Digest) (v front raw : Proof) (L : Log)
    (hv : logicalFrontB ≤ v.size) (hM : FrontMatches front raw)
    (hread : ∀ j < denseWordsB, (packBytes v.data.toList).getD j 0 = (packBytes front.data.toList).getD j 0) :
    TabW (extractorInput c v L).toArray (XB.fsQB raw) nChB tabBC := by
  have hok := chainOKB
  refine ⟨tabBC_length, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · rw [tabBC_getD hpN (by norm_num), tabEntBC, if_neg (by omega)]
    show (toWord (5 + mapRawOff (msgB p).1 / 8)).toNat < 2 ^ 62
    have hm : mapRawOff (msgB p).1 ≤ pzB := by
      unfold mapRawOff
      cases hf : regions.find? (fun (s, e, _) => decide (s ≤ (msgB p).1 ∧ (msgB p).1 < e)) with
      | none =>
        dsimp only
        by_cases hp : p < nChB
        · have := (XB.msgB_ok hok hp0 hp).2.2.1; omega
        · have hp' : p - 1 = msgsB.length := by simp only [nChB] at hp hpN; omega
          rw [msgB, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      | some reg =>
        obtain ⟨s, e, dest⟩ := reg
        dsimp only
        have hm' := List.mem_of_find?_eq_some hf
        have hp' := List.find?_some hf
        simp only [decide_eq_true_eq] at hp'
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with hE | hE | hE | hE <;> cases hE <;> unfold pzB <;> omega
    rw [toNat_toWord (by unfold pzB at hm; omega)]; unfold pzB at hm; omega
  · obtain ⟨ho, hl, hol, hq⟩ := XB.msgB_ok hok hp0 hpN'
    have hreg : inRegion8 (msgB p).1 (msgB p).2 = true := by
      have hl' : p - 1 < msgsB.length := by simp only [nChB] at hpN'; omega
      have ha := List.all_eq_true.mp msgsB_inRegion _ (List.getElem_mem hl')
      rw [msgB, List.getD_eq_getElem _ _ hl']
      exact ha
    have e0 := tabBC_getD hpN (k := 0) (by norm_num)
    have e1 := tabBC_getD hpN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, tabEntBC, if_neg (by omega)]
    have hz : (XB.fsQB raw p d).size = 32 + (msgB p).2 := by
      rw [XB.fsQB, if_neg (by omega), ByteArray.size_append, extract_size raw (by rw [hM.2.1]; omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [XB.fsQB_data p hp0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c v L).toArray.getD
      ((toWord (5 + mapRawOff (msgB p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · have hpos : 0 < (msgB p).2 := by omega
      obtain ⟨_, _, _, _, _, _, _, hm8, hfb⟩ := mapRawOff_spec_pos hreg hpos
      have hidx : mapRawOff (msgB p).1 / 8 + (j - 4) < denseWordsB := by
        unfold frontBytes logicalFrontB at hfb
        unfold denseWordsB
        omega
      have hvFit : mapRawOff (msgB p).1 / 8 + (j - 4) < (v.size + 7) / 8 := by
        unfold logicalFrontB denseWordsB at *; omega
      rw [toNat_toWord (by unfold frontBytes logicalFrontB at hfb; omega),
        show 5 + mapRawOff (msgB p).1 / 8 + (j - 4) = 5 + (mapRawOff (msgB p).1 / 8 + (j - 4)) by omega,
        getD_toArray, tape_getD_proof c v L hvFit, ← List.getD_eq_getElem _ 0,
        hread _ hidx, front_word_eq_raw hM hreg hpos (k := j - 4) (by omega)]
      obtain ⟨a, ha⟩ : ∃ a, (msgB p).1 = 8 * a := ⟨(msgB p).1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, (msgB p).2 = 8 * n := ⟨(msgB p).2 / 8, by omega⟩
      rw [ha, hn] at hol ⊢
      rw [hn] at hj
      rw [show 8 * a / 8 = a by omega]
      exact extract_words raw (by rw [hM.2.1]; exact hol) (by omega)

theorem chainBC_sem (c : Digest) (π front raw : Proof) (L : Log)
    (hπ : SizeBC π.size) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hInv : Inv s.M) (hScratch : DenseScratchZero s)
    (hsz : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size))
    (hdense : ∀ j < denseWordsB, rd s.M (denseBase + j) = (packBytes front.data.toList).getD j 0) :
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray chainBCDyn s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray chainBCDyn s).M y = rd s.M y) := by
  have henough : logicalFrontB ≤ π.size := hπ.1
  let v := virtualOf π s
  have hvsz : v.size = π.size := virtualOf_size s henough
  have hread : ∀ j < denseWordsB, (packBytes v.data.toList).getD j 0 = (packBytes front.data.toList).getD j 0 := by
    intro j hj
    rw [virtualOf_word henough hj, hdense j hj]
  have hVt : (extractorInput c v L).length ≤ 2 ^ 64 :=
    (tape_length_eq c π v L (virtualOf_size s henough)).trans_le ht
  have hmodel := virtualOf_model c π L s henough hInv hScratch
  have hn : nChB < 2 ^ 11 := by rw [chainOKB.2.1]; norm_num
  have htabLen : tabBC.length ≤ 8192 := by rw [tabBC_length, chainOKB.2.1]; norm_num
  have heq : semXIR (extractorInput c π L).toArray chainBCDyn s =
      semXIR (extractorInput c v L).toArray (chainIR (posL π.size) nChB tabBC sd6) s :=
    denseChainDyn_exact _ _ s (posL π.size) nChB tabBC hn htabLen hmodel hsz hPL
  rw [heq]
  have hT : ∀ p d, 0 < p → stateIn (XB.fsQB raw p d) = some d :=
    fun p d hp0 => XB.stateIn_fsQB chainOKB raw hp0 d
  have hpLv : 5 + (v.size + 7) / 8 = posL π.size := by rw [hvsz]; rfl
  have hvfit : logicalFrontB ≤ v.size := by rw [hvsz]; exact henough
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := posL π.size) c v L hpLv hq hVt (N := nChB)
    hn (tabWBC c v front raw L hvfit hM hread) (seedOK_sd6 _) (st₀ := zeroDL)
    (by rw [XB.fsQB, if_pos rfl]; rfl) s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := nChB) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nChB) (st₀ := zeroDL) (L := L) (T := XB.fsQB raw) hT hS).1
  have hpl : p < (scanC (XB.fsQB raw) nChB zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (XB.fsQB raw) nChB zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans p hpl m hm, hg]

theorem read_stepBC {c : Digest} {π front raw : Proof} {L : Log}
    (hπ : SizeBC π.size) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hInv : Inv s.M) (hsz : bXB + L.length + L.length ≤ s.M.size)
    {i : Nat} (hi : i < 3) (s₂ : St) (hInv₂ : Inv s₂.M) (hsz₂ : s₂.M.size = s.M.size)
    (hPL₂ : rd s₂.M pLSlot = toWord (posL π.size))
    {aSep : Digest} {jSep : Nat}
    (hSepW : ∀ m < 4, rd s₂.M (ansB + 4 * sepChainIdx i + m) = (packBytes aSep.toList).getD m 0)
    (hIdx : L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some jSep)
    (hX₂ : ∀ a < L.length, rd s₂.M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s).M (bXB + a))
    (hD₂ : ∀ j < denseWordsB, rd s₂.M (denseBase + j) = (packBytes front.data.toList).getD j 0) :
    (∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (semXIR (extractorInput c π L).toArray (readPBC i) s₂).M
        (wBB i + occB i * p + t) = (rowsBMchg i (L.take jSep) (XB.capB raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readPBC i) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (readPBC i) s₂).M
      (bXB + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s).M (bXB + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readPBC i) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (readPBC i) s₂).M.size = s.M.size := by
  have hnum : inRegion8 (8 * (capWB i - 5)) (32 * 2 ^ XB.lvB i) = true ∧
      mapRawOff (8 * (capWB i - 5)) / 8 = capFrontWord i ∧
      5 ≤ capWB i ∧
      8 * (capWB i - 5) + 32 * 2 ^ XB.lvB i ≤ pzB ∧
      capFrontWord i + 4 * 2 ^ XB.lvB i ≤ denseWordsB ∧
      denseBase + capFrontWord i + 4 * 2 ^ XB.lvB i ≤ wBB i ∧
      wBB i < 2 ^ 62 ∧ regs ≤ wBB i ∧ wBB i + occB i * 2 ^ htB i ≤ bXB ∧
      htB i = Lvm.Bip.mchgTreeHt i ∧
      regs ≤ ansB + 4 * sepChainIdx i ∧ ansB + 4 * sepChainIdx i + 3 < 2 ^ 64 ∧
      pLSlot < wBB i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, by decide,
        by norm_num [capWB, XB.lvB, pzB],
        by norm_num [capFrontWord, XB.lvB, denseWordsB],
        by norm_num [denseBase, capFrontWord, XB.lvB, wBB],
        by norm_num [wBB],
        by norm_num [regs, wBB],
        by norm_num [wBB, occB, htB, bXB],
        by decide,
        by norm_num [regs, ansB, sepChainIdx],
        by norm_num [ansB, sepChainIdx],
        by norm_num [pLSlot, denseBase, wBB]⟩
  obtain ⟨hreg, hcfw, h5r, n1, hfwfit, hcwB, hw62, n3, n4, hH, hSepR, hSep64, hpLwB⟩ := hnum
  have hlen : (XB.capB raw i).length = 2 ^ XB.lvB i := capOf6_length _ _ _
  have hcap : ∀ e (he : e < (XB.capB raw i).length), ∀ m < 4,
      rd s₂.M (denseBase + capFrontWord i + 4 * e + m) =
        (packBytes (XB.capB raw i)[e].toList).getD m 0 := by
    intro e he m hm
    let k := 4 * e + m
    have hk : k < 4 * 2 ^ XB.lvB i := by omega
    have hpos : 0 < 32 * 2 ^ XB.lvB i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hj : capFrontWord i + k < denseWordsB := by omega
    have hfw := front_word_eq_raw hM hreg hpos (k := k) (by omega)
    rw [hcfw, show 8 * (capWB i - 5) / 8 = capWB i - 5 by omega] at hfw
    rw [show denseBase + capFrontWord i + 4 * e + m = denseBase + (capFrontWord i + k) by omega,
      hD₂ _ hj, hfw]
    have hr := capOf6_tape c raw L (a := capWB i - 5) (lv := XB.lvB i) (by rw [hM.2.1]; exact n1) e he m hm
    unfold XB.capB
    rw [← hr, getD_toArray,
      show 5 + (capWB i - 5) + 4 * e + m = 5 + (capWB i - 5 + k) by omega,
      tape_getD_proof c raw L (by rw [hM.2.1]; omega), ← List.getD_eq_getElem _ 0]
  have hcl : ∀ q < 2 ^ htB i, q / 2 ^ htB i < (XB.capB raw i).length := by
    rw [hlen]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      (intro q hq; norm_num [htB, XB.lvB] at hq ⊢; omega)
  have hcwB' : denseBase + capFrontWord i + 4 * (XB.capB raw i).length ≤ wBB i := hlen ▸ hcwB
  have hcR : regs ≤ denseBase + capFrontWord i := by unfold regs denseBase; omega
  have ho : occB i < 2 ^ 60 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [occB]
  have hpL60 : posL π.size ≤ 2 ^ 60 := by
    have := hπ.2
    unfold posL
    unfold pzBC shortFrontBytes payloadBytes at this
    omega
  obtain ⟨r1, r2, r3, r4⟩ := projectedReadMIRMchgDyn_sem (tree := i) (sepAddr := ansB + 4 * sepChainIdx i)
    (bX := bXB) (pL := posL π.size) (pLAddr := pLSlot) hSepR hSep64 (by simp [regs, bXB])
    (by simp [bXB]) hpL60 (by decide) (by decide) c π L rfl hq ht
    s hInv hsz s₂ hInv₂ (by rw [hsz₂]; omega) hPL₂ hX₂ (z := 0) (occ := occB i) hi hH hSepW hIdx hcl
    (hcwB'.trans_lt hw62) ho hcR hcap hcwB' hpLwB n3 (by simpa using n4)
  exact ⟨fun p hp t htt => by simpa [readPBC, rowsBMchg] using r1 p hp t (by omega),
    fun y hy hy' => by simpa [readPBC] using r2 y hy (by simpa using hy'),
    fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

/-! ## Compact Shape-B node output (`nodeOutIRBC`: `h` at 6..9, `c'` at 10..13, `n = 2^17`, shared `bothChildrenB`) -/

def leafStmtIRConst (hW : Nat) (nVal : Word) : XIR :=
  .seq (readAt 212 hW) (.seq (readAt 213 (hW + 1)) (.seq (readAt 214 (hW + 2))
    (.seq (readAt 215 (hW + 3)) (.seq (.blk [.const 216 nVal]) (.seq (.blk kcInitPs)
      (.seq (kcRoundsIR RecursionFast.Keccak.rc.toList) (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))))))))

theorem wf_leafStmtIRConst (hW : Nat) (nVal : Word) : WF (leafStmtIRConst hW nVal) := by
  have h0 : WF (leafStmtIR hW 0) := wf_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_, h0.2.2.2.2.2⟩
  simp +decide [WF, Prim.dst]

theorem noLoopT_leafStmtIRConst (hW : Nat) (nVal : Word) : NoLoopT (leafStmtIRConst hW nVal) := by
  have h0 : NoLoopT (leafStmtIR hW 0) := noLoopT_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, trivial, h0.2.2.2.2.2⟩

theorem lo_leafStmtIRConst (hW : Nat) (nVal : Word) : Lo (leafStmtIRConst hW nVal) := by
  have h0 : Lo (leafStmtIR hW 0) := lo_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_, h0.2.2.2.2.2⟩
  simp +decide [Lo, Prim.dst, regs]

theorem cost_leafStmtIRConst (hW : Nat) (nVal : Word) (t : Nat) :
    cost (leafStmtIRConst hW nVal) t ≤ cost (leafStmtIR hW 0) t := by
  unfold leafStmtIRConst leafStmtIR
  simp only [cost, readAt, blkSteps, List.length_cons, List.length_nil]
  omega

theorem outs_leafStmtIRConst (hW : Nat) (nVal : Word) (t : Nat) :
    outs (leafStmtIRConst hW nVal) t = 4 := by
  have h0 := outs_leafStmtIR hW 0 t
  unfold leafStmtIR at h0
  unfold leafStmtIRConst
  simp only [outs, readAt, Nat.zero_add] at h0 ⊢
  exact h0

theorem sizeIR_leafStmtIRConst (hW : Nat) (nVal : Word) :
    sizeIR (leafStmtIRConst hW nVal) ≤ sizeIR (leafStmtIR hW 0) := by
  unfold leafStmtIRConst leafStmtIR
  simp only [sizeIR, readAt, blkSteps, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 8000 in
theorem leafStmtIRConst_sem (I : Array Word) (s : St) (hM : Inv s.M) {hW : Nat} (h : Digest) (n : Nat)
    (hh : ∀ i < 4, I.getD (hW + i) 0 = (packBytes h.toList).getD i 0)
    (hn64 : n < 2 ^ 64) (hb : hW + 4 < 2 ^ 64) :
    (semXIR I (leafStmtIRConst hW (toWord n)) s).o.toList = s.o.toList ++ packBytes (leafStmt h n).toList ∧
    ∀ y, regs ≤ y → rd (semXIR I (leafStmtIRConst hW (toWord n)) s).M y = rd s.M y := by
  refine ⟨?_, hframe I _ s (lo_leafStmtIRConst hW (toWord n))⟩
  have hr : (212 : Nat) < regs ∧ (213 : Nat) < regs ∧ (214 : Nat) < regs ∧ (215 : Nat) < regs ∧
      (216 : Nat) < regs := by decide
  obtain ⟨e1, o1, z1⟩ := kc_readAt I s hM.1 hr.1 (pos := hW) (by omega)
  obtain ⟨e2, o2, z2⟩ := kc_readAt I _ z1 hr.2.1 (pos := hW + 1) (by omega)
  obtain ⟨e3, o3, z3⟩ := kc_readAt I _ z2 hr.2.2.1 (pos := hW + 2) (by omega)
  obtain ⟨e4, o4, z4⟩ := kc_readAt I _ z3 hr.2.2.2.1 (pos := hW + 3) (by omega)
  set s4 := semXIR I (readAt 215 (hW + 3)) (semXIR I (readAt 214 (hW + 2))
    (semXIR I (readAt 213 (hW + 1)) (semXIR I (readAt 212 hW) s)))
  set s5 := semXIR I (.blk [.const 216 (toWord n)]) s4
  have z5 : regs ≤ s5.M.size := by simp [s5, semXIR, size_runPrims]; exact z4
  have o5 : s5.o = s4.o := rfl
  have e5 : ∀ j, rd s5.M j = if j = 216 then toWord n else rd s4.M j := fun j => by
    have h216 : 216 < s4.M.size := lt_of_lt_of_le hr.2.2.2.2 z4
    simp only [s5, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
    by_cases hj : j = 216
    · subst hj; rw [if_pos rfl, rd_set_self h216]
    · rw [if_neg hj, rd_set_ne (Ne.symm hj)]
  have w : ∀ i, i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 →
      rd s5.M i = upd (upd (upd (upd (upd (rd s.M) 212 (I.getD hW 0)) 213 (I.getD (hW + 1) 0)) 214
        (I.getD (hW + 2) 0)) 215 (I.getD (hW + 3) 0)) 216 (toWord n) i := by
    intro i hi
    rw [e5 i]
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp only [s4, e4, e3, e2, e1, upd, rA]; simp
    · simp [upd]
  have w0 : rd s5.M 212 = (packBytes h.toList).getD 0 0 := by
    rw [w 212 (by omega), ← hh 0 (by omega)]; simp [upd]
  have w1 : rd s5.M 213 = (packBytes h.toList).getD 1 0 := by
    rw [w 213 (by omega), ← hh 1 (by omega)]; simp [upd]
  have w2 : rd s5.M 214 = (packBytes h.toList).getD 2 0 := by
    rw [w 214 (by omega), ← hh 2 (by omega)]; simp [upd]
  have w3 : rd s5.M 215 = (packBytes h.toList).getD 3 0 := by
    rw [w 215 (by omega), ← hh 3 (by omega)]; simp [upd]
  have wn : rd s5.M 216 = toWord n := by
    rw [w 216 (by omega)]; simp [upd]
  have hi := kc_init_run (rd s5.M)
  rw [← kc_blk_rd (fun p hp => by have := kcInitPs_dst p hp; omega) I s5 z5, w0, w1, w2, w3, wn] at hi
  have z6 : regs ≤ (semXIR I (.blk kcInitPs) s5).M.size := by rw [size_sem]; exact z5
  have hR := kcRoundsIR_sem I RecursionFast.Keccak.rc.toList _ _ z6 hi.1 hi.2
  rw [Vector.foldl_toList, ← RecursionFast.Keccak.keccakFF] at hR
  simp only [leafStmtIRConst, kc_sem_seq]
  change (semXIR I (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))
    (semXIR I (kcRoundsIR RecursionFast.Keccak.rc.toList) (semXIR I (.blk kcInitPs) s5))).o.toList = _
  simp only [semXIR_seq, kc_sem_out, Array.toList_push, hR.2, kc_blk_o, o5, s4, o4, o3, o2, o1, leafStmt_kc,
    kc_packBytes_outBytes, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨a0, a1, a2, a3, -⟩ := hR.1
  rw [a0, a1, a2, a3]

/-- **DIET-Wire v2 node witness output** using shared `XB.bothChildrenB`: tag `1`, `c'` (tape words `10..13`),
`leafStmt h 131072` (`h` at `6..9`, constant `n = 2^17`), child A & child B from half-slots `30` and `31`. -/
def nodeOutIRBC : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 10 4) (.seq (leafStmtIRConst 6 (toWord 131072)) XB.bothChildrenB))

def decBOfC (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRBC)

theorem wf_nodeOutIRBC : WF nodeOutIRBC :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIRConst _ _, XB.wf_bothChildrenB⟩

theorem noLoopT_nodeOutIRBC : NoLoopT nodeOutIRBC :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIRConst _ _,
    XB.noLoopT_bothChildrenB⟩

set_option maxRecDepth 25000 in
theorem cost_nodeOutIRBC (t : Nat) : cost nodeOutIRBC t ≤ 27000000 := by
  have he := Multiproof.SmallCaps.cost_emitLeft_le t
  have hs1 := cost_scpIR XB.halfStrideB XB.tBA 1 tB6 t (by decide)
  have hs2 := cost_scpIR XB.halfStrideB XB.tBB 1 tB6 t (by decide)
  have et : cost (tcp6IR 10 4) t ≤ 100 := by
    rw [Multiproof.SmallCaps.noLoop_cost _ (by simp [tcp6IR, tcp6Body, NoLoopT]) t]; decide
  have ea : cost (leafStmtIRConst 6 (toWord 131072)) t ≤ 1000000 := by
    refine (cost_leafStmtIRConst 6 (toWord 131072) t).trans ?_
    rw [Multiproof.SmallCaps.noLoop_cost _ (noLoopT_leafStmtIR ..) t]; decide +kernel
  have e1 : cost (emit6IR (toWord 1)) t ≤ 10 := by
    rw [Multiproof.SmallCaps.noLoop_cost _ (by simp [emit6IR, NoLoopT]) t]; decide
  have hIter : cost XB.childIterB t ≤ 12000000 + (16 + 13 * XB.halfStrideB) + 20 := by
    simp only [XB.childIterB, cost, hs1, hs2, max_self, blkSteps, List.length_cons, List.length_nil]
    norm_num; omega
  have hBoth : cost XB.bothChildrenB t ≤ 20 + 2 * (cost XB.childIterB t + 10) := by
    simp only [XB.bothChildrenB, cost, blkSteps, List.length_cons, List.length_nil,
      toNat_toWord (show 2 < 2 ^ 64 by norm_num)]
    norm_num; omega
  simp only [nodeOutIRBC, cost]
  simp only [XB.halfStrideB] at hIter
  omega

theorem outs_nodeOutIRBC (t : Nat) : outs nodeOutIRBC t ≤ 204240 := by
  have ho := Multiproof.SmallCaps.outs_emitLeft_le t
  have ot : outs (tcp6IR 10 4) t = 4 := by
    rw [Multiproof.SmallCaps.noLoop_outs _ (by simp [tcp6IR, tcp6Body, NoLoopT]) t]; decide
  have oh := outs_leafStmtIRConst 6 (toWord 131072) t
  simp only [nodeOutIRBC, XB.bothChildrenB, XB.childIterB, outs, emit6IR, outs_scpIR, ot, oh,
    toNat_toWord (show 2 < 2 ^ 64 by norm_num), max_self, Nat.zero_add]
  omega

theorem sizeIR_nodeOutIRBC : sizeIR nodeOutIRBC ≤ 133000 := by
  have hl := Multiproof.SmallCaps.size_emitLeft
  have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h2 : sizeIR (tcp6IR 10 4) ≤ 100 := by decide
  have h3 : sizeIR (leafStmtIRConst 6 (toWord 131072)) ≤ 12000 := by
    refine (sizeIR_leafStmtIRConst 6 (toWord 131072)).trans ?_
    rw [sizeIR_leafStmtIR]; decide
  have h4 : sizeIR XB.childIterB ≤ sizeIR Multiproof.SmallCaps.emitLeftChild + 100 := by
    simp only [XB.childIterB, sizeIR, sizeIR_scpIR, blkSteps, List.length_cons, List.length_nil]
    norm_num; omega
  have h5 : sizeIR XB.bothChildrenB ≤ sizeIR XB.childIterB + 20 := by
    simp only [XB.bothChildrenB, sizeIR, blkSteps, List.length_cons, List.length_nil]
    norm_num; omega
  simp only [nodeOutIRBC, sizeIR]
  omega

set_option maxRecDepth 8000 in
theorem nodeOutIRBC_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : canonicalBase + streamWords ≤ s.M.size) (c' h : Digest)
    (hc : (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (6 + i) 0 = (packBytes h.toList).getD i 0) :
    (semXIR I nodeOutIRBC s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h 131072)
      (storedLeft (fun j => rd s.M (XB.tBA + physicalWord j)) (fun j => rd s.M (XB.tBA + j)) (sigOf (rd s.M) XB.sBA))
      (storedLeft (fun j => rd s.M (XB.tBB + physicalWord j)) (fun j => rd s.M (XB.tBB + j)) (sigOf (rd s.M) XB.sBB))) := by
  simp only [nodeOutIRBC, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have z1 := size_sem I (emit6IR (toWord 1)) s
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 z1 g1
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 10) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 10 4) s1
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 10 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 10 4) s1 = s2 at e2 i2 z2 g2
  obtain ⟨e3, g3⟩ := leafStmtIRConst_sem I s2 i2 h 131072 hh (by decide) (by decide)
  have i3 := inv_sem I (wf_leafStmtIRConst 6 (toWord 131072)) i2
  have z3 := size_sem I (leafStmtIRConst 6 (toWord 131072)) s2
  generalize semXIR I (leafStmtIRConst 6 (toWord 131072)) s2 = s3 at e3 i3 z3 g3
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  rw [XB.bothChildrenB_sem I s3 i3 (by rw [z3, z2, z1]; exact hroom), e3, e2, e1, hc]
  have hAeq : storedLeft (fun j => rd s3.M (XB.tBA + physicalWord j)) (fun j => rd s3.M (XB.tBA + j)) (sigOf (rd s3.M) XB.sBA) =
      storedLeft (fun j => rd s.M (XB.tBA + physicalWord j)) (fun j => rd s.M (XB.tBA + j)) (sigOf (rd s.M) XB.sBA) := by
    unfold storedLeft
    rw [sigOf_congr (fun j _ => G3 _ (by simp only [regs, XB.sBA]; omega)),
      readTrace6_congr lensD (fun j _ => G3 _ (by simp only [regs, XB.tBA]; omega)),
      readTrace6_congr Multiproof.SmallCaps.physicalLens (fun j _ => G3 _ (by simp only [regs, XB.tBA]; omega))]
  have hBeq : storedLeft (fun j => rd s3.M (XB.tBB + physicalWord j)) (fun j => rd s3.M (XB.tBB + j)) (sigOf (rd s3.M) XB.sBB) =
      storedLeft (fun j => rd s.M (XB.tBB + physicalWord j)) (fun j => rd s.M (XB.tBB + j)) (sigOf (rd s.M) XB.sBB) := by
    unfold storedLeft
    rw [sigOf_congr (fun j _ => G3 _ (by simp only [regs, XB.sBB]; omega)),
      readTrace6_congr lensD (fun j _ => G3 _ (by simp only [regs, XB.tBB]; omega)),
      readTrace6_congr Multiproof.SmallCaps.physicalLens (fun j _ => G3 _ (by simp only [regs, XB.tBB]; omega))]
  rw [hAeq, hBeq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## Two-branch compact union extractor (`extIRU2C`, `extXU2C`, `EXU2C`) -/

/-- `vk` extracted from the wire proof (`bytes 72..104` on CompactB DIET-Wire v2, else standard `hdrKey6`). -/
def hdrKey6C (π : Proof) : Digest :=
  if isSizeBC π.size = true then Vector.ofFn fun i => π.data.getD (72 + i.val) 0
  else hdrKey6 π

/-- Off `pz6F`, a nonempty proof runs `decB` (whose front range-guards `SizeBC`); empty proof outputs nothing. -/
def elseBC (decB : XIR) : XIR := .seq (parseIR 0) (.ite rIsSz (.blk []) decB)

def decUIR2C (DD decB : XIR) : XIR :=
  .ite rIsSz (dec6F DD) (elseBC decB)

def extIRU2C (DD decB : XIR) : XIR :=
  .seq (parseIR pz6F) (.ite rIsK (decUIR2C DD decB) wIR)

def extXU2C (DD decB : XIR) : XProg := toProg XB.mem6B mpwX (extIRU2C DD decB)

def EXU2C (A : Digest → Digest → Signed → Bool) (DD decB : XIR) (c : Digest) (π : Proof) (L : Log) :
    Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden XB.mem6B mpwX (extIRU2C DD decB) c π L else search A (hdrKey6C π) c)
  else decode π

structure DecOkBC (decB : XIR) : Prop where
  wf : WF decB
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size ≤ 8 * outCap → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length decB s
  cost : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 36 + 8000 * t
  outs : ∀ t, outs decB t ≤ outCap

def frontStBC (inp : List Word) : St :=
  semXIR inp.toArray frontAllBC (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz6F) (initSt (XB.mem6B + mpwX * inp.length))))

def preOutBC (frontB descB : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz6F) (initSt (XB.mem6B + mpwX * inp.length)))))

def fillStBC (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRBC (frontStBC (extractorInput c π L))

theorem lo_parseIR (pz : Nat) : Lo (parseIR pz) := by
  simp +decide [parseIR, readAt, kindPs, Lo, Prim.dst, regs, rA, rLen, rB0, rK, rIsK, rIsSz]

theorem wf_sizeCheckBC : WF sizeCheckBC := by
  simp +decide [sizeCheckBC, readAt, WF, Prim.dst, rA, rLen, rIsSz]

theorem lo_sizeCheckBC : Lo sizeCheckBC := by
  simp +decide [sizeCheckBC, readAt, Lo, Prim.dst, regs, rA, rLen, rIsSz]

theorem noLoop_sizeCheckBC : NoLoopT sizeCheckBC := by
  simp [sizeCheckBC, readAt, NoLoopT]

theorem hasOut_sizeCheckBC : hasOut sizeCheckBC = false := rfl
theorem outs_sizeCheckBC (t : Nat) : outs sizeCheckBC t = 0 := rfl

theorem cost_sizeCheckBC (t : Nat) : cost sizeCheckBC t = 11 := by
  simp only [sizeCheckBC, readAt, cost, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem sizeIR_sizeCheckBC : sizeIR sizeCheckBC = 11 := by
  simp only [sizeCheckBC, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem sizeCheckBC_sem (I : Array Word) (s : St) (hInv : Inv s.M) {sz : Nat}
    (hsz : sz < 2 ^ 64) (hI4 : I.getD 4 0 = toWord sz) :
    Inv (semXIR I sizeCheckBC s).M ∧
    (semXIR I sizeCheckBC s).M.size = s.M.size ∧
    (semXIR I sizeCheckBC s).o = s.o ∧
    (∀ y, regs ≤ y → rd (semXIR I sizeCheckBC s).M y = rd s.M y) ∧
    rd (semXIR I sizeCheckBC s).M rIsSz = if isSizeBC sz = true then 1 else 0 := by
  have hInv1 := inv_sem I wf_sizeCheckBC hInv
  have hSz1 : (semXIR I sizeCheckBC s).M.size = s.M.size := size_sem ..
  have hO1 : (semXIR I sizeCheckBC s).o = s.o := sem_o I sizeCheckBC s hasOut_sizeCheckBC
  have hFr1 : ∀ y, regs ≤ y → rd (semXIR I sizeCheckBC s).M y = rd s.M y :=
    hframe I sizeCheckBC s lo_sizeCheckBC
  refine ⟨hInv1, hSz1, hO1, hFr1, ?_⟩
  let s1 := semXIR I (readAt rLen 4) s
  have hM1 : Inv s1.M := inv_sem I (by simp +decide [readAt, WF, Prim.dst, rA, rLen]) hInv
  have hs1 : regs ≤ s1.M.size := hM1.1
  have hLen1 : rd s1.M rLen = toWord sz := by
    rw [rd_readAt I s hInv (by decide) (by norm_num), hI4]
  have hstep : ∀ (M : Mem) (r : Nat) (v : Word), regs ≤ M.size → r < regs →
      (M.setIfInBounds r v).size = M.size ∧ rd (M.setIfInBounds r v) r = v ∧
      ∀ q, q ≠ r → rd (M.setIfInBounds r v) q = rd M q := fun M r v hM hr =>
    ⟨size_set .., rd_set_self (by omega), fun q hq => rd_set_ne (Ne.symm hq)⟩
  have hcons : ∀ (p : Prim) (ps : List Prim) (M : Mem), runPrims (p :: ps) M = runPrims ps (p.run M) :=
    fun _ _ _ => rfl
  change rd (semXIR I (.blk [.const rA (toWord logicalFrontB), .op .sub rLen rLen rA,
      .const rA (toWord (pzBC - logicalFrontB + 1)), .op .ltu rIsSz rLen rA]) s1).M rIsSz = _
  dsimp only [semXIR]
  generalize s1.M = M0 at hs1 hLen1
  rw [hcons]; dsimp only [Prim.run]
  obtain ⟨z1, a1, f1⟩ := hstep M0 rA (toWord logicalFrontB) hs1 (by decide)
  generalize M0.setIfInBounds rA (toWord logicalFrontB) = M1 at z1 a1 f1
  rw [hcons]; dsimp only [Prim.run]
  have hL1 : rd M1 rLen = toWord sz := (f1 _ (by decide)).trans hLen1
  rw [hL1, a1]
  obtain ⟨z2, l2, f2⟩ := hstep M1 rLen (XOp.sub.eval (toWord sz) (toWord logicalFrontB)) (by omega) (by decide)
  generalize M1.setIfInBounds rLen (XOp.sub.eval (toWord sz) (toWord logicalFrontB)) = M2 at z2 l2 f2
  rw [hcons]; dsimp only [Prim.run]
  obtain ⟨z3, a3, f3⟩ := hstep M2 rA (toWord (pzBC - logicalFrontB + 1)) (by omega) (by decide)
  generalize M2.setIfInBounds rA (toWord (pzBC - logicalFrontB + 1)) = M3 at z3 a3 f3
  rw [hcons]; dsimp only [Prim.run]
  have hL3 : rd M3 rLen = XOp.sub.eval (toWord sz) (toWord logicalFrontB) := (f3 _ (by decide)).trans l2
  rw [hL3, a3]
  obtain ⟨-, res, -⟩ := hstep M3 rIsSz
    (XOp.ltu.eval (XOp.sub.eval (toWord sz) (toWord logicalFrontB)) (toWord (pzBC - logicalFrontB + 1)))
    (by omega) (by decide)
  have hnil : ∀ M, runPrims [] M = M := fun _ => rfl
  rw [hnil, res]
  change (if (toWord sz - toWord logicalFrontB) < toWord (pzBC - logicalFrontB + 1) then (1 : Word) else 0) = _
  have hlt_iff : ((toWord sz - toWord logicalFrontB) < toWord (pzBC - logicalFrontB + 1)) ↔
      (isSizeBC sz = true) := by
    rw [BitVec.lt_def, BitVec.toNat_sub, isSizeBC_iff, SizeBC]
    change (2 ^ 64 - (toWord logicalFrontB).toNat + (toWord sz).toNat) % 2 ^ 64 <
      (toWord (pzBC - logicalFrontB + 1)).toNat ↔ logicalFrontB ≤ sz ∧ sz ≤ pzBC
    rw [toNat_toWord hsz,
        toNat_toWord (by unfold logicalFrontB; decide),
        toNat_toWord (by unfold pzBC shortFrontBytes payloadBytes logicalFrontB; decide)]
    unfold logicalFrontB pzBC shortFrontBytes payloadBytes
    by_cases hlo : 11768 ≤ sz
    · have hcut : 2 ^ 64 - 11768 + sz = 2 ^ 64 + (sz - 11768) := by omega
      rw [hcut, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases hok : isSizeBC sz = true
  · rw [if_pos (hlt_iff.mpr hok), if_pos hok]
  · rw [if_neg (fun h => hok (hlt_iff.mp h)), if_neg hok]

theorem wf_chainBCDyn : WF chainBCDyn := wf_denseChainDyn nChB tabBC

theorem wf_readsIRBCDyn : WF readsIRBCDyn :=
  ⟨wf_projectedReadMIRMchgDyn .., wf_projectedReadMIRMchgDyn .., wf_projectedReadMIRMchgDyn ..⟩

theorem noLoopT_readsIRBCDyn : NoLoopT readsIRBCDyn :=
  ⟨noLoop_projectedReadMIRMchgDyn .., noLoop_projectedReadMIRMchgDyn .., noLoop_projectedReadMIRMchgDyn ..⟩

theorem wf_frontBodyBC : WF frontBodyBC :=
  ⟨wf_dynPLIR, wf_idxIR4TDyn _ _, wf_recoverPrefixB, wf_dynPLIR, wf_resetDenseB, wf_chainBCDyn, wf_readsIRBCDyn⟩

theorem wf_frontAllBC : WF frontAllBC :=
  ⟨wf_sizeCheckBC, wf_frontBodyBC, by simp [WF]⟩

theorem hasOut_readsIRBCDyn : hasOut readsIRBCDyn = false := by
  simp only [readsIRBCDyn, readPBC, hasOut, hasOut_projectedReadMIRMchgDyn]; rfl

theorem hasOut_frontBodyBC : hasOut frontBodyBC = false := by
  simp only [frontBodyBC, hasOut, hasOut_dynPLIR, hasOut_idxIR4TDyn, hasOut_recoverPrefixB,
    hasOut_resetDenseB, show hasOut chainBCDyn = false from hasOut_denseChainDyn .., hasOut_readsIRBCDyn]
  rfl

theorem hasOut_frontAllBC : hasOut frontAllBC = false := by
  simp only [frontAllBC, hasOut, hasOut_sizeCheckBC, hasOut_frontBodyBC]; rfl

theorem outs_readsIRBCDyn (t : Nat) : outs readsIRBCDyn t = 0 := by
  simp only [readsIRBCDyn, readPBC, outs, outs_projectedReadMIRMchgDyn]

theorem outs_frontBodyBC (t : Nat) : outs frontBodyBC t = 0 := by
  have hch : outs chainBCDyn t = 0 := outs_denseChainDyn ..
  simp only [frontBodyBC, outs, outs_dynPLIR, outs_idxIR4TDyn, outs_recoverPrefixB,
    outs_resetDenseB, hch, outs_readsIRBCDyn]

theorem outs_frontAllBC (t : Nat) : outs frontAllBC t = 0 := by
  simp only [frontAllBC, outs, outs_sizeCheckBC, outs_frontBodyBC, max_self]

theorem cost_readsIRBCDyn (t : Nat) : cost readsIRBCDyn t ≤ 32000000000000 := by
  simp only [readsIRBCDyn, readPBC, cost]
  rw [cost_projectedReadMIRMchgDyn _ _ _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIRMchgDyn _ _ _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIRMchgDyn _ _ _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB])]
  have h0 : htB 0 = 23 := rfl
  have h1 : htB 1 = 22 := rfl
  have h2 : htB 2 = 22 := rfl
  rw [h0, h1, h2]
  have hs : lookSepDynCost ≤ 10774 := by decide
  have hw0 : walkMchgCost 0 23 23 ≤ 275000 := by decide
  have hw1 : walkMchgCost 1 22 22 ≤ 275000 := by decide
  have hw2 : walkMchgCost 2 22 22 ≤ 275000 := by decide
  have hl0 : readLeafMchgCost 0 ≤ 8152 := by decide
  have hl1 : readLeafMchgCost 1 ≤ 8152 := by decide
  have hl2 : readLeafMchgCost 2 ≤ 8152 := by decide
  simp only [occB]
  generalize lookSepDynCost = s at hs ⊢
  generalize readLeafMchgCost 0 = l0 at hl0 ⊢
  generalize readLeafMchgCost 1 = l1 at hl1 ⊢
  generalize readLeafMchgCost 2 = l2 at hl2 ⊢
  generalize walkMchgCost 0 23 23 = w0 at hw0 ⊢
  generalize walkMchgCost 1 22 22 = w1 at hw1 ⊢
  generalize walkMchgCost 2 22 22 = w2 at hw2 ⊢
  omega

theorem cost_frontAllBC_le (t : Nat) :
    cost frontAllBC t ≤ 32000000300000 + t / 5 * 27487 + 240 * t := by
  have hidx := cost_idxIR4TDyn bXB pLSlot t
  have hrec := cost_recoverPrefixB t
  unfold denseWordsB at hrec
  have hres := cost_resetDenseB t
  have hc : cost chainBCDyn t ≤ 200 + 9 * tabBC.length + 240 * t := cost_denseChainDyn_le nChB tabBC t
  rw [tabBC_length, chainOKB.2.1] at hc
  have hr := cost_readsIRBCDyn t
  have e : cost frontAllBC t =
      cost sizeCheckBC t + (max (cost dynPLIR t + (cost (idxIR4TDyn bXB pLSlot) t +
        (cost recoverPrefixB t + (cost dynPLIR t + (cost resetDenseB t +
          (cost chainBCDyn t + cost readsIRBCDyn t + 1) + 1) + 1) + 1) + 1) + 1)
        (blkSteps 0) + 1) + 1 := rfl
  rw [e, cost_sizeCheckBC, cost_dynPLIR, hres]
  have hblk : blkSteps 0 = 1 := rfl
  rw [hblk]
  generalize cost (idxIR4TDyn bXB pLSlot) t = ci at hidx ⊢
  generalize cost recoverPrefixB t = crec at hrec ⊢
  generalize cost chainBCDyn t = cch at hc ⊢
  generalize cost readsIRBCDyn t = cr at hr ⊢
  omega

theorem sizeIR_readsIRBCDyn : sizeIR readsIRBCDyn ≤ 32500 := by
  simp only [readsIRBCDyn, readPBC, sizeIR_seq, size_projectedReadMIRMchgDyn]
  have h0 : htB 0 = 23 := rfl
  have h1 : htB 1 = 22 := rfl
  have h2 : htB 2 = 22 := rfl
  rw [h0, h1, h2]
  have hs : lookSepDynSize ≤ 318 := by decide
  have hw0 : walkMchgSize 0 23 23 ≤ 10000 := by decide
  have hw1 : walkMchgSize 1 22 22 ≤ 10000 := by decide
  have hw2 : walkMchgSize 2 22 22 ≤ 10000 := by decide
  have hl0 : readLeafMchgSize 0 ≤ 284 := by decide
  have hl1 : readLeafMchgSize 1 ≤ 290 := by decide
  have hl2 : readLeafMchgSize 2 ≤ 290 := by decide
  generalize lookSepDynSize = s at hs ⊢
  generalize readLeafMchgSize 0 = l0 at hl0 ⊢
  generalize readLeafMchgSize 1 = l1 at hl1 ⊢
  generalize readLeafMchgSize 2 = l2 at hl2 ⊢
  generalize walkMchgSize 0 23 23 = w0 at hw0 ⊢
  generalize walkMchgSize 1 22 22 = w1 at hw1 ⊢
  generalize walkMchgSize 2 22 22 = w2 at hw2 ⊢
  omega

theorem sizeIR_frontAllBC : sizeIR frontAllBC ≤ 110000 := by
  have hidx := sizeIR_idxIR4TDyn_le bXB pLSlot
  have hrec := sizeIR_recoverPrefixB
  unfold denseWordsB at hrec
  have hres : sizeIR resetDenseB = 5 := sizeIR_resetDenseB
  have hc : sizeIR chainBCDyn ≤ 580 + 10 * tabBC.length := size_denseChainDyn_le nChB tabBC
  rw [tabBC_length, chainOKB.2.1] at hc
  have hr := sizeIR_readsIRBCDyn
  have hite : ∀ r a b, sizeIR (.ite r a b) = sizeIR a + sizeIR b + 1 := fun _ _ _ => rfl
  have hblk : sizeIR (.blk []) = 1 := rfl
  rw [frontAllBC, sizeIR_seq, hite, frontBodyBC, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq,
      sizeIR_seq, sizeIR_seq, hblk, sizeIR_sizeCheckBC, sizeIR_dynPLIR, hres]
  generalize sizeIR (idxIR4TDyn bXB pLSlot) = si at hidx ⊢
  generalize sizeIR recoverPrefixB = sr at hrec ⊢
  generalize sizeIR chainBCDyn = sc at hc ⊢
  generalize sizeIR readsIRBCDyn = srd at hr ⊢
  omega

theorem wf_extIRU2C {DD decB : XIR} (h6 : WF (dec6F DD)) (hB : WF decB) :
    WF (extIRU2C DD decB) :=
  ⟨wf_parseIR _, ⟨h6, wf_parseIR _, by simp [WF], hB⟩, wf_wIR⟩

theorem fuel_coversU2C {DD decB : XIR} (h6 : ∀ t, cost (dec6F DD) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (hB : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 36 + 8000 * t)
    (t : Nat) : XB.mem6B + mpwX * t + cost (extIRU2C DD decB) t + 8 ≤ XB.fuel6B t := by
  have a := h6 t; have b' := hB t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  simp only [extIRU2C, decUIR2C, elseBC, cost, cost_parseIR, cost_wIR, List.length_nil, XB.mem6B, mpwX, XB.fuel6B] at *
  generalize blkSteps 0 = z at e
  (clear * - a b' e; omega)

theorem sizeU2C_gen {DD decB : XIR} (h : sizeIR (dec6F DD) + sizeIR decB ≤ 2 ^ 20 - 512) :
    (extXU2C DD decB).body.size ≤ progCap := by
  rw [extXU2C, body_size_toProg]
  have e : sizeIR (extIRU2C DD decB) = 2 * sizeIR (parseIR 0) + sizeIR (dec6F DD) +
      sizeIR decB + sizeIR (.blk []) + sizeIR wIR + 5 := by
    simp only [extIRU2C, decUIR2C, elseBC, sizeIR_seq, sizeIR, sizeIR_parseIR pz6F]
    omega
  have hw : sizeIR wIR + sizeIR (parseIR 0) + 3 + sizeIR (.blk []) = 53 := by
    have := sizeIR_extIRWith 0 (.blk [])
    simp only [extIRWith, sizeIR_seq, sizeIR] at this ⊢
    omega
  have hp : sizeIR (parseIR 0) ≤ 53 := by omega
  rw [e]
  simp only [progCap]
  omega

theorem wBranchU2C (A : Digest → Digest → Signed → Bool) (DD decB : XIR) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXU2C A DD decB c π L = decode π := by
  rw [EXU2C, if_neg (by simp [hW])]

theorem edenU2C_W (DD decB : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden XB.mem6B mpwX (extIRU2C DD decB) c π L = decode π := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o (XB.mem6B + mpwX * (extractorInput c π L).length)
  rw [Eden, den, extIRU2C]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pz6F) s0).M :=
    inv_sem _ (wf_parseIR pz6F) h0
  have hk5 := Lvm6.W.parse_isK pz6F (extractorInput c π L).toArray s0 h0
  have hz5 := parse_regs pz6F (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pz6F) s0).o = s0.o := parse_o _ _ _
  rw [semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz6F) s0 = s1 at h1 hk5 hz5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, wIR_sem _ _ h1 (by rw [hw]; (clear * - hπ; omega)), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [if_neg hk, decUIR2C, semXIR_ite]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    have hsz : π.size = 0 := by
      rw [WitnessSending.size_eq_length, he]; rfl
    have hz : rd s1.M rIsSz = 0 := by
      rw [hz5, h4, hsz, if_neg (by simp only [pz6F, answerFallbackBytes]; decide)]
    rw [if_pos hz, elseBC, semXIR_seq, semXIR_ite]
    have hz0 := parse_regs 0 (extractorInput c π L).toArray s1 h1
    have hz0' : rd (semXIR (extractorInput c π L).toArray (parseIR 0) s1).M rIsSz ≠ 0 := by
      rw [hz0, h4, hsz]; decide
    rw [if_neg hz0']
    simp [semXIR, parse_o, hpo, WitnessSending.decode, he, packBytes]

theorem haltsU2C {DD decB : XIR} (hD : DescOk6 DD) (hB : DecOkBC decB) (c : Digest)
    (π : Proof) (L : Log) (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extXU2C DD decB).run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRU2C (wf_dec6F hD) hB.wf
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hmem0 : XB.mem6B + mpwX * inp.length ≤ (initSt (XB.mem6B + mpwX * inp.length)).M.size := by
    rw [initSt_M, size_runPrims, Array.size_replicate]
  generalize hs0 : initSt (XB.mem6B + mpwX * inp.length) = s0 at h0 hmem0
  generalize hI : inp.toArray = I at h4
  have hsz : ∀ (pz : Nat) (s : St), Inv s.M → pz < 2 ^ 64 → rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0 →
      π.size = pz := by
    intro pz s hs hpz h
    rw [parse_regs pz I s hs, h4] at h
    by_contra hne
    refine h (if_neg fun he => hne (toWord_inj_lt (by (clear * - ha; omega)) hpz he))
  have h1 : Inv (semXIR I (parseIR pz6F) s0).M := inv_sem I (wf_parseIR _) h0
  have hmem1 : XB.mem6B + mpwX * inp.length ≤ (semXIR I (parseIR pz6F) s0).M.size := by rw [size_sem]; exact hmem0
  have hpo : (semXIR I (parseIR pz6F) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  have hpi := hsz pz6F s0 h0 (by simp only [pz6F, answerFallbackBytes]; norm_num)
  generalize hs1 : semXIR I (parseIR pz6F) s0 = s1 at h1 hmem1 hpi hpo
  have h2 : Inv (semXIR I (parseIR 0) s1).M := inv_sem I (wf_parseIR _) h1
  have hmem2 : XB.mem6B + mpwX * inp.length ≤ (semXIR I (parseIR 0) s1).M.size := by rw [size_sem]; exact hmem1
  have hpo2 : (semXIR I (parseIR 0) s1).o = #[] := by rw [parse_o, hpo]
  generalize hs2 : semXIR I (parseIR 0) s1 = s2 at h2 hmem2 hpo2
  have hB' : BoundsOk I inp.length (extIRU2C DD decB) s0 := by
    rw [extIRU2C, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz6F _ _) (wf_parseIR _) _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [if_pos hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) wf_wIR _ h1
    · rw [if_neg hk, decUIR2C, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [if_pos hz, elseBC, boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_parseIR 0 _ _) (wf_parseIR _) _ h1, ?_⟩
        rw [hs2, boundsOk_ite]
        by_cases hz2 : rd s2.M rIsSz = 0
        · rw [if_pos hz2, ← hI]
          exact hB.bounds c π L s2 hπ hq ht h2 hmem2
        · rw [if_neg hz2]; trivial
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec6F hD c π L (hpi hz) hq ht) (wf_dec6F hD) _ h1
  have hrun := run_toProg (P := extIRU2C DD decB) (input := inp) (f := XB.fuel6B inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB') (fuel_coversU2C (cost_dec6F_le hD) hB.cost _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRU2C DD decB) s0 = semXIR I wIR s1 := by
      rw [extIRU2C, semXIR_seq, hs1, semXIR_ite, if_pos hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hz2 : rd s2.M rIsSz = 0
      · have e : semXIR I (extIRU2C DD decB) s0 = semXIR I decB s2 := by
          rw [extIRU2C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR2C, semXIR_ite, if_pos hz,
            elseBC, semXIR_seq, hs2, semXIR_ite, if_pos hz2]
        have := outs_le (I := I) inp.length decB _ hB.wf h2
          (hI ▸ hB.bounds c π L s2 hπ hq ht h2 hmem2)
        rw [hpo2, ← e] at this
        have h3' := hB.outs inp.length
        simp only [Array.size_empty, Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h3'
      · have e : semXIR I (extIRU2C DD decB) s0 = semXIR I (.blk []) s2 := by
          rw [extIRU2C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR2C, semXIR_ite, if_pos hz,
            elseBC, semXIR_seq, hs2, semXIR_ite, if_neg hz2]
        have hl : (semXIR I (extIRU2C DD decB) s0).o.toList.length = 0 := by
          rw [e]; simp [semXIR, hpo2]
        rw [hl]; exact Nat.zero_le _
    · have e : semXIR I (extIRU2C DD decB) s0 = semXIR I (dec6F DD) s1 := by
        rw [extIRU2C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR2C, semXIR_ite, if_neg hz]
      have := outs_le (I := I) inp.length (dec6F DD) _ (wf_dec6F hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6F hD c π L (hpi hz) hq ht) (wf_dec6F hD) _ h1)
      rw [hpo, ← e] at this
      have h3' := outs_dec6F hD inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3'

/-! ## Output extraction on both branches (`ex6F_some_memB` and `extEqBC_tape`) -/

theorem ex6F_some_memB {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk : Digest}
    (A : Digest → Digest → Signed → Bool) (decB : XIR) (I : OpeningIface)
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hS : isS π = true) (hs : π.size = pz6F) (hD : W.InDomW c π L)
    (hE : ExBip (schemeOf prog P17 vk) (fun _ => .tag228) (fun _ x h => (x, h)) c (π.extract 0 rawBytes) L =
      some (x, h))
    (hI : Inv (preOut6F DD (extractorInput c π L)).M)
    (hO : (preOut6F DD (extractorInput c π L)).o = #[])
    (hH : HeapHolds (preOut6F DD (extractorInput c π L)).M (pick6 I h)) :
    EXU2C A DD decB c π L = some (ExtSpec6F I c x h) := by
  rw [EXU2C, if_pos hS, if_pos hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6F inp.toArray _ h0
  have hz5 := parse_regs pz6F inp.toArray _ h0
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    rw [← this, hs]; simp only [pz6F, answerFallbackBytes]; norm_num
  have hb0 : π.data[0]? = some sByte := by
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6F := by
    rw [getD_toArray, tape_getD4, hs]; rfl
  rw [if_pos hK5] at hk5
  rw [if_pos hZ] at hz5
  rw [extIRU2C, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR2C, semXIR_ite,
    if_neg (by rw [hz5]; decide), dec6F, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray DD (semXIR inp.toArray frontIR6F (semXIR inp.toArray (parseIR pz6F)
    (initSt (XB.mem6B + mpwX * inp.length)))) = preOut6F DD inp from rfl]
  have hroom : mem6 ≤ (preOut6F DD inp).M.size := by
    simp only [preOut6F, frontSt6F, size_sem, initSt_M, size_runPrims, Array.size_replicate, mem6, XB.mem6B]
    omega
  have hTape := hdrTape6_fallback c π L x h hs hE
  rw [layeredOut_held inp.toArray _ hI hroom hH (hdrView P17 x) hTape, hO, Array.toList_empty, List.nil_append]
  exact decodeWit_witWords _ (layeredWitFits (hdrView P17 x) (pick6 I h))

theorem hdrKey6C_eq_fallback {π : Proof} (hs : π.size = pz6F) :
    hdrKey6C π = X.hdrKey6 (π.extract 0 rawBytes) := by
  have hnot : ¬ (isSizeBC π.size = true) := by
    rw [hs]; unfold isSizeBC pz6F answerFallbackBytes logicalFrontB pzBC shortFrontBytes payloadBytes; decide
  unfold hdrKey6C X.hdrKey6
  rw [if_neg hnot]
  have hle : rawBytes ≤ π.size := by rw [hs]; decide
  have hsz : (π.extract 0 rawBytes).data.toList.length = rawBytes := by
    rw [Array.length_toList, ByteArray.size_data, raw_extract_size hs]; rfl
  have hsz2 : π.data.toList.length = pz6F := by
    rw [Array.length_toList, ByteArray.size_data]; exact hs
  have htake : π.data.toList.take (hdrLen P17) = (π.extract 0 rawBytes).data.toList.take (hdrLen P17) := by
    have hhl : hdrLen P17 = 824 := rfl
    refine List.ext_getElem (by rw [List.length_take, List.length_take, hsz, hsz2, hhl]; decide) fun i h1 h2 => ?_
    rw [List.getElem_take, List.getElem_take]
    have hi : i < rawBytes := by
      rw [List.length_take, hsz2, hhl] at h1
      simp only [pz6F, answerFallbackBytes, rawBytes] at h1 ⊢
      omega
    have e := extract_data_getD hi hle
    rw [List.getD_eq_getElem _ _ (by rw [hsz]; exact hi),
      List.getD_eq_getElem _ _ (by rw [hsz2]; unfold pz6F answerFallbackBytes rawBytes at *; omega)] at e
    exact e.symm
  rw [htake]

/-- DIET-Wire v2 tape view of the header: `x.n = 131072`, `h` at tape words `6..9`, `c'` at tape words `10..13`. -/
def HdrTapeC (I : Array Word) (x : Hdr) : Prop :=
  x.n.toNat = 131072 ∧
    (∀ i < 4, I.getD (6 + i) 0 = (packBytes x.h.toList).getD i 0) ∧
    (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes x.c'.toList

theorem extEqBC_tape (A : Digest → Digest → Signed → Bool) (DD : XIR) {frontB descB : XIR} (q : Stack)
    {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTapeC (extractorInput c π L).toArray x) (hS : isS π = true)
    (hlen : SizeBC π.size) (hD : W.InDomW c π L)
    (hI : Inv (preOutBC frontB descB (extractorInput c π L)).M)
    (hO : (preOutBC frontB descB (extractorInput c π L)).o = #[])
    (hH : HeapHoldsB (preOutBC frontB descB (extractorInput c π L)).M q) :
    EXU2C A DD (decBOfC frontB descB) c π L = some (witOfB x q) := by
  obtain ⟨hn, t6, t10⟩ := hT
  rw [EXU2C, if_pos hS, if_pos hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6F inp.toArray _ h0
  have hz5 := parse_regs pz6F inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz6F) h0
  have hzB := parse_regs 0 inp.toArray _ h1
  have hne := sizeBC_ne hlen
  have hlt := sizeBC_lt hlen
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    have := hne.2
    omega
  have hb0 : π.data[0]? = some sByte := by
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6F := fun he =>
    hne.1 (toWord_inj_lt hlt (by unfold pz6F answerFallbackBytes; decide) (hZ.symm.trans he))
  have hZ0 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 0 := fun he =>
    hne.2 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  rw [if_pos hK5] at hk5
  rw [if_neg hZ6] at hz5
  rw [if_neg hZ0] at hzB
  rw [extIRU2C, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR2C, semXIR_ite, if_pos hz5,
    elseBC, semXIR_seq, semXIR_ite, if_pos hzB, decBOfC, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pz6F) (initSt (XB.mem6B + mpwX * inp.length)))))
      = preOutBC frontB descB inp from rfl]
  have hroom : canonicalBase + streamWords ≤ (preOutBC frontB descB inp).M.size := by
    simp only [preOutBC, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    exact (show canonicalBase + streamWords ≤ XB.mem6B by decide).trans (Nat.le_add_right _ _)
  rw [nodeOutIRBC_sem inp.toArray _ hI hroom x.c' x.h t10 t6, hO, Array.toList_empty,
    List.nil_append, ← hn, XB.out_witOfB hH]
  exact XB.decodeWit_witOfB x q

/-! ## Compact front + fill on `(c, π, L)` matching `raw` -/

private theorem dense_keepBC {i : Nat} {s t : St} {w : Nat → Word}
    (hf : ∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) → rd t.M y = rd s.M y)
    (hi : denseBase + denseWordsB ≤ wBB i) (hD : ∀ j < denseWordsB, rd s.M (denseBase + j) = w j) :
    ∀ j < denseWordsB, rd t.M (denseBase + j) = w j := fun j hj =>
  (hf _ (by unfold regs denseBase; omega) (Or.inl (by omega))).trans (hD j hj)

theorem front_semBC {c : Digest} {π front raw : Proof} {L : Log}
    (hπ : SizeBC π.size) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hSep : ∀ i < 3, ∃ aSep, fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i) = some aSep ∧
      L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some (sepIdxOf L aSep) ∧
      sepIdxOf L aSep < L.length) :
    Inv (frontStBC (extractorInput c π L)).M ∧ (frontStBC (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) =
        (rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
          (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (frontStBC (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < denseWordsB,
      rd (frontStBC (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (frontStBC (extractorInput c π L)).o = #[] := by
    rw [frontStBC, sem_o _ _ _ hasOut_frontAllBC, parse_o, parse_o, initSt_o]
  suffices H : Inv (frontStBC (extractorInput c π L)).M ∧
      (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
        rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) =
          (rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
            (XB.capB raw i) p).getD t 0) ∧
      (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd (frontStBC (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
      (∀ j < denseWordsB,
        rd (frontStBC (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) from
    ⟨H.1, hO, H.2.1, H.2.2.1, H.2.2.2⟩
  have hM₀a := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6F) h0
  have hM₀c := inv_sem (extractorInput c π L).toArray (wf_parseIR 0) hM₀a
  have hz₀c : (semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
      (parseIR pz6F) (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)))).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  have hI4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hπlt : π.size < 2 ^ 64 := sizeBC_lt hπ
  have hπ7 : π.size + 7 < 2 ^ 64 := by
    have := hπ.2; unfold pzBC shortFrontBytes payloadBytes at this; omega
  have hpL60 : posL π.size ≤ 2 ^ 60 := by
    have := hπ.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
  rw [frontStBC]
  generalize semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
    (parseIR pz6F) (initSt (XB.mem6B + mpwX * (extractorInput c π L).length))) = sP at hM₀c hz₀c ⊢
  obtain ⟨hMc, hzc, -, -, hFlag⟩ := sizeCheckBC_sem (extractorInput c π L).toArray sP hM₀c hπlt hI4
  rw [if_pos ((isSizeBC_iff _).mpr hπ)] at hFlag
  rw [frontAllBC, semXIR_seq, semXIR_ite, if_neg (by rw [hFlag]; decide)]
  generalize semXIR (extractorInput c π L).toArray sizeCheckBC sP = sC at hMc hzc ⊢
  have hzc' : sC.M.size = XB.mem6B + mpwX * (extractorInput c π L).length := hzc.trans hz₀c
  rw [frontBodyBC]
  repeat rw [semXIR_seq]
  have hpLRoom : pLSlot < sC.M.size := by rw [hzc']; unfold pLSlot denseBase XB.mem6B; omega
  obtain ⟨hM₀, hz₀', -, hPL₀⟩ := dynPLIR_sem (extractorInput c π L).toArray sC hMc hpLRoom hπ7 hI4
  have hz₀ : (semXIR (extractorInput c π L).toArray dynPLIR sC).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := hz₀'.trans hzc'
  have hPL₀v : rd (semXIR (extractorInput c π L).toArray dynPLIR sC).M pLSlot = toWord (posL π.size) := by
    simpa using hPL₀ pLSlot (by decide)
  generalize semXIR (extractorInput c π L).toArray dynPLIR sC = s₀ at hM₀ hz₀ hPL₀v ⊢
  have hlog := log_le_input c π L
  have hsz : bXB + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [XB.mem6B, bXB, mpwX]; omega
  obtain ⟨hIdxEq, -⟩ := idxIR4TDyn_eq_and_bounds (bX := bXB) (pLAddr := pLSlot) (pL := posL π.size)
    (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
    c π L rfl hq ht s₀ hM₀ hsz hPL₀v
  rw [hIdxEq, readsIRBCDyn, semXIR_seq, semXIR_seq]
  have hM₁ : Inv (semXIR (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s₀).M :=
    inv_sem (extractorInput c π L).toArray (wf_idxIR4T bXB (posL π.size)) hM₀
  have hz₁ : (semXIR (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s₀).M.size = s₀.M.size :=
    size_sem (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s₀
  let sIdx := semXIR (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s₀
  have hMRec : Inv (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M :=
    inv_sem (extractorInput c π L).toArray wf_recoverPrefixB hM₁
  have hzRec : (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M.size = s₀.M.size :=
    (size_sem ..).trans hz₁
  have hroom : denseBase + denseWordsB ≤ sIdx.M.size := by
    rw [hz₁, hz₀]; unfold denseBase denseWordsB XB.mem6B; omega
  have hrecData : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => recoveredPrefix_front c π front L sIdx
      (le_trans (by decide : shortFrontBytes + 16 ≤ logicalFrontB) hπ.1) hexp hM₁ hroom hj
  have hrecIdx : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M (bXB + a) =
      rd sIdx.M (bXB + a) := fun a _ =>
    recoverPrefixB_other _ sIdx hM₁ hroom (by unfold regs bXB; omega)
      (Or.inr (by unfold denseBase denseWordsB bXB; omega))
  generalize semXIR (extractorInput c π L).toArray recoverPrefixB sIdx = sRec
    at hMRec hzRec hrecData hrecIdx ⊢
  have hpLRoom2 : pLSlot < sRec.M.size := by rw [hzRec, hz₀]; unfold pLSlot denseBase XB.mem6B; omega
  obtain ⟨hMRec', hzRec', -, hPLRec'⟩ := dynPLIR_sem (extractorInput c π L).toArray sRec hMRec hpLRoom2 hπ7 hI4
  have hzRec'0 : (semXIR (extractorInput c π L).toArray dynPLIR sRec).M.size = s₀.M.size := hzRec'.trans hzRec
  have hPLRec'v : rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M pLSlot = toWord (posL π.size) := by
    simpa using hPLRec' pLSlot (by decide)
  have hrecData' : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => by
      have hf := hPLRec' (denseBase + j) (by unfold regs denseBase; omega)
      rw [if_neg (by unfold pLSlot denseBase; omega)] at hf
      exact hf.trans (hrecData j hj)
  have hrecIdx' : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M (bXB + a) =
      rd sIdx.M (bXB + a) :=
    fun a ha => by
      have hf := hPLRec' (bXB + a) (by unfold regs bXB; omega)
      rw [if_neg (by unfold pLSlot denseBase bXB; omega)] at hf
      exact hf.trans (hrecIdx a ha)
  generalize semXIR (extractorInput c π L).toArray dynPLIR sRec = sRec'
    at hMRec' hzRec'0 hPLRec'v hrecData' hrecIdx' ⊢
  have hMRes : Inv (semXIR (extractorInput c π L).toArray resetDenseB sRec').M :=
    inv_sem (extractorInput c π L).toArray wf_resetDenseB hMRec'
  have hzRes : (semXIR (extractorInput c π L).toArray resetDenseB sRec').M.size = s₀.M.size :=
    (size_sem ..).trans hzRec'0
  have hScr : DenseScratchZero (semXIR (extractorInput c π L).toArray resetDenseB sRec') := resetScratchB _ sRec' hMRec'
  have hPLRes : rd (semXIR (extractorInput c π L).toArray resetDenseB sRec').M pLSlot = toWord (posL π.size) :=
    (resetHeapB _ sRec' pLSlot (by decide)).trans hPLRec'v
  have hresData : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray resetDenseB sRec').M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => (resetHeapB _ sRec' _ (by unfold regs denseBase; omega)).trans (hrecData' j hj)
  have hresIdx : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray resetDenseB sRec').M (bXB + a) =
      rd sIdx.M (bXB + a) := fun a ha =>
    (resetHeapB _ sRec' _ (by unfold regs bXB; omega)).trans (hrecIdx' a ha)
  generalize semXIR (extractorInput c π L).toArray resetDenseB sRec' = sRes
    at hMRes hzRes hScr hPLRes hresData hresIdx ⊢
  obtain ⟨cA, cK⟩ := chainBC_sem c π front raw L hπ hM hq ht hS sRes hMRes hScr
    (by rw [hzRes, hz₀]; simp only [chEnd, XB.mem6B]; omega) hPLRes hresData
  have hM₂ : Inv (semXIR (extractorInput c π L).toArray chainBCDyn sRes).M :=
    inv_sem (extractorInput c π L).toArray wf_chainBCDyn hMRes
  have hz₂ : (semXIR (extractorInput c π L).toArray chainBCDyn sRes).M.size = s₀.M.size :=
    (size_sem ..).trans hzRes
  have hPL₂ : rd (semXIR (extractorInput c π L).toArray chainBCDyn sRes).M pLSlot = toWord (posL π.size) :=
    (cK pLSlot (by decide) (Or.inr (by unfold chEnd pLSlot denseBase; omega))).trans hPLRes
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray chainBCDyn sRes).M (bXB + a) =
      rd sIdx.M (bXB + a) := fun a ha =>
    (cK _ (by simp only [regs, bXB]; omega) (Or.inr (by simp only [chEnd, bXB]; omega))).trans (hresIdx a ha)
  have hD₂ : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray chainBCDyn sRes).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 := fun j hj =>
    (cK _ (by unfold regs denseBase; omega) (Or.inr (by unfold chEnd denseBase; omega))).trans (hresData j hj)
  generalize semXIR (extractorInput c π L).toArray chainBCDyn sRes = s₂
    at cA hM₂ hz₂ hPL₂ hX₂ hD₂ ⊢
  obtain ⟨aSep0, hfm0, hIdx0, -⟩ := hSep 0 (by decide)
  obtain ⟨aSep1, hfm1, hIdx1, -⟩ := hSep 1 (by decide)
  obtain ⟨aSep2, hfm2, hIdx2, -⟩ := hSep 2 (by decide)
  have hChN : nChB = 326 := chainOKB.2.1
  have hSepW0 : ∀ m < 4, rd s₂.M (ansB + 4 * sepChainIdx 0 + m) = (packBytes aSep0.toList).getD m 0 :=
    cA (sepChainIdx 0) (by rw [hChN]; decide) aSep0 hfm0
  have hSepW1_s2 : ∀ m < 4, rd s₂.M (ansB + 4 * sepChainIdx 1 + m) = (packBytes aSep1.toList).getD m 0 :=
    cA (sepChainIdx 1) (by rw [hChN]; decide) aSep1 hfm1
  have hSepW2_s2 : ∀ m < 4, rd s₂.M (ansB + 4 * sepChainIdx 2 + m) = (packBytes aSep2.toList).getD m 0 :=
    cA (sepChainIdx 2) (by rw [hChN]; decide) aSep2 hfm2
  obtain ⟨a0, f0, x0, m0, z0⟩ :=
    read_stepBC hπ hM hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hPL₂ hSepW0 hIdx0 hX₂ hD₂
  have hDt0 := dense_keepBC f0 (by decide) hD₂
  have hPLt0 : rd (semXIR (extractorInput c π L).toArray (readPBC 0) s₂).M pLSlot = toWord (posL π.size) :=
    (f0 pLSlot (by decide) (Or.inl (by decide))).trans hPL₂
  have hSepW1 : ∀ m < 4, rd (semXIR (extractorInput c π L).toArray (readPBC 0) s₂).M (ansB + 4 * sepChainIdx 1 + m) =
      (packBytes aSep1.toList).getD m 0 := fun m hm =>
    (f0 _ (by simp only [regs, ansB, sepChainIdx]; omega) (Or.inl (by simp only [ansB, sepChainIdx, wBB]; omega))).trans (hSepW1_s2 m hm)
  have hSepW2_t0 : ∀ m < 4, rd (semXIR (extractorInput c π L).toArray (readPBC 0) s₂).M (ansB + 4 * sepChainIdx 2 + m) =
      (packBytes aSep2.toList).getD m 0 := fun m hm =>
    (f0 _ (by simp only [regs, ansB, sepChainIdx]; omega) (Or.inl (by simp only [ansB, sepChainIdx, wBB]; omega))).trans (hSepW2_s2 m hm)
  generalize semXIR (extractorInput c π L).toArray (readPBC 0) s₂ = t0
    at a0 f0 x0 m0 z0 hDt0 hPLt0 hSepW1 hSepW2_t0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ :=
    read_stepBC hπ hM hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 hPLt0 hSepW1 hIdx1 x0 hDt0
  have hDt1 := dense_keepBC f1 (by decide) hDt0
  have hPLt1 : rd (semXIR (extractorInput c π L).toArray (readPBC 1) t0).M pLSlot = toWord (posL π.size) :=
    (f1 pLSlot (by decide) (Or.inl (by decide))).trans hPLt0
  have hSepW2 : ∀ m < 4, rd (semXIR (extractorInput c π L).toArray (readPBC 1) t0).M (ansB + 4 * sepChainIdx 2 + m) =
      (packBytes aSep2.toList).getD m 0 := fun m hm =>
    (f1 _ (by simp only [regs, ansB, sepChainIdx]; omega) (Or.inl (by simp only [ansB, sepChainIdx, wBB]; omega))).trans (hSepW2_t0 m hm)
  generalize semXIR (extractorInput c π L).toArray (readPBC 1) t0 = t1
    at a1 f1 x1 m1 z1 hDt1 hPLt1 hSepW2 ⊢
  obtain ⟨a2, f2, -, m2, -⟩ :=
    read_stepBC hπ hM hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 hPLt1 hSepW2 hIdx2 x1 hDt1
  generalize semXIR (extractorInput c π L).toArray (readPBC 2) t1 = t2
    at a2 f2 m2 ⊢
  have k1 : ∀ y, regs ≤ y → y < wBB 1 → rd t2.M y = rd t0.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wBB 2 → rd t2.M y = rd t1.M y := fun y hy hy' => f2 y hy (Or.inl hy')
  refine ⟨m2, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_, fun j hj => ?_⟩
  · have hy : ∀ k, i < k → k < 3 → wBB i + occB i * p + t < wBB k := by
      intro k hik hk
      have hpt : occB i * p + t < occB i * 2 ^ htB i := by
        calc occB i * p + t < occB i * p + occB i := by omega
          _ = occB i * (p + 1) := by ring
          _ ≤ occB i * 2 ^ htB i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simp only [wBB, occB, htB] at hpt ⊢ <;> omega
    have hr : regs ≤ wBB i + occB i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp only [wBB, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num)), hfm0, Option.getD_some]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num)), hfm1, Option.getD_some]; exact a1 p hp t htt
    · rw [hfm2, Option.getD_some]; exact a2 p hp t htt
  · have hn := chainOKB.2.1
    norm_num at hn
    have hy : ansB + 4 * p + m < wBB 0 := by simp only [ansB, wBB]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm
  · have hy : denseBase + j < wBB 0 := by
      simp only [denseBase, denseWordsB, wBB] at hj ⊢; omega
    have hr : regs ≤ denseBase + j := by unfold regs denseBase; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact hD₂ j hj

theorem req_smpBC {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {raw : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (XB.EvSrcB S raw L) XB.srcsB h)
    (hfill : ∀ e ∈ fillTabBC, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : Nat} (hr : (n, dst) ∈ reqsB) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := XB.ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  unfold reqOKB at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (XB.srcsB.getD n default) dst, mapFillEnt e ∈ fillTabBC := fun e he' =>
    List.mem_map.2 ⟨e, List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩, rfl⟩
  revert hev hok hmem
  cases XB.srcsB.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [mapFillEnt, cpV, if_true] at w0 w1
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

theorem req_rdBC {I : Array Word} {Mf M : Mem} {S : Scheme} {front raw : Proof} {L : Log} {h : List Ev}
    (hS : S.decE = Lvm.FS.eOfBytes) (hM : FrontMatches front raw)
    (hf : List.Forall₂ (XB.EvSrcB S raw L) XB.srcsB h)
    (hfill : ∀ e ∈ fillTabBC, rd M e.2.2 = cpV I Mf e)
    (hdense : ∀ j < denseWordsB, rd Mf (denseBase + j) = (packBytes front.data.toList).getD j 0)
    {n dst : Nat} (hr : (n, dst) ∈ reqsB) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := XB.ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  have hregA := List.all_eq_true.1 fillReqs_inRegion _ hr
  unfold reqOKB at hok
  simp only at hok hregA
  have hmem : ∀ e ∈ cpOf (XB.srcsB.getD n default) dst, mapFillEnt e ∈ fillTabBC := fun e he' =>
    List.mem_map.2 ⟨e, List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩, rfl⟩
  revert hev hok hregA hmem
  cases XB.srcsB.getD n default with
  | rd off w =>
    intro hev hok hregA hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((raw.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [mapFillEnt, cpV, Bool.false_eq_true, if_false, if_true] at w0 w1
    have h8a : 8 * (5 + off / 8 - 5) = off := by omega
    have h8b : 8 * (5 + off / 8 + 1 - 5) = off + 8 := by omega
    rw [h8a] at w0
    rw [h8b] at w1
    obtain ⟨⟨start, stop, dest⟩, hmemR, h1, h2, -, -, hmap, hm8, hfb⟩ := mapRawOff_spec_pos hregA (by decide)
    dsimp only at h1 h2 hmap
    have hmap8 : mapRawOff (off + 8) = mapRawOff off + 8 := by
      have hreg8 : inRegion8 (off + 8) 8 = true := by
        unfold inRegion8
        exact List.any_eq_true.mpr ⟨(start, stop, dest), hmemR, by simp [decide_eq_true_eq]; omega⟩
      obtain ⟨⟨s', e', d'⟩, hr', a1, a2, -, -, hmap', -, -⟩ := mapRawOff_spec_pos hreg8 (by decide)
      dsimp only at a1 a2 hmap'
      have hdisj : (s', e', d') = (start, stop, dest) := by
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmemR hr'
        rcases hmemR with hE | hE | hE | hE <;> cases hE <;>
        rcases hr' with hF | hF | hF | hF <;> cases hF <;> first | rfl | omega
      cases hdisj; omega
    rw [hmap8, show (mapRawOff off + 8) / 8 = mapRawOff off / 8 + 1 by omega] at w1
    have hj0 : mapRawOff off / 8 < denseWordsB := by unfold frontBytes logicalFrontB denseWordsB at *; omega
    have hj1 : mapRawOff off / 8 + 1 < denseWordsB := by unfold frontBytes logicalFrontB denseWordsB at *; omega
    rw [hdense _ hj0] at w0
    rw [hdense _ hj1] at w1
    have tw0 := front_word_eq_raw hM hregA (by decide) (k := 0) (by decide)
    have tw1 := front_word_eq_raw hM hregA (by decide) (k := 1) (by decide)
    simp only [Nat.add_zero] at tw0
    rw [tw0] at w0
    rw [tw1] at w1
    have hszR : raw.size = pzB := hM.2.1
    have k0 : Lvm.FS.kOfBytes ((raw.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (raw.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (raw.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    have hrl : raw.data.toList.length = 79688 := by
      rw [Array.length_toList, ByteArray.size_data]; exact hszR
    have hpl : (packBytes raw.data.toList).length = (79688 + 7) / 8 := by
      rw [packBytes_length, hrl]
    unfold pzB at hoz
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, wK_packBytes6 _ (by rw [hpl]; omega), wK_packBytes6 _ (by rw [hpl]; omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

/-! ## Compact DIET-Wire v2 header & key bridges -/

theorem hdrTail_eq_of_front {π front raw : Proof}
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) :
    π.extract 8 104 = raw.extract 24 120 := by
  have hreg : inRegion8 24 96 = true := by unfold inRegion8; decide
  have hex := extract_eq_of_front hM hreg (by decide)
  have hmap : mapRawOff 24 = 24 := by decide
  rw [hmap] at hex
  exact (expandedFront_hdrTail hexp).symm.trans hex

theorem hdrByte_shift {π front raw : Proof} (hπ : SizeBC π.size)
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) {k : Nat} (hk : k < 96) :
    π.data.getD (8 + k) 0 = raw.data.getD (24 + k) 0 := by
  have heq := hdrTail_eq_of_front hexp hM
  have hget := congrArg (fun b : ByteArray => b.data[k]?) heq
  have hpSz : 2000 ≤ π.data.size := le_trans (by decide) hπ.1
  have hrSz : raw.data.size = 79688 := hM.2.1
  have hkP : k < (π.extract 8 104).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  have hkR : k < (raw.extract 24 120).data.size := by
    rw [ByteArray.data_extract, Array.size_extract, hrSz]; omega
  rw [Array.getElem?_eq_getElem hkP, Array.getElem?_eq_getElem hkR] at hget
  have hval := Option.some.inj hget
  simp only [ByteArray.data_extract, Array.getElem_extract] at hval
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 8 + k < π.data.size),
    Array.getElem?_eq_getElem (by rw [hrSz]; omega : 24 + k < raw.data.size), Option.getD_some]
  exact hval

theorem hdrTapeBC {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8}
    (hπ : SizeBC π.size) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hx : x = raw.data.toList.take (V.hdrLen (toV P17))) :
    HdrTapeC (extractorInput c π L).toArray (hdrView P17B x) := by
  have hhl : V.hdrLen (toV P17) = 824 := rfl
  have hrSz : raw.data.size = 79688 := hM.2.1
  have hpSz : 2000 ≤ π.size := le_trans (by decide) hπ.1
  have hrawN : raw.extract 16 24 = putLE64 131072 := by
    have hreg : inRegion8 16 8 = true := by unfold inRegion8; decide
    have hex := extract_eq_of_front hM hreg (by decide)
    have hmap : mapRawOff 16 = 16 := by decide
    rw [hmap] at hex
    exact hex.symm.trans (expandedFront_hdrWord2 hexp)
  have hN : (hdrView P17B x).n.toNat = 131072 := by
    have hbyteN (k : Nat) (hk : k < 8) : x.getD (16 + k) 0 = (putLE64 131072).data.getD k 0 := by
      have hget := congrArg (fun b : ByteArray => b.data[k]?) hrawN
      have hkR : k < (raw.extract 16 24).data.size := by
        rw [ByteArray.data_extract, Array.size_extract, hrSz]; omega
      have hkC : k < (putLE64 131072).data.size := by simp [putLE64]; omega
      rw [Array.getElem?_eq_getElem hkR, Array.getElem?_eq_getElem hkC] at hget
      have hval := Option.some.inj hget
      simp only [ByteArray.data_extract, Array.getElem_extract] at hval
      rw [hx, hhl, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp only [show 16 + k < 824 by omega, ↓reduceIte,
          Array.getElem?_toList, Array.getElem?_eq_getElem (by rw [hrSz]; omega : 16 + k < raw.data.size),
          Option.getD_some, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkC]
      exact hval
    change (rdU64 x 16).toNat = 131072
    rw [toNat_rdU64']
    have hsum : (∑ i ∈ Finset.range 8, (x.getD (16 + i) 0).toNat * 256 ^ i) =
        ∑ i ∈ Finset.range 8, ((putLE64 131072).data.getD i 0).toNat * 256 ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi; rw [hbyteN i hi]
    rw [hsum]
    decide
  have hdig (o off : Nat) (ho : 8 * o = 8 + off) (hoff : off + 32 ≤ 96) {i : Nat} (hi : i < 4) :
      (extractorInput c π L).toArray.getD (5 + o + i) 0 =
        (packBytes (rdD x (24 + off)).toList).getD i 0 := by
    have hl : (rdD x (24 + off)).toList.length = 32 := by simp
    have hp : i < (packBytes (rdD x (24 + off)).toList).length := by rw [packBytes_length, hl]; omega
    rw [List.getD_eq_getElem _ _ hp, packBytes_getElem, show 5 + o + i = 5 + (o + i) by omega,
        tape_word (by omega)]
    refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [getD_rdD _ _ (by omega), hx, hhl, getD_take' _ (by omega)]
    have hsh := hdrByte_shift hπ hexp hM (k := off + (8 * i + k)) (by omega)
    rw [show 8 * (o + i) + k = 8 + (off + (8 * i + k)) by omega,
        show 24 + off + (8 * i + k) = 24 + (off + (8 * i + k)) by omega]
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList] at hsh ⊢
    rw [hsh]
  refine ⟨hN, fun i hi => ?_, ?_⟩
  · simpa [hdrView, Nat.add_assoc] using hdig 1 0 rfl (by decide) hi
  · have hl : (packBytes (hdrView P17B x).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    simpa [hdrView, Nat.add_assoc] using hdig 5 32 rfl (by decide) (by simpa using h1)

theorem hdrKey6C_eq_of_front {π front raw : Proof} (hπ : SizeBC π.size)
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) :
    hdrKey6C π = X.hdrKey6 raw := by
  unfold hdrKey6C X.hdrKey6
  rw [if_pos ((isSizeBC_iff _).mpr hπ)]
  apply Vector.ext
  intro i hi
  have hhl : hdrLen P17 = 824 := rfl
  have hrSz : raw.data.size = 79688 := hM.2.1
  have hsh := hdrByte_shift hπ hexp hM (k := 64 + i) (by omega)
  simp only [hdrView, rdD, Lvm.FS.dg, Vector.getElem_ofFn, hhl,
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take,
    show 88 + i < 824 by omega, ↓reduceIte, Array.getElem?_toList,
    Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]
  rw [show 72 + i = 8 + (64 + i) by omega, hsh, show 24 + (64 + i) = 88 + i by omega,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]

end Lvm6.CompactB
