-- Compact Step-16 `1-SP` (`T0-3L-S6D4-Mid`, `M_32 = 21`, `ht = [25, 24, 24]`) extractor building blocks:
-- `frontAllBCDyn`, `fillIRBC`, `nodeOutIRBC` (`Lvm6Inner4Out` Pure4 + Leaf4), `decBOfC`, `DecOkBC`,
-- `front_semBC`, `req_smpBC`, `req_rdBC`, `hdrTapeBC`, and `hdrKey6BC_eq_of_front`.
-- ZERO legacy 3L / P17 / Pure-Leaf_16 / SmallCaps imports!
import CompactBVerify
import ShortFrontBMachine
import DynamicPL
import BipartiteBridge
import Lvm6XBClose

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Bip (idxIR4T wf_idxIR4T idxIR4TDyn wf_idxIR4TDyn outs_idxIR4TDyn hasOut_idxIR4TDyn
  sizeIR_idxIR4TDyn_le cost_idxIR4TDyn idxIR4TDyn_eq_and_bounds
  projectedReadMIRMchgDyn projectedReadMIRMchgDyn_sem wf_projectedReadMIRMchgDyn
  noLoop_projectedReadMIRMchgDyn outs_projectedReadMIRMchgDyn hasOut_projectedReadMIRMchgDyn
  size_projectedReadMIRMchgDyn cost_projectedReadMIRMchgDyn
  lookSepDynSize lookSepDynCost walkMchgSize walkMchgCost readLeafMchgSize readLeafMchgCost qTag)
open Lvm6.BipBridge (rowsBMchg sepChainIdx sepIdxOf)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Inner4Ary (planPure4_t7 planLeaf4_t8)
open Lvm6.Inner4Ary.Link4 (reassemble4)
open Lvm6.Inner4Ary.Out
open scoped NNReal ENNReal

theorem log_le_input (c : Digest) (π : Proof) (L : Log) : 5 * L.length ≤ (extractorInput c π L).length := by
  have := length_logEntries L
  rw [tape_eq]
  simp only [List.length_append, logWords, List.length_cons]
  omega

private theorem eOfBytes_limb_c (b : List UInt8) (j : Fin 3) :
    (Lvm.FS.eOfBytes b).limb j = Lvm.FS.kOfBytes (b.drop (8 * j)) := by
  simp only [Lvm.FS.eOfBytes, LeanVM.Parameters.E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j

private theorem eOfBytes_limb0 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 0 = Lvm.FS.kOfBytes b := by
  simpa using eOfBytes_limb_c b 0

private theorem eOfBytes_limb1 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 1 = Lvm.FS.kOfBytes (b.drop 8) := by
  simpa using eOfBytes_limb_c b 1

private theorem kOfBytes_decLE_c (b : List UInt8) : Lvm.FS.kOfBytes b = decLE (b.take 8) := by
  have hlt : ofLE (b.take 8) < 2 ^ 64 := (RecursionFast.ofLE_lt _).trans_le (by
    rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by simp))
  unfold Lvm.FS.kOfBytes decLE
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toWord hlt, Lvm6.X.ofLE_take, ← Fin.sum_univ_eq_sum_range (fun i => (b.getD i 0).toNat * 256 ^ i)]
  simp only [BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
  rfl

private theorem wK_packBytes6_c (l : List UInt8) {j : ℕ} (hj : j < (packBytes l).length) :
    wK ((packBytes l).getD j 0) = Lvm.FS.kOfBytes (l.drop (8 * j)) := by
  rw [List.getD_eq_getElem _ _ hj, packBytes_getElem, kOfBytes_decLE_c]
  unfold decLE wK
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt : (∑ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i) < 2 ^ 64 := by
    have h1 : ∀ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i ≤ 255 * 256 ^ i := fun i _ =>
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (UInt8.toNat_lt _))
    exact (Finset.sum_le_sum h1).trans_lt (by decide)
  rw [toNat_toWord hlt, toNat_toWord (by
    rw [ofLE_take]; exact (Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (UInt8.toNat_lt _))).trans_lt (by decide)),
    ofLE_take]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_drop']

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

theorem sizeBC_iff (n : Nat) : isSizeBC n = true ↔ SizeBC n := by
  simp [isSizeBC, SizeBC]

theorem sizeBC_lt {n : Nat} (h : SizeBC n) : n + 7 < 2 ^ 64 := by
  have := h.2
  unfold pzBC shortFrontBytes payloadBytes at this
  omega

/-- Compact chain table entry: maps every message offset through `mapRawOff` into the virtual dense prefix. -/
def tabEntBC (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + mapRawOff (msgB p).1 / 8), 0, 0]

def tabBC : List Word := (List.range (nChB + 1)).flatMap tabEntBC

/-- Dynamic-`pL` compact chain scan (`= denseChain (posL |π|) nChB tabBC sd6`). -/
def chainBCDyn : XIR := denseChainDyn nChB tabBC sd6

/-- Dynamic-`pL` MCHG column reader at level `i`. -/
def readPBCDyn (i : Nat) : XIR :=
  projectedReadMIRMchgDyn i (ansB + 4 * sepChainIdx i) bXB pLSlot
    (denseBase + capFrontWord i) (wBB i) (2 ^ htB i) (htB i) 0 (occB i)

def readsIRBCDyn : XIR :=
  .seq (readPBCDyn 0) (.seq (readPBCDyn 1) (readPBCDyn 2))

def bodyIRBCDyn : XIR :=
  .seq resetDenseB (.seq chainBCDyn readsIRBCDyn)

/-- Single exact-size Dynamic-`pL` MCHG compact Shape-B front (zero bucket duplication!). -/
def frontAllBCDyn : XIR :=
  .seq dynPLIR (.seq (idxIR4TDyn bXB pLSlot) (.seq recoverPrefixB (.seq dynPLIR bodyIRBCDyn)))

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
    fillTabBC.length = 340 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fillTabBC, List.all_eq_true]
    intro e he
    rw [List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hok := List.all_eq_true.mp fill_okB.1 e₀ he₀
    cases hb : e₀.1 with
    | true => simpa [mapFillEnt, hb] using hok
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
  · rw [tabBC_getD hpN (by norm_num), tabEntBC, ite_eq_right (by omega)]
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
    rw [e0, e1, tabEntBC, ite_eq_right (by omega)]
    have hz : (XB.fsQB raw p d).size = 32 + (msgB p).2 := by
      rw [XB.fsQB, ite_eq_right (by omega), ByteArray.size_append, extract_size raw (by rw [hM.2.1]; omega), digestBytes_size]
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
    (by rw [XB.fsQB, ite_eq_left rfl]; rfl) s hInv hsz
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
      rdK (semXIR (extractorInput c π L).toArray (readPBCDyn i) s₂).M
        (wBB i + occB i * p + t) = (rowsBMchg i (L.take jSep) (XB.capB raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readPBCDyn i) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (readPBCDyn i) s₂).M
      (bXB + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s).M (bXB + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readPBCDyn i) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (readPBCDyn i) s₂).M.size = s.M.size := by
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
    unfold posL pzBC shortFrontBytes payloadBytes at *
    omega
  obtain ⟨r1, r2, r3, r4⟩ := projectedReadMIRMchgDyn_sem (tree := i) (sepAddr := ansB + 4 * sepChainIdx i)
    (bX := bXB) (pL := posL π.size) (pLAddr := pLSlot) hSepR hSep64 (by simp [regs, bXB])
    (by simp [bXB]) hpL60 (by decide) (by decide) c π L rfl hq ht
    s hInv hsz s₂ hInv₂ (by rw [hsz₂]; omega) hPL₂ hX₂ (z := 0) (occ := occB i) hi hH hSepW hIdx hcl
    (hcwB'.trans_lt hw62) ho hcR hcap hcwB' hpLwB n3 (by simpa using n4)
  exact ⟨fun p hp t htt => by simpa [readPBCDyn, rowsBMchg] using r1 p hp t (by omega),
    fun y hy hy' => by simpa [readPBCDyn] using r2 y hy (by simpa using hy'),
    fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

/-! ## Compact Step-16 `1-SP` node output (`nodeOutIRBC`: `h` at 6..9, `c'` at 10..13, `n = 2^17`, Pure4 + Leaf4) -/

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
    (_hn64 : n < 2 ^ 64) (hb : hW + 4 < 2 ^ 64) :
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
    · subst hj; rw [ite_eq_left rfl, rd_set_self h216]
    · rw [ite_eq_right hj, rd_set_ne (Ne.symm hj)]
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

/-- **DIET-Wire v2 Step-16 `1-SP` node witness output**: tag `1`, `c'` (tape words `10..13`),
`leafStmt h 131072` (`h` at `6..9`, constant `n = 2^17`),
unpack Copy 0 (`tBA → tB6`) + `child4OutIR pure4OutSpec tB6 sBInner4`,
unpack Copy 1 (`tBB → tB6`) + `child4OutIR leaf4OutSpec tB6 sBInner4`. -/
def nodeOutIRBC : XIR :=
  .seq (emit6IR (toWord 1))
  (.seq (tcp6IR 10 4)
  (.seq (leafStmtIRConst 6 (toWord 131072))
  (.seq (XB.unpackIR XB.tBA tB6)
  (.seq (child4OutIR pure4OutSpec tB6 XB.sBInner4)
  (.seq (XB.unpackIR XB.tBB tB6)
        (child4OutIR leaf4OutSpec tB6 XB.sBInner4))))))

def decBOfC (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRBC)

theorem wf_nodeOutIRBC : WF nodeOutIRBC :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIRConst _ _, XB.wf_unpackIR _ _,
    wf_child4OutIR plan4OutOk_pure4 tB6 XB.sBInner4, XB.wf_unpackIR _ _,
    wf_child4OutIR plan4OutOk_leaf4 tB6 XB.sBInner4⟩

theorem noLoopT_nodeOutIRBC : NoLoopT nodeOutIRBC :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIRConst _ _,
    XB.noLoopT_unpackIR _ _, noLoopT_child4OutIR _ _ _, XB.noLoopT_unpackIR _ _,
    noLoopT_child4OutIR _ _ _⟩

theorem cost_nodeOutIRBC (t : Nat) : cost nodeOutIRBC t ≤ 20000000 := by
  have hp := (pure4Out_caps tB6 XB.sBInner4 t).2.2
  have hl := (leaf4Out_caps tB6 XB.sBInner4 t).2.2
  have hu1 := XB.cost_unpackIR XB.tBA tB6 t
  have hu2 := XB.cost_unpackIR XB.tBB tB6 t
  have et : cost (tcp6IR 10 4) t ≤ 100 := by
    simp only [tcp6IR, tcp6Body, cost, blkSteps, List.length_cons, List.length_nil]
    decide
  have ea : cost (leafStmtIRConst 6 (toWord 131072)) t ≤ 1000000 := by
    refine (cost_leafStmtIRConst 6 (toWord 131072) t).trans ?_
    rw [cost_leafStmtIR]; decide
  have e1 : cost (emit6IR (toWord 1)) t ≤ 10 := by
    simp only [emit6IR, cost, blkSteps, List.length_cons, List.length_nil]; decide
  simp only [nodeOutIRBC, cost, hu1, hu2, XB.halfStrideB]
  omega

theorem outs_nodeOutIRBC (t : Nat) : outs nodeOutIRBC t ≤ 210000 := by
  have hp := (pure4Out_caps tB6 XB.sBInner4 t).2.1
  have hl := (leaf4Out_caps tB6 XB.sBInner4 t).2.1
  have ot : outs (tcp6IR 10 4) t = 4 := by
    simp only [tcp6IR, tcp6Body, outs]; decide
  have oh := outs_leafStmtIRConst 6 (toWord 131072) t
  simp only [nodeOutIRBC, outs, emit6IR, XB.outs_unpackIR, ot, oh, Nat.zero_add]
  omega

theorem sizeIR_nodeOutIRBC : sizeIR nodeOutIRBC ≤ 55000 := by
  have hp := (pure4Out_caps tB6 XB.sBInner4 0).1
  have hl := (leaf4Out_caps tB6 XB.sBInner4 0).1
  have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
  have h2 : sizeIR (tcp6IR 10 4) ≤ 100 := by decide
  have h3 : sizeIR (leafStmtIRConst 6 (toWord 131072)) ≤ 12000 := by
    refine (sizeIR_leafStmtIRConst 6 (toWord 131072)).trans ?_
    rw [sizeIR_leafStmtIR]; decide
  have hu1 := XB.sizeIR_unpackIR XB.tBA tB6
  have hu2 := XB.sizeIR_unpackIR XB.tBB tB6
  simp only [nodeOutIRBC, sizeIR, hu1, hu2]
  omega

set_option maxRecDepth 40000 in
theorem nodeOutIRBC_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : tB6 + XB.halfStrideB ≤ s.M.size) (c' h : Digest)
    (hc : (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (6 + i) 0 = (packBytes h.toList).getD i 0) :
    (semXIR I nodeOutIRBC s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h 131072)
      (let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (XB.unpackRd s.M XB.tBA)
       ⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (XB.unpackRd s.M XB.tBA) (15 * 2 ^ 11)⟩)
      (let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (XB.unpackRd s.M XB.tBB)
       ⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (XB.unpackRd s.M XB.tBB) (15 * 2 ^ 11)⟩)) := by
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
  have hsz3 : tB6 + XB.halfStrideB ≤ s3.M.size := by rw [z3, z2, z1]; exact hroom
  obtain ⟨u4a, u4b, i4, o4⟩ := XB.unpackIR_sem I s3 i3 (src := XB.tBA) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide) hsz3 (Or.inr (by decide))
  have z4 := size_sem I (XB.unpackIR XB.tBA tB6) s3
  generalize semXIR I (XB.unpackIR XB.tBA tB6) s3 = s4 at u4a u4b i4 o4 z4
  obtain ⟨e5, g5, i5⟩ := child4OutIR_sem I plan4OutOk_pure4 s4 i4 (tB := tB6) (sB := XB.sBInner4)
    (by decide) (by decide) (by decide) (by decide)
  have z5 := size_sem I (child4OutIR pure4OutSpec tB6 XB.sBInner4) s4
  generalize semXIR I (child4OutIR pure4OutSpec tB6 XB.sBInner4) s4 = s5 at e5 g5 i5 z5
  have hAeq :
      let tr4 := readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd s4.M (tB6 + u))
      (⟨reassemble4 planPure4_t7 tr4, tr4, sigOf (rd s4.M) XB.sBInner4⟩ : Signed) =
      let tr0 := readTrace6 (blkLens pure4OutSpec.trBlks) (XB.unpackRd s.M XB.tBA)
      ⟨reassemble4 planPure4_t7 tr0, tr0, sigOf (XB.unpackRd s.M XB.tBA) (15 * 2 ^ 11)⟩ := by
    have hrw : ∀ j < XB.halfStrideB, rd s4.M (tB6 + j) = XB.unpackRd s.M XB.tBA j := fun j hj => by
      rw [u4a j hj]; unfold XB.unpackRd
      rw [G3 _ (by simp only [regs, XB.tBA]; omega), G3 _ (by simp only [regs, XB.tBA]; omega)]
    have htrEq : readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd s4.M (tB6 + u)) =
        readTrace6 (blkLens pure4OutSpec.trBlks) (XB.unpackRd s.M XB.tBA) :=
      readTrace6_congr _ fun j hj => hrw j (by
        have hTot : 6 + lanesOf (blkLens pure4OutSpec.trBlks) = 19758 :=
          (plan4OutFacts_of_ok plan4OutOk_pure4).hTot
        simp only [XB.halfStrideB] at hj ⊢; omega)
    have hsigEq : sigOf (rd s4.M) XB.sBInner4 = sigOf (XB.unpackRd s.M XB.tBA) (15 * 2 ^ 11) :=
      sigOf_congr fun j hj => by
        rw [show XB.sBInner4 + j = tB6 + (15 * 2 ^ 11 + j) by simp only [XB.sBInner4, tB6]; omega]
        exact hrw _ (by simp only [XB.halfStrideB]; omega)
    dsimp only
    rw [htrEq, hsigEq]
  obtain ⟨u6a, -, i6, o6⟩ := XB.unpackIR_sem I s5 i5 (src := XB.tBB) (dst := tB6)
    (by decide) (by decide) (by decide) (by decide) (by rw [z5, z4]; exact hsz3) (Or.inr (by decide))
  have z6 := size_sem I (XB.unpackIR XB.tBB tB6) s5
  generalize semXIR I (XB.unpackIR XB.tBB tB6) s5 = s6 at u6a i6 o6 z6
  obtain ⟨e7, -, -⟩ := child4OutIR_sem I plan4OutOk_leaf4 s6 i6 (tB := tB6) (sB := XB.sBInner4)
    (by decide) (by decide) (by decide) (by decide)
  have hBeq :
      let tr6 := readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd s6.M (tB6 + u))
      (⟨reassemble4 planLeaf4_t8 tr6, tr6, sigOf (rd s6.M) XB.sBInner4⟩ : Signed) =
      let tr1 := readTrace6 (blkLens leaf4OutSpec.trBlks) (XB.unpackRd s.M XB.tBB)
      ⟨reassemble4 planLeaf4_t8 tr1, tr1, sigOf (XB.unpackRd s.M XB.tBB) (15 * 2 ^ 11)⟩ := by
    have G5B : ∀ k < 2 * XB.halfStrideB, rd s5.M (XB.tBB + k) = rd s.M (XB.tBB + k) := fun k hk => by
      rw [g5 _ (by simp only [regs, XB.tBB]; omega),
        u4b _ (by simp only [regs, XB.tBB]; omega) (Or.inl (by simp only [XB.tBB, tB6, XB.halfStrideB] at hk ⊢; omega)),
        G3 _ (by simp only [regs, XB.tBB]; omega)]
    have hrw : ∀ j < XB.halfStrideB, rd s6.M (tB6 + j) = XB.unpackRd s.M XB.tBB j := fun j hj => by
      rw [u6a j hj]; unfold XB.unpackRd
      rw [G5B (2 * j) (by simp only [XB.halfStrideB] at hj ⊢; omega),
          Nat.add_assoc, G5B (2 * j + 1) (by simp only [XB.halfStrideB] at hj ⊢; omega), ← Nat.add_assoc]
    have htrEq : readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd s6.M (tB6 + u)) =
        readTrace6 (blkLens leaf4OutSpec.trBlks) (XB.unpackRd s.M XB.tBB) :=
      readTrace6_congr _ fun j hj => hrw j (by
        have hTot : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 :=
          (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
        simp only [XB.halfStrideB] at hj ⊢; omega)
    have hsigEq : sigOf (rd s6.M) XB.sBInner4 = sigOf (XB.unpackRd s.M XB.tBB) (15 * 2 ^ 11) :=
      sigOf_congr fun j hj => by
        rw [show XB.sBInner4 + j = tB6 + (15 * 2 ^ 11 + j) by simp only [XB.sBInner4, tB6]; omega]
        exact hrw _ (by simp only [XB.halfStrideB]; omega)
    dsimp only
    rw [htrEq, hsigEq]
  rw [e7, o6, e5, o4, e3, e2, e1, hc, hAeq, hBeq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## Compact front static bounds & semantics (`frontAllBCDyn`) -/

structure DecOkBC (decB : XIR) : Prop where
  wf : WF decB
  bounds : ∀ c (π : Proof) (L : Log) (s : St), SizeBC π.size → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length decB s
  cost : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 36 - 1000 + 8000 * t
  outs : ∀ t, outs decB t ≤ outCap

theorem hasOut_bodyIRBCDyn : hasOut bodyIRBCDyn = false := by
  have h2 : hasOut readsIRBCDyn = false := by
    simp only [readsIRBCDyn, readPBCDyn, hasOut, hasOut_projectedReadMIRMchgDyn]
    rfl
  simp only [bodyIRBCDyn, hasOut, hasOut_resetDenseB,
    show hasOut chainBCDyn = false from hasOut_denseChainDyn .., h2]
  rfl

theorem hasOut_frontAllBCDyn : hasOut frontAllBCDyn = false := by
  simp only [frontAllBCDyn, hasOut, hasOut_dynPLIR, hasOut_idxIR4TDyn, hasOut_recoverPrefixB,
    hasOut_bodyIRBCDyn]
  rfl

theorem wf_chainBCDyn : WF chainBCDyn := wf_denseChainDyn nChB tabBC

theorem wf_readsIRBCDyn : WF readsIRBCDyn :=
  ⟨wf_projectedReadMIRMchgDyn .., wf_projectedReadMIRMchgDyn .., wf_projectedReadMIRMchgDyn ..⟩

theorem noLoopT_readsIRBCDyn : NoLoopT readsIRBCDyn :=
  ⟨noLoop_projectedReadMIRMchgDyn .., noLoop_projectedReadMIRMchgDyn .., noLoop_projectedReadMIRMchgDyn ..⟩

theorem wf_bodyIRBCDyn : WF bodyIRBCDyn :=
  ⟨wf_resetDenseB, wf_chainBCDyn, wf_readsIRBCDyn⟩

theorem wf_frontAllBCDyn : WF frontAllBCDyn :=
  ⟨wf_dynPLIR, wf_idxIR4TDyn bXB pLSlot, wf_recoverPrefixB, wf_dynPLIR, wf_bodyIRBCDyn⟩

theorem cost_readsIRBCDyn (t : Nat) : cost readsIRBCDyn t ≤ 41000000000000 := by
  simp only [readsIRBCDyn, readPBCDyn, cost]
  rw [cost_projectedReadMIRMchgDyn _ _ _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIRMchgDyn _ _ _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIRMchgDyn _ _ _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB])]
  have h0 : htB 0 = 25 := rfl
  have h1 : htB 1 = 24 := rfl
  have h2 : htB 2 = 24 := rfl
  rw [h0, h1, h2]
  have hs : lookSepDynCost ≤ 15000 := by decide
  have hw0 : walkMchgCost 0 25 25 ≤ 234000 := by decide
  have hw1 : walkMchgCost 1 24 24 ≤ 234000 := by decide
  have hw2 : walkMchgCost 2 24 24 ≤ 225000 := by decide
  have hl0 : readLeafMchgCost 0 ≤ 9100 := by decide
  have hl1 : readLeafMchgCost 1 ≤ 9100 := by decide
  have hl2 : readLeafMchgCost 2 ≤ 9100 := by decide
  simp only [occB]
  generalize lookSepDynCost = s at hs ⊢
  generalize walkMchgCost 0 25 25 = w0 at hw0 ⊢
  generalize walkMchgCost 1 24 24 = w1 at hw1 ⊢
  generalize walkMchgCost 2 24 24 = w2 at hw2 ⊢
  generalize readLeafMchgCost 0 = l0 at hl0 ⊢
  generalize readLeafMchgCost 1 = l1 at hl1 ⊢
  generalize readLeafMchgCost 2 = l2 at hl2 ⊢
  omega

theorem cost_bodyIRBCDyn_le (t : Nat) :
    cost bodyIRBCDyn t ≤ 41000000050000 + 240 * t := by
  have hr := cost_readsIRBCDyn t
  have hres := cost_resetDenseB t
  have hc : cost chainBCDyn t ≤ 200 + 9 * tabBC.length + 240 * t := cost_denseChainDyn_le ..
  rw [tabBC_length, chainOKB.2.1] at hc
  have e : cost bodyIRBCDyn t =
      cost resetDenseB t + (cost chainBCDyn t + cost readsIRBCDyn t + 1) + 1 := rfl
  rw [e, hres]
  generalize cost readsIRBCDyn t = cr at hr ⊢
  generalize cost chainBCDyn t = cch at hc ⊢
  omega

theorem cost_frontAllBCDyn_le (t : Nat) :
    cost frontAllBCDyn t ≤ 41000000300000 + t / 5 * 38000 + 240 * t := by
  have h1 := cost_idxIR4TDyn bXB pLSlot t
  have hrec := cost_recoverPrefixB t
  unfold denseWordsB at hrec
  have h2 := cost_bodyIRBCDyn_le t
  have e : cost frontAllBCDyn t =
      cost dynPLIR t + (cost (idxIR4TDyn bXB pLSlot) t +
        (cost recoverPrefixB t + (cost dynPLIR t + cost bodyIRBCDyn t + 1) + 1) + 1) + 1 := rfl
  rw [e, cost_dynPLIR]
  generalize cost (idxIR4TDyn bXB pLSlot) t = c1 at h1 ⊢
  generalize cost recoverPrefixB t = crec at hrec ⊢
  generalize cost bodyIRBCDyn t = c2 at h2 ⊢
  omega

theorem sizeIR_readsIRBCDyn : sizeIR readsIRBCDyn ≤ 37000 := by
  simp only [readsIRBCDyn, readPBCDyn, sizeIR_seq, size_projectedReadMIRMchgDyn]
  have h0 : htB 0 = 25 := rfl
  have h1 : htB 1 = 24 := rfl
  have h2 : htB 2 = 24 := rfl
  rw [h0, h1, h2]
  have hs : lookSepDynSize ≤ 450 := by decide
  have hw0 : walkMchgSize 0 25 25 ≤ 11250 := by decide
  have hw1 : walkMchgSize 1 24 24 ≤ 11250 := by decide
  have hw2 : walkMchgSize 2 24 24 ≤ 10800 := by decide
  have hl0 : readLeafMchgSize 0 ≤ 410 := by decide
  have hl1 : readLeafMchgSize 1 ≤ 410 := by decide
  have hl2 : readLeafMchgSize 2 ≤ 410 := by decide
  generalize lookSepDynSize = s at hs ⊢
  generalize walkMchgSize 0 25 25 = w0 at hw0 ⊢
  generalize walkMchgSize 1 24 24 = w1 at hw1 ⊢
  generalize walkMchgSize 2 24 24 = w2 at hw2 ⊢
  generalize readLeafMchgSize 0 = l0 at hl0 ⊢
  generalize readLeafMchgSize 1 = l1 at hl1 ⊢
  generalize readLeafMchgSize 2 = l2 at hl2 ⊢
  omega

theorem sizeIR_bodyIRBCDyn_le : sizeIR bodyIRBCDyn ≤ 51000 := by
  have hc : sizeIR chainBCDyn ≤ 580 + 10 * tabBC.length := size_denseChainDyn_le nChB tabBC
  rw [tabBC_length, chainOKB.2.1] at hc
  have hr := sizeIR_readsIRBCDyn
  have hre : sizeIR resetDenseB = 5 := sizeIR_resetDenseB
  rw [bodyIRBCDyn, sizeIR_seq, sizeIR_seq, hre]
  generalize sizeIR chainBCDyn = C at hc ⊢
  generalize sizeIR readsIRBCDyn = R at hr ⊢
  omega

theorem sizeIR_frontAllBCDyn : sizeIR frontAllBCDyn ≤ 95000 := by
  have h1 := sizeIR_idxIR4TDyn_le bXB pLSlot
  have h2 := sizeIR_recoverPrefixB
  have h3 := sizeIR_bodyIRBCDyn_le
  rw [frontAllBCDyn, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_dynPLIR]
  generalize sizeIR (idxIR4TDyn bXB pLSlot) = a at h1 ⊢
  generalize sizeIR recoverPrefixB = b at h2 ⊢
  generalize sizeIR bodyIRBCDyn = c at h3 ⊢
  omega

theorem outs_bodyIRBCDyn (t : Nat) : outs bodyIRBCDyn t = 0 := by
  have hch : outs chainBCDyn t = 0 := outs_denseChainDyn ..
  simp only [bodyIRBCDyn, readsIRBCDyn, readPBCDyn, outs, outs_resetDenseB, hch, outs_projectedReadMIRMchgDyn]

theorem outs_frontAllBCDyn (t : Nat) : outs frontAllBCDyn t = 0 := by
  simp only [frontAllBCDyn, outs, outs_dynPLIR, outs_idxIR4TDyn, outs_recoverPrefixB, outs_bodyIRBCDyn]

/-! ## Compact front + fill on `(c, π, L)` matching `raw` -/

private theorem dense_keepBC {i : Nat} {s t : St} {w : Nat → Word}
    (hf : ∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) → rd t.M y = rd s.M y)
    (hi : denseBase + denseWordsB ≤ wBB i) (hD : ∀ j < denseWordsB, rd s.M (denseBase + j) = w j) :
    ∀ j < denseWordsB, rd t.M (denseBase + j) = w j := fun j hj =>
  (hf _ (by unfold regs denseBase; omega) (Or.inl (by omega))).trans (hD j hj)

set_option maxRecDepth 40000 in
theorem front_semBC {c : Digest} {π front raw : Proof} {L : Log} (sC : St)
    (hMc : Inv sC.M) (hOc : sC.o = #[])
    (hzc : sC.M.size = XB.mem6B + mpwX * (extractorInput c π L).length)
    (hπ : isSizeBC π.size = true) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hSep : ∀ i < 3, ∃ aSep, fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i) = some aSep ∧
      L.findIdx? (fun e => decide (qTag e.1 = 3 ∧ e.2 = aSep)) = some (sepIdxOf L aSep) ∧
      sepIdxOf L aSep < L.length) :
    let st := semXIR (extractorInput c π L).toArray frontAllBCDyn sC
    Inv st.M ∧ st.o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK st.M (wBB i + occB i * p + t) =
        (rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
          (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd st.M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < denseWordsB,
      rd st.M (denseBase + j) = (packBytes front.data.toList).getD j 0) := by
  intro st
  have hSz : SizeBC π.size := (sizeBC_iff _).mp hπ
  have hπ64 : π.size + 7 < 2 ^ 64 := sizeBC_lt hSz
  have hpL60 : posL π.size ≤ 2 ^ 60 := by
    have := hSz.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hO : st.o = #[] := by
    rw [show st = semXIR (extractorInput c π L).toArray frontAllBCDyn sC from rfl,
      sem_o _ _ _ hasOut_frontAllBCDyn, hOc]
  suffices H : Inv st.M ∧
      (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
        rdK st.M (wBB i + occB i * p + t) =
          (rowsBMchg i (L.take (sepIdxOf L ((fmAns (XB.fsQB raw) zeroDL L (sepChainIdx i)).getD default)))
            (XB.capB raw i) p).getD t 0) ∧
      (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd st.M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
      (∀ j < denseWordsB,
        rd st.M (denseBase + j) = (packBytes front.data.toList).getD j 0) from
    ⟨H.1, hO, H.2.1, H.2.2.1, H.2.2.2⟩
  dsimp only [st]
  rw [frontAllBCDyn, bodyIRBCDyn, readsIRBCDyn]
  repeat rw [semXIR_seq]
  have hpLRoom : pLSlot < sC.M.size := by rw [hzc]; unfold pLSlot denseBase XB.mem6B; omega
  obtain ⟨hM₀, hz₀', -, hPL₀⟩ := dynPLIR_sem (extractorInput c π L).toArray sC hMc hpLRoom hπ64 h4
  have hz₀ : (semXIR (extractorInput c π L).toArray dynPLIR sC).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := hz₀'.trans hzc
  have hPL₀v : rd (semXIR (extractorInput c π L).toArray dynPLIR sC).M pLSlot = toWord (posL π.size) := by
    simpa using hPL₀ pLSlot (by decide)
  generalize semXIR (extractorInput c π L).toArray dynPLIR sC = s₀ at hM₀ hz₀ hPL₀v ⊢
  have hlog := log_le_input c π L
  have hsz : bXB + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [XB.mem6B, bXB, mpwX]; omega
  obtain ⟨hIdxEq, -⟩ := idxIR4TDyn_eq_and_bounds (bX := bXB) (pLAddr := pLSlot) (pL := posL π.size)
    (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
    c π L rfl hq ht s₀ hM₀ hsz hPL₀v
  rw [hIdxEq]
  let sIdx := semXIR (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s₀
  have hM₁ : Inv sIdx.M := inv_sem (extractorInput c π L).toArray (wf_idxIR4T bXB (posL π.size)) hM₀
  have hz₁ : sIdx.M.size = s₀.M.size := size_sem (extractorInput c π L).toArray (idxIR4T bXB (posL π.size)) s₀
  have hMRec : Inv (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M :=
    inv_sem (extractorInput c π L).toArray wf_recoverPrefixB hM₁
  have hzRec : (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M.size = s₀.M.size :=
    (size_sem ..).trans hz₁
  have hroom : denseBase + denseWordsB ≤ sIdx.M.size := by
    rw [hz₁, hz₀]; unfold denseBase denseWordsB XB.mem6B; omega
  have hrecData : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => recoveredPrefix_front c π front L sIdx
      (le_trans (by decide : shortFrontBytes + 16 ≤ logicalFrontB) hSz.1) hexp hM₁ hroom hj
  have hrecIdx : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray recoverPrefixB sIdx).M (bXB + a) =
      rd sIdx.M (bXB + a) := fun a _ =>
    recoverPrefixB_other _ sIdx hM₁ hroom (by unfold regs bXB; omega)
      (Or.inr (by unfold denseBase denseWordsB bXB; omega))
  generalize semXIR (extractorInput c π L).toArray recoverPrefixB sIdx = sRec
    at hMRec hzRec hrecData hrecIdx ⊢
  have hpLRoom2 : pLSlot < sRec.M.size := by rw [hzRec, hz₀]; unfold pLSlot denseBase XB.mem6B; omega
  obtain ⟨hMRec', hzRec', -, hPLRec'⟩ := dynPLIR_sem (extractorInput c π L).toArray sRec hMRec hpLRoom2 hπ64 h4
  have hzRec'0 : (semXIR (extractorInput c π L).toArray dynPLIR sRec).M.size = s₀.M.size := hzRec'.trans hzRec
  have hPLRec'v : rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M pLSlot = toWord (posL π.size) := by
    simpa using hPLRec' pLSlot (by decide)
  have hrecData' : ∀ j < denseWordsB, rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 :=
    fun j hj => by
      have hf := hPLRec' (denseBase + j) (by unfold regs denseBase; omega)
      rw [ite_eq_right (by unfold pLSlot denseBase; omega)] at hf
      exact hf.trans (hrecData j hj)
  have hrecIdx' : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray dynPLIR sRec).M (bXB + a) =
      rd sIdx.M (bXB + a) :=
    fun a ha => by
      have hf := hPLRec' (bXB + a) (by unfold regs bXB; omega)
      rw [ite_eq_right (by unfold pLSlot denseBase bXB; omega)] at hf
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
  obtain ⟨cA, cK⟩ := chainBC_sem c π front raw L hSz hM hq ht hS sRes hMRes hScr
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
  have hChN : nChB = 324 := chainOKB.2.1
  have hSepW0 : ∀ m < 4, rd s₂.M (ansB + 4 * sepChainIdx 0 + m) = (packBytes aSep0.toList).getD m 0 :=
    cA (sepChainIdx 0) (by rw [hChN]; decide) aSep0 hfm0
  have hSepW1_s2 : ∀ m < 4, rd s₂.M (ansB + 4 * sepChainIdx 1 + m) = (packBytes aSep1.toList).getD m 0 :=
    cA (sepChainIdx 1) (by rw [hChN]; decide) aSep1 hfm1
  have hSepW2_s2 : ∀ m < 4, rd s₂.M (ansB + 4 * sepChainIdx 2 + m) = (packBytes aSep2.toList).getD m 0 :=
    cA (sepChainIdx 2) (by rw [hChN]; decide) aSep2 hfm2
  obtain ⟨a0, f0, x0, m0, z0⟩ :=
    read_stepBC hSz hM hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hPL₂ hSepW0 hIdx0 hX₂ hD₂
  have hDt0 := dense_keepBC f0 (by decide) hD₂
  have hPLt0 : rd (semXIR (extractorInput c π L).toArray (readPBCDyn 0) s₂).M pLSlot = toWord (posL π.size) :=
    (f0 pLSlot (by decide) (Or.inl (by decide))).trans hPL₂
  have hSepW1 : ∀ m < 4, rd (semXIR (extractorInput c π L).toArray (readPBCDyn 0) s₂).M (ansB + 4 * sepChainIdx 1 + m) =
      (packBytes aSep1.toList).getD m 0 := fun m hm =>
    (f0 _ (by simp only [regs, ansB, sepChainIdx]; omega) (Or.inl (by simp only [ansB, sepChainIdx, wBB]; omega))).trans (hSepW1_s2 m hm)
  have hSepW2_t0 : ∀ m < 4, rd (semXIR (extractorInput c π L).toArray (readPBCDyn 0) s₂).M (ansB + 4 * sepChainIdx 2 + m) =
      (packBytes aSep2.toList).getD m 0 := fun m hm =>
    (f0 _ (by simp only [regs, ansB, sepChainIdx]; omega) (Or.inl (by simp only [ansB, sepChainIdx, wBB]; omega))).trans (hSepW2_s2 m hm)
  generalize semXIR (extractorInput c π L).toArray (readPBCDyn 0) s₂ = t0
    at a0 f0 x0 m0 z0 hDt0 hPLt0 hSepW1 hSepW2_t0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ :=
    read_stepBC hSz hM hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 hPLt0 hSepW1 hIdx1 x0 hDt0
  have hDt1 := dense_keepBC f1 (by decide) hDt0
  have hPLt1 : rd (semXIR (extractorInput c π L).toArray (readPBCDyn 1) t0).M pLSlot = toWord (posL π.size) :=
    (f1 pLSlot (by decide) (Or.inl (by decide))).trans hPLt0
  have hSepW2 : ∀ m < 4, rd (semXIR (extractorInput c π L).toArray (readPBCDyn 1) t0).M (ansB + 4 * sepChainIdx 2 + m) =
      (packBytes aSep2.toList).getD m 0 := fun m hm =>
    (f1 _ (by simp only [regs, ansB, sepChainIdx]; omega) (Or.inl (by simp only [ansB, sepChainIdx, wBB]; omega))).trans (hSepW2_t0 m hm)
  generalize semXIR (extractorInput c π L).toArray (readPBCDyn 1) t0 = t1
    at a1 f1 x1 m1 z1 hDt1 hPLt1 hSepW2 ⊢
  obtain ⟨a2, f2, -, m2, -⟩ :=
    read_stepBC hSz hM hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 hPLt1 hSepW2 hIdx2 x1 hDt1
  generalize semXIR (extractorInput c π L).toArray (readPBCDyn 2) t1 = t2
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
    have hy : ansB + 4 * p + m < wBB 0 := by simp only [ansB, wBB]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm
  · have hy : denseBase + j < wBB 0 := by
      simp only [denseBase, denseWordsB, wBB] at hj ⊢; omega
    have hr : regs ≤ denseBase + j := by unfold regs denseBase; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact hD₂ j hj

theorem req_smpBC {I : Array Word} {Mf M : Mem} {S : Scheme} {_c : Digest} {raw : Proof} {L : Log} {h : List Ev}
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
    simp only [mapFillEnt, cpV, ite_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6_c _ (by omega), wK_packBytes6_c _ (by omega)]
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
    simp only [mapFillEnt, cpV, Bool.false_eq_true, ite_false, ite_true] at w0 w1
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
      rw [kOfBytes_decLE_c, kOfBytes_decLE_c, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (raw.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE_c, kOfBytes_decLE_c]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    have hrl : raw.data.toList.length = 74728 := by
      rw [Array.length_toList, ByteArray.size_data]; exact hszR
    have hpl : (packBytes raw.data.toList).length = (74728 + 7) / 8 := by
      rw [packBytes_length, hrl]
    unfold pzB at hoz
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, wK_packBytes6_c _ (by rw [hpl]; omega), wK_packBytes6_c _ (by rw [hpl]; omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

/-! ## Compact DIET-Wire v2 header & key bridges (`hdrLen = 840 B`, `pzB = 74,728 B`) -/

/-- DIET-Wire v2 tape view of the header: `x.n = 131072`, `h` at tape words `6..9`, `c'` at tape words `10..13`. -/
def HdrTapeC (I : Array Word) (x : Hdr) : Prop :=
  x.n.toNat = 131072 ∧
    (∀ i < 4, I.getD (6 + i) 0 = (packBytes x.h.toList).getD i 0) ∧
    (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes x.c'.toList

/-- `vk` extracted from a CompactB DIET-Wire v2 proof (`bytes 72..104`). -/
def hdrKey6BC (π : Proof) : Digest :=
  Vector.ofFn fun i => π.data.getD (72 + i.val) 0

theorem hdrTail_eq_of_front {π front raw : Proof}
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) :
    π.extract 8 824 = raw.extract 24 840 := by
  have hreg : inRegion8 24 816 = true := by unfold inRegion8; decide
  have hex := extract_eq_of_front hM hreg (by decide)
  have hmap : mapRawOff 24 = 24 := by decide
  rw [hmap] at hex
  exact (expandedFront_hdrTail hexp).symm.trans hex

theorem hdrByte_shift {π front raw : Proof} (hπ : SizeBC π.size)
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) {k : Nat} (hk : k < 816) :
    π.data.getD (8 + k) 0 = raw.data.getD (24 + k) 0 := by
  have heq := hdrTail_eq_of_front hexp hM
  have hget := congrArg (fun b : ByteArray => b.data[k]?) heq
  have hpSz : 2000 ≤ π.data.size := le_trans (by decide) hπ.1
  have hrSz : raw.data.size = 74728 := hM.2.1
  have hkP : k < (π.extract 8 824).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  have hkR : k < (raw.extract 24 840).data.size := by
    rw [ByteArray.data_extract, Array.size_extract, hrSz]; omega
  rw [Array.getElem?_eq_getElem hkP, Array.getElem?_eq_getElem hkR] at hget
  have hval := Option.some.inj hget
  simp only [ByteArray.data_extract, Array.getElem_extract] at hval
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 8 + k < π.data.size),
    Array.getElem?_eq_getElem (by rw [hrSz]; omega : 24 + k < raw.data.size), Option.getD_some]
  exact hval

theorem hdrTapeBC {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8}
    (hπ : SizeBC π.size) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hx : x = raw.data.toList.take (V.hdrLen (toVB P17B))) :
    HdrTapeC (extractorInput c π L).toArray (hdrView P17B x) := by
  have hhl : V.hdrLen (toVB P17B) = 840 := rfl
  have hrSz : raw.data.size = 74728 := hM.2.1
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
      simp only [show 16 + k < 840 by omega, ↓reduceIte,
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
  have hdig (o off : Nat) (ho : 8 * o = 8 + off) (hoff : off + 32 ≤ 816) {i : Nat} (hi : i < 4) :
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

theorem hdrKey6BC_eq_of_front {π front raw : Proof} (hπ : isSizeBC π.size = true)
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) :
    hdrKey6BC π = (hdrView P17B (raw.data.toList.take 840)).vk := by
  unfold hdrKey6BC
  apply Vector.ext
  intro i hi
  have hrSz : raw.data.size = 74728 := hM.2.1
  have hsh := hdrByte_shift ((sizeBC_iff _).mp hπ) hexp hM (k := 64 + i) (by omega)
  simp only [hdrView, rdD, Lvm.FS.dg, Vector.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take,
    show 88 + i < 840 by omega, ↓reduceIte, Array.getElem?_toList,
    Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]
  rw [show 72 + i = 8 + (64 + i) by omega, hsh, show 24 + (64 + i) = 88 + i by omega,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]

end Lvm6.CompactB
