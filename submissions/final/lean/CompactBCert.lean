-- Compact Shape-B extractor (`frontIRBC`, `fillIRBC`, `descBcC`, `extXU3C`, `EXU3C`) and
-- full end-to-end `CertificateR XB.declared6B submissionCompact` for `VSBcompact` with `ShortFront`
-- and 228-bit `TruncatedDigest` Merkle multiproofs (3-level B1, `mem6B = 2^32`, `fuel_base = 2^48`).
import LeafRows
import CompactBVerify
import ShortFrontBMachine
import ProjectedReadMem
import Lvm6CertB
import Lvm6VBFin

set_option autoImplicit false

namespace Lvm6.CompactB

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
open Lvm6.VB (P₂ ok₂ SIB followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf K0_εB_eq)
open scoped NNReal ENNReal

/-! ## Offset mapping from raw `P17B` (`pzB`) to logical front (`frontBytes`) -/

/-- Map a raw `P17B` byte offset in one of the 5 non-opening regions to its logical offset in `front`. -/
def mapRawOff (off : Nat) : Nat :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | some (start, _, dest) => dest + (off - start)
  | none => off

/-- True when `[off, off + size)` lies inside a single non-opening region, with `off` and `size` 8-byte aligned. -/
def inRegion8 (off size : Nat) : Bool :=
  regions.any fun (start, stop, _) =>
    decide (start ≤ off ∧ off + size ≤ stop ∧ off % 8 = 0 ∧ size % 8 = 0)

/-- l50: the proof sizes the compact extractor handles: at least the logical front, at most `pzBC`.
Every admissible size (`sizesBC`) is one (`sizesBC_ok`). The tape word of the log count on such a
proof is `posL π.size`, so the front below takes that word `pL` as a parameter. -/
def SizeBC (n : Nat) : Prop := logicalFrontB ≤ n ∧ n ≤ pzBC

theorem sizesBC_ok : ∀ n ∈ sizesBC, SizeBC n ∧ n ≠ pz6 ∧ n ≠ pzG ∧ n ≠ 0 := by
  unfold SizeBC
  decide

theorem sizeBC_lt {n : Nat} (h : SizeBC n) : n < 2 ^ 64 := by
  have := h.2
  unfold pzBC shortFrontBytes payloadBytes at this
  omega

/-- Compact chain table entry: maps every message offset through `mapRawOff` into the virtual dense prefix. -/
def tabEntBC (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + mapRawOff (msgB p).1 / 8), 0, 0]

def tabBC : List Word := (List.range (nChB + 1)).flatMap tabEntBC

def chainBC (pL : Nat) : XIR := denseChain pL nChB tabBC sd6

def readPBC (pL i : Nat) : XIR :=
  projectedReadMIR bXB pL (denseBase + capFrontWord i) (wBB i) (2 ^ htB i) (htB i - XB.lvB i) 0
    (occB i)

def readsIRBC (pL : Nat) : XIR :=
  .seq (readPBC pL 0) (.seq (readPBC pL 1) (readPBC pL 2))

def bodyIRBC (pL : Nat) : XIR :=
  .seq resetDenseB (.seq (chainBC pL) (readsIRBC pL))

/-- l34 (from l50): dispatch on the proof length (tape word 4) over admissible sizes. -/
def selBC (f : Nat → XIR) : List Nat → XIR
  | [] => .blk []
  | pz :: rest => .seq (parseIR pz) (.ite rIsSz (f (posL pz)) (selBC f rest))

/-- l34: hoist `recoverPrefixB` once between `idxIR4` and `bodyIRBC` so 13 cuts fit well within `progCap`. -/
def beforePass : XIR :=
  .seq (selBC (idxIR4 bXB) sizesBC)
    (.seq recoverPrefixB
      (selBC bodyIRBC sizesBC))

/-- Expand short log rows once, after branching on the ten permitted proof sizes. -/
def frontAllBC : XIR := .seq beforePass Leaf.pass

def loadedRows (i : Nat) (L : Log) (cap : List Digest) (p : Nat) :=
  Multiproof.TruncatedMerkle.projectedRow (htB i) (lvB i) 0 (occB i) L cap p

/-- Map a `fillTabB` copy entry: memory copies (`true`) stay unchanged; proof-tape copies (`false`)
read from the restored logical front in RAM at `denseBase + mapRawOff / 8`. -/
def mapFillEnt (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true, denseBase + mapRawOff (8 * (e.2.1 - 5)) / 8, e.2.2)

def fillTabBC : List (Bool × Nat × Nat) := fillTabB.map mapFillEnt

def fillIRBC : XIR := cpsIR fillTabBC

def descBcC : XIR := .seq fillIRBC (descB FDep)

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

theorem fillTabBC_facts :
    fillTabBC.all (cpOK 33554432 67108864) = true ∧
    (fillTabBC.map fun e => e.2.2) = (fillTabB.map fun e => e.2.2) ∧
    fillTabBC.length = 602 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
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

/-- Clean region-mapping spec for any positive-size slice `[off, off + size)` in a single non-opening region. -/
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

/-! ## Compact front & fill semantics -/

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
    (hsz : chEnd ≤ s.M.size)
    (hdense : ∀ j < denseWordsB, rd s.M (denseBase + j) = (packBytes front.data.toList).getD j 0) :
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chainBC (posL π.size)) s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chainBC (posL π.size)) s).M y = rd s.M y) := by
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
  have heq : semXIR (extractorInput c π L).toArray (chainBC (posL π.size)) s =
      semXIR (extractorInput c v L).toArray (chainIR (posL π.size) nChB tabBC sd6) s :=
    denseChain_exact _ _ s (posL π.size) nChB tabBC hn htabLen hmodel hsz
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
    (hlabels : (L.map logicalAnswer).Nodup)
    (hπ : SizeBC π.size) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hInv : Inv s.M) (hsz : bXB + L.length + L.length ≤ s.M.size)
    {i : Nat} (hi : i < 3) (s₂ : St) (hInv₂ : Inv s₂.M) (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB (posL π.size)) s).M (bXB + a))
    (hD₂ : ∀ j < denseWordsB, rd s₂.M (denseBase + j) = (packBytes front.data.toList).getD j 0) :
    (∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) i) s₂).M
        (wBB i + occB i * p + t) = (loadedRows i L (XB.capB raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) i) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) i) s₂).M
      (bXB + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB (posL π.size)) s).M (bXB + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) i) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) i) s₂).M.size = s.M.size := by
  have hnum : inRegion8 (8 * (capWB i - 5)) (32 * 2 ^ XB.lvB i) = true ∧
      mapRawOff (8 * (capWB i - 5)) / 8 = capFrontWord i ∧
      5 ≤ capWB i ∧
      8 * (capWB i - 5) + 32 * 2 ^ XB.lvB i ≤ pzB ∧
      capFrontWord i + 4 * 2 ^ XB.lvB i ≤ denseWordsB ∧
      denseBase + capFrontWord i + 4 * 2 ^ XB.lvB i ≤ wBB i ∧
      wBB i < 2 ^ 62 ∧ regs ≤ wBB i ∧ wBB i + occB i * 2 ^ htB i ≤ bXB := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, by decide,
        by norm_num [capWB, XB.lvB, pzB],
        by norm_num [capFrontWord, XB.lvB, denseWordsB],
        by norm_num [denseBase, capFrontWord, XB.lvB, wBB],
        by norm_num [wBB],
        by norm_num [regs, wBB],
        by norm_num [wBB, occB, htB, bXB]⟩
  obtain ⟨hreg, hcfw, h5r, n1, hfwfit, hcwB, hw62, n3, n4⟩ := hnum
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
  have hcl : ∀ q < 2 ^ htB i, q / 2 ^ (htB i - XB.lvB i) < (XB.capB raw i).length := by
    rw [hlen]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      (intro q hq; norm_num [htB, XB.lvB] at hq ⊢; omega)
  have hcwB' : denseBase + capFrontWord i + 4 * (XB.capB raw i).length ≤ wBB i := hlen ▸ hcwB
  have hcR : regs ≤ denseBase + capFrontWord i := by unfold regs denseBase; omega
  have hn : 2 ^ htB i < 2 ^ 62 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [htB]
  have hD64 : htB i - XB.lvB i < 64 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [htB, XB.lvB]
  have ho : occB i < 2 ^ 60 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [occB]
  have hpL60 : posL π.size ≤ 2 ^ 60 := by
    have := hπ.2
    unfold posL
    unfold pzBC shortFrontBytes payloadBytes at this
    omega
  obtain ⟨r1, r2, r3, r4⟩ := projectedReadMIR_sem (bX := bXB) (pL := posL π.size) (by simp [regs, bXB])
    (by simp [bXB]) hpL60 c π L hlabels rfl
    hq ht s hInv hsz s₂ hInv₂ (by rw [hsz₂]; omega) hX₂ (z := 0) (occ := occB i) hcl
    (hcwB'.trans_lt hw62) hn hD64 ho hcR hcap hcwB' n3 (by simpa using n4)
  exact ⟨fun p hp t htt => by simpa [readPBC, loadedRows] using r1 p hp t (by omega),
    fun y hy hy' => by simpa [readPBC] using r2 y hy (by simpa using hy'),
    fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

/-! ## DIET-Wire v2 node output (`nodeOutIRBC`: `h` at tape 6..9, `c'` at tape 10..13, constant `n = 2^17`) -/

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

/-- **DIET-Wire v2 node witness output**: tag `1`, `c'` (tape words `10..13`), `leafStmt h 131072` (`h` at `6..9`,
constant `n = 2^17`), child A from `STREAM A`, child B from `STREAM B`. -/
def nodeOutIRBC : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 10 4) (.seq (leafStmtIRConst 6 (toWord 131072))
    (.seq (leftOutIR leftSegD XB.tBA XB.sBA) (leftOutIR leftSegD XB.tBB XB.sBB))))

def decBOfC (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRBC)

theorem wf_nodeOutIRBC : WF nodeOutIRBC :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIRConst _ _, wf_leftOutIR _ _ _ (by rw [depth_left]; omega),
    wf_leftOutIR _ _ _ (by rw [depth_left]; omega)⟩

theorem noLoopT_nodeOutIRBC : NoLoopT nodeOutIRBC :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIRConst _ _,
    noLoopT_leftOutIR _ _ _, noLoopT_leftOutIR _ _ _⟩

theorem cost_nodeOutIRBC (t : Nat) : cost nodeOutIRBC t ≤ 9262804 := by
  have hc := cost_leafStmtIRConst 6 (toWord 131072) t
  have h1 := XB.cost_nodeOutIRB t
  unfold XB.nodeOutIRB at h1
  unfold nodeOutIRBC
  simp only [cost, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)] at h1 ⊢
  rw [cost_leafStmtIR] at hc h1
  omega

theorem outs_nodeOutIRBC (t : Nat) : outs nodeOutIRBC t ≤ 220640 := by
  have h1 := outs_leftOutIR_le leftSegD XB.tBA XB.sBA t
  have h2 := outs_leftOutIR_le leftSegD XB.tBB XB.sBB t
  rw [segOuts_left] at h1 h2
  simp only [nodeOutIRBC, outs, emit6IR, tcp6IR, tcp6Body, outs_leafStmtIRConst,
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  omega

theorem sizeIR_nodeOutIRBC : sizeIR nodeOutIRBC ≤ 43020 := by
  have hs := sizeIR_leafStmtIRConst 6 (toWord 131072)
  have h1 := XB.sizeIR_nodeOutIRB
  unfold XB.nodeOutIRB at h1
  unfold nodeOutIRBC
  simp only [sizeIR, emit6IR, tcp6IR, tcp6Body, blkSteps, List.length_cons, List.length_nil] at h1 ⊢
  rw [sizeIR_leafStmtIR] at hs h1
  omega

set_option maxRecDepth 8000 in
theorem nodeOutIRBC_sem (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest)
    (hc : (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (6 + i) 0 = (packBytes h.toList).getD i 0) :
    (semXIR I nodeOutIRBC s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h 131072)
      (leftOf6 lensD leafLsD (rd s.M) XB.tBA XB.sBA) (leftOf6 lensD leafLsD (rd s.M) XB.tBB XB.sBB)) ∧
    (∀ x, regs ≤ x → rd (semXIR I nodeOutIRBC s).M x = rd s.M x) ∧ Inv (semXIR I nodeOutIRBC s).M := by
  have hX := okX_left
  have hD : depthSeg leftSegD ≤ 9 := by rw [depth_left]; omega
  have hlo := lensOK
  have hla : 6 + lanesOf lensD ≤ 2 ^ 18 := by rw [lanesD]; norm_num
  simp only [nodeOutIRBC, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 g1
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 10) (n := 4) (by norm_num)
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 10 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 10 4) s1 = s2 at e2 i2 g2
  obtain ⟨e3, g3⟩ := leafStmtIRConst_sem I s2 i2 h 131072 hh (by decide) (by decide)
  have i3 := inv_sem I (wf_leafStmtIRConst 6 (toWord 131072)) i2
  generalize semXIR I (leafStmtIRConst 6 (toWord 131072)) s2 = s3 at e3 i3 g3
  obtain ⟨e4, g4, i4⟩ := leftOutIR_sem I s3 i3 (lens := lensD) (leafLs := leafLsD) (tB := XB.tBA) (sB := XB.sBA) hX hD
    segOut_leftSegD hlo (by simp only [regs, XB.tBA]; omega) (by simp only [XB.tBA]; omega)
    (by simp only [regs, XB.sBA]; omega) (by simp only [XB.sBA]; norm_num)
  generalize semXIR I (leftOutIR leftSegD XB.tBA XB.sBA) s3 = s4 at e4 i4 g4
  obtain ⟨e5, g5, i5⟩ := leftOutIR_sem I s4 i4 (lens := lensD) (leafLs := leafLsD) (tB := XB.tBB) (sB := XB.sBB) hX hD
    segOut_leftSegD hlo (by simp only [regs, XB.tBB]; omega) (by simp only [XB.tBB]; omega)
    (by simp only [regs, XB.sBB]; omega) (by simp only [XB.sBB]; norm_num)
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx =>
    (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have G4 : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx => (g4 x hx).trans (G3 x hx)
  refine ⟨?_, fun x hx => (g5 x hx).trans (G4 x hx), i5⟩
  have hA : leftOf6 lensD leafLsD (rd s3.M) XB.tBA XB.sBA = leftOf6 lensD leafLsD (rd s.M) XB.tBA XB.sBA :=
    leftOf6_congr (fun u _ => G3 (XB.tBA + u) (by simp only [regs, XB.tBA]; omega))
      (fun j _ => G3 (XB.sBA + j) (by simp only [regs, XB.sBA]; omega))
  have hB : leftOf6 lensD leafLsD (rd s4.M) XB.tBB XB.sBB = leftOf6 lensD leafLsD (rd s.M) XB.tBB XB.sBB :=
    leftOf6_congr (fun u _ => G4 (XB.tBB + u) (by simp only [regs, XB.tBB]; omega))
      (fun j _ => G4 (XB.sBB + j) (by simp only [regs, XB.sBB]; omega))
  rw [e5, e4, e3, e2, e1, hc]
  simp only [hA, hB, witWords, List.append_assoc, List.cons_append, List.nil_append]

/-! ## Compact union extractor (`extIRU3C`, `extXU3C`, `EXU3C`) -/

/-- `vk` extracted from the wire proof (`bytes 72..104` on CompactB DIET-Wire v2, else standard `hdrKey6`). -/
def hdrKey6C (π : Proof) : Digest :=
  if π.size ∈ sizesBC then Vector.ofFn fun i => π.data.getD (72 + i.val) 0
  else hdrKey6 π

/-- l50: off the sizes `pz6` and `pzG`, a nonempty proof runs `decB`, whose front selects itself by the
proof length (`frontSelBC`); an empty proof outputs nothing. -/
def elseBC (decB : XIR) : XIR := .seq (parseIR 0) (.ite rIsSz (.blk []) decB)

def decUIR3C (DD decG decB : XIR) : XIR :=
  .ite rIsSz (dec6 DD) (.seq (parseIR pzG) (.ite rIsSz decG (elseBC decB)))

def extIRU3C (DD decG decB : XIR) : XIR := .seq (parseIR pz6) (.ite rIsK (decUIR3C DD decG decB) wIR)

def extXU3C (DD decG decB : XIR) : XProg := toProg XB.mem6B mpwX (extIRU3C DD decG decB)

def EXU3C (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) :
    Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden XB.mem6B mpwX (extIRU3C DD decG decB) c π L else search A (hdrKey6C π) c)
  else decode π

structure DecOkBC (decB : XIR) : Prop where
  wf : WF decB
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size ≤ 8 * outCap → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M → XB.mem6B ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length decB s
  cost : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 33 + 8000 * t
  outs : ∀ t, outs decB t ≤ outCap

theorem decOkG_nil : DecOkG (.blk []) where
  wf := by simp [WF]
  safe _ _ _ _ _ _ := .blk []
  cost _ := by simp [cost, blkSteps]; omega
  outs _ := by simp [outs, outCap]

def loadedSt (inp : List Word) : St :=
  semXIR inp.toArray beforePass (semXIR inp.toArray (parseIR 0) (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (XB.mem6B + mpwX * inp.length)))))

def frontStBC (inp : List Word) : St :=
  semXIR inp.toArray frontAllBC (semXIR inp.toArray (parseIR 0) (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (XB.mem6B + mpwX * inp.length)))))

def preOutBC (frontB descB : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (XB.mem6B + mpwX * inp.length))))))

def fillStBC (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRBC (frontStBC (extractorInput c π L))

theorem lo_parseIR (pz : Nat) : Lo (parseIR pz) := by
  simp +decide [parseIR, readAt, kindPs, Lo, Prim.dst, regs, rA, rLen, rB0, rK, rIsK, rIsSz]

theorem hasOut_idxIR4 (pL : Nat) : hasOut (idxIR4 bXB pL) = false := by
  simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4,
    stepIR, blockIR, cmpIR, cmpWord, aposIR, readAt, hasOut]
  rfl

theorem hasOut_bodyIRBC (pL : Nat) : hasOut (bodyIRBC pL) = false := by
  have h2 : hasOut (readsIRBC pL) = false := by
    simp only [readsIRBC, readPBC, hasOut, hasOut_projectedReadMIR]
    rfl
  simp only [bodyIRBC, hasOut, hasOut_resetDenseB,
    show hasOut (chainBC pL) = false from hasOut_denseChain .., h2]
  rfl

theorem hasOut_selBC (f : Nat → XIR) (hf : ∀ pL, hasOut (f pL) = false) :
    ∀ l : List Nat, hasOut (selBC f l) = false
  | [] => rfl
  | pz :: rest => by
    have hp : hasOut (parseIR pz) = false := rfl
    have e : hasOut (selBC f (pz :: rest)) =
        (hasOut (parseIR pz) || (hasOut (f (posL pz)) || hasOut (selBC f rest))) := rfl
    rw [e, hp, hf, hasOut_selBC f hf rest]
    rfl

theorem hasOut_beforePass : hasOut beforePass = false := by
  simp only [beforePass, hasOut, hasOut_selBC _ hasOut_idxIR4, hasOut_recoverPrefixB,
    hasOut_selBC _ hasOut_bodyIRBC]
  rfl

theorem wf_chainBC (pL : Nat) : WF (chainBC pL) := wf_denseChain pL nChB tabBC

theorem wf_readsIRBC (pL : Nat) : WF (readsIRBC pL) :=
  ⟨wf_projectedReadMIR .., wf_projectedReadMIR .., wf_projectedReadMIR ..⟩

theorem noLoopT_readsIRBC (pL : Nat) : NoLoopT (readsIRBC pL) :=
  ⟨noLoop_projectedReadMIR .., noLoop_projectedReadMIR .., noLoop_projectedReadMIR ..⟩

theorem wf_bodyIRBC (pL : Nat) : WF (bodyIRBC pL) :=
  ⟨wf_resetDenseB, wf_chainBC pL, wf_readsIRBC pL⟩

theorem wf_selBC (f : Nat → XIR) (hf : ∀ pL, WF (f pL)) : ∀ l : List Nat, WF (selBC f l)
  | [] => by simp [selBC, WF]
  | pz :: rest => ⟨wf_parseIR _, hf _, wf_selBC f hf rest⟩

theorem wf_frontAllBC : WF frontAllBC :=
  ⟨⟨wf_selBC _ (fun pL => wf_idxIR4 _ pL) _, wf_recoverPrefixB, wf_selBC _ wf_bodyIRBC _⟩, Leaf.wf⟩

theorem cost_readsIRBC (pL t : Nat) : cost (readsIRBC pL) t ≤ 5000000000000 := by
  simp only [readsIRBC, readPBC, cost]
  rw [cost_projectedReadMIR _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIR _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIR _ _ _ _ _ _ _ _ _ (by norm_num [htB]) (by norm_num) (by norm_num [occB])]
  norm_num [htB, XB.lvB, occB]

theorem descOkGBcC : XB.DescOkGB descBcC := by
  have hp : PartOk fillIRBC 12646 := by
    have hl := fillTabBC_facts.2.2
    unfold fillIRBC
    generalize fillTabBC = tab at hl ⊢
    have h := partOk_cpsIR tab
    rw [hl] at h
    norm_num at h
    exact h
  exact XB.descOkGB FDep hp (by norm_num)

theorem cost_selBC_le (f : Nat → XIR) (B : Nat) (t : Nat) (hf : ∀ pL, cost (f pL) t ≤ B) :
    ∀ l : List Nat, cost (selBC f l) t ≤ 21 * l.length + 1 + B
  | [] => by
    have e : cost (selBC f []) t = blkSteps 0 := rfl
    have e1 : blkSteps 0 = 1 := rfl
    rw [e, e1]
    omega
  | pz :: rest => by
    have h1 := hf (posL pz)
    have h2 := cost_selBC_le f B t hf rest
    have e : cost (selBC f (pz :: rest)) t =
        cost (parseIR pz) t + (max (cost (f (posL pz)) t) (cost (selBC f rest) t) + 1) + 1 := rfl
    rw [e, cost_parseIR, List.length_cons]
    generalize cost (f (posL pz)) t = a at h1 ⊢
    generalize cost (selBC f rest) t = b at h2 ⊢
    have hm : max a b ≤ 21 * rest.length + 1 + B :=
      Nat.max_le.mpr ⟨by omega, h2⟩
    generalize max a b = m at hm ⊢
    omega

theorem cost_bodyIRBC_le (pL t : Nat) :
    cost (bodyIRBC pL) t ≤ 5000000050000 + 240 * t := by
  have hr := cost_readsIRBC pL t
  have hres := cost_resetDenseB t
  have hc : cost (chainBC pL) t ≤ 128 + 9 * tabBC.length + 240 * t := cost_denseChain_le ..
  rw [tabBC_length, chainOKB.2.1] at hc
  have e : cost (bodyIRBC pL) t =
      cost resetDenseB t + (cost (chainBC pL) t + cost (readsIRBC pL) t + 1) + 1 := rfl
  rw [e, hres]
  generalize cost (readsIRBC pL) t = cr at hr ⊢
  generalize cost (chainBC pL) t = cch at hc ⊢
  omega

theorem cost_beforePass_le (t : Nat) :
    cost beforePass t ≤ 42 * sizesBC.length + 5000000250000 + t / 5 * 11871 + 240 * t := by
  have h1 := cost_selBC_le (idxIR4 bXB) (2592 + t / 5 * 11871) t
    (fun pL => by rw [cost_idxIR4]) sizesBC
  have hrec := cost_recoverPrefixB t
  unfold denseWordsB at hrec
  have h2 := cost_selBC_le bodyIRBC (5000000050000 + 240 * t) t
    (fun pL => cost_bodyIRBC_le pL t) sizesBC
  have e : cost beforePass t =
      cost (selBC (idxIR4 bXB) sizesBC) t +
      (cost recoverPrefixB t + cost (selBC bodyIRBC sizesBC) t + 1) + 1 := rfl
  rw [e]
  generalize cost (selBC (idxIR4 bXB) sizesBC) t = c1 at h1 ⊢
  generalize cost recoverPrefixB t = crec at hrec ⊢
  generalize cost (selBC bodyIRBC sizesBC) t = c2 at h2 ⊢
  omega

theorem cost_frontAllBC_le (t : Nat) :
    cost frontAllBC t ≤ 42 * sizesBC.length + 5110000250001 + t / 5 * 11871 + 240 * t := by
  have a := cost_beforePass_le t
  have b := Leaf.cost_bound t
  rw [frontAllBC, cost]
  omega

theorem outs_bodyIRBC (pL t : Nat) : outs (bodyIRBC pL) t = 0 := by
  have hch : outs (chainBC pL) t = 0 := outs_denseChain ..
  simp only [bodyIRBC, readsIRBC, readPBC, outs, outs_resetDenseB, hch, outs_projectedReadMIR]

theorem outs_selBC (f : Nat → XIR) (t : Nat) (hf : ∀ pL, outs (f pL) t = 0) :
    ∀ l : List Nat, outs (selBC f l) t = 0
  | [] => rfl
  | pz :: rest => by
    have hp : outs (parseIR pz) t = 0 := rfl
    have e : outs (selBC f (pz :: rest)) t =
        outs (parseIR pz) t + max (outs (f (posL pz)) t) (outs (selBC f rest) t) := rfl
    rw [e, hp, hf, outs_selBC f t hf rest]
    rfl

theorem outs_frontAllBC (t : Nat) : outs frontAllBC t = 0 := by
  have h1 := outs_selBC (idxIR4 bXB) t (fun pL => outs_idxIR4 bXB pL t) sizesBC
  have h2 := outs_selBC bodyIRBC t (fun pL => outs_bodyIRBC pL t) sizesBC
  simp only [frontAllBC, beforePass, outs, Leaf.noOut, h1, outs_recoverPrefixB, h2]

theorem bounds_selBC (f : Nat → XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (l : List Nat) (hl : ∀ n ∈ l, SizeBC n)
    (hf : ∀ pz, SizeBC pz → π.size = pz → ∀ s : St, Inv s.M → XB.mem6B ≤ s.M.size →
      BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length (f (posL pz)) s)
    (s : St) (hInv : Inv s.M) (hMem : XB.mem6B ≤ s.M.size) :
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length (selBC f l) s := by
  induction l generalizing s with
  | nil =>
    have e : selBC f [] = .blk [] := rfl
    rw [e]
    trivial
  | cons pz rest ih =>
    have hI1 := inv_sem (extractorInput c π L).toArray (wf_parseIR pz) hInv
    have hm1 : XB.mem6B ≤ (semXIR (extractorInput c π L).toArray (parseIR pz) s).M.size := by
      rw [size_sem]; exact hMem
    have hz := parse_regs pz (extractorInput c π L).toArray s hInv
    have e : selBC f (pz :: rest) =
        .seq (parseIR pz) (.ite rIsSz (f (posL pz)) (selBC f rest)) := rfl
    rw [e, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz _ _) (wf_parseIR _) _ hInv, ?_⟩
    rw [boundsOk_ite]
    generalize semXIR (extractorInput c π L).toArray (parseIR pz) s = s1 at hI1 hm1 hz ⊢
    by_cases h0 : rd s1.M rIsSz = 0
    · rw [if_pos h0]
      exact ih (fun n hn => hl n (List.mem_cons_of_mem _ hn)) _ hI1 hm1
    · rw [if_neg h0]
      have hpz : SizeBC pz := hl pz (by simp)
      have hpzlt := sizeBC_lt hpz
      have hsz : π.size = pz := by
        rw [hz, getD_toArray, tape_getD4] at h0
        by_contra hne
        exact h0 (if_neg fun he => hne (toWord_inj_lt hπ hpzlt he))
      exact hf pz hpz hsz _ hI1 hm1

/-- l34 (from l50): on a proof of an admissible size the selector runs that size's branch,
from a state that differs from the entry state in registers only. -/
theorem selBC_sem (f : Nat → XIR) (I : Array Word) {n : Nat} (h4 : I.getD 4 0 = toWord n) (hn : n < 2 ^ 64) :
    ∀ (l : List Nat), (∀ m ∈ l, m < 2 ^ 64) → n ∈ l → ∀ (s : St), Inv s.M →
      ∃ s' : St, Inv s'.M ∧ s'.M.size = s.M.size ∧
        (∀ y, regs ≤ y → rd s'.M y = rd s.M y) ∧
        semXIR I (selBC f l) s = semXIR I (f (posL n)) s'
  | [], _, hm, _, _ => by simp at hm
  | pz :: rest, hl, hm, s, hInv => by
    have hI1 := inv_sem I (wf_parseIR pz) hInv
    have hF1 : ∀ y, regs ≤ y → rd (semXIR I (parseIR pz) s).M y = rd s.M y :=
      hframe I (parseIR pz) s (lo_parseIR pz)
    have hz := parse_regs pz I s hInv
    rw [h4] at hz
    rw [selBC, semXIR_seq, semXIR_ite]
    by_cases he : n = pz
    · subst he
      refine ⟨semXIR I (parseIR n) s, hI1, size_sem .., hF1, ?_⟩
      rw [if_neg (by rw [hz, if_pos (show toWord n = BitVec.ofNat 64 n from rfl)]; decide)]
    · have hflag : rd (semXIR I (parseIR pz) s).M rIsSz = 0 := by
        rw [hz, if_neg fun h => he (toWord_inj_lt hn (hl pz (by simp)) h)]
      rw [if_pos hflag]
      have hm' : n ∈ rest := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h he
        · exact h
      obtain ⟨s', a, b, fr, e⟩ :=
        selBC_sem f I h4 hn rest (fun m hm => hl m (List.mem_cons_of_mem _ hm)) hm' _ hI1
      exact ⟨s', a, b.trans (size_sem ..), fun y hy => (fr y hy).trans (hF1 y hy), e⟩

set_option maxRecDepth 25000 in
theorem decOkBC_main : DecOkBC (decBOfC frontAllBC descBcC) where
  wf := ⟨wf_frontAllBC, descOkGBcC.wf, wf_nodeOutIRBC⟩
  bounds c π L s hπ hq ht hInv hMem := by
    have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by simp only [outCap]; norm_num)
    let I := (extractorInput c π L).toArray
    have hbIdx : BoundsOk I (extractorInput c π L).length (selBC (idxIR4 bXB) sizesBC) s :=
      bounds_selBC (idxIR4 bXB) c π L hπ64 sizesBC (fun n hn => (sizesBC_ok n hn).1)
        (fun pz hpz hsz s' hI' _ => by
          have hpzlt := sizeBC_lt hpz
          have hcnt : (I.getD (posL pz) 0).toNat ≤ (extractorInput c π L).length / 5 :=
            tape_count_le4 c π L (by rw [hsz]; rfl) ht
          exact boundsOk_of_safe (safe_idxIR4 _ _ (by unfold posL; omega) hcnt) (wf_idxIR4 ..) s' hI')
        s hInv hMem
    let s1 := semXIR I (selBC (idxIR4 bXB) sizesBC) s
    let s2 := semXIR I recoverPrefixB s1
    have v1 : Inv s1.M := inv_sem I (wf_selBC _ (fun pL => wf_idxIR4 _ pL) _) hInv
    have v2 : Inv s2.M := inv_sem I wf_recoverPrefixB v1
    have hMem2 : XB.mem6B ≤ s2.M.size := by simp only [s2, s1, size_sem]; exact hMem
    have hbBody : BoundsOk I (extractorInput c π L).length (selBC bodyIRBC sizesBC) s2 :=
      bounds_selBC bodyIRBC c π L hπ64 sizesBC (fun n hn => (sizesBC_ok n hn).1)
        (fun pz hpz hsz s' hI' hm' => by
          let s3 := semXIR I resetDenseB s'
          have v3 : Inv s3.M := inv_sem I wf_resetDenseB hI'
          have hsz3 : chEnd ≤ s3.M.size := by
            simp only [s3, size_sem]
            exact (show chEnd ≤ XB.mem6B by decide).trans hm'
          have henough : logicalFrontB ≤ π.size := by rw [hsz]; exact hpz.1
          have hmodel := virtualOf_model c π L s3 henough v3 (resetScratchB I s' hI')
          have hcb := bounds_denseChain c π L nChB tabBC henough hq ht s3 hmodel hsz3
          rw [hsz] at hcb
          rw [bodyIRBC]
          exact ⟨boundsOk_of_noLoopT' noLoop_resetDenseB _, hcb, boundsOk_of_noLoopT' (noLoopT_readsIRBC _) _⟩)
        s2 v2 hMem2
    rw [decBOfC, frontAllBC, beforePass]
    exact ⟨⟨⟨hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _, hbBody⟩, boundsOk_of_noLoopT' Leaf.noLoop _⟩,
      boundsOk_of_noLoopT' descOkGBcC.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    have hf := cost_frontAllBC_le t
    have hl : sizesBC.length = 10 := rfl
    rw [hl] at hf
    have hd := descOkGBcC.cost t
    have hout := cost_nodeOutIRBC t
    have e : cost (decBOfC frontAllBC descBcC) t =
        cost frontAllBC t + (cost descBcC t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 33 = 281466386776064 := by norm_num
    have h48b : (2 : Nat) ^ 48 - 2 ^ 44 = 263882790666240 := by norm_num
    rw [h48]
    rw [h48b] at hd
    generalize cost frontAllBC t = cf at hf ⊢
    generalize cost descBcC t = cd at hd ⊢
    generalize cost nodeOutIRBC t = co at hout ⊢
    omega
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBC t = 0 := outs_frontAllBC t
    simp only [decBOfC, outs, h0, descOkGBcC.outs, outCap]
    omega

theorem sizeIR_selBC_le (f : Nat → XIR) (B : Nat) (hf : ∀ pL, sizeIR (f pL) ≤ B) :
    ∀ l : List Nat, sizeIR (selBC f l) ≤ (B + 21) * l.length + 1
  | [] => by
    have e : sizeIR (selBC f []) = blkSteps 0 := rfl
    have e1 : blkSteps 0 = 1 := rfl
    rw [e, e1]
    omega
  | pz :: rest => by
    have h1 := hf (posL pz)
    have h2 := sizeIR_selBC_le f B hf rest
    have hp : sizeIR (parseIR pz) = 19 := by rw [sizeIR_parseIR]; rfl
    have e : sizeIR (selBC f (pz :: rest)) =
        sizeIR (parseIR pz) + (sizeIR (f (posL pz)) + sizeIR (selBC f rest) + 1) + 1 := rfl
    rw [e, hp, List.length_cons, Nat.mul_add, Nat.mul_one]
    generalize sizeIR (f (posL pz)) = a at h1 ⊢
    generalize sizeIR (selBC f rest) = b at h2 ⊢
    omega

theorem sizeIR_idxIR4_eq (pL : Nat) : sizeIR (idxIR4 bXB pL) = 294 := by
  simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
    stepIR, blockIR, cmpIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append]
  norm_num

theorem sizeIR_bodyIRBC_le (pL : Nat) : sizeIR (bodyIRBC pL) ≤ 35386 := by
  have hc : sizeIR (chainBC pL) ≤ 17992 := by
    have hn := chainOKB.2.1
    have h := size_denseChain_le pL nChB tabBC
    rw [tabBC_length] at h
    change sizeIR (denseChain pL nChB tabBC sd6) ≤ 17992
    omega
  have hr : sizeIR (readsIRBC pL) ≤ 17387 := by
    simp only [readsIRBC, readPBC, sizeIR, size_projectedReadMIR]
    norm_num [htB, XB.lvB]
  rw [bodyIRBC, sizeIR_seq, sizeIR_seq, sizeIR_resetDenseB]
  generalize sizeIR (readsIRBC pL) = rs at hr ⊢
  generalize sizeIR (chainBC pL) = c at hc ⊢
  omega

/-- l34: 13-cut hoisted front (`recoverPrefixB` once), fill, descent, and output. -/
theorem sizeIR_decBC : sizeIR (decBOfC frontAllBC descBcC) ≤ 768001 := by
  have h1 : sizeIR fillIRBC ≤ 7225 := by decide +kernel
  have h2 : sizeIR (descB FDep) ≤ 210769 := by decide +kernel
  have hdesc : sizeIR descBcC ≤ 217995 := by
    rw [descBcC, sizeIR_seq]
    generalize sizeIR fillIRBC = a at h1 ⊢
    generalize sizeIR (descB FDep) = b at h2 ⊢
    omega
  have hrec : sizeIR recoverPrefixB ≤ 29050 := by decide +kernel
  have hidx := sizeIR_selBC_le (idxIR4 bXB) 294 (fun pL => le_of_eq (sizeIR_idxIR4_eq pL)) sizesBC
  have hbody := sizeIR_selBC_le bodyIRBC 35386 sizeIR_bodyIRBC_le sizesBC
  have hl : sizesBC.length = 10 := rfl
  rw [hl] at hidx hbody
  have hout := sizeIR_nodeOutIRBC
  have hpass := Leaf.checked.2.2.2.2.1
  simp only [decBOfC, frontAllBC, beforePass, sizeIR_seq]
  generalize sizeIR Leaf.pass = passSize at hpass ⊢
  generalize sizeIR (selBC (idxIR4 bXB) sizesBC) = fi at hidx ⊢
  generalize sizeIR recoverPrefixB = fr at hrec ⊢
  generalize sizeIR (selBC bodyIRBC sizesBC) = fb at hbody ⊢
  generalize sizeIR descBcC = d at hdesc ⊢
  generalize sizeIR nodeOutIRBC = o at hout ⊢
  omega

/-- l50: the `P17` branch counted with its chain's exact message count (`sizeIR_dec6_le` allows 2,047). -/
theorem sizeIR_dec6_DD : sizeIR (dec6 DD) ≤ 262100 := by
  have hn : nCh6 P17 = 1026 := nCh6_P17
  have hc : sizeIR (chain6 P17) ≤ 42700 := by
    rw [chain6, sizeIR_chainIR, tab6_length]
    have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
    generalize nCh6 P17 = N at hn ⊢
    generalize sizeIR sd6 = D at hs ⊢
    omega
  have h2 : sizeIR DD = sizeIR fillIR + sizeIR (descX6 (LvD FDep) finX) + 1 := sizeIR_seq _ _
  have h2a := sizeIR_fillIR
  have h2b : sizeIR (descX6 (LvD FDep) finX) ≤ 184000 := by decide +kernel
  rw [dec6, frontIR6, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_readsIR6, sizeIR_outIR6,
    sizeIR_idxIR6]
  generalize sizeIR (chain6 P17) = C at hc ⊢
  generalize sizeIR DD = b at h2 ⊢
  generalize sizeIR fillIR = fl at h2 h2a
  generalize sizeIR (descX6 (LvD FDep) finX) = dx at h2 h2b
  omega

theorem wf_extIRU3C {DD decG decB : XIR} (h6 : WF (dec6 DD)) (hG : WF decG) (hB : WF decB) :
    WF (extIRU3C DD decG decB) :=
  ⟨wf_parseIR _, ⟨h6, wf_parseIR _, hG, wf_parseIR _, by simp [WF], hB⟩, wf_wIR⟩

theorem fuel_coversU3C {DD decG decB : XIR} (h6 : ∀ t, cost (dec6 DD) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (hG : ∀ t, cost decG t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t) (hB : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 33 + 8000 * t)
    (t : Nat) : XB.mem6B + mpwX * t + cost (extIRU3C DD decG decB) t + 8 ≤ XB.fuel6B t := by
  have a := h6 t; have b := hG t; have b' := hB t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  simp only [extIRU3C, decUIR3C, elseBC, cost, cost_parseIR, cost_wIR, List.length_nil, XB.mem6B, mpwX, XB.fuel6B] at *
  generalize blkSteps 0 = z at e
  (clear * - a b b' e; omega)

theorem sizeU3C_gen {DD decG decB : XIR} (h : sizeIR (dec6 DD) + sizeIR decG + sizeIR decB ≤ 2 ^ 20 - 512) :
    (extXU3C DD decG decB).body.size ≤ progCap := by
  rw [extXU3C, body_size_toProg]
  have e : sizeIR (extIRU3C DD decG decB) = 3 * sizeIR (parseIR 0) + sizeIR (dec6 DD) + sizeIR decG +
      sizeIR decB + sizeIR (.blk []) + sizeIR wIR + 7 := by
    simp only [extIRU3C, decUIR3C, elseBC, sizeIR_seq, sizeIR, sizeIR_parseIR pzG, sizeIR_parseIR pz6]
    omega
  have hw : sizeIR wIR + sizeIR (parseIR 0) + 3 + sizeIR (.blk []) = 53 := by
    have := sizeIR_extIRWith 0 (.blk [])
    simp only [extIRWith, sizeIR_seq, sizeIR] at this ⊢
    omega
  have hp : sizeIR (parseIR 0) ≤ 53 := by omega
  rw [e]
  simp only [progCap]
  omega

theorem sizeU3C :
    (extXU3C DD (.blk []) (decBOfC frontAllBC descBcC)).body.size ≤ progCap := by
  refine sizeU3C_gen ?_
  have h1 := sizeIR_dec6_DD
  have h3 : sizeIR (.blk []) = 1 := rfl
  have h5 := sizeIR_decBC
  generalize sizeIR (dec6 DD) = a at h1 ⊢
  generalize sizeIR (decBOfC frontAllBC descBcC) = decb at h5 ⊢
  omega

/-- l50: on a `P17`-size proof, or an empty one, the program outputs what the two-shape union does. -/
theorem o_extIRU3C (DD decG decB : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 5 0 &&& 0xFF = kindS →
      I.getD 4 0 = BitVec.ofNat 64 pz6 ∨ I.getD 4 0 = BitVec.ofNat 64 0) :
    (semXIR I (extIRU3C DD decG decB) s).o = (semXIR I (extIRU DD decG) s).o := by
  have hk5 := Lvm6.W.parse_isK pz6 I s hM
  have hz5 := parse_regs pz6 I s hM
  have h1 : Inv (semXIR I (parseIR pz6) s).M := inv_sem I (wf_parseIR _) hM
  rw [extIRU3C, extIRU, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
  generalize semXIR I (parseIR pz6) s = s1 at hk5 hz5 h1
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, decUIR3C, decUIR, semXIR_ite, semXIR_ite]
    have hK : I.getD 5 0 &&& 0xFF = kindS := by
      by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
    rcases h hK with h6 | h0
    · have hz : ¬ rd s1.M rIsSz = 0 := by rw [hz5, if_pos h6]; decide
      rw [if_neg hz, if_neg hz]
    · have hz : rd s1.M rIsSz = 0 := by rw [hz5, if_neg (by rw [h0]; decide)]
      rw [if_pos hz, if_pos hz, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
      have hzG := parse_regs pzG I s1 h1
      have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
      generalize semXIR I (parseIR pzG) s1 = s2 at hzG h2
      have hz2 : rd s2.M rIsSz = 0 := by rw [hzG, if_neg (by rw [h0]; decide)]
      have hz3 := parse_regs 0 I s2 h2
      rw [if_pos hz2, if_pos hz2, elseBC, semXIR_seq, semXIR_ite, if_neg (by rw [hz3, if_pos h0]; decide)]
      simp only [semXIR, runPrims_nil, parse_o]

theorem EXU3C_P17 (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) {c : Digest} {π : Proof} {L : Log}
    (hs : π.size = pz6) : EXU3C A DD decG decB c π L = XB.EX6DB A DD c π L := by
  unfold EXU3C XB.EX6DB
  by_cases hS : isS π = true
  · rw [if_pos hS, if_pos hS]
    by_cases hD : W.InDomW c π L
    · rw [if_pos hD, if_pos hD, Eden, Eden, den, den]
      have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
      have hInv := inv_initSt (Nat.le_trans hreg (Nat.le_add_right XB.mem6B (mpwX * (extractorInput c π L).length)))
      have h6 : (extractorInput c π L).toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by
        rw [getD_toArray, tape_getD4, hs]; rfl
      have hneG : (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pzG := by
        rw [getD_toArray, tape_getD4, hs]; decide
      rw [o_extIRU3C DD decG decB _ _ hInv (fun _ => Or.inl h6), o_extIRU DD decG _ _ hInv (fun _ => hneG)]
    · rw [if_neg hD, if_neg hD]
      unfold hdrKey6C
      rw [if_neg (by rw [hs]; decide)]
  · rw [if_neg hS, if_neg hS]

theorem wBranchU3C (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXU3C A DD decG decB c π L = decode π := by
  rw [EXU3C, if_neg (by simp [hW])]

theorem edenU3C_W (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden XB.mem6B mpwX (extIRU3C DD decG decB) c π L = decode π := by
  rw [← XB.eden6_W_memB DD c π L hπ hW, Eden, Eden, den, den]
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have hInv := inv_initSt (Nat.le_trans hreg (Nat.le_add_right XB.mem6B (mpwX * (extractorInput c π L).length)))
  have hnotS : ∀ pz : Nat, 0 < pz → pz < 2 ^ 64 →
      (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS →
      (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pz := fun pz hpz hpz64 hK he => by
    rw [getD_toArray, tape_getD4] at he
    have hsz := toWord_inj_lt hπ hpz64 he
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      omega
    have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
    have h2 := congrArg BitVec.toNat hK
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
    have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
    have hg : π.data.getD 0 0 = sByte := by rw [Array.getD_eq_getD_getElem?, h0]; exact hb
    simp [isS, hg] at hW
  have hS0 : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS →
      (extractorInput c π L).toArray.getD 4 0 = BitVec.ofNat 64 0 := fun hK => by
    rw [getD_toArray, tape_getD4]
    by_cases hpos : 0 < π.data.size
    · exfalso
      have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
      have h2 := congrArg BitVec.toNat hK
      rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
      have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
      have hg : π.data.getD 0 0 = sByte := by rw [Array.getD_eq_getD_getElem?, h0]; exact hb
      simp [isS, hg] at hW
    · have hz : π.size = 0 := by
        have : π.size = π.data.size := rfl
        omega
      rw [hz]; rfl
  rw [o_extIRU3C DD decG decB _ _ hInv (fun hK => Or.inr (hS0 hK)),
    o_extIRU DD decG _ _ hInv (hnotS pzG (by decide) (by decide))]

theorem haltsU3C {DD decG decB : XIR} (hD : DescOk6 DD) (hG : DecOkG decG) (hB : DecOkBC decB) (c : Digest)
    (π : Proof) (L : Log) (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extXU3C DD decG decB).run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRU3C (wf_dec6 hD) hG.wf hB.wf
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hmem0 : XB.mem6B ≤ (initSt (XB.mem6B + mpwX * inp.length)).M.size := by
    rw [initSt_M, size_runPrims, Array.size_replicate]; omega
  generalize hs0 : initSt (XB.mem6B + mpwX * inp.length) = s0 at h0 hmem0
  generalize hI : inp.toArray = I at h4
  have hsz : ∀ (pz : Nat) (s : St), Inv s.M → pz < 2 ^ 64 → rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0 →
      π.size = pz := by
    intro pz s hs hpz h
    rw [parse_regs pz I s hs, h4] at h
    by_contra hne
    refine h (if_neg fun he => hne (toWord_inj_lt (by (clear * - ha; omega)) hpz he))
  have h1 : Inv (semXIR I (parseIR pz6) s0).M := inv_sem I (wf_parseIR _) h0
  have hmem1 : XB.mem6B ≤ (semXIR I (parseIR pz6) s0).M.size := by rw [size_sem]; exact hmem0
  have hpo : (semXIR I (parseIR pz6) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  have hpi := hsz pz6 s0 h0 (by simp only [pz6]; norm_num)
  generalize hs1 : semXIR I (parseIR pz6) s0 = s1 at h1 hmem1 hpi hpo
  have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
  have hmem2 : XB.mem6B ≤ (semXIR I (parseIR pzG) s1).M.size := by rw [size_sem]; exact hmem1
  have hpG := hsz pzG s1 h1 (by simp only [pzG]; norm_num)
  have hpo2 : (semXIR I (parseIR pzG) s1).o = #[] := by rw [parse_o, hpo]
  generalize hs2 : semXIR I (parseIR pzG) s1 = s2 at h2 hmem2 hpG hpo2
  have h3 : Inv (semXIR I (parseIR 0) s2).M := inv_sem I (wf_parseIR _) h2
  have hmem3 : XB.mem6B ≤ (semXIR I (parseIR 0) s2).M.size := by rw [size_sem]; exact hmem2
  have hpo3 : (semXIR I (parseIR 0) s2).o = #[] := by rw [parse_o, hpo2]
  generalize hs3 : semXIR I (parseIR 0) s2 = s3 at h3 hmem3 hpo3
  have hB' : BoundsOk I inp.length (extIRU3C DD decG decB) s0 := by
    rw [extIRU3C, boundsOk_seq]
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
        · rw [if_pos hz2, elseBC, boundsOk_seq]
          refine ⟨boundsOk_of_safe (safe_parseIR 0 _ _) (wf_parseIR _) _ h2, ?_⟩
          rw [hs3, boundsOk_ite]
          by_cases hz3 : rd s3.M rIsSz = 0
          · rw [if_pos hz3, ← hI]
            exact hB.bounds c π L s3 hπ hq ht h3 hmem3
          · rw [if_neg hz3]; trivial
        · rw [if_neg hz2, ← hI]
          exact boundsOk_of_safe (hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1
  have hrun := run_toProg (P := extIRU3C DD decG decB) (input := inp) (f := XB.fuel6B inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB') (fuel_coversU3C (cost_dec6_le hD) hG.cost hB.cost _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I wIR s1 := by
      rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, if_pos hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hz2 : rd s2.M rIsSz = 0
      · by_cases hz3 : rd s3.M rIsSz = 0
        · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I decB s3 := by
            rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseBC, semXIR_seq, hs3, semXIR_ite, if_pos hz3]
          have := outs_le (I := I) inp.length decB _ hB.wf h3
            (hI ▸ hB.bounds c π L s3 hπ hq ht h3 hmem3)
          rw [hpo3, ← e] at this
          have h3' := hB.outs inp.length
          simp only [Array.size_empty, Nat.zero_add] at this
          rw [Array.length_toList]; exact this.trans h3'
        · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I (.blk []) s3 := by
            rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseBC, semXIR_seq, hs3, semXIR_ite, if_neg hz3]
          have hl : (semXIR I (extIRU3C DD decG decB) s0).o.toList.length = 0 := by
            rw [e]; simp [semXIR, hpo3]
          rw [hl]; exact Nat.zero_le _
      · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I decG s2 := by
          rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
            semXIR_ite, if_neg hz2]
        have := outs_le (I := I) inp.length decG _ hG.wf h2
          (boundsOk_of_safe (hI ▸ hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2)
        rw [hpo2, ← e] at this
        have h3' := hG.outs inp.length
        simp only [Array.size_empty, Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h3'
    · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I (dec6 DD) s1 := by
        rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_neg hz]
      have := outs_le (I := I) inp.length (dec6 DD) _ (wf_dec6 hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1)
      rw [hpo, ← e] at this
      have h3' := outs_dec6 hD inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3'

theorem computesU3C (A : Digest → Digest → Signed → Bool) :
    Computes (extXU3C DD (.blk []) (decBOfC frontAllBC descBcC))
      (EXU3C A DD (.blk []) (decBOfC frontAllBC descBcC)) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU3C X.descOk6_FDep decOkG_nil decOkBC_main c π L h1 h2 h3
  have hwf := wf_extIRU3C (wf_dec6 X.descOk6_FDep) decOkG_nil.wf decOkBC_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU3C, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU3C, if_neg hS, ← edenU3C_W _ _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

/-- DIET-Wire v2 tape view of the header: `x.n = 131072`, `h` at tape words `6..9`, `c'` at tape words `10..13`. -/
def HdrTapeC (I : Array Word) (x : Hdr) : Prop :=
  x.n.toNat = 131072 ∧
    (∀ i < 4, I.getD (6 + i) 0 = (packBytes x.h.toList).getD i 0) ∧
    (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes x.c'.toList

theorem extEqBC_tape (A : Digest → Digest → Signed → Bool) (DD decG : XIR) {frontB descB : XIR} (q : Stack)
    {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTapeC (extractorInput c π L).toArray x) (hS : isS π = true)
    (hlen : π.size ∈ sizesBC) (hD : W.InDomW c π L)
    (hI : Inv (preOutBC frontB descB (extractorInput c π L)).M)
    (hO : (preOutBC frontB descB (extractorInput c π L)).o = #[])
    (hH : HeapHoldsB (preOutBC frontB descB (extractorInput c π L)).M q) :
    EXU3C A DD decG (decBOfC frontB descB) c π L = some (witOfB x q) := by
  obtain ⟨hn, t6, t10⟩ := hT
  rw [EXU3C, if_pos hS, if_pos hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz6) h0
  have hzG := parse_regs pzG inp.toArray _ h1
  have h2 := inv_sem inp.toArray (wf_parseIR pzG) h1
  have hzB := parse_regs 0 inp.toArray _ h2
  have hok := sizesBC_ok _ hlen
  have hlt := sizeBC_lt hok.1
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    have := hok.2.2.2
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
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := fun he =>
    hok.2.1 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  have hZG : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pzG := fun he =>
    hok.2.2.1 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  have hZ0 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 0 := fun he =>
    hok.2.2.2 (toWord_inj_lt hlt (by decide) (hZ.symm.trans he))
  rw [if_pos hK5] at hk5
  rw [if_neg hZ6] at hz5
  rw [if_neg hZG] at hzG
  rw [if_neg hZ0] at hzB
  rw [extIRU3C, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR3C, semXIR_ite, if_pos hz5, semXIR_seq,
    semXIR_ite, if_pos hzG, elseBC, semXIR_seq, semXIR_ite, if_pos hzB, decBOfC, semXIR_seq,
    semXIR_seq]
  rw [show semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR 0)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (XB.mem6B + mpwX * inp.length))))))
      = preOutBC frontB descB inp from rfl]
  rw [(nodeOutIRBC_sem inp.toArray _ hI x.c' x.h t10 t6).1, hO, Array.toList_empty,
    List.nil_append, ← hn, XB.out_witOfB hH]
  exact XB.decodeWit_witOfB x q

/-! ## Compact front + fill + descent on `(c, π, L)` matching `raw` -/

/-- **A level's column reads keep the dense front**: it lies in `[denseBase, denseBase + denseWordsB)`,
below the level's rows at `wBB i`. -/
private theorem dense_keepBC {i : Nat} {s t : St} {w : Nat → Word}
    (hf : ∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) → rd t.M y = rd s.M y)
    (hi : denseBase + denseWordsB ≤ wBB i) (hD : ∀ j < denseWordsB, rd s.M (denseBase + j) = w j) :
    ∀ j < denseWordsB, rd t.M (denseBase + j) = w j := fun j hj =>
  (hf _ (by unfold regs denseBase; omega) (Or.inl (by omega))).trans (hD j hj)

theorem loaded_sem {c : Digest} {π front raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup)
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (loadedSt (extractorInput c π L)).M ∧ (loadedSt (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (loadedSt (extractorInput c π L)).M (wBB i + occB i * p + t) = (loadedRows i L (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (loadedSt (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < denseWordsB,
      rd (loadedSt (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (loadedSt (extractorInput c π L)).o = #[] := by
    rw [loadedSt, sem_o _ _ _ hasOut_beforePass, parse_o, parse_o,
      parse_o, initSt_o]
  suffices H : Inv (loadedSt (extractorInput c π L)).M ∧
      (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
        rdK (loadedSt (extractorInput c π L)).M (wBB i + occB i * p + t) = (loadedRows i L (XB.capB raw i) p).getD t 0) ∧
      (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd (loadedSt (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
      (∀ j < denseWordsB,
        rd (loadedSt (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) from
    ⟨H.1, hO, H.2.1, H.2.2.1, H.2.2.2⟩
  have hM₀a := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6) h0
  have hM₀b := inv_sem (extractorInput c π L).toArray (wf_parseIR pzG) hM₀a
  have hSz : SizeBC π.size := (sizesBC_ok _ hπ).1
  have hM₀c := inv_sem (extractorInput c π L).toArray (wf_parseIR 0) hM₀b
  have hz₀c : (semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
      (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
      (initSt (XB.mem6B + mpwX * (extractorInput c π L).length))))).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [loadedSt]
  generalize semXIR (extractorInput c π L).toArray (parseIR 0) (semXIR (extractorInput c π L).toArray
    (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
    (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)))) = sP at hM₀c hz₀c ⊢
  obtain ⟨s₀, hM₀, hzz, -, hEqIdx⟩ := selBC_sem (idxIR4 bXB) (extractorInput c π L).toArray
    (by rw [getD_toArray, tape_getD4]) (sizeBC_lt hSz) sizesBC
    (fun n hn => sizeBC_lt (sizesBC_ok n hn).1) hπ sP hM₀c
  have hz₀ : s₀.M.size = XB.mem6B + mpwX * (extractorInput c π L).length := hzz.trans hz₀c
  rw [beforePass, semXIR_seq, semXIR_seq, hEqIdx]
  have hlog := log_le_input c π L
  have hsz : bXB + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [XB.mem6B, bXB, mpwX]; omega
  let sIdx := semXIR (extractorInput c π L).toArray (idxIR4 bXB (posL π.size)) s₀
  have hM₁ : Inv sIdx.M := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bXB (posL π.size)) hM₀
  have hz₁ : sIdx.M.size = s₀.M.size := size_sem (extractorInput c π L).toArray (idxIR4 bXB (posL π.size)) s₀
  let sRec := semXIR (extractorInput c π L).toArray recoverPrefixB sIdx
  have hMRec : Inv sRec.M := inv_sem (extractorInput c π L).toArray wf_recoverPrefixB hM₁
  have hzRec : sRec.M.size = s₀.M.size := (size_sem ..).trans hz₁
  have hroom : denseBase + denseWordsB ≤ sIdx.M.size := by
    rw [hz₁, hz₀]; unfold denseBase denseWordsB XB.mem6B; omega
  have hrecData : ∀ j < denseWordsB, rd sRec.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => recoveredPrefix_front c π front L sIdx
      (le_trans (by decide : shortFrontBytes + 16 ≤ logicalFrontB) hSz.1) hexp hM₁ hroom hj
  have hrecIdx : ∀ a < L.length, rd sRec.M (bXB + a) = rd sIdx.M (bXB + a) := fun a _ =>
    recoverPrefixB_other _ sIdx hM₁ hroom (by unfold regs bXB; omega)
      (Or.inr (by unfold denseBase denseWordsB bXB; omega))
  obtain ⟨sRec', hMRec', hzRec', hFRec', hEqBody⟩ := selBC_sem bodyIRBC (extractorInput c π L).toArray
    (by rw [getD_toArray, tape_getD4]) (sizeBC_lt hSz) sizesBC
    (fun n hn => sizeBC_lt (sizesBC_ok n hn).1) hπ sRec hMRec
  have hzRec'0 : sRec'.M.size = s₀.M.size := hzRec'.trans hzRec
  have hrecData' : ∀ j < denseWordsB, rd sRec'.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => (hFRec' _ (by unfold regs denseBase; omega)).trans (hrecData j hj)
  have hrecIdx' : ∀ a < L.length, rd sRec'.M (bXB + a) = rd sIdx.M (bXB + a) :=
    fun a ha => (hFRec' _ (by unfold regs bXB; omega)).trans (hrecIdx a ha)
  change Inv (semXIR (extractorInput c π L).toArray (selBC bodyIRBC sizesBC) sRec).M ∧ _
  rw [hEqBody, bodyIRBC, readsIRBC]
  repeat rw [semXIR_seq]
  let sRes := semXIR (extractorInput c π L).toArray resetDenseB sRec'
  have hMRes : Inv sRes.M := inv_sem (extractorInput c π L).toArray wf_resetDenseB hMRec'
  have hzRes : sRes.M.size = s₀.M.size := (size_sem ..).trans hzRec'0
  have hScr : DenseScratchZero sRes := resetScratchB _ sRec' hMRec'
  have hresData : ∀ j < denseWordsB, rd sRes.M (denseBase + j) = (packBytes front.data.toList).getD j 0 :=
    fun j hj => (resetHeapB _ sRec' _ (by unfold regs denseBase; omega)).trans (hrecData' j hj)
  have hresIdx : ∀ a < L.length, rd sRes.M (bXB + a) = rd sIdx.M (bXB + a) := fun a ha =>
    (resetHeapB _ sRec' _ (by unfold regs bXB; omega)).trans (hrecIdx' a ha)
  obtain ⟨cA, cK⟩ := chainBC_sem c π front raw L hSz hM hq ht hS sRes hMRes hScr
    (by rw [hzRes, hz₀]; simp only [chEnd, XB.mem6B]; omega) hresData
  let s₂ := semXIR (extractorInput c π L).toArray (chainBC (posL π.size)) sRes
  have hM₂ : Inv s₂.M := inv_sem (extractorInput c π L).toArray (wf_chainBC _) hMRes
  have hz₂ : s₂.M.size = s₀.M.size := (size_sem ..).trans hzRes
  have hX₂ : ∀ a < L.length, rd s₂.M (bXB + a) = rd sIdx.M (bXB + a) := fun a ha =>
    (cK _ (by simp only [regs, bXB]; omega) (Or.inr (by simp only [chEnd, bXB]; omega))).trans (hresIdx a ha)
  have hD₂ : ∀ j < denseWordsB, rd s₂.M (denseBase + j) = (packBytes front.data.toList).getD j 0 := fun j hj =>
    (cK _ (by unfold regs denseBase; omega) (Or.inr (by unfold chEnd denseBase; omega))).trans (hresData j hj)
  change Inv (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 2)
      (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 1)
        (semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 0) s₂))).M ∧ _
  obtain ⟨a0, f0, x0, m0, z0⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂ hD₂
  have hDt0 := dense_keepBC f0 (by decide) hD₂
  generalize semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 0) s₂ = t0
    at a0 f0 x0 m0 z0 hDt0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0 hDt0
  have hDt1 := dense_keepBC f1 (by decide) hDt0
  generalize semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 1) t0 = t1
    at a1 f1 x1 m1 z1 hDt1 ⊢
  obtain ⟨a2, f2, -, m2, -⟩ :=
    read_stepBC hlabels hSz hM hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1 hDt1
  generalize semXIR (extractorInput c π L).toArray (readPBC (posL π.size) 2) t1 = t2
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
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · exact a2 p hp t htt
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


theorem row_packed (n t : Nat) (bs : List UInt8) (ht : t < n) :
    (xRowOf decLE n bs).getD t 0 = wK ((packBytes bs).getD t 0) := by
  rw [xRowOf, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
  exact (wK_crLeafW (some bs) t).symm

theorem word_inj {a b : Word} (h : wK a = wK b) : a = b := congrArg BF64.toBitVec h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1500000 in
theorem front_semBC {c : Digest} {π front raw : Proof} {L : Log}
    (hlabels : (L.map logicalAnswer).Nodup)
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStBC (extractorInput c π L)).M ∧ (frontStBC (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = (rowsBT i L (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (frontStBC (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) ∧
    (∀ j < denseWordsB,
      rd (frontStBC (extractorInput c π L)).M (denseBase + j) = (packBytes front.data.toList).getD j 0) := by

  obtain ⟨v, ho, rows, ans, dense⟩ := loaded_sem (c := c) hlabels hπ hexp hM hq ht hS
  let inp := extractorInput c π L
  let s := loadedSt inp
  let bs := fun p => (Multiproof.TruncatedMerkle.projectedRead 23 L (XB.capB raw 0) p).getD []
  have hsz : Leaf.base + 46 * Leaf.count ≤ s.M.size := by
    simp only [s, loadedSt, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B, Leaf.base, Leaf.count]
    omega
  have hrow : ∀ p < Leaf.count, ∀ j < 29, rd s.M (Leaf.base + 46*p+j) = (packBytes (bs p)).getD j 0 := by
    intro p hp j hj
    have h := rows 0 (by decide) p hp j (by change j < 46; omega)
    simp only [loadedRows, Multiproof.TruncatedMerkle.projectedRow, List.replicate_zero, List.nil_append,
      Nat.mod_eq_of_lt (show p < 2 ^ htB 0 from hp), row_packed _ _ _ (show j < occB 0 by change j < 46; omega)] at h
    apply word_inj
    simp only [rdK, htB, occB, wBB, XB.lvB, Nat.sub_zero] at h
    exact h
  obtain ⟨inv, -, -, -, rr, ff⟩ := Leaf.pass_sem inp.toArray s v bs hsz hrow
  change Inv (semXIR inp.toArray Leaf.pass s).M ∧ _
  have eq : frontStBC (extractorInput c π L) = semXIR inp.toArray Leaf.pass s := rfl
  rw [eq]
  refine ⟨inv, (sem_o _ _ _ Leaf.checked.2.2.1).trans ho, fun i hi p hp t htt => ?_,
    fun p hp a ha m hm => ?_, fun j hj => ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · change wK (rd _ (Leaf.base + 46*p+t)) =
        (xRowOf decLE 46 (wordsBytes (Leaf.recover (p % 2^23) (bs (p % 2^23))))).getD t 0
      rw [rr p hp t htt, Nat.mod_eq_of_lt (show p < 2^23 from hp), row_packed 46 t _ htt, packBytes_wordsBytes]
    · rw [rdK, ff _ (by simp [wBB]; omega) (Or.inr (by simp only [Leaf.base, Leaf.count, wBB]; omega))]
      simpa only [s, inp, rdK, rowsBT, loadedRows, Leaf.expand, occB, Multiproof.TruncatedMerkle.projectedRow, List.replicate_zero, List.nil_append, show ¬ 8 * 32 = 368 by decide, ite_false] using rows 1 (by decide) p hp t htt
    · rw [rdK, ff _ (by simp [wBB]; omega) (Or.inr (by simp only [Leaf.base, Leaf.count, wBB]; omega))]
      simpa only [s, inp, rdK, rowsBT, loadedRows, Leaf.expand, occB, Multiproof.TruncatedMerkle.projectedRow, List.replicate_zero, List.nil_append, show ¬ 8 * 64 = 368 by decide, ite_false] using rows 2 (by decide) p hp t htt
  · have hn := chainOKB.2.1
    rw [ff _ (by unfold ansB; omega) (Or.inl (by unfold ansB Leaf.base; omega))]
    exact ans p hp a ha m hm
  · rw [ff _ (by unfold denseBase; omega) (Or.inl (by unfold denseBase Leaf.base; unfold denseWordsB at hj; omega))]
    exact dense j hj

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
    have hrl : raw.data.toList.length = 98328 := by
      rw [Array.length_toList, ByteArray.size_data]; exact hszR
    have hpl : (packBytes raw.data.toList).length = (98328 + 7) / 8 := by
      rw [packBytes_length, hrl]
    unfold pzB at hoz
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, wK_packBytes6 _ (by rw [hpl]; omega), wK_packBytes6 _ (by rw [hpl]; omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

set_option maxRecDepth 100000 in
theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : ExT (schemeBU Φ vk P₂' ok₂') (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBC) (hexp : expandFront π = some front) (hM : FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ BadT L) (hp : Whir.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h)
    (hgw : Whir.GWB cl h) :
    Inv (preOutBC frontAllBC descBcC (extractorInput c π L)).M ∧
      (preOutBC frontAllBC descBcC (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBC descBcC (extractorInput c π L)).M (pick6 Whir.IDB h) := by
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
  have hSeg : FrontSegB (fillStBC c π L).M h :=
    XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (c := c) hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdBC rfl hM hfor f1 m5 hr he)
  have hN := XB.n0_eqB hfor h1
  rw [hN] at hs
  have hsz : 2 ^ 32 ≤ (fillStBC c π L).M.size := by
    simp only [fillStBC, frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hMach := XB.mach_ofB (extractorInput c π L).toArray FDep XGB.cellsOK (fillStBC c π L) f3 hsz _ _
    (frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := XB.chainDB _ (XB.LvB FDep) 100 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [XGB.lvRun_size]; exact hsz)
  rw [pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBC frontAllBC descBcC (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (descB FDep) (fillStBC c π L) := by
    simp only [preOutBC, descBcC, semXIR_seq, fillStBC, frontStBC]
  rw [hpre, descB, XGB.semXIR_descX6]
  exact ⟨y1, y2, y3⟩

/-! ## Compact knowledge certificate and final `CertificateR` -/

theorem ExT_map {S : Scheme} {isTrunc : S.Stmt → Bool} {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') (c : Digest) (π : Proof) (L : Log) :
    ExT S isTrunc ext c π L = (ExT S isTrunc (fun _ x h => (x, h)) c π L).map (fun p => ext c p.1 p.2) := by
  unfold ExT
  cases S.hdr π with
  | none => rfl
  | some xb =>
    obtain ⟨x, body⟩ := xb
    dsimp only
    split
    · cases L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rfl
        | some e₁ =>
          simp only [Option.bind_some]
          cases Lvm.FST.trunT (S.atS x) (isTrunc x) L (S.P x) e₁.2 [] [] body [] with
          | none => rfl
          | some r =>
            simp only [Option.bind_some]
            split <;> rfl
    · rfl

theorem extractB_compact (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV (VScU3 VSBcompact) vk) c (witOfB (hdrView P17B x) (pick6 Whir.IDB h)) := by
  obtain ⟨hp, q, hq, pB, hlen, hS, ⟨_hτ, hTG⟩, hA⟩ := hE
  obtain ⟨hcap, hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Whir.IDB h = q := Cert.pick6_eq (I := Whir.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB hcap VSBcompact vk c (hdrView P17B x) q hc hvk hb hx ⟨pB, hlen, hS, hTG, hA⟩

set_option maxRecDepth 4000 in
/-- Abstracted over `P` (like `Lvm6.VB.KBg`) so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSBcompact) vk)) :=
  kcertOfInv (S := schemeBU (ΦU hB) vk P (ok₂ vk)) (εI := εI6) (εL := 0)
    (Ext := fun x h ↦ Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
    SI zero_le_εI6 (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    ((add_zero εI6).trans_lt εI6_lt_one)
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Whir.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_compact hB vk ((ok_schemeBU (ΦU hB) vk P (ok₂ vk) c x).symm.trans hok)
      (And.left hE))

theorem ext_of_avail_compactGT (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (vk : Digest)
    (L : Log) (c : Digest) (raw : Proof) (x : List UInt8) (h : List Ev) (hb : isB raw = true)
    (hμ : μT isBH (K3 hB VSBcompact P (ok₂ vk) vk (KBcompactG P SI hF hB vk)) L < 1)
    (hacc : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c raw).runLog L = some true)
    (hE : ExT (schemeBU (ΦU hB) vk P (ok₂ vk)) (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h)) :
    Whir.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
      (∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h) ∧ Whir.GWB cl h := by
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
  change ¬ (if isBH x = true then (KBcompactG P SI hF hB vk).B x h else _) at hBd
  rw [hxb] at hr ha hBd
  simp only [↓reduceIte] at hr ha hBd
  have hD : (SI x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  obtain ⟨⟨hp, -⟩, hrg⟩ := (SI x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  exact ⟨hp, hrg⟩

theorem ext_of_avail3T (hB : V.staticOk6 V.base6 = true) (P : List UInt8 → VerifierProgram Bool)
    (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSBcompact) vk)))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false) (hf : V.isF π = false)
    (hμ : μT isBH (K3 hB VSBcompact P (ok₂ vk) vk KB) L < 1)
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
  change ¬ (if isBH x = true then KB.B x h else (K1 hB VSBcompact vk).B x h) at hBd
  rw [hxb] at hr ha hBd
  simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
  rw [K1_B] at hBd
  have hD : (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  exact (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).post
    (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

theorem extA3T (hB : V.staticOk6 V.base6 = true) (P : List UInt8 → VerifierProgram Bool)
    (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSBcompact) vk)))
    (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = XB.EX6DB (accV (VScU3 VSBcompact)) DD c π L)
    (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hb : isB π = false) (hf : V.isF π = false)
    (hμ : μT isBH (K3 hB VSBcompact P (ok₂ vk) vk KB) L < 1)
    (hacc3 : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c π).runLog L = some true) :
    (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSBcompact) vk) c w) ∨
      EX c π L = ExT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH (K3 hB VSBcompact P (ok₂ vk) vk KB).ext c π L := by
  have hacc : ((schemeU (ΦU hB) vk).V c π).runLog L = some true := by
    rwa [V3T_off (ΦU hB) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf] at hacc3
  have hlen : π.size = X.pz6 :=
    len6_whirAt (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) vk c π L hS (accA hB vk L c π hf hacc)
  rw [hEA c π L hlen]
  obtain ⟨w, hw, hR⟩ := final_lawT (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH (K3 hB VSBcompact P (ok₂ vk) vk KB) L c π hμ hacc3
  have hw' := hw
  rw [ExT_map (S := scheme3 (ΦU hB) vk P (ok₂ vk)) (isTrunc := isBH)] at hw'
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
    have hG := G6_of_ExtU hB hx (ext_of_avail3T hB P vk KB hb hf hμ hacc3 hp)
    have hFull : ¬ Lvm.FS.Bad L := fun hb' =>
      (muT_lt_one (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH hμ).1 (Or.inl hb')
    obtain ⟨hI, hO, hH⟩ := Cert.descendsD_memB (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) hpA hlen hD.2.1 hD.2.2
      hFull hG
    rw [Cert.ex6_some_memB (Whir.I6 P17) hS hlen hpA hI hO hH, K3_ext_off hB VSBcompact P (ok₂ vk) vk KB c x h hxb]
    show some (ExtSpec6 (Whir.I6 P17) c x h) = some (ExtSpec6 (Whir.I6U (shOf x)) c x h)
    rw [hx, Whir.I6U_key openKey_P17, X.I6_P]
  · left
    have hk : X.hdrKey6 π = vk := hdrKey6_of_ExU hp
    rw [XB.EX6DB_out _ _ hS hD, hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

theorem hdrTail_eq_of_front {π front raw : Proof}
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) :
    π.extract 8 808 = raw.extract 24 824 := by
  have hreg : inRegion8 24 800 = true := by unfold inRegion8; decide
  have hex := extract_eq_of_front hM hreg (by decide)
  have hmap : mapRawOff 24 = 24 := by decide
  rw [hmap] at hex
  exact (expandedFront_hdrTail hexp).symm.trans hex

theorem hdrByte_shift {π front raw : Proof} (hπ : SizeBC π.size)
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) {k : Nat} (hk : k < 800) :
    π.data.getD (8 + k) 0 = raw.data.getD (24 + k) 0 := by
  have heq := hdrTail_eq_of_front hexp hM
  have hget := congrArg (fun b : ByteArray => b.data[k]?) heq
  have hpSz : 2000 ≤ π.data.size := le_trans (by decide) hπ.1
  have hrSz : raw.data.size = 98328 := hM.2.1
  have hkP : k < (π.extract 8 808).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  have hkR : k < (raw.extract 24 824).data.size := by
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
  have hrSz : raw.data.size = 98328 := hM.2.1
  have hpSz : 2000 ≤ π.size := le_trans (by decide) hπ.1
  -- 1. `n = 131072` from `expandedFront_hdrWord2`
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
  have hdig (o off : Nat) (ho : 8 * o = 8 + off) (hoff : off + 32 ≤ 800) {i : Nat} (hi : i < 4) :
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

theorem hdrKey6C_eq_of_front {π front raw : Proof} (hπ : π.size ∈ sizesBC)
    (hexp : expandFront π = some front) (hM : FrontMatches front raw) :
    hdrKey6C π = X.hdrKey6 raw := by
  unfold hdrKey6C X.hdrKey6
  rw [if_pos hπ]
  apply Vector.ext
  intro i hi
  have hhl : hdrLen P17 = 824 := rfl
  have hrSz : raw.data.size = 98328 := hM.2.1
  have hsh := hdrByte_shift (sizesBC_ok _ hπ).1 hexp hM (k := 64 + i) (by omega)
  simp only [hdrView, rdD, Lvm.FS.dg, Vector.getElem_ofFn, hhl,
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take,
    show 88 + i < 824 by omega, ↓reduceIte, Array.getElem?_toList,
    Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]
  rw [show 72 + i = 8 + (64 + i) by omega, hsh, show 24 + (64 + i) = 88 + i by omega,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]

/-- **The compact Shape-B submission** (`P17` + compact 3-level B1 `P17B` with DIET-Wire v2 and pruned 228-bit truncated multiproofs). -/
def submissionCompact : Submission :=
  { XB.submissionOfB (VScU3 VSBcompact)
      (EXU3C (accV (VScU3 VSBcompact)) DD (.blk []) (decBOfC frontAllBC descBcC))
      (extXU3C DD (.blk []) (decBOfC frontAllBC descBcC)) with
    V := VTw.VwithS (VScU3 VSBcompact) }

theorem submissionCompact_eq :
    submissionCompact = XB.submissionOfB (VScU3 VSBcompact)
      (EXU3C (accV (VScU3 VSBcompact)) DD (.blk []) (decBOfC frontAllBC descBcC))
      (extXU3C DD (.blk []) (decBOfC frontAllBC descBcC)) := by
  simp only [submissionCompact, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

theorem hEA_U3C :
    ∀ c π L, π.size = X.pz6 →
      EXU3C (accV (VScU3 VSBcompact)) DD (.blk []) (decBOfC frontAllBC descBcC) c π L =
        XB.EX6DB (accV (VScU3 VSBcompact)) DD c π L :=
  fun _ _ _ hs => EXU3C_P17 _ _ _ _ hs

/-! ## Controls: the shape-B ledger with 228-bit labels -/

/-- The ledger `ledger_slack` bounds, exactly: `7·2^-131 + (badCount + (3·logCap + 1)·2^27)/2^256`
is `2^-128·(31/32 + 2^-12 + 2^-32 + 2^-101)`, about `0.969·2^-128`. -/
theorem ledger_exact :
    (7 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 131 +
        ((Lvm.FS.badCount + (3 * logCap + 1) * 2^27 : Nat) : ℝ≥0) / 2^256 =
      (2 : ℝ≥0)⁻¹ ^ 128 * (31 / 32 + (2 : ℝ≥0)⁻¹ ^ 12 + (2 : ℝ≥0)⁻¹ ^ 32 + (2 : ℝ≥0)⁻¹ ^ 101) := by
  rw [← NNReal.coe_inj]
  push_cast
  norm_num [Lvm.FS.badCount, logCap]

/-- Negative control: keeping the extractor's luck `εL6 = 2^-132` would break the cap. -/
theorem ledger_with_εL6_fails :
    ¬ (7 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 131 + (2 : ℝ≥0)⁻¹ ^ 132 +
      ((Lvm.FS.badCount + (3 * logCap + 1) * 2^27 : Nat) : ℝ≥0) / 2^256 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [not_le, ← NNReal.coe_lt_coe]
  push_cast
  norm_num [Lvm.FS.badCount, logCap]

/-- Negative control: 227-bit labels (a `2^29` fiber, so an amortised `(3·logCap + 1)·2^28`) would
break the cap. -/
theorem ledger_227_fails :
    ¬ (7 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 131 +
      ((Lvm.FS.badCount + (3 * logCap + 1) * 2^28 : Nat) : ℝ≥0) / 2^256 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [not_le, ← NNReal.coe_lt_coe]
  push_cast
  norm_num [Lvm.FS.badCount, logCap]

set_option maxRecDepth 4000 in
/-- **End-to-end `CertificateR` for `submissionCompact`** (abstracted over `P` so Lean never unfolds `progB`). -/
theorem certifiedCompactG (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
        ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : Lvm6.VB.QLenAll P)
    (hRepT : ∀ (hB : V.staticOk6 V.base6 = true) vk L c π,
      (VSBcompact vk c π).runLog L = some true →
      π.size ∈ sizesBC ∧
        ∃ front raw : Proof,
          expandFront π = some front ∧
          isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
          FrontMatches front raw ∧
          (VT (schemeBU (ΦU hB) vk P (ok₂ vk)) (fun _ => true) c raw).runLog L = some true) :
    CertificateR XB.declared6B submissionCompact := by
  rw [submissionCompact_eq]
  set EX := EXU3C (accV (VScU3 VSBcompact)) DD (.blk []) (decBOfC frontAllBC descBcC)
  set extX := extXU3C DD (.blk []) (decBOfC frontAllBC descBcC)
  have hq : ∀ H vk c π, isS π = true → ((VScU3 VSBcompact vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 VSBcompact queries_VSBcompact H vk c π
  have hc : Computes extX EX XB.fuel6B := computesU3C (accV (VScU3 VSBcompact))
  have hsz : extX.body.size ≤ progCap := sizeU3C
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU3C _ _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · by_cases hg : V.guard6 = true
    · set KBc := KBcompactG P (hSIB hg) hF hg vk
      set K := K3 hg VSBcompact P (ok₂ vk) vk KBc
      have hε : εFST K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
        have he1 : K.ε = 0 := by
          show max (K1 hg VSBcompact vk).ε KBc.ε = 0
          have e1 : (K1 hg VSBcompact vk).ε = 0 := rfl
          have e2 : KBc.ε = 0 := rfl
          rw [e1, e2, max_self]
        have he2 : K.εB = 7 * (2 : ℝ≥0)⁻¹ ^ 131 := by
          show max (K1 hg VSBcompact vk).εB KBc.εB = _
          have e1 : (K1 hg VSBcompact vk).εB = εI6 + 0 := rfl
          have e2 : KBc.εB = εI6 + 0 := rfl
          rw [e1, e2, max_self, add_zero]
        unfold εFST
        rw [he1, zero_add, he2]
        exact ledger_slack
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      change KS (Rel ((submissionOf (VScU3 VSBcompact) EX extX).acc vk))
        ((submissionOf (VScU3 VSBcompact) EX extX).V vk) (submissionOf (VScU3 VSBcompact) EX extX).E
        (submissionOf (VScU3 VSBcompact) EX extX).ε (submissionOf (VScU3 VSBcompact) EX extX).qV
      rw [submissionOf_acc, submissionOf_ε]
      have k := (KState.congr (kstate_of_kcertT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K) (V' := Vwith (VScU3 VSBcompact) vk) (E' := EX) (by
        intro L c π hl hμ hacc
        have hμ' : μT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L < 1 :=
          (muT_le_adjusted (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L).trans_lt hμ
        cases hS : isS π
        · left
          obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 VSBcompact) vk c π hS hacc
          exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
        · rw [V_S (VScU3 VSBcompact) vk c π hS] at hacc
          cases hb : isB π
          · rw [VScU3_not_isB VSBcompact vk c π hb] at hacc
            cases hf : V.isF π
            · have hv : (VT (scheme3 (ΦU hg) vk P (ok₂ vk)) isBH c π).runLog L = some true := by
                rw [V3T_off (ΦU hg) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf]
                exact refA hg vk L c π hS hf (by rw [VScU_not_isF vk c π hf]; exact hacc)
              rcases extA3T hg P vk KBc EX hEA_U3C L c π hS hb hf hμ' hv with hw | he
              · exact .inl hw
              · exact .inr ⟨hv, he⟩
            · rw [VSc6_isF vk c π hf] at hacc
              cases L <;> simp [OProg.runLog] at hacc
          · left
            rw [VScU3_isB VSBcompact vk c π hb] at hacc
            obtain ⟨hπsz, front, raw, hexp, hSraw, hBraw, hrawSz, hFM, haccBU⟩ := hRepT hg vk L c π hacc
            have hacc3 : (VT (scheme3 (ΦU hg) vk P (ok₂ vk)) isBH c raw).runLog L = some true := by
              rwa [V3T_on (ΦU hg) vk P (ok₂ vk) hFC c raw hBraw]
            obtain ⟨w, hw, hR⟩ := final_lawT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L c raw hμ' hacc3
            have hw' := hw
            rw [ExT_map (S := scheme3 (ΦU hg) vk P (ok₂ vk)) (isTrunc := isBH)] at hw'
            obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
            have hp : ExT (schemeBU (ΦU hg) vk P (ok₂ vk)) (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h) :=
              (Ex3T_on (ΦU hg) vk P (ok₂ vk) hFC (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans hp3
            have hxb : isBH x = true := by
              rw [(ExT_hdrB hp).1, isBH_take raw _ (by simp only [V.hdrLen]; omega)]
              exact hBraw
            have hK3 : K.ext c x h = witOfB (hdrView P17B x) (pick6 Whir.IDB h) := by
              have e := UB.kcert3_ext (S₀ := Cert.schemeU1 (ΦU hg) vk) (p := isBH) (P₂ := P) (ok₂ := ok₂ vk)
                (c₃ := V.capOfL Cert.levs3) (o₃ := V.occL Cert.levs3) (r₃ := Cert.r3 (ΦU hg) vk)
                (cB := V.capOfL (levsB P17B)) (oB := V.occL (levsB P17B))
                (rB := fun _ => some (V.rwOf (sched6B P17B))) (K1 hg VSBcompact vk) KBc c x h
              simp only [hxb, ↓reduceIte] at e
              exact e
            by_cases hD : W.InDomW c π L
            · obtain ⟨hpin, cl, hma, htie, hgw⟩ :=
                ext_of_avail_compactGT P (hSIB hg) hF hg vk L c raw x h hBraw hμ' hacc3 hp
              obtain ⟨hI, hO, hH⟩ := descendsBC (ΦU hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
                hπsz hexp hFM hD (muT_lt_one (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH hμ').1 hpin hma htie hgw
              have hTape := hdrTapeBC (c := c) (L := L) (sizesBC_ok _ hπsz).1 hexp hFM (ExT_hdrB hp).1
              have hEq := extEqBC_tape (accV (VScU3 VSBcompact)) DD (.blk [])
                (pick6 Whir.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
              rw [hK3] at hR
              exact ⟨witOfB (hdrView P17B x) (pick6 Whir.IDB h), hEq, hR⟩
            · have hok : ok₂ vk c x = true :=
                (ok_schemeBU (ΦU hg) vk P (ok₂ vk) c x).symm.trans (ExT_ok hp)
              have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.2.1
              have hkRaw : X.hdrKey6 raw = vk := by
                have hx : x = raw.data.toList.take (hdrLen P17) := (ExT_hdrB hp).1
                rw [X.hdrKey6, ← hx]; exact hkey
              have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_of_front hπsz hexp hFM).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSBcompact) vk) c w
              rw [show EX c π L = search (accV (VScU3 VSBcompact)) (hdrKey6C π) c by
                unfold EX EXU3C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩)).mono hε
      exact k.ks fun H c π => V_queries_le (VScU3 VSBcompact) H (hq H) vk c π
    · have hoff : VScU3 VSBcompact = W.VSoff := Cert.VScU3_off VSBcompact hg (VSBcompact_off hg)
      have hS := W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) hEW vk hS
  · rw [show (XB.submissionOfB (VScU3 VSBcompact) EX extX).δ = 0 from submissionOf_δ (VScU3 VSBcompact) EX extX]
    exact complete (VScU3 VSBcompact) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU3 VSBcompact) EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε (VScU3 VSBcompact) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU3 VSBcompact) EX extX).δ = 0 from submissionOf_δ (VScU3 VSBcompact) EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **End-to-end `CertificateR` for `submissionCompact`.** -/
theorem certifiedCompact : CertificateR XB.declared6B submissionCompact :=
  certifiedCompactG P₂ SIB followsP₂ qlenAll_P₂ (fun hB vk L c π => VSBcompact_replaysT (ΦU hB) L vk c π)

end Lvm6.CompactB
