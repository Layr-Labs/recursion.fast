-- Compact Shape-B extractor (`frontIRBC`, `fillIRBC`, `descBcC`, `extXU3C`, `EXU3C`) and
-- full end-to-end `CertificateR declared6 submissionCompact` for `VSBcompact`.
import CompactBVerify
import Lvm6CertB
import Lvm6VBFin

set_option autoImplicit false

namespace Lvm6.CompactB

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

/-! ## Offset mapping from raw `P17B` (`pzB`) to compact front (`frontBytes`) -/

/-- Map a raw `P17B` byte offset in one of the 5 non-opening regions to its compact offset in `front`. -/
def mapRawOff (off : Nat) : Nat :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | some (start, _, dest) => dest + (off - start)
  | none => off

/-- True when `[off, off + size)` lies inside a single non-opening region, with `off` and `size` 8-byte aligned. -/
def inRegion8 (off size : Nat) : Bool :=
  regions.any fun (start, stop, _) =>
    decide (start ≤ off ∧ off + size ≤ stop ∧ off % 8 = 0 ∧ size % 8 = 0)

/-- The tape word of the log count on a `pzBC`-byte proof (`posL pzBC = 14,599`). -/
def pLBC : Nat := 14599

theorem pLBC_eq : pLBC = posL pzBC := rfl

/-- Compact cap tape words `5 + mapRawOff (8 * (capWB i - 5)) / 8`. -/
def capWBC : Nat → Nat
  | 0 => 194
  | 1 => 4471
  | 2 => 4527
  | _ => 4579

/-- Compact chain table entry: maps every message offset through `mapRawOff`. -/
def tabEntBC (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + mapRawOff (msgB p).1 / 8), 0, 0]

def tabBC : List Word := (List.range (nChB + 1)).flatMap tabEntBC

def chainBC : XIR := chainIR pLBC nChB tabBC sd6

def readsIRBC : XIR :=
  .seq (XB.readGB 0 bXB pLBC (capWBC 0) (wBB 0))
    (.seq (XB.readGB 1 bXB pLBC (capWBC 1) (wBB 1))
      (.seq (XB.readGB 2 bXB pLBC (capWBC 2) (wBB 2))
        (XB.readGB 3 bXB pLBC (capWBC 3) (wBB 3))))

def frontIRBC : XIR := .seq (idxIR4 bXB pLBC) (.seq chainBC readsIRBC)

/-- Map a `fillTabB` copy entry: memory copies (`true`) stay unchanged; proof-tape copies (`false`) remap through `mapRawOff`. -/
def mapFillEnt (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (false, 5 + mapRawOff (8 * (e.2.1 - 5)) / 8, e.2.2)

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

theorem mapRawOff_le (off : Nat) : mapRawOff off ≤ max off frontBytes := by
  unfold mapRawOff
  cases hf : regions.find? (fun (s, e, _) => decide (s ≤ off ∧ off < e)) with
  | none => exact le_max_left _ _
  | some reg =>
    obtain ⟨s, e, d⟩ := reg
    dsimp only
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have hd : d + (e - s) ≤ frontBytes := by
      simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hE | hE | hE | hE | hE <;> cases hE <;> decide
    exact le_trans (by omega) (le_max_right _ _)

theorem fillTabBC_facts :
    fillTabBC.all (cpOK 33554432 67108864) = true ∧
    (fillTabBC.map fun e => e.2.2) = (fillTabB.map fun e => e.2.2) ∧
    fillTabBC.length = 230 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fillTabBC, List.all_map, List.all_eq_true]
    intro e he
    have hok := List.all_eq_true.mp fill_okB.1 e he
    simp only [Function.comp_apply, mapFillEnt]
    rcases e with ⟨b, src, dst⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, cpOK, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      have hm := mapRawOff_le (8 * (src - 5))
      have hsrc : 5 + mapRawOff (8 * (src - 5)) / 8 < 2 ^ 64 := by
        have hdiv : mapRawOff (8 * (src - 5)) / 8 ≤ max (src - 5) (frontBytes / 8) := by
          rcases le_total (8 * (src - 5)) frontBytes with hle | hle
          · rw [max_eq_right hle] at hm
            exact le_trans (Nat.div_le_div_right (c := 8) hm) (le_max_right _ _)
          · rw [max_eq_left hle] at hm
            have h8 : (8 * (src - 5)) / 8 = src - 5 := by omega
            have hle' := Nat.div_le_div_right (c := 8) hm
            rw [h8] at hle'
            exact le_trans hle' (le_max_left _ _)
        unfold frontBytes at hdiv
        have hlt : src < 2 ^ 64 := hok.2
        omega
      exact ⟨hok.1, hsrc⟩
    · exact hok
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

/-! ## Compact front-to-raw extraction bridge -/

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
    rcases hmem with hE | hE | hE | hE | hE <;> cases hE <;>
    rcases hr' with hF | hF | hF | hF | hF <;> cases hF <;> first | rfl | omega
  have hdest : dest % 8 = 0 ∧ start % 8 = 0 ∧ dest + (stop - start) ≤ frontBytes := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE | hE <;> cases hE <;> decide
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
  · rw [hmap]; unfold frontBytes at *; omega

theorem extract_eq_of_front {π raw : Proof} (hπ : π.size = pzBC)
    (hM : FrontMatches (π.extract 0 frontBytes) raw) {off size : Nat}
    (hreg : inRegion8 off size = true) (hpos : 0 < size) :
    π.extract (mapRawOff off) (mapRawOff off + size) = raw.extract off (off + size) := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, -, -, hmap, -, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ XB.pzB := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE | hE <;> cases hE <;> decide
  have hdest : dest + (stop - start) ≤ frontBytes := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE | hE <;> cases hE <;> decide
  have heq := hM.2.2 (start, stop, dest) hmem
  have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
    have := ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
    simpa [Nat.add_sub_of_le h1] using this
  have hex2 : ((π.extract 0 frontBytes).extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
      π.extract (dest + (off - start)) (dest + (off - start) + size) := by
    have ha := ByteArray.extract_extract (π.extract 0 frontBytes) dest (off - start) (dest + (stop - start)) size
      (by omega) (by rw [hM.1]; exact hdest)
    have hfb' : dest + (off - start) + size ≤ frontBytes := by rw [← hmap]; exact hfb
    have hb := ByteArray.extract_extract π 0 (dest + (off - start)) frontBytes size
      (by omega) (by rw [hπ]; decide)
    simp only [Nat.zero_add] at hb
    rw [ha, hb]
  rw [hmap, ← hex2, ← heq, hex1]

theorem tape_word_eq_of_front {c : Digest} {π raw : Proof} {L : Log}
    (hπ : π.size = pzBC) (hM : FrontMatches (π.extract 0 frontBytes) raw)
    {off size : Nat} (hreg : inRegion8 off size = true) (hpos : 0 < size)
    {k : Nat} (hk : 8 * k < size) :
    (extractorInput c π L).toArray.getD (5 + mapRawOff off / 8 + k) 0 =
      (extractorInput c raw L).toArray.getD (5 + off / 8 + k) 0 := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, ho8, hs8, hmap, hm8, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ XB.pzB := by
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE | hE <;> cases hE <;> decide
  have hex := extract_eq_of_front hπ hM hreg hpos
  have hszR : raw.size = pzB := hM.2.1
  have ha1 : mapRawOff off = 8 * (mapRawOff off / 8) := by omega
  have ha2 : off = 8 * (off / 8) := by omega
  have hn : size = 8 * (size / 8) := by omega
  have hπ1 : (extractorInput c π L).toArray.getD (5 + mapRawOff off / 8 + k) 0 =
      (packBytes (π.extract (mapRawOff off) (mapRawOff off + size)).data.toList).getD k 0 := by
    rw [getD_toArray, show 5 + mapRawOff off / 8 + k = 5 + (mapRawOff off / 8 + k) by omega,
        tape_getD_proof c π L (by rw [hπ]; unfold pzBC frontBytes payloadBytes at *; omega), ← List.getD_eq_getElem _ 0]
    have he := extract_words π (a := mapRawOff off / 8) (n := size / 8) (j := k)
      (by rw [hπ]; unfold pzBC frontBytes payloadBytes at *; omega) (by omega)
    rw [← ha1, ← hn] at he
    exact he.symm
  have hr1 : (extractorInput c raw L).toArray.getD (5 + off / 8 + k) 0 =
      (packBytes (raw.extract off (off + size)).data.toList).getD k 0 := by
    rw [getD_toArray, show 5 + off / 8 + k = 5 + (off / 8 + k) by omega,
        tape_getD_proof c raw L (by rw [hszR]; unfold pzB at hstop ⊢; omega), ← List.getD_eq_getElem _ 0]
    have he := extract_words raw (a := off / 8) (n := size / 8) (j := k)
      (by rw [hszR]; unfold pzB at hstop ⊢; omega) (by omega)
    rw [← ha2, ← hn] at he
    exact he.symm
  rw [hπ1, hr1, hex]

/-! ## Compact front & fill semantics -/

theorem tabWBC (c : Digest) (π raw : Proof) (L : Log)
    (hπ : π.size = pzBC) (hM : FrontMatches (π.extract 0 frontBytes) raw) :
    TabW (extractorInput c π L).toArray (XB.fsQB raw) nChB tabBC := by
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
        rcases hm' with hE | hE | hE | hE | hE <;> cases hE <;> unfold pzB <;> omega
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
    show _ = if j < 4 then _ else (extractorInput c π L).toArray.getD
      ((toWord (5 + mapRawOff (msgB p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · have hpos : 0 < (msgB p).2 := by omega
      obtain ⟨_, _, _, _, _, _, _, hm8, hfb⟩ := mapRawOff_spec_pos hreg hpos
      rw [toNat_toWord (by unfold frontBytes at hfb; omega)]
      rw [tape_word_eq_of_front hπ hM hreg hpos (k := j - 4) (by omega)]
      obtain ⟨a, ha⟩ : ∃ a, (msgB p).1 = 8 * a := ⟨(msgB p).1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, (msgB p).2 = 8 * n := ⟨(msgB p).2 / 8, by omega⟩
      rw [getD_toArray, ha, hn]
      rw [hn] at hj
      rw [show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
          tape_getD_proof c raw L (by rw [hM.2.1]; rw [ha, hn] at hol; omega),
          ← List.getD_eq_getElem _ 0,
          extract_words raw (by rw [hM.2.1]; rw [ha, hn] at hol; omega) (by omega)]

theorem chainBC_sem (c : Digest) (π raw : Proof) (L : Log)
    (hπ : π.size = pzBC) (hM : FrontMatches (π.extract 0 frontBytes) raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hInv : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray chainBC s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray chainBC s).M y = rd s.M y) := by
  have hT : ∀ p d, 0 < p → stateIn (XB.fsQB raw p d) = some d :=
    fun p d hp0 => XB.stateIn_fsQB chainOKB raw hp0 d
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := pLBC) c π L (by rw [hπ]; rfl) hq ht (N := nChB)
    (by rw [chainOKB.2.1]; norm_num) (tabWBC c π raw L hπ hM) (seedOK_sd6 _) (st₀ := zeroDL)
    (by rw [XB.fsQB, if_pos rfl]; rfl) s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := nChB) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nChB) (st₀ := zeroDL) (L := L) (T := XB.fsQB raw) hT hS).1
  have hpl : p < (scanC (XB.fsQB raw) nChB zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (XB.fsQB raw) nChB zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [chainBC, hans p hpl m hm, hg]

theorem read_stepBC {c : Digest} {π raw : Proof} {L : Log}
    (hπ : π.size = pzBC) (hM : FrontMatches (π.extract 0 frontBytes) raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hInv : Inv s.M) (hsz : bXB + L.length + L.length ≤ s.M.size)
    {i : Nat} (hi : i < 4) (s₂ : St) (hInv₂ : Inv s₂.M) (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBC) s).M (bXB + a)) :
    (∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBC (capWBC i) (wBB i)) s₂).M
        (wBB i + occB i * p + t) = (XB.rowsB i L (XB.capB raw i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBC (capWBC i) (wBB i)) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBC (capWBC i) (wBB i)) s₂).M
      (bXB + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBC) s).M (bXB + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBC (capWBC i) (wBB i)) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (XB.readGB i bXB pLBC (capWBC i) (wBB i)) s₂).M.size = s.M.size := by
  have hnum : inRegion8 (8 * (capWB i - 5)) (32 * 2 ^ XB.lvB i) = true ∧
      5 + mapRawOff (8 * (capWB i - 5)) / 8 = capWBC i ∧
      8 * (capWB i - 5) + 32 * 2 ^ XB.lvB i ≤ pzB ∧
      capWBC i + 4 * 2 ^ XB.lvB i < 2 ^ 62 ∧ regs ≤ wBB i ∧ wBB i + occB i * 2 ^ htB i ≤ bXB := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by decide,
        by norm_num [capWB, XB.lvB, pzB],
        by norm_num [capWBC, XB.lvB],
        by norm_num [regs, wBB],
        by norm_num [wBB, occB, htB, bXB]⟩
  obtain ⟨hreg, hcwEq, n1, n2, n3, n4⟩ := hnum
  have hcap : ∀ e (he : e < (XB.capB raw i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capWBC i + 4 * e + m) 0 =
        (packBytes (XB.capB raw i)[e].toList).getD m 0 := by
    intro e he m hm
    have hlen : (XB.capB raw i).length = 2 ^ XB.lvB i := capOf6_length _ _ _
    have hpos : 0 < 32 * 2 ^ XB.lvB i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hlt : 8 * (4 * e + m) < 32 * 2 ^ XB.lvB i := by omega
    have hw := tape_word_eq_of_front (c := c) (L := L) hπ hM hreg hpos (k := 4 * e + m) hlt
    rw [hcwEq, show 8 * (capWB i - 5) / 8 = capWB i - 5 by omega,
        show 5 + (capWB i - 5) = capWB i by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide] at hw
    rw [show capWBC i + 4 * e + m = capWBC i + (4 * e + m) by omega, hw]
    have hr := capOf6_tape c raw L (a := capWB i - 5) (lv := XB.lvB i) (by rw [hM.2.1]; exact n1) e he m hm
    have h5 : 5 ≤ capWB i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
    rw [show capWB i + (4 * e + m) = 5 + (capWB i - 5) + 4 * e + m by omega]
    exact hr
  obtain ⟨r1, r2, r3, r4⟩ := XB.readGB_sem (i := i) (bX := bXB) (pL := pLBC) (by simp [regs, bXB])
    (by simp [bXB]) (by simp [pLBC]) c π L (by rw [hπ]; rfl) hq ht s hInv hsz s₂ hInv₂ (by rw [hsz₂]; omega) hX₂
    (capOf6_length _ _ _) n2 hcap n3 n4
  exact ⟨r1, r2, fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

/-! ## Compact union extractor (`extIRU3C`, `extXU3C`, `EXU3C`) -/

def elseBC (decB : XIR) : XIR := .seq (parseIR pzBC) (.ite rIsSz decB (.blk []))

def decUIR3C (DD decG decB : XIR) : XIR :=
  .ite rIsSz (dec6 DD) (.seq (parseIR pzG) (.ite rIsSz decG (elseBC decB)))

def extIRU3C (DD decG decB : XIR) : XIR := .seq (parseIR pz6) (.ite rIsK (decUIR3C DD decG decB) wIR)

def extXU3C (DD decG decB : XIR) : XProg := toProg mem6 mpwX (extIRU3C DD decG decB)

def EXU3C (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) :
    Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden mem6 mpwX (extIRU3C DD decG decB) c π L else search A (hdrKey6 π) c)
  else decode π

structure DecOkBC (decB : XIR) : Prop where
  wf : WF decB
  safe : ∀ c (π : Proof) (L : Log), π.size = pzBC → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 →
    Safe (extractorInput c π L).toArray (extractorInput c π L).length decB
  cost : ∀ t, cost decB t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t
  outs : ∀ t, outs decB t ≤ outCap

def frontStBC (inp : List Word) : St :=
  semXIR inp.toArray frontIRBC (semXIR inp.toArray (parseIR pzBC) (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length)))))

def preOutBC (frontB descB : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR pzBC)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length))))))

def fillStBC (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIRBC (frontStBC (extractorInput c π L))

theorem hasOut_frontIRBC : hasOut frontIRBC = false := by
  simp only [frontIRBC, readsIRBC, XB.readGB, chainBC, chainIR, hasOut, hasOut_storesIR]
  decide

theorem wf_chainBC : WF chainBC := wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

theorem wf_readsIRBC : WF readsIRBC := ⟨wf_readGIR .., wf_readGIR .., wf_readGIR .., wf_readGIR ..⟩

theorem noLoopT_readsIRBC : NoLoopT readsIRBC :=
  ⟨noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR ..⟩

theorem wf_frontIRBC : WF frontIRBC := ⟨wf_idxIR4 _ _, wf_chainBC, wf_readsIRBC⟩

theorem cost_readsIRBC (t : Nat) : cost readsIRBC t = 2373284003896 + 3 := by
  simp only [readsIRBC, cost, XB.cost_readGB]
  norm_num [htB, XB.lvB, occB]

theorem descOkGBcC : XB.DescOkGB descBcC := by
  have hp : PartOk fillIRBC 4834 := by
    have hl := fillTabBC_facts.2.2
    unfold fillIRBC
    generalize fillTabBC = tab at hl ⊢
    have h := partOk_cpsIR tab
    rw [hl] at h
    norm_num at h
    exact h
  exact XB.descOkGB FDep hp (by norm_num)

theorem decOkBC_main : DecOkBC (XB.decBOf frontIRBC descBcC) where
  wf := ⟨wf_frontIRBC, descOkGBcC.wf, XB.wf_nodeOutIRB⟩
  safe c π L hs hq ht := by
    refine .seq (.seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_readsIRBC)))
      (.seq (safe_of_noLoopT descOkGBcC.noLoopT) (safe_of_noLoopT XB.noLoopT_nodeOutIRB))
    · exact safe_idxIR4 _ _ (by simp only [pLBC]; norm_num) (tape_count_le4 c π L (by rw [hs]; rfl) ht)
    · exact safe_chainIR c π L (by rw [hs]; rfl) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
        (nw_sd6 _ (by decide) (by decide) (by decide))
  cost t := by
    have hr := cost_readsIRBC t
    have hd := descOkGBcC.cost t
    have hc : cost chainBC t = 34 + 9 * tabBC.length + cost sd6 t + t / 5 * 24 + t * 168 := cost_chainIR _ _ _ _ _
    rw [cost_sd6, tabBC_length, chainOKB.2.1] at hc
    have e : cost (XB.decBOf frontIRBC descBcC) t = cost (idxIR4 bXB pLBC) t + (cost chainBC t + cost readsIRBC t + 1) +
        1 + (cost descBcC t + cost XB.nodeOutIRB t + 1) + 1 := rfl
    rw [e, cost_idxIR4, hr, XB.cost_nodeOutIRB, hc]
    have h47 : (2 : Nat) ^ 47 - 2 ^ 32 = 140733193388032 := by norm_num
    have h47b : (2 : Nat) ^ 47 - 2 ^ 42 = 136339441844224 := by norm_num
    rw [h47]
    rw [h47b] at hd
    generalize cost descBcC t = cd at hd ⊢
    omega
  outs t := by
    have h1 := XB.outs_nodeOutIRB t
    simp only [XB.decBOf, frontIRBC, readsIRBC, XB.readGB, chainBC, outs, outs_idxIR4, outs_readGIR, descOkGBcC.outs,
      outs_chainIR _ _ t _ (show outs sd6 t = 0 by simp [sd6, outs]), outCap]
    omega

theorem sizeIR_decBC : sizeIR (XB.decBOf frontIRBC descBcC) ≤ 373114 := by
  have h1 : sizeIR fillIRBC ≤ 4834 := by
    have h := sizeIR_cpsIR fillTabBC
    rw [fillTabBC_facts.2.2] at h
    exact h
  have h2 := sizeIR_descB_FDep
  have hdesc : sizeIR descBcC ≤ 300000 := by
    rw [descBcC, sizeIR_seq]
    generalize sizeIR fillIRBC = a at h1 ⊢
    generalize sizeIR (descB FDep) = b at h2 ⊢
    omega
  have hc : sizeIR chainBC ≤ 27500 := by
    have hn := chainOKB.2.1
    rw [chainBC, sizeIR_chainIR, tabBC_length, hn]
    have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
    omega
  have hr : sizeIR readsIRBC = 2255 := by simp only [readsIRBC, XB.readGB, sizeIR, sizeIR_readGIR]
  have hi : sizeIR (idxIR4 bXB pLBC) = 294 := by
    simp only [idxIR4, walkIR4, walkPre4, walkBody, sortIR4, sortPre4, passIR4, passPre4, swapPs,
      stepIR, blockIR, cmpIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
      List.length_cons, List.length_nil, List.length_append]
    norm_num
  rw [XB.decBOf, frontIRBC, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, hr, XB.sizeIR_nodeOutIRB, hi]
  generalize sizeIR chainBC = c at hc ⊢
  generalize sizeIR descBcC = d at hdesc ⊢
  omega

theorem wf_extIRU3C {DD decG decB : XIR} (h6 : WF (dec6 DD)) (hG : WF decG) (hB : WF decB) :
    WF (extIRU3C DD decG decB) :=
  ⟨wf_parseIR _, ⟨h6, wf_parseIR _, hG, wf_parseIR _, hB, by simp [WF]⟩, wf_wIR⟩

theorem fuel_coversU3C {DD decG decB : XIR} (h6 : ∀ t, cost (dec6 DD) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (hG : ∀ t, cost decG t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t) (hB : ∀ t, cost decB t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (t : Nat) : mem6 + mpwX * t + cost (extIRU3C DD decG decB) t + 8 ≤ fuel6 t := by
  have a := h6 t; have b := hG t; have b' := hB t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  simp only [extIRU3C, decUIR3C, elseBC, cost, cost_parseIR, cost_wIR, List.length_nil, mem6, mpwX, fuel6] at *
  generalize blkSteps 0 = z at e
  (clear * - a b b' e; omega)

theorem sizeU3C_gen {DD decG decB : XIR} (h : sizeIR (dec6 DD) + sizeIR decG + sizeIR decB ≤ 2 ^ 20 - 512) :
    (extXU3C DD decG decB).body.size ≤ progCap := by
  rw [extXU3C, body_size_toProg]
  have e : sizeIR (extIRU3C DD decG decB) = 3 * sizeIR (parseIR 0) + sizeIR (dec6 DD) + sizeIR decG +
      sizeIR decB + sizeIR (.blk []) + sizeIR wIR + 7 := by
    simp only [extIRU3C, decUIR3C, elseBC, sizeIR_seq, sizeIR, sizeIR_parseIR pzG, sizeIR_parseIR pz6,
      sizeIR_parseIR pzBC]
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
    (extXU3C DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC)).body.size ≤ progCap := by
  refine sizeU3C_gen ?_
  have h1 := sizeIR_dec6_le DD
  have h2 : sizeIR DD = sizeIR fillIR + sizeIR (descX6 (LvD FDep) finX) + 1 := sizeIR_seq _ _
  have h2a := sizeIR_fillIR
  have h2b := XB.sizeIR_descX6D
  have h3 := sizeIR_decGOf_le XG.descG
  have h4 := XG.sizeIR_descG
  have h4a := XG.sizeIR_fillIR
  have h4b := XG.sizeIR_descX6G
  have h4e : sizeIR XG.descG = sizeIR XG.fillIR + sizeIR (XG.descX6 (XG.LvD FDep) XG.finX) + 1 := by rw [XG.descG, sizeIR_seq]
  have h5 := sizeIR_decBC
  generalize sizeIR (dec6 DD) = a at h1 ⊢
  generalize sizeIR DD = b at h1 h2
  generalize sizeIR (decGOf frontIRG XG.descG) = g at h3 ⊢
  generalize sizeIR XG.descG = gd at h3 h4 h4e
  generalize sizeIR (XB.decBOf frontIRBC descBcC) = decb at h5 ⊢
  omega

theorem o_elseBC (decB : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 4 0 ≠ BitVec.ofNat 64 pzBC) : (semXIR I (elseBC decB) s).o = s.o := by
  rw [elseBC, semXIR_seq, semXIR_ite, parse_regs pzBC I s hM, if_neg h, if_pos rfl]
  simp only [semXIR, runPrims_nil, parse_o]

theorem o_extIRU3C (DD decG decB : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 5 0 &&& 0xFF = kindS → I.getD 4 0 ≠ BitVec.ofNat 64 pzBC) :
    (semXIR I (extIRU3C DD decG decB) s).o = (semXIR I (extIRU DD decG) s).o := by
  have hk5 := Lvm6.W.parse_isK pz6 I s hM
  have h1 : Inv (semXIR I (parseIR pz6) s).M := inv_sem I (wf_parseIR _) hM
  rw [extIRU3C, extIRU, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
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
      · rw [if_pos hz2, if_pos hz2, o_elseBC decB I s2 h2 (h hK)]
        simp only [semXIR, runPrims_nil]
      · rw [if_neg hz2, if_neg hz2]
    · rw [if_neg hz, if_neg hz]

theorem EXU3C_eq (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) {c : Digest} {π : Proof} {L : Log}
    (hπ : π.size < 2 ^ 64) (hs : π.size ≠ pzBC) : EXU3C A DD decG decB c π L = EXU A DD decG c π L := by
  unfold EXU3C EXU
  by_cases hS : isS π = true
  · rw [if_pos hS, if_pos hS]
    by_cases hD : W.InDomW c π L
    · rw [if_pos hD, if_pos hD, Eden, Eden, den, den]
      have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
      rw [o_extIRU3C DD decG decB _ _ (inv_initSt (Nat.le_add_right_of_le hreg)) fun _ => by
        rw [getD_toArray, tape_getD4]
        intro he
        exact hs (toWord_inj_lt hπ (by simp only [pzBC, frontBytes, payloadBytes]; norm_num) he)]
    · rw [if_neg hD, if_neg hD]
  · rw [if_neg hS, if_neg hS]

theorem wBranchU3C (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXU3C A DD decG decB c π L = decode π := by
  rw [EXU3C, if_neg (by simp [hW])]

theorem edenU3C_W (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden mem6 mpwX (extIRU3C DD decG decB) c π L = decode π := by
  rw [← edenU_W DD decG c π L hπ hW, Eden, Eden, den, den]
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  rw [o_extIRU3C DD decG decB _ _ (inv_initSt (Nat.le_add_right_of_le hreg)) fun hK he => ?_]
  rw [getD_toArray, tape_getD4] at he
  have hsz := toWord_inj_lt hπ (by simp only [pzBC, frontBytes, payloadBytes]; norm_num) he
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

theorem haltsU3C {DD decG decB : XIR} (hD : DescOk6 DD) (hG : DecOkG decG) (hB : DecOkBC decB) (c : Digest)
    (π : Proof) (L : Log) (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extXU3C DD decG decB).run (extractorInput c π L) (fuel6 (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRU3C (wf_dec6 hD) hG.wf hB.wf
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
  have h3 : Inv (semXIR I (parseIR pzBC) s2).M := inv_sem I (wf_parseIR _) h2
  have hpB := hsz pzBC s2 h2 (by simp only [pzBC, frontBytes, payloadBytes]; norm_num)
  have hpo3 : (semXIR I (parseIR pzBC) s2).o = #[] := by rw [parse_o, hpo2]
  generalize hs3 : semXIR I (parseIR pzBC) s2 = s3 at h3 hpB hpo3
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
          refine ⟨boundsOk_of_safe (safe_parseIR pzBC _ _) (wf_parseIR _) _ h2, ?_⟩
          rw [hs3, boundsOk_ite]
          by_cases hz3 : rd s3.M rIsSz = 0
          · rw [if_pos hz3]; trivial
          · rw [if_neg hz3, ← hI]
            exact boundsOk_of_safe (hB.safe c π L (hpB hz3) hq ht) hB.wf _ h3
        · rw [if_neg hz2, ← hI]
          exact boundsOk_of_safe (hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1
  have hrun := run_toProg (P := extIRU3C DD decG decB) (input := inp) (f := fuel6 inp.length) hreg hwf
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
        · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I (.blk []) s3 := by
            rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseBC, semXIR_seq, hs3, semXIR_ite, if_pos hz3]
          have hl : (semXIR I (extIRU3C DD decG decB) s0).o.toList.length = 0 := by
            rw [e]; simp [semXIR, hpo3]
          rw [hl]; exact Nat.zero_le _
        · have e : semXIR I (extIRU3C DD decG decB) s0 = semXIR I decB s3 := by
            rw [extIRU3C, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3C, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseBC, semXIR_seq, hs3, semXIR_ite, if_neg hz3]
          have := outs_le (I := I) inp.length decB _ hB.wf h3
            (boundsOk_of_safe (hI ▸ hB.safe c π L (hpB hz3) hq ht) hB.wf _ h3)
          rw [hpo3, ← e] at this
          have h3' := hB.outs inp.length
          simp only [Array.size_empty, Nat.zero_add] at this
          rw [Array.length_toList]; exact this.trans h3'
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
    Computes (extXU3C DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC))
      (EXU3C A DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC)) fuel6 := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU3C X.descOk6_FDep (X.decOkG_of XG.descOkG) decOkBC_main c π L h1 h2 h3
  have hwf := wf_extIRU3C (wf_dec6 X.descOk6_FDep) (X.decOkG_of XG.descOkG).wf decOkBC_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, mem6]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU3C, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU3C, if_neg hS, ← edenU3C_W _ _ _ c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

theorem extEqBC_tape (A : Digest → Digest → Signed → Bool) (DD decG : XIR) {frontB descB : XIR} (q : Stack)
    {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTape (extractorInput c π L).toArray x) (hS : isS π = true)
    (hlen : π.size = pzBC) (hD : W.InDomW c π L)
    (hI : Inv (preOutBC frontB descB (extractorInput c π L)).M)
    (hO : (preOutBC frontB descB (extractorInput c π L)).o = #[])
    (hH : HeapHoldsB (preOutBC frontB descB (extractorInput c π L)).M q) :
    EXU3C A DD decG (XB.decBOf frontB descB) c π L = some (witOfB x q) := by
  obtain ⟨-, t7, t8, t12⟩ := hT
  rw [EXU3C, if_pos hS, if_pos hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz6) h0
  have hzG := parse_regs pzG inp.toArray _ h1
  have h2 := inv_sem inp.toArray (wf_parseIR pzG) h1
  have hzB := parse_regs pzBC inp.toArray _ h2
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
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pzBC := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by rw [hZ]; decide
  have hZG : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pzG := by rw [hZ]; decide
  rw [if_pos hK5] at hk5
  rw [if_neg hZ6] at hz5
  rw [if_neg hZG] at hzG
  rw [if_pos hZ] at hzB
  rw [extIRU3C, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR3C, semXIR_ite, if_pos hz5, semXIR_seq,
    semXIR_ite, if_pos hzG, elseBC, semXIR_seq, semXIR_ite, if_neg (by rw [hzB]; decide), XB.decBOf, semXIR_seq,
    semXIR_seq]
  rw [show semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR pzBC)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length))))))
      = preOutBC frontB descB inp from rfl]
  rw [(XB.nodeOutIRB_sem inp.toArray _ hI x.c' x.h x.n.toNat t12 t8 t7 (UInt64.toNat_lt _)).1, hO, Array.toList_empty,
    List.nil_append, XB.out_witOfB hH]
  exact XB.decodeWit_witOfB x q

/-! ## Compact front + fill + descent on `(c, π, L)` matching `raw` -/

theorem front_semBC {c : Digest} {π raw : Proof} {L : Log}
    (hπ : π.size = pzBC) (hM : FrontMatches (π.extract 0 frontBytes) raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStBC (extractorInput c π L)).M ∧ (frontStBC (extractorInput c π L)).o = #[] ∧
    (∀ i < 4, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = (XB.rowsB i L (XB.capB raw i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (frontStBC (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (frontStBC (extractorInput c π L)).o = #[] := by
    rw [frontStBC, sem_o _ _ _ hasOut_frontIRBC, parse_o, parse_o, parse_o, initSt_o]
  suffices H : Inv (frontStBC (extractorInput c π L)).M ∧
      (∀ i < 4, ∀ p < 2 ^ htB i, ∀ t < occB i,
        rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = (XB.rowsB i L (XB.capB raw i) p).getD t 0) ∧
      (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
        rd (frontStBC (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀a := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6) h0
  have hM₀b := inv_sem (extractorInput c π L).toArray (wf_parseIR pzG) hM₀a
  have hM₀ := inv_sem (extractorInput c π L).toArray (wf_parseIR pzBC) hM₀b
  have hz₀ : (semXIR (extractorInput c π L).toArray (parseIR pzBC) (semXIR (extractorInput c π L).toArray
      (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
      (initSt (mem6 + mpwX * (extractorInput c π L).length))))).M.size =
      mem6 + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [frontStBC, frontIRBC, readsIRBC]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pzBC) (semXIR (extractorInput c π L).toArray
    (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
    (initSt (mem6 + mpwX * (extractorInput c π L).length)))) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bXB + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [mem6, bXB, mpwX]; omega
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bXB pLBC) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bXB pLBC) s₀
  obtain ⟨cA, cK⟩ := chainBC_sem c π raw L hπ hM hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; simp only [chEnd, mem6]; omega)
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chainBC hM₁
  have hz₂ : (semXIR (extractorInput c π L).toArray chainBC
      (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBC) s₀)).M.size = s₀.M.size := by
    rw [size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray chainBC
      (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBC) s₀)).M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBC) s₀).M (bXB + a) := fun a _ =>
    cK _ (by simp only [regs, bXB]; omega) (Or.inr (by simp only [chEnd, bXB]; omega))
  generalize semXIR (extractorInput c π L).toArray chainBC
    (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLBC) s₀) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  obtain ⟨a0, f0, x0, m0, z0⟩ := read_stepBC hπ hM hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 0 bXB pLBC (capWBC 0) (wBB 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read_stepBC hπ hM hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 1 bXB pLBC (capWBC 1) (wBB 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read_stepBC hπ hM hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 2 bXB pLBC (capWBC 2) (wBB 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  obtain ⟨a3, f3, -, m3, -⟩ := read_stepBC hπ hM hq ht s₀ hM₀ hsz (i := 3) (by norm_num) t2 m2 z2 x2
  generalize semXIR (extractorInput c π L).toArray (XB.readGB 3 bXB pLBC (capWBC 3) (wBB 3)) t2 = t3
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

theorem req_rdBC {Mf M : Mem} {S : Scheme} {c : Digest} {π raw : Proof} {L : Log} {h : List Ev}
    (hS : S.decE = Lvm.FS.eOfBytes) (hπ : π.size = pzBC)
    (hM : FrontMatches (π.extract 0 frontBytes) raw)
    (hf : List.Forall₂ (XB.EvSrcB S raw L) XB.srcsB h)
    (hfill : ∀ e ∈ fillTabBC, rd M e.2.2 = cpV (extractorInput c π L).toArray Mf e)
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
    simp only [mapFillEnt, cpV, Bool.false_eq_true, if_false] at w0 w1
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
        rcases hmemR with hE | hE | hE | hE | hE <;> cases hE <;>
        rcases hr' with hF | hF | hF | hF | hF <;> cases hF <;> first | rfl | omega
      cases hdisj; omega
    rw [hmap8, show (mapRawOff off + 8) / 8 = mapRawOff off / 8 + 1 by omega] at w1
    have tw0 := tape_word_eq_of_front (c := c) (L := L) hπ hM hregA (by decide) (k := 0) (by decide)
    have tw1 := tape_word_eq_of_front (c := c) (L := L) hπ hM hregA (by decide) (k := 1) (by decide)
    simp only [Nat.add_zero] at tw0
    rw [show 5 + (mapRawOff off / 8 + 1) = 5 + mapRawOff off / 8 + 1 by omega] at w1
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
theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂' x))
    (hE : (schemeBU Φ vk P₂' ok₂').Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size = pzBC) (hM : FrontMatches (π.extract 0 frontBytes) raw)
    (hDom : W.InDomW c π L) (hBad : ¬ Lvm.FS.Bad L) (hp : Whir.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h)
    (hgw : Whir.GWB cl h) :
    Inv (preOutBC frontIRBC descBcC (extractorInput c π L)).M ∧
      (preOutBC frontIRBC descBcC (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontIRBC descBcC (extractorInput c π L)).M (pick6 Whir.IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  obtain ⟨hc, hcm, hfor⟩ := XB.front_histB Φ vk P₂' ok₂' hF hQ hE
  obtain ⟨m1, m2, m3, m4⟩ := front_semBC (c := c) hπ hM hDom.2.1 hDom.2.2 (notStateHit_of_notBad6 hBad)
  have hszF : 67108864 ≤ (frontStBC (extractorInput c π L)).M.size := by
    rw [frontStBC, size_sem, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [mem6]; omega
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
      change rdK (frontStBC (extractorInput c π L)).M (wBB i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]
  have hSeg : FrontSegB (fillStBC c π L).M h :=
    XB.frontSeg_ofB (fun n dst hr cc he => req_smpBC (c := c) hfor f1 m4 hr he)
      (fun n dst hr x he => req_rdBC (c := c) rfl hπ hM hfor f1 hr he)
  have hN := XB.n0_eqB hfor h1
  rw [hN] at hs
  have hsz : 2 ^ 31 ≤ (fillStBC c π L).M.size := by
    simp only [fillStBC, frontStBC, size_sem, initSt, size_runPrims, Array.size_replicate, mem6]
    omega
  have hMach := XB.mach_ofB (extractorInput c π L).toArray FDep XG.cellsOK (fillStBC c π L) f3 hsz _ _
    (frontHeapB hRows hSeg)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := XB.chainDB _ (XB.LvB FDep) 32 XGB.bDep _ cl hma _ _ hs hMach
  obtain ⟨y1, y2, y3⟩ := XB.finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans (f4.trans m2))
    (by rw [XGB.lvRun_size]; exact hsz)
  rw [pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  have hpre : preOutBC frontIRBC descBcC (extractorInput c π L) =
      semXIR (extractorInput c π L).toArray (descB FDep) (fillStBC c π L) := by
    simp only [preOutBC, descBcC, semXIR_seq, fillStBC, frontStBC]
  rw [hpre, descB, XGB.semXIR_descX6]
  exact ⟨y1, y2, y3⟩

/-! ## Compact knowledge certificate and final `CertificateR` -/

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
  kcertOfInv (S := schemeBU (ΦU hB) vk P (ok₂ vk)) (εI := εI6) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
    SI zero_le_εI6 (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εI6_add_εL6_lt_one (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Whir.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_compact hB vk ((ok_schemeBU (ΦU hB) vk P (ok₂ vk) c x).symm.trans hok)
      (And.left hE))

theorem ext_of_avail_compactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (vk : Digest)
    (L : Log) (c : Digest) (raw : Proof) (x : List UInt8) (h : List Ev) (hb : isB raw = true)
    (hμ : Scheme.μ (K3 hB VSBcompact P (ok₂ vk) vk (KBcompactG P SI hF hB vk)) L < 1)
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
  change ¬ (if isBH x = true then (KBcompactG P SI hF hB vk).B x h else _) at hBd
  rw [hxb] at hr ha hBd
  simp only [↓reduceIte] at hr ha hBd
  have hD : (SI x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  obtain ⟨⟨hp, -⟩, hrg⟩ := (SI x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  exact ⟨hp, hrg⟩

theorem hdr824_eq_of_front {π raw : Proof} (hπ : π.size = pzBC)
    (hM : FrontMatches (π.extract 0 frontBytes) raw) :
    π.data.toList.take 824 = raw.data.toList.take 824 := by
  have hreg : inRegion8 0 824 = true := by unfold inRegion8; decide
  have hex := extract_eq_of_front hπ hM hreg (by decide)
  have hmap : mapRawOff 0 = 0 := by decide
  rw [hmap, Nat.zero_add] at hex
  have := congrArg (fun b : ByteArray => b.data.toList) hex
  simpa [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop] using this

theorem hdrTapeBC {c : Digest} {π raw : Proof} {L : Log} {x : List UInt8}
    (hπ : π.size = pzBC) (hM : FrontMatches (π.extract 0 frontBytes) raw)
    (hx : x = raw.data.toList.take (V.hdrLen (toV P17))) :
    HdrTape (extractorInput c π L).toArray (hdrView P17B x) := by
  have hhl : V.hdrLen (toV P17) = 824 := rfl
  have htake : x = π.data.toList.take (V.hdrLen (toV P17)) := by
    rw [hx, hhl, ← hdr824_eq_of_front hπ hM]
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

theorem hdrKey6_eq_of_front {π raw : Proof} (hπ : π.size = pzBC)
    (hM : FrontMatches (π.extract 0 frontBytes) raw) :
    X.hdrKey6 π = X.hdrKey6 raw := by
  unfold X.hdrKey6
  have hhl : hdrLen P17 = 824 := rfl
  rw [hhl, hdr824_eq_of_front hπ hM]

/-- **The compact Shape-B submission** (`P17` + compact `P17B` with pruned 32-byte multiproofs). -/
def submissionCompact : Submission :=
  { submissionOf (VScU3 VSBcompact)
      (EXU3C (accV (VScU3 VSBcompact)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC))
      (extXU3C DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC)) with
    V := VTw.VwithS (VScU3 VSBcompact) }

theorem submissionCompact_eq :
    submissionCompact = submissionOf (VScU3 VSBcompact)
      (EXU3C (accV (VScU3 VSBcompact)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC))
      (extXU3C DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC)) := by
  simp only [submissionCompact, VTw.VwithS_eq, VTw.VwithT_eq]; rfl

theorem hEA_U3C :
    ∀ c π L, π.size = X.pz6 →
      EXU3C (accV (VScU3 VSBcompact)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC) c π L =
        EX6D (accV (VScU3 VSBcompact)) DD c π L := fun c π L hs => by
  rw [EXU3C_eq _ _ _ _ (by rw [hs]; simp only [X.pz6]; norm_num) (by rw [hs]; simp only [X.pz6, pzBC, frontBytes, payloadBytes]; omega)]
  exact X.EXU_P17 _ _ _ hs

/-- **End-to-end `CertificateR` for `submissionCompact`** (abstracted over `P` so Lean never unfolds `progB`). -/
theorem certifiedCompactG (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.VB.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
        ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hQ : Lvm6.VB.QLenAll P)
    (hRef : ∀ (hB : V.staticOk6 V.base6 = true) vk L c raw,
      isS raw = true → isB raw = true → (Lvm6.VB.VSB vk c raw).runLog L = some true →
      ((schemeBU (ΦU hB) vk P (ok₂ vk)).V c raw).runLog L = some true) :
    CertificateR declared6 submissionCompact := by
  rw [submissionCompact_eq]
  set EX := EXU3C (accV (VScU3 VSBcompact)) DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC)
  set extX := extXU3C DD (decGOf frontIRG XG.descG) (XB.decBOf frontIRBC descBcC)
  have hq : ∀ H vk c π, isS π = true → ((VScU3 VSBcompact vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 VSBcompact queries_VSBcompact H vk c π
  have hc : Computes extX EX fuel6 := computesU3C (accV (VScU3 VSBcompact))
  have hsz : extX.body.size ≤ progCap := sizeU3C
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := wBranchU3C _ _ _ _
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · -- Knowledge soundness for `VScU3 VSBcompact` under key `vk`
    by_cases hg : V.guard6 = true
    · set KBc := KBcompactG P (hSIB hg) hF hg vk
      set K := K3 hg VSBcompact P (ok₂ vk) vk KBc
      have hε1 : KBc.ε ≤ (K0 hg VSBcompact vk).ε := by show (0 : ℝ≥0) ≤ _; exact zero_le
      have hε2 : KBc.εB ≤ (K0 hg VSBcompact vk).εB := by
        have e1 : KBc.εB = εI6 + εL6 := rfl
        have e2 : (K0 hg VSBcompact vk).εB = εI6 + εL6 := rfl
        rw [e1, e2]
      have hε : Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
        εFS_K3 hg VSBcompact P (ok₂ vk) vk KBc hε1 hε2
      have hFC : ∀ x, isBH x = true →
          CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      set F := Cert.fmt3 hg VSBcompact P (ok₂ vk) vk KBc fun x _ => hF x
      rw [submissionOf_acc, submissionOf_ε]
      have k := (KState.congr (Scheme.kstate_of_kcert K F) (V' := Vwith (VScU3 VSBcompact) vk) (E' := EX) (by
        intro L c π hl hμ hacc
        replace hμ := (Scheme.muC_lt_one hμ).2
        cases hS : isS π
        · left
          obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 VSBcompact) vk c π hS hacc
          exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
        · rw [V_S (VScU3 VSBcompact) vk c π hS] at hacc
          cases hb : isB π
          · rw [VScU3_not_isB VSBcompact vk c π hb] at hacc
            cases hf : V.isF π
            · have hv : ((scheme3 (ΦU hg) vk P (ok₂ vk)).V c π).runLog L = some true := by
                rw [V3_off (ΦU hg) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf]
                exact refA hg vk L c π hS hf (by rw [VScU_not_isF vk c π hf]; exact hacc)
              rcases extA3 hg VSBcompact P (ok₂ vk) vk KBc EX hEA_U3C L c π hS hb hf hμ hv with hw | he
              · exact .inl hw
              · exact .inr ⟨hv, he⟩
            · rw [VSc6_isF vk c π hf] at hacc
              cases L <;> simp [OProg.runLog] at hacc
          · -- Compact Shape-B branch: replay to `raw`, extract from `π` directly (`Or.inl`)!
            left
            rw [VScU3_isB VSBcompact vk c π hb] at hacc
            obtain ⟨hπsz, raw, hSraw, hBraw, hrawSz, hFM, hdep⟩ := VSBcompact_replays L vk c π hacc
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
                (rB := fun _ => some (V.rwOf (sched6B P17B))) (K1 hg VSBcompact vk) KBc c x h
              simp only [hxb, ↓reduceIte] at e
              exact e
            by_cases hD : W.InDomW c π L
            · obtain ⟨hpin, cl, hma, htie, hgw⟩ :=
                ext_of_avail_compactG P (hSIB hg) hF hg vk L c raw x h hBraw hμ hacc3 hp
              obtain ⟨hI, hO, hH⟩ := descendsBC (ΦU hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
                hπsz hFM hD (Scheme.mu_lt_one hμ).1 hpin hma htie hgw
              have hTape := hdrTapeBC (c := c) (L := L) hπsz hFM (Cert.Ex_hdrB (ΦU hg) vk P (ok₂ vk) hp).1
              have hEq := extEqBC_tape (accV (VScU3 VSBcompact)) DD (decGOf frontIRG XG.descG)
                (pick6 Whir.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
              rw [hK3] at hR
              exact ⟨witOfB (hdrView P17B x) (pick6 Whir.IDB h), hEq, hR⟩
            · have hok : ok₂ vk c x = true :=
                (ok_schemeBU (ΦU hg) vk P (ok₂ vk) c x).symm.trans (X.Ex_ok hp)
              have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.2.1
              have hkRaw : X.hdrKey6 raw = vk := by
                have hx : x = raw.data.toList.take (hdrLen P17) := (Cert.Ex_hdrB (ΦU hg) vk P (ok₂ vk) hp).1
                rw [X.hdrKey6, ← hx]; exact hkey
              have hkPi : X.hdrKey6 π = vk := (hdrKey6_eq_of_front hπsz hFM).trans hkRaw
              change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSBcompact) vk) c w
              rw [show EX c π L = search (accV (VScU3 VSBcompact)) (hdrKey6 π) c by
                unfold EX EXU3C; rw [if_pos hS, if_neg hD], hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩)).mono (max_le hε F.εCap_le)
      exact k.ks fun H c π => V_queries_le (VScU3 VSBcompact) H (hq H) vk c π
    · have hoff : VScU3 VSBcompact = W.VSoff := Cert.VScU3_off VSBcompact hg (VSBcompact_off hg)
      have hS := W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) hEW vk hS
  · rw [submissionOf_δ]; exact complete (VScU3 VSBcompact) _ rfl rfl rfl vk
  · refine ⟨by rw [submissionOf_ε]; rfl, by rw [submissionOf_δ]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [submissionOf, fuel6, extractorBudget]; omega
  · refine ⟨?_, by simp [submissionOf, declared6], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [submissionOf, declared6]; push_cast; norm_num
    · simp [submissionOf, declared6, fuel6]
    · simp only [declared6, extractorBudget]; omega

/-- **End-to-end `CertificateR` for `submissionCompact`.** -/
theorem certifiedCompact : CertificateR declared6 submissionCompact :=
  certifiedCompactG P₂ SIB followsP₂ qlenAll_P₂ (fun hB vk => Lvm6.VB.refB (ΦU hB) vk)

end Lvm6.CompactB
