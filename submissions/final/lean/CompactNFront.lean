-- Short-nonce Shape-B extractor, front half (`CompactN`): the offset map from the raw proof to the short proof's plain
-- runs, the tape lemmas (`tape_word_eq_of_frontN`, `tape_nonce`), the block that writes the trailers (`nvIR`: each
-- short nonce read out of its packed tape word into the cell `nvB + p`), the chain's table and `chainBN_sem`.
import CompactNTab
import CompactNChain
import CompactBCert

set_option autoImplicit false

namespace Lvm6.CompactN

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB descB descOkGB sizeIR_descB_FDep witOfB
  RowsDB FrontSegB frontHeapB pick6_eq_decDB BackB HeapHoldsB NDB)
open Lvm6.CompactB (regions frontBytes payloadBytes)

/-! ## A nonce out of its packed word -/

theorem ofLE_drop (l : List UInt8) : ∀ r, ofLE (l.drop r) = ofLE l / 256 ^ r := by
  induction l with
  | nil => intro r; simp [ofLE]
  | cons d ds ih =>
    intro r
    cases r with
    | zero => simp
    | succ r =>
      rw [List.drop_succ_cons, ih r, ofLE_cons, Nat.pow_succ, Nat.mul_comm (256 ^ r) 256, ← Nat.div_div_eq_div_mul]
      congr 1
      have := d.toNat_lt
      omega

theorem ofLE_take_mod (l : List UInt8) : ∀ w, ofLE (l.take w) = ofLE l % 256 ^ w := by
  induction l with
  | nil => intro w; simp [ofLE]
  | cons d ds ih =>
    intro w
    cases w with
    | zero => simp [ofLE, Nat.mod_one]
    | succ w =>
      rw [List.take_succ_cons, ofLE_cons, ofLE_cons, ih w, Nat.pow_succ, Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]
      have := d.toNat_lt
      have h1 : (d.toNat + 256 * ofLE ds) % 256 = d.toNat := by omega
      have h2 : (d.toNat + 256 * ofLE ds) / 256 = ofLE ds := by omega
      rw [h1, h2]

theorem ofLE_append_zeros (l : List UInt8) (k : ℕ) : ofLE (l ++ List.replicate k 0) = ofLE l := by
  induction l with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => rw [List.nil_append] at ih ⊢; rw [List.replicate_succ, ofLE_cons, ih]; simp [ofLE]
  | cons d ds ih => rw [List.cons_append, ofLE_cons, ofLE_cons, ih]

/-- **A nonce read out of its packed word**: bytes `r … r + w − 1` of an 8-byte word, by a left and a right shift. -/
theorem shl_shr_ofLE (B : List UInt8) (hB : B.length = 8) {r w : ℕ} (hw : 1 ≤ w) (hrw : r + w ≤ 8) :
    XOp.shr.eval (XOp.shl.eval (toWord (ofLE B)) (toWord (64 - 8 * (r + w)))) (toWord (64 - 8 * w)) =
      toWord (ofLE ((B.drop r).take w)) := by
  have hN : ofLE B < 2 ^ 64 := by
    have := ofLE_lt B
    rw [hB] at this
    exact lt_of_lt_of_le this (by norm_num)
  have hR : ofLE ((B.drop r).take w) < 2 ^ 64 := by
    have := ofLE_lt ((B.drop r).take w)
    have hl : ((B.drop r).take w).length ≤ 8 := by simp [List.length_take, List.length_drop, hB]
    exact lt_of_lt_of_le this (le_trans (Nat.pow_le_pow_right (by norm_num) hl) (by norm_num))
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, toWord, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hR, ofLE_take_mod, ofLE_drop]
  have ea : (64 - 8 * (r + w)) % 2 ^ 64 % 64 = 64 - 8 * (r + w) := by omega
  have eb : (64 - 8 * w) % 2 ^ 64 % 64 = 64 - 8 * w := by omega
  rw [ea, eb]
  have e64 : (2 : ℕ) ^ 64 = 2 ^ (8 * (r + w)) * 2 ^ (64 - 8 * (r + w)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have eb2 : (2 : ℕ) ^ (64 - 8 * w) = 2 ^ (64 - 8 * (r + w)) * 2 ^ (8 * r) := by
    rw [← Nat.pow_add]; congr 1; omega
  have erw : (2 : ℕ) ^ (8 * (r + w)) = 2 ^ (8 * r) * 2 ^ (8 * w) := by
    rw [← Nat.pow_add]; congr 1; omega
  have p8 : ∀ k : ℕ, (256 : ℕ) ^ k = 2 ^ (8 * k) := fun k => by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← Nat.pow_mul]
  rw [e64, Nat.mul_mod_mul_right, eb2, Nat.mul_comm (ofLE B % _) _,
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _), erw, Nat.mod_mul_right_div_self, p8, p8]


/-! ## Offset mapping from raw `P17B` (`pzB`) to the short proof's plain runs (`W`) -/

/-- The plain run that holds raw offset `off`. -/
def findR (off : Nat) : Option (Nat × Nat × Nat) :=
  regionsNL.find? fun r => decide (r.1 ≤ off ∧ off < r.2.1)

/-- Map a raw `P17B` byte offset in a plain run to its offset in the short proof. -/
def mapRawOffN (off : Nat) : Nat :=
  match findR off with
  | some r => r.2.2 + (off - r.1)
  | none => off

/-- True when `[off, off + size)` lies inside the plain run that holds `off`, with `off` and `size` 8-byte aligned. -/
def inRegion8N (off size : Nat) : Bool :=
  match findR off with
  | some r => decide (off + size ≤ r.2.1 ∧ off % 8 = 0 ∧ size % 8 = 0)
  | none => false

theorem regionsN_facts :
    regionsNL.all (fun r => decide (r.1 % 8 = 0) && decide (r.2.2 % 8 = 0) && decide (r.1 ≤ r.2.1) &&
      decide (r.2.1 ≤ pzB) && decide (r.2.2 + (r.2.1 - r.1) ≤ wBytes)) = true := by
  decide +kernel

theorem noncesN_facts :
    noncesNL.all (fun n => decide (n.1 % 8 = 0) && decide (n.1 + 8 ≤ pzB) && decide (1 ≤ n.2.2) &&
      decide (n.2.1 % 8 + n.2.2 ≤ 8) && decide (8 * (n.2.1 / 8) + 8 ≤ frontN)) = true := by
  decide +kernel

theorem mapRawOffN_le (off : Nat) : mapRawOffN off ≤ max off wBytes := by
  unfold mapRawOffN
  cases hf : findR off with
  | none => exact le_max_left _ _
  | some r =>
    dsimp only
    unfold findR at hf
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have hfa := List.all_eq_true.mp regionsN_facts r hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
    exact le_trans (by omega) (le_max_right _ _)

/-- Region-mapping spec for a positive-size slice `[off, off + size)` inside one plain run. -/
theorem mapRawOffN_spec_pos {off size : Nat} (h : inRegion8N off size = true) (hpos : 0 < size) :
    ∃ r ∈ regionsN, r.1 ≤ off ∧ off + size ≤ r.2.1 ∧ off % 8 = 0 ∧ size % 8 = 0 ∧
      mapRawOffN off = r.2.2 + (off - r.1) ∧ mapRawOffN off % 8 = 0 ∧
      mapRawOffN off + size ≤ wBytes := by
  unfold inRegion8N at h
  cases hf : findR off with
  | none => rw [hf] at h; cases h
  | some r =>
    rw [hf] at h
    simp only [decide_eq_true_eq] at h
    have hmap : mapRawOffN off = r.2.2 + (off - r.1) := by unfold mapRawOffN; rw [hf]
    unfold findR at hf
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have hfa := List.all_eq_true.mp regionsN_facts r hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
    obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := hfa
    exact ⟨r, regionsN_eq ▸ hmem, hp.1, h.1, h.2.1, h.2.2, hmap, by rw [hmap]; omega, by rw [hmap]; omega⟩

/-! ## Short proof to raw extraction bridge -/

theorem extract_eq_of_frontN {π raw : Proof} (hM : ShortMatches π raw) {off size : Nat}
    (hreg : inRegion8N off size = true) (hpos : 0 < size) :
    π.extract (mapRawOffN off) (mapRawOffN off + size) = raw.extract off (off + size) := by
  obtain ⟨r, hmem, h1, h2, -, -, hmap, -, hfb⟩ := mapRawOffN_spec_pos hreg hpos
  have hfa := List.all_eq_true.mp regionsN_facts r (regionsN_eq ▸ hmem)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := hfa
  have heq := hM.2.2.1 r hmem
  have hL := Lvm6.CompactB.ByteArray.extract_extract raw r.1 (off - r.1) r.2.1 size (by omega)
    (by rw [hM.2.1]; exact f4)
  have hR := Lvm6.CompactB.ByteArray.extract_extract π r.2.2 (off - r.1) (r.2.2 + (r.2.1 - r.1)) size (by omega)
    (by rw [hM.1]; simp only [pzBN, frontN, wBytes, naBytes, payloadBytes] at f5 ⊢; omega)
  rw [heq, hR] at hL
  have e : r.1 + (off - r.1) = off := by omega
  rw [e] at hL
  rw [hmap, hL]

theorem tape_word_eq_of_frontN {c : Digest} {π raw : Proof} {L : Log} (hM : ShortMatches π raw)
    {off size : Nat} (hreg : inRegion8N off size = true) (hpos : 0 < size)
    {k : Nat} (hk : 8 * k < size) :
    (extractorInput c π L).toArray.getD (5 + mapRawOffN off / 8 + k) 0 =
      (extractorInput c raw L).toArray.getD (5 + off / 8 + k) 0 := by
  obtain ⟨r, hmem, h1, h2, ho8, hs8, hmap, hm8, hfb⟩ := mapRawOffN_spec_pos hreg hpos
  have hfa := List.all_eq_true.mp regionsN_facts r (regionsN_eq ▸ hmem)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
  have hstop : r.2.1 ≤ pzB := hfa.1.2
  have hex := extract_eq_of_frontN hM hreg hpos
  have hπ : π.size = pzBN := hM.1
  have hszR : raw.size = pzB := hM.2.1
  have hwN : wBytes ≤ pzBN := by decide
  have ha1 : mapRawOffN off = 8 * (mapRawOffN off / 8) := by omega
  have ha2 : off = 8 * (off / 8) := by omega
  have hn : size = 8 * (size / 8) := by omega
  have hπ1 : (extractorInput c π L).toArray.getD (5 + mapRawOffN off / 8 + k) 0 =
      (packBytes (π.extract (mapRawOffN off) (mapRawOffN off + size)).data.toList).getD k 0 := by
    rw [getD_toArray, show 5 + mapRawOffN off / 8 + k = 5 + (mapRawOffN off / 8 + k) by omega,
        tape_getD_proof c π L (by rw [hπ]; omega), ← List.getD_eq_getElem _ 0]
    have he := extract_words π (a := mapRawOffN off / 8) (n := size / 8) (j := k)
      (by rw [hπ]; omega) (by omega)
    rw [← ha1, ← hn] at he
    exact he.symm
  have hr1 : (extractorInput c raw L).toArray.getD (5 + off / 8 + k) 0 =
      (packBytes (raw.extract off (off + size)).data.toList).getD k 0 := by
    rw [getD_toArray, show 5 + off / 8 + k = 5 + (off / 8 + k) by omega,
        tape_getD_proof c raw L (by rw [hszR]; omega), ← List.getD_eq_getElem _ 0]
    have he := extract_words raw (a := off / 8) (n := size / 8) (j := k)
      (by rw [hszR]; omega) (by omega)
    rw [← ha2, ← hn] at he
    exact he.symm
  rw [hπ1, hr1, hex]

/-- A tape word of a proof: its 8 packed bytes. -/
theorem tape_word_bytes (c : Digest) (π : Proof) (L : Log) {q : Nat} (hq : 8 * q + 8 ≤ π.size) :
    (extractorInput c π L).toArray.getD (5 + q) 0 = toWord (ofLE ((π.data.toList.drop (8 * q)).take 8)) := by
  rw [getD_toArray, tape_getD_proof c π L (by omega)]
  simp [packBytes]

/-- **A short nonce on the tape**: its packed word, shifted left and right, is the raw proof's nonce word. -/
theorem tape_nonce {c : Digest} {π raw : Proof} {L : Log} (hM : ShortMatches π raw)
    {n : Nat × Nat × Nat} (hn : n ∈ noncesN) :
    XOp.shr.eval (XOp.shl.eval ((extractorInput c π L).toArray.getD (5 + n.2.1 / 8) 0)
        (toWord (64 - 8 * (n.2.1 % 8 + n.2.2)))) (toWord (64 - 8 * n.2.2)) =
      (extractorInput c raw L).toArray.getD (5 + n.1 / 8) 0 := by
  have hfa := List.all_eq_true.mp noncesN_facts n (noncesN_eq ▸ hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := hfa
  have hπ : π.size = pzBN := hM.1
  have hszR : raw.size = pzB := hM.2.1
  have hfN : frontN ≤ pzBN := by decide
  have heq := hM.2.2.2 n hn
  rw [tape_word_bytes c π L (by rw [hπ]; omega), tape_word_bytes c raw L (by rw [hszR]; omega),
    shl_shr_ofLE _ (by rw [List.length_take, List.length_drop, Array.length_toList]
                       have : π.data.size = π.size := rfl
                       omega) f3 f4]
  congr 1
  have e8 : 8 * (n.1 / 8) = n.1 := by omega
  have hraw : (raw.data.toList.drop n.1).take 8 = (raw.extract n.1 (n.1 + 8)).data.toList := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    congr 1; omega
  have hpi : List.take n.2.2 (List.drop (n.2.1 % 8) (List.take 8 (List.drop (8 * (n.2.1 / 8)) π.data.toList))) =
      (π.extract n.2.1 (n.2.1 + n.2.2)).data.toList := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    rw [List.drop_take, List.take_take, List.drop_drop,
      show 8 * (n.2.1 / 8) + n.2.1 % 8 = n.2.1 by omega,
      show min n.2.2 (8 - n.2.1 % 8) = n.2.1 + n.2.2 - n.2.1 by omega]
  rw [e8, hraw, heq, hpi, ByteArray.data_append, Array.toList_append]
  show _ = ofLE (_ ++ (Array.replicate (8 - n.2.2) (0 : UInt8)).toList)
  rw [Array.toList_replicate, ofLE_append_zeros]

/-! ## The trailers: each short nonce out of its packed tape word -/

/-- One trailer `(dst, n, a, b)`: `M[dst] := (tape word n <<< a) >>> b`. -/
def nv1IR (e : ℕ × ℕ × ℕ × ℕ) : XIR :=
  .seq (.blk [.const rAd4 (toWord e.2.1)]) (.seq (.input rE rAd4)
    (.seq (.blk [.const rKd (toWord e.2.2.1), .op .shl rE rE rKd, .const rKd (toWord e.2.2.2),
        .op .shr rE rE rKd, .const rAd4 (toWord e.1)]) (.store rAd4 rE)))

/-- The trailers in order. -/
def nvIR : List (ℕ × ℕ × ℕ × ℕ) → XIR
  | [] => .blk []
  | e :: es => .seq (nv1IR e) (nvIR es)

/-- The value a trailer block writes. -/
def nvV (I : Array Word) (e : ℕ × ℕ × ℕ × ℕ) : Word :=
  XOp.shr.eval (XOp.shl.eval (I.getD e.2.1 0) (toWord e.2.2.1)) (toWord e.2.2.2)

/-- A trailer's destination is a heap cell in `[lo, hi)` and its tape word is addressable. -/
def nvOK (lo hi : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (regs ≤ lo) && decide (lo ≤ e.1) && decide (e.1 < hi) && decide (hi ≤ 2 ^ 64) && decide (e.2.1 < 2 ^ 64)

theorem wf_nv1IR (e : ℕ × ℕ × ℕ × ℕ) : WF (nv1IR e) := by
  simp +decide [nv1IR, WF, Prim.dst, rAd4, rKd, rE, cTmp]

theorem wf_nvIR : ∀ tab, WF (nvIR tab)
  | [] => by simp [nvIR, WF]
  | e :: es => ⟨wf_nv1IR e, wf_nvIR es⟩

theorem noLoopT_nvIR : ∀ tab, NoLoopT (nvIR tab)
  | [] => trivial
  | _ :: es => ⟨by simp [nv1IR, NoLoopT], noLoopT_nvIR es⟩

theorem hasOut_nvIR : ∀ tab, hasOut (nvIR tab) = false
  | [] => rfl
  | _ :: es => by simp [nvIR, nv1IR, hasOut, hasOut_nvIR es]

theorem outs_nvIR (t : ℕ) : ∀ tab, outs (nvIR tab) t = 0
  | [] => rfl
  | _ :: es => by simp [nvIR, nv1IR, outs, outs_nvIR t es]

theorem nv1_consts (e : ℕ × ℕ × ℕ × ℕ) (t : ℕ) :
    cost (nv1IR e) t = cost (nv1IR (0, 0, 0, 0)) 0 ∧ sizeIR (nv1IR e) = sizeIR (nv1IR (0, 0, 0, 0)) := ⟨rfl, rfl⟩

theorem nv1_bounds : cost (nv1IR (0, 0, 0, 0)) 0 ≤ 24 ∧ sizeIR (nv1IR (0, 0, 0, 0)) ≤ 24 ∧
    cost (XIR.blk []) 0 ≤ 4 ∧ sizeIR (XIR.blk []) ≤ 4 := by
  decide

/-- **The trailers' cost**: at most `25` steps each, plus `4`. -/
theorem cost_nvIR (t : ℕ) : ∀ tab, cost (nvIR tab) t ≤ 25 * tab.length + 4
  | [] => nv1_bounds.2.2.1
  | e :: es => by
    have h1 := cost_nvIR t es
    have h2 := nv1_bounds.1
    simp only [nvIR, cost, (nv1_consts e t).1, List.length_cons]
    omega

/-- **The trailers' size**: at most `25` statements each, plus `4`. -/
theorem sizeIR_nvIR : ∀ tab, sizeIR (nvIR tab) ≤ 25 * tab.length + 4
  | [] => nv1_bounds.2.2.2
  | e :: es => by
    have h1 := sizeIR_nvIR es
    have h2 := nv1_bounds.2.1
    simp only [nvIR, sizeIR, (nv1_consts e 0).2, List.length_cons]
    omega

/-- **One trailer**: the destination gets `nvV`, every other cell `≥ regs` is kept. -/
theorem nv1IR_sem (I : Array Word) (s : St) (hM : Inv s.M) (e : ℕ × ℕ × ℕ × ℕ) (hd : regs ≤ e.1)
    (hds : e.1 < s.M.size) (hd64 : e.1 < 2 ^ 64) (hs64 : e.2.1 < 2 ^ 64) :
    (∀ y, regs ≤ y → rd (semXIR I (nv1IR e) s).M y = if y = e.1 then nvV I e else rd s.M y) ∧
    Inv (semXIR I (nv1IR e) s).M ∧ (semXIR I (nv1IR e) s).o = s.o ∧
    (semXIR I (nv1IR e) s).M.size = s.M.size := by
  refine ⟨fun y hy => ?_, inv_sem I (wf_nv1IR e) hM, sem_o I _ s rfl, size_sem ..⟩
  have hs := hM.1
  simp only [regs] at hs
  rcases e with ⟨dst, n, a, b⟩
  simp only at hd hds hd64 hs64 ⊢
  rw [nv1IR, semXIR_seq, semXIR_seq, semXIR_seq]
  have w1 : WF (XIR.blk [.const rAd4 (toWord n)]) := by simp +decide [WF, Prim.dst, rAd4]
  have hM1 := inv_sem I w1 hM
  have z1 := size_sem I (XIR.blk [.const rAd4 (toWord n)]) s
  have a1 : rd (semXIR I (XIR.blk [.const rAd4 (toWord n)]) s).M rAd4 = toWord n := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rAd4]; omega)]
  have hh1 := hframe I (XIR.blk [.const rAd4 (toWord n)]) s (by simp +decide [Lo, Prim.dst, regs, rAd4])
  generalize semXIR I (XIR.blk [.const rAd4 (toWord n)]) s = s1 at hM1 z1 a1 hh1
  have hM2 := inv_sem I (P := .input rE rAd4) (by simp +decide [WF, rE]) hM1
  have z2 := size_sem I (XIR.input rE rAd4) s1
  have a2 : rd (semXIR I (XIR.input rE rAd4) s1).M rE = I.getD n 0 := by
    simp only [semXIR]
    rw [rd_set_self (by rw [z1]; simp only [rE]; omega), a1, toNat_toWord hs64]
  have hh2 := hframe I (XIR.input rE rAd4) s1 (by simp +decide [Lo, regs, rE])
  generalize semXIR I (XIR.input rE rAd4) s1 = s2 at hM2 z2 a2 hh2
  have hs2' := hM2.1
  simp only [regs] at hs2'
  have w3 : WF (XIR.blk [.const rKd (toWord a), .op .shl rE rE rKd, .const rKd (toWord b),
      .op .shr rE rE rKd, .const rAd4 (toWord dst)]) := by simp +decide [WF, Prim.dst, rKd, rE, rAd4]
  have hM3 := inv_sem I w3 hM2
  have z3 := size_sem I (XIR.blk [.const rKd (toWord a), .op .shl rE rE rKd, .const rKd (toWord b),
      .op .shr rE rE rKd, .const rAd4 (toWord dst)]) s2
  have a3 : rd (semXIR I (XIR.blk [.const rKd (toWord a), .op .shl rE rE rKd, .const rKd (toWord b),
      .op .shr rE rE rKd, .const rAd4 (toWord dst)]) s2).M rAd4 = toWord dst := by
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
      runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
  have e3 : rd (semXIR I (XIR.blk [.const rKd (toWord a), .op .shl rE rE rKd, .const rKd (toWord b),
      .op .shr rE rE rKd, .const rAd4 (toWord dst)]) s2).M rE = nvV I (dst, n, a, b) := by
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
      runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
    rw [a2]; rfl
  have hh3 := hframe I (XIR.blk [.const rKd (toWord a), .op .shl rE rE rKd, .const rKd (toWord b),
      .op .shr rE rE rKd, .const rAd4 (toWord dst)]) s2 (by simp +decide [Lo, Prim.dst, regs, rKd, rE, rAd4])
  generalize semXIR I (XIR.blk [.const rKd (toWord a), .op .shl rE rE rKd, .const rKd (toWord b),
      .op .shr rE rE rKd, .const rAd4 (toWord dst)]) s2 = s3 at hM3 z3 a3 e3 hh3
  have hst : semXIR I (XIR.store rAd4 rE) s3 = ⟨storeM s3.M rAd4 rE, s3.o⟩ := rfl
  rw [hst]
  have hyT : y ≠ cTmp := by simp only [regs, cTmp] at hy ⊢; omega
  rw [rd_storeM hM3 a3 hd hd64 (by rw [z3, z2, z1]; exact hds) (by decide) (by decide) hyT]
  split_ifs with hyd
  · exact e3
  · rw [hh3 y hy, hh2 y hy, hh1 y hy]

/-- **The trailers**: distinct destinations in `[lo, hi)`. -/
theorem nvIR_sem (I : Array Word) (lo hi : ℕ) :
    ∀ (tab : List (ℕ × ℕ × ℕ × ℕ)) (s : St), Inv s.M → hi ≤ s.M.size → tab.all (nvOK lo hi) = true →
      (tab.map fun e => e.1).Nodup →
      (∀ e ∈ tab, rd (semXIR I (nvIR tab) s).M e.1 = nvV I e) ∧
      (∀ y, regs ≤ y → y ∉ tab.map (fun e => e.1) → rd (semXIR I (nvIR tab) s).M y = rd s.M y) ∧
      Inv (semXIR I (nvIR tab) s).M ∧ (semXIR I (nvIR tab) s).o = s.o ∧
      (semXIR I (nvIR tab) s).M.size = s.M.size
  | [], s, hM, _, _, _ =>
    ⟨fun e he => absurd he (by simp), fun y _ _ => by simp [nvIR, semXIR, runPrims], by
      simpa [nvIR, semXIR, runPrims] using hM, by simp [nvIR, semXIR], by simp [nvIR, semXIR, runPrims]⟩
  | e :: es, s, hM, hhi, hok, hnd => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨he, hes⟩ := hok
    have he' := he
    simp only [nvOK, Bool.and_eq_true, decide_eq_true_eq] at he'
    obtain ⟨⟨⟨⟨hlo, hld⟩, hdh⟩, hh64⟩, hs64⟩ := he'
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnin, hnd⟩ := hnd
    obtain ⟨c1, c2, c3, c4⟩ := nv1IR_sem I s hM e (by omega) (by omega) (by omega) hs64
    rw [nvIR, semXIR_seq]
    obtain ⟨r1, r2, r3, r4, r5⟩ := nvIR_sem I lo hi es _ c2 (by rw [c4]; exact hhi) hes hnd
    refine ⟨fun e' he' => ?_, fun y hy hy' => ?_, r3, by rw [r4, c3], by rw [r5, c4]⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · rw [r2 _ (by omega) hnin, c1 _ (by omega), if_pos rfl]
      · exact r1 e' he'
    · simp only [List.map_cons, List.mem_cons, not_or] at hy'
      rw [r2 y hy hy'.2, c1 y hy, if_neg hy'.1]

/-! ## The chain's table and trailers at the short proof -/

/-- The tape word of the log count on a `pzBN`-byte proof (`posL pzBN = 14,152`). -/
def pLBN : Nat := 14152

theorem pLBN_eq : pLBN = posL pzBN := rfl

/-- The short nonce that ends the message `(off, len)`, if any: `(short offset, width)`. -/
def trailerOf (m : Nat × Nat) : Option (Nat × Nat) :=
  (noncesNL.find? fun n => decide (8 ≤ m.2) && (n.1 + 8 == m.1 + m.2)).map fun n => (n.2.1, n.2.2)

/-- The trailer's word index of a message: after its state and its plain words; `2^63` without a trailer. -/
def trIdx (m : Nat × Nat) : Nat :=
  match trailerOf m with
  | some _ => 4 + (m.2 - 8) / 8
  | none => 2 ^ 63

/-- Short chain table entry: the query's length, the tape word of the message's plain words, the trailer's index. -/
def tabEntBN (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, toWord (2 ^ 63), 0]
  else [toWord (32 + (msgB p).2), toWord (5 + mapRawOffN (msgB p).1 / 8), toWord (trIdx (msgB p)), 0]

def tabBN : List Word := (List.range (nChB + 1)).flatMap tabEntBN

/-- Position `p`'s trailer block: its nonce from tape word `5 + pos / 8` into the cell `nvB + p`. -/
def nvEnt (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if p = 0 then none
  else (trailerOf (msgB p)).map fun t => (N.nvB + p, 5 + t.1 / 8, 64 - 8 * (t.1 % 8 + t.2), 64 - 8 * t.2)

/-- The trailers of the chain. -/
def nvTabBN : List (Nat × Nat × Nat × Nat) := (List.range nChB).filterMap nvEnt

def chainBN : XIR := N.chainIR pLBN nChB tabBN sd6

/-- A message is laid out for the scan: its plain words in one plain run (none for a nonce alone). -/
def msgOKN (m : Nat × Nat) : Bool :=
  match trailerOf m with
  | some _ => decide (8 ≤ m.2) && (decide (m.2 = 8) || inRegion8N m.1 (m.2 - 8))
  | none => decide (m.2 = 0) || inRegion8N m.1 m.2

theorem msgsB_okN : msgsB.all msgOKN = true := by
  decide +kernel

theorem nvTabBN_facts :
    nvTabBN.all (nvOK N.nvB (N.nvB + 1024)) = true ∧ sortedLt (nvTabBN.map fun e => e.1) = true ∧
      nvTabBN.length = 518 := by
  decide +kernel

theorem tabEntBN_length (p : Nat) : (tabEntBN p).length = 4 := by unfold tabEntBN; split <;> rfl

theorem tabBN_length : tabBN.length = 4 * (nChB + 1) := by
  have h : ∀ n : Nat, ((List.range n).flatMap tabEntBN).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    have e : ∀ p, (tabEntBN p).length = 4 := tabEntBN_length
    simp only [e, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

theorem tabBN_getD {p k : Nat} (hp : p ≤ nChB) (hk : k < 4) :
    tabBN.getD (4 * p + k) 0 = (tabEntBN p).getD k 0 :=
  getD_flatMap4 tabEntBN tabEntBN_length _ p k (by omega) hk

/-- A word of a raw message is the raw proof's tape word. -/
theorem raw_msg_word (c : Digest) (raw : Proof) (L : Log) {off len k : Nat} (ho : off % 8 = 0)
    (hl : len % 8 = 0) (hol : off + len ≤ raw.size) (hk : 8 * k < len) :
    (packBytes (raw.extract off (off + len)).data.toList).getD k 0 =
      (extractorInput c raw L).toArray.getD (5 + off / 8 + k) 0 := by
  obtain ⟨a, ha⟩ : ∃ a, off = 8 * a := ⟨off / 8, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, len = 8 * n := ⟨len / 8, by omega⟩
  subst ha hn
  rw [getD_toArray, show 5 + 8 * a / 8 + k = 5 + (a + k) by omega,
    tape_getD_proof c raw L (by omega), ← List.getD_eq_getElem _ 0, extract_words raw hol (by omega)]

/-- **The short table realises the raw chain's targets** once the trailers are in their cells. -/
theorem tabWBN (c : Digest) (π raw : Proof) (L : Log) (hM : ShortMatches π raw) (M : Mem)
    (hnv : ∀ e ∈ nvTabBN, rd M e.1 = nvV (extractorInput c π L).toArray e) :
    N.TabW (extractorInput c π L).toArray (XB.fsQB raw) nChB tabBN M := by
  have hok := chainOKB
  have hrs : raw.size = pzB := hM.2.1
  refine ⟨tabBN_length, ?_, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · have := tabBN_getD (p := 0) (k := 2) (Nat.zero_le _) (by norm_num)
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [this]
    decide
  · rw [tabBN_getD hpN (by norm_num), tabEntBN, if_neg (by omega)]
    show (toWord (5 + mapRawOffN (msgB p).1 / 8)).toNat < 2 ^ 62
    have hm := mapRawOffN_le (msgB p).1
    have hoff : (msgB p).1 ≤ pzB := by
      by_cases hp : p < nChB
      · have := (XB.msgB_ok hok hp0 hp).2.2.1; omega
      · have hp' : p - 1 = msgsB.length := by simp only [nChB] at hp hpN; omega
        rw [msgB, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hb : mapRawOffN (msgB p).1 ≤ pzB := le_trans hm (max_le hoff (by decide))
    rw [toNat_toWord (by unfold pzB at hb; omega)]; unfold pzB at hb; omega
  · obtain ⟨ho, hl, hol, hq⟩ := XB.msgB_ok hok hp0 hpN'
    have hlm : p - 1 < msgsB.length := by simp only [nChB] at hpN'; omega
    have hmk : msgOKN (msgB p) = true := by
      have ha := List.all_eq_true.mp msgsB_okN _ (List.getElem_mem hlm)
      rw [msgB, List.getD_eq_getElem _ _ hlm]
      exact ha
    have e0 := tabBN_getD hpN (k := 0) (by norm_num)
    have e1 := tabBN_getD hpN (k := 1) (by norm_num)
    have e2 := tabBN_getD hpN (k := 2) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, e2, tabEntBN, if_neg (by omega)]
    have hz : (XB.fsQB raw p d).size = 32 + (msgB p).2 := by
      rw [XB.fsQB, if_neg (by omega), ByteArray.size_append, extract_size raw (by rw [hrs]; omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [XB.fsQB_data p hp0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if toWord j = toWord (trIdx (msgB p)) then rd M (N.nvB + p)
      else if j < 4 then _ else (extractorInput c π L).toArray.getD
        ((toWord (5 + mapRawOffN (msgB p).1 / 8)).toNat + (j - 4)) 0
    have hmo : mapRawOffN (msgB p).1 ≤ pzB := le_trans (mapRawOffN_le _) (max_le (by omega) (by decide))
    have hpz : pzB < 2 ^ 32 := hok.2.2
    rw [toNat_toWord (by omega)]
    unfold trIdx msgOKN at *
    cases htr : trailerOf (msgB p) with
    | none =>
      rw [htr] at hmk
      dsimp only at hmk ⊢
      have hne : ¬ toWord j = toWord (2 ^ 63) := fun h => by
        have := toWord_inj_lt (a := j) (b := 2 ^ 63) (by omega) (by norm_num) h
        omega
      rw [if_neg hne]
      by_cases h4 : j < 4
      · rw [if_pos h4, if_pos h4]
      · rw [if_neg h4, if_neg h4]
        have hpos : 0 < (msgB p).2 := by omega
        have hreg : inRegion8N (msgB p).1 (msgB p).2 = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmk
          exact hmk.resolve_left (by omega)
        rw [tape_word_eq_of_frontN hM hreg hpos (k := j - 4) (by omega),
          raw_msg_word c raw L ho hl (by rw [hrs]; exact hol) (by omega)]
    | some t =>
      rw [htr] at hmk
      dsimp only at hmk ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmk
      obtain ⟨h8, hpl⟩ := hmk
      by_cases hjt : j = 4 + ((msgB p).2 - 8) / 8
      · have h4 : ¬ j < 4 := by omega
        rw [if_pos (show toWord j = toWord (4 + ((msgB p).2 - 8) / 8) by rw [hjt]), if_neg h4]
        -- the trailer's cell holds the nonce read off the short tape
        have he : (N.nvB + p, 5 + t.1 / 8, 64 - 8 * (t.1 % 8 + t.2), 64 - 8 * t.2) ∈ nvTabBN :=
          List.mem_filterMap.mpr ⟨p, List.mem_range.mpr hpN', by rw [nvEnt, if_neg (by omega), htr]; rfl⟩
        rw [hnv _ he]
        unfold trailerOf at htr
        obtain ⟨n, hfn, hnt⟩ := Option.map_eq_some_iff.mp htr
        have hn : n ∈ noncesN := noncesN_eq ▸ List.mem_of_find?_eq_some hfn
        have hpn := List.find?_some hfn
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpn
        have h1 : n.2.1 = t.1 := congrArg Prod.fst hnt
        have h2 : n.2.2 = t.2 := congrArg Prod.snd hnt
        have htn := tape_nonce (c := c) (L := L) hM hn
        rw [h1, h2] at htn
        show _ = XOp.shr.eval (XOp.shl.eval ((extractorInput c π L).toArray.getD (5 + t.1 / 8) 0)
          (toWord (64 - 8 * (t.1 % 8 + t.2)))) (toWord (64 - 8 * t.2))
        have hidx : 5 + (msgB p).1 / 8 + (j - 4) = 5 + n.1 / 8 := by omega
        rw [htn, raw_msg_word c raw L ho hl (by rw [hrs]; exact hol) (by omega), hidx]
      · have hne' : ¬ toWord j = toWord (4 + ((msgB p).2 - 8) / 8) := fun h =>
          hjt (toWord_inj_lt (a := j) (b := 4 + ((msgB p).2 - 8) / 8) (by omega) (by omega) h)
        rw [if_neg hne']
        by_cases h4 : j < 4
        · rw [if_pos h4, if_pos h4]
        · rw [if_neg h4, if_neg h4]
          have hne : (msgB p).2 ≠ 8 := by omega
          have hreg : inRegion8N (msgB p).1 ((msgB p).2 - 8) = true := hpl.resolve_left hne
          rw [tape_word_eq_of_frontN hM hreg (by omega) (k := j - 4) (by omega),
            raw_msg_word c raw L ho hl (by rw [hrs]; exact hol) (by omega)]

theorem chainBN_sem (c : Digest) (π raw : Proof) (L : Log) (hM : ShortMatches π raw)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hInv : Inv s.M) (hsz : chEnd ≤ s.M.size)
    (hnv : ∀ e ∈ nvTabBN, rd s.M e.1 = nvV (extractorInput c π L).toArray e) :
    (∀ p < nChB, ∀ a, fmAns (XB.fsQB raw) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray chainBN s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray chainBN s).M y = rd s.M y) := by
  have hT : ∀ p d, 0 < p → stateIn (XB.fsQB raw p d) = some d :=
    fun p d hp0 => XB.stateIn_fsQB chainOKB raw hp0 d
  obtain ⟨-, hans, hheap⟩ := N.chainIR_sem (pL := pLBN) c π L (by rw [hM.1]; rfl) hq ht (N := nChB)
    (by rw [chainOKB.2.1]; norm_num) s (tabWBN c π raw L hM s.M hnv) (seedOK_sd6 _) (st₀ := zeroDL)
    (by rw [XB.fsQB, if_pos rfl]; rfl) hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := nChB) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nChB) (st₀ := zeroDL) (L := L) (T := XB.fsQB raw) hT hS).1
  have hpl : p < (scanC (XB.fsQB raw) nChB zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (XB.fsQB raw) nChB zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [chainBN, hans p hpl m hm, hg]

end Lvm6.CompactN
