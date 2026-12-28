-- Dense front recovery and virtual-tape chain machine for compact Shape B (`ShortFrontB` / `DIET-Wire`).
-- Adapted from `ShortFrontMachine` / `ShortFrontDenseIO` / `ShortFrontChain` / `SmallCapsVirtualTape`
-- for Shape B's 16,520-byte logical front (2,065 words) packed into 14,767 physical bytes.
import ShortFrontBDef
import Lvm6XFront
import PackedBundle0092Part1

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

/-! ## 1. Little-endian byte extraction helpers -/

theorem ofLE_concat (a b : List UInt8) : ofLE (a ++ b) = ofLE a + 256 ^ a.length * ofLE b := by
  induction a with
  | nil => simp [ofLE]
  | cons x a ih =>
    rw [List.cons_append, ofLE_cons, ih, ofLE_cons, List.length_cons, Nat.pow_succ]
    ring

theorem ofLE_split (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs = ofLE (xs.take n) + 256 ^ n * ofLE (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [ofLE_concat, List.length_take, Nat.min_eq_left h]

theorem ofLE_take_mod (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs % 256 ^ n = ofLE (xs.take n) := by
  have small := ofLE_lt (xs.take n)
  rw [List.length_take, Nat.min_eq_left h] at small
  rw [ofLE_split xs n h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

theorem ofLE_drop_div (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs / 256 ^ n = ofLE (xs.drop n) := by
  have small := ofLE_lt (xs.take n)
  rw [List.length_take, Nat.min_eq_left h] at small
  rw [ofLE_split xs n h, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt small, Nat.zero_add]

private theorem pack_word_at (bytes : List UInt8) {w : Nat} (hw : w < (bytes.length + 7) / 8) :
    (packBytes bytes).getD w 0 = toWord (ofLE ((bytes.drop (8 * w)).take 8)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [packBytes_length] using hw)]
  simp [packBytes]

def eightBytes (p : Proof) (offset : Nat) : List UInt8 := (p.data.toList.drop offset).take 8

theorem eightBytes_len (p : Proof) (offset : Nat) (h : offset + 8 ≤ p.size) :
    (eightBytes p offset).length = 8 := by
  unfold eightBytes
  rw [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data, Nat.min_eq_left (by omega)]

theorem physical_word_bits (c : Digest) (p : Proof) (L : Log) (index : Nat)
    (h : index < (p.size + 7) / 8) :
    (extractorInput c p L).toArray.getD (5 + index) 0 =
      toWord (ofLE (eightBytes p (8 * index))) := by
  rw [getD_toArray, tape_getD_proof c p L h, ← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact h)]
  rfl

theorem alignedWord (p : Proof) {j : Nat} (h : 8 * j + 8 ≤ p.size) :
    (packBytes p.data.toList).getD j 0 =
      toWord (ofLE (p.extract (8 * j) (8 * j + 8)).data.toList) := by
  have a := physical_word_bits (default : Digest) p [] j (by omega)
  rw [getD_toArray, tape_getD_proof _ _ _ (by omega), ← List.getD_eq_getElem _ 0] at a
  rw [a]
  simp only [eightBytes, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left]

theorem mask_word_64 (w : Word) : w &&& toWord (2 ^ 64 - 1) = w := by
  rw [show toWord (2 ^ 64 - 1) = BitVec.allOnes 64 by decide]
  exact BitVec.and_allOnes

/-- Arithmetic performed by the dense-prefix word recovery for an `(arg, width)` slot (`width = 65` is constant `arg`). -/
def restoredValue (I : Array Word) (bitOff bitWidth : Nat) : Word :=
  if bitWidth = 65 then toWord bitOff
  else if bitWidth = 0 then 0
  else
    let first := I.getD (5 + bitOff / 64) 0
    let off := bitOff % 64
    let joined := if off = 0 then first
      else (first >>> off) + (I.getD (5 + bitOff / 64 + 1) 0 <<< (64 - off))
    joined &&& toWord (2 ^ bitWidth - 1)

theorem ofLE_putLE64 (v : Nat) :
    ofLE (putLE64 v).data.toList = v % 2 ^ 64 := by
  have hu8 (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
    change (BitVec.ofNat 8 n).toNat = n % 256
    rw [BitVec.toNat_ofNat]
  unfold putLE64
  change ofLE [UInt8.ofNat v, UInt8.ofNat (v / 2 ^ 8), UInt8.ofNat (v / 2 ^ 16), UInt8.ofNat (v / 2 ^ 24),
     UInt8.ofNat (v / 2 ^ 32), UInt8.ofNat (v / 2 ^ 40), UInt8.ofNat (v / 2 ^ 48), UInt8.ofNat (v / 2 ^ 56)] = _
  simp only [ofLE, List.foldr, hu8]
  omega

theorem ofLE_eightBytes_eq_getLE64Nat (p : Proof) (off : Nat) (h : off + 8 ≤ p.size) :
    ofLE (eightBytes p off) = getLE64Nat p off := by
  have hb (k : Nat) (hk : k < 8) :
      byteNatD p (off + k) = (p.data.toList[off + k]'(by rw [Array.length_toList, ByteArray.size_data]; omega)).toNat := by
    unfold byteNatD
    rw [dite_eq_left (by omega)]
    rfl
  have hlen : (eightBytes p off).length = 8 := eightBytes_len p off h
  have hget (k : Nat) (hk : k < 8) :
      (eightBytes p off)[k]'(by omega) =
        p.data.toList[off + k]'(by rw [Array.length_toList, ByteArray.size_data]; omega) := by
    simp [eightBytes, List.getElem_take, List.getElem_drop]
  match hlist : eightBytes p off with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    have hbEq (k : Nat) (hk : k < 8) :
        ([b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa [hlist] using hk)).toNat = byteNatD p (off + k) := by
      rw [hb k hk, ← hget k hk]
      simp only [hlist]
    have e0 := hbEq 0 (by decide); have e1 := hbEq 1 (by decide)
    have e2 := hbEq 2 (by decide); have e3 := hbEq 3 (by decide)
    have e4 := hbEq 4 (by decide); have e5 := hbEq 5 (by decide)
    have e6 := hbEq 6 (by decide); have e7 := hbEq 7 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7
    unfold getLE64Nat
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
    simp only [ofLE, List.foldr]
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [hlist] at hlen

theorem restored_slot_bits (c : Digest) (p : Proof) (L : Log)
    (hsz : shortFrontBytes + 16 ≤ p.size)
    (bitOff bitWidth : Nat)
    (hvalid : (bitWidth = 65 ∧ bitOff < 2 ^ 64) ∨ (bitWidth ≤ 64 ∧ bitOff + bitWidth ≤ 8 * shortFrontBytes)) :
    restoredValue (extractorInput c p L).toArray bitOff bitWidth =
      toWord (ofLE (inflateWord p (bitOff, bitWidth)).data.toList) := by
  unfold inflateWord
  rcases hvalid with ⟨rfl, hlt⟩ | ⟨hw, fit⟩
  · simp only [↓reduceIte, restoredValue, ofLE_putLE64, Nat.mod_eq_of_lt hlt]
  · have hne65 : bitWidth ≠ 65 := by omega
    simp only [hne65, ↓reduceIte, ofLE_putLE64]
    by_cases h0 : bitWidth = 0
    · subst h0
      simp [restoredValue, extractBitsNat, toWord, Nat.mod_one]
    · unfold restoredValue extractBitsNat
      rw [ite_eq_right hne65, ite_eq_right h0]
      dsimp only
      set wIdx := bitOff / 64
      set sh := bitOff % 64
      have hsh : sh < 64 := Nat.mod_lt bitOff (by decide)
      have hFit : 8 * wIdx + 16 ≤ p.size := by
        unfold shortFrontBytes at fit hsz; omega
      have low : wIdx < (p.size + 7) / 8 := by omega
      have high : wIdx + 1 < (p.size + 7) / 8 := by omega
      rw [show (5 + bitOff / 64 + 1) = 5 + (wIdx + 1) by omega,
        physical_word_bits c p L wIdx low, physical_word_bits c p L (wIdx + 1) high,
        ofLE_eightBytes_eq_getLE64Nat p (8 * wIdx) (by omega),
        ofLE_eightBytes_eq_getLE64Nat p (8 * (wIdx + 1)) (by omega)]
      apply BitVec.eq_of_toNat_eq
      have hloLt : getLE64Nat p (8 * wIdx) < 2 ^ 64 := getLE64Nat_lt p _
      have hhiLt : getLE64Nat p (8 * (wIdx + 1)) < 2 ^ 64 := getLE64Nat_lt p _
      have hjoin :
          (if sh = 0 then toWord (getLE64Nat p (8 * wIdx))
           else (toWord (getLE64Nat p (8 * wIdx)) >>> sh) +
             (toWord (getLE64Nat p (8 * (wIdx + 1))) <<< (64 - sh))).toNat =
          (getLE64Nat p (8 * wIdx) / 2 ^ sh + 2 ^ (64 - sh) * getLE64Nat p (8 * (wIdx + 1))) % 2 ^ 64 := by
        by_cases hz : sh = 0
        · rw [ite_eq_left hz, toNat_toWord hloLt, hz]
          simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hloLt]
        · rw [ite_eq_right hz, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
            toNat_toWord hloLt, toNat_toWord hhiLt, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
          rw [Nat.add_mod_mod, Nat.mul_comm (getLE64Nat p (8 * (wIdx + 1)))]
      have hpow : 2 ^ bitWidth ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
      have hpowPos : 0 < 2 ^ bitWidth := by positivity
      rw [BitVec.toNat_and, hjoin, toNat_toWord (by omega : 2 ^ bitWidth - 1 < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod]
      simp only [toWord, BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ (⟨2 ^ (64 - bitWidth), by rw [← Nat.pow_add, Nat.add_sub_of_le hw]⟩ : 2 ^ bitWidth ∣ 2 ^ 64)]
      have hmodLt :
          (getLE64Nat p (8 * wIdx) / 2 ^ sh + 2 ^ (64 - sh) * getLE64Nat p (8 * (wIdx + 1))) % 2 ^ bitWidth < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mod_lt _ hpowPos) hpow
      rw [Nat.mod_eq_of_lt hmodLt, Nat.mod_eq_of_lt hmodLt]

/-! ## 2. Dense prefix RAM region and extractor IR -/

/-- Dedicated RAM region `[33488896, 33491325)` between `chEnd` (`16801792`) and fill targets (`33554432`). -/
abbrev denseBase : Nat := 33488896

def rDensePos : Nat := 212
def rDenseTmp : Nat := 213
def rDenseAux : Nat := 214

def maskWord (width dst : Nat) : XIR :=
  .blk [.const rDenseTmp (toWord (2 ^ width - 1)), .op .and dst dst rDenseTmp]

def alignPair (dst off : Nat) : XIR :=
  .blk [.const rDenseTmp (toWord off), .op .shr dst dst rDenseTmp,
    .const rDenseTmp (toWord (64 - off)), .op .shl rDenseAux rDenseAux rDenseTmp,
    .op .add dst dst rDenseAux]

def joinedWord (off tape dst : Nat) : XIR :=
  let first := readAt dst tape
  if off = 0 then first
  else .seq first (.seq (readAt rDenseAux (tape + 1)) (alignPair dst off))

def recoverWord (bitOff bitWidth dst : Nat) : XIR :=
  if bitWidth = 65 then .blk [.const dst (toWord bitOff)]
  else if bitWidth = 0 then .blk [.const dst 0]
  else
    let joined := joinedWord (bitOff % 64) (5 + bitOff / 64) dst
    if bitWidth = 64 then joined else .seq joined (maskWord bitWidth dst)

def recoverSlot (logical : Nat) (item : Nat × Nat) : XIR :=
  .seq (recoverWord item.1 item.2 rE)
    (.seq (.blk [.const rDensePos (toWord (denseBase + logical))]) (.store rDensePos rE))

def recoverList (fields : List ((Nat × Nat) × Nat)) : XIR :=
  fields.foldr (fun (item, i) k => .seq (recoverSlot i item) k) (.blk [])

/-- Restore all 1,867 logical Shape-B front words into `[denseBase, denseBase + 1867)`. -/
def recoverPrefixB : XIR := recoverList frontSlots.zipIdx

/-- Zero the 3 dense-input scratch registers before running `denseChain`. -/
def resetDenseB : XIR := .blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]

/-- Redirect tape reads in `[5, 5 + denseWordsB)` to RAM `[denseBase, denseBase + denseWordsB)`. -/
def denseInput (dst addr : Nat) : XIR :=
  .seq (.blk [.const rDenseTmp 5, .op .sub rDensePos addr rDenseTmp,
      .const rDenseTmp (toWord denseWordsB), .op .ltu rDenseTmp rDensePos rDenseTmp])
    (.seq (.ite rDenseTmp
      (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
        (.load dst rDensePos))
      (.input dst addr))
      (.blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]))

def denseQuery : XIR :=
  .seq (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh])
    (.seq (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4))
        (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) (denseInput rE rAd4)))
      (.blk [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]))

def denseWord (N : Nat) : XIR :=
  .seq (denseInput rWd rWp) (.seq (.blk [.const rKd 0, .op .eq rZ rEo rKd])
    (.seq (.ite rZ lenIR (.seq (.blk [.op .ltu rZ rQw rEo]) (.ite rZ (ansIR N) denseQuery)))
      (.blk [.op .add rWp rWp cOne])))

def denseCntBody : XIR :=
  .seq (denseInput rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
    .op .add rP rP rKc]))

/-! ## 3. WF, NoLoopT, hasOut, outs, cost, and sizeIR bounds -/

theorem recoverWord_wf (p width d : Nat) (hd : 4 ≤ d) : WF (recoverWord p width d) := by
  unfold recoverWord joinedWord
  dsimp only
  split
  · simp +decide [WF, Prim.dst, hd]
  · split
    · simp +decide [WF, Prim.dst, hd]
    · split <;> split <;>
        simp +decide [readAt, alignPair, maskWord, WF, Prim.dst, rDenseTmp, rDenseAux, rA, hd]

theorem recoverSlot_wf (w : Nat) (item : Nat × Nat) : WF (recoverSlot w item) := by
  refine ⟨recoverWord_wf _ _ _ (by decide), ?_⟩
  simp +decide [WF, Prim.dst, rDensePos, cTmp]

theorem prefix_fold_wf (xs : List ((Nat × Nat) × Nat)) : WF (recoverList xs) := by
  induction xs with
  | nil => simp [recoverList, WF]
  | cons x xs ih => exact ⟨recoverSlot_wf x.2 x.1, ih⟩

theorem recoverWord_noLoop (p width d : Nat) : NoLoopT (recoverWord p width d) := by
  unfold recoverWord joinedWord
  dsimp only
  split
  · simp [NoLoopT]
  · split
    · simp [NoLoopT]
    · split <;> split <;> simp [readAt, alignPair, maskWord, NoLoopT]

theorem recoverSlot_noLoop (w : Nat) (item : Nat × Nat) : NoLoopT (recoverSlot w item) :=
  ⟨recoverWord_noLoop .., trivial, trivial⟩

theorem noLoop_recoverList (xs : List ((Nat × Nat) × Nat)) : NoLoopT (recoverList xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨recoverSlot_noLoop .., ih⟩

theorem hasOut_recoverList (xs : List ((Nat × Nat) × Nat)) : hasOut (recoverList xs) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have noOne : hasOut (recoverSlot x.2 x.1) = false := by
      unfold recoverSlot recoverWord joinedWord
      dsimp only
      split
      · simp [hasOut]
      · split
        · simp [hasOut]
        · split <;> (first | split | skip) <;>
            simp [hasOut, alignPair, maskWord, readAt]
    change (hasOut (recoverSlot x.2 x.1) || hasOut (recoverList xs)) = false
    rw [noOne, ih]
    rfl

theorem recoverWord_cost (p width d t : Nat) : cost (recoverWord p width d) t ≤ 31 := by
  unfold recoverWord joinedWord
  dsimp only
  split
  · norm_num [cost, blkSteps]
  · split
    · norm_num [cost, blkSteps]
    · split <;> split <;> norm_num [readAt, alignPair, maskWord, cost, blkSteps]

theorem recoverSlot_cost (w : Nat) (item : Nat × Nat) (t : Nat) : cost (recoverSlot w item) t ≤ 40 := by
  have bound := recoverWord_cost item.1 item.2 rE t
  norm_num [recoverSlot, cost, blkSteps]
  omega

theorem cost_recoverList (xs : List ((Nat × Nat) × Nat)) (t : Nat) :
    cost (recoverList xs) t ≤ 41 * xs.length + 1 := by
  induction xs with
  | nil => norm_num [recoverList, cost, blkSteps]
  | cons x xs ih =>
    rcases x with ⟨item, index⟩
    have bound := recoverSlot_cost index item t
    rw [List.length_cons, Nat.mul_succ]
    change cost (recoverSlot index item) t + cost (recoverList xs) t + 1 ≤ _
    omega

def recoveryCount (item : Nat × Nat) : Nat :=
  if item.2 = 65 ∨ item.2 = 0 then 10
  else (if item.1 % 64 = 0 then 12 else 26) + (if item.2 = 64 then 0 else 4)

theorem size_recoverSlot (j : Nat) (item : Nat × Nat) :
    sizeIR (recoverSlot j item) + 1 = recoveryCount item := by
  unfold recoverSlot recoverWord joinedWord recoveryCount
  dsimp only
  by_cases hc : item.2 = 65
  · simp [hc, sizeIR, blkSteps]
  · by_cases hz : item.2 = 0
    · simp [hc, hz, sizeIR, blkSteps]
    · by_cases h : item.2 = 64 <;> by_cases z : item.1 % 64 = 0 <;>
        simp [hc, hz, h, z, alignPair, maskWord, readAt, sizeIR, blkSteps]

theorem size_recoverList (xs : List ((Nat × Nat) × Nat)) :
    sizeIR (recoverList xs) = (xs.map (fun x => recoveryCount x.1)).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := size_recoverSlot x.2 x.1
    change sizeIR (recoverSlot x.2 x.1) + sizeIR (recoverList xs) + 1 =
      recoveryCount x.1 + (xs.map (fun x => recoveryCount x.1)).sum + 1
    omega

theorem size_recoverList_le (xs : List ((Nat × Nat) × Nat)) :
    sizeIR (recoverList xs) ≤ 30 * xs.length + 1 := by
  rw [size_recoverList]
  suffices (xs.map (fun x => recoveryCount x.1)).sum ≤ 30 * xs.length by omega
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hb : recoveryCount x.1 ≤ 30 := by unfold recoveryCount; split_ifs <;> decide
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem wf_resetDenseB : WF resetDenseB := by
  simp +decide [resetDenseB, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux]

theorem noLoop_resetDenseB : NoLoopT resetDenseB := trivial
theorem hasOut_resetDenseB : hasOut resetDenseB = false := rfl
theorem cost_resetDenseB (t : Nat) : cost resetDenseB t = 5 := rfl
theorem sizeIR_resetDenseB : sizeIR resetDenseB = 5 := rfl

/-! ## 4. Dense I/O semantics (`denseInput_exact`) -/

def DenseScratchZero (s : St) : Prop :=
  Lvm.X.rd s.M rDensePos = 0 ∧ Lvm.X.rd s.M rDenseTmp = 0 ∧ Lvm.X.rd s.M rDenseAux = 0

def separate (d : Nat) : Prop := d ≠ rDensePos ∧ d ≠ rDenseTmp ∧ d ≠ rDenseAux

def setScratch (M : Mem) (p q r : Word) : Mem :=
  ((M.setIfInBounds rDensePos p).setIfInBounds rDenseTmp q).setIfInBounds rDenseAux r

@[simp] theorem size_setScratch (M : Mem) (p q r : Word) : (setScratch M p q r).size = M.size := by
  simp [setScratch]

theorem rd_setScratch_other (M : Mem) (p q r : Word) (i : Nat) (h : separate i) :
    Lvm.X.rd (setScratch M p q r) i = Lvm.X.rd M i := by
  rcases h with ⟨hi, hj, hk⟩
  simp only [setScratch, rd_set_ne (Ne.symm hi), rd_set_ne (Ne.symm hj), rd_set_ne (Ne.symm hk)]

theorem mem_eq_of_reads {A B : Mem} (hsize : A.size = B.size)
    (same : ∀ i, Lvm.X.rd A i = Lvm.X.rd B i) : A = B := by
  apply Array.ext
  · exact hsize
  · intro i ha hb
    simpa only [Lvm.X.rd, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha,
      Array.getElem?_eq_getElem hb, Option.getD_some] using same i

theorem scratch_reset (M : Mem) (h : DenseScratchZero ⟨M, #[]⟩) (p q r : Word) :
    setScratch (setScratch M p q r) 0 0 0 = M := by
  apply mem_eq_of_reads (by simp)
  intro j
  rcases h with ⟨hp, hq, hr⟩
  change Lvm.X.rd M rDensePos = 0 at hp
  change Lvm.X.rd M rDenseTmp = 0 at hq
  change Lvm.X.rd M rDenseAux = 0 at hr
  by_cases h1 : j = rDensePos
  · subst j
    have zero : Lvm.X.rd M 212 = 0 := hp
    by_cases fit : 212 < M.size <;>
      simp [setScratch, rd_set, size_set, rDensePos, rDenseTmp, rDenseAux, fit, zero]
  by_cases h2 : j = rDenseTmp
  · subst j
    have zero : Lvm.X.rd M 213 = 0 := hq
    by_cases fit : 213 < M.size <;>
      simp [setScratch, rd_set, size_set, rDensePos, rDenseTmp, rDenseAux, fit, zero]
  by_cases h3 : j = rDenseAux
  · subst j
    have zero : Lvm.X.rd M 214 = 0 := hr
    by_cases fit : 214 < M.size <;>
      simp [setScratch, rd_set, size_set, rDensePos, rDenseTmp, rDenseAux, fit, zero]
  · rw [rd_setScratch_other _ _ _ _ _ ⟨h1, h2, h3⟩, rd_setScratch_other _ _ _ _ _ ⟨h1, h2, h3⟩]

theorem setScratch_comm_write (M : Mem) (p q r : Word) (d : Nat) (w : Word) (hd : separate d) :
    setScratch (M.setIfInBounds d w) p q r = (setScratch M p q r).setIfInBounds d w := by
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases he : i = d
  · subst i
    rw [rd_setScratch_other _ _ _ _ _ hd]
    simp only [rd_set, size_setScratch, rd_setScratch_other _ _ _ _ _ hd]
  · rw [rd_set_ne (Ne.symm he)]
    simp only [setScratch, rd_set, size_set]
    split <;> simp only [Ne.symm he, false_and, ite_false]

theorem read_scratch_pos (M : Mem) (p q r : Word) (fit : rDensePos < M.size) :
    Lvm.X.rd (setScratch M p q r) rDensePos = p := by
  unfold setScratch
  rw [rd_set_ne (by decide : rDenseAux ≠ rDensePos), rd_set_ne (by decide : rDenseTmp ≠ rDensePos),
    rd_set_self fit]

theorem read_scratch_tmp (M : Mem) (p q r : Word) (fit : rDenseTmp < M.size) :
    Lvm.X.rd (setScratch M p q r) rDenseTmp = q := by
  unfold setScratch
  rw [rd_set_ne (by decide : rDenseAux ≠ rDenseTmp), rd_set_self (by simpa using fit)]

theorem resetScratchB (I : Array Word) (s : St) (inv : Inv s.M) :
    DenseScratchZero (semXIR I resetDenseB s) := by
  have fit : regs ≤ s.M.size := inv.1
  change DenseScratchZero ⟨setScratch s.M 0 0 0, s.o⟩
  refine ⟨read_scratch_pos _ 0 0 0 (by change 212 < s.M.size; change 256 ≤ s.M.size at fit; omega),
    read_scratch_tmp _ 0 0 0 (by change 213 < s.M.size; change 256 ≤ s.M.size at fit; omega), ?_⟩
  change rd (setScratch s.M 0 0 0) rDenseAux = 0
  unfold setScratch
  apply rd_set_self
  simp only [size_set, rDenseAux]
  change 256 ≤ s.M.size at fit
  omega

theorem resetHeapB (I : Array Word) (s : St) (j : Nat) (hj : regs ≤ j) :
    rd (semXIR I resetDenseB s).M j = rd s.M j := by
  change rd (setScratch s.M 0 0 0) j = rd s.M j
  apply rd_setScratch_other
  simp only [separate, regs, rDensePos, rDenseTmp, rDenseAux] at *
  omega

theorem scratch_stays_zero (M : Mem) (d : Nat) (w : Word) (z : DenseScratchZero ⟨M, #[]⟩)
    (dSeparate : separate d) : DenseScratchZero ⟨M.setIfInBounds d w, #[]⟩ := by
  rcases dSeparate with ⟨hp, hq, hr⟩
  unfold DenseScratchZero at z ⊢
  simpa only [rd_set_ne hp, rd_set_ne hq, rd_set_ne hr] using z

theorem reset_after_write (M : Mem) (d : Nat) (w p q r : Word) (z : DenseScratchZero ⟨M, #[]⟩)
    (hd : separate d) :
    setScratch ((setScratch M p q r).setIfInBounds d w) 0 0 0 = M.setIfInBounds d w := by
  rw [← setScratch_comm_write M p q r d w hd]
  exact scratch_reset _ (scratch_stays_zero M d w z hd) p q r

theorem address_index (address : Word) (h : 5 ≤ address.toNat) :
    (address - 5).toNat = address.toNat - 5 := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 5 + address.toNat) % 2 ^ 64 = _
  have adjust : 2 ^ 64 - 5 + address.toNat = 2 ^ 64 + (address.toNat - 5) := by omega
  have top := address.isLt
  rw [adjust, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-! ## 5. `denseChain` exact equivalence with `chainIR` on virtual tape -/

theorem denseRegion_high (i : Nat) : regs ≤ denseBase + i := by
  change 256 ≤ 33488896 + i
  omega

def noTape : XIR → Prop
  | .input .. => False
  | .seq a b | .ite _ a b => noTape a ∧ noTape b
  | .loopK _ _ _ a | .loopT _ _ _ a => noTape a
  | _ => True

theorem sem_other_tape (I J : Array Word) (prog : XIR) (h : noTape prog) :
    semXIR I prog = semXIR J prog := by
  induction prog with
  | blk ps => rfl
  | store a s => rfl
  | load d a => rfl
  | out s => rfl
  | input d a => exact h.elim
  | seq f g hf hg => funext s; simp only [semXIR_seq, hf h.1, hg h.2]
  | ite c f g hf hg => funext s; simp only [semXIR_ite, hf h.1, hg h.2]
  | loopK c n cap f ih => funext s; simp only [semXIR, ih h]
  | loopT c n cap f ih => funext s; simp only [semXIR, ih h]

theorem noTape_ans (n : Nat) : noTape (ansIR n) := by
  simp [noTape, ansIR, lastIR, recIR, recPre, st4IR, stNext, nextIR, nextPre]

theorem last_pred_zero {I : Array Word} {s : St} (h : Inv s.M) (N : Nat)
    (hN : N < 2 ^ 64) (hP : N ≤ (Lvm.X.rd s.M rPi).toNat) :
    Lvm.X.rd (semXIR I (.blk (lastPs N)) s).M rZ = 0 := by
  simp only [semXIR, lastPs, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  have hS := h.1
  change 256 ≤ s.M.size at hS
  simp (disch := first | decide | omega | (simp only [size_set, rZ, rKd]; omega)) only [rd_set_self, rd_set_ne, size_set]
  simp only [XOp.eval, BitVec.lt_def, toNat_toWord hN, if_neg (Nat.not_lt_of_ge hP)]
  apply BitVec.eq_of_toNat_eq
  simp

theorem noTape_stores (b : Nat) (words : List Word) : noTape (storesIR b words) := by
  induction words generalizing b with
  | nil => trivial
  | cons w rest ih => exact ⟨⟨trivial, trivial⟩, ih _⟩

/-! ## 6. Recovery semantics (`recoverPrefixB`) -/

private theorem wf_tapeRead (d pos : Nat) (h : 4 ≤ d) : WF (readAt d pos) := by
  simp +decide [WF, readAt, Prim.dst, rA, h]

private theorem maskWord_reads (I : Array Word) (s : St) (width : Nat) (inv : Inv s.M) :
    Lvm.X.rd (semXIR I (maskWord width rE) s).M rE =
      Lvm.X.rd s.M rE &&& toWord (2 ^ width - 1) := by
  have reg := inv.1
  change 256 ≤ s.M.size at reg
  simp only [maskWord, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rDenseTmp, rE]; omega)) only
    [rd_set_self, rd_set_ne, XOp.eval]

private theorem alignPair_reads (I : Array Word) (s : St) (off : Nat)
    (inv : Inv s.M) (ho : 0 < off) (hm : off < 64) :
    Lvm.X.rd (semXIR I (alignPair rE off) s).M rE =
      (Lvm.X.rd s.M rE >>> off) + (Lvm.X.rd s.M rDenseAux <<< (64 - off)) := by
  have reg := inv.1
  change 256 ≤ s.M.size at reg
  have hs : off < 64 := hm
  have ht : 64 - off < 64 := by omega
  have hlow : (toWord off).toNat % 64 = off := by
    rw [toNat_toWord (by omega), Nat.mod_eq_of_lt hs]
  have hhigh : (toWord (64 - off)).toNat % 64 = 64 - off := by
    rw [toNat_toWord (by omega), Nat.mod_eq_of_lt ht]
  simp only [alignPair, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rDenseTmp, rDenseAux, rE]; omega)) only
    [rd_set_self, rd_set_ne, XOp.eval, hlow, hhigh]

private theorem joinedWord_reads (I : Array Word) (s : St) (bitOff : Nat)
    (inv : Inv s.M) (fit : 5 + bitOff / 64 + 1 < 2 ^ 64) :
    Lvm.X.rd (semXIR I (joinedWord (bitOff % 64) (5 + bitOff / 64) rE) s).M rE =
      (if bitOff % 64 = 0 then I.getD (5 + bitOff / 64) 0
       else (I.getD (5 + bitOff / 64) 0 >>> (bitOff % 64)) +
         (I.getD (5 + bitOff / 64 + 1) 0 <<< (64 - bitOff % 64))) := by
  let tw := 5 + bitOff / 64
  let off := bitOff % 64
  let first : XIR := readAt rE tw
  let start := semXIR I first s
  have tfit : tw < 2 ^ 64 := by unfold tw; omega
  have orig := rd_readAt I s inv (d := rE) (pos := tw) (by decide) tfit
  have inv0 : Inv start.M := inv_sem _ (wf_tapeRead _ _ (by decide)) inv
  unfold joinedWord
  dsimp only
  by_cases aligned : off = 0
  · rw [if_pos aligned, if_pos aligned, orig]
  · rw [if_neg aligned, if_neg aligned, semXIR_seq, semXIR_seq]
    let second := semXIR I (readAt rDenseAux (tw + 1)) start
    have inv1 : Inv second.M := inv_sem _ (wf_tapeRead _ _ (by decide)) inv0
    have keep : Lvm.X.rd second.M rE = Lvm.X.rd start.M rE := by
      unfold second
      apply frame I _ start (wf_tapeRead _ _ (by decide)) inv0 rE (by decide)
      simp +decide [readAt, Writes, Prim.dst, rA, rDenseAux, rE]
    have aux := rd_readAt I start inv0 (d := rDenseAux) (pos := tw + 1) (by decide) fit
    rw [alignPair_reads I second off inv1 (Nat.pos_of_ne_zero aligned) (Nat.mod_lt bitOff (by decide)),
      keep, orig, aux]

theorem recoverWord_reads (I : Array Word) (s : St) (bitOff bitWidth : Nat)
    (inv : Inv s.M) (fit : 5 + bitOff / 64 + 1 < 2 ^ 64) :
    Lvm.X.rd (semXIR I (recoverWord bitOff bitWidth rE) s).M rE = restoredValue I bitOff bitWidth := by
  unfold recoverWord restoredValue
  dsimp only
  by_cases hc : bitWidth = 65
  · rw [if_pos hc, if_pos hc]
    have hre : rE < s.M.size := lt_of_lt_of_le (by decide) inv.1
    simp [semXIR, runPrims, Prim.run, rd_set_self hre]
  · rw [if_neg hc, if_neg hc]
    by_cases hz : bitWidth = 0
    · rw [if_pos hz, if_pos hz]
      have hre : rE < s.M.size := lt_of_lt_of_le (by decide) inv.1
      simp [semXIR, runPrims, Prim.run, rd_set_self hre]
    · rw [if_neg hz, if_neg hz]
      let join := joinedWord (bitOff % 64) (5 + bitOff / 64) rE
      have wf : WF join := by
        unfold join joinedWord
        dsimp only
        split <;> simp +decide [readAt, alignPair, WF, Prim.dst, rDenseTmp, rDenseAux, rA, rE]
      have hp := joinedWord_reads I s bitOff inv fit
      by_cases full : bitWidth = 64
      · rw [if_pos full, full, mask_word_64, hp]
      · rw [if_neg full, semXIR_seq, maskWord_reads I _ bitWidth (inv_sem _ wf inv), hp]

theorem recoverWord_lo (bitOff bitWidth : Nat) : LoK (recoverWord bitOff bitWidth rE) := by
  unfold recoverWord joinedWord
  dsimp only
  split
  · simp +decide [LoK, Prim.dst, rE, regs]
  · split
    · simp +decide [LoK, Prim.dst, rE, regs]
    · split <;> split <;>
        simp +decide [LoK, readAt, alignPair, maskWord, Prim.dst, rA, rE, rDenseAux, rDenseTmp, regs]

set_option maxHeartbeats 1500000 in
theorem recoverSlot_heap (I : Array Word) (s : St) (j : Nat) (item : Nat × Nat)
    (inv : Inv s.M) (fit : 5 + item.1 / 64 + 1 < 2 ^ 64)
    (addressFit : denseBase + j < 2 ^ 64) (memFit : denseBase + j < s.M.size)
    (i : Nat) (heap : regs ≤ i) :
    Lvm.X.rd (semXIR I (recoverSlot j item) s).M i =
      if i = denseBase + j then restoredValue I item.1 item.2 else Lvm.X.rd s.M i := by
  let x := denseBase + j
  let read := recoverWord item.1 item.2 rE
  let pre := semXIR I read s
  let setAddr : XIR := .blk [.const rDensePos (toWord x)]
  let addr := semXIR I setAddr pre
  have inv0 : Inv pre.M := inv_sem _ (recoverWord_wf _ _ _ (by decide)) inv
  have inv1 : Inv addr.M := inv_sem _ (by simp +decide [setAddr, WF, Prim.dst, rDensePos]) inv0
  have posFit : rDensePos < pre.M.size := lt_of_lt_of_le (by decide) inv0.1
  have ptr : Lvm.X.rd addr.M rDensePos = toWord x := by
    simp [addr, setAddr, semXIR, runPrims, Prim.run, rd_set_self posFit]
  have val : Lvm.X.rd addr.M rE = restoredValue I item.1 item.2 := by
    simpa [addr, pre, setAddr, semXIR, runPrims, Prim.run, rd_set_ne (show rDensePos ≠ rE by decide)]
      using recoverWord_reads I s item.1 item.2 inv fit
  have old : Lvm.X.rd addr.M i = Lvm.X.rd s.M i :=
    (hframeK I setAddr pre (by simp +decide [setAddr, LoK, Prim.dst, rDensePos, regs]) i heap).trans
      (hframeK I read s (recoverWord_lo ..) i heap)
  have lo : regs ≤ x := by unfold x denseBase regs; omega
  have hi : x < addr.M.size := by simpa [addr, pre, x] using memFit
  have iTmp : i ≠ cTmp := by simp only [regs, cTmp] at *; omega
  unfold recoverSlot
  rw [semXIR_seq, semXIR_seq]
  change Lvm.X.rd (storeM addr.M rDensePos rE) i = _
  rw [rd_storeM inv1 ptr lo addressFit hi (by decide) (by decide) iTmp, val, old]

def SlotFits (size : Nat) (entry : (Nat × Nat) × Nat) : Prop :=
  5 + entry.1.1 / 64 + 1 < 2 ^ 64 ∧ denseBase + entry.2 < 2 ^ 64 ∧ denseBase + entry.2 < size

theorem recoverList_other (I : Array Word) (xs : List ((Nat × Nat) × Nat)) (s : St)
    (inv : Inv s.M) (fit : ∀ entry ∈ xs, SlotFits s.M.size entry)
    (i : Nat) (heap : regs ≤ i) (other : ∀ e ∈ xs, i ≠ denseBase + e.2) :
    Lvm.X.rd (semXIR I (recoverList xs) s).M i = Lvm.X.rd s.M i := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    let next := semXIR I (recoverSlot e.2 e.1) s
    have inv' : Inv next.M := inv_sem I (recoverSlot_wf ..) inv
    have fit' : ∀ entry ∈ xs, SlotFits next.M.size entry := by
      intro entry mem
      simpa only [next, size_sem] using fit entry (List.mem_cons_of_mem _ mem)
    have eqTail := ih next inv' fit' (fun entry mem => other entry (List.mem_cons_of_mem _ mem))
    obtain ⟨readFit, wordFit, memFit⟩ := fit e (by simp)
    have eqHead := recoverSlot_heap I s e.2 e.1 inv readFit wordFit memFit i heap
    rw [if_neg (other e (by simp))] at eqHead
    exact eqTail.trans eqHead

theorem recoverList_hit (I : Array Word) (xs : List ((Nat × Nat) × Nat)) (s : St)
    (inv : Inv s.M) (fit : ∀ entry ∈ xs, SlotFits s.M.size entry)
    (unique : (xs.map Prod.snd).Nodup) (e : (Nat × Nat) × Nat) (mem : e ∈ xs) :
    Lvm.X.rd (semXIR I (recoverList xs) s).M (denseBase + e.2) =
      restoredValue I e.1.1 e.1.2 := by
  induction xs generalizing s with
  | nil => simp at mem
  | cons head xs ih =>
    let next := semXIR I (recoverSlot head.2 head.1) s
    have inv' : Inv next.M := inv_sem I (recoverSlot_wf ..) inv
    have fit' : ∀ entry ∈ xs, SlotFits next.M.size entry := by
      intro entry belongs
      simpa only [next, size_sem] using fit entry (List.mem_cons_of_mem _ belongs)
    have distinct : head.2 ∉ xs.map Prod.snd ∧ (xs.map Prod.snd).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using unique
    rcases List.mem_cons.mp mem with same | later
    · subst e
      have loc : regs ≤ denseBase + head.2 := by unfold regs denseBase; omega
      have sep (entry : (Nat × Nat) × Nat) (belongs : entry ∈ xs) :
          denseBase + head.2 ≠ denseBase + entry.2 := by
        intro same
        exact distinct.1 (List.mem_map.mpr ⟨entry, belongs, by omega⟩)
      have eqTail := recoverList_other I xs next inv' fit' _ loc sep
      obtain ⟨readFit, wordFit, memFit⟩ := fit head (by simp)
      have eqHead := recoverSlot_heap I s head.2 head.1 inv readFit wordFit memFit _ loc
      rw [if_pos rfl] at eqHead
      exact eqTail.trans eqHead
    · exact ih next inv' fit' distinct.2 later

/-! ## 7. Virtual tape and `BoundsOk` for `denseChain` -/

theorem tape_length_eq (c : Digest) (p v : Proof) (L : Log) (hs : v.size = p.size) :
    (extractorInput c v L).length = (extractorInput c p L).length := by
  rw [tape_eq c v L, tape_eq c p L]
  simp only [List.length_append, packBytes_length, Array.length_toList, ByteArray.size_data, hs]

theorem boundsOk_of_noLoopT' {I : Array Word} {t : Nat} :
    ∀ {P : XIR}, NoLoopT P → ∀ s : St, BoundsOk I t P s
  | .blk _, _, _ => trivial
  | .load .., _, _ => trivial
  | .store .., _, _ => trivial
  | .input .., _, _ => trivial
  | .out _, _, _ => trivial
  | .seq _ _, h, s => ⟨boundsOk_of_noLoopT' h.1 s, boundsOk_of_noLoopT' h.2 _⟩
  | .ite _ _ _, h, s => by
    rw [boundsOk_ite]
    split
    · exact boundsOk_of_noLoopT' h.2 s
    · exact boundsOk_of_noLoopT' h.1 s
  | .loopK _ _ _ b, h, _ => fun _ _ => boundsOk_of_noLoopT' (P := b) h _
  | .loopT .., h, _ => h.elim

/-! ## 8. Dynamic `pL` slot (`pLSlot`, `dynPLIR`, `denseChainDyn`) -/

/-- Dedicated RAM slot immediately below `denseBase` storing `pL = 5 + ⌈|π|/8⌉`. -/
abbrev pLSlot : Nat := denseBase - 1

/-- Compute `pL = 5 + ((I[4] + 7) >>> 3)` into `M[pLSlot]` (`11` prims + `readAt` + `.store`). -/
def dynPLIR : XIR :=
  .seq (readAt rDenseTmp 4)
    (.seq (.blk [.const rDensePos 7, .op .add rDenseTmp rDenseTmp rDensePos,
        .const rDensePos 3, .op .shr rDenseTmp rDenseTmp rDensePos,
        .const rDensePos 5, .op .add rDenseTmp rDenseTmp rDensePos,
        .const rDensePos (toWord pLSlot)])
      (.store rDensePos rDenseTmp))

theorem wf_dynPLIR : WF dynPLIR := by
  simp +decide [dynPLIR, readAt, WF, Prim.dst, rA, rDenseTmp, rDensePos, cTmp]

theorem noLoop_dynPLIR : NoLoopT dynPLIR := by
  simp [dynPLIR, readAt, NoLoopT]

theorem hasOut_dynPLIR : hasOut dynPLIR = false := rfl
theorem cost_dynPLIR (t : Nat) : cost dynPLIR t = 22 := by
  simp only [dynPLIR, readAt, cost, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem sizeIR_dynPLIR : sizeIR dynPLIR = 23 := by
  simp only [dynPLIR, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil]
  norm_num

theorem dynPLIR_sem (I : Array Word) (s : St) (hInv : Inv s.M)
    (hRoom : pLSlot < s.M.size) {sz : Nat} (hsz : sz + 7 < 2 ^ 64)
    (hI4 : I.getD 4 0 = toWord sz) :
    Inv (semXIR I dynPLIR s).M ∧
    (semXIR I dynPLIR s).M.size = s.M.size ∧
    (semXIR I dynPLIR s).o = s.o ∧
    ∀ i, regs ≤ i → rd (semXIR I dynPLIR s).M i =
      if i = pLSlot then toWord (posL sz) else rd s.M i := by
  let p1 : XIR := readAt rDenseTmp 4
  let b2 : List Prim := [.const rDensePos 7, .op .add rDenseTmp rDenseTmp rDensePos,
    .const rDensePos 3, .op .shr rDenseTmp rDenseTmp rDensePos,
    .const rDensePos 5, .op .add rDenseTmp rDenseTmp rDensePos,
    .const rDensePos (toWord pLSlot)]
  have wf1 : WF p1 := by simp +decide [p1, readAt, WF, Prim.dst, rA, rDenseTmp]
  have lo1 : Lo p1 := by simp +decide [p1, readAt, Lo, Prim.dst, regs, rA, rDenseTmp]
  have wf2 : WF (.blk b2) := by simp +decide [b2, WF, Prim.dst, rDensePos, rDenseTmp]
  have lo2 : Lo (.blk b2) := by simp +decide [b2, Lo, Prim.dst, regs, rDensePos, rDenseTmp]
  have hM1 : Inv (semXIR I p1 s).M := inv_sem I wf1 hInv
  have hTmp1 : rd (semXIR I p1 s).M rDenseTmp = toWord sz := by
    rw [rd_readAt I s hInv (by decide) (by norm_num), hI4]
  have hM2 : Inv (semXIR I (.blk b2) (semXIR I p1 s)).M := inv_sem I wf2 hM1
  have hs1 := hM1.1; simp only [regs] at hs1
  have hPT : rDensePos ≠ rDenseTmp := by decide
  have hTP : rDenseTmp ≠ rDensePos := by decide
  have hTmp2_Pos2 : ∀ (s1 : St), regs ≤ s1.M.size → rd s1.M rDenseTmp = toWord sz →
      rd (semXIR I (.blk b2) s1).M rDenseTmp = toWord (posL sz) ∧
      rd (semXIR I (.blk b2) s1).M rDensePos = toWord pLSlot := by
    intro s1 hs0 hTmp0
    have hstepC : ∀ (M : Mem) (r : Nat) (v : Word), regs ≤ M.size → r < regs →
        (M.setIfInBounds r v).size = M.size ∧ rd (M.setIfInBounds r v) r = v ∧
        ∀ q, q ≠ r → rd (M.setIfInBounds r v) q = rd M q := fun M r v hM hr =>
      ⟨size_set .., rd_set_self (by omega), fun q hq => rd_set_ne (Ne.symm hq)⟩
    have hcons : ∀ (p : Prim) (ps : List Prim) (M : Mem), runPrims (p :: ps) M = runPrims ps (p.run M) :=
      fun _ _ _ => rfl
    dsimp only [semXIR, b2]
    generalize s1.M = M0 at hs0 hTmp0 ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z1, p1', f1⟩ := hstepC M0 rDensePos 7 hs0 (by decide)
    generalize M0.setIfInBounds rDensePos 7 = M1 at z1 p1' f1 ⊢
    rw [hcons]; dsimp only [Prim.run]
    have h1t : rd M1 rDenseTmp = toWord sz := (f1 _ hTP).trans hTmp0
    rw [h1t, p1', show (7 : Word) = toWord 7 from rfl, add_toWord]
    obtain ⟨z2, t2', f2⟩ := hstepC M1 rDenseTmp (toWord (sz + 7)) (by omega) (by decide)
    generalize M1.setIfInBounds rDenseTmp (toWord (sz + 7)) = M2 at z2 t2' f2 ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z3, p3', f3⟩ := hstepC M2 rDensePos 3 (by omega) (by decide)
    generalize M2.setIfInBounds rDensePos 3 = M3 at z3 p3' f3 ⊢
    rw [hcons]; dsimp only [Prim.run]
    have h3t : rd M3 rDenseTmp = toWord (sz + 7) := (f3 _ hTP).trans t2'
    rw [h3t, p3', show (3 : Word) = toWord 3 from rfl, shr_toWord hsz (by decide : 3 < 64)]
    obtain ⟨z4, t4', f4⟩ := hstepC M3 rDenseTmp (toWord ((sz + 7) / 8)) (by omega) (by decide)
    generalize M3.setIfInBounds rDenseTmp (toWord ((sz + 7) / 8)) = M4 at z4 t4' f4 ⊢
    rw [hcons]; dsimp only [Prim.run]
    obtain ⟨z5, p5', f5⟩ := hstepC M4 rDensePos 5 (by omega) (by decide)
    generalize M4.setIfInBounds rDensePos 5 = M5 at z5 p5' f5 ⊢
    rw [hcons]; dsimp only [Prim.run]
    have h5t : rd M5 rDenseTmp = toWord ((sz + 7) / 8) := (f5 _ hTP).trans t4'
    rw [h5t, p5', show (5 : Word) = toWord 5 from rfl, add_toWord, Nat.add_comm]
    obtain ⟨z6, t6', f6⟩ := hstepC M5 rDenseTmp (toWord (5 + (sz + 7) / 8)) (by omega) (by decide)
    generalize M5.setIfInBounds rDenseTmp (toWord (5 + (sz + 7) / 8)) = M6 at z6 t6' f6 ⊢
    rw [hcons]; dsimp only [Prim.run, runPrims, List.foldl_nil]
    obtain ⟨_, p7', f7⟩ := hstepC M6 rDensePos (toWord pLSlot) (by omega) (by decide)
    exact ⟨(f7 _ hTP).trans t6', p7'⟩
  obtain ⟨hTmp2, hPos2⟩ := hTmp2_Pos2 (semXIR I p1 s) hM1.1 hTmp1
  have hO : (semXIR I dynPLIR s).o = s.o := sem_o I dynPLIR s hasOut_dynPLIR
  refine ⟨inv_sem I wf_dynPLIR hInv, size_sem I dynPLIR s, hO, fun i hi => ?_⟩
  have hDynEq : semXIR I dynPLIR s = semXIR I (.store rDensePos rDenseTmp) (semXIR I (.blk b2) (semXIR I p1 s)) := by
    simp only [dynPLIR, p1, b2, semXIR_seq]
  rw [hDynEq]
  have hsz2 : pLSlot < (semXIR I (.blk b2) (semXIR I p1 s)).M.size := by
    simpa only [size_sem] using hRoom
  have hiTmp : i ≠ cTmp := by simp only [regs, cTmp] at *; omega
  have hpL_ge : regs ≤ pLSlot := by simp only [regs, pLSlot, denseBase]; norm_num
  have hpL_lt : pLSlot < 2 ^ 64 := by simp only [pLSlot, denseBase]; norm_num
  have hFr : rd (semXIR I (.blk b2) (semXIR I p1 s)).M i = rd s.M i :=
    (hframe I (.blk b2) _ lo2 i hi).trans (hframe I p1 s lo1 i hi)
  generalize semXIR I (.blk b2) (semXIR I p1 s) = s2 at hM2 hTmp2 hPos2 hsz2 hFr ⊢
  exact (rd_storeM hM2 hPos2 hpL_ge hpL_lt hsz2 (by decide) (by decide) hiTmp).trans (by rw [hTmp2, hFr])

/-- Load `M[pLSlot]` into register `d` using `rDensePos` as scratch and restoring `rDensePos := 0`. -/
def loadPL (d : Nat) : XIR :=
  .seq (.blk [.const rDensePos (toWord pLSlot)])
    (.seq (.load d rDensePos) (.blk [.const rDensePos 0]))

theorem wf_loadPL (d : Nat) (hd : 4 ≤ d) : WF (loadPL d) := by
  simp +decide [loadPL, WF, Prim.dst, rDensePos, hd]

theorem noLoop_loadPL (d : Nat) : NoLoopT (loadPL d) := by
  simp [loadPL, NoLoopT]

theorem loadPL_eq_const (I : Array Word) (s : St) (d : Nat) (hInv : Inv s.M)
    (hZero : DenseScratchZero s) (hd : d ≠ rDensePos) :
    semXIR I (loadPL d) s = semXIR I (.blk [.const d (rd s.M pLSlot)]) s := by
  have hs := hInv.1; simp only [regs] at hs
  have hPos : rDensePos < s.M.size := by unfold rDensePos; omega
  have hPLNat : (toWord pLSlot).toNat = pLSlot := toNat_toWord (by simp only [pLSlot, denseBase]; norm_num)
  have hsepPL : pLSlot ≠ rDensePos := by decide
  have hzP : rd s.M rDensePos = 0 := hZero.1
  unfold loadPL
  simp only [semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  congr 1
  rw [rd_set_self hPos, hPLNat, rd_set_ne (Ne.symm hsepPL)]
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases hiP : i = rDensePos
  · subst i
    rw [rd_set_self (by simpa only [size_set] using hPos), rd_set_ne hd, hzP]
  · rw [rd_set_ne (Ne.symm hiP)]
    by_cases hiD : i = d
    · subst i
      by_cases hfit : d < s.M.size
      · rw [rd_set_self (by simpa only [size_set] using hfit), rd_set_self hfit]
      · simp only [rd_set, size_set, hfit, and_false, ite_false, rd_set_ne (Ne.symm hiP)]
    · rw [rd_set_ne (Ne.symm hiD), rd_set_ne (Ne.symm hiP), rd_set_ne (Ne.symm hiD)]

theorem loadPL_eq_const_val (I J : Array Word) (s : St) (d pL : Nat) (hInv : Inv s.M)
    (hZero : DenseScratchZero s) (hd : d ≠ rDensePos) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR I (loadPL d) s = semXIR J (.blk [.const d (toWord pL)]) s := by
  rw [loadPL_eq_const I s d hInv hZero hd, hPL]; rfl

/-- Dynamic-`pL` dense tape read at `M[pLSlot]` into `d`. -/
def denseReadAtDyn (d : Nat) : XIR :=
  .seq (loadPL rA) (denseInput d rA)

/-- Dynamic-`pL` log word counter reading `pL` from `M[pLSlot]`. -/
def denseCntDyn : XIR :=
  .seq (.seq (.seq (.seq (loadPL rP) (.blk [.op .add rP rP cOne])) (denseReadAtDyn rN))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody))
    (.seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd]))

/-- Dynamic-`pL` chain start block reading `pL` from `M[pLSlot]`. -/
def startDyn : XIR :=
  .seq (loadPL rWp)
    (.blk [.op .add rWp rWp cOne, .const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1,
      .const rTo 0, .const rMt 0])

/-- Dynamic-`pL` dense chain scan (replaces fixed-`pL` `denseChain` with zero bucket cloning). -/
def denseChainDyn (N : Nat) (tab : List Word) (sd : XIR) : XIR :=
  .seq (.seq denseCntDyn (.seq (storesIR chB tab) (.seq sd startDyn)))
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))

theorem wf_startDyn : WF startDyn :=
  ⟨wf_loadPL rWp (by decide), by simp +decide [WF, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]⟩

theorem noLoop_startDyn : NoLoopT startDyn := ⟨noLoop_loadPL rWp, trivial⟩

end Lvm6.CompactB
