-- Dense front recovery and virtual-tape chain machine for compact Shape B (`ShortFrontB` / `DIET-Wire`).
-- Adapted from `ShortFrontMachine` / `ShortFrontDenseIO` / `ShortFrontChain` / `SmallCapsVirtualTape`
-- Focus fast adaptation of ArthurOstapenko bdf611d, 22576 logical and 21207 physical bytes.
import FocusFront
import Lvm6XTop
import LvmXDecCost

set_option autoImplicit false

namespace Lvm6.FocusWire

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

private theorem pow_split (off : Nat) (ho : off ≤ 8) :
    256 ^ 8 = 256 ^ off * 256 ^ (8 - off) := by
  rw [← Nat.pow_add, Nat.add_sub_of_le ho]

theorem concat_div (a b : List UInt8) (ha : a.length = 8) (off : Nat) (ho : off ≤ 8) :
    ofLE (a ++ b) / 256 ^ off = ofLE a / 256 ^ off + 256 ^ (8 - off) * ofLE b := by
  rw [ofLE_concat, ha, pow_split off ho, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]

theorem unaligned_word (a b : List UInt8) (ha : a.length = 8) (hb : b.length = 8)
    (off : Nat) (ho : off ≤ 8) :
    (toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off)) =
      toWord (ofLE ((a ++ b).drop off)) := by
  apply BitVec.eq_of_toNat_eq
  have ba : ofLE a < 2 ^ 64 := by simpa [ha] using ofLE_lt a
  have bb : ofLE b < 2 ^ 64 := by simpa [hb] using ofLE_lt b
  have f : off ≤ (a ++ b).length := by simp [ha, hb]; omega
  have h1 : 2 ^ (8 * off) = 256 ^ off := by rw [Nat.pow_mul]
  have h2 : 2 ^ (64 - 8 * off) = 256 ^ (8 - off) := by
    rw [show 64 - 8 * off = 8 * (8 - off) by omega, Nat.pow_mul]
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, toNat_toWord ba, toNat_toWord bb]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, h1, h2, ← ofLE_drop_div _ _ f, concat_div a b ha off ho]
  simp [toWord, Nat.add_mod_mod, Nat.mul_comm]

theorem extract_bytes (a b : List UInt8) (ha : a.length = 8) (hb : b.length = 8)
    (off width : Nat) (ho : off ≤ 8) (hw : width ≤ 8) :
    ((toWord (ofLE a) >>> (8 * off)) + (toWord (ofLE b) <<< (64 - 8 * off))) &&&
        toWord (256 ^ width - 1) =
      toWord (ofLE (((a ++ b).drop off).take width)) := by
  rw [unaligned_word a b ha hb off ho]
  apply BitVec.eq_of_toNat_eq
  have f : width ≤ ((a ++ b).drop off).length := by simp [ha, hb]; omega
  have hpow : 256 ^ width ≤ 2 ^ 64 :=
    (Nat.pow_le_pow_right (by decide : 0 < 256) hw).trans (by decide)
  have wpos : 0 < 256 ^ width := by positivity
  have hm : 256 ^ width ∣ 2 ^ 64 := ⟨256 ^ (8 - width), pow_split width hw⟩
  have hbits : 256 ^ width = 2 ^ (8 * width) := by rw [Nat.pow_mul]
  have small := ofLE_lt (((a ++ b).drop off).take width)
  rw [List.length_take, Nat.min_eq_left f] at small
  rw [BitVec.toNat_and, toNat_toWord (by omega : 256 ^ width - 1 < 2 ^ 64),
    toNat_toWord (by omega : ofLE (((a ++ b).drop off).take width) < 2 ^ 64),
    hbits, Nat.and_two_pow_sub_one_eq_mod, ← hbits]
  simp only [toWord, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ hm, ofLE_take_mod _ _ f]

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

def denseReadAt (d pos : Nat) : XIR :=
  .seq (.blk [.const rA (toWord pos)]) (denseInput d rA)

def denseCntBody : XIR :=
  .seq (denseInput rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
    .op .add rP rP rKc]))

def denseCnt (pL : Nat) : XIR :=
  .seq (.seq (.seq (.blk [.const rP (toWord (pL + 1))]) (denseReadAt rN pL))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody))
    (.blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd])

def denseChain (pL N : Nat) (tab : List Word) (sd : XIR) : XIR :=
  .seq (.seq (denseCnt pL) (.seq (storesIR chB tab) (.seq sd (.blk (startPs pL)))))
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))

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

theorem wf_recoverPrefixB : WF recoverPrefixB := prefix_fold_wf frontSlots.zipIdx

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

theorem noLoop_recoverPrefixB : NoLoopT recoverPrefixB := noLoop_recoverList _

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

theorem hasOut_recoverPrefixB : hasOut recoverPrefixB = false := hasOut_recoverList _

theorem outs_recoverList (xs : List ((Nat × Nat) × Nat)) (t : Nat) : outs (recoverList xs) t = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have noOne : outs (recoverSlot x.2 x.1) t = 0 := by
      unfold recoverSlot recoverWord joinedWord
      dsimp only
      split
      · simp [outs]
      · split
        · simp [outs]
        · split <;> (first | split | skip) <;>
            simp [outs, alignPair, maskWord, readAt]
    change outs (recoverSlot x.2 x.1) t + outs (recoverList xs) t = 0
    rw [noOne, ih]

theorem outs_recoverPrefixB (t : Nat) : outs recoverPrefixB t = 0 := outs_recoverList _ t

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

theorem cost_recoverPrefixB (t : Nat) : cost recoverPrefixB t ≤ 41 * denseWordsB + 1 := by
  have h := cost_recoverList frontSlots.zipIdx t
  rw [List.length_zipIdx, frontSlots_length] at h
  exact h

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

private theorem map_fst_zipIdx_eq {α : Type} (xs : List α) (k : Nat) :
    (xs.zipIdx k).map Prod.fst = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx_cons, ih]

set_option maxRecDepth 24000 in
theorem sizeIR_recoverPrefixB : sizeIR recoverPrefixB ≤ 41000 := by
  rw [recoverPrefixB, size_recoverList]
  have hmap : (frontSlots.zipIdx.map fun x => recoveryCount x.1) = frontSlots.map recoveryCount := by
    change (frontSlots.zipIdx.map (recoveryCount ∘ Prod.fst)) = _
    rw [← List.map_map, map_fst_zipIdx_eq]
  rw [hmap]
  have hsum : (frontSlots.map recoveryCount).sum + 1 ≤ 41000 := by decide +kernel
  exact hsum

theorem wf_resetDenseB : WF resetDenseB := by
  simp +decide [resetDenseB, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux]

theorem noLoop_resetDenseB : NoLoopT resetDenseB := trivial
theorem hasOut_resetDenseB : hasOut resetDenseB = false := rfl
theorem outs_resetDenseB (t : Nat) : outs resetDenseB t = 0 := rfl
theorem cost_resetDenseB (t : Nat) : cost resetDenseB t = 5 := rfl
theorem sizeIR_resetDenseB : sizeIR resetDenseB = 5 := rfl

theorem wf_denseInput (d a : Nat) (hd : 4 ≤ d) : WF (denseInput d a) := by
  simp +decide [denseInput, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux, hd]

theorem noLoop_denseInput (d a : Nat) : NoLoopT (denseInput d a) := by
  simp [denseInput, NoLoopT]

theorem wf_denseCntBody : WF denseCntBody :=
  ⟨wf_denseInput _ _ (by decide), by simp +decide [ceil8Ps, WF, Prim.dst, rP, rQL, rT1, rT2, rKc]⟩

theorem wf_denseCnt (p : Nat) : WF (denseCnt p) := by
  unfold denseCnt denseReadAt
  refine ⟨⟨⟨?_, ?_, wf_denseInput _ _ (by decide)⟩, ⟨by decide, by decide, by decide⟩,
    by decide, ?_, wf_denseCntBody⟩, ?_⟩
  · simp +decide [WF, Prim.dst, rP]
  · simp +decide [WF, Prim.dst, rA]
  · simp +decide [denseCntBody, denseInput, ceil8Ps, Writes, Prim.dst, rCW,
      rP, rQL, rT1, rT2, rKc, rDensePos, rDenseTmp, rDenseAux]
  · simp +decide [WF, Prim.dst, rKd, rCn5]

theorem wf_denseWord (N : Nat) : WF (denseWord N) := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, WF, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0,
    rS1, rS2, rS3, rKd, rMk5, rKc, rT2, cTmp, rDensePos, rDenseTmp, rDenseAux]

theorem not_writes_denseWord_rCC (N : Nat) : ¬ Writes (denseWord N) Lvm.X.rCC := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, Writes, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0, rS1,
    rS2, rS3, rKd, rMk5, rKc, rT2, cTmp, Lvm.X.rCC, rDensePos, rDenseTmp, rDenseAux]

theorem wf_denseChain (p n : Nat) (table : List Word) : WF (denseChain p n table sd6) := by
  refine ⟨⟨wf_denseCnt p, wf_storesIR _ _, wf_sd6, ?_⟩,
    ⟨by decide, by decide, by decide⟩, by decide, not_writes_denseWord_rCC n, wf_denseWord n⟩
  simp +decide [startPs, WF, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]

private theorem denseStores_noOut : ∀ (b : ℕ) (ws : List Word), hasOut (storesIR b ws) = false
  | _, [] => rfl
  | b, _ :: ws => by simp only [storesIR, hasOut, denseStores_noOut (b + 1) ws, Bool.or_false]

theorem hasOut_denseChain (p n : Nat) (table : List Word) : hasOut (denseChain p n table sd6) = false := by
  simp [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    hasOut, denseStores_noOut, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR, nextPre,
    stNext, sd6]

theorem outs_denseChain (p n : Nat) (table : List Word) (t : Nat) :
    outs (denseChain p n table sd6) t = 0 := by
  simp [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    outs, outs_storesIR, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR, nextPre, stNext, sd6]

theorem cost_denseChain_le (p n : Nat) (table : List Word) (t : Nat) :
    cost (denseChain p n table sd6) t ≤ 128 + 9 * table.length + 240 * t := by
  simp only [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext,
    ceil8Ps, startPs, sd6, cost, cost_storesIR, blkSteps, List.length_cons, List.length_nil,
    List.length_append, Aff.eval, Nat.one_mul, Nat.div_one]
  norm_num; omega

theorem size_denseChain_le (p n : Nat) (table : List Word) :
    sizeIR (denseChain p n table sd6) ≤ 512 + 10 * table.length := by
  simp only [denseChain, denseCnt, denseCntBody, denseReadAt, denseWord, denseInput, denseQuery,
    lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext,
    ceil8Ps, startPs, sd6, sizeIR, size_storesIR, blkSteps, List.length_cons, List.length_nil,
    List.length_append, Aff.eval]
  norm_num; omega

/-! ## 4. Dense I/O semantics (`denseInput_exact`) -/

def DenseTape (physical virtual : Array Word) (s : St) : Prop :=
  ∀ a : Word, virtual.getD a.toNat 0 =
    if 5 ≤ a.toNat ∧ a.toNat < 5 + denseWordsB then
      Lvm.X.rd s.M (denseBase + (a.toNat - 5))
    else physical.getD a.toNat 0

def DenseScratchZero (s : St) : Prop :=
  Lvm.X.rd s.M rDensePos = 0 ∧ Lvm.X.rd s.M rDenseTmp = 0 ∧ Lvm.X.rd s.M rDenseAux = 0

def separate (d : Nat) : Prop := d ≠ rDensePos ∧ d ≠ rDenseTmp ∧ d ≠ rDenseAux

theorem logical_address (a : Word) :
    (a - 5).toNat < denseWordsB ↔ 5 ≤ a.toNat ∧ a.toNat < 5 + denseWordsB := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 5 + a.toNat) % 2 ^ 64 < denseWordsB ↔ _
  have hUpper := a.isLt
  simp only [denseWordsB] at *
  by_cases hLow : 5 ≤ a.toNat
  · have cut : 2 ^ 64 - 5 + a.toNat = 2 ^ 64 + (a.toNat - 5) := by omega
    rw [cut, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), and_iff_right hLow]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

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

theorem DenseTape.transfer {physical virtual : Array Word} {a b : St}
    (h : DenseTape physical virtual a)
    (keep : ∀ j < denseWordsB, Lvm.X.rd b.M (denseBase + j) = Lvm.X.rd a.M (denseBase + j)) :
    DenseTape physical virtual b := by
  intro address
  rw [h address]
  split
  · rename_i fit
    rw [keep _ (by omega)]
  · rfl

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

private theorem nat_registers (s : St) (h : Inv s.M) :
    rDensePos < s.M.size ∧ rDenseTmp < s.M.size ∧ rDenseAux < s.M.size := by
  have hSz := h.1
  change 256 ≤ s.M.size at hSz
  unfold rDensePos rDenseTmp rDenseAux
  omega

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

theorem dense_prepare (physical : Array Word) (s : St) (a : Nat) (hInv : Inv s.M)
    (ha : separate a) (hz : DenseScratchZero s) :
    let j := Lvm.X.rd s.M a - 5
    let flag := XOp.ltu.eval j (toWord denseWordsB)
    semXIR physical (.blk [.const rDenseTmp 5, .op .sub rDensePos a rDenseTmp,
      .const rDenseTmp (toWord denseWordsB), .op .ltu rDenseTmp rDensePos rDenseTmp]) s =
      ⟨setScratch s.M j flag 0, s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  obtain ⟨hApos, hAtmp, hAaux⟩ := ha
  have hPt : rDensePos ≠ rDenseTmp := by decide
  have hTp : rDenseTmp ≠ rDensePos := by decide
  have hAT : rDenseAux ≠ rDenseTmp := by decide
  have hAP : rDenseAux ≠ rDensePos := by decide
  have hPA : rDensePos ≠ rDenseAux := by decide
  have hTA : rDenseTmp ≠ rDenseAux := by decide
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, size_set,
    rd_set_ne, Ne.symm hAtmp, hTp, hPt, hAT, hAP, hPA, hTA, rd_set_self hTmp,
    rd_set_self hPos, XOp.eval, St.mk.injEq]
  change _ = setScratch s.M _ _ _ ∧ _
  constructor
  · apply mem_eq_of_reads (by simp)
    intro i
    have hzA := hz.2.2
    by_cases hs1 : i = rDensePos
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hPt, hTp, hAT, hAP, hPA, hTA, XOp.eval, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs2 : i = rDenseTmp
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hPt, hTp, hAT, hAP, hPA, hTA, XOp.eval, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs3 : i = rDenseAux
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hPt, hTp, hAT, hAP, hPA, hTA, hzA, XOp.eval]
    · simp [setScratch, rd_set_ne (Ne.symm hs1), rd_set_ne (Ne.symm hs2), rd_set_ne (Ne.symm hs3)]
  · trivial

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

theorem offset_base_value (j : Word) (fit : j.toNat < denseWordsB) :
    (j + toWord denseBase).toNat = denseBase + j.toNat := by
  rw [BitVec.toNat_add, toNat_toWord (by decide), Nat.mod_eq_of_lt]
  · omega
  · change j.toNat + 33488896 < 2 ^ 64
    unfold denseWordsB at fit
    omega

theorem address_index (address : Word) (h : 5 ≤ address.toNat) :
    (address - 5).toNat = address.toNat - 5 := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 5 + address.toNat) % 2 ^ 64 = _
  have adjust : 2 ^ 64 - 5 + address.toNat = 2 ^ 64 + (address.toNat - 5) := by omega
  have top := address.isLt
  rw [adjust, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem reset_blocks (I : Array Word) (s : St) :
    semXIR I (.blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]) s =
      ⟨setScratch s.M 0 0 0, s.o⟩ := rfl

private theorem select_scratch (M : Mem) (p q r x y : Word) :
    ((setScratch M p q r).setIfInBounds rDenseAux y).setIfInBounds rDensePos x =
      setScratch M x q y := by
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases hp : i = rDensePos
  · subst i
    by_cases fit : 212 < M.size <;> simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux, fit]
  by_cases hq : i = rDenseTmp
  · subst i
    simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux]
  by_cases hr : i = rDenseAux
  · subst i
    simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux]
  · simp [setScratch, rd_set, Ne.symm hp, Ne.symm hq, Ne.symm hr]

theorem dense_load (I : Array Word) (s : St) (j : Word) (d : Nat)
    (hInv : Inv s.M) (hIdx : j.toNat < denseWordsB) :
    semXIR I (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
      (.load d rDensePos)) ⟨setScratch s.M j 1 0, s.o⟩ =
      ⟨(setScratch s.M (j + toWord denseBase) 1 (toWord denseBase)).setIfInBounds
        d (Lvm.X.rd s.M (denseBase + j.toNat)), s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have hsep : separate (denseBase + j.toNat) := by
    unfold separate rDensePos rDenseTmp rDenseAux denseBase
    omega
  simp only [semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
    rd_set_ne (show rDenseAux ≠ rDensePos by decide), read_scratch_pos _ _ _ _ hPos,
    rd_set_self (show rDenseAux < (setScratch s.M j 1 0).size by simpa using hAux), XOp.eval,
    select_scratch]
  rw [offset_base_value _ hIdx, rd_setScratch_other _ _ _ _ _ hsep]

theorem denseInput_exact (physical virtual : Array Word) (s : St) (d a : Nat)
    (hInv : Inv s.M) (hTape : DenseTape physical virtual s) (hZero : DenseScratchZero s)
    (hd : separate d) (ha : separate a) :
    semXIR physical (denseInput d a) s = semXIR virtual (.input d a) s := by
  let address := Lvm.X.rd s.M a
  let j := address - 5
  have hj : j.toNat < denseWordsB ↔ 5 ≤ address.toNat ∧ address.toNat < 5 + denseWordsB :=
    logical_address address
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have flag : XOp.ltu.eval j (toWord denseWordsB) = if j.toNat < denseWordsB then 1 else 0 := by
    simp only [XOp.eval, BitVec.lt_def, toNat_toWord (by decide : denseWordsB < 2 ^ 64)]
  unfold denseInput
  rw [semXIR_seq, dense_prepare physical s a hInv ha hZero]
  change semXIR physical _ ⟨setScratch s.M j (XOp.ltu.eval j (toWord denseWordsB)) 0, s.o⟩ = _
  rw [flag]
  by_cases fits : j.toNat < denseWordsB
  · rw [if_pos fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp,
      if_neg (by decide : (1 : Word) ≠ 0), dense_load physical s j d hInv fits, reset_blocks]
    simp only [reset_after_write s.M d _ _ _ _ hZero hd, semXIR]
    have hFit := hj.mp fits
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, if_pos hFit, address_index address hFit.1]
  · rw [if_neg fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp, if_pos rfl, reset_blocks]
    simp only [semXIR, rd_setScratch_other _ _ _ _ _ ha]
    rw [reset_after_write s.M d _ _ _ _ hZero hd]
    have hn : ¬ (5 ≤ address.toNat ∧ address.toNat < 5 + denseWordsB) := fun h => fits (hj.mpr h)
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, if_neg hn]

/-! ## 5. `denseChain` exact equivalence with `chainIR` on virtual tape -/

structure DenseState (physical virtual : Array Word) (s : St) : Prop where
  inv : Inv s.M
  tape : DenseTape physical virtual s
  scratch : DenseScratchZero s

theorem denseRegion_high (i : Nat) : regs ≤ denseBase + i := by
  change 256 ≤ 33488896 + i
  omega

theorem DenseState.frame {physical virtual : Array Word} {s : St} {p : XIR}
    (h : DenseState physical virtual s) (wf : WF p) (lo : Lo p)
    (hPos : ¬ Writes p rDensePos) (hTmp : ¬ Writes p rDenseTmp) (hAux : ¬ Writes p rDenseAux) :
    DenseState physical virtual (semXIR virtual p s) := by
  refine ⟨inv_sem _ wf h.inv, h.tape.transfer (fun i _ => hframe virtual p s lo _ (denseRegion_high i)), ?_⟩
  obtain ⟨a, b, c⟩ := h.scratch
  refine ⟨?_, ?_, ?_⟩
  · exact (Lvm.X.frame virtual p s wf h.inv rDensePos (by decide) hPos).trans a
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseTmp (by decide) hTmp).trans b
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseAux (by decide) hAux).trans c

theorem DenseState.input {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d a : Nat) (hd : separate d) (ha : separate a)
    (lo : d < regs) (hw : 4 ≤ d) :
    DenseState physical virtual (semXIR physical (denseInput d a) s) := by
  rw [denseInput_exact physical virtual s d a h.inv h.tape h.scratch hd ha]
  rcases hd with ⟨hp, ht, hA⟩
  exact h.frame hw lo (Ne.symm hp) (Ne.symm ht) (Ne.symm hA)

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

theorem DenseState.block {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (ps : List Prim)
    (regsOnly : ∀ p ∈ ps, 4 ≤ p.dst ∧ p.dst < regs ∧ separate p.dst) :
    DenseState physical virtual (semXIR virtual (.blk ps) s) := by
  apply h.frame
  · intro p mem; exact (regsOnly p mem).1
  · intro p mem; exact (regsOnly p mem).2.1
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.1 eq
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.2.1 eq
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.2.2 eq

theorem denseQuery_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseQuery s = semXIR virtual qryIR s := by
  let pred : List Prim := [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]
  let qPos : List Prim := [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]
  let header : XIR := .seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4)
  let tail : List Prim := [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]
  let entry := semXIR virtual (.blk pred) s
  have hs : DenseState physical virtual entry := h.block pred (by
    simp +decide [pred, Prim.dst, separate, rKj, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hr : DenseState physical virtual (semXIR virtual (.blk qPos) entry) := hs.block qPos (by
    simp +decide [qPos, Prim.dst, separate, rAd4, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (denseInput rE rAd4))) (.blk tail))) s =
    semXIR virtual (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (.input rE rAd4))) (.blk tail))) s
  simp only [semXIR_seq, sem_other_tape physical virtual (.blk pred) trivial,
    sem_other_tape physical virtual (.blk tail) trivial, semXIR_ite]
  change semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR physical (denseInput rE rAd4) (semXIR physical (.blk qPos) entry)
    else semXIR physical header entry) =
    semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR virtual (.input rE rAd4) (semXIR virtual (.blk qPos) entry)
    else semXIR virtual header entry)
  rw [sem_other_tape physical virtual (.blk qPos) trivial,
    denseInput_exact physical virtual _ _ _ hr.inv hr.tape hr.scratch (by unfold separate; decide) (by unfold separate; decide),
    sem_other_tape physical virtual header (by exact ⟨trivial, trivial⟩)]

theorem noTape_ans (n : Nat) : noTape (ansIR n) := by
  simp [noTape, ansIR, lastIR, recIR, recPre, st4IR, stNext, nextIR, nextPre]

theorem denseWord_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (h : DenseState physical virtual s) :
    semXIR physical (denseWord n) s = semXIR virtual (wordIR n) s := by
  let flag : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let lt : List Prim := [.op .ltu rZ rQw rEo]
  let inc : List Prim := [.op .add rWp rWp cOne]
  let s0 := semXIR virtual (.input rWd rWp) s
  let entry := semXIR virtual (.blk flag) s0
  let body := semXIR virtual (.blk lt) entry
  have d : separate rWd := by unfold separate; decide
  have a : separate rWp := by unfold separate; decide
  have h0 : DenseState physical virtual s0 := by
    unfold s0
    rw [← denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a]
    exact h.input rWd rWp d a (by decide) (by decide)
  have hEntry : DenseState physical virtual entry := h0.block flag (by
    simp +decide [flag, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hBody : DenseState physical virtual body := hEntry.block lt (by
    simp +decide [lt, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (denseInput rWd rWp) (.seq (.blk flag)
    (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) denseQuery))) (.blk inc)))) s =
    semXIR virtual (.seq (.input rWd rWp) (.seq (.blk flag)
      (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) qryIR))) (.blk inc)))) s
  simp only [semXIR_seq, semXIR_ite, denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a,
    sem_other_tape physical virtual (.blk flag) trivial, sem_other_tape physical virtual (.blk lt) trivial,
    sem_other_tape physical virtual (.blk inc) trivial, sem_other_tape physical virtual lenIR trivial,
    sem_other_tape physical virtual (ansIR n) (noTape_ans n)]
  rw [denseQuery_exact physical virtual body hBody]

theorem DenseState.record {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) (p : Nat)
    (hp : p + 1 < 2 ^ 11) (hIndex : Lvm.X.rd s.M rPi = toWord p) :
    DenseState physical virtual (semXIR virtual recIR s) := by
  obtain ⟨_, _, _, _, heap, regsStable, inv⟩ := recIR_sem virtual s h.inv hp hIndex size
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    rw [heap _ (denseRegion_high j)]
    have absent : ¬ (ansB + 4 * p ≤ denseBase + j ∧ denseBase + j < ansB + 4 * p + 4) := by
      unfold ansB denseBase; omega
    have absent' : ¬ (hB ≤ denseBase + j ∧ denseBase + j < hB + 4) := by
      unfold hB denseBase; omega
    rw [if_neg absent, if_neg absent']
  · refine ⟨?_, ?_, ?_⟩
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.2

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

theorem DenseState.last {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (lastIR n) s) := by
  let initial := semXIR virtual (.blk (lastPs n)) s
  have initialGood : DenseState physical virtual initial := h.block _ (by
    simp +decide [lastPs, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have initialSz : chEnd ≤ initial.M.size := by
    rw [show initial.M.size = s.M.size from size_sem ..]; exact hs
  have index : Lvm.X.rd initial.M rPi = Lvm.X.rd s.M rPi := by
    unfold initial
    apply Lvm.X.frame virtual _ s
    · simp +decide [lastPs, WF, Prim.dst, rKd, rZ]
    · exact h.inv
    · decide
    · simp +decide [lastPs, Writes, Prim.dst, rKd, rZ, rPi]
  rw [lastIR_eq, semXIR_seq, semXIR_seq, semXIR_ite]
  change DenseState physical virtual (semXIR virtual (.blk [.const rEo 0])
    (if Lvm.X.rd initial.M rZ = 0 then semXIR virtual (.blk []) initial else semXIR virtual recIR initial))
  split
  · exact initialGood.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · rename_i hz
    let p := (Lvm.X.rd s.M rPi).toNat
    have hp : p < n := by
      by_contra no
      exact hz (last_pred_zero h.inv n (by omega) (by omega))
    have hIdx : Lvm.X.rd initial.M rPi = toWord p := by
      rw [index]; simp [p, toWord]
    exact (initialGood.record initialSz p (by omega) hIdx).block _ (by
      simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])

theorem DenseState.answers {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (ansIR n) s) := by
  let start := semXIR virtual (.blk ansPs) s
  have state : DenseState physical virtual start := h.block _ (by
    simp +decide [ansPs, setSPs, Prim.dst, separate, rKd, rZ, rKj, rMk5, rS0, rS1, rS2, rS3,
      regs, rDensePos, rDenseTmp, rDenseAux])
  have size : chEnd ≤ start.M.size := by
    rw [show start.M.size = s.M.size from size_sem ..]; exact hs
  rw [ansIR, semXIR_seq, semXIR_ite]
  split
  · exact state.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · exact state.last size n hn

theorem DenseState.word {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (wordIR n) s) := by
  let initialLoad := semXIR virtual (.input rWd rWp) s
  let w2 : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let check : List Prim := [.op .ltu rZ rQw rEo]
  let upd : List Prim := [.op .add rWp rWp cOne]
  have good : DenseState physical virtual initialLoad := h.frame
    (by simp +decide [WF, rWd]) (by simp +decide [Lo, rWd, regs])
    (by simp +decide [Writes, rWd, rDensePos]) (by simp +decide [Writes, rWd, rDenseTmp])
    (by simp +decide [Writes, rWd, rDenseAux])
  let before := semXIR virtual (.blk w2) initialLoad
  let after := semXIR virtual (.blk check) before
  have next : DenseState physical virtual before := good.block _ (by
    simp +decide [w2, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have checked : DenseState physical virtual after := next.block _ (by
    simp +decide [check, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have afterSize : chEnd ≤ after.M.size := by
    dsimp only [after, before, initialLoad]; simp only [size_sem]; exact hs
  change DenseState physical virtual
    (semXIR virtual (.seq (.input rWd rWp) (.seq (.blk w2)
      (.seq (.ite rZ lenIR (.seq (.blk check) (.ite rZ (ansIR n) qryIR))) (.blk upd)))) s)
  simp only [semXIR_seq, semXIR_ite]
  apply DenseState.block
  · split
    · split
      · exact checked.frame wf_qryIR lo_qryIR
          (by simp +decide [qryIR, Writes, Prim.dst, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDensePos])
          (by simp +decide [qryIR, Writes, Prim.dst, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseTmp])
          (by simp +decide [qryIR, Writes, Prim.dst, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseAux])
      · exact checked.answers afterSize n hn
    · exact next.frame wf_lenIR lo_lenIR
        (by simp +decide [lenIR, ceil8Ps, Writes, Prim.dst, rQw, rT1, rT2, rMt, rEo, rDensePos])
        (by simp +decide [lenIR, ceil8Ps, Writes, Prim.dst, rQw, rT1, rT2, rMt, rEo, rDenseTmp])
        (by simp +decide [lenIR, ceil8Ps, Writes, Prim.dst, rQw, rT1, rT2, rMt, rEo, rDenseAux])
  · simp +decide [upd, Prim.dst, separate, rWp, regs, rDensePos, rDenseTmp, rDenseAux]

theorem DenseState.keepRegister {physical virtual : Array Word} {s s' : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) (size : s'.M.size = s.M.size)
    (same : ∀ i, c ≠ i → Lvm.X.rd s'.M i = Lvm.X.rd s.M i) : DenseState physical virtual s' := by
  refine ⟨⟨by rw [size]; exact h.inv.1, ?_⟩, h.tape.transfer ?_, ?_⟩
  · intro i hi'; rw [same i (by omega)]; exact h.inv.2 i hi'
  · intro j _; exact same _ (by have hh := denseRegion_high j; omega)
  · exact ⟨(same _ sep.1).trans h.scratch.1, (same _ sep.2.1).trans h.scratch.2.1,
      (same _ sep.2.2).trans h.scratch.2.2⟩

theorem DenseState.dec {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual (decS c s) :=
  h.keepRegister c lo hi sep (size_decS c s) (fun _ h => rd_decS h s)

theorem DenseState.enter {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c n : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual ⟨entryT c n s.M, s.o⟩ :=
  h.keepRegister c lo hi sep (size_entryT c n s.M) (fun _ h => entryT_frame s.M h)

theorem denseLoop_exact (physical virtual : Array Word) (dense plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (eq : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      semXIR physical dense s = semXIR virtual plain s)
    (keep : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      iterL (semXIR physical dense) c bound s = iterL (semXIR virtual plain) c bound s := by
  induction bound with
  | zero => intros; rfl
  | succ bound ih =>
    intro s good size
    simp only [iterL, eq s good size]
    apply ih
    · exact (keep s good size).dec c lo hi sep
    · simpa only [size_decS, size_sem] using size

theorem denseWords_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (hn : n < 2 ^ 11) (good : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    semXIR physical (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord n)) s =
      semXIR virtual (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR n)) s := by
  have sep : separate Lvm.X.rCC := by unfold separate; decide
  simp only [semXIR]
  apply denseLoop_exact physical virtual _ _ Lvm.X.rCC (by decide) (by decide) sep
  · exact fun s h _ => denseWord_exact physical virtual s n h
  · exact fun s h hs => h.word hs n hn
  · exact good.enter Lvm.X.rCC rCn5 (by decide) (by decide) sep
  · simpa only [size_entryT] using size

theorem keepLoop {physical virtual : Array Word} (plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (keep : ∀ s : St, DenseState physical virtual s → DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s →
      DenseState physical virtual (iterL (semXIR virtual plain) c bound s) := by
  induction bound with
  | zero => intro s h; exact h
  | succ n ih => intro s h; exact ih _ ((keep s h).dec c lo hi sep)

theorem denseReadAt_exact (physical virtual : Array Word) (s : St)
    (d pos : Nat) (h : DenseState physical virtual s) (hd : separate d) :
    semXIR physical (denseReadAt d pos) s = semXIR virtual (readAt d pos) s := by
  let setAddress : XIR := .blk [.const rA (toWord pos)]
  let after := semXIR virtual setAddress s
  have hGood : DenseState physical virtual after := h.block _ (by
    simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq setAddress (denseInput d rA)) s =
    semXIR virtual (.seq setAddress (.input d rA)) s
  rw [semXIR_seq, semXIR_seq, sem_other_tape physical virtual setAddress trivial]
  exact denseInput_exact physical virtual after d rA hGood.inv hGood.tape hGood.scratch hd (by unfold separate; decide)

theorem DenseState.readAt {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d pos : Nat) (hd : separate d)
    (lo : 4 ≤ d) (hi : d < regs) :
    DenseState physical virtual (semXIR virtual (Lvm.X.readAt d pos) s) := by
  unfold Lvm.X.readAt
  rw [semXIR_seq]
  have next := h.block [.const rA (toWord pos)] (by
    simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  exact next.frame lo hi (Ne.symm hd.1) (Ne.symm hd.2.1) (Ne.symm hd.2.2)

theorem denseCntBody_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseCntBody s = semXIR virtual cntBody s := by
  rw [denseCntBody, cntBody, semXIR_seq, semXIR_seq,
    denseInput_exact physical virtual s rQL rP h.inv h.tape h.scratch
      (by unfold separate; decide) (by unfold separate; decide)]
  let b : XIR := .blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5, .op .add rP rP rKc])
  exact congrFun (sem_other_tape physical virtual b trivial) _

theorem DenseState.cntBody {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) : DenseState physical virtual (semXIR virtual Lvm.X.cntBody s) := by
  unfold Lvm.X.cntBody
  rw [semXIR_seq]
  have next : DenseState physical virtual (semXIR virtual (.input rQL rP) s) := h.frame
    (by simp +decide [WF, rQL]) (by simp +decide [Lo, rQL, regs])
    (by simp +decide [Writes, rQL, rDensePos]) (by simp +decide [Writes, rQL, rDenseTmp])
    (by simp +decide [Writes, rQL, rDenseAux])
  apply next.block
  simp +decide [ceil8Ps, Prim.dst, separate, rT1, rT2, rP, rKc, regs, rDensePos, rDenseTmp, rDenseAux]

set_option maxHeartbeats 1500000 in
theorem denseCnt_model (physical virtual : Array Word) (s : St) (pL : Nat)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    semXIR physical (denseCnt pL) s = semXIR virtual (cntIR pL) s ∧
      DenseState physical virtual (semXIR virtual (cntIR pL) s) := by
  let start : XIR := .blk [.const rP (toWord (pL + 1))]
  let last : XIR := .blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd]
  let s0 := semXIR virtual start s
  have valid0 : DenseState physical virtual s0 := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have rNSep : separate rN := by unfold separate; decide
  let s1 := semXIR virtual (readAt rN pL) s0
  have valid1 : DenseState physical virtual s1 := valid0.readAt rN pL rNSep (by decide) (by decide)
  have separateCount : separate rCW := by unfold separate; decide
  let loopStart : St := ⟨entryT rCW rN s1.M, s1.o⟩
  let count := (Lvm.X.rd loopStart.M rCW).toNat
  have validLoop : DenseState physical virtual loopStart :=
    valid1.enter rCW rN (by decide) (by decide) separateCount
  have sizeLoop : chEnd ≤ loopStart.M.size := by
    simpa only [loopStart, s1, s0, size_entryT, size_sem] using size
  have same := denseLoop_exact physical virtual denseCntBody cntBody rCW (by decide) (by decide)
    separateCount count (fun ss hh _ => denseCntBody_exact physical virtual ss hh)
    (fun ss hh _ => hh.cntBody) loopStart validLoop sizeLoop
  have keep := keepLoop cntBody rCW (by decide) (by decide) separateCount count
    (fun ss hh => hh.cntBody) loopStart validLoop
  change semXIR physical (.seq (.seq (.seq start (denseReadAt rN pL))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)) last) s =
    semXIR virtual (.seq (.seq (.seq start (readAt rN pL)) (.loopT rCW rN ⟨0, 1, 5⟩ cntBody)) last) s ∧
    DenseState physical virtual (semXIR virtual
      (.seq (.seq (.seq start (readAt rN pL)) (.loopT rCW rN ⟨0, 1, 5⟩ cntBody)) last) s)
  have sameRead := denseReadAt_exact physical virtual (semXIR virtual start s) rN pL valid0 rNSep
  have sameLoop : semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody) s1 =
      semXIR virtual (.loopT rCW rN ⟨0, 1, 5⟩ cntBody) s1 := by
    simpa only [semXIR] using same
  simp only [semXIR_seq, sem_other_tape physical virtual start trivial,
    sem_other_tape physical virtual last trivial]
  rw [sameRead, sameLoop]
  refine ⟨rfl, ?_⟩
  change DenseState physical virtual (semXIR virtual last (iterL (semXIR virtual cntBody) rCW count loopStart))
  exact keep.block _ (by simp +decide [Prim.dst, separate, rKd, rCn5, regs, rDensePos, rDenseTmp, rDenseAux])

theorem noTape_stores (b : Nat) (words : List Word) : noTape (storesIR b words) := by
  induction words generalizing b with
  | nil => trivial
  | cons w rest ih => exact ⟨⟨trivial, trivial⟩, ih _⟩

theorem DenseState.stores {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (tab : List Word) (cap : tab.length ≤ 8192)
    (size : chEnd ≤ s.M.size) : DenseState physical virtual (semXIR virtual (storesIR chB tab) s) := by
  have hs : chB + tab.length ≤ s.M.size := by unfold chB chEnd at *; omega
  have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
  obtain ⟨_, preserves, inv, _⟩ := storesIR_sem virtual tab chB s h.inv (by decide) hs hw
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserves
    · unfold denseBase cTmp; omega
    · unfold denseBase rAd4; omega
    · unfold denseBase rKd; omega
    · right; unfold denseBase chB; omega
  · exact ⟨(preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.2⟩

theorem DenseState.seed {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    DenseState physical virtual (semXIR virtual Lvm6.X.sd6 s) := by
  have preserve := ((Lvm6.X.seedOK_sd6 virtual).2.2 s h.inv size).2.2
  have eq (r : Nat) (hlo : r < regs) (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) :=
    Lvm.X.frame virtual Lvm6.X.sd6 s Lvm6.X.wf_sd6 h.inv r hlo (Lvm6.X.nw_sd6 r h1 h2 h3)
  refine ⟨inv_sem _ Lvm6.X.wf_sd6 h.inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserve _ (denseRegion_high j)
    right; unfold hB denseBase; omega
  · exact ⟨(eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.2⟩

set_option maxHeartbeats 1500000 in
theorem denseChain_exact (physical virtual : Array Word) (s : St) (pL n : Nat) (tab : List Word)
    (hn : n < 2 ^ 11) (hTab : tab.length ≤ 8192) (h : DenseState physical virtual s)
    (size : chEnd ≤ s.M.size) :
    semXIR physical (denseChain pL n tab Lvm6.X.sd6) s =
      semXIR virtual (chainIR pL n tab Lvm6.X.sd6) s := by
  obtain ⟨countEq, countState⟩ := denseCnt_model physical virtual s pL h size
  let afterCnt := semXIR virtual (cntIR pL) s
  let afterTable := semXIR virtual (storesIR chB tab) afterCnt
  let afterSeed := semXIR virtual Lvm6.X.sd6 afterTable
  let start := semXIR virtual (.blk (startPs pL)) afterSeed
  have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
  have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
  have seed := (countState.stores tab hTab hC).seed hT
  have good : DenseState physical virtual start := seed.block _ (by
    simp +decide [startPs, Prim.dst, separate, rWp, rEo, rPi, rTl, rTh, rTo, rMt, regs,
      rDensePos, rDenseTmp, rDenseAux])
  have hFinal : chEnd ≤ start.M.size := by simpa only [start, afterSeed, size_sem] using hT
  unfold denseChain chainIR
  simp only [semXIR_seq, countEq, sem_other_tape physical virtual (storesIR chB tab) (noTape_stores chB tab),
    sem_other_tape physical virtual Lvm6.X.sd6 (by exact ⟨trivial, trivial⟩),
    sem_other_tape physical virtual (.blk (startPs pL)) trivial]
  exact denseWords_exact physical virtual start n hn good hFinal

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

theorem frontSlots_fits (size : Nat) (h : denseBase + denseWordsB ≤ size) :
    ∀ e ∈ frontSlots.zipIdx, SlotFits size e := by
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have valid := of_decide_eq_true (List.all_eq_true.mp frontSlots_valid _ (List.mem_of_getElem? he))
  rw [frontSlots_length] at hi
  change 5 + e.1.1 / 64 + 1 < 2 ^ 64 ∧ denseBase + e.2 < 2 ^ 64 ∧ denseBase + e.2 < size
  unfold denseBase denseWordsB shortFrontBytes at *
  rcases valid with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> exact ⟨by omega, by omega, by omega⟩

theorem frontSlots_unique : (frontSlots.zipIdx.map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

theorem recoverPrefixB_other (I : Array Word) (s : St) (inv : Inv s.M)
    (room : denseBase + denseWordsB ≤ s.M.size)
    {i : Nat} (heap : regs ≤ i) (hout : i < denseBase ∨ denseBase + denseWordsB ≤ i) :
    Lvm.X.rd (semXIR I recoverPrefixB s).M i = Lvm.X.rd s.M i := by
  apply recoverList_other I frontSlots.zipIdx s inv (frontSlots_fits _ room) i heap
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  rw [frontSlots_length] at hi
  omega

/-- After `recoverPrefixB`, RAM `[denseBase, denseBase + 1867)` holds every 8-byte word of `front`. -/
theorem recoveredPrefix_front (c : Digest) (p front : Proof) (L : Log) (s : St)
    (hsz : shortFrontBytes + 16 ≤ p.size) (expanded : expandFront p = some front)
    (inv : Inv s.M) (room : denseBase + denseWordsB ≤ s.M.size)
    {j : Nat} (hj : j < denseWordsB) :
    rd (semXIR (extractorInput c p L).toArray recoverPrefixB s).M (denseBase + j) =
      (packBytes front.data.toList).getD j 0 := by
  obtain ⟨f, entry, word⟩ := expanded_read expanded hj
  have hF := of_decide_eq_true (List.all_eq_true.mp frontSlots_valid _ (List.mem_of_getElem? entry))
  have hit := recoverList_hit (extractorInput c p L).toArray frontSlots.zipIdx s inv
    (frontSlots_fits _ room) frontSlots_unique (f, j) (List.mem_zipIdx_iff_getElem?.mpr entry)
  rw [recoverPrefixB, hit, restored_slot_bits c p L hsz f.1 f.2 hF, ← word, alignedWord front]
  have hfSz := (expandFront_size expanded).1
  rw [hfSz]
  unfold logicalFrontB denseWordsB at *
  omega

/-! ## 7. Virtual tape and `BoundsOk` for `denseChain` -/

private theorem probe_shared_suffix (c : Digest) (p v : Proof) (L : Log)
    (hs : v.size = p.size) (tail : v.data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB)
    (j : Nat) (hstart : denseWordsB ≤ j) (hstop : j < (p.size + 7) / 8) :
    (extractorInput c v L).getD (5 + j) 0 = (extractorInput c p L).getD (5 + j) 0 := by
  have hvirt : j < (v.size + 7) / 8 := by rw [hs]; exact hstop
  have ha := tape_getD_proof c v L hvirt
  have hr := tape_getD_proof c p L hstop
  rw [ha, hr, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hvirt),
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hstop)]
  have cut : logicalFrontB + (8 * j - logicalFrontB) = 8 * j := by
    unfold logicalFrontB denseWordsB at *; omega
  rw [← cut, ← List.drop_drop, tail, List.drop_drop]

theorem tape_length_eq (c : Digest) (p v : Proof) (L : Log) (hs : v.size = p.size) :
    (extractorInput c v L).length = (extractorInput c p L).length := by
  rw [tape_eq c v L, tape_eq c p L]
  simp only [List.length_append, packBytes_length, Array.length_toList, ByteArray.size_data, hs]

theorem tape_outside_prefix (c : Digest) (p v : Proof) (L : Log)
    (hv : v.size = p.size) (tail : v.data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB)
    (index : Nat) (hout : ¬ (5 ≤ index ∧ index < 5 + denseWordsB)) :
    (extractorInput c v L).toArray.getD index 0 =
      (extractorInput c p L).toArray.getD index 0 := by
  rw [getD_toArray, getD_toArray]
  by_cases low : index < 5
  · have headV := tape_len5 c v
    have headP := tape_len5 c p
    rw [tape_eq c v L, tape_eq c p L,
      List.append_assoc (packBytes c.toList ++ [toWord v.size]) (packBytes v.data.toList) (logWords L),
      List.append_assoc (packBytes c.toList ++ [toWord p.size]) (packBytes p.data.toList) (logWords L)]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord v.size]).length by rwa [headV]),
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord p.size]).length by rwa [headP]), hv]
  · let j := index - 5
    have eq : index = 5 + j := by dsimp [j]; omega
    by_cases beforeLog : j < (p.size + 7) / 8
    · rw [eq]
      exact probe_shared_suffix c p v L hv tail j (by omega) beforeLog
    · let pv := (packBytes c.toList ++ [toWord v.size]) ++ packBytes v.data.toList
      let pp := (packBytes c.toList ++ [toWord p.size]) ++ packBytes p.data.toList
      have hV : pv.length = 5 + (p.size + 7) / 8 := by
        unfold pv
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data, hv]
      have hP : pp.length = 5 + (p.size + 7) / 8 := by
        unfold pp
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data]
      have left : extractorInput c v L = pv ++ logWords L := tape_eq c v L
      have right : extractorInput c p L = pp ++ logWords L := tape_eq c p L
      rw [left, right]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : pv.length ≤ index),
        List.getElem?_append_right (by omega : pp.length ≤ index), hV, hP]

def prefixWords (s : St) : List Word :=
  (List.range denseWordsB).map fun j => rd s.M (denseBase + j)

def virtualOf (p : Proof) (s : St) : Proof :=
  bArr (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFrontB)

theorem prefixWords_length (s : St) : (prefixWords s).length = denseWordsB := by
  simp [prefixWords]

theorem virtualOf_size {p : Proof} (s : St) (h : logicalFrontB ≤ p.size) :
    (virtualOf p s).size = p.size := by
  simp only [virtualOf, bArr, ByteArray.size, List.size_toArray, List.length_append,
    wordsBytes_length, prefixWords_length, List.length_drop, Array.length_toList] at h ⊢
  unfold logicalFrontB denseWordsB at *
  omega

theorem virtualOf_tail (p : Proof) (s : St) :
    (virtualOf p s).data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB := by
  simp only [virtualOf, bArr, List.toList_toArray]
  have h : (wordsBytes (prefixWords s)).length = logicalFrontB := by
    rw [wordsBytes_length, prefixWords_length]; decide
  rw [← h, List.drop_append_of_le_length (by omega)]
  simp [h]

theorem virtualOf_word {p : Proof} {s : St} (h : logicalFrontB ≤ p.size) {j : Nat} (hj : j < denseWordsB) :
    (packBytes (virtualOf p s).data.toList).getD j 0 = rd s.M (denseBase + j) := by
  change (packBytes (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFrontB)).getD j 0 = _
  rw [packBytes_appendK _ _ (k := denseWordsB) (by rw [wordsBytes_length, prefixWords_length]),
    packBytes_wordsBytes, if_pos hj]
  simp only [prefixWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

theorem virtualOf_model (c : Digest) (p : Proof) (L : Log) (s : St)
    (h : logicalFrontB ≤ p.size) (inv : Inv s.M) (scratch : DenseScratchZero s) :
    DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s := by
  refine ⟨inv, ?_, scratch⟩
  intro a
  split
  · rename_i inside
    let j := a.toNat - 5
    have eq : a.toNat = 5 + j := by unfold j; omega
    have hj : j < denseWordsB := by unfold j; omega
    have hw : j < ((virtualOf p s).size + 7) / 8 := by
      rw [virtualOf_size s h]
      unfold logicalFrontB denseWordsB at *; omega
    rw [eq, getD_toArray, tape_getD_proof c (virtualOf p s) L hw,
      ← List.getD_eq_getElem _ 0, virtualOf_word h hj, Nat.add_sub_cancel_left]
  · exact tape_outside_prefix c p _ L (virtualOf_size s h) (virtualOf_tail p s) _ (by assumption)

theorem noLoop_denseReadAt (d pos : Nat) : NoLoopT (denseReadAt d pos) :=
  ⟨trivial, noLoop_denseInput ..⟩

theorem noLoop_denseCntBody : NoLoopT denseCntBody :=
  ⟨noLoop_denseInput .., trivial⟩

theorem noLoop_denseWord (n : Nat) : NoLoopT (denseWord n) := by
  simp [denseWord, denseQuery, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR,
    nextPre, stNext, NoLoopT, noLoop_denseInput]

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

private theorem between_tapes_loop_bound (I J : Array Word) (t c n : Nat)
    (cap : Aff) (p q : XIR) (s : St) (loopBound : BoundsOk J t (.loopT c n cap q) s)
    (h : NoLoopT p) :
    BoundsOk I t (.loopT c n cap p) s :=
  ⟨loopBound.1, fun _ _ => boundsOk_of_noLoopT' h _⟩

theorem bounds_denseChain (c : Digest) (p : Proof) (L : Log) (N : Nat) (tab : List Word)
    (hs : logicalFrontB ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (s : St)
    (h : DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s)
    (size : chEnd ≤ s.M.size) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (denseChain (posL p.size) N tab sd6) s := by
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  let t := (extractorInput c p L).length
  let pos := posL p.size
  have vt : (extractorInput c v L).length = t := tape_length_eq c p v L (virtualOf_size s hs)
  have loc : 5 + (v.size + 7) / 8 = pos := by rw [virtualOf_size s hs]; rfl
  have top : (extractorInput c v L).length ≤ 2 ^ 64 := vt.trans_le ht
  have wf : WF (chainIR pos N tab sd6) :=
    wf_chainIR pos N tab wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  have safe := safe_chainIR c v L loc hq top N tab (sd := sd6)
    ⟨trivial, trivial⟩ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  rw [vt] at safe
  have ref := boundsOk_of_safe safe wf s h.inv
  let start : XIR := .blk [.const rP (toWord (pos + 1))]
  let last : XIR := .blk [.const rKd (toWord (pos + 1)), .op .sub rCn5 rP rKd]
  let tail : XIR := .seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))
  have startState : DenseState I J (semXIR J start s) := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have eqStart :
      semXIR I (.seq start (denseReadAt rN pos)) s =
        semXIR J (.seq start (readAt rN pos)) s := by
    rw [semXIR_seq, semXIR_seq, sem_other_tape I J start trivial]
    exact denseReadAt_exact I J _ _ _ startState (by unfold separate; decide)
  have eqPre :
      semXIR I (.seq (denseCnt pos) tail) s = semXIR J (.seq (cntIR pos) tail) s := by
    have nt : noTape tail := ⟨noTape_stores chB tab, ⟨trivial, trivial⟩, trivial⟩
    calc
      _ = semXIR I tail (semXIR I (denseCnt pos) s) := semXIR_seq ..
      _ = semXIR I tail (semXIR J (cntIR pos) s) := congrArg (semXIR I tail) (denseCnt_model I J s pos h size).1
      _ = semXIR J tail (semXIR J (cntIR pos) s) := congrFun (sem_other_tape I J tail nt) _
      _ = _ := (semXIR_seq ..).symm
  change BoundsOk J t (.seq (.seq (cntIR pos) tail) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR N))) s at ref
  change BoundsOk I t (.seq (.seq (denseCnt pos) tail) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, between_tapes_loop_bound I J _ _ _ _ _ _ _ ref.2 (noLoop_denseWord _)⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOk_of_noLoopT'
    (show NoLoopT tail from ⟨noLoopT_storesIR .., ⟨trivial, trivial⟩, trivial⟩) _⟩
  change BoundsOk I t (.seq (.seq (.seq start (denseReadAt rN pos))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)) last) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk J t (cntIR pos) s := ref.1.1
  refine ⟨⟨boundsOk_of_noLoopT' (show NoLoopT (.seq start (denseReadAt rN pos)) from
    ⟨trivial, noLoop_denseReadAt ..⟩) _, between_tapes_loop_bound I J _ _ _ _ _ _ _ ct.1.2
      noLoop_denseCntBody⟩, trivial⟩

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
theorem outs_dynPLIR (t : Nat) : outs dynPLIR t = 0 := rfl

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

theorem hasOut_loadPL (d : Nat) : hasOut (loadPL d) = false := rfl
theorem outs_loadPL (d t : Nat) : outs (loadPL d) t = 0 := rfl
theorem sizeIR_loadPL (d : Nat) : sizeIR (loadPL d) = 5 := rfl
theorem cost_loadPL (d t : Nat) : cost (loadPL d) t = 5 := rfl
theorem noTape_loadPL (d : Nat) : noTape (loadPL d) := by simp [loadPL, noTape]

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

theorem wf_denseReadAtDyn (d : Nat) (hd : 4 ≤ d) : WF (denseReadAtDyn d) :=
  ⟨wf_loadPL rA (by decide), wf_denseInput d rA hd⟩

theorem wf_denseCntDyn : WF denseCntDyn := by
  unfold denseCntDyn
  refine ⟨⟨⟨⟨wf_loadPL rP (by decide), by simp +decide [WF, Prim.dst, rP]⟩,
    wf_denseReadAtDyn rN (by decide)⟩, ⟨by decide, by decide, by decide⟩,
    by decide, ?_, wf_denseCntBody⟩, wf_loadPL rKd (by decide), by simp +decide [WF, Prim.dst, rKd, rCn5]⟩
  simp +decide [denseCntBody, denseInput, ceil8Ps, Writes, Prim.dst, rCW,
    rP, rQL, rT1, rT2, rKc, rDensePos, rDenseTmp, rDenseAux]

theorem wf_startDyn : WF startDyn :=
  ⟨wf_loadPL rWp (by decide), by simp +decide [WF, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]⟩

theorem wf_denseChainDyn (n : Nat) (table : List Word) : WF (denseChainDyn n table sd6) :=
  ⟨⟨wf_denseCntDyn, wf_storesIR _ _, wf_sd6, wf_startDyn⟩,
    ⟨by decide, by decide, by decide⟩, by decide, not_writes_denseWord_rCC n, wf_denseWord n⟩

theorem hasOut_denseChainDyn (n : Nat) (table : List Word) : hasOut (denseChainDyn n table sd6) = false := by
  simp [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, hasOut, denseStores_noOut, lenIR, ansIR, lastIR, recIR, recPre, st4IR,
    nextIR, nextPre, stNext, sd6]

theorem outs_denseChainDyn (n : Nat) (table : List Word) (t : Nat) :
    outs (denseChainDyn n table sd6) t = 0 := by
  simp [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, outs, outs_storesIR, lenIR, ansIR, lastIR, recIR, recPre, st4IR,
    nextIR, nextPre, stNext, sd6]

theorem cost_denseChainDyn_le (n : Nat) (table : List Word) (t : Nat) :
    cost (denseChainDyn n table sd6) t ≤ 200 + 9 * table.length + 240 * t := by
  simp only [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR,
    nextIR, nextPre, nextPs, stNext, ceil8Ps, sd6, cost, cost_storesIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append, Aff.eval, Nat.one_mul, Nat.div_one]
  norm_num; omega

theorem size_denseChainDyn_le (n : Nat) (table : List Word) :
    sizeIR (denseChainDyn n table sd6) ≤ 580 + 10 * table.length := by
  simp only [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR,
    nextIR, nextPre, nextPs, stNext, ceil8Ps, sd6, sizeIR, size_storesIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append, Aff.eval]
  norm_num; omega

private theorem const_add_one_eq (I J : Array Word) (s : St) (d pL : Nat) (hInv : Inv s.M)
    (hd1 : 4 ≤ d) (hd2 : d < regs) :
    semXIR I (.seq (.blk [.const d (toWord pL)]) (.blk [.op .add d d cOne])) s =
      semXIR J (.blk [.const d (toWord (pL + 1))]) s := by
  have hs := hInv.1; simp only [regs] at hs hd2
  have hc1 : rd s.M cOne = 1 := hInv.2 0 (by decide)
  have hne : d ≠ cOne := by unfold cOne; omega
  have hdlt : d < s.M.size := by omega
  simp only [semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  congr 1
  rw [rd_set_self hdlt, rd_set_ne hne, hc1, add_one_toWord]
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases hid : i = d
  · subst i; rw [rd_set_self (by simpa only [size_set] using hdlt), rd_set_self hdlt]
  · rw [rd_set_ne (Ne.symm hid), rd_set_ne (Ne.symm hid), rd_set_ne (Ne.symm hid)]

private theorem loadPL_add1_blk (I J : Array Word) (s : St) (d pL : Nat) (ps : List Prim)
    (hInv : Inv s.M) (hZero : DenseScratchZero s) (hd1 : 4 ≤ d) (hd2 : d < regs)
    (hdP : d ≠ rDensePos) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR I (.seq (loadPL d) (.blk (.op .add d d cOne :: ps))) s =
      semXIR J (.blk (.const d (toWord (pL + 1)) :: ps)) s := by
  have h1 : semXIR I (.seq (loadPL d) (.blk (.op .add d d cOne :: ps))) s =
      semXIR I (.blk ps) (semXIR I (.seq (loadPL d) (.blk [.op .add d d cOne])) s) := by
    simp only [semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil]
  have h2 : semXIR J (.blk (.const d (toWord (pL + 1)) :: ps)) s =
      semXIR I (.blk ps) (semXIR J (.blk [.const d (toWord (pL + 1))]) s) := by
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil]
  rw [h1, h2]
  congr 1
  rw [semXIR_seq, loadPL_eq_const_val I I s d pL hInv hZero hdP hPL, ← semXIR_seq]
  exact const_add_one_eq I J s d pL hInv hd1 hd2

theorem noLoop_denseReadAtDyn (d : Nat) : NoLoopT (denseReadAtDyn d) :=
  ⟨noLoop_loadPL rA, noLoop_denseInput ..⟩

theorem noLoop_startDyn : NoLoopT startDyn := ⟨noLoop_loadPL rWp, trivial⟩

theorem denseReadAtDyn_exact (physical virtual : Array Word) (s : St) (d pL : Nat)
    (h : DenseState physical virtual s) (hd : separate d) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical (denseReadAtDyn d) s = semXIR virtual (readAt d pL) s := by
  unfold denseReadAtDyn
  rw [semXIR_seq, loadPL_eq_const_val physical virtual s rA pL h.inv h.scratch (by decide) hPL]
  have hGood : DenseState physical virtual (semXIR virtual (.blk [.const rA (toWord pL)]) s) :=
    h.block _ (by simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  rw [denseInput_exact physical virtual _ d rA hGood.inv hGood.tape hGood.scratch hd (by unfold separate; decide)]
  rfl

set_option maxHeartbeats 1500000 in
theorem denseCntDyn_model (physical virtual : Array Word) (s : St) (pL : Nat)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size)
    (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical denseCntDyn s = semXIR virtual (cntIR pL) s ∧
      DenseState physical virtual (semXIR virtual (cntIR pL) s) ∧
      rd (semXIR virtual (cntIR pL) s).M pLSlot = toWord pL := by
  let startDyn0 : XIR := .seq (loadPL rP) (.blk [.op .add rP rP cOne])
  let start : XIR := .blk [.const rP (toWord (pL + 1))]
  let lastDyn : XIR := .seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd])
  let last : XIR := .blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd]
  have hstartEq : semXIR physical startDyn0 s = semXIR virtual start s :=
    loadPL_add1_blk physical virtual s rP pL [] h.inv h.scratch (by decide) (by decide) (by decide) hPL
  let s0 := semXIR virtual start s
  have valid0 : DenseState physical virtual s0 := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have hPL0 : rd s0.M pLSlot = toWord pL := by
    rw [show s0 = semXIR virtual start s from rfl,
      hframe virtual start s (by simp +decide [start, Lo, Prim.dst, regs, rP]) pLSlot (by decide), hPL]
  have rNSep : separate rN := by unfold separate; decide
  let s1 := semXIR virtual (readAt rN pL) s0
  have valid1 : DenseState physical virtual s1 := valid0.readAt rN pL rNSep (by decide) (by decide)
  have hPL1 : rd s1.M pLSlot = toWord pL := by
    rw [show s1 = semXIR virtual (readAt rN pL) s0 from rfl,
      hframe virtual (readAt rN pL) s0 (by simp +decide [readAt, Lo, Prim.dst, regs, rA, rN]) pLSlot (by decide), hPL0]
  have separateCount : separate rCW := by unfold separate; decide
  let loopStart : St := ⟨entryT rCW rN s1.M, s1.o⟩
  let count := (Lvm.X.rd loopStart.M rCW).toNat
  have validLoop : DenseState physical virtual loopStart :=
    valid1.enter rCW rN (by decide) (by decide) separateCount
  have sizeLoop : chEnd ≤ loopStart.M.size := by
    simpa only [loopStart, s1, s0, size_entryT, size_sem] using size
  have same := denseLoop_exact physical virtual denseCntBody cntBody rCW (by decide) (by decide)
    separateCount count (fun ss hh _ => denseCntBody_exact physical virtual ss hh)
    (fun ss hh _ => hh.cntBody) loopStart validLoop sizeLoop
  have keep := keepLoop cntBody rCW (by decide) (by decide) separateCount count
    (fun ss hh => hh.cntBody) loopStart validLoop
  have hloCntBody : Lo cntBody := by
    simp +decide [cntBody, ceil8Ps, Lo, Prim.dst, regs, rQL, rT1, rT2, rP, rKc]
  have hPLLoop : rd (iterL (semXIR virtual cntBody) rCW count loopStart).M pLSlot = toWord pL := by
    have hloIter : ∀ (m : Nat) (st : St),
        rd (iterL (semXIR virtual cntBody) rCW m st).M pLSlot = rd st.M pLSlot := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro st
        rw [iterL, ih, rd_decS (by decide), hframe virtual cntBody st hloCntBody pLSlot (by decide)]
    rw [hloIter, show rd loopStart.M pLSlot = rd s1.M pLSlot from entryT_frame s1.M (by decide), hPL1]
  have sameRead := denseReadAtDyn_exact physical virtual s0 rN pL valid0 rNSep hPL0
  have sameLoop : semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody) s1 =
      semXIR virtual (.loopT rCW rN ⟨0, 1, 5⟩ cntBody) s1 := by
    simpa only [semXIR] using same
  set s2 := semXIR virtual (.loopT rCW rN ⟨0, 1, 5⟩ cntBody) s1
  have valid2 : DenseState physical virtual s2 := keep
  have hPL2 : rd s2.M pLSlot = toWord pL := hPLLoop
  have hlastEq : semXIR physical lastDyn s2 = semXIR virtual last s2 :=
    loadPL_add1_blk physical virtual s2 rKd pL [.op .sub rCn5 rP rKd] valid2.inv valid2.scratch
      (by decide) (by decide) (by decide) hPL2
  have hceq : semXIR physical denseCntDyn s = semXIR virtual (cntIR pL) s := by
    calc semXIR physical denseCntDyn s
        = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)
            (semXIR physical (denseReadAtDyn rN) (semXIR physical startDyn0 s))) := by rfl
      _ = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)
            (semXIR physical (denseReadAtDyn rN) s0)) := by rw [hstartEq]
      _ = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody) s1) := by rw [sameRead]
      _ = semXIR physical lastDyn s2 := by rw [sameLoop]
      _ = semXIR virtual last s2 := hlastEq
      _ = semXIR virtual (cntIR pL) s := rfl
  refine ⟨hceq, ?_, ?_⟩
  · change DenseState physical virtual (semXIR virtual last s2)
    exact valid2.block _ (by simp +decide [last, Prim.dst, separate, rKd, rCn5, regs, rDensePos, rDenseTmp, rDenseAux])
  · change rd (semXIR virtual last s2).M pLSlot = toWord pL
    rw [hframe virtual last s2 (by simp +decide [last, Lo, Prim.dst, regs, rKd, rCn5]) pLSlot (by decide), hPL2]

set_option maxHeartbeats 1500000 in
theorem denseChainDyn_exact (physical virtual : Array Word) (s : St) (pL n : Nat) (tab : List Word)
    (hn : n < 2 ^ 11) (hTab : tab.length ≤ 8192) (h : DenseState physical virtual s)
    (size : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical (denseChainDyn n tab Lvm6.X.sd6) s =
      semXIR virtual (chainIR pL n tab Lvm6.X.sd6) s := by
  obtain ⟨countEq, countState, hPL1⟩ := denseCntDyn_model physical virtual s pL h size hPL
  let afterCnt := semXIR virtual (cntIR pL) s
  let afterTable := semXIR virtual (storesIR chB tab) afterCnt
  let afterSeed := semXIR virtual Lvm6.X.sd6 afterTable
  let start := semXIR virtual (.blk (startPs pL)) afterSeed
  have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
  have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
  have hPL2 : rd afterTable.M pLSlot = toWord pL := by
    have hs : chB + tab.length ≤ afterCnt.M.size := by unfold chB chEnd at *; omega
    have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
    obtain ⟨_, preserves, _, _⟩ := storesIR_sem virtual tab chB afterCnt countState.inv (by decide) hs hw
    rw [preserves pLSlot (by decide) (by decide) (by decide) (Or.inr (by unfold pLSlot denseBase chB; omega)), hPL1]
  have hPL3 : rd afterSeed.M pLSlot = toWord pL := by
    have preserve := ((Lvm6.X.seedOK_sd6 virtual).2.2 afterTable (countState.stores tab hTab hC).inv hT).2.2
    rw [preserve pLSlot (by decide) (Or.inr (by unfold pLSlot denseBase hB; omega)), hPL2]
  have seed := (countState.stores tab hTab hC).seed hT
  have hstartEq : semXIR physical startDyn afterSeed = start :=
    loadPL_add1_blk physical virtual afterSeed rWp pL
      [.const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1, .const rTo 0, .const rMt 0]
      seed.inv seed.scratch (by decide) (by decide) (by decide) hPL3
  have good : DenseState physical virtual start := seed.block _ (by
    simp +decide [startPs, Prim.dst, separate, rWp, rEo, rPi, rTl, rTh, rTo, rMt, regs,
      rDensePos, rDenseTmp, rDenseAux])
  have hFinal : chEnd ≤ start.M.size := by simpa only [start, afterSeed, size_sem] using hT
  unfold denseChainDyn chainIR
  have hpre : semXIR physical (.seq denseCntDyn (.seq (storesIR chB tab) (.seq Lvm6.X.sd6 startDyn))) s = start := by
    calc semXIR physical (.seq denseCntDyn (.seq (storesIR chB tab) (.seq Lvm6.X.sd6 startDyn))) s
        = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 (semXIR physical (storesIR chB tab) (semXIR physical denseCntDyn s))) := by rfl
      _ = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 (semXIR physical (storesIR chB tab) afterCnt)) := by rw [countEq]
      _ = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 afterTable) := by rw [sem_other_tape physical virtual (storesIR chB tab) (noTape_stores chB tab)]
      _ = semXIR physical startDyn afterSeed := by rw [sem_other_tape physical virtual Lvm6.X.sd6 ⟨trivial, trivial⟩]
      _ = start := hstartEq
  rw [semXIR_seq (I := physical), hpre]
  exact denseWords_exact physical virtual start n hn good hFinal

theorem bounds_denseChainDyn (c : Digest) (p : Proof) (L : Log) (N : Nat) (tab : List Word)
    (hTab : tab.length ≤ 8192)
    (hs : logicalFrontB ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (s : St)
    (h : DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s)
    (size : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL p.size)) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (denseChainDyn N tab sd6) s := by
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  let t := (extractorInput c p L).length
  let pos := posL p.size
  have vt : (extractorInput c v L).length = t := tape_length_eq c p v L (virtualOf_size s hs)
  have loc : 5 + (v.size + 7) / 8 = pos := by rw [virtualOf_size s hs]; rfl
  have top : (extractorInput c v L).length ≤ 2 ^ 64 := vt.trans_le ht
  have wf : WF (chainIR pos N tab sd6) :=
    wf_chainIR pos N tab wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  have safe := safe_chainIR c v L loc hq top N tab (sd := sd6)
    ⟨trivial, trivial⟩ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  rw [vt] at safe
  have ref := boundsOk_of_safe safe wf s h.inv
  let startDyn0 : XIR := .seq (loadPL rP) (.blk [.op .add rP rP cOne])
  let start : XIR := .blk [.const rP (toWord (pos + 1))]
  let lastDyn : XIR := .seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd])
  let tailDyn : XIR := .seq (storesIR chB tab) (.seq sd6 startDyn)
  let tail : XIR := .seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))
  have hstartEq : semXIR I startDyn0 s = semXIR J start s :=
    loadPL_add1_blk I J s rP pos [] h.inv h.scratch (by decide) (by decide) (by decide) hPL
  have startState : DenseState I J (semXIR J start s) := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have hPL0 : rd (semXIR J start s).M pLSlot = toWord pos := by
    rw [hframe J start s (by simp +decide [start, Lo, Prim.dst, regs, rP]) pLSlot (by decide), hPL]
  have eqStart :
      semXIR I (.seq startDyn0 (denseReadAtDyn rN)) s =
        semXIR J (.seq start (readAt rN pos)) s := by
    calc semXIR I (.seq startDyn0 (denseReadAtDyn rN)) s
        = semXIR I (denseReadAtDyn rN) (semXIR I startDyn0 s) := rfl
      _ = semXIR I (denseReadAtDyn rN) (semXIR J start s) := by rw [hstartEq]
      _ = semXIR J (readAt rN pos) (semXIR J start s) :=
          denseReadAtDyn_exact I J _ rN pos startState (by unfold separate; decide) hPL0
      _ = semXIR J (.seq start (readAt rN pos)) s := rfl
  obtain ⟨countEq, countState, hPL1⟩ := denseCntDyn_model I J s pos h size hPL
  have eqPre :
      semXIR I (.seq denseCntDyn tailDyn) s = semXIR J (.seq (cntIR pos) tail) s := by
    let afterCnt := semXIR J (cntIR pos) s
    let afterTable := semXIR J (storesIR chB tab) afterCnt
    let afterSeed := semXIR J sd6 afterTable
    have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
    have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
    have hPL2 : rd afterTable.M pLSlot = toWord pos := by
      have hs' : chB + tab.length ≤ afterCnt.M.size := by unfold chB chEnd at *; omega
      have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
      obtain ⟨_, preserves, _, _⟩ := storesIR_sem J tab chB afterCnt countState.inv (by decide) hs' hw
      rw [preserves pLSlot (by decide) (by decide) (by decide) (Or.inr (by unfold pLSlot denseBase chB; omega)), hPL1]
    have hPL3 : rd afterSeed.M pLSlot = toWord pos := by
      have preserve := ((Lvm6.X.seedOK_sd6 J).2.2 afterTable (countState.stores tab hTab hC).inv hT).2.2
      rw [preserve pLSlot (by decide) (Or.inr (by unfold pLSlot denseBase hB; omega)), hPL2]
    have seed := (countState.stores tab hTab hC).seed hT
    have hstartTail : semXIR I startDyn afterSeed = semXIR J (.blk (startPs pos)) afterSeed :=
      loadPL_add1_blk I J afterSeed rWp pos
        [.const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1, .const rTo 0, .const rMt 0]
        seed.inv seed.scratch (by decide) (by decide) (by decide) hPL3
    change semXIR I (.seq (storesIR chB tab) (.seq sd6 startDyn)) (semXIR I denseCntDyn s) =
      semXIR J (.seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))) (semXIR J (cntIR pos) s)
    rw [countEq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
      sem_other_tape I J (storesIR chB tab) (noTape_stores chB tab),
      sem_other_tape I J sd6 (by exact ⟨trivial, trivial⟩), hstartTail]
  change BoundsOk J t (.seq (.seq (cntIR pos) tail) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR N))) s at ref
  change BoundsOk I t (.seq (.seq denseCntDyn tailDyn) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, between_tapes_loop_bound I J _ _ _ _ _ _ _ ref.2 (noLoop_denseWord _)⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOk_of_noLoopT'
    (show NoLoopT tailDyn from ⟨noLoopT_storesIR .., ⟨trivial, trivial⟩, noLoop_startDyn⟩) _⟩
  change BoundsOk I t (.seq (.seq (.seq startDyn0 (denseReadAtDyn rN))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)) lastDyn) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk J t (cntIR pos) s := ref.1.1
  refine ⟨⟨boundsOk_of_noLoopT' (show NoLoopT (.seq startDyn0 (denseReadAtDyn rN)) from
    ⟨⟨noLoop_loadPL rP, trivial⟩, noLoop_denseReadAtDyn ..⟩) _, between_tapes_loop_bound I J _ _ _ _ _ _ _ ct.1.2
      noLoop_denseCntBody⟩, boundsOk_of_noLoopT' (show NoLoopT lastDyn from ⟨noLoop_loadPL rKd, trivial⟩) _⟩

end Lvm6.FocusWire
#print axioms Lvm6.FocusWire.recoveredPrefix_front
