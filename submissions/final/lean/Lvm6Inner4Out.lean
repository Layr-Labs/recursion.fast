-- Reusable 4-ary `VInner4` child XIR emitter (`Lvm6Inner4Out.lean`) for BOTH `planPure4_t7` and `planLeaf4_t8`.
-- Used by Step-16 `0x03` (`Lvm6XBOut`) AND Steps `1..15`+`16a` `0x02` (`Lvm6Inner4X`). Zero legacy 3L imports!
import Lvm6Inner4Link4Sound
import PackedBundle0123

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Out

open RecursionFast Lvm Lvm.Replay Lvm.X Lvm6.X Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.Q (PE6 EK6 decode6 posOf)
open Lvm6.Inner4Ary (planPure4_t7 planLeaf4_t8 plans4_verified)
open Lvm6.Inner4Ary.Link4 (sibs4Of contrib4 bodyTo4 reassemble4)

/-! ## Generic `decode6 = readTrace6` and `sigOf = sigAt'` bridges -/

section Bridges

variable (W : ℕ → Word)

private theorem ws_slice4 {nL a n : ℕ} (h : a + n ≤ nL) :
    (((List.range nL).map W).drop a).take n = wsAt W a n := by
  refine List.ext_getElem (by simp [wsAt]; omega) fun i h1 h2 => ?_
  simp [wsAt]

private theorem bytes_slice4 {nL a n : ℕ} (h : a + n ≤ nL) :
    ((wordsBytes ((List.range nL).map W)).drop (8 * a)).take (8 * n) = wordsBytes (wsAt W a n) := by
  rw [wordsBytes_slice, ws_slice4 W h]

private theorem getD_bytes4 {nL a i : ℕ} (hi : i < 32) (h : a + 4 ≤ nL) :
    (wordsBytes ((List.range nL).map W)).getD (8 * a + i) 0 = (wordsBytes (wsAt W a 4)).getD i 0 := by
  rw [← bytes_slice4 W h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    show i < 8 * 4 from by omega, ite_true]

private theorem entryAt_eq4 {nL u len : ℕ} (h8 : len % 8 = 0) (hr : u + 1 + len / 8 + 4 ≤ nL) :
    entryAt (wordsBytes ((List.range nL).map W)) (8 * u) len = entAt W u len := by
  have hdv : 8 * (len / 8) = len := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)
  have hq := bytes_slice4 W (nL := nL) (a := u + 1) (n := len / 8) (by omega)
  rw [hdv, show 8 * (u + 1) = 8 * u + 8 by ring] at hq
  unfold entryAt entAt
  refine Prod.ext ?_ ?_
  · show (⟨((wordsBytes ((List.range nL).map W)).drop (8 * u + 8)).take len |>.toArray⟩ : ByteArray) = bArr _
    rw [hq]; rfl
  · simp only [digW]
    refine Vector.ext fun i hi => ?_
    simp only [Vector.getElem_ofFn]
    rw [show 8 * u + 8 + len + i = 8 * (u + 1 + len / 8) + i by omega]
    exact getD_bytes4 W (nL := nL) hi (by omega)

private theorem readEntries_walk4 {nL : ℕ} : ∀ (l : List ℕ) (u : ℕ), (∀ len ∈ l, len % 8 = 0) →
    u + (l.map fun len => 5 + len / 8).sum ≤ nL →
    readEntries (wordsBytes ((List.range nL).map W)) (8 * u) l =
      (walk u l).map fun x => entAt W x.1 x.2
  | [], _, _, _ => rfl
  | len :: r, u, h8, hN => by
    have h0 := h8 len (by simp)
    simp only [List.map_cons, List.sum_cons] at hN
    simp only [readEntries, walk, List.map_cons]
    rw [entryAt_eq4 W h0 (by omega)]
    congr 1
    rw [show 8 * u + 40 + len = 8 * (u + 5 + len / 8) by omega]
    exact readEntries_walk4 r _ (fun l hl => h8 l (by simp [hl])) (by omega)

private theorem entryAt_q0_4 {nL : ℕ} (hnL : 6 ≤ nL) :
    entryAt (wordsBytes ((List.range nL).map W)) 1 7 = q0Ent W := by
  unfold entryAt q0Ent
  refine Prod.ext ?_ ?_
  · have h1 := bytes_slice4 W (nL := nL) (a := 1) (n := 1) (by omega)
    have hw : wordsBytes (wsAt W 1 1) = wordBytes (W 1) := by simp [wsAt, wordsBytes]
    rw [hw] at h1
    show (⟨((wordsBytes ((List.range nL).map W)).drop (1 + 8)).take 7 |>.toArray⟩ : ByteArray) = bArr _
    rw [← h1, List.drop_take, show 1 + 8 = 8 * 1 + 1 by rfl, List.drop_drop]
    rfl
  · simp only [digW]
    refine Vector.ext fun i hi => ?_
    simp only [Vector.getElem_ofFn]
    rw [show 1 + 8 + 7 + i = 8 * 2 + i by omega]
    exact getD_bytes4 W hi (by omega)

/-- Generic `decode6 = readTrace6` for any `nL` containing `6 + lanesOf lens`. -/
theorem decode6_readTrace4 {nL : ℕ} {P : List PE6} {lens : List ℕ}
    (hP : P.map PE6.len = 7 :: lens)
    (h8 : ∀ len ∈ lens, len % 8 = 0)
    (hN : 6 + lanesOf lens ≤ nL) :
    decode6 P ((List.range nL).map W) = readTrace6 lens W := by
  have hr : ∀ (B : List UInt8) (l : List ℕ), readEntries B 1 (7 :: l) = entryAt B 1 7 :: readEntries B (8 * 6) l :=
    fun _ _ => rfl
  rw [decode6, hP, hr, entryAt_q0_4 W (by omega), readEntries_walk4 W lens 6 h8 hN]
  rfl

end Bridges

theorem digAt_eq_digW4 {v : ℕ → FK} {W : ℕ → Word} {a b : ℕ}
    (h : ∀ l < 4, (v (a + l)).val.toBitVec = W (b + l)) :
    digAt v a = digW (wsAt W b 4) := by
  refine Vector.ext fun k hk => ?_
  simp only [digAt, digW, Vector.getElem_ofFn]
  rw [digOfW_get _ hk, byteW_toNat _ (Nat.mod_lt _ (by norm_num)), ← wordByte_eq_getD, wordByte]
  have hj : k / 8 < 4 := by omega
  simp only [wsAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, ← h _ hj]
  rfl

/-- `sigOf W b = sigAt' v a` whenever the 597 words match. -/
theorem sigOf_eq_sigAt4 {v : ℕ → FK} {W : ℕ → Word} {a b : ℕ}
    (h : ∀ t < 597, (v (a + t)).val.toBitVec = W (b + t)) : sigOf W b = sigAt' v a := by
  have hd : ∀ o, o + 4 ≤ 597 → digAt v (a + o) = digW (wsAt W (b + o) 4) := fun o ho =>
    digAt_eq_digW4 fun l hl => by simpa only [Nat.add_assoc] using h (o + l) (by omega)
  have e1 : (W b).toNat = (v a).val.toNat := by
    have h0 := h 0 (by norm_num)
    simp only [Nat.add_zero] at h0
    rw [← h0]; rfl
  have e2 : ((List.range wotsLen).map fun e => digW (wsAt W (b + 1 + 4 * e) 4)) =
      (List.range wotsLen).map fun i => digAt v (a + 1 + 4 * i) := by
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [Nat.add_assoc a, Nat.add_assoc b, hd (1 + 4 * i) (by simp only [wotsLen] at this; omega)]
  have e3 : ((List.range sigHeight).map fun e => digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)) =
      (List.range sigHeight).map fun t => digAt v (a + 533 + 4 * t) := by
    refine List.map_congr_left fun t ht => ?_
    have := List.mem_range.mp ht
    rw [show b + 1 + 4 * wotsLen + 4 * t = b + (533 + 4 * t) by simp only [wotsLen]; omega, Nat.add_assoc a,
      hd (533 + 4 * t) (by simp only [sigHeight] at this; omega)]
  rw [sigOf, sigAt', e1, e2, e3]

/-! ## Word-level 4-ary opening specification -/

/-- The 12 sibling words (three 4-word chunks) of a 16-word 4-ary node query at `qBase`, omitting `slot ∈ {0..3}`. -/
def sib4Words (W : ℕ → Word) (qBase slot : ℕ) : List Word :=
  (if slot = 0 then [] else wsAt W qBase 4) ++
  (if slot = 1 then [] else wsAt W (qBase + 4) 4) ++
  (if slot = 2 then [] else wsAt W (qBase + 8) 4) ++
  (if slot = 3 then [] else wsAt W (qBase + 12) 4)

/-- One 4-ary opening's words: `leafW` leaf words + `nLvls` × `12` sibling words. -/
def open4OneWords (W : ℕ → Word) (uBase leafW nLvls aOff sh : ℕ) : List Word :=
  wsAt W (uBase + 1) leafW ++
  (List.range nLvls).flatMap fun k =>
    let qBase := uBase + 1 + leafW + 4 + 21 * k + 1
    let bit := sh + 2 * k
    let slot := ((W (aOff + bit / 64)).toNat / 2 ^ (bit % 64)) % 4
    sib4Words W qBase slot

/-- `nOpen` consecutive 4-ary openings' words. -/
def open4Words (W : ℕ → Word) (uOpen leafW nLvls a0Pd0 per ht nOpen : ℕ) : List Word :=
  (List.range nOpen).flatMap fun j =>
    let stride := 1 + leafW + 4 + 21 * nLvls
    open4OneWords W (uOpen + j * stride) leafW nLvls (a0Pd0 + 9 * (j / per)) (ht * (j % per))

theorem length_sib4Words (W : ℕ → Word) (qBase slot : ℕ) (hs : slot < 4) :
    (sib4Words W qBase slot).length = 12 := by
  unfold sib4Words
  interval_cases slot <;> simp [length_wsAt]

theorem length_open4OneWords (W : ℕ → Word) (uBase leafW nLvls aOff sh : ℕ) :
    (open4OneWords W uBase leafW nLvls aOff sh).length = leafW + 12 * nLvls := by
  simp only [open4OneWords, List.length_append, length_wsAt, List.length_flatMap]
  have h : (List.range nLvls).map (fun k => (sib4Words W (uBase + 1 + leafW + 4 + 21 * k + 1)
      (((W (aOff + (sh + 2 * k) / 64)).toNat / 2 ^ ((sh + 2 * k) % 64)) % 4)).length) =
      List.replicate nLvls 12 := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact length_sib4Words W _ _ (Nat.mod_lt _ (by decide))
  rw [h, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

theorem length_open4Words (W : ℕ → Word) (uOpen leafW nLvls a0Pd0 per ht nOpen : ℕ) :
    (open4Words W uOpen leafW nLvls a0Pd0 per ht nOpen).length = nOpen * (leafW + 12 * nLvls) := by
  simp only [open4Words, List.length_flatMap]
  have h : (List.range nOpen).map (fun j => (open4OneWords W (uOpen + j * (1 + leafW + 4 + 21 * nLvls))
      leafW nLvls (a0Pd0 + 9 * (j / per)) (ht * (j % per))).length) =
      List.replicate nOpen (leafW + 12 * nLvls) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact length_open4OneWords W _ _ _ _ _
  rw [h, List.sum_replicate, smul_eq_mul]

private theorem wordsBytes_flatMap {α : Type} (l : List α) (f : α → List Word) :
    wordsBytes (l.flatMap f) = l.flatMap fun x => wordsBytes (f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, wordsBytes_append, ih]

private theorem wordsBytes_sib4Words (W : ℕ → Word) (qBase slot : ℕ) :
    wordsBytes (sib4Words W qBase (slot % 4)) =
      sibs4Of (bArr (wordsBytes (wsAt W qBase 16))) slot := by
  have hbl : Lvm.Replay.bl (bArr (wordsBytes (wsAt W qBase 16))) = wordsBytes (wsAt W qBase 16) := by
    simp [Lvm.Replay.bl, bArr]
  have hChunk : ∀ c, c + 4 ≤ 16 →
      ((wordsBytes (wsAt W qBase 16)).drop (8 * c)).take 32 = wordsBytes (wsAt W (qBase + c) 4) := by
    intro c hc
    rw [Lvm.X.wordsBytes_drop, wsAt_drop, show (32 : ℕ) = 8 * 4 from rfl,
      Lvm.X.wordsBytes_take, wsAt_take _ _ _ _ (by omega)]
  have hc0 : ((wordsBytes (wsAt W qBase 16)).drop 0).take 32 = wordsBytes (wsAt W qBase 4) := by
    simpa using hChunk 0 (by decide)
  have hc1 : ((wordsBytes (wsAt W qBase 16)).drop 32).take 32 = wordsBytes (wsAt W (qBase + 4) 4) :=
    hChunk 4 (by decide)
  have hc2 : ((wordsBytes (wsAt W qBase 16)).drop 64).take 32 = wordsBytes (wsAt W (qBase + 8) 4) :=
    hChunk 8 (by decide)
  have hc3 : ((wordsBytes (wsAt W qBase 16)).drop 96).take 32 = wordsBytes (wsAt W (qBase + 12) 4) :=
    hChunk 12 (by decide)
  unfold sibs4Of sib4Words
  dsimp only
  rw [hbl, hc0, hc1, hc2, hc3]
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match hm : slot % 4 with
  | 0 => simp [wordsBytes_append]
  | 1 => simp [wordsBytes_append]
  | 2 => simp [wordsBytes_append]
  | 3 => simp [wordsBytes_append]
  | m + 4 => omega

private theorem u64_reconstruct_bv (w : BitVec 64) :
    let g (i : ℕ) : BitVec 64 := ((w >>> (8 * i)) &&& 255#64) <<< (8 * i)
    g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h255 : ∀ m, (255#64 : BitVec 64).getLsbD m = decide (m < 8) := fun m => by
    simp only [BitVec.getLsbD_ofNat, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases h : m < 8 <;> simp [h]
    omega
  have hbyte : ∀ j < 8,
      (((w >>> (8 * j)) &&& 255#64) <<< (8 * j)).getLsbD k =
      (decide (8 * j ≤ k ∧ k < 8 * j + 8) && w.getLsbD k) := fun j hj => by
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h255, hk, decide_true,
      Bool.true_and]
    by_cases h1 : 8 * j ≤ k
    · have hn : ¬(k < 8 * j) := by omega
      simp only [hn, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel' h1]
      by_cases h2 : k < 8 * j + 8
      · simp [h1, h2, show k - 8 * j < 8 by omega]
      · simp [h1, h2, show ¬(k - 8 * j < 8) by omega]
    · have hl : k < 8 * j := by omega
      simp [h1, hl]
  simp only [BitVec.getLsbD_or, hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide),
    hbyte 3 (by decide), hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
  cases hwk : w.getLsbD k
  · simp
  · simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem u8_shift_bv (w : Word) (i : ℕ) (hi : i < 8) :
    ((UInt8.ofNat ((w.toNat / 2 ^ (8 * i)) % 256)).toUInt64 <<< (8 * i).toUInt64).toBitVec =
      ((w >>> (8 * i)) &&& 255#64) <<< (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  have hi64 : 8 * i < 64 := by omega
  have h1 : (UInt8.ofNat ((w.toNat / 2 ^ (8 * i)) % 256)).toUInt64.toBitVec.toNat =
      (w.toNat / 2 ^ (8 * i)) % 256 := by
    change (UInt8.ofNat ((w.toNat / 2 ^ (8 * i)) % 256)).toUInt64.toNat = _
    rw [UInt8.toNat_toUInt64]
    simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
  have h2 : ((w >>> (8 * i)) &&& 255#64).toNat = (w.toNat / 2 ^ (8 * i)) % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hsh : ((8 * i).toUInt64.toBitVec % 64).toNat = 8 * i := by
    have hlt : 8 * i < 2 ^ 64 := by omega
    rw [BitVec.toNat_umod]
    simp only [Nat.toUInt64, UInt64.ofNat, BitVec.toNat_ofNat,
      show (64 : BitVec 64).toNat = 64 by decide, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hi64]
  have hbvSh : ∀ (x y : BitVec 64), (x <<< y) = x <<< y.toNat := fun _ _ => rfl
  rw [UInt64.toBitVec_shiftLeft, hbvSh, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, h1, h2, hsh]

private theorem u64_reconstruct (w : Word) :
    (let g (i : ℕ) : UInt64 := (UInt8.ofNat ((w.toNat / 2 ^ (8 * i)) % 256)).toUInt64 <<< (8 * i).toUInt64
     (g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7).toNat) = w.toNat := by
  dsimp only
  rw [UInt64.toNat]
  simp only [UInt64.toBitVec_or,
    u8_shift_bv w 0 (by decide), u8_shift_bv w 1 (by decide), u8_shift_bv w 2 (by decide),
    u8_shift_bv w 3 (by decide), u8_shift_bv w 4 (by decide), u8_shift_bv w 5 (by decide),
    u8_shift_bv w 6 (by decide), u8_shift_bv w 7 (by decide)]
  exact congrArg BitVec.toNat (u64_reconstruct_bv w)

private theorem digestBytes_get! (d : Digest) (k : ℕ) (hk : k < 32) :
    (digestBytes d).get! k = d[k] := by
  show d.toArray[k]! = d[k]
  rw [getElem!_pos d.toArray k (by simp; omega), Vector.getElem_toArray]

private theorem digW_byte_get (W : ℕ → Word) (aOff m i : ℕ) (hm : m < 4) (hi : i < 8) :
    (digestBytes (digW (wsAt W aOff 4))).get! (8 * m + i) =
      UInt8.ofNat (((W (aOff + m)).toNat / 2 ^ (8 * i)) % 256) := by
  rw [digestBytes_get! _ _ (by omega)]
  simp only [digW, Vector.getElem_ofFn, ← wordByte_eq_getD, wordByte]
  have hdiv : (8 * m + i) / 8 = m := by omega
  have hmod : (8 * m + i) % 8 = i := by omega
  rw [hdiv, hmod, wsAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
    Option.map_some, Option.getD_some]
  have h256 : 256 ^ i = 2 ^ (8 * i) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8, UInt8.toNat_ofNat, h256, show (2 : ℕ) ^ 8 = 256 by decide, Nat.mod_mod]

private theorem u64At_digW (W : ℕ → Word) (aOff m : ℕ) (hm : m < 4) :
    u64At (digestBytes (digW (wsAt W aOff 4))) (8 * m) = (W (aOff + m)).toNat := by
  unfold u64At
  simp only [digW_byte_get W aOff m 0 hm (by decide), digW_byte_get W aOff m 1 hm (by decide),
    digW_byte_get W aOff m 2 hm (by decide), digW_byte_get W aOff m 3 hm (by decide),
    digW_byte_get W aOff m 4 hm (by decide), digW_byte_get W aOff m 5 hm (by decide),
    digW_byte_get W aOff m 6 hm (by decide), digW_byte_get W aOff m 7 hm (by decide)]
  exact u64_reconstruct (W (aOff + m))

/-- Exact 2-bit slot extraction from two consecutive 64-bit answer words when `sh + lvl` is even and `< 128`. -/
private theorem posOf_slot_eq (W : ℕ → Word) (aOff sh h lvl : ℕ)
    (heven : (sh + lvl) % 2 = 0) (h128 : sh + lvl < 128) (hlh : lvl + 2 ≤ h) :
    (((Lvm6.Q.drawN (digW (wsAt W aOff 4)) >>> sh) % 2 ^ h) / 2 ^ lvl) % 4 =
      ((W (aOff + (sh + lvl) / 64)).toNat / 2 ^ ((sh + lvl) % 64)) % 4 := by
  have hdraw : Lvm6.Q.drawN (digW (wsAt W aOff 4)) = (W aOff).toNat + 2 ^ 64 * (W (aOff + 1)).toNat := by
    unfold Lvm6.Q.drawN
    have h0 := u64At_digW W aOff 0 (by decide)
    have h1 := u64At_digW W aOff 1 (by decide)
    rw [show (0 : ℕ) = 8 * 0 from rfl, show (8 : ℕ) = 8 * 1 from rfl, h0, h1, Nat.add_zero]
  rw [hdraw, Nat.shiftRight_eq_div_pow]
  have hmod : ∀ N : ℕ, ((N % 2 ^ h) / 2 ^ lvl) % 4 = (N / 2 ^ lvl) % 4 := fun N => by
    have hsplit : 2 ^ h = 2 ^ lvl * (4 * 2 ^ (h - (lvl + 2))) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add, show lvl + (2 + (h - (lvl + 2))) = h by omega]
    have hdiv : N / 2 ^ lvl = 4 * (2 ^ (h - (lvl + 2)) * (N / 2 ^ h)) + (N % 2 ^ h) / 2 ^ lvl := by
      calc N / 2 ^ lvl
        _ = (2 ^ h * (N / 2 ^ h) + N % 2 ^ h) / 2 ^ lvl := by rw [Nat.div_add_mod]
        _ = (2 ^ lvl * (4 * 2 ^ (h - (lvl + 2))) * (N / 2 ^ h) + N % 2 ^ h) / 2 ^ lvl := by rw [hsplit]
        _ = (2 ^ lvl * (4 * (2 ^ (h - (lvl + 2)) * (N / 2 ^ h))) + N % 2 ^ h) / 2 ^ lvl := by
            congr 1; ring
        _ = 4 * (2 ^ (h - (lvl + 2)) * (N / 2 ^ h)) + (N % 2 ^ h) / 2 ^ lvl :=
            Nat.mul_add_div (Nat.two_pow_pos lvl) _ _
    rw [hdiv, Nat.mul_add_mod]
  rw [hmod, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  set b := sh + lvl
  have hw0 : (W aOff).toNat < 2 ^ 64 := BitVec.isLt _
  by_cases hb : b < 64
  · have hd64 : b / 64 = 0 := Nat.div_eq_of_lt hb
    have hm64 : b % 64 = b := Nat.mod_eq_of_lt hb
    rw [hd64, hm64, Nat.add_zero]
    have hb2 : b + 2 ≤ 64 := by omega
    have hpow : 2 ^ 64 = 4 * (2 ^ (64 - (b + 2))) * 2 ^ b := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add, show 2 + (64 - (b + 2)) + b = 64 by omega]
    calc ((W aOff).toNat + 2 ^ 64 * (W (aOff + 1)).toNat) / 2 ^ b % 4
      _ = ((W aOff).toNat + (4 * (2 ^ (64 - (b + 2)) * (W (aOff + 1)).toNat)) * 2 ^ b) / 2 ^ b % 4 := by
          rw [hpow]; congr 2; ring
      _ = ((W aOff).toNat / 2 ^ b + 4 * (2 ^ (64 - (b + 2)) * (W (aOff + 1)).toNat)) % 4 := by
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
      _ = (4 * (2 ^ (64 - (b + 2)) * (W (aOff + 1)).toNat) + (W aOff).toNat / 2 ^ b) % 4 := by
          congr 1; ring
      _ = (W aOff).toNat / 2 ^ b % 4 := Nat.mul_add_mod ..
  · have hb64 : b / 64 = 1 := by omega
    have hm64 : b % 64 = b - 64 := by omega
    rw [hb64, hm64]
    have hpow : 2 ^ b = 2 ^ 64 * 2 ^ (b - 64) := by rw [← Nat.pow_add, show 64 + (b - 64) = b by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, show (W aOff).toNat + 2 ^ 64 * (W (aOff + 1)).toNat =
        (W aOff).toNat + (W (aOff + 1)).toNat * 2 ^ 64 by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hw0, Nat.zero_add]

/-! ## `open4OutIR`: compact loop-based 4-ary opening XIR emitter -/

/-- Dedicated registers `64..80` for `open4OutIR` (disjoint from `0..4`, zero stores). -/
def r4J    : ℕ := 64
def r4OC   : ℕ := 65
def r4ON   : ℕ := 66
def r4Ptr  : ℕ := 67
def r4LC   : ℕ := 68
def r4LN   : ℕ := 69
def r4Val  : ℕ := 70
def r4PdA  : ℕ := 71
def r4Bit  : ℕ := 72
def r4KC   : ℕ := 73
def r4KN   : ℕ := 74
def r4WIdx : ℕ := 75
def r4Sh   : ℕ := 76
def r4Slot : ℕ := 77
def r4Tmp  : ℕ := 78
def r4Tmp2 : ℕ := 79
def r4Addr : ℕ := 80

/-- Output one word `M[r4Ptr + off]`. -/
def outWordOffIR (off : ℕ) : XIR :=
  .seq (.blk [.const r4Tmp (toWord off), .op .add r4Addr r4Ptr r4Tmp])
  (.seq (.load r4Val r4Addr) (.out r4Val))

/-- Output 4 words `M[r4Ptr + off .. r4Ptr + off + 3]`. -/
def out4ChunkIR (off : ℕ) : XIR :=
  .seq (outWordOffIR off)
  (.seq (outWordOffIR (off + 1))
  (.seq (outWordOffIR (off + 2))
        (outWordOffIR (off + 3))))

/-- Output 4-word chunk `c` if `r4Slot ≠ c`. -/
def sib4OneIR (c : ℕ) : XIR :=
  .seq (.blk [.const r4Tmp (toWord c), .op .eq r4Tmp r4Slot r4Tmp])
       (.ite r4Tmp (.blk []) (out4ChunkIR (4 * c)))

/-- Output the 3 sibling chunks (12 words) omitting `r4Slot`. -/
def sib4IR : XIR :=
  .seq (sib4OneIR 0) (.seq (sib4OneIR 1) (.seq (sib4OneIR 2) (sib4OneIR 3)))

/-- One 4-ary node level step. -/
def node4BodyIR : XIR :=
  .seq (.blk [
    .op .add r4Ptr r4Ptr cOne,
    .const r4Tmp (toWord 6),
    .op .shr r4WIdx r4Bit r4Tmp,
    .op .add r4WIdx r4PdA r4WIdx,
    .op .and r4Sh r4Bit c63
  ])
  (.seq (.load r4Val r4WIdx)
  (.seq (.blk [
    .op .shr r4Slot r4Val r4Sh,
    .const r4Tmp (toWord 3),
    .op .and r4Slot r4Slot r4Tmp
  ])
  (.seq sib4IR
    (.blk [
      .const r4Tmp (toWord 20),
      .op .add r4Ptr r4Ptr r4Tmp,
      .const r4Tmp (toWord 2),
      .op .add r4Bit r4Bit r4Tmp
    ]))))

/-- Copy one leaf word `M[r4Ptr]`, advancing `r4Ptr += 1`. -/
def leaf4CpBody : XIR :=
  .seq (.load r4Val r4Ptr) (.seq (.out r4Val) (.blk [.op .add r4Ptr r4Ptr cOne]))

/-- One 4-ary opening (leaf + `nLvls` 4-ary nodes), advancing `r4J += 1`. -/
def open4BodyIR (tB uOpen leafW nLvls a0Pd0 per ht : ℕ) : XIR :=
  let stride := 1 + leafW + 4 + 21 * nLvls
  .seq (.blk [
    .const r4Tmp (toWord stride),
    .op .mul r4Ptr r4J r4Tmp,
    .const r4Tmp (toWord (tB + uOpen + 1)),
    .op .add r4Ptr r4Ptr r4Tmp,
    .const r4LN (toWord leafW)
  ])
  (.seq (.loopK r4LC r4LN (toWord leafW) leaf4CpBody)
  (.seq (.blk [
    .const r4Tmp (toWord 4),
    .op .add r4Ptr r4Ptr r4Tmp,
    .const r4Tmp (toWord per),
    .op .divu r4Tmp2 r4J r4Tmp,
    .const r4Tmp (toWord 9),
    .op .mul r4PdA r4Tmp2 r4Tmp,
    .const r4Tmp (toWord (tB + a0Pd0)),
    .op .add r4PdA r4PdA r4Tmp,
    .const r4Tmp (toWord per),
    .op .remu r4Tmp2 r4J r4Tmp,
    .const r4Tmp (toWord ht),
    .op .mul r4Bit r4Tmp2 r4Tmp,
    .const r4KN (toWord nLvls)
  ])
  (.seq (.loopK r4KC r4KN (toWord nLvls) node4BodyIR)
    (.blk [.op .add r4J r4J cOne]))))

/-- **Emit `nOpen` 4-ary openings** from stream base `tB`. -/
def open4OutIR (tB uOpen leafW nLvls a0Pd0 per ht nOpen : ℕ) : XIR :=
  .seq (.blk [.const r4J 0, .const r4ON (toWord nOpen)])
       (.loopK r4OC r4ON (toWord nOpen) (open4BodyIR tB uOpen leafW nLvls a0Pd0 per ht))

theorem wf_outWordOffIR (off : ℕ) : WF (outWordOffIR off) := by
  simp +decide [outWordOffIR, WF, Prim.dst, r4Tmp, r4Addr, r4Val, regs, cTmp]

theorem wf_out4ChunkIR (off : ℕ) : WF (out4ChunkIR off) :=
  ⟨wf_outWordOffIR _, wf_outWordOffIR _, wf_outWordOffIR _, wf_outWordOffIR _⟩

theorem wf_sib4OneIR (c : ℕ) : WF (sib4OneIR c) :=
  ⟨by simp +decide [WF, Prim.dst, r4Tmp, regs, cTmp], by simp [WF], wf_out4ChunkIR _⟩

theorem wf_sib4IR : WF sib4IR :=
  ⟨wf_sib4OneIR 0, wf_sib4OneIR 1, wf_sib4OneIR 2, wf_sib4OneIR 3⟩

theorem wf_node4BodyIR : WF node4BodyIR :=
  ⟨by simp +decide [WF, Prim.dst, r4Ptr, r4Tmp, r4WIdx, r4Sh, regs, cTmp],
   by simp +decide [WF, r4Val, regs, cTmp],
   by simp +decide [WF, Prim.dst, r4Slot, r4Tmp, regs, cTmp],
   wf_sib4IR,
   by simp +decide [WF, Prim.dst, r4Tmp, r4Ptr, r4Bit, regs, cTmp]⟩

theorem wf_leaf4CpBody : WF leaf4CpBody := by
  simp +decide [leaf4CpBody, WF, Prim.dst, r4Val, r4Ptr, regs, cTmp]

theorem wf_open4BodyIR (tB uOpen leafW nLvls a0Pd0 per ht : ℕ) :
    WF (open4BodyIR tB uOpen leafW nLvls a0Pd0 per ht) := by
  refine ⟨by simp +decide [WF, Prim.dst, r4Tmp, r4Ptr, r4LN, regs, cTmp],
    ⟨⟨by decide, by decide, by decide⟩, by decide,
     by simp +decide [leaf4CpBody, Writes, Prim.dst, r4Val, r4Ptr, r4LC], wf_leaf4CpBody⟩,
    by simp +decide [WF, Prim.dst, r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN, regs, cTmp],
    ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, wf_node4BodyIR⟩,
    by simp +decide [WF, Prim.dst, r4J, regs, cTmp]⟩
  simp +decide [node4BodyIR, sib4IR, sib4OneIR, out4ChunkIR, outWordOffIR, Writes, Prim.dst,
    r4Ptr, r4Tmp, r4WIdx, r4Sh, r4Val, r4Slot, r4Addr, r4Bit, r4KC]

theorem wf_open4OutIR (tB uOpen leafW nLvls a0Pd0 per ht nOpen : ℕ) :
    WF (open4OutIR tB uOpen leafW nLvls a0Pd0 per ht nOpen) := by
  refine ⟨by simp +decide [WF, Prim.dst, r4J, r4ON, regs, cTmp],
    ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, wf_open4BodyIR ..⟩⟩
  simp +decide [open4BodyIR, leaf4CpBody, node4BodyIR, sib4IR, sib4OneIR, out4ChunkIR, outWordOffIR,
    Writes, Prim.dst, r4J, r4OC, r4Ptr, r4LC, r4LN, r4Val, r4PdA, r4Bit, r4KC, r4KN, r4WIdx,
    r4Sh, r4Slot, r4Tmp, r4Tmp2, r4Addr]

theorem noLoopT_open4OutIR (tB uOpen leafW nLvls a0Pd0 per ht nOpen : ℕ) :
    NoLoopT (open4OutIR tB uOpen leafW nLvls a0Pd0 per ht nOpen) := by
  simp [open4OutIR, open4BodyIR, leaf4CpBody, node4BodyIR, sib4IR, sib4OneIR, out4ChunkIR, outWordOffIR, NoLoopT]

theorem sizeIR_open4OutIR_le (tB uOpen leafW nLvls a0Pd0 per ht nOpen : ℕ) :
    sizeIR (open4OutIR tB uOpen leafW nLvls a0Pd0 per ht nOpen) ≤ 300 := by
  simp only [open4OutIR, open4BodyIR, leaf4CpBody, node4BodyIR, sib4IR, sib4OneIR, out4ChunkIR, outWordOffIR,
    sizeIR, blkSteps, List.length_cons, List.length_nil]
  decide

theorem outs_open4OutIR_le (tB uOpen leafW nLvls a0Pd0 per ht nOpen t : ℕ)
    (hL : leafW < 2 ^ 64) (hK : nLvls < 2 ^ 64) (hO : nOpen < 2 ^ 64) :
    outs (open4OutIR tB uOpen leafW nLvls a0Pd0 per ht nOpen) t ≤ nOpen * (leafW + 16 * nLvls) := by
  simp only [open4OutIR, open4BodyIR, leaf4CpBody, node4BodyIR, sib4IR, sib4OneIR, out4ChunkIR, outWordOffIR,
    outs, toNat_toWord hL, toNat_toWord hK, toNat_toWord hO, Nat.zero_max, Nat.zero_add, Nat.add_zero]
  norm_num; nlinarith

theorem cost_open4OutIR_le (tB uOpen leafW nLvls a0Pd0 per ht nOpen t : ℕ)
    (hL : leafW < 2 ^ 64) (hK : nLvls < 2 ^ 64) (hO : nOpen < 2 ^ 64) :
    cost (open4OutIR tB uOpen leafW nLvls a0Pd0 per ht nOpen) t ≤
      20 + nOpen * (100 + 10 * leafW + 300 * nLvls) := by
  simp only [open4OutIR, open4BodyIR, leaf4CpBody, node4BodyIR, sib4IR, sib4OneIR, out4ChunkIR, outWordOffIR,
    cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hL, toNat_toWord hK, toNat_toWord hO]
  norm_num
  nlinarith

/-! ## Semantics of `open4OutIR` -/

section Open4Sem

variable (I : Array Word)

private theorem toWord_add' (a b : ℕ) : toWord a + toWord b = toWord (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [toWord, Nat.add_mod]

private theorem toWord_mul' (a b : ℕ) : toWord a * toWord b = toWord (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [toWord, Nat.mul_mod]

private theorem toWord_divu' {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    toWord a / toWord b = toWord (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, toNat_toWord ha, toNat_toWord hb, toNat_toWord ((Nat.div_le_self a b).trans_lt ha)]

private theorem toWord_remu' {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    toWord a % toWord b = toWord (a % b) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a % b < 2 ^ 64 := by
    by_cases h0 : b = 0
    · subst h0; simpa using ha
    · exact (Nat.mod_lt a (Nat.pos_of_ne_zero h0)).trans hb
  rw [BitVec.toNat_umod, toNat_toWord ha, toNat_toWord hb, toNat_toWord hlt]

private theorem toWord_shr6 {a : ℕ} (ha : a < 2 ^ 64) :
    toWord a >>> ((toWord 6).toNat % 64) = toWord (a / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [toWord, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, show 6 % 2 ^ 64 % 64 = 6 by decide, Nat.shiftRight_eq_div_pow,
    show (2 : ℕ) ^ 6 = 64 from rfl, Nat.mod_eq_of_lt ((Nat.div_le_self a 64).trans_lt ha)]

private theorem toWord_and63 {a : ℕ} (ha : a < 2 ^ 64) :
    toWord a &&& (63 : Word) = toWord (a % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [toWord, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, show (63 : Word).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 6 = 64 from rfl,
    Nat.mod_eq_of_lt ((Nat.mod_lt a (by decide)).trans (by decide))]

private theorem bitvec_shr_and_3 (w : Word) (s : ℕ) (hs : s < 64) :
    (w >>> ((toWord s).toNat % 64)) &&& toWord 3 = toWord ((w.toNat / 2 ^ s) % 4) := by
  apply BitVec.eq_of_toNat_eq
  have hs64 : (toWord s).toNat % 64 = s := by
    rw [toNat_toWord (by omega), Nat.mod_eq_of_lt hs]
  rw [hs64]
  simp only [toWord, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [show (3 : ℕ) % 2 ^ 64 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem outWordOffIR_sem (s : St) (hM : Inv s.M) {ptr off : ℕ}
    (hp : rd s.M r4Ptr = toWord ptr) (hpr : regs ≤ ptr) (h64 : ptr + off < 2 ^ 64) :
    let s' := semXIR I (outWordOffIR off) s
    s'.o.toList = s.o.toList ++ [rd s.M (ptr + off)] ∧
    rd s'.M r4Ptr = toWord ptr ∧
    rd s'.M r4Slot = rd s.M r4Slot ∧
    rd s'.M r4PdA = rd s.M r4PdA ∧
    rd s'.M r4Bit = rd s.M r4Bit ∧
    rd s'.M r4J = rd s.M r4J ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    Inv s'.M := by
  have hs := hM.1; simp only [regs] at hs hpr
  have hi := inv_sem I (wf_outWordOffIR off) hM
  dsimp only
  simp only [outWordOffIR, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run, XOp.eval, Array.toList_push]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, hi⟩
  · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Addr, r4Val, r4Ptr]; omega))
      only [rd_set_self, rd_set_ne, hp]
    rw [toWord_add', toNat_toWord h64]
    simp (disch := first | decide | (simp only [r4Tmp, r4Addr]; omega)) only [rd_set_ne]
  · simp (disch := first | decide | (simp only [r4Tmp, r4Addr, r4Val, r4Ptr]; omega)) only [rd_set_ne, hp]
  · simp (disch := first | decide | (simp only [r4Tmp, r4Addr, r4Val, r4Slot]; omega)) only [rd_set_ne]
  · simp (disch := first | decide | (simp only [r4Tmp, r4Addr, r4Val, r4PdA]; omega)) only [rd_set_ne]
  · simp (disch := first | decide | (simp only [r4Tmp, r4Addr, r4Val, r4Bit]; omega)) only [rd_set_ne]
  · simp (disch := first | decide | (simp only [r4Tmp, r4Addr, r4Val, r4J]; omega)) only [rd_set_ne]
  · simp only [regs] at hx
    simp (disch := first | decide | (simp only [r4Tmp, r4Addr, r4Val]; omega)) only [rd_set_ne]

private theorem out4ChunkIR_sem (s : St) (hM : Inv s.M) {ptr off : ℕ}
    (hp : rd s.M r4Ptr = toWord ptr) (hpr : regs ≤ ptr) (h64 : ptr + off + 4 < 2 ^ 64) :
    let s' := semXIR I (out4ChunkIR off) s
    s'.o.toList = s.o.toList ++ wsAt (rd s.M) (ptr + off) 4 ∧
    rd s'.M r4Ptr = toWord ptr ∧
    rd s'.M r4Slot = rd s.M r4Slot ∧
    rd s'.M r4PdA = rd s.M r4PdA ∧
    rd s'.M r4Bit = rd s.M r4Bit ∧
    rd s'.M r4J = rd s.M r4J ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    Inv s'.M := by
  dsimp only
  simp only [out4ChunkIR, semXIR_seq]
  obtain ⟨o0, p0, sl0, pd0, bt0, j0, h0, i0⟩ := outWordOffIR_sem I s hM (off := off) hp hpr (by omega)
  generalize semXIR I (outWordOffIR off) s = s1 at o0 p0 sl0 pd0 bt0 j0 h0 i0
  obtain ⟨o1, p1, sl1, pd1, bt1, j1, h1, i1⟩ := outWordOffIR_sem I s1 i0 (off := off + 1) p0 hpr (by omega)
  generalize semXIR I (outWordOffIR (off + 1)) s1 = s2 at o1 p1 sl1 pd1 bt1 j1 h1 i1
  obtain ⟨o2, p2, sl2, pd2, bt2, j2, h2, i2⟩ := outWordOffIR_sem I s2 i1 (off := off + 2) p1 hpr (by omega)
  generalize semXIR I (outWordOffIR (off + 2)) s2 = s3 at o2 p2 sl2 pd2 bt2 j2 h2 i2
  obtain ⟨o3, p3, sl3, pd3, bt3, j3, h3, i3⟩ := outWordOffIR_sem I s3 i2 (off := off + 3) p2 hpr (by omega)
  refine ⟨?_, p3, sl3.trans (sl2.trans (sl1.trans sl0)), pd3.trans (pd2.trans (pd1.trans pd0)),
    bt3.trans (bt2.trans (bt1.trans bt0)), j3.trans (j2.trans (j1.trans j0)),
    fun x hx => (h3 x hx).trans ((h2 x hx).trans ((h1 x hx).trans (h0 x hx))), i3⟩
  have hr : ∀ k < 4, regs ≤ ptr + (off + k) := fun k _ => by omega
  rw [o3, o2, o1, o0, h2 _ (hr 3 (by decide)), h1 _ (hr 3 (by decide)), h0 _ (hr 3 (by decide)),
    h1 _ (hr 2 (by decide)), h0 _ (hr 2 (by decide)), h0 _ (hr 1 (by decide))]
  simp only [wsAt, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.append_assoc, Nat.add_zero, Nat.add_assoc]

private theorem sib4OneIR_sem (s : St) (hM : Inv s.M) {ptr slot c : ℕ}
    (hp : rd s.M r4Ptr = toWord ptr) (hsl : rd s.M r4Slot = toWord slot)
    (hsl4 : slot < 4) (hc4 : c < 4) (hpr : regs ≤ ptr) (h64 : ptr + 16 < 2 ^ 64) :
    let s' := semXIR I (sib4OneIR c) s
    s'.o.toList = s.o.toList ++ (if slot = c then [] else wsAt (rd s.M) (ptr + 4 * c) 4) ∧
    rd s'.M r4Ptr = toWord ptr ∧
    rd s'.M r4Slot = toWord slot ∧
    rd s'.M r4PdA = rd s.M r4PdA ∧
    rd s'.M r4Bit = rd s.M r4Bit ∧
    rd s'.M r4J = rd s.M r4J ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    Inv s'.M := by
  have hs := hM.1; simp only [regs] at hs hpr
  dsimp only
  simp only [sib4OneIR, semXIR_seq]
  set pre : XIR := .blk [.const r4Tmp (toWord c), .op .eq r4Tmp r4Slot r4Tmp]
  have wpre : WF pre := by simp +decide [pre, WF, Prim.dst, r4Tmp, regs, cTmp]
  have hM0 := inv_sem I wpre hM
  have heq : (toWord slot == toWord c) = (slot == c) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [toNat_toWord (by omega), toNat_toWord (by omega)] at this; exact this
    · intro h; subst h; rfl
  have hpre : rd (semXIR I pre s).M r4Tmp = (if slot = c then 1 else 0) ∧
      rd (semXIR I pre s).M r4Ptr = toWord ptr ∧
      rd (semXIR I pre s).M r4Slot = toWord slot ∧
      rd (semXIR I pre s).M r4PdA = rd s.M r4PdA ∧
      rd (semXIR I pre s).M r4Bit = rd s.M r4Bit ∧
      rd (semXIR I pre s).M r4J = rd s.M r4J ∧
      (semXIR I pre s).o = s.o ∧
      (∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x) := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Slot]; omega))
        only [rd_set_self, rd_set_ne, hsl]
      by_cases hsc : slot = c
      · subst hsc; simp
      · have hne : toWord slot ≠ toWord c := fun h => hsc (by
          have := congrArg BitVec.toNat h; rw [toNat_toWord (by omega), toNat_toWord (by omega)] at this; exact this)
        simp [hsc, hne]
    · simp (disch := first | decide | (simp only [r4Tmp, r4Ptr]; omega)) only [rd_set_ne, hp]
    · simp (disch := first | decide | (simp only [r4Tmp, r4Slot]; omega)) only [rd_set_ne, hsl]
    · simp (disch := first | decide | (simp only [r4Tmp, r4PdA]; omega)) only [rd_set_ne]
    · simp (disch := first | decide | (simp only [r4Tmp, r4Bit]; omega)) only [rd_set_ne]
    · simp (disch := first | decide | (simp only [r4Tmp, r4J]; omega)) only [rd_set_ne]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [r4Tmp]; omega)) only [rd_set_ne]
  obtain ⟨t0, p0, sl0, pd0, bt0, j0, o0, k0⟩ := hpre
  generalize semXIR I pre s = s0 at hM0 t0 p0 sl0 pd0 bt0 j0 o0 k0
  by_cases hsc : slot = c
  · rw [if_pos hsc] at t0 ⊢
    simp only [semXIR, t0, show (1 : Word) ≠ 0 by decide, ↓reduceIte, runPrims, List.foldl]
    exact ⟨by rw [o0, List.append_nil], p0, sl0, pd0, bt0, j0, k0, hM0⟩
  · rw [if_neg hsc] at t0 ⊢
    simp only [semXIR, t0, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := out4ChunkIR_sem I s0 hM0 (off := 4 * c) p0 (by simp only [regs]; omega) (by omega)
    have hws : wsAt (rd s0.M) (ptr + 4 * c) 4 = wsAt (rd s.M) (ptr + 4 * c) 4 := by
      simp only [wsAt]
      exact List.map_congr_left fun m _ => k0 _ (by simp only [regs]; omega)
    rw [o0, hws] at c1
    exact ⟨c1, c2, c3.trans sl0, c4.trans pd0, c5.trans bt0, c6.trans j0, fun x hx => (c7 x hx).trans (k0 x hx), c8⟩

private theorem sib4IR_sem (s : St) (hM : Inv s.M) {ptr slot : ℕ}
    (hp : rd s.M r4Ptr = toWord ptr) (hsl : rd s.M r4Slot = toWord slot)
    (hsl4 : slot < 4) (hpr : regs ≤ ptr) (h64 : ptr + 16 < 2 ^ 64) :
    let s' := semXIR I sib4IR s
    s'.o.toList = s.o.toList ++ sib4Words (rd s.M) ptr slot ∧
    rd s'.M r4Ptr = toWord ptr ∧
    rd s'.M r4PdA = rd s.M r4PdA ∧
    rd s'.M r4Bit = rd s.M r4Bit ∧
    rd s'.M r4J = rd s.M r4J ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    Inv s'.M := by
  dsimp only
  simp only [sib4IR, semXIR_seq]
  obtain ⟨o0, p0, sl0, pd0, bt0, j0, h0, i0⟩ := sib4OneIR_sem I s hM (c := 0) hp hsl hsl4 (by decide) hpr h64
  generalize semXIR I (sib4OneIR 0) s = s1 at o0 p0 sl0 pd0 bt0 j0 h0 i0
  obtain ⟨o1, p1, sl1, pd1, bt1, j1, h1, i1⟩ := sib4OneIR_sem I s1 i0 (c := 1) p0 sl0 hsl4 (by decide) hpr h64
  generalize semXIR I (sib4OneIR 1) s1 = s2 at o1 p1 sl1 pd1 bt1 j1 h1 i1
  obtain ⟨o2, p2, sl2, pd2, bt2, j2, h2, i2⟩ := sib4OneIR_sem I s2 i1 (c := 2) p1 sl1 hsl4 (by decide) hpr h64
  generalize semXIR I (sib4OneIR 2) s2 = s3 at o2 p2 sl2 pd2 bt2 j2 h2 i2
  obtain ⟨o3, p3, -, pd3, bt3, j3, h3, i3⟩ := sib4OneIR_sem I s3 i2 (c := 3) p2 sl2 hsl4 (by decide) hpr h64
  refine ⟨?_, p3, pd3.trans (pd2.trans (pd1.trans pd0)), bt3.trans (bt2.trans (bt1.trans bt0)),
    j3.trans (j2.trans (j1.trans j0)),
    fun x hx => (h3 x hx).trans ((h2 x hx).trans ((h1 x hx).trans (h0 x hx))), i3⟩
  have hws : ∀ (M' : Mem), (∀ x, regs ≤ x → rd M' x = rd s.M x) → ∀ o, wsAt (rd M') (ptr + o) 4 = wsAt (rd s.M) (ptr + o) 4 := by
    intro M' hM' o; simp only [wsAt]; exact List.map_congr_left fun m _ => hM' _ (by omega)
  have hws1 := hws s1.M h0 4
  have hws2 := hws s2.M (fun x hx => (h1 x hx).trans (h0 x hx)) 8
  have hws3 := hws s3.M (fun x hx => (h2 x hx).trans ((h1 x hx).trans (h0 x hx))) 12
  rw [o3, o2, o1, o0, hws1, hws2, hws3]
  simp only [sib4Words, Nat.mul_zero, Nat.add_zero, List.append_assoc]

private theorem node4BodyIR_sem (s : St) (hM : Inv s.M) {ptr aOff bit : ℕ}
    (hp : rd s.M r4Ptr = toWord ptr) (hpd : rd s.M r4PdA = toWord aOff) (hbt : rd s.M r4Bit = toWord bit)
    (hpr : regs ≤ ptr) (haR : regs ≤ aOff) (hbit : bit < 128) (hp64 : ptr + 21 < 2 ^ 64) (ha64 : aOff + 4 < 2 ^ 64) :
    let s' := semXIR I node4BodyIR s
    s'.o.toList = s.o.toList ++
      sib4Words (rd s.M) (ptr + 1) (((rd s.M (aOff + bit / 64)).toNat / 2 ^ (bit % 64)) % 4) ∧
    rd s'.M r4Ptr = toWord (ptr + 21) ∧
    rd s'.M r4PdA = toWord aOff ∧
    rd s'.M r4Bit = toWord (bit + 2) ∧
    rd s'.M r4J = rd s.M r4J ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    Inv s'.M := by
  have hs := hM.1; have hOne : rd s.M cOne = 1 := hM.2 0 (by decide); have h63 : rd s.M c63 = 63 := hM.2 3 (by decide)
  simp only [regs] at hs hpr haR
  dsimp only
  simp only [node4BodyIR, semXIR_seq]
  set p1 : XIR := .blk [.op .add r4Ptr r4Ptr cOne, .const r4Tmp (toWord 6),
    .op .shr r4WIdx r4Bit r4Tmp, .op .add r4WIdx r4PdA r4WIdx, .op .and r4Sh r4Bit c63]
  have wp1 : WF p1 := by simp +decide [p1, WF, Prim.dst, r4Ptr, r4Tmp, r4WIdx, r4Sh, regs, cTmp]
  have i1 := inv_sem I wp1 hM
  have hp1 : rd (semXIR I p1 s).M r4Ptr = toWord (ptr + 1) ∧
      rd (semXIR I p1 s).M r4WIdx = toWord (aOff + bit / 64) ∧
      rd (semXIR I p1 s).M r4Sh = toWord (bit % 64) ∧
      rd (semXIR I p1 s).M r4PdA = toWord aOff ∧
      rd (semXIR I p1 s).M r4Bit = toWord bit ∧
      rd (semXIR I p1 s).M r4J = rd s.M r4J ∧
      (semXIR I p1 s).o = s.o ∧
      (∀ x, regs ≤ x → rd (semXIR I p1 s).M x = rd s.M x) := by
    simp only [p1, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Ptr, r4Tmp, r4WIdx, r4Sh, cOne]; omega))
        only [rd_set_self, rd_set_ne, hp, hOne]
      rw [show (1 : Word) = toWord 1 from rfl, toWord_add']
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Ptr, r4Tmp, r4WIdx, r4Sh, r4PdA, r4Bit]; omega))
        only [rd_set_self, rd_set_ne, hpd, hbt]
      rw [toWord_shr6 (by omega), toWord_add']
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Ptr, r4Tmp, r4WIdx, r4Sh, r4Bit, c63]; omega))
        only [rd_set_self, rd_set_ne, hbt, h63]
      exact toWord_and63 (by omega)
    · simp (disch := first | decide | (simp only [r4Ptr, r4Tmp, r4WIdx, r4Sh, r4PdA]; omega)) only [rd_set_ne, hpd]
    · simp (disch := first | decide | (simp only [r4Ptr, r4Tmp, r4WIdx, r4Sh, r4Bit]; omega)) only [rd_set_ne, hbt]
    · simp (disch := first | decide | (simp only [r4Ptr, r4Tmp, r4WIdx, r4Sh, r4J]; omega)) only [rd_set_ne]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [r4Ptr, r4Tmp, r4WIdx, r4Sh]; omega)) only [rd_set_ne]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hp1
  generalize semXIR I p1 s = s1 at i1 r1 r2 r3 r4 r5 r6 r7 r8
  have i2 : Inv (semXIR I (.load r4Val r4WIdx) s1).M := inv_sem I (by simp +decide [WF, r4Val, regs, cTmp]) i1
  have hs1 := i1.1; simp only [regs] at hs1
  have hload : rd (semXIR I (.load r4Val r4WIdx) s1).M r4Val = rd s.M (aOff + bit / 64) ∧
      rd (semXIR I (.load r4Val r4WIdx) s1).M r4Ptr = toWord (ptr + 1) ∧
      rd (semXIR I (.load r4Val r4WIdx) s1).M r4Sh = toWord (bit % 64) ∧
      rd (semXIR I (.load r4Val r4WIdx) s1).M r4PdA = toWord aOff ∧
      rd (semXIR I (.load r4Val r4WIdx) s1).M r4Bit = toWord bit ∧
      rd (semXIR I (.load r4Val r4WIdx) s1).M r4J = rd s.M r4J ∧
      (semXIR I (.load r4Val r4WIdx) s1).o = s.o ∧
      (∀ x, regs ≤ x → rd (semXIR I (.load r4Val r4WIdx) s1).M x = rd s.M x) := by
    simp only [semXIR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, r7, fun x hx => ?_⟩
    · rw [rd_set_self (by simp only [r4Val]; omega), r2, toNat_toWord (by omega), r8 _ (by simp only [regs]; omega)]
    · rw [rd_set_ne (by decide), r1]
    · rw [rd_set_ne (by decide), r3]
    · rw [rd_set_ne (by decide), r4]
    · rw [rd_set_ne (by decide), r5]
    · rw [rd_set_ne (by decide), r6]
    · simp only [regs] at hx; rw [rd_set_ne (by simp only [r4Val]; omega), r8 x (by simp only [regs]; omega)]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hload
  generalize semXIR I (.load r4Val r4WIdx) s1 = s2 at i2 l1 l2 l3 l4 l5 l6 l7 l8
  set p3 : XIR := .blk [.op .shr r4Slot r4Val r4Sh, .const r4Tmp (toWord 3), .op .and r4Slot r4Slot r4Tmp]
  have wp3 : WF p3 := by simp +decide [p3, WF, Prim.dst, r4Slot, r4Tmp, regs, cTmp]
  have i3 := inv_sem I wp3 i2
  have hs2 := i2.1; simp only [regs] at hs2
  have hp3 : rd (semXIR I p3 s2).M r4Slot = toWord (((rd s.M (aOff + bit / 64)).toNat / 2 ^ (bit % 64)) % 4) ∧
      rd (semXIR I p3 s2).M r4Ptr = toWord (ptr + 1) ∧
      rd (semXIR I p3 s2).M r4PdA = toWord aOff ∧
      rd (semXIR I p3 s2).M r4Bit = toWord bit ∧
      rd (semXIR I p3 s2).M r4J = rd s.M r4J ∧
      (semXIR I p3 s2).o = s.o ∧
      (∀ x, regs ≤ x → rd (semXIR I p3 s2).M x = rd s.M x) := by
    simp only [p3, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, l7, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Slot, r4Tmp, r4Val, r4Sh]; omega))
        only [rd_set_self, rd_set_ne, l1, l3]
      exact bitvec_shr_and_3 _ _ (Nat.mod_lt _ (by decide))
    · simp (disch := first | decide | (simp only [r4Slot, r4Tmp, r4Ptr]; omega)) only [rd_set_ne, l2]
    · simp (disch := first | decide | (simp only [r4Slot, r4Tmp, r4PdA]; omega)) only [rd_set_ne, l4]
    · simp (disch := first | decide | (simp only [r4Slot, r4Tmp, r4Bit]; omega)) only [rd_set_ne, l5]
    · simp (disch := first | decide | (simp only [r4Slot, r4Tmp, r4J]; omega)) only [rd_set_ne, l6]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [r4Slot, r4Tmp]; omega)) only [rd_set_ne]
      exact l8 x (by simp only [regs]; omega)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hp3
  generalize semXIR I p3 s2 = s3 at i3 m1 m2 m3 m4 m5 m6 m7
  obtain ⟨b1, b2, b3, b4, b5, b6, i4⟩ := sib4IR_sem I s3 i3 m2 m1 (Nat.mod_lt _ (by decide))
    (by simp only [regs]; omega) (by omega)
  have hsib : sib4Words (rd s3.M) (ptr + 1) (((rd s.M (aOff + bit / 64)).toNat / 2 ^ (bit % 64)) % 4) =
      sib4Words (rd s.M) (ptr + 1) (((rd s.M (aOff + bit / 64)).toNat / 2 ^ (bit % 64)) % 4) := by
    have hw : ∀ o, wsAt (rd s3.M) (ptr + 1 + o) 4 = wsAt (rd s.M) (ptr + 1 + o) 4 := fun o => by
      simp only [wsAt]; exact List.map_congr_left fun q _ => m7 _ (by simp only [regs]; omega)
    have hw0 : wsAt (rd s3.M) (ptr + 1) 4 = wsAt (rd s.M) (ptr + 1) 4 := by
      simpa using hw 0
    simp only [sib4Words, hw0, hw 4, hw 8, hw 12]
  rw [m6, hsib] at b1
  rw [m3] at b3; rw [m4] at b4; rw [m5] at b5
  generalize semXIR I sib4IR s3 = s4 at i4 b1 b2 b3 b4 b5 b6
  set p5 : XIR := .blk [.const r4Tmp (toWord 20), .op .add r4Ptr r4Ptr r4Tmp,
    .const r4Tmp (toWord 2), .op .add r4Bit r4Bit r4Tmp]
  have wp5 : WF p5 := by simp +decide [p5, WF, Prim.dst, r4Tmp, r4Ptr, r4Bit, regs, cTmp]
  have i5 := inv_sem I wp5 i4
  have hs4 := i4.1; simp only [regs] at hs4
  refine ⟨by rw [show (semXIR I p5 s4).o = s4.o from rfl]; exact b1, ?_, ?_, ?_, ?_, fun x hx => ?_, i5⟩
  · simp only [p5, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4Bit]; omega))
      only [rd_set_self, rd_set_ne, b2]
    rw [toWord_add', show ptr + 1 + 20 = ptr + 21 by omega]
  · simp only [p5, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [r4Tmp, r4Ptr, r4Bit, r4PdA]; omega)) only [rd_set_ne, b3]
  · simp only [p5, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4Bit]; omega))
      only [rd_set_self, rd_set_ne, b4]
    rw [toWord_add']
  · simp only [p5, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [r4Tmp, r4Ptr, r4Bit, r4J]; omega)) only [rd_set_ne, b5]
  · simp only [regs] at hx
    simp only [p5, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [r4Tmp, r4Ptr, r4Bit]; omega)) only [rd_set_ne]
    exact (b6 x (by simp only [regs]; omega)).trans (m7 x (by simp only [regs]; omega))

private theorem decS_o (r : ℕ) (s : St) : (decS r s).o = s.o := rfl

private theorem open4BodyIR_sem (s : St) (hM : Inv s.M)
    {tB uOpen leafW nLvls a0Pd0 per ht j nOpen : ℕ}
    (hj : rd s.M r4J = toWord j) (hjlt : j < nOpen)
    (htr : regs ≤ tB) (hper : 0 < per) (hper64 : per < 2 ^ 64)
    (hht : ht * (per - 1) + 2 * nLvls ≤ 128)
    (hEnd : tB + uOpen + nOpen * (1 + leafW + 4 + 21 * nLvls) < 2 ^ 64)
    (hPd : tB + a0Pd0 + 9 * (nOpen / per) + 4 < 2 ^ 64) :
    let s' := semXIR I (open4BodyIR tB uOpen leafW nLvls a0Pd0 per ht) s
    let stride := 1 + leafW + 4 + 21 * nLvls
    s'.o.toList = s.o.toList ++
      open4OneWords (fun u => rd s.M (tB + u)) (uOpen + j * stride) leafW nLvls (a0Pd0 + 9 * (j / per)) (ht * (j % per)) ∧
    rd s'.M r4J = toWord (j + 1) ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    Inv s'.M := by
  have hs := hM.1; simp only [regs] at hs htr
  set stride := 1 + leafW + 4 + 21 * nLvls
  have h1s : 1 ≤ stride := by omega
  have hjstr : j * stride + stride ≤ nOpen * stride := by
    rw [show j * stride + stride = (j + 1) * stride by ring]
    exact Nat.mul_le_mul_right stride (by omega)
  have hN64 : nOpen < 2 ^ 64 := by
    have : nOpen ≤ nOpen * stride := Nat.le_mul_of_pos_right nOpen (by omega)
    omega
  have hj64 : j < 2 ^ 64 := by omega
  have hL64 : leafW < 2 ^ 64 := by
    have : stride ≤ nOpen * stride := Nat.le_mul_of_pos_left stride (by omega)
    omega
  have hK64 : nLvls < 2 ^ 64 := by
    have : stride ≤ nOpen * stride := Nat.le_mul_of_pos_left stride (by omega)
    omega
  dsimp only
  simp only [open4BodyIR, semXIR_seq]
  -- Phase 1: setup leaf pointer
  set b1 : XIR := .blk [.const r4Tmp (toWord stride), .op .mul r4Ptr r4J r4Tmp,
    .const r4Tmp (toWord (tB + uOpen + 1)), .op .add r4Ptr r4Ptr r4Tmp, .const r4LN (toWord leafW)]
  have wb1 : WF b1 := by simp +decide [b1, WF, Prim.dst, r4Tmp, r4Ptr, r4LN, regs, cTmp]
  have i1 := inv_sem I wb1 hM
  have hb1 : rd (semXIR I b1 s).M r4Ptr = toWord (tB + uOpen + j * stride + 1) ∧
      rd (semXIR I b1 s).M r4LN = toWord leafW ∧
      rd (semXIR I b1 s).M r4J = toWord j ∧
      (semXIR I b1 s).o = s.o ∧
      (∀ x, regs ≤ x → rd (semXIR I b1 s).M x = rd s.M x) := by
    simp only [b1, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    refine ⟨?_, ?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4LN, r4J]; omega))
        only [rd_set_self, rd_set_ne, hj]
      rw [toWord_mul', toWord_add', show j * stride + (tB + uOpen + 1) = tB + uOpen + j * stride + 1 by omega]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4LN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [r4Tmp, r4Ptr, r4LN, r4J]; omega)) only [rd_set_ne, hj]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [r4Tmp, r4Ptr, r4LN]; omega)) only [rd_set_ne]
  obtain ⟨p1, ln1, j1, o1, k1⟩ := hb1
  generalize semXIR I b1 s = s1 at i1 p1 ln1 j1 o1 k1
  -- Phase 2: leaf copy loop
  let PL : ℕ → St → Prop := fun m st => Inv st.M ∧
    rd st.M r4Ptr = toWord (tB + uOpen + j * stride + 1 + m) ∧
    rd st.M r4J = toWord j ∧
    (∀ x, regs ≤ x → rd st.M x = rd s.M x) ∧
    st.o.toList = s.o.toList ++ wsAt (fun u => rd s.M (tB + u)) (uOpen + j * stride + 1) m
  have hEL : ∀ r, r ≠ r4LC → r ≠ cTmp → rd (entryK r4LC r4LN (toWord leafW) s1.M) r = rd s1.M r :=
    fun r h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hL0 : PL 0 ⟨entryK r4LC r4LN (toWord leafW) s1.M, s1.o⟩ := by
    refine ⟨inv_entryK i1 (by decide), ?_, ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hEL _ (by decide) (by decide), p1, Nat.add_zero]
    · rw [hEL _ (by decide) (by decide), j1]
    · simp only [regs] at hx
      rw [hEL _ (by simp only [r4LC]; omega) (by simp only [cTmp]; omega), k1 x (by simp only [regs]; omega)]
    · rw [o1]; simp [wsAt]
  have hLstep : ∀ m st, m < leafW → PL m st → PL (m + 1) (decS r4LC (semXIR I leaf4CpBody st)) := by
    rintro m st hm ⟨si, sp, sj, sk, so⟩
    have hss := si.1; have hOne : rd st.M cOne = 1 := si.2 0 (by decide)
    simp only [regs] at hss
    have hd : ∀ y, y ≠ r4LC → rd (decS r4LC (semXIR I leaf4CpBody st)).M y = rd (semXIR I leaf4CpBody st).M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    refine ⟨inv_decS (inv_sem I wf_leaf4CpBody si) (by decide), ?_, ?_, fun x hx => ?_, ?_⟩
    · rw [hd _ (by decide)]
      simp only [leaf4CpBody, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
      simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Val, r4Ptr, cOne]; omega))
        only [rd_set_self, rd_set_ne, sp, hOne]
      rw [show (1 : Word) = toWord 1 from rfl, toWord_add', Nat.add_assoc]
    · rw [hd _ (by decide)]
      simp only [leaf4CpBody, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [r4Val, r4Ptr, r4J]; omega)) only [rd_set_ne, sj]
    · simp only [regs] at hx
      rw [hd _ (by simp only [r4LC]; omega)]
      simp only [leaf4CpBody, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [r4Val, r4Ptr]; omega)) only [rd_set_ne]
      exact sk x (by simp only [regs]; omega)
    · rw [show (decS r4LC (semXIR I leaf4CpBody st)).o = (semXIR I leaf4CpBody st).o from rfl]
      simp only [leaf4CpBody, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
      simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Val, r4Ptr]; omega))
        only [rd_set_self, rd_set_ne, sp, toNat_toWord (show tB + uOpen + j * stride + 1 + m < 2 ^ 64 by omega)]
      rw [so, sk _ (by simp only [regs]; omega), wsAt_add, List.append_assoc]
      simp only [wsAt, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
      have hidx : tB + uOpen + j * stride + 1 + m = tB + (uOpen + j * stride + 1 + m) := by omega
      rw [hidx]
  obtain ⟨i2, p2, j2, k2, o2⟩ := loopK_run I leaf4CpBody PL s1 i1 (c := r4LC) (n := r4LN) (K := leafW)
    (by decide) (by decide) (by decide) ln1 hL64 hL0 hLstep
  generalize semXIR I (.loopK r4LC r4LN (toWord leafW) leaf4CpBody) s1 = s2 at i2 p2 j2 k2 o2
  -- Phase 3: setup node loop
  set b3 : XIR := .blk [.const r4Tmp (toWord 4), .op .add r4Ptr r4Ptr r4Tmp,
    .const r4Tmp (toWord per), .op .divu r4Tmp2 r4J r4Tmp,
    .const r4Tmp (toWord 9), .op .mul r4PdA r4Tmp2 r4Tmp,
    .const r4Tmp (toWord (tB + a0Pd0)), .op .add r4PdA r4PdA r4Tmp,
    .const r4Tmp (toWord per), .op .remu r4Tmp2 r4J r4Tmp,
    .const r4Tmp (toWord ht), .op .mul r4Bit r4Tmp2 r4Tmp,
    .const r4KN (toWord nLvls)]
  have wb3 : WF b3 := by simp +decide [b3, WF, Prim.dst, r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN, regs, cTmp]
  have i3 := inv_sem I wb3 i2
  have hs2 := i2.1; simp only [regs] at hs2
  have hb3 : rd (semXIR I b3 s2).M r4Ptr = toWord (tB + uOpen + j * stride + 1 + leafW + 4) ∧
      rd (semXIR I b3 s2).M r4PdA = toWord (tB + a0Pd0 + 9 * (j / per)) ∧
      rd (semXIR I b3 s2).M r4Bit = toWord (ht * (j % per)) ∧
      rd (semXIR I b3 s2).M r4KN = toWord nLvls ∧
      rd (semXIR I b3 s2).M r4J = toWord j ∧
      (semXIR I b3 s2).o = s2.o ∧
      (∀ x, regs ≤ x → rd (semXIR I b3 s2).M x = rd s.M x) := by
    simp only [b3, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN]; omega))
        only [rd_set_self, rd_set_ne, p2]
      rw [toWord_add']
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN, r4J]; omega))
        only [rd_set_self, rd_set_ne, j2]
      rw [toWord_divu' hj64 hper64, toWord_mul', toWord_add',
        show j / per * 9 + (tB + a0Pd0) = tB + a0Pd0 + 9 * (j / per) by ring]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN, r4J]; omega))
        only [rd_set_self, rd_set_ne, j2]
      rw [toWord_remu' hj64 hper64, toWord_mul', Nat.mul_comm]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN, r4J]; omega))
        only [rd_set_ne, j2]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [r4Tmp, r4Ptr, r4Tmp2, r4PdA, r4Bit, r4KN]; omega)) only [rd_set_ne]
      exact k2 x (by simp only [regs]; omega)
  obtain ⟨p3, pd3, bt3, kn3, j3, o3, k3⟩ := hb3
  generalize semXIR I b3 s2 = s3 at i3 p3 pd3 bt3 kn3 j3 o3 k3
  -- Phase 4: node loop (`nLvls` iterations)
  let PK : ℕ → St → Prop := fun k st => Inv st.M ∧
    rd st.M r4Ptr = toWord (tB + uOpen + j * stride + 1 + leafW + 4 + 21 * k) ∧
    rd st.M r4PdA = toWord (tB + a0Pd0 + 9 * (j / per)) ∧
    rd st.M r4Bit = toWord (ht * (j % per) + 2 * k) ∧
    rd st.M r4J = toWord j ∧
    (∀ x, regs ≤ x → rd st.M x = rd s.M x) ∧
    st.o.toList = s2.o.toList ++ (List.range k).flatMap fun m =>
      let qBase := uOpen + j * stride + 1 + leafW + 4 + 21 * m + 1
      let bit := ht * (j % per) + 2 * m
      let slot := ((rd s.M (tB + (a0Pd0 + 9 * (j / per) + bit / 64))).toNat / 2 ^ (bit % 64)) % 4
      sib4Words (fun u => rd s.M (tB + u)) qBase slot
  have hEK : ∀ r, r ≠ r4KC → r ≠ cTmp → rd (entryK r4KC r4KN (toWord nLvls) s3.M) r = rd s3.M r :=
    fun r h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hK0 : PK 0 ⟨entryK r4KC r4KN (toWord nLvls) s3.M, s3.o⟩ := by
    refine ⟨inv_entryK i3 (by decide), ?_, ?_, ?_, ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hEK _ (by decide) (by decide), p3, Nat.mul_zero, Nat.add_zero]
    · rw [hEK _ (by decide) (by decide), pd3]
    · rw [hEK _ (by decide) (by decide), bt3, Nat.mul_zero, Nat.add_zero]
    · rw [hEK _ (by decide) (by decide), j3]
    · simp only [regs] at hx
      rw [hEK _ (by simp only [r4KC]; omega) (by simp only [cTmp]; omega), k3 x (by simp only [regs]; omega)]
    · rw [o3]; simp
  have hKstep : ∀ k st, k < nLvls → PK k st → PK (k + 1) (decS r4KC (semXIR I node4BodyIR st)) := by
    rintro k st hk ⟨si, sp, spd, sbt, sj, sk, so⟩
    have hrem : j % per ≤ per - 1 := by have := Nat.mod_lt j hper; omega
    have hbitLt : ht * (j % per) + 2 * k < 128 := by
      have := Nat.mul_le_mul_left ht hrem; omega
    have hdivLe : j / per ≤ nOpen / per := Nat.div_le_div_right (by omega)
    have hptr64 : tB + uOpen + j * stride + 1 + leafW + 4 + 21 * k + 21 < 2 ^ 64 := by
      have : 21 * (k + 1) ≤ 21 * nLvls := Nat.mul_le_mul_left 21 (by omega)
      omega
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := node4BodyIR_sem I st si sp spd sbt
      (by simp only [regs]; omega) (by simp only [regs]; omega) hbitLt hptr64 (by omega)
    have hd : ∀ y, y ≠ r4KC → rd (decS r4KC (semXIR I node4BodyIR st)).M y = rd (semXIR I node4BodyIR st).M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    refine ⟨inv_decS n7 (by decide), ?_, ?_, ?_, ?_, fun x hx => ?_, ?_⟩
    · rw [hd _ (by decide), n2, show tB + uOpen + j * stride + 1 + leafW + 4 + 21 * (k + 1) =
        tB + uOpen + j * stride + 1 + leafW + 4 + 21 * k + 21 by omega]
    · rw [hd _ (by decide), n3]
    · rw [hd _ (by decide), n4, show ht * (j % per) + 2 * (k + 1) = ht * (j % per) + 2 * k + 2 by omega]
    · rw [hd _ (by decide), n5, sj]
    · simp only [regs] at hx
      rw [hd _ (by simp only [r4KC]; omega), n6 x (by simp only [regs]; omega), sk x (by simp only [regs]; omega)]
    · rw [decS_o, n1, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← so]
      refine congrArg (st.o.toList ++ ·) ?_
      have htr' : regs ≤ tB := htr
      have haEq : rd st.M (tB + a0Pd0 + 9 * (j / per) + (ht * (j % per) + 2 * k) / 64) =
          rd s.M (tB + (a0Pd0 + 9 * (j / per) + (ht * (j % per) + 2 * k) / 64)) := by
        refine (sk _ (Nat.le_trans htr' (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _))).trans ?_
        exact congrArg (rd s.M) (by simp only [Nat.add_assoc])
      have hw : ∀ o, wsAt (rd st.M) (tB + uOpen + j * stride + 1 + leafW + 4 + 21 * k + 1 + o) 4 =
          wsAt (fun u => rd s.M (tB + u)) (uOpen + j * stride + 1 + leafW + 4 + 21 * k + 1 + o) 4 := fun o => by
        simp only [wsAt]
        refine List.map_congr_left fun q _ => ?_
        refine (sk _ (Nat.le_trans htr' (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _))).trans ?_
        exact congrArg (rd s.M) (by simp only [Nat.add_assoc])
      have hw0 : wsAt (rd st.M) (tB + uOpen + j * stride + 1 + leafW + 4 + 21 * k + 1) 4 =
          wsAt (fun u => rd s.M (tB + u)) (uOpen + j * stride + 1 + leafW + 4 + 21 * k + 1) 4 := by
        simpa using hw 0
      rw [haEq]
      simp only [sib4Words, hw0, hw 4, hw 8, hw 12]
  obtain ⟨i4, -, -, -, j4, k4, o4⟩ := loopK_run I node4BodyIR PK s3 i3 (c := r4KC) (n := r4KN) (K := nLvls)
    (by decide) (by decide) (by decide) kn3 hK64 hK0 hKstep
  generalize semXIR I (.loopK r4KC r4KN (toWord nLvls) node4BodyIR) s3 = s4 at i4 j4 k4 o4
  -- Phase 5: `r4J += 1`
  have i5 := inv_sem I (P := .blk [.op .add r4J r4J cOne]) (by simp +decide [WF, Prim.dst, r4J, regs, cTmp]) i4
  have hs4 := i4.1; have hOne4 : rd s4.M cOne = 1 := i4.2 0 (by decide); simp only [regs] at hs4
  refine ⟨?_, ?_, fun x hx => ?_, i5⟩
  · rw [show (semXIR I (.blk [.op .add r4J r4J cOne]) s4).o = s4.o from rfl, o4, o2, List.append_assoc]
    rfl
  · simp only [semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [r4J]; omega), j4, hOne4, show (1 : Word) = toWord 1 from rfl, toWord_add']
  · simp only [regs] at hx
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by simp only [r4J]; omega)]
    exact k4 x (by simp only [regs]; omega)

/-- **Full semantics of `open4OutIR`**: appends `open4Words (fun u => rd s.M (tB + u)) ...` and preserves heap. -/
theorem open4OutIR_sem (s : St) (hM : Inv s.M)
    {tB uOpen leafW nLvls a0Pd0 per ht nOpen : ℕ}
    (htr : regs ≤ tB) (hper : 0 < per) (hper64 : per < 2 ^ 64)
    (hht : ht * (per - 1) + 2 * nLvls ≤ 128)
    (hEnd : tB + uOpen + nOpen * (1 + leafW + 4 + 21 * nLvls) < 2 ^ 64)
    (hPd : tB + a0Pd0 + 9 * (nOpen / per) + 4 < 2 ^ 64) :
    let s' := semXIR I (open4OutIR tB uOpen leafW nLvls a0Pd0 per ht nOpen) s
    s'.o.toList = s.o.toList ++ open4Words (fun u => rd s.M (tB + u)) uOpen leafW nLvls a0Pd0 per ht nOpen ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    Inv s'.M := by
  have hs := hM.1; simp only [regs] at hs htr
  have hO64 : nOpen < 2 ^ 64 := by
    have : nOpen ≤ nOpen * (1 + leafW + 4 + 21 * nLvls) := Nat.le_mul_of_pos_right nOpen (by omega)
    omega
  dsimp only
  simp only [open4OutIR, semXIR_seq]
  set pre : XIR := .blk [.const r4J 0, .const r4ON (toWord nOpen)]
  have wpre : WF pre := by simp +decide [pre, WF, Prim.dst, r4J, r4ON, regs, cTmp]
  have i0 := inv_sem I wpre hM
  have hpre : rd (semXIR I pre s).M r4J = toWord 0 ∧ rd (semXIR I pre s).M r4ON = toWord nOpen ∧
      (semXIR I pre s).o = s.o ∧ (∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x) := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4J, r4ON]; omega))
        only [rd_set_self, rd_set_ne]; rfl
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, r4J, r4ON]; omega))
        only [rd_set_self, rd_set_ne]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [r4J, r4ON]; omega)) only [rd_set_ne]
  obtain ⟨j0, n0, o0, k0⟩ := hpre
  generalize semXIR I pre s = s0 at i0 j0 n0 o0 k0
  let PO : ℕ → St → Prop := fun j st => Inv st.M ∧ rd st.M r4J = toWord j ∧
    (∀ x, regs ≤ x → rd st.M x = rd s.M x) ∧
    st.o.toList = s.o.toList ++ open4Words (fun u => rd s.M (tB + u)) uOpen leafW nLvls a0Pd0 per ht j
  have hEO : ∀ r, r ≠ r4OC → r ≠ cTmp → rd (entryK r4OC r4ON (toWord nOpen) s0.M) r = rd s0.M r :=
    fun r h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hP0 : PO 0 ⟨entryK r4OC r4ON (toWord nOpen) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK i0 (by decide), ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hEO _ (by decide) (by decide), j0]
    · simp only [regs] at hx
      rw [hEO _ (by simp only [r4OC]; omega) (by simp only [cTmp]; omega), k0 x (by simp only [regs]; omega)]
    · rw [o0]; simp [open4Words]
  have hPstep : ∀ j st, j < nOpen → PO j st →
      PO (j + 1) (decS r4OC (semXIR I (open4BodyIR tB uOpen leafW nLvls a0Pd0 per ht) st)) := by
    rintro j st hj ⟨si, sj, sk, so⟩
    obtain ⟨b1, b2, b3, b4⟩ := open4BodyIR_sem I st si sj hj (by simp only [regs]; omega) hper hper64 hht hEnd hPd
    have hd : ∀ y, y ≠ r4OC →
        rd (decS r4OC (semXIR I (open4BodyIR tB uOpen leafW nLvls a0Pd0 per ht) st)).M y =
        rd (semXIR I (open4BodyIR tB uOpen leafW nLvls a0Pd0 per ht) st).M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    refine ⟨inv_decS b4 (by decide), ?_, fun x hx => ?_, ?_⟩
    · rw [hd _ (by decide), b2]
    · simp only [regs] at hx
      rw [hd _ (by simp only [r4OC]; omega), b3 x (by simp only [regs]; omega), sk x (by simp only [regs]; omega)]
    · have hsplit : open4Words (fun u => rd s.M (tB + u)) uOpen leafW nLvls a0Pd0 per ht (j + 1) =
          open4Words (fun u => rd s.M (tB + u)) uOpen leafW nLvls a0Pd0 per ht j ++
            open4OneWords (fun u => rd s.M (tB + u)) (uOpen + j * (1 + leafW + 4 + 21 * nLvls))
              leafW nLvls (a0Pd0 + 9 * (j / per)) (ht * (j % per)) := by
        unfold open4Words
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [decS_o, b1, hsplit, ← List.append_assoc, ← so]
      refine congrArg (st.o.toList ++ ·) ?_
      have hW : (fun u => rd st.M (tB + u)) = (fun u => rd s.M (tB + u)) :=
        funext fun u => sk (tB + u) (by simp only [regs]; omega)
      rw [hW]
  obtain ⟨f1, -, f3, f4⟩ := loopK_run I (open4BodyIR tB uOpen leafW nLvls a0Pd0 per ht) PO s0 i0
    (c := r4OC) (n := r4ON) (K := nOpen) (by decide) (by decide) (by decide) n0 hO64 hP0 hPstep
  exact ⟨f4, f3, f1⟩

end Open4Sem

/-! ## Generic `runSegIR` helper + `.fs` proof segment -/

/-- One `.fs` entry's proof words at stream word `u`: drop 32 bytes (4 words) after the length word. -/
def fsPieceSeg (u len : ℕ) : Seg := .cp (u + 5) ((len - 32) / 8)

theorem shift_fsPieceSeg (W : ℕ → Word) : Shift W fsPieceSeg := fun b u len => by
  simp only [fsPieceSeg, segOut, Nat.zero_add, Nat.add_assoc]

/-- Run a `Seg` at stream base `tB`. -/
def runSegIR (tB : ℕ) (sg : Seg) : XIR :=
  .seq (leftPre tB) (segIR apC 0 sg)

theorem wf_runSegIR (tB : ℕ) (sg : Seg) (hD : depthSeg sg ≤ 9) : WF (runSegIR tB sg) :=
  ⟨by simp +decide [leftPre, WF, Prim.dst, oR, oBd, oKF, regs, cTmp], wf_segIR apC sg 0 hD⟩

theorem noLoopT_runSegIR (tB : ℕ) (sg : Seg) : NoLoopT (runSegIR tB sg) :=
  ⟨trivial, noLoopT_segIR apC sg 0⟩

theorem sizeIR_runSegIR (tB : ℕ) (sg : Seg) : sizeIR (runSegIR tB sg) = 6 + segSize sg := by
  simp only [runSegIR, leftPre, sizeIR, sizeIR_segIR, blkSteps, List.length_cons, List.length_nil]
  have h5 : (if 0 + 1 + 1 + 1 = 0 then 1 else 2 * (0 + 1 + 1 + 1) - 1) = 5 := rfl
  omega

theorem outs_runSegIR_le (tB : ℕ) (sg : Seg) (t : ℕ) :
    outs (runSegIR tB sg) t ≤ segOuts sg := by
  have h := outs_segIR apC sg 0 t
  simp only [runSegIR, leftPre, outs, Nat.zero_add]
  exact h

theorem cost_runSegIR (tB : ℕ) (sg : Seg) (t : ℕ) (hX : okX sg = true) :
    cost (runSegIR tB sg) t = 6 + segCost sg := by
  simp only [runSegIR, leftPre, cost, cost_segIR_okX apC t sg 0 hX, blkSteps, List.length_cons, List.length_nil]
  have h5 : (if 0 + 1 + 1 + 1 = 0 then 1 else 2 * (0 + 1 + 1 + 1) - 1) = 5 := rfl
  omega

/-- Semantics of `runSegIR`: appends `segOut (fun u => rd s.M (tB + u)) false 0 sg` and preserves heap. -/
theorem runSegIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {tB span : ℕ} {sg : Seg}
    (hX : okX sg = true) (hD : depthSeg sg ≤ 9)
    (htr : regs ≤ tB) (htw : tB + span < 2 ^ 40)
    (hcongr : ∀ W₁ W₂ : ℕ → Word, (∀ v < span, W₁ v = W₂ v) → segOut W₁ false 0 sg = segOut W₂ false 0 sg) :
    (semXIR I (runSegIR tB sg) s).o.toList = s.o.toList ++ segOut (fun u => rd s.M (tB + u)) false 0 sg ∧
    (∀ x, regs ≤ x → rd (semXIR I (runSegIR tB sg) s).M x = rd s.M x) ∧
    Inv (semXIR I (runSegIR tB sg) s).M := by
  have hs := hM.1; simp only [regs] at hs
  have wpre : WF (leftPre tB) := by simp +decide [leftPre, WF, Prim.dst, oR, oBd, oKF]
  have r0 : rd (semXIR I (leftPre tB) s).M oR = toWord tB ∧ rd (semXIR I (leftPre tB) s).M (oBd 0) = toWord 0 ∧
      rd (semXIR I (leftPre tB) s).M oKF = 0 ∧ (semXIR I (leftPre tB) s).o = s.o ∧
      ∀ x, regs ≤ x → rd (semXIR I (leftPre tB) s).M x = rd s.M x := by
    simp only [leftPre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, oR, oBd, oKF]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, oR, oBd, oKF]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, oR, oBd, oKF]; omega))
        only [rd_set_self, rd_set_ne]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [oR, oBd, oKF]; omega)) only [rd_set_ne]
  obtain ⟨p0, b0, k0, o0, h0⟩ := r0
  have hc1 : Ctx s.M tB false (semXIR I (leftPre tB) s) :=
    ⟨inv_sem I wpre hM, size_sem I _ s, h0, p0, by simp [k0]⟩
  have e2 := segIR_sem I apC (hA_apC htr (by omega)) sg 0 0 _ (okSeg_of_okX _ hX) hD hc1 b0
  have hc2 := ctx_segIR I apC sg 0 hD hc1
  simp only [runSegIR, semXIR_seq]
  rw [e2, o0, hcongr (src s.M apC tB) (fun u => rd s.M (tB + u)) (fun v hv => src_apC s.M (by omega))]
  exact ⟨rfl, hc2.heap, hc2.inv⟩

/-! ## Plan specification and equivalence to `reassemble4` -/

/-- Compressed specification of a 2-level 4-ary `VInner4` child plan (`Pure4_t7` or `Leaf4_t8`). -/
structure Plan4OutSpec where
  len0 : ℕ
  preBlks : List (ℕ × List (ℕ × ℕ))
  midBlks : List (ℕ × List (ℕ × ℕ))
  postBlks : List (ℕ × List (ℕ × ℕ))
  iOpen0 : ℕ
  uOpen0 : ℕ
  leafW0 : ℕ
  nLvls0 : ℕ
  pd0 : ℕ
  a0Pd0 : ℕ
  per0 : ℕ
  ht0 : ℕ
  nOpen0 : ℕ
  uMid : ℕ
  iOpen1 : ℕ
  uOpen1 : ℕ
  leafW1 : ℕ
  nLvls1 : ℕ
  pd1 : ℕ
  a0Pd1 : ℕ
  per1 : ℕ
  ht1 : ℕ
  nOpen1 : ℕ
  uPost : ℕ
  proofWords : ℕ
  totalWords : ℕ

namespace Plan4OutSpec

def iMid (sp : Plan4OutSpec) : ℕ := sp.iOpen0 + sp.nOpen0 * (1 + sp.nLvls0)
def iPost (sp : Plan4OutSpec) : ℕ := sp.iOpen1 + sp.nOpen1 * (1 + sp.nLvls1)
def preSeg (sp : Plan4OutSpec) : Seg := blksF fsPieceSeg 6 sp.preBlks
def midSeg (sp : Plan4OutSpec) : Seg := blksF fsPieceSeg sp.uMid sp.midBlks
def postSeg (sp : Plan4OutSpec) : Seg := blksF fsPieceSeg sp.uPost sp.postBlks
def trBlks (sp : Plan4OutSpec) : List (ℕ × List (ℕ × ℕ)) :=
  -- Drop `len0` from the first pre-block or keep `trSegB` directly via `preBlks` tail?
  -- Simpler: `trSeg` uses `entSeg` starting at `u = 6` directly on ALL blocks!
  sp.preBlks ++
  [(sp.nOpen0, [(1, 8 * sp.leafW0), (sp.nLvls0, 128)])] ++
  sp.midBlks ++
  [(sp.nOpen1, [(1, 8 * sp.leafW1), (sp.nLvls1, 128)])] ++
  sp.postBlks

/-- Full trace segment directly from `blksF entSeg 6 sp.trBlks` (no need to peel `len0`!). -/
def trSeg (sp : Plan4OutSpec) : Seg :=
  .cat (.wd (toWord ((blkLens sp.trBlks).length + 1)))
    (.cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4) (blksF entSeg 6 sp.trBlks))))

/-- Word list of the reassembled 4-ary proof according to `sp`. -/
def proofWordsOf (sp : Plan4OutSpec) (W : ℕ → Word) : List Word :=
  segOut W false 0 sp.preSeg ++
  open4Words W sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0 ++
  segOut W false 0 sp.midSeg ++
  open4Words W sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1 ++
  segOut W false 0 sp.postSeg

end Plan4OutSpec

/-- `walk u lens` index `k` is `(u + lanesOf (lens.take k), lens[k])`. -/
private theorem walk_getElem (lens : List ℕ) : ∀ (u k : ℕ) (hk : k < lens.length),
    (walk u lens)[k]'(by rw [length_walk]; exact hk) = (u + lanesOf (lens.take k), lens[k])
  | u, 0, hk => by
    cases lens with
    | nil => simp at hk
    | cons l r => simp [walk, lanesOf]
  | u, k + 1, hk => by
    cases lens with
    | nil => simp at hk
    | cons l r =>
      simp only [walk, List.getElem_cons_succ, List.take_succ_cons, lanesOf, List.map_cons, List.sum_cons]
      rw [walk_getElem r (u + 5 + l / 8) k (by simpa using hk)]
      simp only [lanesOf, Prod.mk.injEq, and_true]
      omega

private theorem getD_readTrace6 (lens : List ℕ) (W : ℕ → Word) (k : ℕ) (hk : k < lens.length)
    (d : ByteArray × Digest) :
    (readTrace6 lens W).getD (k + 1) d = entAt W (6 + lanesOf (lens.take k)) lens[k] := by
  rw [readTrace6, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [length_walk]; exact hk), Option.map_some, Option.getD_some,
    walk_getElem lens 6 k hk]

/-- Linear `O(n)` structural checker verifying `es` starts with `.fs` entries matching lengths `ls`. -/
def checkFsWalk : List PE6 → List ℕ → Bool
  | _, [] => true
  | [], _ :: _ => false
  | e :: es, l :: ls =>
    (e.len == l) && (l % 8 == 0) && decide (32 ≤ l) &&
    (match e.k with | .fs _ _ => true | _ => false) &&
    checkFsWalk es ls

/-- Linear `O(nLvls)` structural checker verifying `n` consecutive 4-ary `.node` entries. -/
def checkOpen4Nodes (pd sh ht : ℕ) : ℕ → ℕ → List PE6 → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | k, n + 1, e :: es =>
    (e.len == 128) &&
    (match e.k with
     | .node pd' sh' h' lvl' _ => (pd' == pd) && (sh' == sh) && (h' == ht) && (lvl' == 2 * k)
     | _ => false) &&
    checkOpen4Nodes pd sh ht (k + 1) n es

/-- Linear `O(nOpen * nLvls)` structural checker verifying `n` consecutive 4-ary openings (`1 leaf + nLvls nodes`). -/
def checkOpen4Walk (leafW nLvls pd0 per ht : ℕ) : ℕ → ℕ → List PE6 → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | j, n + 1, eL :: rest =>
    (eL.k == .leaf) && (eL.len == 8 * leafW) &&
    checkOpen4Nodes (pd0 + j / per) (ht * (j % per)) ht 0 nLvls rest &&
    checkOpen4Walk leafW nLvls pd0 per ht (j + 1) n (rest.drop nLvls)

/-- Linear `O(nPds)` structural checker verifying `q` consecutive `pd` entries have answer offsets `aExpect + 9 * m`. -/
def checkPdsWalk : ℕ → ℕ → ℕ → List PE6 → Bool
  | _, _, 0, _ => true
  | _, _, _ + 1, [] => false
  | u, aExpect, q + 1, e :: es =>
    (u + 1 + e.len / 8 == aExpect) &&
    checkPdsWalk (u + 5 + e.len / 8) (aExpect + 9) q es

/-- Linear `O(n)` check of one 4-ary open block against `P` and `lens`. -/
def checkOpen4 (P : List PE6) (lens : List ℕ) (i0 uOpen leafW nLvls pd0 a0Pd0 per ht nOpen : ℕ) : Bool :=
  decide (0 < nOpen) && decide (0 < per) && decide (per < 2 ^ 32) &&
  decide (ht % 2 == 0) && decide (ht * (per - 1) + 2 * nLvls ≤ 128) &&
  decide (2 * nLvls ≤ ht) &&
  decide (uOpen + nOpen * (1 + leafW + 4 + 21 * nLvls) < 2 ^ 32) &&
  decide (a0Pd0 + 9 * (nOpen / per) + 4 < 2 ^ 32) &&
  decide (1 ≤ pd0) && decide (pd0 + (nOpen + per - 1) / per ≤ P.length) &&
  decide (i0 + nOpen * (1 + nLvls) ≤ P.length) &&
  (6 + lanesOf (lens.take (i0 - 1)) == uOpen) &&
  checkPdsWalk (6 + lanesOf (lens.take (pd0 - 1))) a0Pd0 ((nOpen + per - 1) / per) (P.drop pd0) &&
  checkOpen4Walk leafW nLvls pd0 per ht 0 nOpen (P.drop i0)

/-- Strictly `O(|P|)` kernel-decidable validity check for `Plan4OutSpec` against `P` (zero `Array`, zero `getD`). -/
def plan4OutOk (P : List PE6) (sp : Plan4OutSpec) : Bool :=
  let lens := blkLens sp.trBlks
  decide (2 ≤ P.length) &&
  (P.getD 0 default == ⟨.q0, 7⟩) &&
  (P.map PE6.len == 7 :: lens) &&
  lens.all (fun l => l % 8 == 0 && decide (l < 2 ^ 32)) &&
  (6 + lanesOf lens == sp.totalWords) &&
  (sp.iOpen0 == 1 + (blkLens sp.preBlks).length) &&
  decide (sp.iMid < P.length) &&
  decide (sp.iMid ≤ sp.iOpen1) &&
  (sp.iOpen1 == sp.iMid + (blkLens sp.midBlks).length) &&
  decide (sp.iPost < P.length) &&
  (sp.iPost + (blkLens sp.postBlks).length == P.length) &&
  (6 + lanesOf (lens.take (sp.iMid - 1)) == sp.uMid) &&
  (6 + lanesOf (lens.take (sp.iPost - 1)) == sp.uPost) &&
  decide (sp.uMid + lanesOf (blkLens sp.midBlks) ≤ sp.totalWords) &&
  decide (sp.uPost + lanesOf (blkLens sp.postBlks) ≤ sp.totalWords) &&
  checkFsWalk (P.drop 1) (blkLens sp.preBlks) &&
  checkOpen4 P lens sp.iOpen0 sp.uOpen0 sp.leafW0 sp.nLvls0 sp.pd0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0 &&
  checkFsWalk (P.drop sp.iMid) (blkLens sp.midBlks) &&
  checkOpen4 P lens sp.iOpen1 sp.uOpen1 sp.leafW1 sp.nLvls1 sp.pd1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1 &&
  checkFsWalk (P.drop sp.iPost) (blkLens sp.postBlks) &&
  (segLen false sp.preSeg + sp.nOpen0 * (sp.leafW0 + 12 * sp.nLvls0) +
   segLen false sp.midSeg + sp.nOpen1 * (sp.leafW1 + 12 * sp.nLvls1) +
   segLen false sp.postSeg == sp.proofWords) &&
  okX sp.preSeg && decide (depthSeg sp.preSeg ≤ 9) &&
  okX sp.midSeg && decide (depthSeg sp.midSeg ≤ 9) &&
  okX sp.postSeg && decide (depthSeg sp.postSeg ≤ 9) &&
  okX sp.trSeg && decide (depthSeg sp.trSeg ≤ 9)

private theorem segOut_blksF_congr (f : ℕ → ℕ → Seg) (W₁ W₂ : ℕ → Word)
    (hf : ∀ u l, (∀ v, u ≤ v → v < u + 5 + l / 8 → W₁ v = W₂ v) →
      segOut W₁ false 0 (f u l) = segOut W₂ false 0 (f u l))
    (hS1 : Shift W₁ f) (hS2 : Shift W₂ f) (u : ℕ) (bs : List (ℕ × List (ℕ × ℕ)))
    (hEq : ∀ v, u ≤ v → v < u + lanesOf (blkLens bs) → W₁ v = W₂ v) :
    segOut W₁ false 0 (blksF f u bs) = segOut W₂ false 0 (blksF f u bs) := by
  rw [segOut_blksF W₁ hS1, segOut_blksF W₂ hS2]
  suffices ∀ (ls : List ℕ) (u : ℕ), (∀ v, u ≤ v → v < u + lanesOf ls → W₁ v = W₂ v) →
      segOut W₁ false 0 (segsF f u ls) = segOut W₂ false 0 (segsF f u ls) from this (blkLens bs) u hEq
  intro ls
  induction ls with
  | nil => intro _ _; rfl
  | cons l r ih =>
    intro u h
    simp only [lanesOf, List.map_cons, List.sum_cons] at h
    simp only [segsF, segOut]
    rw [hf u l (fun v h1 h2 => h v h1 (by omega)),
      ih (u + 5 + l / 8) (fun v h1 h2 => h v (by omega) (by simp only [lanesOf] at h2; omega))]

private theorem segOut_fsPieceSeg_congr (W₁ W₂ : ℕ → Word) (u l : ℕ)
    (h : ∀ v, u ≤ v → v < u + 5 + l / 8 → W₁ v = W₂ v) :
    segOut W₁ false 0 (fsPieceSeg u l) = segOut W₂ false 0 (fsPieceSeg u l) := by
  simp only [fsPieceSeg, segOut, Nat.zero_add]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  exact h _ (by omega) (by omega)

private theorem segOut_entSeg_congr (W₁ W₂ : ℕ → Word) (u l : ℕ)
    (h : ∀ v, u ≤ v → v < u + 5 + l / 8 → W₁ v = W₂ v) :
    segOut W₁ false 0 (entSeg u l) = segOut W₂ false 0 (entSeg u l) := by
  simp only [entSeg, segOut, Nat.zero_add, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  exact h _ (by omega) (by omega)

private theorem bodyTo4_split (tr : Trace) (P : List PE6) (a b : ℕ) :
    (List.range (a + b)).flatMap (fun i => contrib4 tr i (P.getD i default)) =
    (List.range a).flatMap (fun i => contrib4 tr i (P.getD i default)) ++
    (List.range b).flatMap (fun j => contrib4 tr (a + j) (P.getD (a + j) default)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

private theorem checkFsWalk_getD : ∀ (es : List PE6) (ls : List ℕ),
    checkFsWalk es ls = true →
    ls.length ≤ es.length ∧
    ∀ k (hk : k < ls.length),
      let e := es.getD k default
      let l := ls[k]
      e.len = l ∧ l % 8 = 0 ∧ 32 ≤ l ∧ ∃ a b, e.k = .fs a b
  | _, [], _ => ⟨Nat.zero_le _, fun _ hk => absurd hk (by simp)⟩
  | [], _ :: _, h => by simp [checkFsWalk] at h
  | e :: es, l :: ls, h => by
    simp only [checkFsWalk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hlen, h8⟩, h32⟩, hfs⟩, hrest⟩ := h
    obtain ⟨ihLen, ihAt⟩ := checkFsWalk_getD es ls hrest
    refine ⟨by simp; omega, fun k hk => ?_⟩
    cases k with
    | zero =>
      dsimp only [List.getD_cons_zero, List.getElem_cons_zero]
      refine ⟨hlen, h8, h32, ?_⟩
      cases hk' : e.k with
      | fs a b => exact ⟨a, b, hk'⟩
      | q0 | seed | leaf | node _ _ _ _ _ => simp [hk'] at hfs
    | succ k' =>
      simpa using ihAt k' (by simpa using hk)

private theorem checkPdsWalk_getD {P : List PE6} {lens : List ℕ} (hP : P.map PE6.len = 7 :: lens) :
    ∀ (pd u aExp n : ℕ), 1 ≤ pd → pd + n ≤ P.length →
    u = 6 + lanesOf (lens.take (pd - 1)) →
    checkPdsWalk u aExp n (P.drop pd) = true →
    ∀ q < n, 6 + lanesOf (lens.take (pd + q - 1)) + 1 + (P.getD (pd + q) default).len / 8 = aExp + 9 * q
  | _, _, _, 0, _, _, _, _, _, hq => absurd hq (by omega)
  | pd, u, aExp, n + 1, h1, hlen, hu, hchk, q, hq => by
    have hPlen : P.length = lens.length + 1 := by have := congrArg List.length hP; simpa using this
    have hpdLt : pd < P.length := by omega
    have hdrop : P.drop pd = P[pd] :: P.drop (pd + 1) := List.drop_eq_getElem_cons hpdLt
    rw [hdrop, checkPdsWalk, Bool.and_eq_true, beq_iff_eq] at hchk
    cases q with
    | zero =>
      simp only [Nat.add_zero, Nat.mul_zero]
      rw [← hu, List.getD_eq_getElem _ _ hpdLt]
      exact hchk.1
    | succ q' =>
      have hlenAt : lens[pd - 1]'(by omega) = P[pd].len := by
        have hm : (P.map PE6.len)[pd]'(by simp; omega) = (7 :: lens)[pd]'(by simp; omega) := by simp [hP]
        have h2 : (7 :: lens)[pd]'(by simp; omega) = lens[pd - 1]'(by omega) := by
          cases pd with | zero => omega | succ p => rfl
        rw [List.getElem_map, h2] at hm
        exact hm.symm
      have hu' : u + 5 + P[pd].len / 8 = 6 + lanesOf (lens.take (pd + 1 - 1)) := by
        rw [show pd + 1 - 1 = (pd - 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega),
          lanesOf_append, hlenAt, hu]
        simp only [lanesOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      have ih := checkPdsWalk_getD hP (pd + 1) (u + 5 + P[pd].len / 8) (aExp + 9) n
        (by omega) (by omega) hu' hchk.2 q' (by omega)
      rw [show pd + (q' + 1) = pd + 1 + q' by omega, show aExp + 9 * (q' + 1) = aExp + 9 + 9 * q' by ring]
      exact ih

private theorem checkOpen4Nodes_getD (pd sh ht : ℕ) :
    ∀ (k n : ℕ) (es : List PE6),
    checkOpen4Nodes pd sh ht k n es = true →
    n ≤ es.length ∧
    ∀ m < n, (es.getD m default).len = 128 ∧
      ∃ cap, (es.getD m default).k = .node pd sh ht (2 * (k + m)) cap
  | _, 0, _, _ => ⟨by simp, fun _ hm => absurd hm (by omega)⟩
  | _, _ + 1, [], h => by simp [checkOpen4Nodes] at h
  | k, n + 1, e :: es, h => by
    simp only [checkOpen4Nodes, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hlen, hnd⟩, hrest⟩ := h
    obtain ⟨ihLen, ihAt⟩ := checkOpen4Nodes_getD pd sh ht (k + 1) n es hrest
    refine ⟨by simp; omega, fun m hm => ?_⟩
    cases m with
    | zero =>
      simp only [List.getD_cons_zero]
      refine ⟨hlen, ?_⟩
      cases hk : e.k with
      | node pd' sh' h' lvl' cap =>
        simp only [hk, Bool.and_eq_true, beq_iff_eq] at hnd
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hnd
        exact ⟨cap, by simp⟩
      | q0 | seed | fs _ _ | leaf => simp [hk] at hnd
    | succ m' =>
      obtain ⟨r1, cap, r2⟩ := ihAt m' (by omega)
      exact ⟨r1, cap, by rw [show k + (m' + 1) = k + 1 + m' by omega]; exact r2⟩

private theorem checkOpen4Walk_getD (leafW nLvls pd0 per ht : ℕ) :
    ∀ (j n : ℕ) (es : List PE6),
    checkOpen4Walk leafW nLvls pd0 per ht j n es = true →
    n * (1 + nLvls) ≤ es.length ∧
    ∀ m < n,
      let base := m * (1 + nLvls)
      (es.getD base default).k = .leaf ∧ (es.getD base default).len = 8 * leafW ∧
      ∀ k < nLvls, (es.getD (base + 1 + k) default).len = 128 ∧
        ∃ cap, (es.getD (base + 1 + k) default).k =
          .node (pd0 + (j + m) / per) (ht * ((j + m) % per)) ht (2 * k) cap
  | _, 0, _, _ => ⟨by simp, fun _ hm => absurd hm (by omega)⟩
  | _, _ + 1, [], h => by simp [checkOpen4Walk] at h
  | j, n + 1, eL :: rest, h => by
    simp only [checkOpen4Walk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hleaf, hlen⟩, hnodes⟩, hrest⟩ := h
    obtain ⟨hnLen, hnAt⟩ := checkOpen4Nodes_getD _ _ _ 0 nLvls rest hnodes
    obtain ⟨ihLen, ihAt⟩ := checkOpen4Walk_getD leafW nLvls pd0 per ht (j + 1) n (rest.drop nLvls) hrest
    refine ⟨?_, fun m hm => ?_⟩
    · simp only [List.length_drop] at ihLen; simp only [List.length_cons]
      have : (n + 1) * (1 + nLvls) = n * (1 + nLvls) + 1 + nLvls := by ring
      omega
    · cases m with
      | zero =>
        dsimp only
        simp only [Nat.zero_mul, List.getD_cons_zero, Nat.zero_add]
        refine ⟨hleaf, hlen, fun k hk => ?_⟩
        obtain ⟨r1, cap, r2⟩ := hnAt k hk
        simp only [List.getD_eq_getElem?_getD, show 1 + k = k + 1 by omega, List.getElem?_cons_succ]
        rw [Nat.zero_add] at r2
        exact ⟨r1, cap, r2⟩
      | succ m' =>
        dsimp only
        obtain ⟨w1, w2, w3⟩ := ihAt m' (by omega)
        have hdropGet : ∀ r, (rest.drop nLvls).getD r default = (eL :: rest).getD (1 + nLvls + r) default := fun r => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
            show 1 + nLvls + r = (nLvls + r) + 1 by omega, List.getElem?_cons_succ]
        have hb : (m' + 1) * (1 + nLvls) = 1 + nLvls + m' * (1 + nLvls) := by ring
        rw [hb, ← hdropGet (m' * (1 + nLvls))]
        refine ⟨w1, w2, fun k hk => ?_⟩
        rw [show 1 + nLvls + m' * (1 + nLvls) + 1 + k = 1 + nLvls + (m' * (1 + nLvls) + 1 + k) by omega,
          ← hdropGet (m' * (1 + nLvls) + 1 + k), show j + (m' + 1) = j + 1 + m' by omega]
        exact w3 k hk

private theorem bodyTo4_fs_eq {P : List PE6} {lens : List ℕ} (W : ℕ → Word)
    (hP : P.map PE6.len = 7 :: lens)
    {lo hi uStart : ℕ} {bs : List (ℕ × List (ℕ × ℕ))}
    (hlo : 1 ≤ lo) (hhi : lo + (blkLens bs).length = hi) (hhiP : hi ≤ P.length)
    (hChk : checkFsWalk (P.drop lo) (blkLens bs) = true)
    (hu : uStart = 6 + lanesOf (lens.take (lo - 1))) :
    (List.range (hi - lo)).flatMap (fun k => contrib4 (readTrace6 lens W) (lo + k) (P.getD (lo + k) default)) =
      wordsBytes (segOut W false 0 (blksF fsPieceSeg uStart bs)) := by
  obtain ⟨-, hAt⟩ := checkFsWalk_getD (P.drop lo) (blkLens bs) hChk
  have hPlen : P.length = lens.length + 1 := by have := congrArg List.length hP; simpa using this
  have hElem : ∀ k (hk : k < (blkLens bs).length), lens[lo - 1 + k]'(by omega) = (blkLens bs)[k] := fun k hk => by
    have hk' := hAt k hk
    have hPe : (P.getD (lo + k) default).len = lens[lo - 1 + k]'(by omega) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have h1 : (P.map PE6.len)[lo + k]'(by simp; omega) = (7 :: lens)[lo + k]'(by simp; omega) := by simp [hP]
      have h2 : (7 :: lens)[lo + k]'(by simp; omega) = lens[lo - 1 + k]'(by omega) := by
        obtain ⟨p, rfl⟩ : ∃ p, lo = p + 1 := ⟨lo - 1, by omega⟩
        have ha : (7 :: lens)[p + 1 + k]'(by simp; omega) = (7 :: lens)[(p + k) + 1]'(by simp; omega) := by
          congr 1; omega
        have hb : lens[p + 1 - 1 + k]'(by omega) = lens[p + k]'(by omega) := rfl
        rw [ha, hb]; rfl
      rw [List.getElem_map, h2] at h1
      exact h1
    have hdg : (P.drop lo).getD k default = P.getD (lo + k) default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [← hPe, ← hdg]
    exact hk'.1
  rw [segOut_blksF W (shift_fsPieceSeg W), show hi - lo = (blkLens bs).length by omega]
  suffices ∀ m (hm : m ≤ (blkLens bs).length),
      (List.range m).flatMap (fun k => contrib4 (readTrace6 lens W) (lo + k) (P.getD (lo + k) default)) =
        wordsBytes (segOut W false 0 (segsF fsPieceSeg uStart ((blkLens bs).take m))) by
    simpa [List.take_length] using this (blkLens bs).length (le_refl _)
  intro m
  induction m with
  | zero => intro _; simp [segsF, segOut, wordsBytes]
  | succ m ih =>
    intro hm
    have hm' : m < (blkLens bs).length := by omega
    have htake : (blkLens bs).take (m + 1) = (blkLens bs).take m ++ [(blkLens bs)[m]] :=
      List.take_succ_eq_append_getElem hm'
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega), htake,
      segOut_segsF_append, wordsBytes_append]
    congr 1
    simp only [segsF, segOut, List.append_nil]
    have hku : uStart + lanesOf ((blkLens bs).take m) = 6 + lanesOf (lens.take (lo - 1 + m)) := by
      have htEq : lens.take (lo - 1 + m) = lens.take (lo - 1) ++ (blkLens bs).take m := by
        refine List.ext_getElem (by simp; omega) fun t ht1 ht2 => ?_
        simp only [List.length_take, Nat.min_eq_left (show lo - 1 + m ≤ lens.length by omega)] at ht1
        by_cases htl : t < lo - 1
        · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
        · rw [List.getElem_take, List.getElem_append_right (by simp; omega), List.getElem_take]
          simp only [List.length_take, Nat.min_eq_left (show lo - 1 ≤ lens.length by omega)]
          have hidx := hElem (t - (lo - 1)) (by omega)
          simpa [show lo - 1 + (t - (lo - 1)) = t by omega] using hidx
      rw [htEq, lanesOf_append, hu, Nat.add_assoc]
    rw [hku]
    have hk' := hAt m hm'
    have hdg : (P.drop lo).getD m default = P.getD (lo + m) default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hdg] at hk'
    obtain ⟨hlenM, h8M, h32M, a, b, hfsM⟩ := hk'
    have htr : (readTrace6 lens W).getD (lo + m) dflt =
        entAt W (6 + lanesOf (lens.take (lo - 1 + m))) ((blkLens bs)[m]) := by
      rw [show lo + m = (lo - 1 + m) + 1 by omega, getD_readTrace6 lens W (lo - 1 + m) (by omega) dflt, hElem m hm']
    cases hpe : P.getD (lo + m) default with
    | mk pk plen =>
      rw [hpe] at hfsM; dsimp only at hfsM; subst hfsM
      simp only [contrib4, qOf, htr, entAt, Lvm.Replay.bl, bArr, fsPieceSeg, segOut, Nat.zero_add, List.toList_toArray]
      rw [show (32 : ℕ) = 8 * 4 from rfl, Lvm.X.wordsBytes_drop, wsAt_drop]
      have hlen8 : (blkLens bs)[m] / 8 - 4 = ((blkLens bs)[m] - 32) / 8 := by omega
      rw [hlen8, Nat.add_assoc]; rfl

private theorem bodyTo4_open4_eq {P : List PE6} {lens : List ℕ} (W : ℕ → Word)
    (hP : P.map PE6.len = 7 :: lens)
    {i0 uOpen leafW nLvls pd0 a0Pd0 per ht nOpen : ℕ}
    (hi0 : 1 ≤ i0)
    (hChk : checkOpen4 P lens i0 uOpen leafW nLvls pd0 a0Pd0 per ht nOpen = true) :
    (List.range (nOpen * (1 + nLvls))).flatMap
      (fun m => contrib4 (readTrace6 lens W) (i0 + m) (P.getD (i0 + m) default)) =
      wordsBytes (open4Words W uOpen leafW nLvls a0Pd0 per ht nOpen) := by
  simp only [checkOpen4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnOpenPos, hper⟩, hper32⟩, hhtEv⟩, h128⟩, h2k⟩, hu32⟩, ha32⟩, hpd1⟩, hpdLen⟩, hlenP⟩,
    huOpen⟩, hPds⟩, hOpens⟩ := hChk
  have hPlen : P.length = lens.length + 1 := by have := congrArg List.length hP; simpa using this
  have hLensAt : ∀ idx k (h1 : 1 ≤ idx) (h2 : idx < P.length) (hk : k = idx - 1),
      lens[k]'(by omega) = (P.getD idx default).len := fun idx k h1 h2 hk => by
    subst hk
    rw [List.getD_eq_getElem _ _ h2]
    have hm : (P.map PE6.len)[idx]'(by simp; omega) = (7 :: lens)[idx]'(by simp; omega) := by simp [hP]
    have h2' : (7 :: lens)[idx]'(by simp; omega) = lens[idx - 1]'(by omega) := by
      cases idx with | zero => omega | succ p => rfl
    rw [List.getElem_map, h2'] at hm
    exact hm.symm
  obtain ⟨-, hOpenAt⟩ := checkOpen4Walk_getD leafW nLvls pd0 per ht 0 nOpen (P.drop i0) hOpens
  have hPdAt := checkPdsWalk_getD hP pd0 (6 + lanesOf (lens.take (pd0 - 1))) a0Pd0 ((nOpen + per - 1) / per)
    hpd1 hpdLen rfl hPds
  have hdg : ∀ r, (P.drop i0).getD r default = P.getD (i0 + r) default := fun r => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  set stride := 1 + leafW + 4 + 21 * nLvls
  have hOffJ : ∀ j ≤ nOpen, 6 + lanesOf (lens.take (i0 - 1 + j * (1 + nLvls))) = uOpen + j * stride := by
    intro j
    induction j with
    | zero => intro _; simp [huOpen]
    | succ j ih =>
      intro hj
      have hjlt : j < nOpen := by omega
      obtain ⟨hLf, hLfLen, hNds⟩ := hOpenAt j hjlt
      rw [hdg] at hLf hLfLen
      have hStep : lanesOf (lens.take (i0 - 1 + (j + 1) * (1 + nLvls))) =
          lanesOf (lens.take (i0 - 1 + j * (1 + nLvls))) + stride := by
        have hmul : (j + 1) * (1 + nLvls) = j * (1 + nLvls) + (1 + nLvls) := by ring
        have hlen1' : (j + 1) * (1 + nLvls) ≤ nOpen * (1 + nLvls) := Nat.mul_le_mul_right _ hj
        have hlen1 : i0 - 1 + (j + 1) * (1 + nLvls) ≤ lens.length := by omega
        have hdrop : (lens.drop (i0 - 1 + j * (1 + nLvls))).take (1 + nLvls) =
            8 * leafW :: List.replicate nLvls 128 := by
          refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_cons, List.length_replicate]; omega) fun r hr1 hr2 => ?_
          rw [List.getElem_take, List.getElem_drop]
          cases r with
          | zero =>
            rw [List.getElem_cons_zero]
            have := hLensAt (i0 + j * (1 + nLvls)) (i0 - 1 + j * (1 + nLvls) + 0) (by omega) (by omega) (by omega)
            exact this.trans hLfLen
          | succ k =>
            have hk : k < nLvls := by simp at hr2; omega
            rw [List.getElem_cons_succ, List.getElem_replicate]
            obtain ⟨hNlen, -⟩ := hNds k hk
            rw [hdg] at hNlen
            have := hLensAt (i0 + j * (1 + nLvls) + 1 + k) (i0 - 1 + j * (1 + nLvls) + (k + 1)) (by omega) (by omega) (by omega)
            rw [this, show i0 + j * (1 + nLvls) + 1 + k = i0 + (j * (1 + nLvls) + 1 + k) by omega, hNlen]
        have hsplit : lens.take (i0 - 1 + (j + 1) * (1 + nLvls)) =
            lens.take (i0 - 1 + j * (1 + nLvls)) ++ (lens.drop (i0 - 1 + j * (1 + nLvls))).take (1 + nLvls) := by
          rw [show i0 - 1 + (j + 1) * (1 + nLvls) = (i0 - 1 + j * (1 + nLvls)) + (1 + nLvls) by ring, List.take_add]
        rw [hsplit, lanesOf_append, hdrop]
        simp only [lanesOf, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate,
          smul_eq_mul, Nat.mul_div_cancel_left leafW (by decide : 0 < 8)]
        show _ = _ + (1 + leafW + 4 + 21 * nLvls); ring
      rw [hStep, ← Nat.add_assoc, ih (by omega)]; ring
  have hFlatSplit : ∀ n,
      (List.range (n * (1 + nLvls))).flatMap (fun m => contrib4 (readTrace6 lens W) (i0 + m) (P.getD (i0 + m) default)) =
      (List.range n).flatMap fun j =>
        (List.range (1 + nLvls)).flatMap fun r =>
          contrib4 (readTrace6 lens W) (i0 + j * (1 + nLvls) + r) (P.getD (i0 + j * (1 + nLvls) + r) default) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * (1 + nLvls) = n * (1 + nLvls) + (1 + nLvls) by ring,
        List.range_add, List.flatMap_append, List.flatMap_map, ih,
        List.range_succ, List.flatMap_append, List.flatMap_singleton]
      congr 1; refine List.flatMap_congr fun r _ => by simp only [Function.comp_def, Nat.add_assoc]
  rw [hFlatSplit nOpen, open4Words, wordsBytes_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  have hjlt : j < nOpen := List.mem_range.mp hj
  obtain ⟨hLf, hLfLen, hNds⟩ := hOpenAt j hjlt
  rw [hdg] at hLf hLfLen
  have hRangeSplit : List.range (1 + nLvls) = 0 :: (List.range nLvls).map (· + 1) := by
    rw [show 1 + nLvls = nLvls + 1 by omega, List.range_succ_eq_map]
  rw [hRangeSplit, List.flatMap_cons, List.flatMap_map, open4OneWords, wordsBytes_append, wordsBytes_flatMap]
  have hbaseLt : i0 + j * (1 + nLvls) + (1 + nLvls) ≤ P.length := by
    have : (j + 1) * (1 + nLvls) ≤ nOpen * (1 + nLvls) := Nat.mul_le_mul_right _ (by omega)
    have hmul : (j + 1) * (1 + nLvls) = j * (1 + nLvls) + (1 + nLvls) := by ring
    omega
  have hLeaf : contrib4 (readTrace6 lens W) (i0 + j * (1 + nLvls) + 0) (P.getD (i0 + j * (1 + nLvls) + 0) default) =
      wordsBytes (wsAt W (uOpen + j * stride + 1) leafW) := by
    rw [Nat.add_zero]
    cases hpe : P.getD (i0 + j * (1 + nLvls)) default with
    | mk pk plen =>
      rw [hpe] at hLf; dsimp only at hLf; subst hLf
      simp only [contrib4, qOf]
      have hlenJ : lens[i0 - 1 + j * (1 + nLvls)]'(by omega) = 8 * leafW :=
        (hLensAt (i0 + j * (1 + nLvls)) (i0 - 1 + j * (1 + nLvls)) (by omega) (by omega) (by omega)).trans hLfLen
      rw [show i0 + j * (1 + nLvls) = (i0 - 1 + j * (1 + nLvls)) + 1 by omega,
        getD_readTrace6 lens W _ (by omega) dflt, hOffJ j (by omega), hlenJ]
      simp [entAt, Lvm.Replay.bl, bArr, Nat.mul_div_cancel_left leafW (by decide : 0 < 8)]
  rw [hLeaf]
  congr 1
  refine List.flatMap_congr fun k hk => ?_
  have hklt : k < nLvls := List.mem_range.mp hk
  obtain ⟨hNlen, cap, hNk⟩ := hNds k hklt
  rw [hdg] at hNlen hNk; rw [Nat.zero_add] at hNk
  have hOffNode : 6 + lanesOf (lens.take (i0 - 1 + j * (1 + nLvls) + 1 + k)) =
      uOpen + j * stride + 1 + leafW + 4 + 21 * k := by
    have hsplit : lens.take (i0 - 1 + j * (1 + nLvls) + 1 + k) =
        lens.take (i0 - 1 + j * (1 + nLvls)) ++
        (lens.drop (i0 - 1 + j * (1 + nLvls))).take (1 + k) := by
      rw [show i0 - 1 + j * (1 + nLvls) + 1 + k = (i0 - 1 + j * (1 + nLvls)) + (1 + k) by omega, List.take_add]
    have hdrop : (lens.drop (i0 - 1 + j * (1 + nLvls))).take (1 + k) = 8 * leafW :: List.replicate k 128 := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
      rw [List.getElem_take, List.getElem_drop]
      cases r with
      | zero =>
        rw [List.getElem_cons_zero]
        exact (hLensAt (i0 + j * (1 + nLvls)) (i0 - 1 + j * (1 + nLvls) + 0) (by omega) (by omega) (by omega)).trans hLfLen
      | succ m =>
        have hm : m < k := by simp at hr2; omega
        rw [List.getElem_cons_succ, List.getElem_replicate]
        obtain ⟨hMlen, -⟩ := hNds m (by omega)
        rw [hdg] at hMlen
        have h := hLensAt (i0 + j * (1 + nLvls) + 1 + m) (i0 - 1 + j * (1 + nLvls) + (m + 1)) (by omega) (by omega) (by omega)
        rw [h, show i0 + j * (1 + nLvls) + 1 + m = i0 + (j * (1 + nLvls) + 1 + m) by omega, hMlen]
    rw [hsplit, lanesOf_append, hdrop, ← Nat.add_assoc, hOffJ j (by omega),
      lanesOf, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate, smul_eq_mul,
      Nat.mul_div_cancel_left leafW (by decide : 0 < 8)]
    omega
  have hqBound : j / per < (nOpen + per - 1) / per := by
    have hmul : (j / per + 1) * per = j / per * per + per := by ring
    have hdm : j / per * per ≤ j := Nat.div_mul_le_self j per
    exact (Nat.lt_div_iff_mul_lt hper).mpr (by omega)
  have hpdOff := hPdAt (j / per) hqBound
  have haPd : aOf (readTrace6 lens W) (pd0 + j / per) = digW (wsAt W (a0Pd0 + 9 * (j / per)) 4) := by
    have hpdIdx : pd0 + j / per = (pd0 + j / per - 1) + 1 := by omega
    unfold aOf
    rw [hpdIdx, getD_readTrace6 lens W _ (by omega) dflt]
    have hLenPd := hLensAt (pd0 + j / per) (pd0 + j / per - 1) (by omega) (by omega) rfl
    rw [entAt, hLenPd, hpdOff]
  show contrib4 (readTrace6 lens W) (i0 + j * (1 + nLvls) + (k + 1)) (P.getD (i0 + j * (1 + nLvls) + (k + 1)) default) = _
  rw [show i0 + j * (1 + nLvls) + (k + 1) = i0 + (j * (1 + nLvls) + 1 + k) by omega]
  cases hpe : P.getD (i0 + (j * (1 + nLvls) + 1 + k)) default with
  | mk pk plen =>
    rw [hpe] at hNk hNlen; dsimp only at hNk hNlen; subst hNk; subst hNlen
    simp only [contrib4, qOf, Lvm6.Q.posOf, haPd]
    have hqNode : (readTrace6 lens W).getD (i0 + (j * (1 + nLvls) + 1 + k)) dflt =
        entAt W (uOpen + j * stride + 1 + leafW + 4 + 21 * k) 128 := by
      rw [show i0 + (j * (1 + nLvls) + 1 + k) = (i0 - 1 + j * (1 + nLvls) + 1 + k) + 1 by omega,
        getD_readTrace6 lens W _ (by omega) dflt, hOffNode]
      have hl := hLensAt (i0 + (j * (1 + nLvls) + 1 + k)) (i0 - 1 + j * (1 + nLvls) + 1 + k) (by omega) (by omega) (by omega)
      rw [hpe] at hl
      rw [hl]
    rw [hqNode, entAt, ← wordsBytes_sib4Words W _ _]
    congr 1
    have hrem : j % per ≤ per - 1 := by have := Nat.mod_lt j hper; omega
    have hev : (ht * (j % per) + 2 * k) % 2 = 0 := by
      have hht2 : ht % 2 = 0 := by simpa using hhtEv
      rw [Nat.add_mod, Nat.mul_mod, hht2]; simp
    have hslot := posOf_slot_eq W (a0Pd0 + 9 * (j / per)) (ht * (j % per)) ht (2 * k)
      hev (by have := Nat.mul_le_mul_left ht hrem; omega) (by omega)
    rw [hslot]

/-! ## Complete 4-ary child XIR emitter (`child4OutIR`) -/

/-- Dedicated register for emitting the 1-word proof byte length (`r4Len = 64`). -/
def r4Len : ℕ := 64

/-- **Complete 4-ary `VInner4` child emitter**: proof length, 5 proof stretches, full trace, and 597-word signature. -/
def child4OutIR (sp : Plan4OutSpec) (tB sB : ℕ) : XIR :=
  .seq (.blk [.const r4Len (toWord (8 * sp.proofWords))])
  (.seq (.out r4Len)
  (.seq (runSegIR tB sp.preSeg)
  (.seq (open4OutIR tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0)
  (.seq (runSegIR tB sp.midSeg)
  (.seq (open4OutIR tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1)
  (.seq (runSegIR tB sp.postSeg)
  (.seq (runSegIR tB sp.trSeg)
        (outCpIR sB 597))))))))

/-- Unpacked propositional facts from `plan4OutOk P sp = true`. -/
structure Plan4OutFacts (P : List PE6) (sp : Plan4OutSpec) : Prop where
  hP2 : 2 ≤ P.length
  hP0 : P.getD 0 default = ⟨.q0, 7⟩
  hPlens : P.map PE6.len = 7 :: blkLens sp.trBlks
  hLens8 : ∀ l ∈ blkLens sp.trBlks, l % 8 = 0 ∧ l < 2 ^ 32
  hTot : 6 + lanesOf (blkLens sp.trBlks) = sp.totalWords
  hIO0 : sp.iOpen0 = 1 + (blkLens sp.preBlks).length
  hMidLt : sp.iMid < P.length
  hMidLe : sp.iMid ≤ sp.iOpen1
  hIO1 : sp.iOpen1 = sp.iMid + (blkLens sp.midBlks).length
  hPostLt : sp.iPost < P.length
  hPostLen : sp.iPost + (blkLens sp.postBlks).length = P.length
  hUMid : 6 + lanesOf ((blkLens sp.trBlks).take (sp.iMid - 1)) = sp.uMid
  hUPost : 6 + lanesOf ((blkLens sp.trBlks).take (sp.iPost - 1)) = sp.uPost
  hMidSpan : sp.uMid + lanesOf (blkLens sp.midBlks) ≤ sp.totalWords
  hPostSpan : sp.uPost + lanesOf (blkLens sp.postBlks) ≤ sp.totalWords
  hFsPre : checkFsWalk (P.drop 1) (blkLens sp.preBlks) = true
  hOp0 : checkOpen4 P (blkLens sp.trBlks) sp.iOpen0 sp.uOpen0 sp.leafW0 sp.nLvls0 sp.pd0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0 = true
  hFsMid : checkFsWalk (P.drop sp.iMid) (blkLens sp.midBlks) = true
  hOp1 : checkOpen4 P (blkLens sp.trBlks) sp.iOpen1 sp.uOpen1 sp.leafW1 sp.nLvls1 sp.pd1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1 = true
  hFsPost : checkFsWalk (P.drop sp.iPost) (blkLens sp.postBlks) = true
  hPW : segLen false sp.preSeg + sp.nOpen0 * (sp.leafW0 + 12 * sp.nLvls0) +
        segLen false sp.midSeg + sp.nOpen1 * (sp.leafW1 + 12 * sp.nLvls1) +
        segLen false sp.postSeg = sp.proofWords
  hXPre : okX sp.preSeg = true
  hDPre : depthSeg sp.preSeg ≤ 9
  hXMid : okX sp.midSeg = true
  hDMid : depthSeg sp.midSeg ≤ 9
  hXPost : okX sp.postSeg = true
  hDPost : depthSeg sp.postSeg ≤ 9
  hXTr : okX sp.trSeg = true
  hDTr : depthSeg sp.trSeg ≤ 9

theorem plan4OutFacts_of_ok {P : List PE6} {sp : Plan4OutSpec} (h : plan4OutOk P sp = true) :
    Plan4OutFacts P sp := by
  simp only [plan4OutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25, h26, h27, h28, h29⟩

theorem wf_child4OutIR {P : List PE6} {sp : Plan4OutSpec} (hok : plan4OutOk P sp = true) (tB sB : ℕ) :
    WF (child4OutIR sp tB sB) := by
  have F := plan4OutFacts_of_ok hok
  exact ⟨by simp +decide [WF, Prim.dst, r4Len, regs, cTmp], trivial,
    wf_runSegIR _ _ F.hDPre, wf_open4OutIR .., wf_runSegIR _ _ F.hDMid, wf_open4OutIR ..,
    wf_runSegIR _ _ F.hDPost, wf_runSegIR _ _ F.hDTr, wf_outCpIR ..⟩

theorem noLoopT_child4OutIR (sp : Plan4OutSpec) (tB sB : ℕ) : NoLoopT (child4OutIR sp tB sB) :=
  ⟨trivial, trivial, noLoopT_runSegIR .., noLoopT_open4OutIR .., noLoopT_runSegIR ..,
   noLoopT_open4OutIR .., noLoopT_runSegIR .., noLoopT_runSegIR .., noLoopT_outCpIR ..⟩

/-- **Main semantics of `child4OutIR`**: emits `signedWords ⟨reassemble4 P tr, tr, sigOf (rd s.M) sB⟩`
where `tr = readTrace6 (blkLens sp.trBlks) (fun u => rd s.M (tB + u))` and preserves heap! -/
theorem child4OutIR_sem (I : Array Word) {P : List PE6} {sp : Plan4OutSpec}
    (hok : plan4OutOk P sp = true) (s : St) (hM : Inv s.M) {tB sB : ℕ}
    (htr : regs ≤ tB) (htw : tB + sp.totalWords < 2 ^ 40)
    (hsr : regs ≤ sB) (hsw : sB + 597 < 2 ^ 64) :
    let W := fun u => rd s.M (tB + u)
    let tr := readTrace6 (blkLens sp.trBlks) W
    (semXIR I (child4OutIR sp tB sB) s).o.toList =
      s.o.toList ++ signedWords ⟨reassemble4 P tr, tr, sigOf (rd s.M) sB⟩ ∧
    (∀ x, regs ≤ x → rd (semXIR I (child4OutIR sp tB sB) s).M x = rd s.M x) ∧
    Inv (semXIR I (child4OutIR sp tB sB) s).M := by
  have F := plan4OutFacts_of_ok hok
  set lens := blkLens sp.trBlks
  set W : ℕ → Word := fun u => rd s.M (tB + u)
  set tr := readTrace6 lens W
  have hTrEq : logWords tr = segOut W false 0 sp.trSeg := by
    rw [logWords_readTrace6 W lens (fun l hl => (F.hLens8 l hl).1)]
    simp only [Plan4OutSpec.trSeg, trSeg6, segOut, segOut_blksF W (shift_entSeg W), trSegs6_eq, lens]
  have hBodyEq : bodyTo4 tr P P.length = wordsBytes (sp.proofWordsOf W) := by
    unfold bodyTo4 Plan4OutSpec.proofWordsOf
    have hPsplit : P.length = 1 + (sp.iOpen0 - 1) + sp.nOpen0 * (1 + sp.nLvls0) +
        (sp.iOpen1 - sp.iMid) + sp.nOpen1 * (1 + sp.nLvls1) + (P.length - sp.iPost) := by
      have h1 := F.hIO0; have h2 := F.hMidLe; have h3 := F.hIO1; have h4 := F.hPostLen
      simp only [Plan4OutSpec.iMid, Plan4OutSpec.iPost] at *; omega
    rw [hPsplit, bodyTo4_split, bodyTo4_split, bodyTo4_split, bodyTo4_split, bodyTo4_split]
    have h0 : (List.range 1).flatMap (fun i => contrib4 tr i (P.getD i default)) = [] := by
      rw [List.range_one, List.flatMap_singleton, F.hP0]; rfl
    have h1 := bodyTo4_fs_eq W F.hPlens (lo := 1) (hi := sp.iOpen0) (uStart := 6)
      (by omega) F.hIO0.symm (by have := F.hMidLt; simp only [Plan4OutSpec.iMid] at this; omega)
      F.hFsPre (by simp [lanesOf])
    have h2 := bodyTo4_open4_eq W F.hPlens (by have := F.hIO0; omega) F.hOp0
    have h3 := bodyTo4_fs_eq W F.hPlens (lo := sp.iMid) (hi := sp.iOpen1) (uStart := sp.uMid)
      (by have := F.hIO0; simp only [Plan4OutSpec.iMid]; omega) F.hIO1.symm
      (by have := F.hPostLt; simp only [Plan4OutSpec.iPost] at this; omega) F.hFsMid F.hUMid.symm
    have h4 := bodyTo4_open4_eq W F.hPlens (by have := F.hIO0; have := F.hMidLe; simp only [Plan4OutSpec.iMid] at *; omega) F.hOp1
    have h5 := bodyTo4_fs_eq W F.hPlens (lo := sp.iPost) (hi := P.length) (uStart := sp.uPost)
      (by have := F.hIO0; have := F.hMidLe; simp only [Plan4OutSpec.iMid, Plan4OutSpec.iPost] at *; omega)
      F.hPostLen (le_refl _) F.hFsPost F.hUPost.symm
    have e1 : 1 + (sp.iOpen0 - 1) = sp.iOpen0 := by have := F.hIO0; omega
    have e2 : sp.iOpen0 + sp.nOpen0 * (1 + sp.nLvls0) = sp.iMid := rfl
    have e3 : sp.iMid + (sp.iOpen1 - sp.iMid) = sp.iOpen1 := by have := F.hMidLe; omega
    have e4 : sp.iOpen1 + sp.nOpen1 * (1 + sp.nLvls1) = sp.iPost := rfl
    rw [h0, List.nil_append, h1, e1, h2, e2, h3, e3, h4, e4, h5]
    simp only [Plan4OutSpec.preSeg, Plan4OutSpec.midSeg, Plan4OutSpec.postSeg, wordsBytes_append, List.append_assoc]
  have hPWlen : (sp.proofWordsOf W).length = sp.proofWords := by
    simp only [Plan4OutSpec.proofWordsOf, List.length_append, segOut_length, length_open4Words, F.hPW]
  have hSignedEq : signedWords ⟨reassemble4 P tr, tr, sigOf (rd s.M) sB⟩ =
      toWord (8 * sp.proofWords) :: sp.proofWordsOf W ++ segOut W false 0 sp.trSeg ++ wsAt (rd s.M) sB 597 := by
    simp only [signedWords, bytesWords, reassemble4, hBodyEq, packBytes_wordsBytes, wordsBytes_length,
      hPWlen, hTrEq, sigWords_sigOf, List.cons_append, List.append_assoc]
  have hs := hM.1; simp only [regs] at hs htr hsr
  have hPreSpan : 6 + lanesOf (blkLens sp.preBlks) ≤ sp.totalWords := by
    have hTot : 6 + lanesOf lens = sp.totalWords := F.hTot
    have hle : lanesOf (blkLens sp.preBlks) ≤ lanesOf lens := by
      simp only [lens, Plan4OutSpec.trBlks, blkLens, List.flatMap_append, lanesOf_append]; omega
    omega
  have hMidSpan := F.hMidSpan
  have hPostSpan := F.hPostSpan
  have hOp0 := F.hOp0; have hOp1 := F.hOp1
  simp only [checkOpen4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOp0 hOp1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hper0⟩, hper32_0⟩, _⟩, hht0⟩, _⟩, hu0⟩, ha0⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hOp0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hper1⟩, hper32_1⟩, _⟩, hht1⟩, _⟩, hu1⟩, ha1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hOp1
  dsimp only
  simp only [child4OutIR, semXIR_seq]
  have w1 : WF (.blk [.const r4Len (toWord (8 * sp.proofWords))]) := by simp +decide [WF, Prim.dst, r4Len]
  have i1 := inv_sem I w1 hM
  have k1 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const r4Len (toWord (8 * sp.proofWords))]) s).M x = rd s.M x :=
    fun x hx => by simp only [regs] at hx; simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (by simp only [r4Len]; omega)
  have v1 : rd (semXIR I (.blk [.const r4Len (toWord (8 * sp.proofWords))]) s).M r4Len = toWord (8 * sp.proofWords) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_self (by simp only [r4Len]; omega)
  have o1 : (semXIR I (.blk [.const r4Len (toWord (8 * sp.proofWords))]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const r4Len (toWord (8 * sp.proofWords))]) s = s1 at i1 k1 v1 o1
  have e2 : semXIR I (.out r4Len) s1 = ⟨s1.M, s1.o.push (toWord (8 * sp.proofWords))⟩ := by simp only [semXIR, v1]
  rw [e2]
  have hWeq : ∀ M', (∀ x, regs ≤ x → rd M' x = rd s.M x) → (fun u => rd M' (tB + u)) = W := fun M' hM' =>
    funext fun u => hM' (tB + u) (by simp only [regs]; omega)
  obtain ⟨o3, k3, i3⟩ := runSegIR_sem I ⟨s1.M, s1.o.push (toWord (8 * sp.proofWords))⟩ i1 (span := sp.totalWords)
    F.hXPre F.hDPre (by simp only [regs]; omega) htw fun W₁ W₂ hEq =>
      segOut_blksF_congr fsPieceSeg W₁ W₂ (segOut_fsPieceSeg_congr W₁ W₂) (shift_fsPieceSeg W₁) (shift_fsPieceSeg W₂)
        6 sp.preBlks fun v hv1 hv2 => hEq v (by omega)
  dsimp only at o3 k3 i3
  rw [hWeq s1.M k1] at o3
  generalize semXIR I (runSegIR tB sp.preSeg) ⟨s1.M, s1.o.push (toWord (8 * sp.proofWords))⟩ = s3 at o3 k3 i3
  have kh3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => (k3 x hx).trans (k1 x hx)
  obtain ⟨o4, k4, i4⟩ := open4OutIR_sem I s3 i3
    (tB := tB) (uOpen := sp.uOpen0) (leafW := sp.leafW0) (nLvls := sp.nLvls0)
    (a0Pd0 := sp.a0Pd0) (per := sp.per0) (ht := sp.ht0) (nOpen := sp.nOpen0)
    (by simp only [regs]; omega) hper0 (by omega) hht0 (by omega) (by omega)
  rw [hWeq s3.M kh3] at o4
  generalize semXIR I (open4OutIR tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0) s3 = s4 at o4 k4 i4
  have kh4 : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx => (k4 x hx).trans (kh3 x hx)
  obtain ⟨o5, k5, i5⟩ := runSegIR_sem I s4 i4 (span := sp.totalWords)
    F.hXMid F.hDMid (by simp only [regs]; omega) htw fun W₁ W₂ hEq =>
      segOut_blksF_congr fsPieceSeg W₁ W₂ (segOut_fsPieceSeg_congr W₁ W₂) (shift_fsPieceSeg W₁) (shift_fsPieceSeg W₂)
        sp.uMid sp.midBlks fun v hv1 hv2 => hEq v (by omega)
  rw [hWeq s4.M kh4] at o5
  generalize semXIR I (runSegIR tB sp.midSeg) s4 = s5 at o5 k5 i5
  have kh5 : ∀ x, regs ≤ x → rd s5.M x = rd s.M x := fun x hx => (k5 x hx).trans (kh4 x hx)
  obtain ⟨o6, k6, i6⟩ := open4OutIR_sem I s5 i5
    (tB := tB) (uOpen := sp.uOpen1) (leafW := sp.leafW1) (nLvls := sp.nLvls1)
    (a0Pd0 := sp.a0Pd1) (per := sp.per1) (ht := sp.ht1) (nOpen := sp.nOpen1)
    (by simp only [regs]; omega) hper1 (by omega) hht1 (by omega) (by omega)
  rw [hWeq s5.M kh5] at o6
  generalize semXIR I (open4OutIR tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1) s5 = s6 at o6 k6 i6
  have kh6 : ∀ x, regs ≤ x → rd s6.M x = rd s.M x := fun x hx => (k6 x hx).trans (kh5 x hx)
  obtain ⟨o7, k7, i7⟩ := runSegIR_sem I s6 i6 (span := sp.totalWords)
    F.hXPost F.hDPost (by simp only [regs]; omega) htw fun W₁ W₂ hEq =>
      segOut_blksF_congr fsPieceSeg W₁ W₂ (segOut_fsPieceSeg_congr W₁ W₂) (shift_fsPieceSeg W₁) (shift_fsPieceSeg W₂)
        sp.uPost sp.postBlks fun v hv1 hv2 => hEq v (by omega)
  rw [hWeq s6.M kh6] at o7
  generalize semXIR I (runSegIR tB sp.postSeg) s6 = s7 at o7 k7 i7
  have kh7 : ∀ x, regs ≤ x → rd s7.M x = rd s.M x := fun x hx => (k7 x hx).trans (kh6 x hx)
  obtain ⟨o8, k8, i8⟩ := runSegIR_sem I s7 i7 (span := sp.totalWords)
    F.hXTr F.hDTr (by simp only [regs]; omega) htw fun W₁ W₂ hEq => by
      simp only [Plan4OutSpec.trSeg, segOut, Nat.zero_add]
      have hTot := F.hTot
      have h1 : W₁ 1 = W₂ 1 := hEq 1 (by omega)
      have h2 : (List.range 4).map (fun j => W₁ (2 + j)) = (List.range 4).map (fun j => W₂ (2 + j)) :=
        List.map_congr_left fun j hj => hEq (2 + j) (by have := List.mem_range.mp hj; omega)
      have h3 := segOut_blksF_congr entSeg W₁ W₂ (segOut_entSeg_congr W₁ W₂) (shift_entSeg W₁) (shift_entSeg W₂)
        6 sp.trBlks fun v hv1 hv2 => hEq v (by omega)
      rw [h1, h2, h3]
  rw [hWeq s7.M kh7] at o8
  generalize semXIR I (runSegIR tB sp.trSeg) s7 = s8 at o8 k8 i8
  have kh8 : ∀ x, regs ≤ x → rd s8.M x = rd s.M x := fun x hx => (k8 x hx).trans (kh7 x hx)
  obtain ⟨o9, k9, i9⟩ := outCpIR_sem I s8 i8 (by simp only [regs]; omega) hsw
  have hsig : wsAt (rd s8.M) sB 597 = wsAt (rd s.M) sB 597 := by
    simp only [wsAt]; exact List.map_congr_left fun j _ => kh8 _ (by simp only [regs]; omega)
  refine ⟨?_, fun x hx => (k9 x hx).trans (kh8 x hx), i9⟩
  rw [o9, hsig, o8, o7, o6, o5, o4, o3, Array.toList_push, o1, hSignedEq]
  simp only [Plan4OutSpec.proofWordsOf, List.append_assoc, List.cons_append, List.nil_append]

theorem sizeIR_child4OutIR_le (sp : Plan4OutSpec) (tB sB : ℕ) :
    sizeIR (child4OutIR sp tB sB) ≤
      660 + segSize sp.preSeg + segSize sp.midSeg + segSize sp.postSeg + segSize sp.trSeg := by
  have h0 := sizeIR_open4OutIR_le tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0
  have h1 := sizeIR_open4OutIR_le tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1
  simp only [child4OutIR, sizeIR, sizeIR_runSegIR, sizeIR_outCpIR, blkSteps,
    List.length_cons, List.length_nil]
  have h1 : (if 0 + 1 = 0 then 1 else 2 * (0 + 1) - 1) = 1 := rfl
  rw [h1]
  omega

theorem outs_child4OutIR_le {P : List PE6} {sp : Plan4OutSpec} (hok : plan4OutOk P sp = true) (tB sB t : ℕ) :
    outs (child4OutIR sp tB sB) t ≤
      598 + segOuts sp.preSeg + sp.nOpen0 * (sp.leafW0 + 16 * sp.nLvls0) +
      segOuts sp.midSeg + sp.nOpen1 * (sp.leafW1 + 16 * sp.nLvls1) +
      segOuts sp.postSeg + segOuts sp.trSeg := by
  have F := plan4OutFacts_of_ok hok
  have hOp0 := F.hOp0; have hOp1 := F.hOp1
  simp only [checkOpen4, Bool.and_eq_true, decide_eq_true_eq] at hOp0 hOp1
  have hU0 := hOp0.1.1.1.1.1.1.1.2; have hU1 := hOp1.1.1.1.1.1.1.1.2
  have hP0 := hOp0.1.1.1.1.1.1.1.1.1.1.1.1.1; have hP1 := hOp1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hL0 : sp.leafW0 < 2 ^ 64 := by
    have : 1 + sp.leafW0 + 4 + 21 * sp.nLvls0 ≤ sp.nOpen0 * (1 + sp.leafW0 + 4 + 21 * sp.nLvls0) :=
      Nat.le_mul_of_pos_left _ hP0
    omega
  have hK0 : sp.nLvls0 < 2 ^ 64 := by
    have : 1 + sp.leafW0 + 4 + 21 * sp.nLvls0 ≤ sp.nOpen0 * (1 + sp.leafW0 + 4 + 21 * sp.nLvls0) :=
      Nat.le_mul_of_pos_left _ hP0
    omega
  have hO0 : sp.nOpen0 < 2 ^ 64 := by
    have : sp.nOpen0 ≤ sp.nOpen0 * (1 + sp.leafW0 + 4 + 21 * sp.nLvls0) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hL1 : sp.leafW1 < 2 ^ 64 := by
    have : 1 + sp.leafW1 + 4 + 21 * sp.nLvls1 ≤ sp.nOpen1 * (1 + sp.leafW1 + 4 + 21 * sp.nLvls1) :=
      Nat.le_mul_of_pos_left _ hP1
    omega
  have hK1 : sp.nLvls1 < 2 ^ 64 := by
    have : 1 + sp.leafW1 + 4 + 21 * sp.nLvls1 ≤ sp.nOpen1 * (1 + sp.leafW1 + 4 + 21 * sp.nLvls1) :=
      Nat.le_mul_of_pos_left _ hP1
    omega
  have hO1 : sp.nOpen1 < 2 ^ 64 := by
    have : sp.nOpen1 ≤ sp.nOpen1 * (1 + sp.leafW1 + 4 + 21 * sp.nLvls1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have ho0 := outs_open4OutIR_le tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0 t hL0 hK0 hO0
  have ho1 := outs_open4OutIR_le tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1 t hL1 hK1 hO1
  have hr1 := outs_runSegIR_le tB sp.preSeg t
  have hr2 := outs_runSegIR_le tB sp.midSeg t
  have hr3 := outs_runSegIR_le tB sp.postSeg t
  have hr4 := outs_runSegIR_le tB sp.trSeg t
  simp only [child4OutIR, outs, outs_outCpIR sB 597 t (by norm_num)]
  omega

theorem cost_child4OutIR_le {P : List PE6} {sp : Plan4OutSpec} (hok : plan4OutOk P sp = true) (tB sB t : ℕ) :
    cost (child4OutIR sp tB sB) t ≤
      4900 + segCost sp.preSeg + sp.nOpen0 * (100 + 10 * sp.leafW0 + 300 * sp.nLvls0) +
      segCost sp.midSeg + sp.nOpen1 * (100 + 10 * sp.leafW1 + 300 * sp.nLvls1) +
      segCost sp.postSeg + segCost sp.trSeg := by
  have F := plan4OutFacts_of_ok hok
  have hOp0 := F.hOp0; have hOp1 := F.hOp1
  simp only [checkOpen4, Bool.and_eq_true, decide_eq_true_eq] at hOp0 hOp1
  have hU0 := hOp0.1.1.1.1.1.1.1.2; have hU1 := hOp1.1.1.1.1.1.1.1.2
  have hP0 := hOp0.1.1.1.1.1.1.1.1.1.1.1.1.1; have hP1 := hOp1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hL0 : sp.leafW0 < 2 ^ 64 := by
    have : 1 + sp.leafW0 + 4 + 21 * sp.nLvls0 ≤ sp.nOpen0 * (1 + sp.leafW0 + 4 + 21 * sp.nLvls0) :=
      Nat.le_mul_of_pos_left _ hP0
    omega
  have hK0 : sp.nLvls0 < 2 ^ 64 := by
    have : 1 + sp.leafW0 + 4 + 21 * sp.nLvls0 ≤ sp.nOpen0 * (1 + sp.leafW0 + 4 + 21 * sp.nLvls0) :=
      Nat.le_mul_of_pos_left _ hP0
    omega
  have hO0 : sp.nOpen0 < 2 ^ 64 := by
    have : sp.nOpen0 ≤ sp.nOpen0 * (1 + sp.leafW0 + 4 + 21 * sp.nLvls0) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hL1 : sp.leafW1 < 2 ^ 64 := by
    have : 1 + sp.leafW1 + 4 + 21 * sp.nLvls1 ≤ sp.nOpen1 * (1 + sp.leafW1 + 4 + 21 * sp.nLvls1) :=
      Nat.le_mul_of_pos_left _ hP1
    omega
  have hK1 : sp.nLvls1 < 2 ^ 64 := by
    have : 1 + sp.leafW1 + 4 + 21 * sp.nLvls1 ≤ sp.nOpen1 * (1 + sp.leafW1 + 4 + 21 * sp.nLvls1) :=
      Nat.le_mul_of_pos_left _ hP1
    omega
  have hO1 : sp.nOpen1 < 2 ^ 64 := by
    have : sp.nOpen1 ≤ sp.nOpen1 * (1 + sp.leafW1 + 4 + 21 * sp.nLvls1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc0 := cost_open4OutIR_le tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0 t hL0 hK0 hO0
  have hc1 := cost_open4OutIR_le tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1 t hL1 hK1 hO1
  simp only [child4OutIR, cost, cost_runSegIR _ _ t F.hXPre, cost_runSegIR _ _ t F.hXMid,
    cost_runSegIR _ _ t F.hXPost, cost_runSegIR _ _ t F.hXTr, cost_outCpIR sB 597 t (by norm_num),
    blkSteps, List.length_cons, List.length_nil]
  have h1 : (if 0 + 1 = 0 then 1 else 2 * (0 + 1) - 1) = 1 := rfl
  rw [h1]
  omega

/-! ## Concrete `Plan4OutSpec` instantiations (`planPure4_t7` and `planLeaf4_t8`) -/

/-- Exact compressed output specification for `planPure4_t7`. -/
def pure4OutSpec : Plan4OutSpec where
  len0 := 872
  preBlks :=
    [(1, [(1, 872), (4, 544), (42, 32), (1, 72), (11, 40), (1, 440), (6, 32), (1, 88), (13, 72), (12, 88)]),
     (7, [(14, 72), (12, 88)]),
     (1, [(7, 72), (1, 88), (6, 72), (1, 1064), (16, 40), (12, 72), (1, 136), (20, 40), (21, 72), (1, 88),
          (22, 72), (1, 232), (2, 40), (1, 760), (1, 32), (1, 40), (16, 32)]),
     (7, [(1, 104), (1, 32)]),
     (1, [(1, 144), (4, 544), (28, 32), (1, 72), (5, 32), (1, 40)])]
  midBlks := [(5, [(1, 104), (1, 32)]), (1, [(1, 8304), (1, 40), (3, 32)])]
  postBlks := [(1, [(9, 72)])]
  iOpen0 := 459
  uOpen0 := 6780
  leafW0 := 98
  nLvls0 := 8
  pd0 := 452
  a0Pd0 := 6721
  per0 := 5
  ht0 := 22
  nOpen0 := 27
  uMid := 14097
  iOpen1 := 717
  uOpen1 := 15312
  leafW1 := 64
  nLvls1 := 7
  pd1 := 713
  a0Pd1 := 15281
  per1 := 6
  ht1 := 20
  nOpen1 := 20
  uPost := 19632
  proofWords := 11975
  totalWords := 19758

/-- Exact compressed output specification for `planLeaf4_t8`. -/
def leaf4OutSpec : Plan4OutSpec where
  len0 := 856
  preBlks :=
    [(1, [(1, 856), (4, 544), (42, 32), (1, 104), (16, 32), (1, 168), (1, 376), (4, 32)]),
     (24, [(1, 792), (14, 72), (12, 88)]),
     (1, [(8, 72), (1, 1056), (1, 40), (16, 32)]),
     (7, [(1, 104), (1, 32)]),
     (1, [(1, 144), (4, 544), (28, 32), (1, 72), (5, 32), (1, 40)])]
  midBlks := [(5, [(1, 104), (1, 32)]), (1, [(1, 8304), (1, 40), (3, 32)])]
  postBlks := [(1, [(9, 72)])]
  iOpen0 := 799
  uOpen0 := 14100
  leafW0 := 96
  nLvls0 := 8
  pd0 := 792
  a0Pd0 := 14041
  per0 := 5
  ht0 := 22
  nOpen0 := 27
  uMid := 21363
  iOpen1 := 1057
  uOpen1 := 22578
  leafW1 := 64
  nLvls1 := 7
  pd1 := 1053
  a0Pd1 := 22547
  per1 := 6
  ht1 := 20
  nOpen1 := 20
  uPost := 26898
  proofWords := 16181
  totalWords := 27024

/-- Kernel verification of `pure4OutSpec` against `planPure4_t7`. -/
theorem plan4OutOk_pure4 : plan4OutOk planPure4_t7 pure4OutSpec = true := by
  decide +kernel

/-- Kernel verification of `leaf4OutSpec` against `planLeaf4_t8`. -/
theorem plan4OutOk_leaf4 : plan4OutOk planLeaf4_t8 leaf4OutSpec = true := by
  decide +kernel

/-- Static size/outs/cost caps for `child4OutIR pure4OutSpec`. -/
theorem pure4Out_caps (tB sB t : ℕ) :
    sizeIR (child4OutIR pure4OutSpec tB sB) ≤ 20000 ∧
    outs (child4OutIR pure4OutSpec tB sB) t ≤ 100000 ∧
    cost (child4OutIR pure4OutSpec tB sB) t ≤ 5000000 :=
  ⟨(sizeIR_child4OutIR_le pure4OutSpec tB sB).trans (by decide +kernel),
   (outs_child4OutIR_le plan4OutOk_pure4 tB sB t).trans (by decide +kernel),
   (cost_child4OutIR_le plan4OutOk_pure4 tB sB t).trans (by decide +kernel)⟩

/-- Static size/outs/cost caps for `child4OutIR leaf4OutSpec`. -/
theorem leaf4Out_caps (tB sB t : ℕ) :
    sizeIR (child4OutIR leaf4OutSpec tB sB) ≤ 20000 ∧
    outs (child4OutIR leaf4OutSpec tB sB) t ≤ 100000 ∧
    cost (child4OutIR leaf4OutSpec tB sB) t ≤ 5000000 :=
  ⟨(sizeIR_child4OutIR_le leaf4OutSpec tB sB).trans (by decide +kernel),
   (outs_child4OutIR_le plan4OutOk_leaf4 tB sB t).trans (by decide +kernel),
   (cost_child4OutIR_le plan4OutOk_leaf4 tB sB t).trans (by decide +kernel)⟩

/-- `decode6 planPure4_t7 ((List.range 32768).map W) = readTrace6 (blkLens pure4OutSpec.trBlks) W`. -/
theorem decode6_pure4_eq (W : ℕ → Word) :
    decode6 planPure4_t7 ((List.range (2 ^ 15)).map W) =
      readTrace6 (blkLens pure4OutSpec.trBlks) W := by
  have F := plan4OutFacts_of_ok plan4OutOk_pure4
  refine decode6_readTrace4 W F.hPlens (fun l hl => (F.hLens8 l hl).1) ?_
  rw [F.hTot]; decide

/-- `decode6 planLeaf4_t8 ((List.range 32768).map W) = readTrace6 (blkLens leaf4OutSpec.trBlks) W`. -/
theorem decode6_leaf4_eq (W : ℕ → Word) :
    decode6 planLeaf4_t8 ((List.range (2 ^ 15)).map W) =
      readTrace6 (blkLens leaf4OutSpec.trBlks) W := by
  have F := plan4OutFacts_of_ok plan4OutOk_leaf4
  refine decode6_readTrace4 W F.hPlens (fun l hl => (F.hLens8 l hl).1) ?_
  rw [F.hTot]; decide



namespace JointParts

def body (sp : Plan4OutSpec) (tB : ℕ) : XIR :=
  .seq (runSegIR tB sp.preSeg)
  (.seq (open4OutIR tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0)
  (.seq (runSegIR tB sp.midSeg)
  (.seq (open4OutIR tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1)
        (runSegIR tB sp.postSeg))))

def entries (sp : Plan4OutSpec) : Seg :=
  .cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4) (blksF entSeg 6 sp.trBlks)))

def events (tr : Trace) := (logWords tr).tail

theorem words {P : List PE6} {sp : Plan4OutSpec} (hok : plan4OutOk P sp = true)
    (W : ℕ → Word) :
    let tr := readTrace6 (blkLens sp.trBlks) W
    (reassemble4 P tr).data.toList = wordsBytes (sp.proofWordsOf W) ∧
    (sp.proofWordsOf W).length = sp.proofWords ∧
    events tr = segOut W false 0 (entries sp) ∧
    tr.length = (blkLens sp.trBlks).length + 1 := by
  have F := plan4OutFacts_of_ok hok
  set lens := blkLens sp.trBlks
  set tr := readTrace6 lens W
  have hTrEq : logWords tr = segOut W false 0 sp.trSeg := by
    rw [logWords_readTrace6 W lens (fun l hl => (F.hLens8 l hl).1)]
    simp only [Plan4OutSpec.trSeg, trSeg6, segOut, segOut_blksF W (shift_entSeg W), trSegs6_eq, lens]
  have hBodyEq : bodyTo4 tr P P.length = wordsBytes (sp.proofWordsOf W) := by
    unfold bodyTo4 Plan4OutSpec.proofWordsOf
    have hPsplit : P.length = 1 + (sp.iOpen0 - 1) + sp.nOpen0 * (1 + sp.nLvls0) +
        (sp.iOpen1 - sp.iMid) + sp.nOpen1 * (1 + sp.nLvls1) + (P.length - sp.iPost) := by
      have h1 := F.hIO0; have h2 := F.hMidLe; have h3 := F.hIO1; have h4 := F.hPostLen
      simp only [Plan4OutSpec.iMid, Plan4OutSpec.iPost] at *; omega
    rw [hPsplit, bodyTo4_split, bodyTo4_split, bodyTo4_split, bodyTo4_split, bodyTo4_split]
    have h0 : (List.range 1).flatMap (fun i => contrib4 tr i (P.getD i default)) = [] := by
      rw [List.range_one, List.flatMap_singleton, F.hP0]; rfl
    have h1 := bodyTo4_fs_eq W F.hPlens (lo := 1) (hi := sp.iOpen0) (uStart := 6)
      (by omega) F.hIO0.symm (by have := F.hMidLt; simp only [Plan4OutSpec.iMid] at this; omega)
      F.hFsPre (by simp [lanesOf])
    have h2 := bodyTo4_open4_eq W F.hPlens (by have := F.hIO0; omega) F.hOp0
    have h3 := bodyTo4_fs_eq W F.hPlens (lo := sp.iMid) (hi := sp.iOpen1) (uStart := sp.uMid)
      (by have := F.hIO0; simp only [Plan4OutSpec.iMid]; omega) F.hIO1.symm
      (by have := F.hPostLt; simp only [Plan4OutSpec.iPost] at this; omega) F.hFsMid F.hUMid.symm
    have h4 := bodyTo4_open4_eq W F.hPlens (by have := F.hIO0; have := F.hMidLe; simp only [Plan4OutSpec.iMid] at *; omega) F.hOp1
    have h5 := bodyTo4_fs_eq W F.hPlens (lo := sp.iPost) (hi := P.length) (uStart := sp.uPost)
      (by have := F.hIO0; have := F.hMidLe; simp only [Plan4OutSpec.iMid, Plan4OutSpec.iPost] at *; omega)
      F.hPostLen (le_refl _) F.hFsPost F.hUPost.symm
    have e1 : 1 + (sp.iOpen0 - 1) = sp.iOpen0 := by have := F.hIO0; omega
    have e2 : sp.iOpen0 + sp.nOpen0 * (1 + sp.nLvls0) = sp.iMid := rfl
    have e3 : sp.iMid + (sp.iOpen1 - sp.iMid) = sp.iOpen1 := by have := F.hMidLe; omega
    have e4 : sp.iOpen1 + sp.nOpen1 * (1 + sp.nLvls1) = sp.iPost := rfl
    rw [h0, List.nil_append, h1, e1, h2, e2, h3, e3, h4, e4, h5]
    simp only [Plan4OutSpec.preSeg, Plan4OutSpec.midSeg, Plan4OutSpec.postSeg, wordsBytes_append, List.append_assoc]
  have hPWlen : (sp.proofWordsOf W).length = sp.proofWords := by
    simp only [Plan4OutSpec.proofWordsOf, List.length_append, segOut_length, length_open4Words, F.hPW]

  refine ⟨by simpa only [reassemble4, List.toList_toArray] using hBodyEq, hPWlen, ?_, ?_⟩
  · unfold events
    rw [hTrEq]
    rfl
  · simp only [tr, readTrace6, List.length_cons, List.length_map, length_walk]

theorem body_sem (I : Array Word) {P : List PE6} {sp : Plan4OutSpec}
    (hok : plan4OutOk P sp = true) (s : St) (hM : Inv s.M) {tB : ℕ}
    (htr : regs ≤ tB) (htw : tB + sp.totalWords < 2 ^ 40) :
    (semXIR I (body sp tB) s).o.toList =
      s.o.toList ++ sp.proofWordsOf (fun u => rd s.M (tB + u)) ∧
    (∀ x, regs ≤ x → rd (semXIR I (body sp tB) s).M x = rd s.M x) ∧
    Inv (semXIR I (body sp tB) s).M := by
  have F := plan4OutFacts_of_ok hok
  set lens := blkLens sp.trBlks
  set W : ℕ → Word := fun u => rd s.M (tB + u)
  simp only [regs] at htr
  have hPreSpan : 6 + lanesOf (blkLens sp.preBlks) ≤ sp.totalWords := by
    have hTot : 6 + lanesOf lens = sp.totalWords := F.hTot
    have hle : lanesOf (blkLens sp.preBlks) ≤ lanesOf lens := by
      simp only [lens, Plan4OutSpec.trBlks, blkLens, List.flatMap_append, lanesOf_append]; omega
    omega
  have hMidSpan := F.hMidSpan
  have hPostSpan := F.hPostSpan
  have hOp0 := F.hOp0; have hOp1 := F.hOp1
  simp only [checkOpen4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOp0 hOp1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hper0⟩, hper32_0⟩, _⟩, hht0⟩, _⟩, hu0⟩, ha0⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hOp0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hper1⟩, hper32_1⟩, _⟩, hht1⟩, _⟩, hu1⟩, ha1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hOp1

  simp only [body, semXIR_seq]
  have hWeq : ∀ M', (∀ x, regs ≤ x → rd M' x = rd s.M x) → (fun u => rd M' (tB + u)) = W := fun M' hM' =>
    funext fun u => hM' (tB + u) (by simp only [regs]; omega)
  obtain ⟨o3, k3, i3⟩ := runSegIR_sem I s hM (span := sp.totalWords)
    F.hXPre F.hDPre (by simp only [regs]; omega) htw fun W₁ W₂ hEq =>
      segOut_blksF_congr fsPieceSeg W₁ W₂ (segOut_fsPieceSeg_congr W₁ W₂) (shift_fsPieceSeg W₁) (shift_fsPieceSeg W₂)
        6 sp.preBlks fun v hv1 hv2 => hEq v (by omega)

  generalize semXIR I (runSegIR tB sp.preSeg) s = s3 at o3 k3 i3
  have kh3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => k3 x hx
  obtain ⟨o4, k4, i4⟩ := open4OutIR_sem I s3 i3
    (tB := tB) (uOpen := sp.uOpen0) (leafW := sp.leafW0) (nLvls := sp.nLvls0)
    (a0Pd0 := sp.a0Pd0) (per := sp.per0) (ht := sp.ht0) (nOpen := sp.nOpen0)
    (by simp only [regs]; omega) hper0 (by omega) hht0 (by omega) (by omega)
  rw [hWeq s3.M kh3] at o4
  generalize semXIR I (open4OutIR tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0) s3 = s4 at o4 k4 i4
  have kh4 : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx => (k4 x hx).trans (kh3 x hx)
  obtain ⟨o5, k5, i5⟩ := runSegIR_sem I s4 i4 (span := sp.totalWords)
    F.hXMid F.hDMid (by simp only [regs]; omega) htw fun W₁ W₂ hEq =>
      segOut_blksF_congr fsPieceSeg W₁ W₂ (segOut_fsPieceSeg_congr W₁ W₂) (shift_fsPieceSeg W₁) (shift_fsPieceSeg W₂)
        sp.uMid sp.midBlks fun v hv1 hv2 => hEq v (by omega)
  rw [hWeq s4.M kh4] at o5
  generalize semXIR I (runSegIR tB sp.midSeg) s4 = s5 at o5 k5 i5
  have kh5 : ∀ x, regs ≤ x → rd s5.M x = rd s.M x := fun x hx => (k5 x hx).trans (kh4 x hx)
  obtain ⟨o6, k6, i6⟩ := open4OutIR_sem I s5 i5
    (tB := tB) (uOpen := sp.uOpen1) (leafW := sp.leafW1) (nLvls := sp.nLvls1)
    (a0Pd0 := sp.a0Pd1) (per := sp.per1) (ht := sp.ht1) (nOpen := sp.nOpen1)
    (by simp only [regs]; omega) hper1 (by omega) hht1 (by omega) (by omega)
  rw [hWeq s5.M kh5] at o6
  generalize semXIR I (open4OutIR tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1) s5 = s6 at o6 k6 i6
  have kh6 : ∀ x, regs ≤ x → rd s6.M x = rd s.M x := fun x hx => (k6 x hx).trans (kh5 x hx)
  obtain ⟨o7, k7, i7⟩ := runSegIR_sem I s6 i6 (span := sp.totalWords)
    F.hXPost F.hDPost (by simp only [regs]; omega) htw fun W₁ W₂ hEq =>
      segOut_blksF_congr fsPieceSeg W₁ W₂ (segOut_fsPieceSeg_congr W₁ W₂) (shift_fsPieceSeg W₁) (shift_fsPieceSeg W₂)
        sp.uPost sp.postBlks fun v hv1 hv2 => hEq v (by omega)
  rw [hWeq s6.M kh6] at o7
  generalize semXIR I (runSegIR tB sp.postSeg) s6 = s7 at o7 k7 i7
  have kh7 : ∀ x, regs ≤ x → rd s7.M x = rd s.M x := fun x hx => (k7 x hx).trans (kh6 x hx)

  refine ⟨?_, kh7, i7⟩
  rw [o7, o6, o5, o4, o3]
  simp only [Plan4OutSpec.proofWordsOf, List.append_assoc, W]

theorem entries_sem (I : Array Word) {P : List PE6} {sp : Plan4OutSpec}
    (hok : plan4OutOk P sp = true) (s : St) (hM : Inv s.M) {tB : ℕ}
    (htr : regs ≤ tB) (htw : tB + sp.totalWords < 2 ^ 40) :
    let p := runSegIR tB (entries sp)
    (semXIR I p s).o.toList = s.o.toList ++ segOut (fun u => rd s.M (tB + u)) false 0 (entries sp) ∧
    (∀ x, regs ≤ x → rd (semXIR I p s).M x = rd s.M x) ∧
    Inv (semXIR I p s).M := by
  have F := plan4OutFacts_of_ok hok
  have hx : okX (entries sp) = true := F.hXTr
  have hd : depthSeg (entries sp) ≤ 9 := by
    have := F.hDTr
    change max 0 (depthSeg (entries sp)) ≤ 9 at this
    omega
  apply runSegIR_sem I s hM hx hd htr htw
  intro W₁ W₂ hEq
  simp only [entries, segOut, Nat.zero_add]
  have hTot := F.hTot
  have h1 : W₁ 1 = W₂ 1 := hEq 1 (by omega)
  have h2 : (List.range 4).map (fun j => W₁ (2 + j)) = (List.range 4).map (fun j => W₂ (2 + j)) :=
    List.map_congr_left fun j hj => hEq (2 + j) (by have := List.mem_range.mp hj; omega)
  have h3 := segOut_blksF_congr entSeg W₁ W₂ (segOut_entSeg_congr W₁ W₂) (shift_entSeg W₁) (shift_entSeg W₂)
    6 sp.trBlks fun v hv1 hv2 => hEq v (by omega)
  rw [h1, h2, h3]
end JointParts
end Lvm6.Inner4Ary.Out
