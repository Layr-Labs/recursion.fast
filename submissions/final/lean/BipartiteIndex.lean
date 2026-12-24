-- 5-tag MCHG + P17 XIR log index (`idxIR4T` static, `idxIR4TDyn` dynamic `pL`) and lookups:
--   * `lookTIR` (legacy P17 tag 3, full/228-bit, static `pL`),
--   * `lookSepDyn` (FS tag 4, full 256-bit, dynamic `pL` — locates exact commit-freeze `sepIdx`),
--   * `lookMchgDyn` (MCHG tags 0/1/2, per-query `hdr5` + width-masked digest + freeze cutoff `rX < crSep`,
--     ZERO `Nodup` hypothesis, bit-exact `canonEntry (L.take jSep)` first-preimage semantics).
import BipartiteMerkle
import PackedBundle0098
import PackedBundle0092Part1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace Lvm.Bip

open RecursionFast Lvm.X Multiproof.TruncatedMerkle
open Lvm6.Params17BS (mchgBytes mchgWidthCode mchgWidthValid logCapBits)

/-! ## 1. MCHG packed word projection & bitmask lemmas (parameterized by `logCapBits`) -/

/-- Complement mask subtracted from `0xFFFFFFFFFFFFFFFF` for width code `c ∈ {1..5}` on word 3. -/
def mchgSubMask3 (c : ℕ) : Word :=
  if logCapBits = 96 then
    match c with
    | 1 => BitVec.ofNat 64 0x00000000FFFFFFFF
    | 2 => BitVec.ofNat 64 0x0000FFFFFFFFFFFF
    | 3 => BitVec.ofNat 64 0x00FFFFFFFFFFFFFF
    | 4 => BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
    | 5 => BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
    | _ => 0
  else
    match c with
    | 1 => BitVec.ofNat 64 0x00000000000000FF
    | 2 => BitVec.ofNat 64 0x000000000000FFFF
    | 3 => BitVec.ofNat 64 0x0000000000FFFFFF
    | _ => 0

/-- Complement mask subtracted from `0xFFFFFFFFFFFFFFFF` for width code `5` on word 2 (`23 B` at `96`, `0` at `120`). -/
def mchgSubMask2 : Word :=
  if logCapBits = 96 then BitVec.ofNat 64 0xFF00000000000000 else 0

/-- 64-bit mask on word 3 corresponding to width code `wc ∈ {0..5}`. -/
def mchgMask64 (wc : ℕ) : Word :=
  BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF - mchgSubMask3 wc

/-- 64-bit mask on word 2 corresponding to width code `wc ∈ {0..5}`. -/
def mchgMask2_64 (wc : ℕ) : Word :=
  if wc = 5 then BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF - mchgSubMask2
  else BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF

/-- Mask word 3 using the low nibble of `hdrW` (`hdrW = 0` leaves `a3` untouched). -/
def mchgMaskWord (hdrW a3 : Word) : Word :=
  a3 &&& mchgMask64 (hdrW.toNat % 16)

/-- Mask word 2 using the low nibble of `hdrW` (`hdrW = 0` leaves `a2` untouched). -/
def mchgMask2Word (hdrW a2 : Word) : Word :=
  a2 &&& mchgMask2_64 (hdrW.toNat % 16)

theorem mchgMaskWord_zero (a3 : Word) : mchgMaskWord 0 a3 = a3 := by
  unfold mchgMaskWord mchgMask64 mchgSubMask3
  split_ifs <;> (change a3 &&& BitVec.allOnes 64 = a3; exact BitVec.and_allOnes)

theorem mchgMask2Word_zero (a2 : Word) : mchgMask2Word 0 a2 = a2 := by
  unfold mchgMask2Word mchgMask2_64
  change a2 &&& BitVec.allOnes 64 = a2
  exact BitVec.and_allOnes

private theorem and_mask64_eq_shr_shl (k : ℕ) (hk : k ≤ 64) (w : Word)
    (m : Word) (hm : ∀ i : Fin 64, m.getLsbD i.val = decide (k ≤ i.val)) :
    (w >>> k) <<< k = w &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hm ⟨i, hi⟩]
  by_cases hki : k ≤ i
  · simp [hki, hi]
  · simp [hki]

theorem wordLabelMchg_eq_mask {bw : ℕ} (h : mchgWidthValid bw) (w : Word) :
    wordLabelMchg bw w = w &&& mchgMask64 (mchgWidthCode bw) := by
  unfold mchgWidthValid at h
  unfold mchgMask64 mchgSubMask3 mchgWidthCode
  split_ifs at h ⊢
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [wordLabelMchg, show ¬ (32 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 0 (by decide) w _ (by decide)
    · simp only [wordLabelMchg, show ¬ (28 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 32 (by decide) w _ (by decide)
    · simp only [wordLabelMchg, show ¬ (26 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 48 (by decide) w _ (by decide)
    · simp only [wordLabelMchg, show ¬ (25 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 56 (by decide) w _ (by decide)
    · simp [wordLabelMchg]
    · simp [wordLabelMchg]
  · rcases h with rfl | rfl | rfl | rfl
    · simp only [wordLabelMchg, show ¬ (32 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 0 (by decide) w _ (by decide)
    · simp only [wordLabelMchg, show ¬ (31 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 8 (by decide) w _ (by decide)
    · simp only [wordLabelMchg, show ¬ (30 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 16 (by decide) w _ (by decide)
    · simp only [wordLabelMchg, show ¬ (29 ≤ 24) by decide, ↓reduceIte]
      exact and_mask64_eq_shr_shl 24 (by decide) w _ (by decide)

theorem wordLabelMchg2_eq_mask {bw : ℕ} (h : mchgWidthValid bw) (w : Word) :
    wordLabelMchg2 bw w = w &&& mchgMask2_64 (mchgWidthCode bw) := by
  unfold mchgWidthValid at h
  unfold mchgMask2_64 mchgSubMask2 mchgWidthCode
  by_cases h96 : logCapBits = 96
  · simp only [h96, ↓reduceIte] at h ⊢
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [wordLabelMchg2, show ¬ (32 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp only [wordLabelMchg2, show ¬ (28 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp only [wordLabelMchg2, show ¬ (26 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp only [wordLabelMchg2, show ¬ (25 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp only [wordLabelMchg2, show ¬ (24 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp [wordLabelMchg2]
  · simp only [h96, ↓reduceIte] at h ⊢
    rcases h with rfl | rfl | rfl | rfl
    · simp only [wordLabelMchg2, show ¬ (32 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp only [wordLabelMchg2, show ¬ (31 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp only [wordLabelMchg2, show ¬ (30 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm
    · simp only [wordLabelMchg2, show ¬ (29 = 23) by decide, ↓reduceIte]; exact (BitVec.and_allOnes).symm

private theorem trimMchg_getFin (bw : ℕ) (d : Digest) (i : Fin 32) :
    (trimMchg bw d)[i] = if keptMchg bw i then d[i] else 0 := by
  simp [trimMchg]

private theorem trimMchg_getElem (bw : ℕ) (d : Digest) (i : ℕ) (hi : i < 32) :
    (trimMchg bw d)[i] = if keptMchg bw ⟨i, hi⟩ then d[i] else 0 :=
  trimMchg_getFin bw d ⟨i, hi⟩

private theorem prefixMchg_slice (bw : ℕ) (d : Digest) (j : ℕ) (hj : j < 2) :
    ((trimMchg bw d).toList.drop (8 * j)).take 8 = (d.toList.drop (8 * j)).take 8 := by
  apply List.ext_getElem
  · simp
  · intro k hl hr
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hl hr
    have hk : k < 8 := by simp only [Nat.lt_min] at hl; exact hl.1
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [trimMchg_getElem, ite_eq_left]
    simp only [keptMchg]; split_ifs
    · omega
    · left; omega

private theorem word2Mchg_slice (bw : ℕ) (d : Digest) :
    ((trimMchg bw d).toList.drop 16).take 8 =
      if bw = 23 then ((d.toList.drop 16).take 7) ++ [0] else (d.toList.drop 16).take 8 := by
  by_cases h23 : bw = 23
  · subst h23
    rw [ite_eq_left rfl]
    apply List.ext_getElem
    · simp
    · intro k hl hr
      have hk : k < 8 := by simpa using hl
      simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
      rw [trimMchg_getElem]
      by_cases hk7 : k < 7
      · have hyes : keptMchg 23 ⟨16 + k, by omega⟩ := by unfold keptMchg; simp only [↓reduceIte]; omega
        rw [ite_eq_left hyes, List.getElem_append_left (by simp; omega)]
        simp [List.getElem_take, List.getElem_drop]
      · have hkEq : k = 7 := by omega
        subst hkEq
        have hno : ¬ keptMchg 23 ⟨16 + 7, by omega⟩ := by unfold keptMchg; simp
        rw [ite_eq_right hno, List.getElem_append_right (by simp)]
        simp
  · rw [ite_eq_right h23]
    apply List.ext_getElem
    · simp
    · intro k hl hr
      have hk : k < 8 := by simpa using hl
      simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
      rw [trimMchg_getElem, ite_eq_left]
      simp only [keptMchg, h23, ↓reduceIte]; left; omega

private theorem lastMchg_slice {bw : ℕ} (hbw : 23 ≤ bw) (hbw32 : bw ≤ 32) (d : Digest) :
    ((trimMchg bw d).toList.drop 24).take 8 =
      if bw = 23 then List.replicate 8 (0 : UInt8)
      else List.replicate (32 - bw) (0 : UInt8) ++ d.toList.drop (24 + (32 - bw)) := by
  by_cases h23 : bw = 23
  · subst h23
    rw [ite_eq_left rfl]
    apply List.ext_getElem
    · simp
    · intro k hl hr
      have hk : k < 8 := by simpa using hl
      simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, List.getElem_replicate]
      rw [trimMchg_getElem, ite_eq_right]
      unfold keptMchg; simp; omega
  · rw [ite_eq_right h23]
    apply List.ext_getElem
    · simp; omega
    · intro k hl hr
      have hk : k < 8 := by simpa using hl
      simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
      rw [trimMchg_getElem]
      by_cases hz : k < 32 - bw
      · have hno : ¬ keptMchg bw ⟨24 + k, by omega⟩ := by
          simp only [keptMchg, h23, ↓reduceIte]; omega
        rw [ite_eq_right hno, List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · have hyes : keptMchg bw ⟨24 + k, by omega⟩ := by
          simp only [keptMchg, h23, ↓reduceIte]; right; omega
        rw [ite_eq_left hyes, List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_drop, Vector.getElem_toList]
        congr 1; omega

private theorem ofLE_replicate_zero (n : ℕ) : ofLE (List.replicate n (0 : UInt8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ofLE_cons, ih]

theorem packed_trimMchg_early (bw : ℕ) (d : Digest) {j : ℕ} (hj : j < 2) :
    (packBytes (trimMchg bw d).toList).getD j 0 = (packBytes d.toList).getD j 0 := by
  rw [cr_pk_getD', cr_pk_getD', prefixMchg_slice bw d j hj]

theorem packed_trimMchg_word2 (bw : ℕ) (d : Digest) :
    (packBytes (trimMchg bw d).toList).getD 2 0 = wordLabelMchg2 bw ((packBytes d.toList).getD 2 0) := by
  rw [cr_pk_getD', cr_pk_getD']
  change toWord (ofLE (((trimMchg bw d).toList.drop 16).take 8)) =
    wordLabelMchg2 bw (toWord (ofLE ((d.toList.drop 16).take 8)))
  rw [word2Mchg_slice]
  by_cases h23 : bw = 23
  · subst h23
    simp only [wordLabelMchg2, ↓reduceIte]
    set s := (d.toList.drop 16).take 8
    have hslen : s.length = 8 := by simp [s]
    have hs7 : (d.toList.drop 16).take 7 = s.take 7 := by simp [s, List.take_take]
    have hssplit : s = s.take 7 ++ [s[7]'(by omega)] := by
      apply List.ext_getElem
      · simp [hslen]
      · intro i hi _
        by_cases hi7 : i < 7
        · rw [List.getElem_append_left (by simp [hslen]; omega)]
          simp only [List.getElem_take]
        · have hiEq : i = 7 := by omega
          subst hiEq
          rw [List.getElem_append_right (by simp [hslen])]
          simp [hslen]
    have hlow : ofLE (s.take 7) < 2 ^ 56 := by
      have h := ofLE_lt (s.take 7)
      have hl7 : (s.take 7).length = 7 := by simp [hslen]
      rw [hl7] at h
      simpa only [show (256 : ℕ) ^ 7 = 2 ^ 56 by decide] using h
    have hfull : ofLE s < 2 ^ 64 := by
      have h := ofLE_lt s; rw [hslen] at h; simpa only [show (256 : ℕ) ^ 8 = 2 ^ 64 by decide] using h
    have heq_lhs : ofLE ((d.toList.drop 16).take 7 ++ [0]) = ofLE (s.take 7) := by
      rw [hs7, ofLE_concat]; simp [ofLE]
    have heq_rhs : ofLE s = ofLE (s.take 7) + 2 ^ 56 * s[7].toNat := by
      conv_lhs => rw [hssplit, ofLE_concat]
      have hl7 : (s.take 7).length = 7 := by simp [hslen]
      rw [hl7, show (256 : ℕ) ^ 7 = 2 ^ 56 by decide]
      simp [ofLE]
    rw [heq_lhs]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_toWord (by omega), BitVec.toNat_and, toNat_toWord hfull,
      show (BitVec.ofNat 64 0x00FFFFFFFFFFFFFF).toNat = 2 ^ 56 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, heq_rhs, Nat.mul_comm (2 ^ 56), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hlow]
  · simp [wordLabelMchg2, h23]

theorem packed_trimMchg_last {bw : ℕ} (hbw : 23 ≤ bw) (hbw32 : bw ≤ 32) (d : Digest) :
    (packBytes (trimMchg bw d).toList).getD 3 0 = wordLabelMchg bw ((packBytes d.toList).getD 3 0) := by
  rw [cr_pk_getD', cr_pk_getD']
  change toWord (ofLE (((trimMchg bw d).toList.drop 24).take 8)) =
    wordLabelMchg bw (toWord (ofLE ((d.toList.drop 24).take 8)))
  rw [lastMchg_slice hbw hbw32]
  by_cases h23 : bw = 23
  · subst h23
    simp only [↓reduceIte, ofLE_replicate_zero, wordLabelMchg, show (23 : ℕ) ≤ 24 by decide]; rfl
  · rw [ite_eq_right h23]
    have hlen : (d.toList.drop 24).length = 8 := by simp
    have hwhole : (d.toList.drop 24).take 8 = d.toList.drop 24 := List.take_of_length_le hlen.le
    rw [hwhole]
    by_cases h24 : bw ≤ 24
    · have hbwEq : bw = 24 := by omega
      subst hbwEq
      have hdrop : d.toList.drop 32 = [] := List.drop_eq_nil_of_le (by simp)
      simp [wordLabelMchg, hdrop, toWord]; decide
    · set z := 32 - bw
      have hzLt : z < 8 := by omega
      have hsplit : (d.toList.drop 24).drop z = d.toList.drop (24 + z) := by simp [List.drop_drop]
      have hdiv : ofLE (d.toList.drop (24 + z)) = ofLE (d.toList.drop 24) / 2 ^ (8 * z) := by
        rw [← hsplit]
        have h := ofLE_drop_div (d.toList.drop 24) z (by omega : z ≤ (d.toList.drop 24).length)
        rw [show (256 : ℕ) ^ z = 2 ^ (8 * z) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul]] at h
        exact h.symm
      have hfit : ofLE (d.toList.drop 24) < 2 ^ 64 := by
        have h := ofLE_lt (d.toList.drop 24); rwa [hlen] at h
      have hzeros : ofLE (List.replicate z (0 : UInt8) ++ d.toList.drop (24 + z)) =
          ofLE (d.toList.drop 24) / 2 ^ (8 * z) * 2 ^ (8 * z) := by
        rw [ofLE_concat, ofLE_replicate_zero, Nat.zero_add, List.length_replicate,
          show (256 : ℕ) ^ z = 2 ^ (8 * z) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul],
          hdiv, Nat.mul_comm]
      have hfit2 : ofLE (d.toList.drop 24) / 2 ^ (8 * z) * 2 ^ (8 * z) < 2 ^ 64 :=
        (Nat.div_mul_le_self _ _).trans_lt hfit
      apply BitVec.eq_of_toNat_eq
      rw [hzeros, toNat_toWord hfit2]
      simp only [wordLabelMchg, h24, ↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        toNat_toWord hfit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      exact (Nat.mod_eq_of_lt hfit2).symm

def lanesLabelMchg (bw : ℕ) (a : List Word) : List Word :=
  a.take 2 ++ [wordLabelMchg2 bw (a.getD 2 0), wordLabelMchg bw (a.getD 3 0)]

theorem lanesLabelMchg_digest {bw : ℕ} (hbw : 23 ≤ bw) (hbw32 : bw ≤ 32) (d : Digest) :
    lanesLabelMchg bw (Multiproof.TruncatedMerkle.lanes d) = Multiproof.TruncatedMerkle.lanes (trimMchg bw d) := by
  unfold lanesLabelMchg Multiproof.TruncatedMerkle.lanes
  conv_lhs => arg 1; arg 2; rw [cr_pk_digest_eq4 d]
  rw [cr_pk_digest_eq4 (trimMchg bw d), packed_trimMchg_early _ _ (by decide : 0 < 2),
    packed_trimMchg_early _ _ (by decide : 1 < 2), packed_trimMchg_word2 bw d,
    packed_trimMchg_last hbw hbw32]
  rfl

/-! ## 2. Ten-tag partition (`0 = 69 B`, `1 = 349 B`, `2 = 261 B`, `3 = P17`, `4 = FS/other`, `5 = 245 B`, `6 = 373 B`, `7 = 501 B`, `8 = 645 B`, `9 = 509 B`) -/

def sortTagLen (n : ℕ) : ℕ :=
  if n = 69 then 0
  else if n = 349 then 1
  else if n = 261 then 2
  else if n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024 then 3
  else if n = 245 then 5
  else if n = 373 then 6
  else if n = 501 then 7
  else if n = 645 then 8
  else if n = 509 then 9
  else 4

def sortTagW (w : Word) : Word := toWord (sortTagLen w.toNat)

/-- Expected sort tag for an MCHG query (`0` internal `69 B`, `2` tree-0/1/2 leaf `261 B`). -/
def mchgSortTag (isInt : Bool) (_tree : ℕ) : ℕ :=
  if isInt then 0 else 2

/-- Expected query byte length for MCHG sort tags (`0=69, 1=349, 2=261, 5=245, 6=373, 7=501, 8=645, 9=509`). -/
def targetLenMchg : ℕ → ℕ
  | 0 => 69
  | 1 => 349
  | 2 => 261
  | 5 => 245
  | 6 => 373
  | 7 => 501
  | 8 => 645
  | 9 => 509
  | _ => 261

theorem sortTagLen_eq_3_iff (n : ℕ) : sortTagLen n = 3 ↔ qTagLen n = 0 := by
  unfold sortTagLen qTagLen
  by_cases h69 : n = 69; · subst h69; decide
  by_cases h349 : n = 349; · subst h349; decide
  by_cases h261 : n = 261; · subst h261; decide
  by_cases h245 : n = 245; · subst h245; decide
  by_cases h373 : n = 373; · subst h373; decide
  by_cases h501 : n = 501; · subst h501; decide
  by_cases h509 : n = 509; · subst h509; decide
  by_cases h645 : n = 645; · subst h645; decide
  by_cases h0 : n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024
  · rcases h0 with rfl | rfl | rfl | rfl <;> decide
  · simp [h69, h349, h261, h245, h373, h501, h509, h645, h0]

theorem sortTagLen_eq_4_iff (n : ℕ) : sortTagLen n = 4 ↔ qTagLen n = 3 := by
  unfold sortTagLen qTagLen
  by_cases h69 : n = 69; · subst h69; decide
  by_cases h349 : n = 349; · subst h349; decide
  by_cases h261 : n = 261; · subst h261; decide
  by_cases h245 : n = 245; · subst h245; decide
  by_cases h373 : n = 373; · subst h373; decide
  by_cases h501 : n = 501; · subst h501; decide
  by_cases h509 : n = 509; · subst h509; decide
  by_cases h645 : n = 645; · subst h645; decide
  by_cases h0 : n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024
  · rcases h0 with rfl | rfl | rfl | rfl <;> decide
  · simp [h69, h349, h261, h245, h373, h501, h509, h645, h0]

theorem sortTagLen_le_2_iff (n : ℕ) : sortTagLen n ≤ 2 ↔ n = 69 ∨ n = 349 ∨ n = 261 := by
  unfold sortTagLen
  by_cases h69 : n = 69; · subst h69; decide
  by_cases h349 : n = 349; · subst h349; decide
  by_cases h261 : n = 261; · subst h261; decide
  by_cases h245 : n = 245; · subst h245; decide
  by_cases h373 : n = 373; · subst h373; decide
  by_cases h501 : n = 501; · subst h501; decide
  by_cases h509 : n = 509; · subst h509; decide
  by_cases h645 : n = 645; · subst h645; decide
  by_cases h0 : n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024
  · rcases h0 with rfl | rfl | rfl | rfl <;> decide
  · simp [h69, h349, h261, h245, h373, h501, h509, h645, h0]

theorem sortTagLen_eq_mchg {st : ℕ} (hst : st ≤ 2) (n : ℕ) :
    sortTagLen n = st ↔ n = targetLenMchg st := by
  rcases (show st = 0 ∨ st = 1 ∨ st = 2 by omega) with rfl | rfl | rfl <;>
  · unfold sortTagLen targetLenMchg
    by_cases h69 : n = 69; · subst h69; decide
    by_cases h349 : n = 349; · subst h349; decide
    by_cases h261 : n = 261; · subst h261; decide
    by_cases h245 : n = 245; · subst h245; decide
    by_cases h373 : n = 373; · subst h373; decide
    by_cases h501 : n = 501; · subst h501; decide
    by_cases h509 : n = 509; · subst h509; decide
    by_cases h645 : n = 645; · subst h645; decide
    by_cases h0 : n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024
    · rcases h0 with rfl | rfl | rfl | rfl <;> decide
    · simp [h69, h349, h261, h245, h373, h501, h509, h645, h0]

theorem sortTagLen_eq_mchg2L {st : ℕ} (hst : st = 0 ∨ st = 2 ∨ st = 5 ∨ st = 6 ∨ st = 7 ∨ st = 8 ∨ st = 9) (n : ℕ) :
    sortTagLen n = st ↔ n = targetLenMchg st := by
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold sortTagLen targetLenMchg
    by_cases h69 : n = 69; · subst h69; decide
    by_cases h349 : n = 349; · subst h349; decide
    by_cases h261 : n = 261; · subst h261; decide
    by_cases h245 : n = 245; · subst h245; decide
    by_cases h373 : n = 373; · subst h373; decide
    by_cases h501 : n = 501; · subst h501; decide
    by_cases h509 : n = 509; · subst h509; decide
    by_cases h645 : n = 645; · subst h645; decide
    by_cases h0 : n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024
    · rcases h0 with rfl | rfl | rfl | rfl <;> decide
    · simp [h69, h349, h261, h245, h373, h501, h509, h645, h0]

theorem sortTagLen_lt (n : ℕ) : sortTagLen n < 10 := by
  unfold sortTagLen; split_ifs <;> omega

/-- Trailing `hdr5` 64-bit key word for MCHG entries (`sortTagLen ≤ 2`), `0` for P17/FS entries. -/
def mchgHdrKey (I : Array Word) (x : Word) : Word :=
  if sortTagLen (I.getD x.toNat 0).toNat ≤ 2 then I.getD (aposW I x - 1).toNat 0 else 0

/-- 4-word answer key with words 2 & 3 masked by `mchgHdrKey` (`= ansW I x` for P17/FS entries). -/
def ansWMchg (I : Array Word) (x : Word) : List Word :=
  (ansW I x).take 2 ++ [mchgMask2Word (mchgHdrKey I x) ((ansW I x).getD 2 0),
    mchgMaskWord (mchgHdrKey I x) ((ansW I x).getD 3 0)]

@[simp] theorem ansWMchg_length (I : Array Word) (x : Word) : (ansWMchg I x).length = 4 := by
  simp [ansWMchg, ansW_length]

theorem ansWMchg_of_gt2 {I : Array Word} {x : Word} (h : ¬ sortTagLen (I.getD x.toNat 0).toNat ≤ 2) :
    mchgHdrKey I x = 0 ∧ ansWMchg I x = ansW I x := by
  have hh : mchgHdrKey I x = 0 := by unfold mchgHdrKey; rw [ite_eq_right h]
  refine ⟨hh, ?_⟩
  unfold ansWMchg
  rw [hh, mchgMask2Word_zero, mchgMaskWord_zero]
  have hl := ansW_length I x
  match hA : ansW I x, hl with
  | [a0, a1, a2, a3], _ => rfl

/-- 6-word lookup prefix `(sortTagW, mchgHdrKey, a0, a1, a2, a3_masked)`. -/
def keyPrefixT (I : Array Word) (x : Word) : List Word :=
  sortTagW (I.getD x.toNat 0) :: mchgHdrKey I x :: ansWMchg I x

@[simp] theorem keyPrefixT_length (I : Array Word) (x : Word) : (keyPrefixT I x).length = 6 := by
  simp [keyPrefixT]

/-- Full 7-word sort key `keyPrefixT I x ++ [x]` (tie-broken strictly by tape offset `x`). -/
def keyWT (I : Array Word) (x : Word) : List Word := keyPrefixT I x ++ [x]

def keyLtT (I : Array Word) (x y : Word) : Bool := lexW (keyWT I x) (keyWT I y)

theorem keyLtT_order (I : Array Word) : SOrd (keyLtT I) where
  irrefl a := lexW_irrefl _
  trans a b c := lexW_trans _ _ _
  total a b hab := lexW_total _ _ (by simp [keyWT]) fun e => hab (by
    have h1 := congrArg (fun l => l.getD 6 0) e
    have hl : ∀ z, (keyWT I z).getD 6 0 = z := fun z => by
      unfold keyWT keyPrefixT ansWMchg
      have ha := ansW_length I z
      match ansW I z, ha with
      | [_, _, _, _], _ => rfl
    rwa [hl a, hl b] at h1)

/-! ## 3. Exact tape correspondence for `sortTagW`, `mchgHdrKey`, `ansWMchg`, and `mchgMeta` -/

theorem tagW_entry4 {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : ℕ} (hk : k < L.length) :
    sortTagW ((extractorInput c π L).toArray.getD (toWord (posE4 pL L k)).toNat 0) =
      toWord (sortTagLen L[k].1.size) := by
  have hD : RdDom pL c π L := ⟨hs, hq, ht⟩
  have hxl := hD.posE_lt hk
  have hqk := hq _ (List.getElem_mem hk)
  rw [toNat_toWord (show posE4 pL L k < 2 ^ 64 by omega), cr_tp_len hD hk]
  unfold sortTagW
  rw [toNat_toWord hqk]

private theorem ofLE_five (b0 b1 b2 b3 b4 : UInt8) :
    ofLE [b0, b1, b2, b3, b4] = b0.toNat + 256 * ofU32LE b1 b2 b3 b4 := by
  simp only [ofLE, List.foldr, ofU32LE]; ring

private theorem packBytes_mchgHdr5 (q : ByteArray)
    (hsz : q.size = 69 ∨ q.size = 349 ∨ q.size = 261) :
    (packBytes q.data.toList).getD (q.size / 8) 0 = mchgHdr5OfQuery q := by
  have h5 : 5 ≤ q.size := by rcases hsz with h | h | h <;> omega
  have hdiv : q.size = 8 * (q.size / 8) + 5 := by rcases hsz with h | h | h <;> omega
  rw [cr_pk_getD']
  have ho : q.data.size - 5 = 8 * (q.size / 8) := by change q.size - 5 = _; omega
  have hslice : (q.data.toList.drop (8 * (q.size / 8))).take 8 =
      [q.data[q.data.size - 5]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 1]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 2]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 3]'(by change _ < q.size; omega),
       q.data[q.data.size - 5 + 4]'(by change _ < q.size; omega)] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data,
        List.length_cons, List.length_nil]
      omega
    · intro i hi _
      have hi5 : i < 5 := by simp at hi; omega
      simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        congr 1; omega
  rw [hslice, ofLE_five]
  unfold mchgHdr5OfQuery mchgHdr5Parts
  rw [dite_eq_left h5]
  dsimp only
  unfold hdr5Word toWord
  have hnid : ofU32LE (q.data[q.data.size - 5 + 1]'(by change _ < q.size; omega))
      (q.data[q.data.size - 5 + 2]'(by change _ < q.size; omega))
      (q.data[q.data.size - 5 + 3]'(by change _ < q.size; omega))
      (q.data[q.data.size - 5 + 4]'(by change _ < q.size; omega)) < 2 ^ 32 := by
    unfold ofU32LE
    have h1 := UInt8.toNat_lt (q.data[q.data.size - 5 + 1]'(by change _ < q.size; omega))
    have h2 := UInt8.toNat_lt (q.data[q.data.size - 5 + 2]'(by change _ < q.size; omega))
    have h3 := UInt8.toNat_lt (q.data[q.data.size - 5 + 3]'(by change _ < q.size; omega))
    have h4 := UInt8.toNat_lt (q.data[q.data.size - 5 + 4]'(by change _ < q.size; omega))
    omega
  rw [Nat.mod_eq_of_lt hnid]

theorem mchgHdrKey_entry4 {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : ℕ} (hk : k < L.length) :
    mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      if L[k].1.size = 69 ∨ L[k].1.size = 349 ∨ L[k].1.size = 261 then mchgHdr5OfQuery L[k].1 else 0 := by
  have hD : RdDom pL c π L := ⟨hs, hq, ht⟩
  have hxl := hD.posE_lt hk
  have hqk := hq _ (List.getElem_mem hk)
  unfold mchgHdrKey
  rw [toNat_toWord (show posE4 pL L k < 2 ^ 64 by omega), cr_tp_len hD hk, toNat_toWord hqk]
  simp only [sortTagLen_le_2_iff]
  by_cases hsz : L[k].1.size = 69 ∨ L[k].1.size = 349 ∨ L[k].1.size = 261
  · rw [ite_eq_left hsz, ite_eq_left hsz]
    have hq8 : (L[k].1.size + 7) / 8 = L[k].1.size / 8 + 1 := by rcases hsz with h | h | h <;> omega
    have hap : aposW (crTape c π L) (toWord (posE4 pL L k)) =
        toWord (posE4 pL L k + 1 + (L[k].1.size + 7) / 8) := by
      unfold aposW
      rw [toNat_toWord (show posE4 pL L k < 2 ^ 64 by omega), cr_tp_len hD hk]
      have hc : ceil8 (toWord L[k].1.size) = toWord ((L[k].1.size + 7) / 8) := by
        rcases hsz with h | h | h <;> rw [h] <;> decide
      rw [hc]
      apply BitVec.eq_of_toNat_eq
      simp only [toWord, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl]
      have h1 : posE4 pL L k + 1 + (L[k].1.size + 7) / 8 < 2 ^ 64 := by
        have := hD.posE_lt hk; unfold qWords at this; omega
      omega
    have hsub : (aposW (crTape c π L) (toWord (posE4 pL L k)) - 1).toNat =
        posE4 pL L k + 1 + L[k].1.size / 8 := by
      rw [hap, hq8]
      have hlt : posE4 pL L k + 1 + (L[k].1.size / 8 + 1) < 2 ^ 64 := by
        have := hD.posE_lt hk; unfold qWords at this; omega
      simp only [toWord, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl]
      omega
    rw [hsub]
    have hqword := cr_tp_q hD hk (j := L[k].1.size / 8) (by omega)
    rw [hqword]
    exact packBytes_mchgHdr5 L[k].1 hsz
  · rw [ite_eq_right hsz, ite_eq_right hsz]

theorem ansWMchg_entry4_mchg {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : ℕ} (hk : k < L.length)
    {isInt : Bool} {tree d j bw : ℕ}
    (hm : mchgMeta L[k].1 = some (isInt, tree, d, j, bw)) :
    sortTagW ((extractorInput c π L).toArray.getD (toWord (posE4 pL L k)).toNat 0) =
      toWord (mchgSortTag isInt tree) ∧
    mchgHdrKey (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      hdr5Word (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree) (mchgNodeId tree d j) ∧
    ansWMchg (extractorInput c π L).toArray (toWord (posE4 pL L k)) =
      Multiproof.TruncatedMerkle.lanes (trimMchg bw L[k].2) := by
  obtain ⟨ht3, hdH, hj2d, rfl, hint, h69, hleaf⟩ := mchgMeta_bounds hm
  obtain ⟨hhdr, _⟩ := mchgHdr5_of_meta hm
  have hsz_in : L[k].1.size = 69 ∨ L[k].1.size = 349 ∨ L[k].1.size = 261 := by
    cases isInt
    · have hl := (hleaf rfl).2
      rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;>
        simp [mchgLeafBytes] at hl <;> omega
    · exact Or.inl (h69 rfl)
  have hst : sortTagLen L[k].1.size = mchgSortTag isInt tree := by
    cases isInt
    · have hl := (hleaf rfl).2
      rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;>
        simp [mchgLeafBytes] at hl <;> simp [sortTagLen, mchgSortTag, hl]
    · simp [sortTagLen, mchgSortTag, h69 rfl]
  have hTag := (tagW_entry4 c π L hs hq ht hk).trans (congrArg toWord hst)
  have hHdr := (mchgHdrKey_entry4 c π L hs hq ht hk).trans (by rw [ite_eq_left hsz_in, hhdr])
  have hbwV := mchgBytes_valid tree d ht3 hdH
  have hbwR := mchgBytes_range ht3 hdH
  have hwcLe : mchgWidthCode (mchgBytes tree d) ≤ 5 := mchgWidthCode_le5 hbwV
  have hnidLt : mchgNodeId tree d j < 2 ^ 32 :=
    mchgNodeId_lt tree d j ht3 (le_trans hdH (mchgTreeHt_le26 ht3)) hj2d
  have htagLow : (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree).toNat % 16 =
      mchgWidthCode (mchgBytes tree d) := by
    cases isInt
    · have hdEq : d = mchgTreeHt tree := (hleaf rfl).1
      subst hdEq
      have ht : (hdr5LeafTag tree).toNat = (224 + mchgWidthCode (mchgBytes tree (mchgTreeHt tree))) % 256 := by
        simp [hdr5LeafTag, Nat.toUInt8]
      have h256 : (224 + mchgWidthCode (mchgBytes tree (mchgTreeHt tree))) % 256 =
          224 + mchgWidthCode (mchgBytes tree (mchgTreeHt tree)) := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right (by decide), ht, h256]
      omega
    · have ht : (hdr5InternalTag tree d).toNat = (240 + mchgWidthCode (mchgBytes tree d)) % 256 := by
        simp [hdr5InternalTag, Nat.toUInt8]
      have h256 : (240 + mchgWidthCode (mchgBytes tree d)) % 256 =
          240 + mchgWidthCode (mchgBytes tree d) := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_left rfl, ht, h256]
      omega
  have hmod16 : (hdr5Word (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree)
      (mchgNodeId tree d j)).toNat % 16 = mchgWidthCode (mchgBytes tree d) := by
    unfold hdr5Word
    have hlt64 : (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree).toNat +
        256 * (mchgNodeId tree d j % 2 ^ 32) < 2 ^ 64 := by
      have := UInt8.toNat_lt (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree); omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    omega
  refine ⟨hTag, hHdr, ?_⟩
  unfold ansWMchg
  rw [hHdr, ansW_entry4 c π L hs hq ht hk, ← lanesLabelMchg_digest hbwR.1 hbwR.2]
  unfold lanesLabelMchg mchgMask2Word mchgMaskWord
  rw [hmod16, wordLabelMchg2_eq_mask hbwV, wordLabelMchg_eq_mask hbwV]
  rfl

theorem mchgMeta_of_sortTag_hdr {q : ByteArray} {isInt : Bool} {tree d j : ℕ}
    (ht : tree < 3) (hd : if isInt then d < mchgTreeHt tree else d = mchgTreeHt tree)
    (hj : j < 2 ^ d)
    (hst : sortTagLen q.size = mchgSortTag isInt tree)
    (hhdr : mchgHdr5OfQuery q =
      hdr5Word (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree) (mchgNodeId tree d j)) :
    mchgMeta q = some (isInt, tree, d, j, mchgBytes tree d) := by
  have hsz : q.size = if isInt then 69 else mchgLeafBytes tree + 5 := by
    cases isInt
    · have h := (sortTagLen_eq_mchg (st := 2) (by decide) q.size).mp hst
      rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;>
        simpa [targetLenMchg, mchgLeafBytes] using h
    · have h := (sortTagLen_eq_mchg (st := 0) (by decide) q.size).mp hst
      simpa [targetLenMchg] using h
  have hsz_in : q.size = 69 ∨ q.size = 245 ∨ q.size = 261 ∨ q.size = 349 ∨
      q.size = 373 ∨ q.size = 501 ∨ q.size = 509 ∨ q.size = 645 := by
    rw [hsz]; cases isInt
    · rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
    · left; rfl
  have h5 : 5 ≤ q.size := by rcases hsz_in with h | h | h | h | h | h | h | h <;> omega
  have hds : q.data.size = q.size := ByteArray.size_data
  have hparts : ∃ tag nid, mchgHdr5Parts q = some (tag, nid) ∧ nid < 2 ^ 32 := by
    unfold mchgHdr5Parts; rw [dite_eq_left h5]
    refine ⟨_, _, rfl, ?_⟩
    unfold ofU32LE
    have h1 := UInt8.toNat_lt (q.data[q.data.size - 5 + 1]'(by omega))
    have h2 := UInt8.toNat_lt (q.data[q.data.size - 5 + 2]'(by omega))
    have h3 := UInt8.toNat_lt (q.data[q.data.size - 5 + 3]'(by omega))
    have h4 := UInt8.toNat_lt (q.data[q.data.size - 5 + 4]'(by omega))
    omega
  obtain ⟨tag, nid, hp, hnid⟩ := hparts
  unfold mchgHdr5OfQuery at hhdr
  rw [hp] at hhdr
  have hdH : d ≤ mchgTreeHt tree := by cases isInt <;> simp at hd <;> omega
  have hnid2 : mchgNodeId tree d j < 2 ^ 32 :=
    mchgNodeId_lt tree d j ht (le_trans hdH (mchgTreeHt_le26 ht)) hj
  have hval := congrArg BitVec.toNat hhdr
  simp only [hdr5Word, BitVec.toNat_ofNat] at hval
  have ht1 := UInt8.toNat_lt tag
  have ht2 := UInt8.toNat_lt (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree)
  rw [Nat.mod_eq_of_lt hnid, Nat.mod_eq_of_lt hnid2,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  have htagEq : tag = if isInt then hdr5InternalTag tree d else hdr5LeafTag tree :=
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      have htn : tag.toNat = (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree).toNat := by omega
      simpa only [UInt8.toNat] using htn))
  have hnidEq : nid = mchgNodeId tree d j := by omega
  subst htagEq; subst hnidEq
  have hp26 : 2 ^ d ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (le_trans hdH (mchgTreeHt_le26 ht))
  have hrem_lt : 2 ^ d + j < 2 ^ 29 := by omega
  have hdiv : mchgNodeId tree d j / 2 ^ 29 = tree := by unfold mchgNodeId; omega
  have hmod : mchgNodeId tree d j % 2 ^ 29 = 2 ^ d + j := by unfold mchgNodeId; omega
  have hpos : 1 ≤ 2 ^ d + j := by have := Nat.two_pow_pos d; omega
  have hlog : Nat.log 2 (2 ^ d + j) = d := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr (by rw [Nat.pow_succ]; omega))
    · exact (Nat.le_log_iff_pow_le (by omega) (by positivity)).mpr (by omega)
  unfold mchgMeta
  rw [ite_eq_left hsz_in, hp]
  dsimp only
  rw [hdiv, hmod, ite_eq_left ⟨ht, hpos⟩, hlog, Nat.add_sub_cancel_left, ite_eq_left ⟨hdH, hj⟩]
  cases isInt
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsz hd ⊢
    have hne69 : q.size ≠ 69 := by
      rw [hsz]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
    rw [ite_eq_right hne69, ite_eq_left ⟨hd, hsz, trivial⟩]
  · simp only [↓reduceIte] at hsz hd ⊢
    rw [ite_eq_left hsz, ite_eq_left ⟨hd, trivial⟩]

/-! ## 4. Dedicated MCHG registers, `tagPs`, `mchgMaskPs`, `loadHdrIR`, and `cmpIRT` -/

/-- Target `hdr5` word for MCHG lookup (`180`). -/ def rHdr : ℕ := 180
/-- Left entry `hdr5` word (`181`). -/ def rHa : ℕ := 181
/-- Right entry `hdr5` word (`182`). -/ def rHb : ℕ := 182
/-- Left entry `sortTagW` (`183`). -/ def rTa : ℕ := 183
/-- Right entry `sortTagW` (`184`). -/ def rTb : ℕ := 184
/-- Mask scratch for `mchgMaskPs` (`185`). -/ def rMkM : ℕ := 185
/-- Commit-freeze tape cutoff `posE4 pL L jSep` (`186`). -/ def crSep : ℕ := 186


/-- Branch-free 10-tag computation (`d := sortTagW(M[q]) ∈ {0..9}`, supports exact odd leaf tags `245, 261, 349, 373, 501, 509, 645`). -/
def tagPs (d q : ℕ) : List Prim :=
  [.const rKc 69, .op .eq rT1 q rKc, .const rKc 4, .op .mul rT2 rT1 rKc, .op .sub d rKc rT2,
   .const rKc 349, .op .eq rT1 q rKc, .const rKc 3, .op .mul rT2 rT1 rKc, .op .sub d d rT2,
   .const rKc 261, .op .eq rT1 q rKc, .const rKc 2, .op .mul rT2 rT1 rKc, .op .sub d d rT2,
   .const rKc 64, .op .eq rT1 q rKc,
   .const rKc 256, .op .eq rT2 q rKc, .op .or rT1 rT1 rT2,
   .const rKc 512, .op .eq rT2 q rKc, .op .or rT1 rT1 rT2,
   .const rKc 1024, .op .eq rT2 q rKc, .op .or rT1 rT1 rT2,
   .op .sub d d rT1,
   .const rKc 245, .op .eq rT1 q rKc, .const rKc 1, .op .mul rT2 rT1 rKc, .op .add d d rT2,
   .const rKc 373, .op .eq rT1 q rKc, .const rKc 2, .op .mul rT2 rT1 rKc, .op .add d d rT2,
   .const rKc 501, .op .eq rT1 q rKc, .const rKc 3, .op .mul rT2 rT1 rKc, .op .add d d rT2,
   .const rKc 645, .op .eq rT1 q rKc, .const rKc 4, .op .mul rT2 rT1 rKc, .op .add d d rT2,
   .const rKc 509, .op .eq rT1 q rKc, .const rKc 5, .op .mul rT2 rT1 rKc, .op .add d d rT2]

/-- Branch-free MCHG mask computation into `rMkM` (word 3) and `rV` (word 2) from `M[hdr].toNat % 16`. -/
def mchgMaskRegPs (hdr : ℕ) : List Prim :=
  [.const rKc 15, .op .and rT1 hdr rKc,
   .const rMkM (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF),
   .const rKc 1, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 1),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 2, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 2),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 3, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 3),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 4, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 4),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 5, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 5),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rV (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF),
   .const rKc 5, .op .eq rT2 rT1 rKc, .const rKc mchgSubMask2,
   .op .mul rT2 rT2 rKc, .op .sub rV rV rT2]

/-- Branch-free MCHG word-3 masking (`d := mchgMaskWord M[hdr] M[d]`). -/
def mchgMaskPs (d hdr : ℕ) : List Prim :=
  [.const rKc 15, .op .and rT1 hdr rKc,
   .const rMkM (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF),
   .const rKc 1, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 1),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 2, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 2),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 3, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 3),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 4, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 4),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .const rKc 5, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 5),
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .op .and d d rMkM]

/-- Branch-free MCHG word-2 masking (`d := mchgMask2Word M[hdr] M[d]`, 9 prims). -/
def mchgMask2Ps (d hdr : ℕ) : List Prim :=
  [.const rKc 15, .op .and rT1 hdr rKc,
   .const rMkM (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF),
   .const rKc 5, .op .eq rT2 rT1 rKc, .const rKc mchgSubMask2,
   .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2,
   .op .and d d rMkM]

private theorem wf_tagPs (d q : ℕ) (hd : 4 ≤ d) : WF (.blk (tagPs d q)) := by
  simp only [tagPs, WF, Prim.dst, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true, rKc, rT1, rT2]
  omega

private theorem nw_tagPs (d q r : ℕ) (h1 : r ≠ rKc) (h2 : r ≠ rT1) (h3 : r ≠ rT2) (h4 : r ≠ d) :
    ¬ Writes (.blk (tagPs d q)) r := by
  simp only [tagPs, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.exists_mem_cons,
    exists_eq_or_imp, exists_eq_left, or_false, not_or, not_false_eq_true, and_true]
  exact ⟨h1.symm, h2.symm, h1.symm, h3.symm, h4.symm, h1.symm, h2.symm, h1.symm, h3.symm, h4.symm,
    h1.symm, h2.symm, h1.symm, h3.symm, h4.symm, h1.symm, h2.symm, h1.symm, h3.symm, h2.symm,
    h1.symm, h3.symm, h2.symm, h1.symm, h3.symm, h2.symm, h4.symm,
    h1.symm, h2.symm, h1.symm, h3.symm, h4.symm, h1.symm, h2.symm, h1.symm, h3.symm, h4.symm,
    h1.symm, h2.symm, h1.symm, h3.symm, h4.symm, h1.symm, h2.symm, h1.symm, h3.symm, h4.symm,
    h1.symm, h2.symm, h1.symm, h3.symm, h4.symm⟩

private theorem wf_mchgMaskPs (d hdr : ℕ) (hd : 4 ≤ d) : WF (.blk (mchgMaskPs d hdr)) := by
  simp only [mchgMaskPs, WF, Prim.dst, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true, rKc, rT1, rT2, rMkM]
  omega

private theorem nw_mchgMaskPs (d hdr r : ℕ) (h1 : r ≠ rKc) (h2 : r ≠ rT1) (h3 : r ≠ rT2)
    (h4 : r ≠ rMkM) (h5 : r ≠ d) : ¬ Writes (.blk (mchgMaskPs d hdr)) r := by
  simp only [mchgMaskPs, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.exists_mem_cons,
    exists_eq_or_imp, exists_eq_left, or_false, not_or, not_false_eq_true, and_true]
  exact ⟨h1.symm, h2.symm, h4.symm, h1.symm, h3.symm, h1.symm, h3.symm, h4.symm,
    h1.symm, h3.symm, h1.symm, h3.symm, h4.symm, h1.symm, h3.symm, h1.symm, h3.symm, h4.symm,
    h1.symm, h3.symm, h1.symm, h3.symm, h4.symm, h1.symm, h3.symm, h1.symm, h3.symm, h4.symm, h5.symm⟩

private theorem wf_mchgMask2Ps (d hdr : ℕ) (hd : 4 ≤ d) : WF (.blk (mchgMask2Ps d hdr)) := by
  simp only [mchgMask2Ps, WF, Prim.dst, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true, rKc, rT1, rT2, rMkM]
  omega

private theorem nw_mchgMask2Ps (d hdr r : ℕ) (h1 : r ≠ rKc) (h2 : r ≠ rT1) (h3 : r ≠ rT2)
    (h4 : r ≠ rMkM) (h5 : r ≠ d) : ¬ Writes (.blk (mchgMask2Ps d hdr)) r := by
  simp only [mchgMask2Ps, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, List.exists_mem_cons,
    exists_eq_or_imp, exists_eq_left, or_false, not_or, not_false_eq_true, and_true]
  exact ⟨h1.symm, h2.symm, h4.symm, h1.symm, h3.symm, h1.symm, h3.symm, h4.symm, h5.symm⟩

private theorem word_eq_of_toNat {v : Word} {n : ℕ} (hn : n < 2 ^ 64) (h : v.toNat = n) :
    v = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change v.toNat = (toWord n).toNat
  rw [h, toNat_toWord hn]

private theorem tagVal_eq (v : Word) :
    let d1 := XOp.sub.eval 4 (XOp.mul.eval (XOp.eq.eval v 69) 4)
    let d2 := XOp.sub.eval d1 (XOp.mul.eval (XOp.eq.eval v 349) 3)
    let d3 := XOp.sub.eval d2 (XOp.mul.eval (XOp.eq.eval v 261) 2)
    let i3 := XOp.or.eval (XOp.or.eval (XOp.or.eval (XOp.eq.eval v 64) (XOp.eq.eval v 256)) (XOp.eq.eval v 512)) (XOp.eq.eval v 1024)
    let d4 := XOp.sub.eval d3 i3
    let d5 := XOp.add.eval d4 (XOp.mul.eval (XOp.eq.eval v 245) 1)
    let d6 := XOp.add.eval d5 (XOp.mul.eval (XOp.eq.eval v 373) 2)
    let d7 := XOp.add.eval d6 (XOp.mul.eval (XOp.eq.eval v 501) 3)
    let d8 := XOp.add.eval d7 (XOp.mul.eval (XOp.eq.eval v 645) 4)
    XOp.add.eval d8 (XOp.mul.eval (XOp.eq.eval v 509) 5) = sortTagW v := by
  dsimp only
  by_cases h69 : v = 69; · subst h69; decide
  by_cases h349 : v = 349; · subst h349; decide
  by_cases h261 : v = 261; · subst h261; decide
  by_cases h64 : v = 64; · subst h64; decide
  by_cases h256 : v = 256; · subst h256; decide
  by_cases h512 : v = 512; · subst h512; decide
  by_cases h1024 : v = 1024; · subst h1024; decide
  by_cases h245 : v = 245; · subst h245; decide
  by_cases h373 : v = 373; · subst h373; decide
  by_cases h501 : v = 501; · subst h501; decide
  by_cases h645 : v = 645; · subst h645; decide
  by_cases h509 : v = 509; · subst h509; decide
  have n69 : v.toNat ≠ 69 := fun h => h69 (word_eq_of_toNat (by decide) h)
  have n349 : v.toNat ≠ 349 := fun h => h349 (word_eq_of_toNat (by decide) h)
  have n261 : v.toNat ≠ 261 := fun h => h261 (word_eq_of_toNat (by decide) h)
  have n64 : v.toNat ≠ 64 := fun h => h64 (word_eq_of_toNat (by decide) h)
  have n256 : v.toNat ≠ 256 := fun h => h256 (word_eq_of_toNat (by decide) h)
  have n512 : v.toNat ≠ 512 := fun h => h512 (word_eq_of_toNat (by decide) h)
  have n1024 : v.toNat ≠ 1024 := fun h => h1024 (word_eq_of_toNat (by decide) h)
  have n245 : v.toNat ≠ 245 := fun h => h245 (word_eq_of_toNat (by decide) h)
  have n373 : v.toNat ≠ 373 := fun h => h373 (word_eq_of_toNat (by decide) h)
  have n501 : v.toNat ≠ 501 := fun h => h501 (word_eq_of_toNat (by decide) h)
  have n645 : v.toNat ≠ 645 := fun h => h645 (word_eq_of_toNat (by decide) h)
  have n509 : v.toNat ≠ 509 := fun h => h509 (word_eq_of_toNat (by decide) h)
  simp only [XOp.eval, h69, h349, h261, h64, h256, h512, h1024, h245, h373, h501, h645, h509, ↓reduceIte,
    sortTagW, sortTagLen, n69, n349, n261, n64, n256, n512, n1024, n245, n373, n501, n645, n509, or_self]
  decide

private theorem maskRegVal_eq (hdr : Word) :
    let nib := XOp.and.eval hdr 15
    let m0 : Word := BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
    let m1 := XOp.sub.eval m0 (XOp.mul.eval (XOp.eq.eval nib 1) (mchgSubMask3 1))
    let m2 := XOp.sub.eval m1 (XOp.mul.eval (XOp.eq.eval nib 2) (mchgSubMask3 2))
    let m3 := XOp.sub.eval m2 (XOp.mul.eval (XOp.eq.eval nib 3) (mchgSubMask3 3))
    let m4 := XOp.sub.eval m3 (XOp.mul.eval (XOp.eq.eval nib 4) (mchgSubMask3 4))
    let m5 := XOp.sub.eval m4 (XOp.mul.eval (XOp.eq.eval nib 5) (mchgSubMask3 5))
    m5 = mchgMask64 (hdr.toNat % 16) := by
  have hnib : (XOp.and.eval hdr 15).toNat = hdr.toNat % 16 := by
    simp only [XOp.eval, BitVec.toNat_and]
    rw [show (15 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : hdr.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have heqW : XOp.and.eval hdr 15 = BitVec.ofNat 64 (hdr.toNat % 16) :=
    word_eq_of_toNat (by omega) hnib
  dsimp only
  rw [heqW]
  generalize hdr.toNat % 16 = k at hlt ⊢
  interval_cases k <;> decide

private theorem maskReg2Val_eq (hdr : Word) :
    let nib := XOp.and.eval hdr 15
    let m0 : Word := BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
    XOp.sub.eval m0 (XOp.mul.eval (XOp.eq.eval nib 5) mchgSubMask2) =
      mchgMask2_64 (hdr.toNat % 16) := by
  have hnib : (XOp.and.eval hdr 15).toNat = hdr.toNat % 16 := by
    simp only [XOp.eval, BitVec.toNat_and]
    rw [show (15 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : hdr.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have heqW : XOp.and.eval hdr 15 = BitVec.ofNat 64 (hdr.toNat % 16) :=
    word_eq_of_toNat (by omega) hnib
  dsimp only
  rw [heqW]
  generalize hdr.toNat % 16 = k at hlt ⊢
  interval_cases k <;> decide

private theorem maskVal_eq (hdr a3 : Word) :
    let nib := XOp.and.eval hdr 15
    let m0 : Word := BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
    let m1 := XOp.sub.eval m0 (XOp.mul.eval (XOp.eq.eval nib 1) (mchgSubMask3 1))
    let m2 := XOp.sub.eval m1 (XOp.mul.eval (XOp.eq.eval nib 2) (mchgSubMask3 2))
    let m3 := XOp.sub.eval m2 (XOp.mul.eval (XOp.eq.eval nib 3) (mchgSubMask3 3))
    let m4 := XOp.sub.eval m3 (XOp.mul.eval (XOp.eq.eval nib 4) (mchgSubMask3 4))
    let m5 := XOp.sub.eval m4 (XOp.mul.eval (XOp.eq.eval nib 5) (mchgSubMask3 5))
    XOp.and.eval a3 m5 = mchgMaskWord hdr a3 := by
  dsimp only [mchgMaskWord]
  have h := maskRegVal_eq hdr
  dsimp only at h
  rw [h]; rfl

private theorem mask2Val_eq (hdr a2 : Word) :
    let nib := XOp.and.eval hdr 15
    let m0 : Word := BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
    let m5 := XOp.sub.eval m0 (XOp.mul.eval (XOp.eq.eval nib 5) mchgSubMask2)
    XOp.and.eval a2 m5 = mchgMask2Word hdr a2 := by
  dsimp only [mchgMask2Word]
  have h := maskReg2Val_eq hdr
  dsimp only at h
  rw [h]; rfl

private theorem semXIR_blk_M (I : Array Word) (ps : List Prim) (s : St) :
    (semXIR I (.blk ps) s).M = runPrims ps s.M := rfl

private theorem bW_or (a b : Bool) : XOp.or.eval (bW a) (bW b) = bW (a || b) := by
  cases a <;> cases b <;> decide

private theorem runPrims_append (a b : List Prim) (M : Mem) :
    runPrims (a ++ b) M = runPrims b (runPrims a M) :=
  List.foldl_append

private theorem tagSubStep_sem (M : Mem) (hs : regs ≤ M.size) (d : ℕ) (hd : d < regs)
    (h1 : d ≠ rKc) (h2 : d ≠ rT1) (h3 : d ≠ rT2) (h4 : d ≠ rQL) (c k : Word) :
    (runPrims [.const rKc c, .op .eq rT1 rQL rKc, .const rKc k, .op .mul rT2 rT1 rKc, .op .sub d d rT2] M).size = M.size ∧
    Lvm.X.rd (runPrims [.const rKc c, .op .eq rT1 rQL rKc, .const rKc k, .op .mul rT2 rT1 rKc, .op .sub d d rT2] M) rQL = Lvm.X.rd M rQL ∧
    Lvm.X.rd (runPrims [.const rKc c, .op .eq rT1 rQL rKc, .const rKc k, .op .mul rT2 rT1 rKc, .op .sub d d rT2] M) d =
      XOp.sub.eval (Lvm.X.rd M d) (XOp.mul.eval (XOp.eq.eval (Lvm.X.rd M rQL) c) k) := by
  simp only [regs] at hs hd
  have hKc : rKc < M.size := by unfold rKc; omega
  have hT1 : rT1 < M.size := by unfold rT1; omega
  have hT2 : rT2 < M.size := by unfold rT2; omega
  have hD : d < M.size := by omega
  refine ⟨by simp [runPrims, Prim.run], ?_, ?_⟩
  · simp only [runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  · simp only [runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]

private theorem tagAddStep_sem (M : Mem) (hs : regs ≤ M.size) (d : ℕ) (hd : d < regs)
    (h1 : d ≠ rKc) (h2 : d ≠ rT1) (h3 : d ≠ rT2) (h4 : d ≠ rQL) (c k : Word) :
    (runPrims [.const rKc c, .op .eq rT1 rQL rKc, .const rKc k, .op .mul rT2 rT1 rKc, .op .add d d rT2] M).size = M.size ∧
    Lvm.X.rd (runPrims [.const rKc c, .op .eq rT1 rQL rKc, .const rKc k, .op .mul rT2 rT1 rKc, .op .add d d rT2] M) rQL = Lvm.X.rd M rQL ∧
    Lvm.X.rd (runPrims [.const rKc c, .op .eq rT1 rQL rKc, .const rKc k, .op .mul rT2 rT1 rKc, .op .add d d rT2] M) d =
      XOp.add.eval (Lvm.X.rd M d) (XOp.mul.eval (XOp.eq.eval (Lvm.X.rd M rQL) c) k) := by
  simp only [regs] at hs hd
  have hKc : rKc < M.size := by unfold rKc; omega
  have hT1 : rT1 < M.size := by unfold rT1; omega
  have hT2 : rT2 < M.size := by unfold rT2; omega
  have hD : d < M.size := by omega
  refine ⟨by simp [runPrims, Prim.run], ?_, ?_⟩
  · simp only [runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  · simp only [runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]

private theorem tagPs_sem (I : Array Word) (s : St) (hM : Inv s.M) {d : ℕ}
    (hd : d = rTa ∨ d = rTb ∨ d = rKa) :
    Lvm.X.rd (semXIR I (.blk (tagPs d rQL)) s).M d = sortTagW (Lvm.X.rd s.M rQL) := by
  have hd_lt : d < regs := by rcases hd with rfl | rfl | rfl <;> decide
  have h1 : d ≠ rKc := by rcases hd with rfl | rfl | rfl <;> decide
  have h2 : d ≠ rT1 := by rcases hd with rfl | rfl | rfl <;> decide
  have h3 : d ≠ rT2 := by rcases hd with rfl | rfl | rfl <;> decide
  have h4 : d ≠ rQL := by rcases hd with rfl | rfl | rfl <;> decide
  have hs := hM.1
  let c1 : List Prim := [.const rKc 69, .op .eq rT1 rQL rKc, .const rKc 4, .op .mul rT2 rT1 rKc, .op .sub d rKc rT2]
  let c2 : List Prim := [.const rKc 349, .op .eq rT1 rQL rKc, .const rKc 3, .op .mul rT2 rT1 rKc, .op .sub d d rT2]
  let c3 : List Prim := [.const rKc 261, .op .eq rT1 rQL rKc, .const rKc 2, .op .mul rT2 rT1 rKc, .op .sub d d rT2]
  let c4 : List Prim := [.const rKc 64, .op .eq rT1 rQL rKc, .const rKc 256, .op .eq rT2 rQL rKc, .op .or rT1 rT1 rT2]
  let c5 : List Prim := [.const rKc 512, .op .eq rT2 rQL rKc, .op .or rT1 rT1 rT2,
    .const rKc 1024, .op .eq rT2 rQL rKc, .op .or rT1 rT1 rT2, .op .sub d d rT1]
  let c6 : List Prim := [.const rKc 245, .op .eq rT1 rQL rKc, .const rKc 1, .op .mul rT2 rT1 rKc, .op .add d d rT2]
  let c7 : List Prim := [.const rKc 373, .op .eq rT1 rQL rKc, .const rKc 2, .op .mul rT2 rT1 rKc, .op .add d d rT2]
  let c8 : List Prim := [.const rKc 501, .op .eq rT1 rQL rKc, .const rKc 3, .op .mul rT2 rT1 rKc, .op .add d d rT2]
  let c9 : List Prim := [.const rKc 645, .op .eq rT1 rQL rKc, .const rKc 4, .op .mul rT2 rT1 rKc, .op .add d d rT2]
  let c10 : List Prim := [.const rKc 509, .op .eq rT1 rQL rKc, .const rKc 5, .op .mul rT2 rT1 rKc, .op .add d d rT2]
  have hsplit : tagPs d rQL = c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 := rfl
  rw [semXIR_blk_M, hsplit, runPrims_append, runPrims_append, runPrims_append, runPrims_append,
    runPrims_append, runPrims_append, runPrims_append, runPrims_append, runPrims_append]
  set v := Lvm.X.rd s.M rQL
  have hM1 : (runPrims c1 s.M).size = s.M.size ∧ Lvm.X.rd (runPrims c1 s.M) rQL = v ∧
      Lvm.X.rd (runPrims c1 s.M) d = XOp.sub.eval 4 (XOp.mul.eval (XOp.eq.eval v 69) 4) := by
    simp only [regs] at hs hd_lt
    have hKc : rKc < s.M.size := by unfold rKc; omega
    have hT1 : rT1 < s.M.size := by unfold rT1; omega
    have hT2 : rT2 < s.M.size := by unfold rT2; omega
    have hD : d < s.M.size := by omega
    refine ⟨by simp [c1, runPrims, Prim.run], ?_, ?_⟩
    · simp only [c1, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
    · simp only [c1, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
  generalize runPrims c1 s.M = M1 at hM1 ⊢
  have hM2 : (runPrims c2 M1).size = M1.size ∧ Lvm.X.rd (runPrims c2 M1) rQL = v ∧
      Lvm.X.rd (runPrims c2 M1) d = XOp.sub.eval (XOp.sub.eval 4 (XOp.mul.eval (XOp.eq.eval v 69) 4)) (XOp.mul.eval (XOp.eq.eval v 349) 3) := by
    have h := tagSubStep_sem M1 (by rw [hM1.1]; exact hs) d hd_lt h1 h2 h3 h4 349 3
    rw [hM1.2.1, hM1.2.2] at h; exact h
  generalize runPrims c2 M1 = M2 at hM2 ⊢
  have hM3 : (runPrims c3 M2).size = M2.size ∧ Lvm.X.rd (runPrims c3 M2) rQL = v ∧
      Lvm.X.rd (runPrims c3 M2) d =
        XOp.sub.eval (XOp.sub.eval (XOp.sub.eval 4 (XOp.mul.eval (XOp.eq.eval v 69) 4)) (XOp.mul.eval (XOp.eq.eval v 349) 3))
          (XOp.mul.eval (XOp.eq.eval v 261) 2) := by
    have h := tagSubStep_sem M2 (by rw [hM2.1, hM1.1]; exact hs) d hd_lt h1 h2 h3 h4 261 2
    rw [hM2.2.1, hM2.2.2] at h; exact h
  generalize runPrims c3 M2 = M3 at hM3 ⊢
  have hs3 : regs ≤ M3.size := by rw [hM3.1, hM2.1, hM1.1]; exact hs
  have hM4 : (runPrims c4 M3).size = M3.size ∧ Lvm.X.rd (runPrims c4 M3) rQL = v ∧
      Lvm.X.rd (runPrims c4 M3) d = Lvm.X.rd M3 d ∧
      Lvm.X.rd (runPrims c4 M3) rT1 = XOp.or.eval (XOp.eq.eval v 64) (XOp.eq.eval v 256) := by
    simp only [regs] at hs3 hd_lt
    have hKc : rKc < M3.size := by unfold rKc; omega
    have hT1 : rT1 < M3.size := by unfold rT1; omega
    have hT2 : rT2 < M3.size := by unfold rT2; omega
    refine ⟨by simp [c4, runPrims, Prim.run], ?_, ?_, ?_⟩
    · simp only [c4, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; exact hM3.2.1
    · simp only [c4, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
    · simp only [c4, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rw [hM3.2.1]
  rw [hM3.2.2] at hM4
  generalize runPrims c4 M3 = M4 at hM4 ⊢
  have hs4 : regs ≤ M4.size := by rw [hM4.1]; exact hs3
  have hM5 : (runPrims c5 M4).size = M4.size ∧ Lvm.X.rd (runPrims c5 M4) rQL = v ∧
      Lvm.X.rd (runPrims c5 M4) d =
        XOp.sub.eval (XOp.sub.eval (XOp.sub.eval (XOp.sub.eval 4 (XOp.mul.eval (XOp.eq.eval v 69) 4)) (XOp.mul.eval (XOp.eq.eval v 349) 3))
          (XOp.mul.eval (XOp.eq.eval v 261) 2))
          (XOp.or.eval (XOp.or.eval (XOp.or.eval (XOp.eq.eval v 64) (XOp.eq.eval v 256)) (XOp.eq.eval v 512)) (XOp.eq.eval v 1024)) := by
    simp only [regs] at hs4 hd_lt
    have hKc : rKc < M4.size := by unfold rKc; omega
    have hT1 : rT1 < M4.size := by unfold rT1; omega
    have hT2 : rT2 < M4.size := by unfold rT2; omega
    have hD : d < M4.size := by omega
    refine ⟨by simp [c5, runPrims, Prim.run], ?_, ?_⟩
    · simp only [c5, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; exact hM4.2.1
    · simp only [c5, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
      rw [hM4.2.1, hM4.2.2.1, hM4.2.2.2]
  generalize runPrims c5 M4 = M5 at hM5 ⊢
  have hs5 : regs ≤ M5.size := by rw [hM5.1]; exact hs4
  have hM6 := tagAddStep_sem M5 hs5 d hd_lt h1 h2 h3 h4 245 1
  rw [hM5.2.1, hM5.2.2] at hM6
  generalize runPrims c6 M5 = M6 at hM6 ⊢
  have hs6 : regs ≤ M6.size := by rw [hM6.1]; exact hs5
  have hM7 := tagAddStep_sem M6 hs6 d hd_lt h1 h2 h3 h4 373 2
  rw [hM6.2.1, hM6.2.2] at hM7
  generalize runPrims c7 M6 = M7 at hM7 ⊢
  have hs7 : regs ≤ M7.size := by rw [hM7.1]; exact hs6
  have hM8 := tagAddStep_sem M7 hs7 d hd_lt h1 h2 h3 h4 501 3
  rw [hM7.2.1, hM7.2.2] at hM8
  generalize runPrims c8 M7 = M8 at hM8 ⊢
  have hs8 : regs ≤ M8.size := by rw [hM8.1]; exact hs7
  have hM9 := tagAddStep_sem M8 hs8 d hd_lt h1 h2 h3 h4 645 4
  rw [hM8.2.1, hM8.2.2] at hM9
  generalize runPrims c9 M8 = M9 at hM9 ⊢
  have hs9 : regs ≤ M9.size := by rw [hM9.1]; exact hs8
  have hM10 := tagAddStep_sem M9 hs9 d hd_lt h1 h2 h3 h4 509 5
  rw [hM9.2.1, hM9.2.2] at hM10
  exact hM10.2.2.trans (tagVal_eq v)

private theorem maskStep_sem (M : Mem) (hs : regs ≤ M.size) (d : ℕ)
    (h1 : d ≠ rKc) (h2 : d ≠ rT2) (h3 : d ≠ rMkM) (k m : Word) :
    (runPrims [.const rKc k, .op .eq rT2 rT1 rKc, .const rKc m, .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2] M).size = M.size ∧
    Lvm.X.rd (runPrims [.const rKc k, .op .eq rT2 rT1 rKc, .const rKc m, .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2] M) rT1 = Lvm.X.rd M rT1 ∧
    Lvm.X.rd (runPrims [.const rKc k, .op .eq rT2 rT1 rKc, .const rKc m, .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2] M) d = Lvm.X.rd M d ∧
    Lvm.X.rd (runPrims [.const rKc k, .op .eq rT2 rT1 rKc, .const rKc m, .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2] M) rMkM =
      XOp.sub.eval (Lvm.X.rd M rMkM) (XOp.mul.eval (XOp.eq.eval (Lvm.X.rd M rT1) k) m) := by
  simp only [regs] at hs
  have hKc : rKc < M.size := by unfold rKc; omega
  have hT2 : rT2 < M.size := by unfold rT2; omega
  have hMk : rMkM < M.size := by unfold rMkM; omega
  refine ⟨by simp [runPrims, Prim.run], ?_, ?_, ?_⟩
  · simp only [runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  · simp only [runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  · simp only [runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]

private theorem mchgMaskPs_sem (I : Array Word) (s : St) (hM : Inv s.M) {d hdr : ℕ}
    (hd : d = rKa ∨ d = rKb) (hh : hdr = rHa ∨ hdr = rHb) :
    Lvm.X.rd (semXIR I (.blk (mchgMaskPs d hdr)) s).M d = mchgMaskWord (Lvm.X.rd s.M hdr) (Lvm.X.rd s.M d) := by
  have hd_lt : d < regs := by rcases hd with rfl | rfl <;> decide
  have h1 : d ≠ rKc := by rcases hd with rfl | rfl <;> decide
  have h2 : d ≠ rT1 := by rcases hd with rfl | rfl <;> decide
  have h3 : d ≠ rT2 := by rcases hd with rfl | rfl <;> decide
  have h4 : d ≠ rMkM := by rcases hd with rfl | rfl <;> decide
  have hh1 : rKc ≠ hdr := by rcases hh with rfl | rfl <;> decide
  have hs := hM.1
  let p0 : List Prim := [.const rKc 15, .op .and rT1 hdr rKc, .const rMkM (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF)]
  let p1 : List Prim := [.const rKc 1, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 1),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p2 : List Prim := [.const rKc 2, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 2),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p3 : List Prim := [.const rKc 3, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 3),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p4 : List Prim := [.const rKc 4, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 4),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p5 : List Prim := [.const rKc 5, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 5),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p6 : List Prim := [.op .and d d rMkM]
  have hsplit : mchgMaskPs d hdr = p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 := rfl
  rw [semXIR_blk_M, hsplit, runPrims_append, runPrims_append, runPrims_append, runPrims_append, runPrims_append, runPrims_append]
  set vh := Lvm.X.rd s.M hdr
  set vd := Lvm.X.rd s.M d
  have hM0 : (runPrims p0 s.M).size = s.M.size ∧ Lvm.X.rd (runPrims p0 s.M) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p0 s.M) d = vd ∧ Lvm.X.rd (runPrims p0 s.M) rMkM = BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF := by
    simp only [regs] at hs
    have hKc : rKc < s.M.size := by unfold rKc; omega
    have hT1 : rT1 < s.M.size := by unfold rT1; omega
    have hMk : rMkM < s.M.size := by unfold rMkM; omega
    refine ⟨by simp [p0, runPrims, Prim.run], ?_, ?_, ?_⟩
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  generalize runPrims p0 s.M = M0 at hM0 ⊢
  have hM1 : (runPrims p1 M0).size = M0.size ∧ Lvm.X.rd (runPrims p1 M0) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p1 M0) d = vd ∧
      Lvm.X.rd (runPrims p1 M0) rMkM = XOp.sub.eval (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF)
        (XOp.mul.eval (XOp.eq.eval (XOp.and.eval vh 15) 1) (mchgSubMask3 1)) := by
    have h := maskStep_sem M0 (by rw [hM0.1]; exact hs) d h1 h3 h4 1 (mchgSubMask3 1)
    rw [hM0.2.1, hM0.2.2.1, hM0.2.2.2] at h; exact h
  generalize runPrims p1 M0 = M1 at hM1 ⊢
  have hM2 : (runPrims p2 M1).size = M1.size ∧ Lvm.X.rd (runPrims p2 M1) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p2 M1) d = vd ∧
      Lvm.X.rd (runPrims p2 M1) rMkM = XOp.sub.eval (Lvm.X.rd M1 rMkM)
        (XOp.mul.eval (XOp.eq.eval (XOp.and.eval vh 15) 2) (mchgSubMask3 2)) := by
    have h := maskStep_sem M1 (by rw [hM1.1, hM0.1]; exact hs) d h1 h3 h4 2 (mchgSubMask3 2)
    rw [hM1.2.1, hM1.2.2.1] at h; exact h
  rw [hM1.2.2.2] at hM2
  generalize runPrims p2 M1 = M2 at hM2 ⊢
  have hM3 : (runPrims p3 M2).size = M2.size ∧ Lvm.X.rd (runPrims p3 M2) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p3 M2) d = vd ∧
      Lvm.X.rd (runPrims p3 M2) rMkM = XOp.sub.eval (Lvm.X.rd M2 rMkM)
        (XOp.mul.eval (XOp.eq.eval (XOp.and.eval vh 15) 3) (mchgSubMask3 3)) := by
    have h := maskStep_sem M2 (by rw [hM2.1, hM1.1, hM0.1]; exact hs) d h1 h3 h4 3 (mchgSubMask3 3)
    rw [hM2.2.1, hM2.2.2.1] at h; exact h
  rw [hM2.2.2.2] at hM3
  generalize runPrims p3 M2 = M3 at hM3 ⊢
  have hM4 : (runPrims p4 M3).size = M3.size ∧ Lvm.X.rd (runPrims p4 M3) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p4 M3) d = vd ∧
      Lvm.X.rd (runPrims p4 M3) rMkM = XOp.sub.eval (Lvm.X.rd M3 rMkM)
        (XOp.mul.eval (XOp.eq.eval (XOp.and.eval vh 15) 4) (mchgSubMask3 4)) := by
    have h := maskStep_sem M3 (by rw [hM3.1, hM2.1, hM1.1, hM0.1]; exact hs) d h1 h3 h4 4 (mchgSubMask3 4)
    rw [hM3.2.1, hM3.2.2.1] at h; exact h
  rw [hM3.2.2.2] at hM4
  generalize runPrims p4 M3 = M4 at hM4 ⊢
  have hM5 : (runPrims p5 M4).size = M4.size ∧ Lvm.X.rd (runPrims p5 M4) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p5 M4) d = vd ∧
      Lvm.X.rd (runPrims p5 M4) rMkM = XOp.sub.eval (Lvm.X.rd M4 rMkM)
        (XOp.mul.eval (XOp.eq.eval (XOp.and.eval vh 15) 5) (mchgSubMask3 5)) := by
    have h := maskStep_sem M4 (by rw [hM4.1, hM3.1, hM2.1, hM1.1, hM0.1]; exact hs) d h1 h3 h4 5 (mchgSubMask3 5)
    rw [hM4.2.1, hM4.2.2.1] at h; exact h
  rw [hM4.2.2.2] at hM5
  generalize runPrims p5 M4 = M5 at hM5 ⊢
  have hD5 : d < M5.size := by simp only [regs] at hs hd_lt; omega
  simp only [p6, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, rd_set_self hD5, hM5.2.2.1, hM5.2.2.2]
  exact maskVal_eq vh vd

private theorem mchgMask2Ps_sem (I : Array Word) (s : St) (hM : Inv s.M) {d hdr : ℕ}
    (hd : d = rKa ∨ d = rKb) (hh : hdr = rHa ∨ hdr = rHb) :
    Lvm.X.rd (semXIR I (.blk (mchgMask2Ps d hdr)) s).M d = mchgMask2Word (Lvm.X.rd s.M hdr) (Lvm.X.rd s.M d) := by
  have hd_lt : d < regs := by rcases hd with rfl | rfl <;> decide
  have h1 : d ≠ rKc := by rcases hd with rfl | rfl <;> decide
  have h2 : d ≠ rT1 := by rcases hd with rfl | rfl <;> decide
  have h3 : d ≠ rT2 := by rcases hd with rfl | rfl <;> decide
  have h4 : d ≠ rMkM := by rcases hd with rfl | rfl <;> decide
  have hh1 : rKc ≠ hdr := by rcases hh with rfl | rfl <;> decide
  have hs := hM.1
  let p0 : List Prim := [.const rKc 15, .op .and rT1 hdr rKc, .const rMkM (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF)]
  let p5 : List Prim := [.const rKc 5, .op .eq rT2 rT1 rKc, .const rKc mchgSubMask2,
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p6 : List Prim := [.op .and d d rMkM]
  have hsplit : mchgMask2Ps d hdr = p0 ++ p5 ++ p6 := rfl
  rw [semXIR_blk_M, hsplit, runPrims_append, runPrims_append]
  set vh := Lvm.X.rd s.M hdr
  set vd := Lvm.X.rd s.M d
  have hM0 : (runPrims p0 s.M).size = s.M.size ∧ Lvm.X.rd (runPrims p0 s.M) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p0 s.M) d = vd ∧ Lvm.X.rd (runPrims p0 s.M) rMkM = BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF := by
    simp only [regs] at hs
    have hKc : rKc < s.M.size := by unfold rKc; omega
    have hT1 : rT1 < s.M.size := by unfold rT1; omega
    have hMk : rMkM < s.M.size := by unfold rMkM; omega
    refine ⟨by simp [p0, runPrims, Prim.run], ?_, ?_, ?_⟩
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  generalize runPrims p0 s.M = M0 at hM0 ⊢
  have hM5 : (runPrims p5 M0).size = M0.size ∧ Lvm.X.rd (runPrims p5 M0) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p5 M0) d = vd ∧
      Lvm.X.rd (runPrims p5 M0) rMkM = XOp.sub.eval (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF)
        (XOp.mul.eval (XOp.eq.eval (XOp.and.eval vh 15) 5) mchgSubMask2) := by
    have h := maskStep_sem M0 (by rw [hM0.1]; exact hs) d h1 h3 h4 5 mchgSubMask2
    rw [hM0.2.1, hM0.2.2.1, hM0.2.2.2] at h; exact h
  generalize runPrims p5 M0 = M5 at hM5 ⊢
  have hD5 : d < M5.size := by simp only [regs] at hs hd_lt; omega
  simp only [p6, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, rd_set_self hD5, hM5.2.2.1, hM5.2.2.2]
  exact mask2Val_eq vh vd

private theorem mchgMaskRegPs_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s).M rMkM = mchgMask64 ((Lvm.X.rd s.M rHdr).toNat % 16) ∧
    Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s).M rV = mchgMask2_64 ((Lvm.X.rd s.M rHdr).toNat % 16) := by
  have hs := hM.1
  let p0 : List Prim := [.const rKc 15, .op .and rT1 rHdr rKc, .const rMkM (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF)]
  let p1 : List Prim := [.const rKc 1, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 1),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p2 : List Prim := [.const rKc 2, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 2),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p3 : List Prim := [.const rKc 3, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 3),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p4 : List Prim := [.const rKc 4, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 4),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p5 : List Prim := [.const rKc 5, .op .eq rT2 rT1 rKc, .const rKc (mchgSubMask3 5),
    .op .mul rT2 rT2 rKc, .op .sub rMkM rMkM rT2]
  let p6 : List Prim := [.const rV (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF),
    .const rKc 5, .op .eq rT2 rT1 rKc, .const rKc mchgSubMask2,
    .op .mul rT2 rT2 rKc, .op .sub rV rV rT2]
  have hsplit : mchgMaskRegPs rHdr = p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 := rfl
  rw [semXIR_blk_M, hsplit, runPrims_append, runPrims_append, runPrims_append, runPrims_append, runPrims_append, runPrims_append]
  set vh := Lvm.X.rd s.M rHdr
  have hM0 : (runPrims p0 s.M).size = s.M.size ∧ Lvm.X.rd (runPrims p0 s.M) rT1 = XOp.and.eval vh 15 ∧
      Lvm.X.rd (runPrims p0 s.M) rHdr = vh ∧ Lvm.X.rd (runPrims p0 s.M) rMkM = BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF := by
    simp only [regs] at hs
    have hKc : rKc < s.M.size := by unfold rKc; omega
    have hT1 : rT1 < s.M.size := by unfold rT1; omega
    have hMk : rMkM < s.M.size := by unfold rMkM; omega
    refine ⟨by simp [p0, runPrims, Prim.run], ?_, ?_, ?_⟩
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
    · simp only [p0, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  generalize runPrims p0 s.M = M0 at hM0 ⊢
  have hM1 := maskStep_sem M0 (by rw [hM0.1]; exact hs) rHdr (by decide) (by decide) (by decide) 1 (mchgSubMask3 1)
  rw [hM0.2.1, hM0.2.2.1, hM0.2.2.2] at hM1
  generalize runPrims p1 M0 = M1 at hM1 ⊢
  have hM2 := maskStep_sem M1 (by rw [hM1.1, hM0.1]; exact hs) rHdr (by decide) (by decide) (by decide) 2 (mchgSubMask3 2)
  rw [hM1.2.1, hM1.2.2.1, hM1.2.2.2] at hM2
  generalize runPrims p2 M1 = M2 at hM2 ⊢
  have hM3 := maskStep_sem M2 (by rw [hM2.1, hM1.1, hM0.1]; exact hs) rHdr (by decide) (by decide) (by decide) 3 (mchgSubMask3 3)
  rw [hM2.2.1, hM2.2.2.1, hM2.2.2.2] at hM3
  generalize runPrims p3 M2 = M3 at hM3 ⊢
  have hM4 := maskStep_sem M3 (by rw [hM3.1, hM2.1, hM1.1, hM0.1]; exact hs) rHdr (by decide) (by decide) (by decide) 4 (mchgSubMask3 4)
  rw [hM3.2.1, hM3.2.2.1, hM3.2.2.2] at hM4
  generalize runPrims p4 M3 = M4 at hM4 ⊢
  have hM5 := maskStep_sem M4 (by rw [hM4.1, hM3.1, hM2.1, hM1.1, hM0.1]; exact hs) rHdr (by decide) (by decide) (by decide) 5 (mchgSubMask3 5)
  rw [hM4.2.1, hM4.2.2.1, hM4.2.2.2] at hM5
  generalize runPrims p5 M4 = M5 at hM5 ⊢
  have hs5 : regs ≤ M5.size := by rw [hM5.1, hM4.1, hM3.1, hM2.1, hM1.1, hM0.1]; exact hs
  simp only [regs] at hs5
  have hKc : rKc < M5.size := by unfold rKc; omega
  have hT2 : rT2 < M5.size := by unfold rT2; omega
  have hV : rV < M5.size := by unfold rV; omega
  refine ⟨?_, ?_⟩
  · simp only [p6, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rV]); omega)) only [rd_set_self, rd_set_ne]
    rw [hM5.2.2.2]; exact maskRegVal_eq vh
  · simp only [p6, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rV]); omega)) only [rd_set_self, rd_set_ne]
    rw [hM5.2.1]; exact maskReg2Val_eq vh

/-- Load `d := if M[tReg] < 3 then I[M[pReg] - 1] else 0`. -/
def loadHdrIR (d tReg pReg : ℕ) : XIR :=
  .seq (.blk [.const rKc 3, .op .ltu rG tReg rKc])
    (.ite rG (.seq (.blk [.op .sub rAd pReg cOne]) (.input d rAd)) (.blk [.const d 0]))

private theorem loadHdrIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {d tReg pReg : ℕ}
    (hd : (d = rHa ∧ tReg = rTa ∧ pReg = rPa) ∨ (d = rHb ∧ tReg = rTb ∧ pReg = rPb))
    (x : Word) (ht : Lvm.X.rd s.M tReg = sortTagW (I.getD x.toNat 0)) (hp : Lvm.X.rd s.M pReg = aposW I x) :
    Lvm.X.rd (semXIR I (loadHdrIR d tReg pReg) s).M d = mchgHdrKey I x := by
  have hs := hM.1; have hc1 : Lvm.X.rd s.M cOne = 1 := hM.2 0 (by decide); simp only [regs] at hs
  have hKc : rKc < s.M.size := by unfold rKc; omega
  have hG : rG < s.M.size := by unfold rG; omega
  have hAd : rAd < s.M.size := by unfold rAd; omega
  have hle : sortTagLen (I.getD x.toNat 0).toNat ≤ 2 ↔ sortTagW (I.getD x.toNat 0) < 3 := by
    rw [BitVec.lt_def]; unfold sortTagW
    have h5 := sortTagLen_lt (I.getD x.toNat 0).toNat
    rw [toNat_toWord (by omega), show (3 : Word).toNat = 3 from rfl]; omega
  have hD : d < s.M.size := by
    rcases hd with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> [unfold rHa; unfold rHb] <;> omega
  have hKcT : rKc ≠ tReg := by rcases hd with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hKcP : rKc ≠ pReg := by rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have hGP : rG ≠ pReg := by rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  unfold loadHdrIR
  rw [semXIR_seq, semXIR_ite]
  have hg : Lvm.X.rd (semXIR I (.blk [.const rKc 3, .op .ltu rG tReg rKc]) s).M rG =
      bW (decide (sortTagLen (I.getD x.toNat 0).toNat ≤ 2)) := by
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [ht, XOp.eval]
    by_cases h : sortTagLen (I.getD x.toNat 0).toNat ≤ 2
    · rw [if_pos (hle.mp h), decide_eq_true h]; rfl
    · rw [if_neg (fun h' => h (hle.mpr h')), decide_eq_false h]; rfl
  rw [hg]
  unfold mchgHdrKey
  by_cases h : sortTagLen (I.getD x.toNat 0).toNat ≤ 2
  · rw [decide_eq_true h, if_neg bW_ne_zero, ite_eq_left h]
    simp only [semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hp, hc1, XOp.eval]
  · rw [decide_eq_false h, if_pos bW_false, ite_eq_right h]
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]

/-- Fold masked word 3 comparison into `rF`. -/
def cmpWord3Mchg : XIR :=
  .seq (.blk [.const rKc 3, .op .add rAd rPa rKc])
    (.seq (.input rKa rAd)
      (.seq (.blk (mchgMaskPs rKa rHa))
        (.seq (.blk [.const rKc 3, .op .add rAd rPb rKc])
          (.seq (.input rKb rAd)
            (.seq (.blk (mchgMaskPs rKb rHb))
              (.blk [.op .ltu rG rKa rKb, .op .eq rH rKa rKb, .op .and rH rH rF, .op .or rF rG rH]))))))

/-- Fold masked word 2 comparison into `rF`. -/
def cmpWord2Mchg : XIR :=
  .seq (.blk [.const rKc 2, .op .add rAd rPa rKc])
    (.seq (.input rKa rAd)
      (.seq (.blk (mchgMask2Ps rKa rHa))
        (.seq (.blk [.const rKc 2, .op .add rAd rPb rKc])
          (.seq (.input rKb rAd)
            (.seq (.blk (mchgMask2Ps rKb rHb))
              (.blk [.op .ltu rG rKa rKb, .op .eq rH rKa rKb, .op .and rH rH rF, .op .or rF rG rH]))))))

/-- Full 7-word tagged+hdr5+masked comparator: `rF := keyLtT I (src[i]) (src[j])`. -/
def cmpIRT : XIR :=
  .seq (.blk [.op .add rAd rSrc rI]) (.seq (.load rX rAd)
  (.seq (.blk [.op .add rAd rSrc rJ]) (.seq (.load rY rAd)
  (.seq (aposIR rPa rX) (.seq (aposIR rPb rY)
  (.seq (.input rQL rX) (.seq (.blk (tagPs rTa rQL)) (.seq (loadHdrIR rHa rTa rPa)
  (.seq (.input rQL rY) (.seq (.blk (tagPs rTb rQL)) (.seq (loadHdrIR rHb rTb rPb)
  (.seq (.blk [.op .ltu rF rX rY])
  (.seq cmpWord3Mchg (.seq cmpWord2Mchg (.seq (cmpWord 1) (.seq (cmpWord 0)
  (.blk [.op .ltu rG rHa rHb, .op .eq rH rHa rHb, .op .and rH rH rF, .op .or rF rG rH,
         .op .ltu rG rTa rTb, .op .eq rH rTa rTb, .op .and rH rH rF, .op .or rF rG rH])))))))))))))))))

theorem wf_cmpIRT : WF cmpIRT := by
  simp +decide [cmpIRT, aposIR, ceil8Ps, tagPs, loadHdrIR, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, cmpWord,
    WF, Prim.dst, rAd, rX, rY, rPa, rPb, rQL, rKc, rT1, rT2, rTa, rTb, rHa, rHb, rG, rH, rF, rKa, rKb, rMkM]

theorem lo_cmpIRT : Lo cmpIRT := by
  simp +decide [cmpIRT, aposIR, ceil8Ps, tagPs, loadHdrIR, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, cmpWord,
    Lo, Prim.dst, regs, rAd, rX, rY, rPa, rPb, rQL, rKc, rT1, rT2, rTa, rTb, rHa, rHb, rG, rH, rF, rKa, rKb, rMkM]

private theorem cmpWord3Mchg_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {x y : Word} (hpa : Lvm.X.rd s.M rPa = aposW I x) (hpb : Lvm.X.rd s.M rPb = aposW I y)
    (hha : Lvm.X.rd s.M rHa = mchgHdrKey I x) (hhb : Lvm.X.rd s.M rHb = mchgHdrKey I y)
    {p : Bool} (hf : Lvm.X.rd s.M rF = bW p) :
    Lvm.X.rd (semXIR I cmpWord3Mchg s).M rF =
      bW (decide (mchgMaskWord (mchgHdrKey I x) ((ansW I x).getD 3 0) <
            mchgMaskWord (mchgHdrKey I y) ((ansW I y).getD 3 0)) ||
          (decide (mchgMaskWord (mchgHdrKey I x) ((ansW I x).getD 3 0) =
            mchgMaskWord (mchgHdrKey I y) ((ansW I y).getD 3 0)) && p)) := by
  have hs := hM.1; simp only [regs] at hs
  let p1 : XIR := .seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.input rKa rAd)
  let p3 : XIR := .seq (.blk [.const rKc 3, .op .add rAd rPb rKc]) (.input rKb rAd)
  let p5 : XIR := .blk [.op .ltu rG rKa rKb, .op .eq rH rKa rKb, .op .and rH rH rF, .op .or rF rG rH]
  have wf1 : WF p1 := by simp +decide [p1, WF, Prim.dst, rKc, rAd, rKa]
  have wf2 : WF (.blk (mchgMaskPs rKa rHa)) := wf_mchgMaskPs rKa rHa (by decide)
  have wf3 : WF p3 := by simp +decide [p3, WF, Prim.dst, rKc, rAd, rKb]
  have wf4 : WF (.blk (mchgMaskPs rKb rHb)) := wf_mchgMaskPs rKb rHb (by decide)
  have hdec : semXIR I cmpWord3Mchg s =
      semXIR I p5 (semXIR I (.blk (mchgMaskPs rKb rHb)) (semXIR I p3 (semXIR I (.blk (mchgMaskPs rKa rHa)) (semXIR I p1 s)))) := by
    unfold cmpWord3Mchg; simp only [p1, p3, p5, semXIR_seq]
  rw [hdec]
  have hM1 := inv_sem I wf1 hM
  have hKa1 : Lvm.X.rd (semXIR I p1 s).M rKa = (ansW I x).getD 3 0 := by
    rw [← ansW_getD I x (by decide : 3 < 4)]
    simp only [p1, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hpa, XOp.eval]
    rfl
  have hfr1 : ∀ r ∈ [rPb, rHa, rHb, rF], Lvm.X.rd (semXIR I p1 s).M r = Lvm.X.rd s.M r := fun r hr =>
    frame I p1 s wf1 hM r ((by decide : ∀ q ∈ [rPb, rHa, rHb, rF], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [p1, Writes, Prim.dst, rKc, rAd, rKa, rPb, rHa, rHb, rF])
  generalize semXIR I p1 s = s1 at hM1 hKa1 hfr1 ⊢
  have hM2 := inv_sem I wf2 hM1
  have hKa2 : Lvm.X.rd (semXIR I (.blk (mchgMaskPs rKa rHa)) s1).M rKa = mchgMaskWord (mchgHdrKey I x) ((ansW I x).getD 3 0) := by
    rw [mchgMaskPs_sem I s1 hM1 (.inl rfl) (.inl rfl), hKa1, hfr1 rHa (by simp), hha]
  have hfr2 : ∀ r ∈ [rPb, rHb, rF], Lvm.X.rd (semXIR I (.blk (mchgMaskPs rKa rHa)) s1).M r = Lvm.X.rd s.M r := fun r hr =>
    (frame I _ s1 wf2 hM1 r ((by decide : ∀ q ∈ [rPb, rHb, rF], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact nw_mchgMaskPs _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans
      (hfr1 r ((by decide : ∀ q ∈ [rPb, rHb, rF], q ∈ [rPb, rHa, rHb, rF]) r hr))
  generalize semXIR I (.blk (mchgMaskPs rKa rHa)) s1 = s2 at hM2 hKa2 hfr2 ⊢
  have hM3 := inv_sem I wf3 hM2
  have hs2 := hM2.1; simp only [regs] at hs2
  have hKb3 : Lvm.X.rd (semXIR I p3 s2).M rKb = (ansW I y).getD 3 0 := by
    rw [← ansW_getD I y (by decide : 3 < 4)]
    simp only [p3, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hfr2 rPb (by simp), hpb, XOp.eval]
    rfl
  have hfr3 : ∀ r ∈ [rKa, rHb, rF], Lvm.X.rd (semXIR I p3 s2).M r = Lvm.X.rd s2.M r := fun r hr =>
    frame I p3 s2 wf3 hM2 r ((by decide : ∀ q ∈ [rKa, rHb, rF], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp +decide [p3, Writes, Prim.dst, rKc, rAd, rKb, rKa, rHb, rF])
  generalize semXIR I p3 s2 = s3 at hM3 hKb3 hfr3 ⊢
  have hM4 := inv_sem I wf4 hM3
  have hKb4 : Lvm.X.rd (semXIR I (.blk (mchgMaskPs rKb rHb)) s3).M rKb = mchgMaskWord (mchgHdrKey I y) ((ansW I y).getD 3 0) := by
    rw [mchgMaskPs_sem I s3 hM3 (.inr rfl) (.inr rfl), hKb3, hfr3 rHb (by simp), hfr2 rHb (by simp), hhb]
  have hKa4 : Lvm.X.rd (semXIR I (.blk (mchgMaskPs rKb rHb)) s3).M rKa = mchgMaskWord (mchgHdrKey I x) ((ansW I x).getD 3 0) :=
    (frame I _ s3 wf4 hM3 rKa (by decide)
      (nw_mchgMaskPs _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans
      ((hfr3 rKa (by simp)).trans hKa2)
  have hF4 : Lvm.X.rd (semXIR I (.blk (mchgMaskPs rKb rHb)) s3).M rF = bW p :=
    (frame I _ s3 wf4 hM3 rF (by decide)
      (nw_mchgMaskPs _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans
      ((hfr3 rF (by simp)).trans ((hfr2 rF (by simp)).trans hf))
  generalize semXIR I (.blk (mchgMaskPs rKb rHb)) s3 = s4 at hM4 hKa4 hKb4 hF4 ⊢
  have hs4 := hM4.1; simp only [regs] at hs4
  have hG : rG < s4.M.size := by unfold rG; omega
  have hH : rH < s4.M.size := by unfold rH; omega
  have hF : rF < s4.M.size := by unfold rF; omega
  simp only [p5, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hKa4, hKb4, hF4, fold_bW]

private theorem cmpWord2Mchg_sem (I : Array Word) (s : St) (hM : Inv s.M)
    {x y : Word} (hpa : Lvm.X.rd s.M rPa = aposW I x) (hpb : Lvm.X.rd s.M rPb = aposW I y)
    (hha : Lvm.X.rd s.M rHa = mchgHdrKey I x) (hhb : Lvm.X.rd s.M rHb = mchgHdrKey I y)
    {p : Bool} (hf : Lvm.X.rd s.M rF = bW p) :
    Lvm.X.rd (semXIR I cmpWord2Mchg s).M rF =
      bW (decide (mchgMask2Word (mchgHdrKey I x) ((ansW I x).getD 2 0) <
            mchgMask2Word (mchgHdrKey I y) ((ansW I y).getD 2 0)) ||
          (decide (mchgMask2Word (mchgHdrKey I x) ((ansW I x).getD 2 0) =
            mchgMask2Word (mchgHdrKey I y) ((ansW I y).getD 2 0)) && p)) := by
  have hs := hM.1; simp only [regs] at hs
  let p1 : XIR := .seq (.blk [.const rKc 2, .op .add rAd rPa rKc]) (.input rKa rAd)
  let p3 : XIR := .seq (.blk [.const rKc 2, .op .add rAd rPb rKc]) (.input rKb rAd)
  let p5 : XIR := .blk [.op .ltu rG rKa rKb, .op .eq rH rKa rKb, .op .and rH rH rF, .op .or rF rG rH]
  have wf1 : WF p1 := by simp +decide [p1, WF, Prim.dst, rKc, rAd, rKa]
  have wf2 : WF (.blk (mchgMask2Ps rKa rHa)) := wf_mchgMask2Ps rKa rHa (by decide)
  have wf3 : WF p3 := by simp +decide [p3, WF, Prim.dst, rKc, rAd, rKb]
  have wf4 : WF (.blk (mchgMask2Ps rKb rHb)) := wf_mchgMask2Ps rKb rHb (by decide)
  have hdec : semXIR I cmpWord2Mchg s =
      semXIR I p5 (semXIR I (.blk (mchgMask2Ps rKb rHb)) (semXIR I p3 (semXIR I (.blk (mchgMask2Ps rKa rHa)) (semXIR I p1 s)))) := by
    unfold cmpWord2Mchg; simp only [p1, p3, p5, semXIR_seq]
  rw [hdec]
  have hM1 := inv_sem I wf1 hM
  have hKa1 : Lvm.X.rd (semXIR I p1 s).M rKa = (ansW I x).getD 2 0 := by
    rw [← ansW_getD I x (by decide : 2 < 4)]
    simp only [p1, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hpa, XOp.eval]
    rfl
  have hfr1 : ∀ r ∈ [rPb, rHa, rHb, rF], Lvm.X.rd (semXIR I p1 s).M r = Lvm.X.rd s.M r := fun r hr =>
    frame I p1 s wf1 hM r ((by decide : ∀ q ∈ [rPb, rHa, rHb, rF], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [p1, Writes, Prim.dst, rKc, rAd, rKa, rPb, rHa, rHb, rF])
  generalize semXIR I p1 s = s1 at hM1 hKa1 hfr1 ⊢
  have hM2 := inv_sem I wf2 hM1
  have hKa2 : Lvm.X.rd (semXIR I (.blk (mchgMask2Ps rKa rHa)) s1).M rKa = mchgMask2Word (mchgHdrKey I x) ((ansW I x).getD 2 0) := by
    rw [mchgMask2Ps_sem I s1 hM1 (.inl rfl) (.inl rfl), hKa1, hfr1 rHa (by simp), hha]
  have hfr2 : ∀ r ∈ [rPb, rHb, rF], Lvm.X.rd (semXIR I (.blk (mchgMask2Ps rKa rHa)) s1).M r = Lvm.X.rd s.M r := fun r hr =>
    (frame I _ s1 wf2 hM1 r ((by decide : ∀ q ∈ [rPb, rHb, rF], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact nw_mchgMask2Ps _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans
      (hfr1 r ((by decide : ∀ q ∈ [rPb, rHb, rF], q ∈ [rPb, rHa, rHb, rF]) r hr))
  generalize semXIR I (.blk (mchgMask2Ps rKa rHa)) s1 = s2 at hM2 hKa2 hfr2 ⊢
  have hM3 := inv_sem I wf3 hM2
  have hs2 := hM2.1; simp only [regs] at hs2
  have hKb3 : Lvm.X.rd (semXIR I p3 s2).M rKb = (ansW I y).getD 2 0 := by
    rw [← ansW_getD I y (by decide : 2 < 4)]
    simp only [p3, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hfr2 rPb (by simp), hpb, XOp.eval]
    rfl
  have hfr3 : ∀ r ∈ [rKa, rHb, rF], Lvm.X.rd (semXIR I p3 s2).M r = Lvm.X.rd s2.M r := fun r hr =>
    frame I p3 s2 wf3 hM2 r ((by decide : ∀ q ∈ [rKa, rHb, rF], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp +decide [p3, Writes, Prim.dst, rKc, rAd, rKb, rKa, rHb, rF])
  generalize semXIR I p3 s2 = s3 at hM3 hKb3 hfr3 ⊢
  have hM4 := inv_sem I wf4 hM3
  have hKb4 : Lvm.X.rd (semXIR I (.blk (mchgMask2Ps rKb rHb)) s3).M rKb = mchgMask2Word (mchgHdrKey I y) ((ansW I y).getD 2 0) := by
    rw [mchgMask2Ps_sem I s3 hM3 (.inr rfl) (.inr rfl), hKb3, hfr3 rHb (by simp), hfr2 rHb (by simp), hhb]
  have hKa4 : Lvm.X.rd (semXIR I (.blk (mchgMask2Ps rKb rHb)) s3).M rKa = mchgMask2Word (mchgHdrKey I x) ((ansW I x).getD 2 0) :=
    (frame I _ s3 wf4 hM3 rKa (by decide)
      (nw_mchgMask2Ps _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans
      ((hfr3 rKa (by simp)).trans hKa2)
  have hF4 : Lvm.X.rd (semXIR I (.blk (mchgMask2Ps rKb rHb)) s3).M rF = bW p :=
    (frame I _ s3 wf4 hM3 rF (by decide)
      (nw_mchgMask2Ps _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans
      ((hfr3 rF (by simp)).trans ((hfr2 rF (by simp)).trans hf))
  generalize semXIR I (.blk (mchgMask2Ps rKb rHb)) s3 = s4 at hM4 hKa4 hKb4 hF4 ⊢
  have hs4 := hM4.1; simp only [regs] at hs4
  have hG : rG < s4.M.size := by unfold rG; omega
  have hH : rH < s4.M.size := by unfold rH; omega
  have hF : rF < s4.M.size := by unfold rF; omega
  simp only [p5, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hKa4, hKb4, hF4, fold_bW]

set_option maxHeartbeats 1500000 in
theorem cmpIRT_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hi : regs ≤ (Lvm.X.rd s.M rSrc + Lvm.X.rd s.M rI).toNat) (hj : regs ≤ (Lvm.X.rd s.M rSrc + Lvm.X.rd s.M rJ).toNat) :
    Lvm.X.rd (semXIR I cmpIRT s).M rF = bW (keyLtT I (Lvm.X.rd s.M (Lvm.X.rd s.M rSrc + Lvm.X.rd s.M rI).toNat)
      (Lvm.X.rd s.M (Lvm.X.rd s.M rSrc + Lvm.X.rd s.M rJ).toNat)) := by
  set x := Lvm.X.rd s.M (Lvm.X.rd s.M rSrc + Lvm.X.rd s.M rI).toNat
  set y := Lvm.X.rd s.M (Lvm.X.rd s.M rSrc + Lvm.X.rd s.M rJ).toNat
  have hs := hM.1; simp only [regs] at hs hi hj
  -- Step 1: load x, y and compute apos rPa, rPb
  let qLoad : XIR := .seq (.blk [.op .add rAd rSrc rI]) (.seq (.load rX rAd)
    (.seq (.blk [.op .add rAd rSrc rJ]) (.load rY rAd)))
  have wfl : WF qLoad := by simp +decide [qLoad, WF, Prim.dst, rAd, rX, rY]
  have hXY : Lvm.X.rd (semXIR I qLoad s).M rX = x ∧ Lvm.X.rd (semXIR I qLoad s).M rY = y := by
    have hAd : rAd < s.M.size := by unfold rAd; omega
    have hX : rX < s.M.size := by unfold rX; omega
    have hY : rY < s.M.size := by unfold rY; omega
    simp only [qLoad, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, XOp.eval]
    refine ⟨by simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl, by simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl⟩
  have hMl := inv_sem I wfl hM
  -- Step 2: aposIR rPa rX, aposIR rPb rY
  let qAp : XIR := .seq (aposIR rPa rX) (aposIR rPb rY)
  have wfap : WF qAp := ⟨wf_aposIR (.inl rfl), wf_aposIR (.inr rfl)⟩
  have hMap := inv_sem I wfap hMl
  have hXYPaPb : Lvm.X.rd (semXIR I qAp (semXIR I qLoad s)).M rX = x ∧
      Lvm.X.rd (semXIR I qAp (semXIR I qLoad s)).M rY = y ∧
      Lvm.X.rd (semXIR I qAp (semXIR I qLoad s)).M rPa = aposW I x ∧
      Lvm.X.rd (semXIR I qAp (semXIR I qLoad s)).M rPb = aposW I y := by
    have hM1 := inv_sem I (P := aposIR rPa rX) (wf_aposIR (.inl rfl)) hMl
    have hpa1 : Lvm.X.rd (semXIR I (aposIR rPa rX) (semXIR I qLoad s)).M rPa = aposW I x := by
      rw [aposIR_sem I _ hMl (.inl ⟨rfl, rfl⟩), hXY.1]
    have hx1 : Lvm.X.rd (semXIR I (aposIR rPa rX) (semXIR I qLoad s)).M rX = x :=
      (aposIR_frame I _ hMl (.inl rfl) (by simp) (by decide)).trans hXY.1
    have hy1 : Lvm.X.rd (semXIR I (aposIR rPa rX) (semXIR I qLoad s)).M rY = y :=
      (aposIR_frame I _ hMl (.inl rfl) (by simp) (by decide)).trans hXY.2
    refine ⟨(aposIR_frame I _ hM1 (.inr rfl) (by simp) (by decide)).trans hx1,
      (aposIR_frame I _ hM1 (.inr rfl) (by simp) (by decide)).trans hy1,
      (aposIR_frame I _ hM1 (.inr rfl) (by simp) (by decide)).trans hpa1, ?_⟩
    rw [show semXIR I qAp _ = semXIR I (aposIR rPb rY) _ from semXIR_seq ..,
      aposIR_sem I _ hM1 (.inr ⟨rfl, rfl⟩), hy1]
  -- Step 3: compute rTa, rHa, rTb, rHb
  let qTagA : XIR := .seq (.input rQL rX) (.seq (.blk (tagPs rTa rQL)) (loadHdrIR rHa rTa rPa))
  let qTagB : XIR := .seq (.input rQL rY) (.seq (.blk (tagPs rTb rQL)) (loadHdrIR rHb rTb rPb))
  have wftA : WF qTagA := by
    simp +decide [qTagA, tagPs, loadHdrIR, WF, Prim.dst, rQL, rTa, rKc, rT1, rT2, rG, rAd, rHa]
  have wftB : WF qTagB := by
    simp +decide [qTagB, tagPs, loadHdrIR, WF, Prim.dst, rQL, rTb, rKc, rT1, rT2, rG, rAd, rHb]
  have hcmpeq : semXIR I cmpIRT s =
      semXIR I (.seq (.blk [.op .ltu rF rX rY]) (.seq cmpWord3Mchg (.seq cmpWord2Mchg (.seq (cmpWord 1) (.seq (cmpWord 0)
        (.blk [.op .ltu rG rHa rHb, .op .eq rH rHa rHb, .op .and rH rH rF, .op .or rF rG rH,
               .op .ltu rG rTa rTb, .op .eq rH rTa rTb, .op .and rH rH rF, .op .or rF rG rH]))))))
        (semXIR I qTagB (semXIR I qTagA (semXIR I qAp (semXIR I qLoad s)))) := by
    simp only [cmpIRT, qLoad, qAp, qTagA, qTagB, semXIR_seq]
  rw [hcmpeq]
  generalize semXIR I qAp (semXIR I qLoad s) = s0 at hMap hXYPaPb
  have hs0 := hMap.1; simp only [regs] at hs0
  -- Evaluate qTagA on s0
  have hA_eval : Inv (semXIR I qTagA s0).M ∧
      Lvm.X.rd (semXIR I qTagA s0).M rX = x ∧ Lvm.X.rd (semXIR I qTagA s0).M rY = y ∧
      Lvm.X.rd (semXIR I qTagA s0).M rPa = aposW I x ∧ Lvm.X.rd (semXIR I qTagA s0).M rPb = aposW I y ∧
      Lvm.X.rd (semXIR I qTagA s0).M rTa = sortTagW (I.getD x.toNat 0) ∧
      Lvm.X.rd (semXIR I qTagA s0).M rHa = mchgHdrKey I x := by
    have hwf1 : WF (.input rQL rX) := by simp +decide [WF, rQL]
    have hwf2 : WF (.blk (tagPs rTa rQL)) := by simp +decide [tagPs, WF, Prim.dst, rTa, rKc, rT1, rT2]
    have hwf3 : WF (loadHdrIR rHa rTa rPa) := by simp +decide [loadHdrIR, WF, Prim.dst, rKc, rG, rAd, rHa]
    have hM1 := inv_sem I hwf1 hMap
    have hM2 := inv_sem I hwf2 hM1
    have hq1 : Lvm.X.rd (semXIR I (.input rQL rX) s0).M rQL = I.getD x.toNat 0 := by
      simp only [semXIR]; rw [rd_set_self (by unfold rQL; omega), hXYPaPb.1]
    have hTa2 : Lvm.X.rd (semXIR I (.blk (tagPs rTa rQL)) (semXIR I (.input rQL rX) s0)).M rTa =
        sortTagW (I.getD x.toNat 0) := by rw [tagPs_sem I _ hM1 (.inl rfl), hq1]
    have hPa2 : Lvm.X.rd (semXIR I (.blk (tagPs rTa rQL)) (semXIR I (.input rQL rX) s0)).M rPa = aposW I x := by
      rw [frame I _ _ hwf2 hM1 rPa (by decide) (by simp +decide [tagPs, Writes, Prim.dst, rTa, rKc, rT1, rT2, rPa]),
        show Lvm.X.rd (semXIR I (.input rQL rX) s0).M rPa = Lvm.X.rd s0.M rPa from rd_set_ne (by decide), hXYPaPb.2.2.1]
    have hfrA : ∀ r ∈ [rX, rY, rPa, rPb], Lvm.X.rd (semXIR I qTagA s0).M r = Lvm.X.rd s0.M r := fun r hr =>
      frame I qTagA s0 wftA hMap r ((by decide : ∀ q ∈ [rX, rY, rPa, rPb], q < regs) r hr) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          simp +decide [qTagA, tagPs, loadHdrIR, Writes, Prim.dst, rQL, rTa, rKc, rT1, rT2, rG, rAd, rHa, rX, rY, rPa, rPb])
    refine ⟨inv_sem I wftA hMap,
      (hfrA rX (by simp)).trans hXYPaPb.1, (hfrA rY (by simp)).trans hXYPaPb.2.1,
      (hfrA rPa (by simp)).trans hXYPaPb.2.2.1, (hfrA rPb (by simp)).trans hXYPaPb.2.2.2, ?_, ?_⟩
    · dsimp only [qTagA]; rw [semXIR_seq, semXIR_seq]
      exact (frame I _ _ hwf3 hM2 rTa (by decide)
        (by simp +decide [loadHdrIR, Writes, Prim.dst, rKc, rG, rAd, rHa, rTa])).trans hTa2
    · dsimp only [qTagA]; rw [semXIR_seq, semXIR_seq]
      exact loadHdrIR_sem I _ hM2 (.inl ⟨rfl, rfl, rfl⟩) x hTa2 hPa2
  generalize semXIR I qTagA s0 = s1 at hA_eval
  obtain ⟨hMs1, hX1, hY1, hPa1, hPb1, hTa1, hHa1⟩ := hA_eval
  have hs1 := hMs1.1; simp only [regs] at hs1
  -- Evaluate qTagB on s1
  have hB_eval : Inv (semXIR I qTagB s1).M ∧
      Lvm.X.rd (semXIR I qTagB s1).M rX = x ∧ Lvm.X.rd (semXIR I qTagB s1).M rY = y ∧
      Lvm.X.rd (semXIR I qTagB s1).M rPa = aposW I x ∧ Lvm.X.rd (semXIR I qTagB s1).M rPb = aposW I y ∧
      Lvm.X.rd (semXIR I qTagB s1).M rTa = sortTagW (I.getD x.toNat 0) ∧
      Lvm.X.rd (semXIR I qTagB s1).M rHa = mchgHdrKey I x ∧
      Lvm.X.rd (semXIR I qTagB s1).M rTb = sortTagW (I.getD y.toNat 0) ∧
      Lvm.X.rd (semXIR I qTagB s1).M rHb = mchgHdrKey I y := by
    have hwf1 : WF (.input rQL rY) := by simp +decide [WF, rQL]
    have hwf2 : WF (.blk (tagPs rTb rQL)) := by simp +decide [tagPs, WF, Prim.dst, rTb, rKc, rT1, rT2]
    have hwf3 : WF (loadHdrIR rHb rTb rPb) := by simp +decide [loadHdrIR, WF, Prim.dst, rKc, rG, rAd, rHb]
    have hM1 := inv_sem I hwf1 hMs1
    have hM2 := inv_sem I hwf2 hM1
    have hq1 : Lvm.X.rd (semXIR I (.input rQL rY) s1).M rQL = I.getD y.toNat 0 := by
      simp only [semXIR]; rw [rd_set_self (by unfold rQL; omega), hY1]
    have hTb2 : Lvm.X.rd (semXIR I (.blk (tagPs rTb rQL)) (semXIR I (.input rQL rY) s1)).M rTb =
        sortTagW (I.getD y.toNat 0) := by rw [tagPs_sem I _ hM1 (.inr (.inl rfl)), hq1]
    have hPb2 : Lvm.X.rd (semXIR I (.blk (tagPs rTb rQL)) (semXIR I (.input rQL rY) s1)).M rPb = aposW I y := by
      rw [frame I _ _ hwf2 hM1 rPb (by decide) (by simp +decide [tagPs, Writes, Prim.dst, rTb, rKc, rT1, rT2, rPb]),
        show Lvm.X.rd (semXIR I (.input rQL rY) s1).M rPb = Lvm.X.rd s1.M rPb from rd_set_ne (by decide), hPb1]
    have hfrB : ∀ r ∈ [rX, rY, rPa, rPb, rTa, rHa], Lvm.X.rd (semXIR I qTagB s1).M r = Lvm.X.rd s1.M r := fun r hr =>
      frame I qTagB s1 wftB hMs1 r ((by decide : ∀ q ∈ [rX, rY, rPa, rPb, rTa, rHa], q < regs) r hr) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp +decide [qTagB, tagPs, loadHdrIR, Writes, Prim.dst, rQL, rTb, rKc, rT1, rT2, rG, rAd, rHb,
            rX, rY, rPa, rPb, rTa, rHa])
    refine ⟨inv_sem I wftB hMs1,
      (hfrB rX (by simp)).trans hX1, (hfrB rY (by simp)).trans hY1,
      (hfrB rPa (by simp)).trans hPa1, (hfrB rPb (by simp)).trans hPb1,
      (hfrB rTa (by simp)).trans hTa1, (hfrB rHa (by simp)).trans hHa1, ?_, ?_⟩
    · dsimp only [qTagB]; rw [semXIR_seq, semXIR_seq]
      exact (frame I _ _ hwf3 hM2 rTb (by decide)
        (by simp +decide [loadHdrIR, Writes, Prim.dst, rKc, rG, rAd, rHb, rTb])).trans hTb2
    · dsimp only [qTagB]; rw [semXIR_seq, semXIR_seq]
      exact loadHdrIR_sem I _ hM2 (.inr ⟨rfl, rfl, rfl⟩) y hTb2 hPb2
  generalize semXIR I qTagB s1 = s2 at hB_eval
  obtain ⟨hMs2, hX2, hY2, hPa2, hPb2, hTa2, hHa2, hTb2, hHb2⟩ := hB_eval
  have hs2 := hMs2.1; simp only [regs] at hs2
  -- Step 4: rF := (x < y), then fold word 3 (masked), word 2, word 1, word 0, hdr, tag
  rw [semXIR_seq]
  have hwfF0 : WF (.blk [.op .ltu rF rX rY]) := by simp +decide [WF, Prim.dst, rF]
  have hMF0 := inv_sem I hwfF0 hMs2
  have hF0 : Lvm.X.rd (semXIR I (.blk [.op .ltu rF rX rY]) s2).M rF = bW (decide (x < y)) := by
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
    simp only [hX2, hY2, XOp.eval]
    by_cases hlt : x < y <;> simp [hlt, bW]
  have hfrF0 : ∀ r ∈ [rPa, rPb, rTa, rHa, rTb, rHb],
      Lvm.X.rd (semXIR I (.blk [.op .ltu rF rX rY]) s2).M r = Lvm.X.rd s2.M r := fun r hr =>
    frame I _ s2 hwfF0 hMs2 r ((by decide : ∀ q ∈ [rPa, rPb, rTa, rHa, rTb, rHb], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [Writes, Prim.dst, rF, rPa, rPb, rTa, rHa, rTb, rHb])
  generalize semXIR I (.blk [.op .ltu rF rX rY]) s2 = sF0 at hMF0 hF0 hfrF0
  rw [semXIR_seq]
  have hwf3 : WF cmpWord3Mchg := by
    simp +decide [cmpWord3Mchg, mchgMaskPs, WF, Prim.dst, rKc, rAd, rKa, rKb, rT1, rT2, rMkM, rG, rH, rF]
  have hM3 := inv_sem I hwf3 hMF0
  have hF3 := cmpWord3Mchg_sem I sF0 hMF0 ((hfrF0 rPa (by simp)).trans hPa2) ((hfrF0 rPb (by simp)).trans hPb2)
    ((hfrF0 rHa (by simp)).trans hHa2) ((hfrF0 rHb (by simp)).trans hHb2) hF0
  have hfr3 : ∀ r ∈ [rPa, rPb, rTa, rHa, rTb, rHb],
      Lvm.X.rd (semXIR I cmpWord3Mchg sF0).M r = Lvm.X.rd s2.M r := fun r hr =>
    (frame I _ sF0 hwf3 hMF0 r ((by decide : ∀ q ∈ [rPa, rPb, rTa, rHa, rTb, rHb], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [cmpWord3Mchg, Writes, not_or]
        refine ⟨by simp +decide [Prim.dst, rKc, rAd, rPa, rPb, rTa, rHa, rTb, rHb],
          by decide, nw_mchgMaskPs _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
          by simp +decide [Prim.dst, rKc, rAd, rPa, rPb, rTa, rHa, rTb, rHb],
          by decide, nw_mchgMaskPs _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
          by simp +decide [Prim.dst, rG, rH, rF, rPa, rPb, rTa, rHa, rTb, rHb]⟩)).trans (hfrF0 r hr)
  generalize semXIR I cmpWord3Mchg sF0 = s3 at hM3 hF3 hfr3
  -- Fold words 2, 1, 0 via cmpWord_sem
  have stepW : ∀ (st : St) (w : ℕ) (p : Bool), Inv st.M → w < 4 →
      (∀ r ∈ [rPa, rPb, rTa, rHa, rTb, rHb], Lvm.X.rd st.M r = Lvm.X.rd s2.M r) →
      Lvm.X.rd st.M rF = bW p →
      Inv (semXIR I (cmpWord w) st).M ∧
      (∀ r ∈ [rPa, rPb, rTa, rHa, rTb, rHb], Lvm.X.rd (semXIR I (cmpWord w) st).M r = Lvm.X.rd s2.M r) ∧
      Lvm.X.rd (semXIR I (cmpWord w) st).M rF =
        bW (decide ((ansW I x).getD w 0 < (ansW I y).getD w 0) ||
            (decide ((ansW I x).getD w 0 = (ansW I y).getD w 0) && p)) := fun st w p hM' hw hfr hF' => by
    refine ⟨inv_sem I (wf_cmpWord w) hM', fun r hr =>
      (frame I _ st (wf_cmpWord w) hM' r ((by decide : ∀ q ∈ [rPa, rPb, rTa, rHa, rTb, rHb], q < regs) r hr) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp +decide [cmpWord, Writes, Prim.dst, rKc, rAd, rKa, rKb, rG, rH, rF, rPa, rPb, rTa, rHa, rTb, rHb])).trans
        (hfr r hr), ?_⟩
    rw [cmpWord_sem I st hM' w (by omega), hfr rPa (by simp), hPa2, hfr rPb (by simp), hPb2, hF',
      ← ansW_getD I x hw, ← ansW_getD I y hw, fold_bW]
  rw [semXIR_seq]
  have hwf2 : WF cmpWord2Mchg := by
    simp +decide [cmpWord2Mchg, mchgMask2Ps, WF, Prim.dst, rKc, rAd, rKa, rKb, rT1, rT2, rMkM, rG, rH, rF]
  have hM2' := inv_sem I hwf2 hM3
  have hF2 := cmpWord2Mchg_sem I s3 hM3 ((hfr3 rPa (by simp)).trans hPa2) ((hfr3 rPb (by simp)).trans hPb2)
    ((hfr3 rHa (by simp)).trans hHa2) ((hfr3 rHb (by simp)).trans hHb2) hF3
  have hfr2' : ∀ r ∈ [rPa, rPb, rTa, rHa, rTb, rHb],
      Lvm.X.rd (semXIR I cmpWord2Mchg s3).M r = Lvm.X.rd s2.M r := fun r hr =>
    (frame I _ s3 hwf2 hM3 r ((by decide : ∀ q ∈ [rPa, rPb, rTa, rHa, rTb, rHb], q < regs) r hr) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [cmpWord2Mchg, Writes, not_or]
        refine ⟨by simp +decide [Prim.dst, rKc, rAd, rPa, rPb, rTa, rHa, rTb, rHb],
          by decide, nw_mchgMask2Ps _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
          by simp +decide [Prim.dst, rKc, rAd, rPa, rPb, rTa, rHa, rTb, rHb],
          by decide, nw_mchgMask2Ps _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
          by simp +decide [Prim.dst, rG, rH, rF, rPa, rPb, rTa, rHa, rTb, rHb]⟩)).trans (hfr3 r hr)
  generalize semXIR I cmpWord2Mchg s3 = s4 at hM2' hfr2' hF2
  rw [semXIR_seq]
  obtain ⟨hM1', hfr1', hF1⟩ := stepW s4 1 _ hM2' (by decide) hfr2' hF2
  generalize semXIR I (cmpWord 1) s4 = s5 at hM1' hfr1' hF1
  rw [semXIR_seq]
  obtain ⟨hM0', hfr0', hF0'⟩ := stepW s5 0 _ hM1' (by decide) hfr1' hF1
  generalize semXIR I (cmpWord 0) s5 = s6 at hM0' hfr0' hF0'
  -- Final block: fold hdr and tag
  have hs6 := hM0'.1; simp only [regs] at hs6
  have hG6 : rG < s6.M.size := by unfold rG; omega
  have hH6 : rH < s6.M.size := by unfold rH; omega
  have hF6 : rF < s6.M.size := by unfold rF; omega
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
  simp only [hfr0' rHa (by simp), hHa2, hfr0' rHb (by simp), hHb2,
    hfr0' rTa (by simp), hTa2, hfr0' rTb (by simp), hTb2, hF0', fold_bW]
  congr 1
  unfold keyLtT keyWT keyPrefixT ansWMchg
  have hlx := ansW_length I x
  have hly := ansW_length I y
  match hAx : ansW I x, hlx, hAy : ansW I y, hly with
  | [x0, x1, x2, x3], _, [y0, y1, y2, y3], _ =>
    simp [lexW]

/-! ## 5. Static (`idxIR4T`) and Dynamic-`pL` (`idxIR4TDyn`) tagged merge sort -/

def chooseIRT : XIR := .ite rG (.ite rH cmpIRT (.blk [.const rF 1])) (.blk [.const rF 0])
def stepIRT : XIR := .seq blockIR (.seq flagsIR (.seq chooseIRT (.seq advIR tailIR)))
def passIR4T (pL : ℕ) : XIR := .seq (.seq (passPre4 pL) (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT)) (.blk swapPs)
def sortIR4T (bX pL : ℕ) : XIR := .seq (sortPre4 bX pL) (.loopK rCP rNP 64 (passIR4T pL))
def idxIR4T (bX pL : ℕ) : XIR := .seq (walkIR4 bX pL) (sortIR4T bX pL)

theorem wf_chooseIRT : WF chooseIRT := ⟨⟨wf_cmpIRT, by simp +decide [WF, Prim.dst, rF]⟩, by simp +decide [WF, Prim.dst, rF]⟩
theorem lo_chooseIRT : Lo chooseIRT := ⟨⟨lo_cmpIRT, by simp +decide [Lo, Prim.dst, regs, rF]⟩, by simp +decide [Lo, Prim.dst, regs, rF]⟩

theorem nw_chooseIRT : ∀ r ∈ regL, ¬ Writes chooseIRT r := by
  simp +decide [regL, Writes, chooseIRT, cmpIRT, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, tagPs, loadHdrIR, cmpWord,
    aposIR, ceil8Ps, Prim.dst, rAd, rX, rY, rPa, rPb, rKa, rKb, rF, rG, rH, rQL, rKc, rT1, rT2,
    rTa, rTb, rHa, rHb, rMkM, rI, rIE, rJ, rJE, rKk, rW2, rN, rSrc, rDst]

theorem wf_idxIR4T (bX pL : ℕ) : WF (idxIR4T bX pL) := by
  simp +decide [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, tagPs,
    loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, WF, Writes, Prim.dst, rA, rN, rP, rXA, rQL,
    rT1, rT2, rKc, rCW, rW2, rSrc, rDst, rI, rIE, rJ, rJE, rKk, rAd, rX, rY, rPa, rPb, rKa, rKb,
    rF, rG, rH, rCP, rNP, rCS, rNS, rV, rTa, rTb, rHa, rHb, rMkM, regs, cTmp, cOne]

theorem outs_idxIR4T (bX pL t : ℕ) : outs (idxIR4T bX pL) t = 0 := by
  simp [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, tagPs,
    loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, outs]

theorem hasOut_idxIR4T (bX pL : ℕ) : hasOut (idxIR4T bX pL) = false := by
  simp [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, tagPs,
    loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, hasOut]

def idxIR4TSize : ℕ := sizeIR (idxIR4T 0 0)

theorem sizeIR_idxIR4T_val (bX pL : ℕ) : sizeIR (idxIR4T bX pL) = idxIR4TSize := by
  unfold idxIR4TSize
  simp only [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, tagPs,
    loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append]

theorem sizeIR_idxIR4T_le (bX pL : ℕ) : sizeIR (idxIR4T bX pL) ≤ 800 := by
  rw [sizeIR_idxIR4T_val]; decide +kernel

theorem cost_idxIR4T (bX pL t : ℕ) : cost (idxIR4T bX pL) t ≤ 2592 + t / 5 * 38000 := by
  simp only [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, tagPs,
    loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAt, cost, blkSteps,
    List.length_cons, List.length_nil, List.length_append, Aff.eval, Nat.one_mul]
  norm_num
  (clear * - t; omega)

private theorem noLoopT_stepIRT : NoLoopT stepIRT := by
  simp [stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg, loadHdrIR,
    cmpWord, aposIR, NoLoopT]

theorem safe_idxIR4T (bX pL : ℕ) {I : Array Word} {t : ℕ} (hp : pL < 2 ^ 64)
    (h : (I.getD pL 0).toNat ≤ t / 5) : Safe I t (idxIR4T bX pL) := by
  unfold idxIR4T walkIR4 sortIR4T passIR4T
  have hcnt : ∀ (p : XIR) (d : ℕ), WF p → d < regs → ∀ s : St, Inv s.M →
      (Lvm.X.rd (semXIR I (.seq p (readAt d pL)) s).M d).toNat ≤ Aff.eval ⟨0, 1, 5⟩ t :=
    fun p d hP hd s hM => by rw [rd_seq_readAt I p s hP hM hd hp]; simpa [Aff.eval] using h
  refine .seq (.loopT (safe_of_noLoopT (by simp [walkPre4, readAt, NoLoopT]))
    (hcnt _ rN (by simp +decide [WF, Prim.dst, rP, rXA]) (by simp [rN, regs]))
    (safe_of_noLoopT (by simp [walkBody, NoLoopT]))) (.seq (safe_of_noLoopT (by
      simp [sortPre4, readAt, NoLoopT])) (.loopK (.seq (.loopT (safe_of_noLoopT (by
      simp [passPre4, readAt, NoLoopT])) (hcnt _ rNS (by simp +decide only [WF, Prim.dst, rI, rIE,
        rJ, rJE, rKk]) (by simp [rNS, regs])) (safe_of_noLoopT noLoopT_stepIRT)) (.blk _))))

private theorem chooseIRT_sem (I : Array Word) (s : St) (hM : Inv s.M) {S D n w : ℕ} {src : ℕ → Word}
    {τ : MS} (hR : Regs s.M S D n w τ) (hrS : regs ≤ S) (hbS : S + n < 2 ^ 64) (hB : Bnd n τ)
    (hsrc : ∀ a < n, Lvm.X.rd s.M (S + a) = src a)
    (hG : Lvm.X.rd s.M rG = bW (decide (τ.i < τ.iE))) (hH : Lvm.X.rd s.M rH = bW (decide (τ.j < τ.jE))) :
    Lvm.X.rd (semXIR I chooseIRT s).M rF = bW (takeL (keyLtT I) src τ) := by
  obtain ⟨b1, b2, b3, b4⟩ := hB
  have hs := hM.1; simp only [regs] at hs hrS
  rw [chooseIRT, semXIR_ite]
  by_cases g : τ.i < τ.iE
  · rw [hG, decide_eq_true g, if_neg bW_ne_zero, semXIR_ite]
    by_cases h : τ.j < τ.jE
    · rw [hH, decide_eq_true h, if_neg bW_ne_zero]
      have ha : ∀ a < n, regs ≤ (Lvm.X.rd s.M rSrc + toWord a).toNat ∧
          Lvm.X.rd s.M (Lvm.X.rd s.M rSrc + toWord a).toNat = src a := fun a ha => by
        rw [hR.S, toWord_add, toNat_toWord (by omega), hsrc a ha]
        exact ⟨by simp only [regs]; omega, rfl⟩
      rw [cmpIRT_sem I s hM (by rw [hR.i]; exact (ha _ (by omega)).1)
        (by rw [hR.j]; exact (ha _ (by omega)).1), hR.i, hR.j, (ha _ (by omega)).2,
        (ha _ (by omega)).2]
      simp [takeL, g, h]
    · rw [hH, decide_eq_false h, if_pos bW_false]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by simp only [rF]; omega)]; simp [takeL, g, h, bW]
  · rw [hG, decide_eq_false g, if_pos bW_false]
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rF]; omega)]; simp [takeL, g, bW]

private theorem stepIRT_sem (I : Array Word) (s : St) {S D n w : ℕ} {src : ℕ → Word} {σ : MS}
    (hL : Lay S D n w s.M.size) (hR : Lvm.X.Rel S D n w src s.M σ) (hk : σ.k < n) :
    Lvm.X.Rel S D n w src (semXIR I stepIRT s).M (mstep (keyLtT I) src n w σ) ∧
      (mstep (keyLtT I) src n w σ).k = σ.k + 1 := by
  obtain ⟨hM, hRg, hsrc, hdst, hB⟩ := hR
  obtain ⟨tk, tdst, tB, tav⟩ := bstart_props hB hk (hL.pw (by omega))
  have hR1 := blockIR_sem I s hM hRg hB hk hL.bn hL.bw
  have hM1 := inv_sem I wf_blockIR hM
  have hH1 := hframe I _ s lo_blockIR
  have hz1 := size_sem I blockIR s
  have Lr := hL.rS; have Ld := hL.rD; have LbS := hL.bS
  simp only [regs] at Lr Ld
  simp only [mstep]; rw [stepIRT, semXIR_seq]
  generalize bstart n w σ = τ at tk tdst tB tav hR1
  generalize semXIR I blockIR s = s1 at hR1 hM1 hH1 hz1
  obtain ⟨b1, b2, b3, b4⟩ := tB
  have hfl : Lvm.X.rd (semXIR I flagsIR s1).M rG = bW (decide (τ.i < τ.iE)) ∧
      Lvm.X.rd (semXIR I flagsIR s1).M rH = bW (decide (τ.j < τ.jE)) := by
    have hs1 := hM1.1; simp only [regs] at hs1
    simp only [flagsIR, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rG, rH]; omega)) only [rd_set_self, rd_set_ne]
    · rw [hR1.i, hR1.iE, ltW_toWord (by omega) (by omega)]
    · rw [hR1.j, hR1.jE, ltW_toWord (by omega) (by omega)]
  have hR2 := hR1.sem (I := I) hM1 wf_flagsIR nw_flagsIR
  have hM2 := inv_sem I wf_flagsIR hM1
  have hH2 := hframe I _ s1 lo_flagsIR
  have hz2 := size_sem I flagsIR s1
  rw [semXIR_seq]
  generalize semXIR I flagsIR s1 = s2 at hfl hR2 hM2 hH2 hz2
  have hsrc2 : ∀ a < n, Lvm.X.rd s2.M (S + a) = src a := fun a ha => by
    rw [hH2 _ (by simp only [regs]; omega), hH1 _ (by simp only [regs]; omega), hsrc a ha]
  have hF := chooseIRT_sem I s2 hM2 hR2 hL.rS LbS ⟨b1, b2, b3, b4⟩ hsrc2 hfl.1 hfl.2
  have hR3 := hR2.sem (I := I) hM2 wf_chooseIRT nw_chooseIRT
  have hM3 := inv_sem I wf_chooseIRT hM2
  have hH3 := hframe I _ s2 lo_chooseIRT
  have hz3 := size_sem I chooseIRT s2
  rw [semXIR_seq]
  generalize semXIR I chooseIRT s2 = s3 at hF hR3 hM3 hH3 hz3
  have hsrc3 : ∀ a < n, Lvm.X.rd s3.M (S + a) = src a := fun a ha => by
    rw [hH3 _ (by simp only [regs]; omega), hsrc2 a ha]
  have hdst3 : ∀ a < n, Lvm.X.rd s3.M (D + a) = τ.dst a := fun a ha => by
    rw [hH3 _ (by simp only [regs]; omega), hH2 _ (by simp only [regs]; omega),
      hH1 _ (by simp only [regs]; omega), hdst a ha, tdst]
  have hL3 : Lay S D n w s3.M.size := by rw [hz3, hz2, hz1]; exact hL
  rw [semXIR_seq, advIR, semXIR_ite, hF]
  by_cases hT : takeL (keyLtT I) src τ = true
  · have hi : τ.i < τ.iE := by simp [takeL] at hT; exact hT.1
    rw [hT, if_neg bW_ne_zero, if_pos rfl]
    obtain ⟨a1, a2, a3⟩ := adv_blk I s3 hM3 (.inl rfl) hR3.S hR3.i
    have hR4 : Regs (semXIR I (.blk [.op .add rAd rSrc rI, .op .add rI rI cOne]) s3).M S D n w
        { τ with i := τ.i + 1 } := ⟨a2, (a3 rIE (by simp [regL]) (by decide)).trans hR3.iE,
      (a3 rJ (by simp [regL]) (by decide)).trans hR3.j, (a3 rJE (by simp [regL]) (by decide)).trans hR3.jE,
      (a3 rKk (by simp [regL]) (by decide)).trans hR3.k, (a3 rW2 (by simp [regL]) (by decide)).trans hR3.w,
      (a3 rN (by simp [regL]) (by decide)).trans hR3.n, (a3 rSrc (by simp [regL]) (by decide)).trans hR3.S,
      (a3 rDst (by simp [regL]) (by decide)).trans hR3.D⟩
    have hP : Lo (.blk [.op .add rAd rSrc rI, .op .add rI rI cOne]) := by simp +decide [Lo, Prim.dst, regs, rAd, rI]
    have hM4 := inv_sem I (P := .blk [.op .add rAd rSrc rI, .op .add rI rI cOne])
      (by simp +decide [WF, Prim.dst, rAd, rI]) hM3
    obtain ⟨t1, t2, t3, t4⟩ := tail_sem I _ hM4 (by rw [size_sem]; exact hL3) hR4 (by show τ.k < n; omega)
      (h := τ.i) (by omega) a1 (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hsrc3 a ha])
      (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hdst3 a ha])
    exact ⟨⟨t1, t2, t3, t4, ⟨by show τ.i + 1 ≤ τ.iE; omega, b2, b3, b4⟩⟩, by simp only; omega⟩
  · have hj : τ.j < τ.jE := by
      by_contra hj; apply hT
      simp only [takeL, hj, decide_false, Bool.not_false, Bool.true_or, Bool.and_true, decide_eq_true_eq]
      omega
    rw [Bool.not_eq_true] at hT
    rw [hT, if_pos bW_false, if_neg (by simp)]
    obtain ⟨a1, a2, a3⟩ := adv_blk I s3 hM3 (.inr rfl) hR3.S hR3.j
    have hR4 : Regs (semXIR I (.blk [.op .add rAd rSrc rJ, .op .add rJ rJ cOne]) s3).M S D n w
        { τ with j := τ.j + 1 } := ⟨(a3 rI (by simp [regL]) (by decide)).trans hR3.i,
      (a3 rIE (by simp [regL]) (by decide)).trans hR3.iE, a2, (a3 rJE (by simp [regL]) (by decide)).trans hR3.jE,
      (a3 rKk (by simp [regL]) (by decide)).trans hR3.k, (a3 rW2 (by simp [regL]) (by decide)).trans hR3.w,
      (a3 rN (by simp [regL]) (by decide)).trans hR3.n, (a3 rSrc (by simp [regL]) (by decide)).trans hR3.S,
      (a3 rDst (by simp [regL]) (by decide)).trans hR3.D⟩
    have hP : Lo (.blk [.op .add rAd rSrc rJ, .op .add rJ rJ cOne]) := by simp +decide [Lo, Prim.dst, regs, rAd, rJ]
    have hM4 := inv_sem I (P := .blk [.op .add rAd rSrc rJ, .op .add rJ rJ cOne])
      (by simp +decide [WF, Prim.dst, rAd, rJ]) hM3
    obtain ⟨t1, t2, t3, t4⟩ := tail_sem I _ hM4 (by rw [size_sem]; exact hL3) hR4 (by show τ.k < n; omega)
      (h := τ.j) (by omega) a1 (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hsrc3 a ha])
      (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hdst3 a ha])
    exact ⟨⟨t1, t2, t3, t4, ⟨b1, by show τ.j + 1 ≤ τ.jE; omega, b3, b4⟩⟩, by simp only; omega⟩

private theorem stepLoopT (I : Array Word) {S D n w : ℕ} {src : ℕ → Word} :
    ∀ (m : ℕ) (s : St) (σ : MS), Lay S D n w s.M.size → Lvm.X.Rel S D n w src s.M σ → σ.k + m = n →
      Lvm.X.Rel S D n w src (iterL (semXIR I stepIRT) rCS m s).M (mrun (keyLtT I) src n w m σ)
  | 0, _, _, _, hR, _ => hR
  | m + 1, s, σ, hL, hR, hm => by
    obtain ⟨h1, h2⟩ := stepIRT_sem I s hL hR (by omega)
    simp only [iterL, mrun]
    exact stepLoopT I m _ _ (by rw [size_decS, size_sem]; exact hL) (h1.decS hL.rS hL.rD) (by rw [h2]; omega)

private theorem passIR4T_sem {bX pL : ℕ} (hpL : pL ≤ 2 ^ 60) (I : Array Word) (s : St) (hM : Inv s.M)
    {S D n w : ℕ} (hL : Lay S D n w s.M.size) (hn : I.getD pL 0 = toWord n)
    (hS : Lvm.X.rd s.M rSrc = toWord S) (hD : Lvm.X.rd s.M rDst = toWord D) (hW : Lvm.X.rd s.M rW2 = toWord w)
    (hN : Lvm.X.rd s.M rN = toWord n) :
    Inv (semXIR I (passIR4T pL) s).M ∧ Lvm.X.rd (semXIR I (passIR4T pL) s).M rSrc = toWord D ∧
    Lvm.X.rd (semXIR I (passIR4T pL) s).M rDst = toWord S ∧
    Lvm.X.rd (semXIR I (passIR4T pL) s).M rW2 = toWord (min (2 * w) n) ∧ Lvm.X.rd (semXIR I (passIR4T pL) s).M rN = toWord n ∧
    ∀ a < n, Lvm.X.rd (semXIR I (passIR4T pL) s).M (D + a) =
      passF (keyLtT I) (fun a => Lvm.X.rd s.M (S + a)) n w (fun a => Lvm.X.rd s.M (D + a)) a := by
  have hs := hM.1; have Lbn := hL.bn; have Lbw := hL.bw; simp only [regs] at hs
  have hP0 : WF (passPre4 pL) := by simp +decide [passPre4, readAt, WF, Prim.dst, rI, rIE, rJ, rJE, rKk, rNS, rA]
  have hlo0 : Lo (passPre4 pL) := by simp +decide [Lo, passPre4, readAt, Prim.dst, regs, rI, rIE, rJ, rJE, rKk, rNS, rA]
  have hcnt : Lvm.X.rd (semXIR I (passPre4 pL) s).M rNS = toWord n := by
    rw [passPre4, rd_seq_readAt I _ s (by simp +decide [WF, Prim.dst, rI, rIE, rJ, rJE, rKk]) hM (by decide) (by omega), hn]
  have hR0 : Regs (semXIR I (passPre4 pL) s).M S D n w ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd s.M (D + a)⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [passPre4, readAt, semXIR, runPrims, List.foldl, Prim.run] <;>
    simp (disch := first | decide | (simp only [size_set, rI, rIE, rJ, rJE, rKk, rNS, rA]; omega)) only [rd_set_self, rd_set_ne] <;>
    first | exact hW | exact hN | exact hS | exact hD | rfl
  have hM0 := inv_sem I hP0 hM; have hH0 := hframe I _ s hlo0; have hz0 := size_sem I (passPre4 pL) s
  rw [passIR4T, semXIR_seq, semXIR_seq]
  generalize semXIR I (passPre4 pL) s = s0 at hcnt hR0 hM0 hH0 hz0
  have hs0 := hM0.1; simp only [regs] at hs0
  have e : semXIR I (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT) s0 =
      iterL (semXIR I stepIRT) rCS n ⟨entryT rCS rNS s0.M, s0.o⟩ := by
    simp only [semXIR, rd_entryT (show rCS < s0.M.size by simp only [rCS]; omega), hcnt,
      toNat_toWord (show n < 2 ^ 64 by omega)]
  rw [e]
  have hRel : Lvm.X.Rel S D n w (fun a => Lvm.X.rd s.M (S + a)) (entryT rCS rNS s0.M)
      ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd s.M (D + a)⟩ :=
    Lvm.X.Rel.set (M := s0.M) ⟨hM0, hR0, fun a _ => hH0 _ (le_trans hL.rS (by omega)),
      fun a _ => hH0 _ (le_trans hL.rD (by omega)), by simp [Bnd]⟩ (by decide) (by decide) (by decide) hL.rS hL.rD _
  have h1 := stepLoopT I n ⟨entryT rCS rNS s0.M, s0.o⟩ _ (by rw [size_entryT, hz0]; exact hL) hRel (by simp)
  generalize iterL (semXIR I stepIRT) rCS n ⟨entryT rCS rNS s0.M, s0.o⟩ = s1 at h1
  obtain ⟨hM1, hR1, -, hd1, -⟩ := h1
  have hs1 := hM1.1; simp only [regs] at hs1
  have hlo : Lo (.blk swapPs) := by simp +decide [Lo, swapPs, minPs, Prim.dst, regs, rV, rSrc, rDst, rW2, rT1, rT2, rKc]
  refine ⟨inv_sem I (by simp +decide [WF, swapPs, minPs, Prim.dst, rV, rSrc, rDst, rW2, rT1, rT2, rKc]) hM1,
    ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  rotate_left 4
  · rw [hframe I _ s1 hlo _ (le_trans hL.rD (by omega)), hd1 a ha]; rfl
  all_goals
    simp only [swapPs, minPs, semXIR, runPrims, List.foldl, List.cons_append, List.nil_append, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rV, rSrc, rDst, rW2, rT1, rT2, rKc]; omega)) only [rd_set_self, rd_set_ne]
    simp only [hR1.S, hR1.D, hR1.w, hR1.n, or_self_eval, add_toWord]
  rw [minP_toWord (by omega) (by omega), two_mul]

/-- Tag-sorted index specification (`SortedT4`). -/
structure SortedT4 (pL : ℕ) (I : Array Word) (L : Log) (X : ℕ → Word) : Prop where
  srt : ∀ a b, a < b → b < L.length → keyLtT I (X a) (X b) = true
  cov : ∀ a < L.length, ∃ k < L.length, X a = toWord (posE4 pL L k)
  all : ∀ k < L.length, ∃ a < L.length, X a = toWord (posE4 pL L k)

theorem idxIR4T_sorted {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size) :
    SortedT4 pL (extractorInput c π L).toArray L
      (fun a => Lvm.X.rd (semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s).M (bX + a)) := by
  set I := (extractorInput c π L).toArray with hI
  have hend := tape_entries_end4 c π L hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L
    rwa [entries_length, ← entryOff_length] at this
  have hn : I.getD pL 0 = toWord L.length := by rw [hI, getD_toArray]; exact tape_getD_posL4 c π L hs
  have hn2 : L.length < 2 ^ 62 := by (clear * - hs ht hend h5; omega)
  set n := L.length
  have hw2 : ∀ k < n, Lvm.X.rd (semXIR I (walkIR4 bX pL) s).M (bX + k) = toWord (pL + 1 + entryOff L k) :=
    fun k hk => walk_spec4 hbX hbX2 hpL c π L hs hq ht s hM (by omega) hk
  have hw1 : Inv (semXIR I (walkIR4 bX pL) s).M := inv_sem I (wf_walkIR4 bX pL) hM
  have hWsz : (semXIR I (walkIR4 bX pL) s).M.size = s.M.size := size_sem ..
  rw [idxIR4T, semXIR_seq]
  generalize semXIR I (walkIR4 bX pL) s = sW at hw1 hw2 hWsz
  have hinj : ∀ a b, a < n → b < n → Lvm.X.rd sW.M (bX + a) = Lvm.X.rd sW.M (bX + b) → a = b := by
    intro a b ha hb heq
    rw [hw2 a ha, hw2 b hb] at heq
    have hlt : ∀ k < n, pL + 1 + entryOff L k < 2 ^ 64 := fun k hk =>
      lt_of_lt_of_le (Nat.add_lt_add_left (entryOff_lt L hk le_rfl) (pL + 1)) (hend.trans ht)
    have he2 := congrArg BitVec.toNat heq
    rw [toNat_toWord (hlt a ha), toNat_toWord (hlt b hb)] at he2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · have := entryOff_lt L hlt' hb.le; omega
    · have := entryOff_lt L hgt' ha.le; omega
  have hsW := hw1.1; simp only [regs] at hsW
  have hP0 : WF (sortPre4 bX pL) := by simp +decide [sortPre4, readAt, WF, Prim.dst, rN, rA, rW2, rSrc, rDst, rNP]
  have hlo0 : Lo (sortPre4 bX pL) := by simp +decide [Lo, sortPre4, readAt, Prim.dst, regs, rN, rA, rW2, rSrc, rDst, rNP]
  have h0 : Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rN = toWord n ∧ Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rW2 = toWord 1 ∧
      Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rSrc = toWord bX ∧
      Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rDst = toWord (bX + n) ∧ Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rNP = 64 := by
    have hN := rd_readAt I sW hw1 (d := rN) (pos := pL) (by decide) (by omega)
    have hM' := inv_sem I (P := readAt rN pL) (by simp +decide [readAt, WF, Prim.dst, rN, rA]) hw1
    rw [hn] at hN; rw [sortPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) sW = s' at hN hM'
    have hs' := hM'.1; simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rN, rW2, rSrc, rDst, rNP]; omega)) only [rd_set_self, rd_set_ne]
    · exact hN
    · rfl
    · rfl
    · rw [hN]; exact add_toWord _ _
  have hM0 := inv_sem I hP0 hw1; have hH0 := hframe I _ sW hlo0; have hz0 := size_sem I (sortPre4 bX pL) sW
  rw [sortIR4T, semXIR_seq]
  generalize semXIR I (sortPre4 bX pL) sW = s0 at h0 hM0 hH0 hz0
  obtain ⟨n0, w0, S0, D0, P0⟩ := h0
  have e : semXIR I (.loopK rCP rNP 64 (passIR4T pL)) s0 =
      iterL (semXIR I (passIR4T pL)) rCP 64 ⟨entryK rCP rNP 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryK64 hM0 P0]; rfl
  rw [e]
  have hE : ∀ i, i ≠ rCP → i ≠ cTmp → Lvm.X.rd (entryK rCP rNP 64 s0.M) i = Lvm.X.rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCP rNP 64 s0.M) := inv_of_frame hM0 (size_entryK ..)
    fun i hi => hE i (by simp only [rCP]; omega) (by simp only [cTmp]; omega)
  generalize hS0 : (⟨entryK rCP rNP 64 s0.M, s0.o⟩ : St) = T at hE hME
  have hLay : ∀ p, Lay (baseX4 bX n p) (baseX4 bX n (p + 1)) n (wseq n p) s.M.size := fun p => by
    have := wseq_le n p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, this, wseq_pos (p := p)⟩ <;>
      unfold baseX4 <;> simp only [regs] at hbX ⊢ <;> split_ifs <;> omega
  have hPI : ∀ p, Inv (iterL (semXIR I (passIR4T pL)) rCP p T).M ∧
      (iterL (semXIR I (passIR4T pL)) rCP p T).M.size = s.M.size ∧
      Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rSrc = toWord (baseX4 bX n p) ∧
      Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rDst = toWord (baseX4 bX n (p + 1)) ∧
      Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rW2 = toWord (wseq n p) ∧
      Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rN = toWord n := by
    intro p; induction p with
    | zero =>
      simp only [iterL]; rw [← hS0]
      refine ⟨hME, by rw [size_entryK, hz0, hWsz], ?_, ?_, ?_, ?_⟩
      · rw [hE _ (by decide) (by decide), S0]; simp only [baseX4, Nat.zero_mod, if_true]
      · rw [hE _ (by decide) (by decide), D0]; simp only [baseX4]; rfl
      · rw [hE _ (by decide) (by decide), w0]; rfl
      · rw [hE _ (by decide) (by decide), n0]
    | succ p ih =>
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
      obtain ⟨j1, j2, j3, j4, j5, -⟩ := passIR4T_sem (bX := bX) hpL I _ i1 (by rw [i2]; exact hLay p) hn i3 i4 i5 i6
      rw [iterL_succ']
      refine ⟨inv_of_frame j1 (size_decS ..) fun i hi => rd_decS (by simp only [rCP]; omega) _,
        by rw [size_decS, size_sem, i2], ?_, ?_, ?_, ?_⟩
      · rw [rd_decS (by decide), j2]
      · exact (rd_decS (by decide) _).trans (j3.trans (congrArg toWord (baseX4_two bX n p).symm))
      · exact (rd_decS (by decide) _).trans (j4.trans (by simp only [wseq]))
      · rw [rd_decS (by decide), j5]
  have hXp : ∀ p, ∀ a < n, Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP (p + 1) T).M (baseX4 bX n (p + 1) + a) =
      passF (keyLtT I) (fun a => Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n p + a)) n (wseq n p)
        (fun a => Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n (p + 1) + a)) a := fun p a ha => by
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hPI p
    have hL := hLay p; rw [← i2] at hL
    rw [iterL_succ', rd_decS (by have := hL.rD; simp only [regs, rCP] at *; omega)]
    exact (passIR4T_sem (bX := bX) hpL I _ i1 hL hn i3 i4 i5 i6).2.2.2.2.2 a ha
  have hX0 : ∀ a < n, Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP 0 T).M (baseX4 bX n 0 + a) = Lvm.X.rd sW.M (bX + a) :=
    fun a ha => by
      simp only [iterL, baseX4, Nat.zero_mod, if_true]
      rw [← hS0, hE _ (by simp only [rCP, regs] at hbX ⊢; omega) (by simp only [cTmp, regs] at hbX ⊢; omega),
        hH0 _ (by simp only [regs] at hbX ⊢; omega)]
  obtain ⟨r1, r2, r3⟩ := passes_ok (keyLtT_order I) (by omega)
    (fun p a => Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n p + a))
    (fun p a => Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n (p + 1) + a)) hXp
    (fun a b ha hb h => hinj a b ha hb (by rwa [hX0 a ha, hX0 b hb] at h))
  have hB64 : baseX4 bX n 64 = bX := if_pos (by decide)
  simp only [hB64] at r1 r2 r3
  refine ⟨r1, fun a ha => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hk, he⟩ := r2 a ha
    exact ⟨k, hk, by rw [he, hX0 k hk, hw2 k hk]; rfl⟩
  · obtain ⟨a, ha, he⟩ := r3 k hk
    exact ⟨a, ha, by rw [he, hX0 k hk, hw2 k hk]; rfl⟩

/-! ### Dynamic-`pL` wrapper (`readAtDyn`, `idxIR4TDyn`) with literal state equality to `idxIR4T` -/

/-- Dynamic-`pL` tape read (`rA := M[pLAddr]; d := I[rA]`). -/
def readAtDyn (d pLAddr : ℕ) : XIR :=
  .seq (.blk [.const rA (toWord pLAddr)]) (.seq (.load rA rA) (.input d rA))

def walkPre4Dyn (bX pLAddr : ℕ) : XIR :=
  .seq (.seq (.blk [.const rA (toWord pLAddr)])
      (.seq (.load rP rA) (.blk [.op .add rP rP cOne, .const rXA (BitVec.ofNat 64 bX)])))
    (readAtDyn rN pLAddr)

def walkIR4Dyn (bX pLAddr : ℕ) : XIR := .seq (walkPre4Dyn bX pLAddr) (.loopT rCW rN ⟨0, 1, 5⟩ walkBody)

def passPre4Dyn (pLAddr : ℕ) : XIR :=
  .seq (.blk [.const rI 0, .const rIE 0, .const rJ 0, .const rJE 0, .const rKk 0]) (readAtDyn rNS pLAddr)

def passIR4TDyn (pLAddr : ℕ) : XIR :=
  .seq (.seq (passPre4Dyn pLAddr) (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT)) (.blk swapPs)

def sortPre4Dyn (bX pLAddr : ℕ) : XIR :=
  .seq (readAtDyn rN pLAddr) (.blk [.const rW2 1, .const rSrc (BitVec.ofNat 64 bX),
    .op .add rDst rSrc rN, .const rNP 64])

def sortIR4TDyn (bX pLAddr : ℕ) : XIR :=
  .seq (sortPre4Dyn bX pLAddr) (.loopK rCP rNP 64 (passIR4TDyn pLAddr))

/-- Dynamic-`pL` tagged log index (`idxIR4TDyn`), reading `pL` from `M[pLAddr]`. -/
def idxIR4TDyn (bX pLAddr : ℕ) : XIR := .seq (walkIR4Dyn bX pLAddr) (sortIR4TDyn bX pLAddr)

theorem wf_readAtDyn (d pLAddr : ℕ) (hd : 4 ≤ d) : WF (readAtDyn d pLAddr) := by
  simp +decide [readAtDyn, WF, Prim.dst, rA, hd]

theorem wf_idxIR4TDyn (bX pLAddr : ℕ) : WF (idxIR4TDyn bX pLAddr) := by
  simp +decide [idxIR4TDyn, walkIR4Dyn, walkPre4Dyn, walkBody, sortIR4TDyn, sortPre4Dyn,
    passIR4TDyn, passPre4Dyn, swapPs, stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT,
    cmpWord3Mchg, cmpWord2Mchg, mchgMaskPs, mchgMask2Ps, tagPs, loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAtDyn,
    WF, Writes, Prim.dst, rA, rN, rP, rXA, rQL, rT1, rT2, rKc, rCW, rW2, rSrc, rDst, rI, rIE, rJ,
    rJE, rKk, rAd, rX, rY, rPa, rPb, rKa, rKb, rF, rG, rH, rCP, rNP, rCS, rNS, rV, rTa, rTb,
    rHa, rHb, rMkM, regs, cTmp, cOne]

theorem outs_idxIR4TDyn (bX pLAddr t : ℕ) : outs (idxIR4TDyn bX pLAddr) t = 0 := by
  simp [idxIR4TDyn, walkIR4Dyn, walkPre4Dyn, walkBody, sortIR4TDyn, sortPre4Dyn, passIR4TDyn,
    passPre4Dyn, swapPs, stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg,
    mchgMaskPs, mchgMask2Ps, tagPs, loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAtDyn, outs]

theorem hasOut_idxIR4TDyn (bX pLAddr : ℕ) : hasOut (idxIR4TDyn bX pLAddr) = false := by
  simp [idxIR4TDyn, walkIR4Dyn, walkPre4Dyn, walkBody, sortIR4TDyn, sortPre4Dyn, passIR4TDyn,
    passPre4Dyn, swapPs, stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg,
    mchgMaskPs, mchgMask2Ps, tagPs, loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAtDyn, hasOut]

def idxIR4TDynSize : ℕ := sizeIR (idxIR4TDyn 0 0)

theorem sizeIR_idxIR4TDyn_val (bX pLAddr : ℕ) : sizeIR (idxIR4TDyn bX pLAddr) = idxIR4TDynSize := by
  unfold idxIR4TDynSize
  simp only [idxIR4TDyn, walkIR4Dyn, walkPre4Dyn, walkBody, sortIR4TDyn, sortPre4Dyn, passIR4TDyn,
    passPre4Dyn, swapPs, stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg,
    mchgMaskPs, mchgMask2Ps, tagPs, loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAtDyn, sizeIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append]

theorem sizeIR_idxIR4TDyn_le (bX pLAddr : ℕ) : sizeIR (idxIR4TDyn bX pLAddr) ≤ 800 := by
  rw [sizeIR_idxIR4TDyn_val]; decide +kernel

theorem cost_idxIR4TDyn (bX pLAddr t : ℕ) : cost (idxIR4TDyn bX pLAddr) t ≤ 2728 + t / 5 * 38000 := by
  simp only [idxIR4TDyn, walkIR4Dyn, walkPre4Dyn, walkBody, sortIR4TDyn, sortPre4Dyn, passIR4TDyn,
    passPre4Dyn, swapPs, stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpWord3Mchg, cmpWord2Mchg,
    mchgMaskPs, mchgMask2Ps, tagPs, loadHdrIR, cmpWord, aposIR, ceil8Ps, minPs, readAtDyn, cost, blkSteps,
    List.length_cons, List.length_nil, List.length_append, Aff.eval, Nat.one_mul]
  norm_num
  (clear * - t; omega)

private theorem mem_eq_of_rd {A B : Mem} (hz : A.size = B.size) (hr : ∀ i, Lvm.X.rd A i = Lvm.X.rd B i) : A = B := by
  apply Array.ext hz
  intro i ha hb
  simpa only [Lvm.X.rd, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha,
    Array.getElem?_eq_getElem hb, Option.getD_some] using hr i

theorem readAtDyn_eq_readAt (I : Array Word) (s : St) (hM : Inv s.M) {d pLAddr pL : ℕ}
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64) (hPL : Lvm.X.rd s.M pLAddr = toWord pL) :
    semXIR I (readAtDyn d pLAddr) s = semXIR I (readAt d pL) s := by
  have hs := hM.1; simp only [regs] at hs hpR
  have hA : rA < s.M.size := by unfold rA; omega
  have hne : rA ≠ pLAddr := by unfold rA; omega
  unfold readAtDyn readAt
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  rw [rd_set_self hA, toNat_toWord hp64, rd_set_ne hne, hPL, rd_set_self (by rw [size_set]; exact hA)]
  congr 1
  apply mem_eq_of_rd (by simp)
  intro i
  simp only [rd_set, size_set, toWord]
  by_cases hiD : d = i
  · subst hiD
    by_cases hfit : d < s.M.size
    · simp [hfit, hA]
    · have hiA : rA ≠ d := by omega
      simp [hfit, hiA]
  · by_cases hiA : rA = i
    · subst hiA; simp [hiD, hA]
    · simp [hiD, hiA]

private theorem walkPre4Dyn_eq (I : Array Word) (s : St) (hM : Inv s.M) {bX pLAddr pL : ℕ}
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64) (hPL : Lvm.X.rd s.M pLAddr = toWord pL) :
    semXIR I (walkPre4Dyn bX pLAddr) s = semXIR I (walkPre4 bX pL) s := by
  have hs := hM.1; have hc1 : Lvm.X.rd s.M cOne = 1 := hM.2 0 (by decide); simp only [regs] at hs hpR
  have hA : rA < s.M.size := by unfold rA; omega
  have hP : rP < s.M.size := by unfold rP; omega
  have hXA : rXA < s.M.size := by unfold rXA; omega
  have hN : rN < s.M.size := by unfold rN; omega
  have hneA : rA ≠ pLAddr := by unfold rA; omega
  let p1 : XIR := .seq (.blk [.const rA (toWord pLAddr)])
    (.seq (.load rP rA) (.blk [.op .add rP rP cOne, .const rXA (BitVec.ofNat 64 bX)]))
  have wfp1 : WF p1 := by simp +decide [p1, WF, Prim.dst, rA, rP, rXA]
  have hMp1 := inv_sem I wfp1 hM
  have hPL1 : Lvm.X.rd (semXIR I p1 s).M pLAddr = toWord pL := by
    rw [hframe I p1 s (by simp +decide [p1, Lo, Prim.dst, regs, rA, rP, rXA]) pLAddr (by simp only [regs]; omega), hPL]
  unfold walkPre4Dyn walkPre4
  rw [semXIR_seq, readAtDyn_eq_readAt I _ hMp1 (by simp only [regs]; omega) hp64 hPL1, semXIR_seq]
  simp only [readAt, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  rw [rd_set_self hA, toNat_toWord hp64, rd_set_ne hneA, hPL]
  simp (disch := first | decide | ((try simp only [size_set]); omega)) only [rd_set_self, rd_set_ne]
  rw [hc1, add_one_toWord]
  congr 1
  apply mem_eq_of_rd (by simp)
  intro i
  simp only [rd_set, size_set, toWord]
  by_cases hiN : rN = i
  · subst hiN; simp [hN, hA]
  · by_cases hiA : rA = i
    · subst hiA; simp [hiN, hA]
    · by_cases hiXA : rXA = i
      · subst hiXA; simp [hiN, hiA, hXA]
      · by_cases hiP : rP = i
        · subst hiP; simp [hiN, hiA, hiXA, hP]
        · simp [hiN, hiA, hiXA, hiP]

theorem idxIR4TDyn_eq_and_bounds {bX pLAddr pL : ℕ} (hpR : regs ≤ pLAddr) (hpB : pLAddr < bX)
    (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (hPL : Lvm.X.rd s.M pLAddr = toWord pL) :
    semXIR (extractorInput c π L).toArray (idxIR4TDyn bX pLAddr) s =
      semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s ∧
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length (idxIR4TDyn bX pLAddr) s := by
  set I := (extractorInput c π L).toArray with hI
  set t := (extractorInput c π L).length
  have hp64 : pLAddr < 2 ^ 64 := by omega
  have hbX : regs ≤ bX := by omega
  have hend := tape_entries_end4 c π L hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
  have hn : I.getD pL 0 = toWord L.length := by rw [hI, getD_toArray]; exact tape_getD_posL4 c π L hs
  have hn2 : L.length < 2 ^ 62 := by (clear * - hs ht hend h5; omega)
  have hcnt : (I.getD pL 0).toNat ≤ t / 5 := tape_count_le4 c π L hs ht
  have hWPre := walkPre4Dyn_eq I s hM (bX := bX) hpR hp64 hPL
  have hWalkEq : semXIR I (walkIR4Dyn bX pLAddr) s = semXIR I (walkIR4 bX pL) s := by
    unfold walkIR4Dyn walkIR4; rw [semXIR_seq, semXIR_seq, hWPre]
  have hWalkPL : Lvm.X.rd (semXIR I (walkIR4 bX pL) s).M pLAddr = toWord pL := by
    -- `walkIR4 bX pL` only stores at `bX + k` for `k < L.length`, never at `pLAddr < bX`
    have hprePL : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M pLAddr = toWord pL := by
      rw [hframe I _ s (by simp +decide [walkPre4, readAt, Lo, Prim.dst, regs, rP, rXA, rA, rN]) pLAddr hpR, hPL]
    have hpreXA : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M rXA = toWord bX := by
      have hs0 := hM.1; simp only [regs] at hs0
      simp only [walkPre4, readAt, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [size_set, rXA]; omega)]; rfl
    have hpreN : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M rN = toWord L.length := by
      rw [walkPre4, rd_seq_readAt I _ s (by simp +decide [WF, Prim.dst, rP, rXA]) hM (by decide) (by omega), hn]
    have hMw0 := inv_sem I (P := walkPre4 bX pL) (by simp +decide [walkPre4, readAt, WF, Prim.dst, rP, rXA, rA, rN]) hM
    have hz0 : (semXIR I (walkPre4 bX pL) s).M.size = s.M.size := size_sem ..
    rw [walkIR4, semXIR_seq]
    generalize semXIR I (walkPre4 bX pL) s = s0 at hprePL hpreXA hpreN hMw0 hz0
    have hs0 := hMw0.1; simp only [regs] at hs0
    have hloop : ∀ (m : ℕ) (st : St) (k : ℕ), Inv st.M → st.M.size = s.M.size →
        Lvm.X.rd st.M rXA = toWord (bX + k) → k + m ≤ L.length → Lvm.X.rd st.M pLAddr = toWord pL →
        Lvm.X.rd (iterL (semXIR I walkBody) rCW m st).M pLAddr = toWord pL := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ _ h; exact h
      | succ m ih =>
        intro st k hMs hstz hXA hkm hP'
        have hloB : Lo (.seq (.input rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
            .op .add rP rP rKc, .op .add rXA rXA cOne]))) := by
          simp +decide [ceil8Ps, Lo, Prim.dst, regs, rQL, rT1, rT2, rKc, rP, rXA]
        have hPL' : Lvm.X.rd (semXIR I walkBody st).M pLAddr = Lvm.X.rd st.M pLAddr := by
          rw [walkBody, semXIR_seq, hframe I _ _ hloB pLAddr hpR]
          have hst := rd_storeM (a := rXA) (v := rP) hMs hXA (by omega) (by omega) (by rw [hstz]; omega)
            (by decide) (by decide) (i := pLAddr) (by simp only [regs, cTmp] at hpR ⊢; omega)
          simpa [semXIR, show pLAddr ≠ bX + k by omega] using hst
        have hwfB : WF walkBody := by simp +decide [walkBody, ceil8Ps, WF, Prim.dst, cTmp, rQL, rT1, rT2, rKc, rP, rXA]
        have hMs' := inv_sem I hwfB hMs
        have hXA' : Lvm.X.rd (semXIR I walkBody st).M rXA = toWord (bX + (k + 1)) := by
          have h1 : Lvm.X.rd (storeM st.M rXA rP) rXA = toWord (bX + k) := by
            have hst := rd_storeM (a := rXA) (v := rP) hMs hXA (by omega) (by omega) (by rw [hstz]; omega)
              (by decide) (by decide) (i := rXA) (by decide)
            rw [hst, if_neg (by simp only [regs, rXA] at hbX ⊢; omega), hXA]
          have hMst : Inv (storeM st.M rXA rP) := inv_sem I (P := .store rXA rP) (by simp +decide [WF, cTmp]) hMs
          let tailB : XIR := .seq (.input rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5, .op .add rP rP rKc]))
          have hwfT : WF tailB := by simp +decide [tailB, ceil8Ps, WF, Prim.dst, rQL, rT1, rT2, rKc, rP]
          have hXA_t : Lvm.X.rd (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M rXA = toWord (bX + k) :=
            (frame I tailB _ hwfT hMst rXA (by decide)
              (by simp +decide [tailB, ceil8Ps, Writes, Prim.dst, rQL, rT1, rT2, rKc, rP, rXA])).trans h1
          have hMt := inv_sem I hwfT (s := ⟨storeM st.M rXA rP, st.o⟩) hMst
          have hst_t := hMt.1; have hc1t : Lvm.X.rd (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M cOne = 1 := hMt.2 0 (by decide)
          simp only [regs] at hst_t
          have heqB : semXIR I walkBody st =
              semXIR I (.blk [.op .add rXA rXA cOne]) (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩) := by
            simp only [walkBody, tailB, semXIR_seq, semXIR, runPrims, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [heqB]
          simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
            rd_set_self (show rXA < (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M.size by change 77 < _; omega),
            hXA_t, hc1t, add_one_toWord, Nat.add_assoc]
        simp only [iterL]
        exact ih (decS rCW (semXIR I walkBody st)) (k + 1)
          (inv_decS hMs' (by decide)) (by rw [size_decS, size_sem, hstz])
          (by rw [rd_decS (by decide), hXA']) (by omega)
          (by rw [rd_decS (by simp only [rCW, regs] at hpR ⊢; omega), hPL', hP'])
    simp only [semXIR, rd_entryT (show rCW < s0.M.size by unfold rCW; omega), hpreN,
      toNat_toWord (show L.length < 2 ^ 64 by omega)]
    exact hloop L.length ⟨entryT rCW rN s0.M, s0.o⟩ 0
      (inv_of_frame hMw0 (size_entryT ..) (fun i hi => entryT_frame _ (by unfold rCW; omega)))
      (by rw [size_entryT, hz0])
      (by rw [entryT_frame _ (by decide), hpreXA]; rfl) (by omega)
      (by rw [entryT_frame _ (by simp only [rCW, regs] at hpR ⊢; omega), hprePL])
  -- Now prove sortIR4TDyn equals sortIR4T and BoundsOk holds
  have hSPre : ∀ sW : St, Inv sW.M → Lvm.X.rd sW.M pLAddr = toWord pL →
      semXIR I (sortPre4Dyn bX pLAddr) sW = semXIR I (sortPre4 bX pL) sW := fun sW hMW hPLW => by
    unfold sortPre4Dyn sortPre4
    rw [semXIR_seq, semXIR_seq, readAtDyn_eq_readAt I sW hMW hpR hp64 hPLW]
  have hPPre : ∀ sP : St, Inv sP.M → Lvm.X.rd sP.M pLAddr = toWord pL →
      semXIR I (passPre4Dyn pLAddr) sP = semXIR I (passPre4 pL) sP := fun sP hMP hPLP => by
    have hwf0 : WF (.blk [.const rI 0, .const rIE 0, .const rJ 0, .const rJE 0, .const rKk 0]) := by
      simp +decide [WF, Prim.dst, rI, rIE, rJ, rJE, rKk]
    have hlo0 : Lo (.blk [.const rI 0, .const rIE 0, .const rJ 0, .const rJE 0, .const rKk 0]) := by
      simp +decide [Lo, Prim.dst, regs, rI, rIE, rJ, rJE, rKk]
    unfold passPre4Dyn passPre4
    rw [semXIR_seq, semXIR_seq]
    exact readAtDyn_eq_readAt I _ (inv_sem I hwf0 hMP) hpR hp64 (by rw [hframe I _ sP hlo0 pLAddr hpR, hPLP])
  have hPassEq : ∀ sP : St, Inv sP.M → Lvm.X.rd sP.M pLAddr = toWord pL →
      semXIR I (passIR4TDyn pLAddr) sP = semXIR I (passIR4T pL) sP := fun sP hMP hPLP => by
    unfold passIR4TDyn passIR4T
    rw [semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, hPPre sP hMP hPLP]
  have hPassPL : ∀ (sP : St) (S D w : ℕ), Inv sP.M → bX ≤ D → D + L.length < 2 ^ 64 →
      Lay S D L.length w sP.M.size →
      Lvm.X.rd sP.M rSrc = toWord S → Lvm.X.rd sP.M rDst = toWord D → Lvm.X.rd sP.M rW2 = toWord w →
      Lvm.X.rd sP.M rN = toWord L.length → Lvm.X.rd sP.M pLAddr = toWord pL →
      Lvm.X.rd (semXIR I (passIR4T pL) sP).M pLAddr = toWord pL := by
    intro sP S D w hMP hDbX hD64 hLayP hSrcP hDstP hWP hNP hPLP
    have hlo0 : Lo (passPre4 pL) := by simp +decide [passPre4, readAt, Lo, Prim.dst, regs, rI, rIE, rJ, rJE, rKk, rA, rNS]
    have hwf0 : WF (passPre4 pL) := by simp +decide [passPre4, readAt, WF, Prim.dst, rI, rIE, rJ, rJE, rKk, rA, rNS]
    have hM0 := inv_sem I hwf0 hMP
    have hPL0 : Lvm.X.rd (semXIR I (passPre4 pL) sP).M pLAddr = toWord pL := by rw [hframe I _ sP hlo0 pLAddr hpR, hPLP]
    have hcnt0 : Lvm.X.rd (semXIR I (passPre4 pL) sP).M rNS = toWord L.length := by
      rw [passPre4, rd_seq_readAt I _ sP (by simp +decide [WF, Prim.dst, rI, rIE, rJ, rJE, rKk]) hMP (by decide) (by omega), hn]
    have hR0 : Regs (semXIR I (passPre4 pL) sP).M S D L.length w ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd sP.M (D + a)⟩ := by
      have hsP := hMP.1; simp only [regs] at hsP
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [passPre4, readAt, semXIR, runPrims, List.foldl, Prim.run] <;>
      simp (disch := first | decide | (simp only [size_set, rI, rIE, rJ, rJE, rKk, rNS, rA]; omega)) only [rd_set_self, rd_set_ne] <;>
      first | exact hWP | exact hNP | exact hSrcP | exact hDstP | rfl
    have hH0 := hframe I _ sP hlo0
    have hz0 := size_sem I (passPre4 pL) sP
    have hloSw : Lo (.blk swapPs) := by simp +decide [Lo, swapPs, minPs, Prim.dst, regs, rV, rSrc, rDst, rW2, rT1, rT2, rKc]
    rw [passIR4T, semXIR_seq, hframe I _ _ hloSw pLAddr hpR, semXIR_seq]
    generalize semXIR I (passPre4 pL) sP = s0 at hM0 hPL0 hcnt0 hR0 hH0 hz0
    have hs0 := hM0.1; simp only [regs] at hs0
    have e : semXIR I (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT) s0 =
        iterL (semXIR I stepIRT) rCS L.length ⟨entryT rCS rNS s0.M, s0.o⟩ := by
      simp only [semXIR, rd_entryT (show rCS < s0.M.size by unfold rCS; omega), hcnt0,
        toNat_toWord (show L.length < 2 ^ 64 by omega)]
    rw [e]
    have hRel0 : Lvm.X.Rel S D L.length w (fun a => Lvm.X.rd sP.M (S + a)) (entryT rCS rNS s0.M)
        ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd sP.M (D + a)⟩ :=
      Lvm.X.Rel.set (M := s0.M) ⟨hM0, hR0, fun a _ => hH0 _ (le_trans hLayP.rS (by omega)),
        fun a _ => hH0 _ (le_trans hLayP.rD (by omega)), by simp [Bnd]⟩ (by decide) (by decide) (by decide) hLayP.rS hLayP.rD _
    have hloop : ∀ (m : ℕ) (st : St) (σ : MS), Lay S D L.length w st.M.size →
        Lvm.X.Rel S D L.length w (fun a => Lvm.X.rd sP.M (S + a)) st.M σ → σ.k + m = L.length →
        Lvm.X.rd st.M pLAddr = toWord pL →
        Lvm.X.rd (iterL (semXIR I stepIRT) rCS m st).M pLAddr = toWord pL := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ h; exact h
      | succ m ih =>
        intro st σ hL' hR' hm' hP'
        obtain ⟨h1, h2⟩ := stepIRT_sem I st hL' hR' (by omega)
        have hstepPL : Lvm.X.rd (semXIR I stepIRT st).M pLAddr = toWord pL := by
          have hlo1 : Lo (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) :=
            ⟨lo_blockIR, lo_flagsIR, lo_chooseIRT, by simp +decide [advIR, Lo, Prim.dst, regs, rAd, rI, rJ]⟩
          have hwf1 : WF (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) :=
            ⟨wf_blockIR, wf_flagsIR, wf_chooseIRT, by simp +decide [advIR, WF, Prim.dst, rAd, rI, rJ]⟩
          have hM1 := inv_sem I hwf1 hR'.inv
          have hH1 := hframe I _ st hlo1 pLAddr hpR
          have hsz1 : (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M.size = st.M.size := size_sem ..
          have hDst1 : Lvm.X.rd (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M rDst = toWord D := by
            have hnw : ¬ Writes (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) rDst :=
              not_or.mpr ⟨by simp +decide [blockIR, minPs, Writes, Prim.dst, rG, rH, rI, rIE, rJ, rJE, rV, rT1, rT2, rKc, rDst],
                not_or.mpr ⟨by simp +decide [flagsIR, Writes, Prim.dst, rG, rH, rI, rIE, rJ, rJE, rDst],
                  not_or.mpr ⟨nw_chooseIRT rDst (by simp [regL]), by simp +decide [advIR, Writes, Prim.dst, rAd, rI, rJ, rDst]⟩⟩⟩
            exact (frame I _ st hwf1 hR'.inv rDst (by decide) hnw).trans hR'.rg.D
          have hKk1 : Lvm.X.rd (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M rKk = toWord σ.k := by
            have hnw : ¬ Writes (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) rKk :=
              not_or.mpr ⟨by simp +decide [blockIR, minPs, Writes, Prim.dst, rG, rH, rI, rIE, rJ, rJE, rV, rT1, rT2, rKc, rKk],
                not_or.mpr ⟨by simp +decide [flagsIR, Writes, Prim.dst, rG, rH, rI, rIE, rJ, rJE, rKk],
                  not_or.mpr ⟨nw_chooseIRT rKk (by simp [regL]), by simp +decide [advIR, Writes, Prim.dst, rAd, rI, rJ, rKk]⟩⟩⟩
            exact (frame I _ st hwf1 hR'.inv rKk (by decide) hnw).trans hR'.rg.k
          have hst : semXIR I stepIRT st =
              semXIR I tailIR (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st) := by
            simp only [stepIRT, semXIR_seq]
          rw [hst]
          generalize semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st = s1 at hM1 hH1 hsz1 hDst1 hKk1
          let pre : XIR := .seq (.load rV rAd) (.blk [.op .add rAd rDst rKk, .op .add rKk rKk cOne])
          have hlo2 : Lo pre := by simp +decide [pre, Lo, Prim.dst, regs, rV, rAd, rKk]
          have hwf2 : WF pre := by simp +decide [pre, WF, Prim.dst, rV, rAd, rKk]
          have hM2 := inv_sem I hwf2 hM1
          have hAd2 : Lvm.X.rd (semXIR I pre s1).M rAd = toWord (D + σ.k) := by
            have hs1 := hM1.1; simp only [regs] at hs1
            simp only [pre, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
            simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hDst1, hKk1, add_toWord]
          have hH2 := hframe I pre s1 hlo2 pLAddr hpR
          have hsz2 : (semXIR I pre s1).M.size = st.M.size := (size_sem I pre s1).trans hsz1
          rw [show semXIR I tailIR s1 = semXIR I (.store rAd rV) (semXIR I pre s1) from by simp [tailIR, pre, semXIR_seq]]
          change Lvm.X.rd (storeM (semXIR I pre s1).M rAd rV) pLAddr = toWord pL
          have hstM := rd_storeM (a := rAd) (v := rV) hM2 hAd2 (le_trans hL'.rD (by omega)) (by omega)
            (by rw [hsz2]; have := hL'.sD; omega) (by decide) (by decide)
            (i := pLAddr) (by simp only [regs, cTmp] at hpR ⊢; omega)
          rw [hstM, if_neg (by omega), hH2, hH1, hP']
        simp only [iterL]
        exact ih _ _ (by rw [size_decS, size_sem]; exact hL') (h1.decS hL'.rS hL'.rD) (by rw [h2]; omega)
          (by rw [rd_decS (by simp only [rCS, regs] at hpR ⊢; omega), hstepPL])
    exact hloop L.length ⟨entryT rCS rNS s0.M, s0.o⟩ _ (by rw [size_entryT, hz0]; exact hLayP) hRel0 (by simp)
      (by rw [entryT_frame _ (by simp only [rCS, regs] at hpR ⊢; omega), hPL0])
  -- Induct over the 64 merge passes (abstracting `sW`, `sS`, `T` cleanly to avoid `whnf` unfolding `walkIR4`/`passIR4T`)
  have hMW : Inv (semXIR I (walkIR4 bX pL) s).M := inv_sem I (wf_walkIR4 bX pL) hM
  have hWsz : (semXIR I (walkIR4 bX pL) s).M.size = s.M.size := size_sem ..
  have hP0 : WF (sortPre4 bX pL) := by simp +decide [sortPre4, readAt, WF, Prim.dst, rN, rA, rW2, rSrc, rDst, rNP]
  have hlo0 : Lo (sortPre4 bX pL) := by simp +decide [Lo, sortPre4, readAt, Prim.dst, regs, rN, rA, rW2, rSrc, rDst, rNP]
  have hSPreW := hSPre (semXIR I (walkIR4 bX pL) s) hMW hWalkPL
  have hSafe := safe_idxIR4T bX pL (I := I) (t := t) (by omega) hcnt
  have hRef := boundsOk_of_safe hSafe (wf_idxIR4T bX pL) s hM
  have hRefW1 : BoundsOk I t (.loopT rCW rN ⟨0, 1, 5⟩ walkBody) (semXIR I (walkPre4 bX pL) s) := hRef.1.2
  have hRefS : BoundsOk I t (sortIR4T bX pL) (semXIR I (walkIR4 bX pL) s) := hRef.2
  have hNL : ∀ {P : XIR}, NoLoopT P → ∀ st, BoundsOk I t P st := by
    intro P
    induction P with
    | blk _ | load _ _ | store _ _ | input _ _ | out _ => intro _ _; trivial
    | seq p q ihp ihq => intro h st; exact ⟨ihp h.1 st, ihq h.2 _⟩
    | ite c p q ihp ihq =>
      intro h st; simp only [BoundsOk]; split
      · exact ihq h.2 st
      · exact ihp h.1 st
    | loopK c n K b ih => intro h st _ _; exact ih h _
    | loopT _ _ _ _ => intro h; exact False.elim h
  have hSortAndBounds : ∀ (sW : St), Inv sW.M → sW.M.size = s.M.size → Lvm.X.rd sW.M pLAddr = toWord pL →
      BoundsOk I t (sortIR4T bX pL) sW →
      semXIR I (sortIR4TDyn bX pLAddr) sW = semXIR I (sortIR4T bX pL) sW ∧
      BoundsOk I t (sortIR4TDyn bX pLAddr) sW := by
    intro sW hMW' hWsz' hWalkPL' hRefS'
    have hSPreW' := hSPre sW hMW' hWalkPL'
    have h0 : Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rN = toWord L.length ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rW2 = toWord 1 ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rSrc = toWord bX ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rDst = toWord (bX + L.length) ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rNP = 64 := by
      have hN := rd_readAt I sW hMW' (d := rN) (pos := pL) (by decide) (by omega)
      have hM' := inv_sem I (P := readAt rN pL) (by simp +decide [readAt, WF, Prim.dst, rN, rA]) hMW'
      rw [hn] at hN; rw [sortPre4, semXIR_seq]
      generalize semXIR I (readAt rN pL) sW = s' at hN hM'
      have hs' := hM'.1; simp only [regs] at hs'
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | (simp only [size_set, rN, rW2, rSrc, rDst, rNP]; omega)) only [rd_set_self, rd_set_ne]
      · exact hN
      · rfl
      · rfl
      · rw [hN]; exact add_toWord _ _
    have hM0 := inv_sem I hP0 hMW'
    have hPL0 : Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M pLAddr = toWord pL := by
      rw [hframe I _ sW hlo0 pLAddr hpR, hWalkPL']
    have hz0 : (semXIR I (sortPre4 bX pL) sW).M.size = s.M.size := by rw [size_sem, hWsz']
    have hRefLoop : BoundsOk I t (.loopK rCP rNP 64 (passIR4T pL)) (semXIR I (sortPre4 bX pL) sW) := hRefS'.2
    have hLay : ∀ p, Lay (baseX4 bX L.length p) (baseX4 bX L.length (p + 1)) L.length (wseq L.length p) s.M.size := fun p => by
      have := wseq_le L.length p
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, this, wseq_pos (p := p)⟩ <;>
        unfold baseX4 <;> simp only [regs] at hbX ⊢ <;> split_ifs <;> omega
    have hPI_gen : ∀ (T : St), Inv T.M → T.M.size = s.M.size →
        Lvm.X.rd T.M rSrc = toWord (baseX4 bX L.length 0) →
        Lvm.X.rd T.M rDst = toWord (baseX4 bX L.length 1) →
        Lvm.X.rd T.M rW2 = toWord (wseq L.length 0) →
        Lvm.X.rd T.M rN = toWord L.length →
        Lvm.X.rd T.M pLAddr = toWord pL →
        ∀ p, Inv (iterL (semXIR I (passIR4T pL)) rCP p T).M ∧
          (iterL (semXIR I (passIR4T pL)) rCP p T).M.size = s.M.size ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rSrc = toWord (baseX4 bX L.length p) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rDst = toWord (baseX4 bX L.length (p + 1)) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rW2 = toWord (wseq L.length p) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rN = toWord L.length ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M pLAddr = toWord pL ∧
          iterL (semXIR I (passIR4TDyn pLAddr)) rCP p T = iterL (semXIR I (passIR4T pL)) rCP p T := by
      intro T hMT hszT hSrcT hDstT hWT hNT hPLT p
      induction p with
      | zero => exact ⟨hMT, hszT, hSrcT, hDstT, hWT, hNT, hPLT, by simp only [iterL]⟩
      | succ p ih =>
        obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih
        rw [iterL_succ', iterL_succ', i8]
        generalize iterL (semXIR I (passIR4T pL)) rCP p T = cur at i1 i2 i3 i4 i5 i6 i7 ⊢
        have hL := hLay p; rw [← i2] at hL
        obtain ⟨j1, j2, j3, j4, j5, -⟩ := passIR4T_sem (bX := bX) hpL I cur i1 hL hn i3 i4 i5 i6
        have hDge : bX ≤ baseX4 bX L.length (p + 1) := by unfold baseX4; split_ifs <;> omega
        have hD64 : baseX4 bX L.length (p + 1) + L.length < 2 ^ 64 := by unfold baseX4; split_ifs <;> omega
        have hPLNext := hPassPL cur _ _ _ i1 hDge hD64 hL i3 i4 i5 i6 i7
        have heqNext : decS rCP (semXIR I (passIR4TDyn pLAddr) cur) =
            decS rCP (semXIR I (passIR4T pL) cur) := congrArg (decS rCP) (hPassEq cur i1 i7)
        refine ⟨inv_decS j1 (by decide),
          by rw [size_decS, size_sem, i2], ?_, ?_, ?_, ?_, ?_, heqNext⟩
        · rw [rd_decS (by decide), j2]
        · exact (rd_decS (by decide) _).trans (j3.trans (congrArg toWord (baseX4_two bX L.length p).symm))
        · exact (rd_decS (by decide) _).trans (j4.trans (by simp only [wseq]))
        · rw [rd_decS (by decide), j5]
        · rw [rd_decS (by simp only [rCP, regs] at hpR ⊢; omega), hPLNext]
    unfold sortIR4TDyn sortIR4T
    dsimp only [BoundsOk]
    rw [semXIR_seq, semXIR_seq, hSPreW']
    generalize semXIR I (sortPre4 bX pL) sW = sS at h0 hM0 hPL0 hz0 hRefLoop
    obtain ⟨n0, w0, S0, D0, P0⟩ := h0
    have hE : ∀ i, i ≠ rCP → i ≠ cTmp → Lvm.X.rd (entryK rCP rNP 64 sS.M) i = Lvm.X.rd sS.M i :=
      fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hME : Inv (entryK rCP rNP 64 sS.M) :=
      inv_of_frame hM0 (size_entryK ..) fun i hi => hE i (by simp only [rCP]; omega) (by simp only [cTmp]; omega)
    have hPI := hPI_gen ⟨entryK rCP rNP 64 sS.M, sS.o⟩ hME (by rw [size_entryK, hz0])
      (by rw [hE _ (by decide) (by decide), S0]; simp [baseX4])
      (by rw [hE _ (by decide) (by decide), D0]; rfl)
      (by rw [hE _ (by decide) (by decide), w0]; rfl)
      (by rw [hE _ (by decide) (by decide), n0])
      (by rw [hE _ (by simp only [rCP, regs] at hpR ⊢; omega) (by simp only [cTmp, regs] at hpR ⊢; omega), hPL0])
    refine ⟨?_, hNL (by simp [sortPre4Dyn, readAtDyn, NoLoopT]) sW, ?_⟩
    · simp only [semXIR, entryK64 hM0 P0]
      exact (hPI 64).2.2.2.2.2.2.2
    · intro j hj
      obtain ⟨i1, -, -, -, -, -, i7, i8⟩ := hPI j
      have hrefJ := hRefLoop j hj
      rw [i8]
      exact ⟨⟨hNL (by simp [passPre4Dyn, readAtDyn, NoLoopT]) _, by rw [hPPre _ i1 i7]; exact hrefJ.1.2⟩, trivial⟩
  obtain ⟨hSortEq, hSortBnd⟩ := hSortAndBounds (semXIR I (walkIR4 bX pL) s) hMW hWsz hWalkPL hRefS
  refine ⟨by unfold idxIR4TDyn idxIR4T; rw [semXIR_seq, semXIR_seq, hWalkEq, hSortEq], ?_⟩
  refine ⟨⟨hNL (by simp [walkPre4Dyn, readAtDyn, NoLoopT]) s, by rw [hWPre]; exact hRefW1⟩, ?_⟩
  rw [hWalkEq]; exact hSortBnd

/-! ## 6. Lookups on `SortedT4`: legacy P17 (`lookTIR`), `sep` (`lookSepDyn`), MCHG (`lookMchgDyn`) -/

/-- Fold tag comparison `sortTagW(I[rX])` vs compile-time target `st ∈ {3, 4}` on top of `rF`. -/
def cmpTagHiIR (st : ℕ) : XIR :=
  .seq (.input rQL rX) (.blk (tagPs rKa rQL ++
    [.const rKc (toWord st), .op .ltu rG rKa rKc, .op .eq rH rKa rKc, .op .and rH rH rF, .op .or rF rG rH]))

/-- Conjoin `sortTagW(I[rX]) = 3` (`qTag = 0`, P17 & Pure-Leaf_16) into `rFd`. -/
def eqTag3IR : XIR :=
  .seq (.input rQL rX) (.blk
    [.const rKc 64, .op .eq rH rQL rKc,
     .const rKc 256, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
     .const rKc 512, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
     .const rKc 1024, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
     .op .and rFd rFd rH])

/-- Conjoin `sortTagW(I[rX]) = 4` (`qTag = 3`, FS) into `rFd`. -/
def eqTag4IR : XIR :=
  .seq (.input rQL rX) (.blk (tagPs rKa rQL ++
    [.const rKc 4, .op .eq rH rKa rKc, .op .and rFd rFd rH]))

def ansLtHiIR (st : ℕ) : XIR := .seq ansLtIR (cmpTagHiIR st)

def bsBodyHi (st bX : ℕ) : XIR :=
  .ite rLn (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
      .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.seq (.load rX rAd)
    (.seq (ansLtHiIR st) (.ite rF (.blk [.op .add rLo rMd cOne, .op .sub rLn rLn rHf,
      .op .sub rLn rLn cOne]) (.blk [.op .or rLn rHf rHf]))))) (.blk [])

/-- Legacy P17 tag-3 (`qTag = 0`) lookup (`mode = 0` full 256-bit, `mode = 1` 228-bit projected). -/
def lookTIR (mode bX pL : ℕ) : XIR :=
  .seq (lookPre4 pL) (.seq (.loopK rCB rNB 64 (bsBodyHi 3 bX))
    (.seq (if mode = 0 then foundIR4 bX else foundProjectedIR bX) eqTag3IR))

/-- Dynamic-`pL` `lookPre4`. -/
def lookPre4Dyn (pLAddr : ℕ) : XIR :=
  .seq (readAtDyn rN pLAddr) (.blk [.const rLo 0, .op .or rLn rN rN, .const rNB 64])

/-- Dynamic-`pL` commit-freeze `sep` lookup (tag `4`, full 256-bit answer match). -/
def lookSepDyn (bX pLAddr : ℕ) : XIR :=
  .seq (lookPre4Dyn pLAddr) (.seq (.loopK rCB rNB 64 (bsBodyHi 4 bX))
    (.seq (foundIR4 bX) eqTag4IR))

/-- Compare masked word 2 (`I[rPa + 2] &&& rV`) against `rQ2` and fold into `rF`. -/
def cmpTWord2Mchg : XIR :=
  .seq (.blk [.const rKc 2, .op .add rAd rPa rKc])
    (.seq (.input rKa rAd)
      (.blk [.op .and rKa rKa rV,
        .op .ltu rG rKa rQ2, .op .eq rH rKa rQ2, .op .and rH rH rF, .op .or rF rG rH]))

/-- Inner comparison body when `I[rX] = targetLenMchg st` (equal sortTag): compare `(hdr, a0, a1, a2 &&& rV, a3 &&& rMkM)`.
Uses loop-invariant `rMkM = mchgMask64 (rHdr % 16)` and `rV = mchgMask2_64 (rHdr % 16)` hoisted out of the 64-step binary search! -/
def ansLtMchgBody : XIR :=
  .seq (aposIR rPa rX)
    (.seq (.blk [.op .sub rAd rPa cOne]) (.seq (.input rHa rAd)
      (.seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.seq (.input rKa rAd)
        (.seq (.blk [.op .and rKa rKa rMkM])
          (.seq (.blk [.op .ltu rF rKa rQ3])
            (.seq cmpTWord2Mchg (.seq (cmpTWord 1 rQ1) (.seq (cmpTWord 0 rQ0)
              (.blk [.op .ltu rG rHa rHdr, .op .eq rH rHa rHdr, .op .and rH rH rF, .op .or rF rG rH]))))))))))

/-- Fast tag-less comparison when `I[rX] ≠ targetLenMchg st` (`st ∈ {0, 1, 2}`). -/
def tagLtMchgPs : ℕ → List Prim
  | 0 => [.const rF 0]
  | 1 => [.const rKc 69, .op .eq rF rQL rKc]
  | _ => [.const rKc 69, .op .eq rF rQL rKc, .const rKc 349, .op .eq rG rQL rKc, .op .or rF rF rG]

def ansLtMchgIR (st : ℕ) : XIR :=
  .seq (.input rQL rX)
    (.seq (.blk [.const rKc (toWord (targetLenMchg st)), .op .eq rH rQL rKc])
      (.ite rH ansLtMchgBody (.blk (tagLtMchgPs st))))

def bsBodyMchg (st bX : ℕ) : XIR :=
  .ite rLn (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
      .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.seq (.load rX rAd)
    (.seq (ansLtMchgIR st) (.ite rF (.blk [.op .add rLo rMd cOne, .op .sub rLn rLn rHf,
      .op .sub rLn rLn cOne]) (.blk [.op .or rLn rHf rHf]))))) (.blk [])

def foundMchgIR (st bX : ℕ) : XIR :=
  .seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc])
    (.seq (.load rX rAd)
      (.seq (aposIR rPa rX)
        (.seq (.input rQL rX)
          (.seq (.blk [.op .sub rAd rPa cOne]) (.seq (.input rHa rAd)
            (.seq (.blk [.op .ltu rFd rLo rN,
              .const rKc (toWord (targetLenMchg st)), .op .eq rH rQL rKc, .op .and rFd rFd rH,
              .op .eq rH rHa rHdr, .op .and rFd rFd rH,
              .op .ltu rH rX crSep, .op .and rFd rFd rH])
              (.seq (eqTWord 0 rQ0) (.seq (eqTWord 1 rQ1)
                (.seq (.blk [.const rKc 2, .op .add rAd rPa rKc]) (.seq (.input rKa rAd)
                  (.seq (.blk (mchgMask2Ps rKa rHa)) (.seq (.blk [.op .eq rH rKa rQ2, .op .and rFd rFd rH])
                    (.seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.seq (.input rKa rAd)
                      (.seq (.blk (mchgMaskPs rKa rHa))
                        (.blk [.op .eq rH rKa rQ3, .op .and rFd rFd rH]))))))))))))))))

/-- Dynamic-`pL` MCHG lookup (`st ∈ {0, 1, 2}`: `0 = 69 B`, `1 = 349 B`, `2 = 261 B`),
searching `(st, rHdr, rQ0..rQ3)` and checking commit-freeze `rX < crSep`.
Hoists `mchgMaskRegPs rHdr` once before the 64-step binary search (`-1,449` steps/lookup!). -/
def lookMchgDyn (st bX pLAddr : ℕ) : XIR :=
  .seq (lookPre4Dyn pLAddr)
    (.seq (.blk (mchgMaskRegPs rHdr))
      (.seq (.loopK rCB rNB 64 (bsBodyMchg st bX)) (foundMchgIR st bX)))

/-! ## 7. Structural properties, costs, and exact semantics of `lookTIR`, `lookSepDyn`, `lookMchgDyn` -/

theorem wf_cmpTagHiIR (st : ℕ) : WF (cmpTagHiIR st) := by
  simp +decide [cmpTagHiIR, tagPs, WF, Prim.dst, rQL, rKc, rT1, rT2, rKa, rG, rH, rF]

theorem lo_cmpTagHiIR (st : ℕ) : Lo (cmpTagHiIR st) := by
  simp +decide [cmpTagHiIR, tagPs, Lo, Prim.dst, regs, rQL, rKc, rT1, rT2, rKa, rG, rH, rF]

theorem wf_eqTag3IR : WF eqTag3IR := by
  simp +decide [eqTag3IR, WF, Prim.dst, rQL, rKc, rH, rT2, rFd]

theorem lo_eqTag3IR : Lo eqTag3IR := by
  simp +decide [eqTag3IR, Lo, Prim.dst, regs, rQL, rKc, rH, rT2, rFd]

theorem wf_eqTag4IR : WF eqTag4IR := by
  simp +decide [eqTag4IR, tagPs, WF, Prim.dst, rQL, rKc, rT1, rT2, rKa, rH, rFd]

theorem lo_eqTag4IR : Lo eqTag4IR := by
  simp +decide [eqTag4IR, tagPs, Lo, Prim.dst, regs, rQL, rKc, rT1, rT2, rKa, rH, rFd]

theorem wf_ansLtHiIR (st : ℕ) : WF (ansLtHiIR st) := ⟨wf_ansLtIR, wf_cmpTagHiIR st⟩

theorem wf_bsBodyHi (st bX : ℕ) : WF (bsBodyHi st bX) := by
  refine ⟨?_, by simp +decide [WF]⟩
  simp +decide [WF, Prim.dst, rKc, rHf, rMd, rAd, rX, rLo, rLn, wf_ansLtHiIR]

theorem lo_bsBodyHi (st bX : ℕ) : Lo (bsBodyHi st bX) := by
  simp +decide [bsBodyHi, ansLtHiIR, ansLtIR, aposIR, ceil8Ps, cmpTWord, cmpTagHiIR, tagPs, Lo,
    Prim.dst, regs, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rLo, rLn]

theorem wf_lookTIR (mode bX pL : ℕ) : WF (lookTIR mode bX pL) := by
  unfold lookTIR
  split_ifs
  · simp +decide [lookPre4, readAt, foundIR4, aposIR, ceil8Ps, eqTWord, eqTag3IR,
      bsBodyHi, ansLtHiIR, ansLtIR, cmpTWord, cmpTagHiIR, tagPs, WF, Writes, Prim.dst,
      rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rFd,
      cTmp, regs]
  · simp +decide [lookPre4, readAt, foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord, eqTag3IR,
      bsBodyHi, ansLtHiIR, ansLtIR, cmpTWord, cmpTagHiIR, tagPs, WF, Writes, Prim.dst,
      rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rFd,
      cTmp, regs]

theorem loK_lookTIR (mode bX pL : ℕ) : LoK (lookTIR mode bX pL) := by
  unfold lookTIR
  split_ifs <;>
    simp +decide [lookPre4, readAt, foundIR4, foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord,
      eqTag3IR, bsBodyHi, ansLtHiIR, ansLtIR, cmpTWord, cmpTagHiIR, tagPs, LoK, Prim.dst, regs,
      rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rFd]

theorem nw_lookTIR (mode bX pL : ℕ) {r : ℕ} (hr : 117 ≤ r) : ¬ Writes (lookTIR mode bX pL) r := by
  unfold lookTIR
  intro hw
  split_ifs at hw <;>
  · simp only [lookPre4, readAt, foundIR4, foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord,
      eqTag3IR, bsBodyHi, ansLtHiIR, ansLtIR, cmpTWord, cmpTagHiIR, tagPs, Writes, Prim.dst,
      List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, and_false, false_and,
      or_and_right, exists_or, exists_eq_left, exists_false,
      rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rFd, cTmp] at hw
    omega

theorem noLoopT_lookTIR (mode bX pL : ℕ) : NoLoopT (lookTIR mode bX pL) := by
  unfold lookTIR; split_ifs <;>
    simp [lookPre4, readAt, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, cmpTWord, cmpTagHiIR,
      foundIR4, foundProjectedIR, eqTWord, eqProjectedWord, eqTag3IR, NoLoopT]

theorem outs_lookTIR (mode bX pL t : ℕ) : outs (lookTIR mode bX pL) t = 0 := by
  unfold lookTIR; split_ifs <;>
    simp [lookPre4, readAt, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, cmpTWord, cmpTagHiIR,
      foundIR4, foundProjectedIR, eqTWord, eqProjectedWord, eqTag3IR, outs]

theorem hasOut_lookTIR (mode bX pL : ℕ) : hasOut (lookTIR mode bX pL) = false := by
  unfold lookTIR; split_ifs <;>
    simp [lookPre4, readAt, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, cmpTWord, cmpTagHiIR,
      foundIR4, foundProjectedIR, eqTWord, eqProjectedWord, eqTag3IR, hasOut]

theorem wf_lookSepDyn (bX pLAddr : ℕ) : WF (lookSepDyn bX pLAddr) := by
  simp +decide [lookSepDyn, lookPre4Dyn, readAtDyn, foundIR4, aposIR, ceil8Ps, eqTWord, eqTag4IR,
    bsBodyHi, ansLtHiIR, ansLtIR, cmpTWord, cmpTagHiIR, tagPs, WF, Writes, Prim.dst,
    rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rFd,
    cTmp, regs]

theorem loK_lookSepDyn (bX pLAddr : ℕ) : LoK (lookSepDyn bX pLAddr) := by
  simp +decide [lookSepDyn, lookPre4Dyn, readAtDyn, foundIR4, aposIR, ceil8Ps, eqTWord, eqTag4IR,
    bsBodyHi, ansLtHiIR, ansLtIR, cmpTWord, cmpTagHiIR, tagPs, LoK, Prim.dst, regs,
    rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rFd]

theorem nw_lookSepDyn (bX pLAddr : ℕ) {r : ℕ} (hr : 117 ≤ r) : ¬ Writes (lookSepDyn bX pLAddr) r := by
  intro hw
  simp only [lookSepDyn, lookPre4Dyn, readAtDyn, foundIR4, aposIR, ceil8Ps, eqTWord, eqTag4IR,
    bsBodyHi, ansLtHiIR, ansLtIR, cmpTWord, cmpTagHiIR, tagPs, Writes, Prim.dst,
    List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, and_false, false_and,
    or_and_right, exists_or, exists_eq_left, exists_false,
    rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rKa, rG, rH, rF, rFd, cTmp] at hw
  omega

theorem noLoopT_lookSepDyn (bX pLAddr : ℕ) : NoLoopT (lookSepDyn bX pLAddr) := by
  simp [lookSepDyn, lookPre4Dyn, readAtDyn, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, cmpTWord,
    cmpTagHiIR, foundIR4, eqTWord, eqTag4IR, NoLoopT]

theorem outs_lookSepDyn (bX pLAddr t : ℕ) : outs (lookSepDyn bX pLAddr) t = 0 := by
  simp [lookSepDyn, lookPre4Dyn, readAtDyn, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, cmpTWord,
    cmpTagHiIR, foundIR4, eqTWord, eqTag4IR, outs]

theorem hasOut_lookSepDyn (bX pLAddr : ℕ) : hasOut (lookSepDyn bX pLAddr) = false := by
  simp [lookSepDyn, lookPre4Dyn, readAtDyn, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, cmpTWord,
    cmpTagHiIR, foundIR4, eqTWord, eqTag4IR, hasOut]

theorem wf_ansLtMchgBody : WF ansLtMchgBody := by
  simp +decide [ansLtMchgBody, aposIR, ceil8Ps, cmpTWord2Mchg, cmpTWord, WF, Prim.dst,
    rQL, rKc, rT1, rT2, rPa, rAd, rHa, rKa, rF, rG, rH]

theorem wf_ansLtMchgIR (st : ℕ) : WF (ansLtMchgIR st) := by
  match st with
  | 0 | 1 | _ + 2 =>
    simp +decide [ansLtMchgIR, tagLtMchgPs, WF, Prim.dst, rQL, rKc, rH, rF, rG, wf_ansLtMchgBody]

theorem wf_bsBodyMchg (st bX : ℕ) : WF (bsBodyMchg st bX) := by
  refine ⟨?_, by simp +decide [WF]⟩
  simp +decide [WF, Prim.dst, rKc, rHf, rMd, rAd, rX, rLo, rLn, wf_ansLtMchgIR]

theorem lo_bsBodyMchg (st bX : ℕ) : Lo (bsBodyMchg st bX) := by
  match st with
  | 0 | 1 | _ + 2 =>
    simp +decide [bsBodyMchg, ansLtMchgIR, ansLtMchgBody, tagLtMchgPs, aposIR, ceil8Ps,
      cmpTWord2Mchg, cmpTWord, Lo, Prim.dst, regs, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rHa, rKa,
      rF, rG, rH, rLo, rLn]

theorem wf_foundMchgIR (st bX : ℕ) : WF (foundMchgIR st bX) := by
  simp +decide [foundMchgIR, aposIR, ceil8Ps, eqTWord, mchgMask2Ps, mchgMaskPs, mchgMaskRegPs, WF, Prim.dst,
    rKc, rAd, rX, rQL, rT1, rT2, rPa, rHa, rFd, rH, rKa, rMkM]

theorem lo_foundMchgIR (st bX : ℕ) : Lo (foundMchgIR st bX) := by
  simp +decide [foundMchgIR, aposIR, ceil8Ps, eqTWord, mchgMask2Ps, mchgMaskPs, mchgMaskRegPs, Lo, Prim.dst, regs,
    rKc, rAd, rX, rQL, rT1, rT2, rPa, rHa, rFd, rH, rKa, rMkM]

theorem wf_lookMchgDyn (st bX pLAddr : ℕ) : WF (lookMchgDyn st bX pLAddr) := by
  match st with
  | 0 | 1 | _ + 2 =>
    simp +decide [lookMchgDyn, lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody,
      tagLtMchgPs, foundMchgIR, aposIR, ceil8Ps, eqTWord, cmpTWord2Mchg, cmpTWord, mchgMask2Ps, mchgMaskPs, mchgMaskRegPs,
      WF, Writes, Prim.dst, rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rHa, rKa, rMkM, rV,
      rF, rG, rH, rFd, cTmp, regs]

theorem loK_lookMchgDyn (st bX pLAddr : ℕ) : LoK (lookMchgDyn st bX pLAddr) := by
  match st with
  | 0 | 1 | _ + 2 =>
    simp +decide [lookMchgDyn, lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody,
      tagLtMchgPs, foundMchgIR, aposIR, ceil8Ps, eqTWord, cmpTWord2Mchg, cmpTWord, mchgMask2Ps, mchgMaskPs, mchgMaskRegPs,
      LoK, Prim.dst, regs, rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rHa, rKa, rMkM, rV,
      rF, rG, rH, rFd]

theorem nw_lookMchgDyn (st bX pLAddr : ℕ) {r : ℕ} (hr : 117 ≤ r) (h1 : r ≠ rHa) (h2 : r ≠ rMkM) :
    ¬ Writes (lookMchgDyn st bX pLAddr) r := by
  have h1' : r ≠ 181 := h1
  have h2' : r ≠ 185 := h2
  intro hw
  match st with
  | 0 | 1 | _ + 2 =>
    simp only [lookMchgDyn, lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody,
      tagLtMchgPs, foundMchgIR, aposIR, ceil8Ps, eqTWord, cmpTWord2Mchg, cmpTWord, mchgMask2Ps, mchgMaskPs, mchgMaskRegPs,
      Writes, Prim.dst, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, and_false, false_and,
      or_and_right, exists_or, exists_eq_left, exists_false,
      rN, rA, rLo, rLn, rNB, rCB, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2, rPa, rHa, rKa, rMkM, rV,
      rF, rG, rH, rFd, cTmp] at hw
    omega

theorem noLoopT_lookMchgDyn (st bX pLAddr : ℕ) : NoLoopT (lookMchgDyn st bX pLAddr) := by
  match st with
  | 0 | 1 | _ + 2 =>
    simp [lookMchgDyn, lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody,
      foundMchgIR, aposIR, eqTWord, cmpTWord2Mchg, cmpTWord, NoLoopT]

theorem outs_lookMchgDyn (st bX pLAddr t : ℕ) : outs (lookMchgDyn st bX pLAddr) t = 0 := by
  match st with
  | 0 | 1 | _ + 2 =>
    simp [lookMchgDyn, lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody,
      foundMchgIR, aposIR, eqTWord, cmpTWord2Mchg, cmpTWord, outs]

theorem hasOut_lookMchgDyn (st bX pLAddr : ℕ) : hasOut (lookMchgDyn st bX pLAddr) = false := by
  match st with
  | 0 | 1 | _ + 2 =>
    simp [lookMchgDyn, lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody,
      foundMchgIR, aposIR, eqTWord, cmpTWord2Mchg, cmpTWord, hasOut]

def lookTIRSize (mode : ℕ) : ℕ := sizeIR (lookTIR mode 0 0)
def lookTIRCost (mode : ℕ) : ℕ := cost (lookTIR mode 0 0) 0
def lookSepDynSize : ℕ := sizeIR (lookSepDyn 0 0)
def lookSepDynCost : ℕ := cost (lookSepDyn 0 0) 0
def lookMchgDynSize (st : ℕ) : ℕ := sizeIR (lookMchgDyn st 0 0)
def lookMchgDynCost (st : ℕ) : ℕ := cost (lookMchgDyn st 0 0) 0

theorem sizeIR_lookTIR (mode bX pL : ℕ) : sizeIR (lookTIR mode bX pL) = lookTIRSize mode := by
  unfold lookTIRSize lookTIR; split_ifs <;>
    simp [lookPre4, readAt, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, ceil8Ps, cmpTWord, cmpTagHiIR,
      tagPs, foundIR4, foundProjectedIR, eqTWord, eqProjectedWord, eqTag3IR, sizeIR, blkSteps]

theorem cost_lookTIR (mode bX pL t : ℕ) : cost (lookTIR mode bX pL) t = lookTIRCost mode := by
  unfold lookTIRCost lookTIR; split_ifs <;>
    simp [lookPre4, readAt, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, ceil8Ps, cmpTWord, cmpTagHiIR,
      tagPs, foundIR4, foundProjectedIR, eqTWord, eqProjectedWord, eqTag3IR, cost, blkSteps]

theorem sizeIR_lookSepDyn (bX pLAddr : ℕ) : sizeIR (lookSepDyn bX pLAddr) = lookSepDynSize := by
  unfold lookSepDynSize lookSepDyn
  simp [lookPre4Dyn, readAtDyn, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, ceil8Ps, cmpTWord, cmpTagHiIR,
    tagPs, foundIR4, eqTWord, eqTag4IR, sizeIR, blkSteps]

theorem cost_lookSepDyn (bX pLAddr t : ℕ) : cost (lookSepDyn bX pLAddr) t = lookSepDynCost := by
  unfold lookSepDynCost lookSepDyn
  simp [lookPre4Dyn, readAtDyn, bsBodyHi, ansLtHiIR, ansLtIR, aposIR, ceil8Ps, cmpTWord, cmpTagHiIR,
    tagPs, foundIR4, eqTWord, eqTag4IR, cost, blkSteps]

theorem sizeIR_lookMchgDyn (st bX pLAddr : ℕ) : sizeIR (lookMchgDyn st bX pLAddr) = lookMchgDynSize st := by
  unfold lookMchgDynSize lookMchgDyn
  match st with
  | 0 | 1 | _ + 2 =>
    simp [lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody, tagLtMchgPs, foundMchgIR,
      aposIR, ceil8Ps, eqTWord, cmpTWord2Mchg, cmpTWord, mchgMask2Ps, mchgMaskPs, mchgMaskRegPs, sizeIR, blkSteps]

theorem cost_lookMchgDyn (st bX pLAddr t : ℕ) : cost (lookMchgDyn st bX pLAddr) t = lookMchgDynCost st := by
  unfold lookMchgDynCost lookMchgDyn
  match st with
  | 0 | 1 | _ + 2 =>
    simp [lookPre4Dyn, readAtDyn, bsBodyMchg, ansLtMchgIR, ansLtMchgBody, tagLtMchgPs, foundMchgIR,
      aposIR, ceil8Ps, eqTWord, cmpTWord2Mchg, cmpTWord, mchgMask2Ps, mchgMaskPs, mchgMaskRegPs, cost, blkSteps]

/-! ### Semantics of `lookTIR` and `lookSepDyn` (`st ∈ {3, 4}`) -/

def ltTHi (I : Array Word) (X : ℕ → Word) (st : ℕ) (T : List Word) (a : ℕ) : Bool :=
  lexW (sortTagW (I.getD (X a).toNat 0) :: ansW I (X a)) (toWord st :: T)

private theorem cmpTagHiIR_sem (I : Array Word) (s : St) (hM : Inv s.M) (st : ℕ) {p : Bool}
    (hp : Lvm.X.rd s.M rF = bW p) :
    Lvm.X.rd (semXIR I (cmpTagHiIR st) s).M rF =
      bW (decide (sortTagW (I.getD (Lvm.X.rd s.M rX).toNat 0) < toWord st) ||
          (decide (sortTagW (I.getD (Lvm.X.rd s.M rX).toNat 0) = toWord st) && p)) := by
  have hs := hM.1; simp only [regs] at hs
  have hwf1 : WF (.input rQL rX) := by simp +decide [WF, rQL]
  have hM1 := inv_sem I hwf1 hM
  have hQL1 : Lvm.X.rd (semXIR I (.input rQL rX) s).M rQL = I.getD (Lvm.X.rd s.M rX).toNat 0 := by
    simp only [semXIR]; exact rd_set_self (by unfold rQL; omega)
  have hF1 : Lvm.X.rd (semXIR I (.input rQL rX) s).M rF = bW p := by
    simp only [semXIR]; rw [rd_set_ne (by decide), hp]
  rw [cmpTagHiIR, semXIR_seq]
  generalize semXIR I (.input rQL rX) s = s1 at hM1 hQL1 hF1
  have hSplit : semXIR I (.blk (tagPs rKa rQL ++
      [.const rKc (toWord st), .op .ltu rG rKa rKc, .op .eq rH rKa rKc, .op .and rH rH rF, .op .or rF rG rH])) s1 =
      semXIR I (.blk [.const rKc (toWord st), .op .ltu rG rKa rKc, .op .eq rH rKa rKc, .op .and rH rH rF, .op .or rF rG rH])
        (semXIR I (.blk (tagPs rKa rQL)) s1) := by
    simp only [semXIR, runPrims, List.foldl_append]
  rw [hSplit]
  have hwfT : WF (.blk (tagPs rKa rQL)) := wf_tagPs rKa rQL (by decide)
  have hKa := (tagPs_sem I s1 hM1 (.inr (.inr rfl))).trans (by rw [hQL1])
  have hF2 : Lvm.X.rd (semXIR I (.blk (tagPs rKa rQL)) s1).M rF = bW p :=
    (frame I _ s1 hwfT hM1 rF (by decide) (nw_tagPs _ _ _ (by decide) (by decide) (by decide) (by decide))).trans hF1
  have hM2 := inv_sem I hwfT hM1
  generalize semXIR I (.blk (tagPs rKa rQL)) s1 = s2 at hKa hF2 hM2
  have hs2 := hM2.1; simp only [regs] at hs2
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hKa, hF2]
  exact fold_bW _ _ p

private theorem ansLtHiIR_sem (I : Array Word) (s : St) (hM : Inv s.M) (st : ℕ) :
    Lvm.X.rd (semXIR I (ansLtHiIR st) s).M rF =
      bW (lexW (sortTagW (I.getD (Lvm.X.rd s.M rX).toNat 0) :: ansW I (Lvm.X.rd s.M rX))
        (toWord st :: [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3])) := by
  have hF1 := ansLtIR_sem I s hM
  have hX1 : Lvm.X.rd (semXIR I ansLtIR s).M rX = Lvm.X.rd s.M rX :=
    frame I _ s wf_ansLtIR hM rX (by decide)
      (by simp +decide [ansLtIR, aposIR, ceil8Ps, cmpTWord, Writes, Prim.dst,
            rQL, rKc, rT2, rPa, rAd, rKa, rG, rH, rF, rX])
  have hM1 := inv_sem I wf_ansLtIR hM
  rw [ansLtHiIR, semXIR_seq, cmpTagHiIR_sem I _ hM1 st hF1, hX1]
  rfl

private theorem nw_ansLtHiIR (st : ℕ) : ∀ r ∈ [rHf, rMd] ++ srL, ¬ Writes (ansLtHiIR st) r := by
  intro r hr
  have h1 : ¬ Writes ansLtIR r := by
    simp only [srL, ansLtIR, aposIR, ceil8Ps, cmpTWord, Writes, List.cons_append, List.nil_append] at hr ⊢
    revert r hr; decide
  have h2 : ¬ Writes (cmpTagHiIR st) r := by
    simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [cmpTagHiIR, tagPs, Writes, Prim.dst, rQL, rKc, rT1, rT2, rKa, rG, rH, rF,
        rHf, rMd, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3]
  exact not_or.mpr ⟨h1, h2⟩

private theorem bsBodyHi_sem {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) (st : ℕ) {n lo len : ℕ} {T : List Word}
    {X : ℕ → Word} (hR : SRegs s.M n lo len T) (hb : lo + len ≤ n) (hn : n < 2 ^ 62)
    (hX : ∀ a < n, Lvm.X.rd s.M (bX + a) = X a) :
    SRegs (semXIR I (bsBodyHi st bX) s).M n (bsStep (ltTHi I X st T) (lo, len)).1
      (bsStep (ltTHi I X st T) (lo, len)).2 T := by
  have hs := hM.1; simp only [regs] at hs
  rw [bsBodyHi, semXIR_ite, hR.len]
  by_cases h0 : len = 0
  · subst h0; simp only [show toWord 0 = 0 from rfl, ↓reduceIte, bsStep]; exact hR
  have hne : toWord len ≠ 0 := fun h => h0 (by
    have := congrArg BitVec.toNat h; rwa [toNat_toWord (by omega)] at this)
  rw [if_neg hne]
  have e : bsStep (ltTHi I X st T) (lo, len) = if ltTHi I X st T (lo + len / 2) = true then
      (lo + len / 2 + 1, len - len / 2 - 1) else (lo, len / 2) := by simp [bsStep, h0]
  rw [e]
  have hwf1 : WF (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
      .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) := by
    simp +decide [WF, Prim.dst, rKc, rHf, rMd, rAd]
  have h1 : Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rHf = toWord (len / 2) ∧
      Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rMd = toWord (lo + len / 2) ∧
      Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rAd = toWord (lo + len / 2 + bX) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rKc, rHf, rMd, rAd]; omega)) only [rd_set_self, rd_set_ne] <;>
    rw [hR.len, shr_one_toWord (by omega)]
    · rw [hR.lo, add_toWord]
    · rw [hR.lo, add_toWord]; exact add_toWord _ _
  have hR1 := hR.sem (I := I) hM hwf1 (by simp +decide [srL, Writes, Prim.dst, rKc, rHf, rMd, rAd, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  have hM1 := inv_sem I hwf1 hM
  have hH1 := hframe I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
    .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s (by simp +decide [Lo, Prim.dst, regs, rKc, rHf, rMd, rAd])
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
    .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s = s1 at h1 hR1 hM1 hH1
  obtain ⟨hf1, hd1, ha1⟩ := h1; have hs1 := hM1.1; simp only [regs] at hs1
  have hx2 : Lvm.X.rd (semXIR I (.load rX rAd) s1).M rX = X (lo + len / 2) := by
    simp only [semXIR]
    rw [rd_set_self (by unfold rX; omega), ha1, toNat_toWord (by omega),
      hH1 _ (by simp only [regs] at hbX ⊢; omega), Nat.add_comm (lo + len / 2) bX, hX _ (by omega)]
  have hfr2 : ∀ q ∈ [rHf, rMd] ++ srL, Lvm.X.rd (semXIR I (.load rX rAd) s1).M q = Lvm.X.rd s1.M q := fun q hq => by
    simp only [semXIR]; exact rd_set_ne ((by decide : ∀ r ∈ [rHf, rMd] ++ srL, rX ≠ r) q hq)
  have hR2 := hR1.sem (I := I) (P := .load rX rAd) hM1 (by simp +decide [WF, rX])
    (by simp +decide [srL, Writes, rX, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  have hM2 := inv_sem I (P := .load rX rAd) (by simp +decide [WF, rX]) hM1
  rw [semXIR_seq]
  generalize semXIR I (.load rX rAd) s1 = s2 at hx2 hfr2 hR2 hM2
  have hF3 : Lvm.X.rd (semXIR I (ansLtHiIR st) s2).M rF = bW (ltTHi I X st T (lo + len / 2)) := by
    rw [ansLtHiIR_sem I s2 hM2 st, hx2, hR2.q]; rfl
  have hfr3 : ∀ q ∈ [rHf, rMd] ++ srL, Lvm.X.rd (semXIR I (ansLtHiIR st) s2).M q = Lvm.X.rd s2.M q := fun q hq =>
    frame I _ s2 (wf_ansLtHiIR st) hM2 q ((by decide : ∀ r ∈ [rHf, rMd] ++ srL, r < regs) q hq) (nw_ansLtHiIR st q hq)
  have hR3 := hR2.sem (I := I) (P := ansLtHiIR st) hM2 (wf_ansLtHiIR st)
    (fun r hr => nw_ansLtHiIR st r (List.mem_append_right _ hr))
  have hM3 := inv_sem I (wf_ansLtHiIR st) hM2
  have hhf3 : Lvm.X.rd (semXIR I (ansLtHiIR st) s2).M rHf = toWord (len / 2) := by rw [hfr3 _ (by simp), hfr2 _ (by simp), hf1]
  have hmd3 : Lvm.X.rd (semXIR I (ansLtHiIR st) s2).M rMd = toWord (lo + len / 2) := by rw [hfr3 _ (by simp), hfr2 _ (by simp), hd1]
  rw [semXIR_seq]
  generalize semXIR I (ansLtHiIR st) s2 = s3 at hF3 hR3 hM3 hhf3 hmd3
  have hs3 := hM3.1; have hc3 : Lvm.X.rd s3.M cOne = 1 := hM3.2 0 (by decide); simp only [regs] at hs3
  rw [semXIR_ite, hF3]
  by_cases hp : ltTHi I X st T (lo + len / 2) = true
  · rw [hp, if_neg bW_ne_zero, if_pos rfl]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [semXIR, runPrims, List.foldl, Prim.run] <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn]; omega)) only [rd_set_self, rd_set_ne]
    · rw [hmd3, hc3, add_one_toWord]
    · rw [hR3.len, hhf3, hc3, sub_toWord (by omega) (by omega), show (1 : Word) = toWord 1 from rfl, sub_toWord (by omega) (by omega)]
    · exact hR3.n
    · exact hR3.q
  · rw [(Bool.not_eq_true _).mp hp, if_pos bW_false, if_neg (by simp)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [semXIR, runPrims, List.foldl, Prim.run] <;>
    simp (disch := first | decide | (simp only [size_set, rLn]; omega)) only [rd_set_self, rd_set_ne]
    · exact hR3.lo
    · rw [hhf3, or_self_eval]
    · exact hR3.n
    · exact hR3.q

private theorem bsLoopHi {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (st : ℕ) {n : ℕ} {T : List Word} {X : ℕ → Word} (hn : n < 2 ^ 62) :
    ∀ (m : ℕ) (s : St) (lo len : ℕ), Inv s.M → SRegs s.M n lo len T → lo + len ≤ n →
      (∀ a < n, Lvm.X.rd s.M (bX + a) = X a) →
      Inv (iterL (semXIR I (bsBodyHi st bX)) rCB m s).M ∧
      SRegs (iterL (semXIR I (bsBodyHi st bX)) rCB m s).M n (bsRun (ltTHi I X st T) m (lo, len)).1
        (bsRun (ltTHi I X st T) m (lo, len)).2 T ∧
      ∀ x, regs ≤ x → Lvm.X.rd (iterL (semXIR I (bsBodyHi st bX)) rCB m s).M x = Lvm.X.rd s.M x
  | 0, _, _, _, hM, hR, _, _ => ⟨hM, hR, fun _ _ => rfl⟩
  | m + 1, s, lo, len, hM, hR, hb, hX => by
    have h1 := bsBodyHi_sem hbX hbX2 I s hM st hR hb hn hX
    have hH := hframe I (bsBodyHi st bX) s (lo_bsBodyHi st bX)
    have hM1 := inv_sem I (wf_bsBodyHi st bX) hM
    have hM' : Inv (decS rCB (semXIR I (bsBodyHi st bX) s)).M := inv_of_frame hM1 (size_decS ..)
      fun i hi => rd_decS (by simp only [rCB]; omega) _
    have hH' : ∀ x, regs ≤ x → Lvm.X.rd (decS rCB (semXIR I (bsBodyHi st bX) s)).M x = Lvm.X.rd s.M x :=
      fun x hx => (rd_decS (by simp only [rCB, regs] at hx ⊢; omega) _).trans (hH x hx)
    obtain ⟨a, b, c⟩ := bsLoopHi hbX hbX2 I st hn m _ _ _ hM' h1.decS (bsStep_le hb)
      (fun a ha => by rw [hH' _ (by simp only [regs] at hbX ⊢; omega), hX a ha])
    simp only [iterL, bsRun]
    exact ⟨a, b, fun x hx => (c x hx).trans (hH' x hx)⟩

private theorem foundIR4_rX {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) {n lo len : ℕ} {T : List Word}
    (hR : SRegs s.M n lo len T) (hlo : lo ≤ n) (hn : n < 2 ^ 62) :
    Lvm.X.rd (semXIR I (foundIR4 bX) s).M rX = Lvm.X.rd s.M (bX + lo) := by
  have hs := hM.1; simp only [regs] at hs
  let pre : XIR := .seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)
  let post : XIR := .seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN])
      (.seq (eqTWord 0 rQ0) (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) (eqTWord 3 rQ3)))))
  have hwf1 : WF pre := by simp +decide [pre, WF, Prim.dst, rKc, rAd, rX]
  have hwf2 : WF post := by simp +decide [post, aposIR, ceil8Ps, eqTWord, WF, Prim.dst, rQL, rKc, rT2, rPa, rFd, rAd, rKa, rH]
  have hx1 : Lvm.X.rd (semXIR I pre s).M rX = Lvm.X.rd s.M (bX + lo) := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rX]; omega)]
    simp (disch := first | decide | (simp only [size_set, rKc, rAd]; omega)) only [rd_set_self, rd_set_ne]
    rw [hR.lo, show XOp.add.eval (toWord lo) (BitVec.ofNat 64 bX) = toWord (lo + bX) from add_toWord _ _,
      toNat_toWord (by omega), rd_set_ne (by simp only [rAd, regs] at hbX ⊢; omega),
      rd_set_ne (by simp only [rKc, regs] at hbX ⊢; omega), Nat.add_comm lo bX]
  have hfr2 : Lvm.X.rd (semXIR I post (semXIR I pre s)).M rX = Lvm.X.rd (semXIR I pre s).M rX :=
    frame I post _ hwf2 (inv_sem I hwf1 hM) rX (by decide)
      (by simp +decide [post, aposIR, ceil8Ps, eqTWord, Writes, Prim.dst, rQL, rKc, rT2, rPa, rFd, rAd, rKa, rH, rX])
  exact hfr2.trans hx1

private theorem foundProjectedIR_rX {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) {n lo len : ℕ} {T : List Word}
    (hR : SRegs s.M n lo len T) (hlo : lo ≤ n) (hn : n < 2 ^ 62) :
    Lvm.X.rd (semXIR I (foundProjectedIR bX) s).M rX = Lvm.X.rd s.M (bX + lo) := by
  have hs := hM.1; simp only [regs] at hs
  let pre : XIR := .seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)
  let post : XIR := .seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN])
      (.seq (eqTWord 0 rQ0) (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) eqProjectedWord))))
  have hwf1 : WF pre := by simp +decide [pre, WF, Prim.dst, rKc, rAd, rX]
  have hwf2 : WF post := by simp +decide [post, aposIR, ceil8Ps, eqTWord, eqProjectedWord, WF, Prim.dst, rQL, rKc, rT2, rPa, rFd, rAd, rKa, rH]
  have hx1 : Lvm.X.rd (semXIR I pre s).M rX = Lvm.X.rd s.M (bX + lo) := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rX]; omega)]
    simp (disch := first | decide | (simp only [size_set, rKc, rAd]; omega)) only [rd_set_self, rd_set_ne]
    rw [hR.lo, show XOp.add.eval (toWord lo) (BitVec.ofNat 64 bX) = toWord (lo + bX) from add_toWord _ _,
      toNat_toWord (by omega), rd_set_ne (by simp only [rAd, regs] at hbX ⊢; omega),
      rd_set_ne (by simp only [rKc, regs] at hbX ⊢; omega), Nat.add_comm lo bX]
  have hfr2 : Lvm.X.rd (semXIR I post (semXIR I pre s)).M rX = Lvm.X.rd (semXIR I pre s).M rX :=
    frame I post _ hwf2 (inv_sem I hwf1 hM) rX (by decide)
      (by simp +decide [post, aposIR, ceil8Ps, eqTWord, eqProjectedWord, Writes, Prim.dst, rQL, rKc, rT2, rPa, rFd, rAd, rKa, rH, rX])
  exact hfr2.trans hx1

private theorem ltu_bW (a b : Word) : XOp.ltu.eval a b = bW (decide (a < b)) := by
  simp only [XOp.eval, bW]; by_cases h : a < b <;> simp [h]

private theorem eqTag3IR_sem (I : Array Word) (s : St) (hM : Inv s.M) {p : Bool} (hp : Lvm.X.rd s.M rFd = bW p) :
    Lvm.X.rd (semXIR I eqTag3IR s).M rFd =
      bW (p && decide (sortTagW (I.getD (Lvm.X.rd s.M rX).toNat 0) = toWord 3)) ∧
    Lvm.X.rd (semXIR I eqTag3IR s).M rLo = Lvm.X.rd s.M rLo ∧
    Lvm.X.rd (semXIR I eqTag3IR s).M rX = Lvm.X.rd s.M rX := by
  have hs := hM.1; simp only [regs] at hs
  have hlo : Lvm.X.rd (semXIR I eqTag3IR s).M rLo = Lvm.X.rd s.M rLo :=
    frame I eqTag3IR s wf_eqTag3IR hM rLo (by decide) (by simp +decide [eqTag3IR, Writes, Prim.dst, rQL, rKc, rH, rT2, rFd, rLo])
  have hx : Lvm.X.rd (semXIR I eqTag3IR s).M rX = Lvm.X.rd s.M rX :=
    frame I eqTag3IR s wf_eqTag3IR hM rX (by decide) (by simp +decide [eqTag3IR, Writes, Prim.dst, rQL, rKc, rH, rT2, rFd, rX])
  refine ⟨?_, hlo, hx⟩
  simp only [eqTag3IR, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hp]
  set v := I.getD (Lvm.X.rd s.M rX).toNat 0
  have htag : XOp.or.eval (XOp.or.eval (XOp.or.eval (XOp.eq.eval v 64) (XOp.eq.eval v 256)) (XOp.eq.eval v 512)) (XOp.eq.eval v 1024) =
      bW (decide (sortTagW v = toWord 3)) := by
    by_cases h64 : v = 64; · rw [h64]; decide
    by_cases h256 : v = 256; · rw [h256]; decide
    by_cases h512 : v = 512; · rw [h512]; decide
    by_cases h1024 : v = 1024; · rw [h1024]; decide
    have n64 : v.toNat ≠ 64 := fun h => h64 (word_eq_of_toNat (by decide) h)
    have n256 : v.toNat ≠ 256 := fun h => h256 (word_eq_of_toNat (by decide) h)
    have n512 : v.toNat ≠ 512 := fun h => h512 (word_eq_of_toNat (by decide) h)
    have n1024 : v.toNat ≠ 1024 := fun h => h1024 (word_eq_of_toNat (by decide) h)
    have hne : sortTagW v ≠ toWord 3 := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      have hlt5 := sortTagLen_lt v.toNat
      simp only [sortTagW, toNat_toWord (show sortTagLen v.toNat < 2 ^ 64 by omega),
        toNat_toWord (show 3 < 2 ^ 64 by decide)] at h1
      have h2 := (sortTagLen_eq_3_iff v.toNat).mp h1
      unfold qTagLen at h2
      split_ifs at h2 with h
      · rcases h with h | h | h | h <;> omega
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
    simp only [XOp.eval, bW, hne, decide_false, ↓reduceIte]
    rw [ite_eq_right h64, ite_eq_right h256, ite_eq_right h512, ite_eq_right h1024]
    decide
  rw [htag, bW_and]

private theorem eqTag4IR_sem (I : Array Word) (s : St) (hM : Inv s.M) {p : Bool} (hp : Lvm.X.rd s.M rFd = bW p) :
    Lvm.X.rd (semXIR I eqTag4IR s).M rFd =
      bW (p && decide (sortTagW (I.getD (Lvm.X.rd s.M rX).toNat 0) = toWord 4)) ∧
    Lvm.X.rd (semXIR I eqTag4IR s).M rLo = Lvm.X.rd s.M rLo ∧
    Lvm.X.rd (semXIR I eqTag4IR s).M rX = Lvm.X.rd s.M rX := by
  have hlo : Lvm.X.rd (semXIR I eqTag4IR s).M rLo = Lvm.X.rd s.M rLo :=
    frame I eqTag4IR s wf_eqTag4IR hM rLo (by decide) (by simp +decide [eqTag4IR, tagPs, Writes, Prim.dst, rQL, rKc, rT1, rT2, rKa, rH, rFd, rLo])
  have hx : Lvm.X.rd (semXIR I eqTag4IR s).M rX = Lvm.X.rd s.M rX :=
    frame I eqTag4IR s wf_eqTag4IR hM rX (by decide) (by simp +decide [eqTag4IR, tagPs, Writes, Prim.dst, rQL, rKc, rT1, rT2, rKa, rH, rFd, rX])
  refine ⟨?_, hlo, hx⟩
  have hs := hM.1; simp only [regs] at hs
  have hwf1 : WF (.input rQL rX) := by simp +decide [WF, rQL]
  have hM1 := inv_sem I hwf1 hM
  have hQL1 : Lvm.X.rd (semXIR I (.input rQL rX) s).M rQL = I.getD (Lvm.X.rd s.M rX).toNat 0 := by
    simp only [semXIR]; exact rd_set_self (by unfold rQL; omega)
  have hFd1 : Lvm.X.rd (semXIR I (.input rQL rX) s).M rFd = bW p := by
    simp only [semXIR]; rw [rd_set_ne (by decide), hp]
  rw [eqTag4IR, semXIR_seq]
  generalize semXIR I (.input rQL rX) s = s1 at hM1 hQL1 hFd1
  have hSplit : semXIR I (.blk (tagPs rKa rQL ++ [.const rKc 4, .op .eq rH rKa rKc, .op .and rFd rFd rH])) s1 =
      semXIR I (.blk [.const rKc 4, .op .eq rH rKa rKc, .op .and rFd rFd rH])
        (semXIR I (.blk (tagPs rKa rQL)) s1) := by
    simp only [semXIR, runPrims, List.foldl_append]
  rw [hSplit]
  have hwfT : WF (.blk (tagPs rKa rQL)) := wf_tagPs rKa rQL (by decide)
  have hKa := (tagPs_sem I s1 hM1 (.inr (.inr rfl))).trans (by rw [hQL1])
  have hFd2 : Lvm.X.rd (semXIR I (.blk (tagPs rKa rQL)) s1).M rFd = bW p :=
    (frame I _ s1 hwfT hM1 rFd (by decide) (nw_tagPs _ _ _ (by decide) (by decide) (by decide) (by decide))).trans hFd1
  have hM2 := inv_sem I hwfT hM1
  generalize semXIR I (.blk (tagPs rKa rQL)) s1 = s2 at hKa hFd2 hM2
  have hs2 := hM2.1; simp only [regs] at hs2
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hKa, hFd2]
  rw [eq_bW, bW_and]; rfl

private theorem ltTHi_eq_keyPrefixT {I : Array Word} {X : ℕ → Word} {st : ℕ} (hst : st = 3 ∨ st = 4)
    (T : List Word) (hT : T.length = 4) (a : ℕ) :
    ltTHi I X st T a = lexW (keyPrefixT I (X a)) (toWord st :: 0 :: T) := by
  unfold ltTHi keyPrefixT
  set tg := sortTagW (I.getD (X a).toNat 0)
  simp only [lexW]
  by_cases hlt : tg < toWord st
  · simp [hlt]
  · by_cases heq : tg = toWord st
    · have hgt2 : ¬ sortTagLen (I.getD (X a).toNat 0).toNat ≤ 2 := by
        have h1 := congrArg BitVec.toNat heq
        have hlt5 := sortTagLen_lt (I.getD (X a).toNat 0).toNat
        simp only [tg, sortTagW, toNat_toWord (show sortTagLen (I.getD (X a).toNat 0).toNat < 2 ^ 64 by omega),
          toNat_toWord (by rcases hst with rfl | rfl <;> decide : st < 2 ^ 64)] at h1
        omega
      obtain ⟨hh, ha⟩ := ansWMchg_of_gt2 hgt2
      simp [hlt, heq, hh, ha]
    · simp [hlt, heq]

private theorem lookPre4Dyn_eq (I : Array Word) (s : St) (hM : Inv s.M) {pL pLAddr : ℕ}
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64) (hPL : Lvm.X.rd s.M pLAddr = toWord pL) :
    semXIR I (lookPre4Dyn pLAddr) s = semXIR I (lookPre4 pL) s := by
  unfold lookPre4Dyn lookPre4
  rw [semXIR_seq, semXIR_seq, readAtDyn_eq_readAt I s hM hpR hp64 hPL]

private theorem lookHi_core {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) (st : ℕ) {n : ℕ} {T : List Word} {X : ℕ → Word}
    (hn : I.getD pL 0 = toWord n) (hn2 : n < 2 ^ 62)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = T)
    (hX : ∀ a < n, Lvm.X.rd s.M (bX + a) = X a) :
    let s1 := semXIR I (.seq (lookPre4 pL) (.loopK rCB rNB 64 (bsBodyHi st bX))) s
    Inv s1.M ∧
    SRegs s1.M n (bsRun (ltTHi I X st T) 64 (0, n)).1 (bsRun (ltTHi I X st T) 64 (0, n)).2 T ∧
    (∀ x, regs ≤ x → Lvm.X.rd s1.M x = Lvm.X.rd s.M x) := by
  have hs := hM.1; simp only [regs] at hs
  have hwf0 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn, rNB]
  have hlo0 : Lo (lookPre4 pL) := by simp +decide [lookPre4, readAt, Lo, Prim.dst, regs, rN, rA, rLo, rLn, rNB]
  have hR0 : SRegs (semXIR I (lookPre4 pL) s).M n 0 n T ∧ Lvm.X.rd (semXIR I (lookPre4 pL) s).M rNB = 64 := by
    have hN := rd_readAt I s hM (d := rN) (pos := pL) (by decide) (by omega)
    have hwfr : WF (readAt rN pL) := by simp +decide [readAt, WF, Prim.dst, rN, rA]
    have hM' := inv_sem I hwfr hM
    have hq' : [Lvm.X.rd (semXIR I (readAt rN pL) s).M rQ0, Lvm.X.rd (semXIR I (readAt rN pL) s).M rQ1,
        Lvm.X.rd (semXIR I (readAt rN pL) s).M rQ2, Lvm.X.rd (semXIR I (readAt rN pL) s).M rQ3] = T := by
      have hf := fun r (hr : r ∈ [rQ0, rQ1, rQ2, rQ3]) => Lvm.X.frame I _ s hwfr hM r
        ((by decide : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], r < regs) r hr) (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [readAt, Writes, Prim.dst, rN, rA, rQ0, rQ1, rQ2, rQ3])
      rw [hf rQ0 (by simp), hf rQ1 (by simp), hf rQ2 (by simp), hf rQ3 (by simp)]; exact hT
    rw [hn] at hN; rw [lookPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) s = s' at hN hM' hq'
    have hs' := hM'.1; simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn, rNB]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · rw [hN, or_self_eval]
    · exact hN
    · exact hq'
  have hM0 := inv_sem I hwf0 hM
  have hH0 := hframe I (lookPre4 pL) s hlo0
  dsimp only; rw [semXIR_seq]
  generalize semXIR I (lookPre4 pL) s = s0 at hR0 hM0 hH0
  obtain ⟨hR0, hB0⟩ := hR0
  have e : semXIR I (.loopK rCB rNB 64 (bsBodyHi st bX)) s0 =
      iterL (semXIR I (bsBodyHi st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryKB hM0 hB0]; rfl
  rw [e]
  have hE : ∀ i, i ≠ rCB → i ≠ cTmp → Lvm.X.rd (entryK rCB rNB 64 s0.M) i = Lvm.X.rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCB rNB 64 s0.M) := inv_of_frame hM0 (size_entryK ..)
    fun i hi => hE i (by simp only [rCB]; omega) (by simp only [cTmp]; omega)
  have hRE : SRegs (entryK rCB rNB 64 s0.M) n 0 n T :=
    ⟨(hE _ (by decide) (by decide)).trans hR0.lo, (hE _ (by decide) (by decide)).trans hR0.len,
      (hE _ (by decide) (by decide)).trans hR0.n, by
        rw [hE rQ0 (by decide) (by decide), hE rQ1 (by decide) (by decide),
          hE rQ2 (by decide) (by decide), hE rQ3 (by decide) (by decide)]; exact hR0.q⟩
  have hHE : ∀ x, regs ≤ x → Lvm.X.rd (entryK rCB rNB 64 s0.M) x = Lvm.X.rd s.M x := fun x hx => by
    rw [hE x (by simp only [rCB, regs] at hx ⊢; omega) (by simp only [cTmp, regs] at hx ⊢; omega), hH0 x hx]
  obtain ⟨l1, l2, l3⟩ := bsLoopHi hbX hbX2 I st (X := X) hn2 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ 0 n
    (by exact hME) (by exact hRE) (by omega)
    (fun a ha => by rw [hHE (bX + a) (by simp only [regs] at hbX ⊢; omega), hX a ha])
  exact ⟨l1, l2, fun x hx => (l3 x hx).trans (hHE x hx)⟩

private theorem lookup_pureHi_full {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hD : RdDom pL c π L) {X : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L X)
    {st : ℕ} (hst : st = 3 ∨ st = 4) (t : Digest) :
    let I := crTape c π L
    let T := packBytes t.toList
    let qt : Fin 4 := if st = 3 then 0 else 3
    let idx := L.findIdx? fun e => decide (qTag e.1 = qt ∧ e.2 = t)
    (∀ a b, a < b → b < L.length → ltTHi I X st T b = true → ltTHi I X st T a = true) ∧
    ∀ b ≤ L.length,
      (∀ a < b, ltTHi I X st T a = true) →
      (∀ a, b ≤ a → a < L.length → ltTHi I X st T a = false) →
      (∀ k, idx = some k → b < L.length ∧ X b = toWord (posE4 pL L k) ∧
        sortTagW (I.getD (X b).toNat 0) = toWord st ∧ ansW I (X b) = T) ∧
      (idx = none → ∀ a < L.length,
        ¬ (sortTagW (I.getD (X a).toNat 0) = toWord st ∧ ansW I (X a) = T)) := by
  set I := crTape c π L
  set T := packBytes t.toList
  have hTlen : T.length = 4 := by simp [T, packBytes_digest_length]
  have hKeySplit : ∀ a b, a < b → b < L.length →
      lexW (keyPrefixT I (X a)) (keyPrefixT I (X b)) = true ∨
      (keyPrefixT I (X a) = keyPrefixT I (X b) ∧ X a < X b) := fun a b hab hb => by
    have := hX.srt a b hab hb
    rw [keyLtT, keyWT, keyWT, lexW_append (keyPrefixT I (X a)) (keyPrefixT I (X b)) (by simp)] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hmono : ∀ a b, a < b → b < L.length → ltTHi I X st T b = true → ltTHi I X st T a = true := by
    intro a b hab hb h
    rw [ltTHi_eq_keyPrefixT hst T hTlen] at h ⊢
    rcases hKeySplit a b hab hb with h' | ⟨h', -⟩
    · exact lexW_trans _ _ _ h' h
    · rwa [h']
  have hTagEq : ∀ {k : ℕ} (hk : k < L.length),
      sortTagW (I.getD (toWord (posE4 pL L k)).toNat 0) = toWord st ↔
      qTag L[k].1 = (if st = 3 then 0 else 3) := fun {k} hk => by
    rw [tagW_entry4 c π L hD.hs hD.hq hD.ht hk]
    have hlt := sortTagLen_lt L[k].1.size
    constructor
    · intro h
      have h1 := congrArg BitVec.toNat h
      rw [toNat_toWord (by omega), toNat_toWord (by rcases hst with rfl | rfl <;> decide)] at h1
      rcases hst with rfl | rfl
      · simp only [↓reduceIte]; exact (sortTagLen_eq_3_iff _).mp h1
      · simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; exact (sortTagLen_eq_4_iff _).mp h1
    · intro h
      rcases hst with rfl | rfl
      · simp only [↓reduceIte] at h; exact congrArg toWord ((sortTagLen_eq_3_iff _).mpr h)
      · simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at h; exact congrArg toWord ((sortTagLen_eq_4_iff _).mpr h)
  have hMatch : ∀ {k : ℕ} (hk : k < L.length),
      keyPrefixT I (toWord (posE4 pL L k)) = toWord st :: 0 :: T ↔
      (qTag L[k].1 = (if st = 3 then 0 else 3) ∧ L[k].2 = t) := fun {k} hk => by
    constructor
    · intro h
      have htg : sortTagW (I.getD (toWord (posE4 pL L k)).toNat 0) = toWord st := by
        simpa [keyPrefixT] using congrArg List.head? h
      have hgt2 : ¬ sortTagLen (I.getD (toWord (posE4 pL L k)).toNat 0).toNat ≤ 2 := by
        have h1 := congrArg BitVec.toNat htg
        have hlt5 := sortTagLen_lt (I.getD (toWord (posE4 pL L k)).toNat 0).toNat
        rw [sortTagW, toNat_toWord (a := sortTagLen _) (by omega),
          toNat_toWord (a := st) (by rcases hst with rfl | rfl <;> decide)] at h1
        omega
      have ⟨_, ha⟩ := ansWMchg_of_gt2 hgt2
      have haEq : ansW I (toWord (posE4 pL L k)) = T := by
        have := congrArg (fun l => l.drop 2) h
        simpa [keyPrefixT, ha] using this
      rw [ansW_entry4 c π L hD.hs hD.hq hD.ht hk] at haEq
      exact ⟨(hTagEq hk).mp htg, packBytes_digest_inj haEq⟩
    · rintro ⟨hqt, hdig⟩
      have htg := (hTagEq hk).mpr hqt
      have hgt2 : ¬ sortTagLen (I.getD (toWord (posE4 pL L k)).toNat 0).toNat ≤ 2 := by
        have h1 := congrArg BitVec.toNat htg
        have hlt5 := sortTagLen_lt (I.getD (toWord (posE4 pL L k)).toNat 0).toNat
        rw [sortTagW, toNat_toWord (a := sortTagLen _) (by omega),
          toNat_toWord (a := st) (by rcases hst with rfl | rfl <;> decide)] at h1
        omega
      obtain ⟨hh, ha⟩ := ansWMchg_of_gt2 hgt2
      unfold keyPrefixT
      rw [htg, hh, ha, ansW_entry4 c π L hD.hs hD.hq hD.ht hk, hdig]
  refine ⟨hmono, fun b hbn hlo hhi => ⟨fun k hk => ?_, fun hn a ha ⟨htg, hans⟩ => ?_⟩⟩
  · obtain ⟨hkl, hkt, hfirst⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [decide_eq_true_eq] at hkt
    obtain ⟨a0, ha0, e0⟩ := hX.all k hkl
    have hP0 : keyPrefixT I (X a0) = toWord st :: 0 :: T := by rw [e0]; exact (hMatch hkl).mpr hkt
    have hf0 : ltTHi I X st T a0 = false := by rw [ltTHi_eq_keyPrefixT hst T hTlen, hP0, lexW_irrefl]
    have ht0 : ∀ a < a0, ltTHi I X st T a = true := fun a ha => by
      rw [ltTHi_eq_keyPrefixT hst T hTlen]
      rcases hKeySplit a a0 ha ha0 with h' | ⟨h', hlt⟩
      · rwa [hP0] at h'
      · exfalso
        obtain ⟨k', hk', e'⟩ := hX.cov a (by omega)
        have hkt' := (hMatch hk').mp (by rw [← e', h', hP0])
        rw [e', e0, BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hk'),
          toNat_toWord (posE_lt4 c π L hD.hs hD.ht hkl)] at hlt
        have hkk : k' < k := by
          by_contra hge
          rcases Nat.lt_or_ge k k' with h2 | h2
          · have := entryOff_lt L h2 hk'.le; simp only [posE4] at hlt; omega
          · have : k = k' := by omega
            subst this; omega
        have := hfirst k' hkk; simp [hkt'] at this
    have hb1 : b ≤ a0 := by by_contra h; exact absurd (hlo a0 (by omega)) (by rw [hf0]; decide)
    have hb2 : a0 ≤ b := by by_contra h; exact absurd (ht0 b (by omega)) (by rw [hhi b le_rfl (by omega)]; decide)
    have hba : b = a0 := by omega
    subst hba
    exact ⟨ha0, e0, by rw [e0]; exact (hTagEq hkl).mpr hkt.1, by rw [e0, ansW_entry4 c π L hD.hs hD.hq hD.ht hkl, hkt.2]⟩
  · obtain ⟨k, hk, ek⟩ := hX.cov a ha
    have h1 := (hTagEq hk).mp (by rwa [← ek])
    rw [ek, ansW_entry4 c π L hD.hs hD.hq hD.ht hk] at hans
    have h2 := packBytes_digest_inj hans
    have := List.findIdx?_eq_none_iff.mp hn L[k] (List.getElem_mem hk)
    simp [h1, h2] at this

theorem lookSepDyn_spec {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    let s' := semXIR (crTape c π L) (lookSepDyn bX pLAddr) s
    let idx := L.findIdx? fun e => decide (qTag e.1 = 3 ∧ e.2 = t)
    (∀ k, idx = some k → ∃ b < L.length,
      Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧ Lvm.X.rd s'.M rX = toWord (posE4 pL L k) ∧
      Xi b = toWord (posE4 pL L k)) ∧
    (idx = none → Lvm.X.rd s'.M rFd = 0) ∧
    (∀ x, regs ≤ x → Lvm.X.rd s'.M x = Lvm.X.rd s.M x) ∧
    Inv s'.M ∧
    (∀ r, 117 ≤ r → r < regs → Lvm.X.rd s'.M r = Lvm.X.rd s.M r) := by
  set I := crTape c π L
  have hn : I.getD pL 0 = toWord L.length := by
    show (extractorInput c π L).toArray.getD pL 0 = _; rw [getD_toArray]; exact tape_getD_posL4 c π L hD.hs
  have hn2 : L.length < 2 ^ 62 := by
    have := tape_entries_end4 c π L hD.hs
    have h5 : 5 * L.length ≤ entryOff L L.length := by
      have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
    have := hD.ht; omega
  have heq : semXIR I (lookSepDyn bX pLAddr) s =
      semXIR I (.seq (.seq (lookPre4 pL) (.loopK rCB rNB 64 (bsBodyHi 4 bX))) (.seq (foundIR4 bX) eqTag4IR)) s := by
    unfold lookSepDyn
    simp only [semXIR_seq, lookPre4Dyn_eq I s hM hpR hp64 hPL]
  obtain ⟨hM1, hR1, hH1⟩ := lookHi_core hbX hbX2 hpL I s hM 4 hn hn2 hT hXs
  set s1 := semXIR I (.seq (lookPre4 pL) (.loopK rCB rNB 64 (bsBodyHi 4 bX))) s
  set b := (bsRun (ltTHi I Xi 4 (packBytes t.toList)) 64 (0, L.length)).1
  have hle := bsRun_le (p := ltTHi I Xi 4 (packBytes t.toList)) (n := L.length) 64 0 L.length (by omega)
  have hbl : b ≤ L.length := le_trans (Nat.le_add_right _ _) hle
  obtain ⟨hf1, hf2⟩ := foundIR4_sem hbX hbX2 hpL I s1 hM1 hR1 hbl hn2
  have hfx := foundIR4_rX hbX hbX2 I s1 hM1 hR1 hbl hn2
  have hwfF : WF (foundIR4 bX) := by simp +decide [foundIR4, aposIR, ceil8Ps, eqTWord, WF, Prim.dst, rKc, rAd, rX, rQL, rT2, rPa, rFd, rKa, rH]
  have hM2 := inv_sem I hwfF hM1
  obtain ⟨he1, he2, he3⟩ := eqTag4IR_sem I (semXIR I (foundIR4 bX) s1) hM2 hf1
  obtain ⟨hmono, hpure⟩ := lookup_pureHi_full c π L hD hX (.inr rfl) t
  obtain ⟨_, hloS, hhiS⟩ := bsRun_spec (show L.length < 2 ^ 64 by omega) hmono
  obtain ⟨hSome, hNone⟩ := hpure b hbl hloS hhiS
  have hS' : semXIR I (lookSepDyn bX pLAddr) s = semXIR I eqTag4IR (semXIR I (foundIR4 bX) s1) := by
    rw [heq, semXIR_seq, semXIR_seq]
  have hMemEq : Lvm.X.rd s1.M (bX + b) = Lvm.X.rd s.M (bX + b) := hH1 _ (by simp only [regs] at hbX ⊢; omega)
  refine ⟨fun k hk => ?_, fun hno => ?_,
    fun x hx => hframeK I (lookSepDyn bX pLAddr) s (loK_lookSepDyn bX pLAddr) x hx,
    inv_sem I (wf_lookSepDyn bX pLAddr) hM,
    fun r hr1 hr2 => frame I (lookSepDyn bX pLAddr) s (wf_lookSepDyn bX pLAddr) hM r hr2 (nw_lookSepDyn bX pLAddr hr1)⟩
  · obtain ⟨hblt, hXb, htg, hans⟩ := hSome k hk
    have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
    refine ⟨b, hblt, ?_, ?_, ?_, hXb⟩
    · rw [hS', he2, hf2]
    · rw [hS', he1, hfx, hXeq, htg, hans]; simp [hblt, bW]
    · rw [hS', he3, hfx, hXeq, hXb]
  · rw [hS', he1, hfx]
    by_cases hblt : b < L.length
    · have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
      have hbad := hNone hno b hblt
      rw [hXeq]
      by_cases h1 : ansW I (Xi b) = packBytes t.toList
      · have h2 : sortTagW (I.getD (Xi b).toNat 0) ≠ toWord 4 := fun ht => hbad ⟨ht, h1⟩
        simp only [hblt, h1, h2, decide_true, decide_false, Bool.true_and, Bool.and_false, bW]; rfl
      · simp [hblt, h1, bW]
    · simp [hblt, bW]

theorem lookTIR_spec_full {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    let s' := semXIR (crTape c π L) (lookTIR 0 bX pL) s
    let idx := L.findIdx? fun e => decide (qTag e.1 = 0 ∧ e.2 = t)
    (∀ k, idx = some k → ∃ b < L.length,
      Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (idx = none → Lvm.X.rd s'.M rFd = 0) ∧
    (∀ x, regs ≤ x → Lvm.X.rd s'.M x = Lvm.X.rd s.M x) ∧
    Inv s'.M ∧
    (∀ r, 117 ≤ r → r < regs → Lvm.X.rd s'.M r = Lvm.X.rd s.M r) := by
  set I := crTape c π L
  have hn : I.getD pL 0 = toWord L.length := by
    show (extractorInput c π L).toArray.getD pL 0 = _; rw [getD_toArray]; exact tape_getD_posL4 c π L hD.hs
  have hn2 : L.length < 2 ^ 62 := by
    have := tape_entries_end4 c π L hD.hs
    have h5 : 5 * L.length ≤ entryOff L L.length := by
      have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
    have := hD.ht; omega
  obtain ⟨hM1, hR1, hH1⟩ := lookHi_core hbX hbX2 hpL I s hM 3 hn hn2 hT hXs
  set s1 := semXIR I (.seq (lookPre4 pL) (.loopK rCB rNB 64 (bsBodyHi 3 bX))) s
  set b := (bsRun (ltTHi I Xi 3 (packBytes t.toList)) 64 (0, L.length)).1
  have hle := bsRun_le (p := ltTHi I Xi 3 (packBytes t.toList)) (n := L.length) 64 0 L.length (by omega)
  have hbl : b ≤ L.length := le_trans (Nat.le_add_right _ _) hle
  obtain ⟨hf1, hf2⟩ := foundIR4_sem hbX hbX2 hpL I s1 hM1 hR1 hbl hn2
  have hfx := foundIR4_rX hbX hbX2 I s1 hM1 hR1 hbl hn2
  have hwfF : WF (foundIR4 bX) := by simp +decide [foundIR4, aposIR, ceil8Ps, eqTWord, WF, Prim.dst, rKc, rAd, rX, rQL, rT2, rPa, rFd, rKa, rH]
  have hM2 := inv_sem I hwfF hM1
  obtain ⟨he1, he2, _⟩ := eqTag3IR_sem I (semXIR I (foundIR4 bX) s1) hM2 hf1
  obtain ⟨hmono, hpure⟩ := lookup_pureHi_full c π L hD hX (.inl rfl) t
  obtain ⟨_, hloS, hhiS⟩ := bsRun_spec (show L.length < 2 ^ 64 by omega) hmono
  obtain ⟨hSome, hNone⟩ := hpure b hbl hloS hhiS
  have hS' : semXIR I (lookTIR 0 bX pL) s = semXIR I eqTag3IR (semXIR I (foundIR4 bX) s1) := by
    simp only [lookTIR, ↓reduceIte, s1, semXIR_seq]
  have hMemEq : Lvm.X.rd s1.M (bX + b) = Lvm.X.rd s.M (bX + b) := hH1 _ (by simp only [regs] at hbX ⊢; omega)
  refine ⟨fun k hk => ?_, fun hno => ?_,
    fun x hx => hframeK I (lookTIR 0 bX pL) s (loK_lookTIR 0 bX pL) x hx,
    inv_sem I (wf_lookTIR 0 bX pL) hM,
    fun r hr1 hr2 => frame I (lookTIR 0 bX pL) s (wf_lookTIR 0 bX pL) hM r hr2 (nw_lookTIR 0 bX pL hr1)⟩
  · obtain ⟨hblt, hXb, htg, hans⟩ := hSome k hk
    have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
    refine ⟨b, hblt, ?_, ?_, hXb⟩
    · rw [hS', he2, hf2]
    · rw [hS', he1, hfx, hXeq, htg, hans]; simp [hblt, bW]
  · rw [hS', he1, hfx]
    by_cases hblt : b < L.length
    · have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
      have hbad := hNone hno b hblt
      rw [hXeq]
      by_cases h1 : ansW I (Xi b) = packBytes t.toList
      · have h2 : sortTagW (I.getD (Xi b).toNat 0) ≠ toWord 3 := fun ht => hbad ⟨ht, h1⟩
        simp only [hblt, h1, h2, decide_true, decide_false, Bool.true_and, Bool.and_false, bW]; rfl
      · simp [hblt, h1, bW]
    · simp [hblt, bW]

private theorem wordLabel_le (w : Word) : wordLabel w ≤ w := by
  change (wordLabel w).toNat ≤ w.toNat
  unfold wordLabel
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hle : w.toNat / 2 ^ trimShift * 2 ^ trimShift ≤ w.toNat := Nat.div_mul_le_self _ _
  have hlt : w.toNat < 2 ^ 64 := w.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hle

private theorem lexW_ansW_of_lanesLabel_eq {a b : List Word} (ha : a.length = 4) (hb : b.length = 4)
    (heq : lanesLabel a = b) (hfix : lanesLabel b = b) : lexW a b = false := by
  match a, ha, b, hb with
  | [a0, a1, a2, a3], _, [b0, b1, b2, b3], _ =>
    simp only [lanesLabel, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hle : wordLabel a3 ≤ a3 := wordLabel_le a3
    have hnotlt : ¬ (a3 < wordLabel a3) := by rw [BitVec.lt_def]; change ¬ a3.toNat < (wordLabel a3).toNat; have : (wordLabel a3).toNat ≤ a3.toNat := hle; omega
    simp [lexW, hnotlt]

private theorem lexW_lanesLabel_lt {a b : List Word} (ha : a.length = 4) (hb : b.length = 4)
    (hlt : lexW a b = true) (hfix : lanesLabel b = b) :
    lanesLabel a ≠ b := by
  intro heq
  have h1 := lexW_ansW_of_lanesLabel_eq ha hb heq hfix
  rw [h1] at hlt; exact absurd hlt (by decide)

private theorem lanesLabel_eq_of_between {a b t : List Word} (ha : a.length = 4) (hb : b.length = 4)
    (ht : t.length = 4) (hL0 : lanesLabel b = t) (hnotltT : lexW a t = false) (hltA : lexW a b = true) :
    lanesLabel a = t := by
  match a, ha, b, hb, t, ht with
  | [b0, b1, b2, b3], _, [a00, a01, a02, a03], _, [t0, t1, t2, t3], _ =>
    simp only [lanesLabel, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true] at hL0 ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hL0
    simp only [lexW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnotltT hltA
    have he0 : b0 = a00 := by
      apply BitVec.eq_of_toNat_eq
      have hnl := hnotltT.1; rw [BitVec.lt_def] at hnl
      rcases hltA with h | ⟨rfl, _⟩
      · rw [BitVec.lt_def] at h; omega
      · rfl
    subst he0
    have hnotlt1 := hnotltT.2.resolve_left (by simp)
    have hltA1 := (hltA.resolve_left (by rw [BitVec.lt_def]; omega)).2
    have he1 : b1 = a01 := by
      apply BitVec.eq_of_toNat_eq
      have hnl := hnotlt1.1; rw [BitVec.lt_def] at hnl
      rcases hltA1 with h | ⟨rfl, _⟩
      · rw [BitVec.lt_def] at h; omega
      · rfl
    subst he1
    have hnotlt2 := hnotlt1.2.resolve_left (by simp)
    have hltA2 := (hltA1.resolve_left (by rw [BitVec.lt_def]; omega)).2
    have he2 : b2 = a02 := by
      apply BitVec.eq_of_toNat_eq
      have hnl := hnotlt2.1; rw [BitVec.lt_def] at hnl
      rcases hltA2 with h | ⟨rfl, _⟩
      · rw [BitVec.lt_def] at h; omega
      · rfl
    subst he2
    have hnotlt3 := hnotlt2.2.resolve_left (by simp)
    have hltA3 := (hltA2.resolve_left (by rw [BitVec.lt_def]; omega)).2
    have hge3 : ¬ b3 < wordLabel a03 := hnotlt3.1
    have hlt3 : b3 < a03 := by rcases hltA3 with h | ⟨_, h⟩; exact h; exact absurd h (by decide)
    refine ⟨rfl, rfl, rfl, ?_⟩
    apply BitVec.eq_of_toNat_eq
    unfold wordLabel
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have haLt := a03.isLt; have hbLt := b3.isLt
    have h1' : a03.toNat / 2 ^ trimShift * 2 ^ trimShift ≤ b3.toNat := by
      rw [BitVec.lt_def] at hge3
      have hwl : (wordLabel a03).toNat = a03.toNat / 2 ^ trimShift * 2 ^ trimShift := by
        unfold wordLabel
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self a03.toNat (2 ^ trimShift); omega)
      omega
    have h2' : b3.toNat < a03.toNat := by rw [BitVec.lt_def] at hlt3; exact hlt3
    have hdiv : b3.toNat / 2 ^ trimShift = a03.toNat / 2 ^ trimShift := by
      unfold trimShift at h1' ⊢
      split_ifs at h1' ⊢ <;> omega
    rw [hdiv]

theorem lookTIR_spec_proj {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hlabels : ∀ k1 (hk1 : k1 < L.length) k2 (hk2 : k2 < L.length), qTag L[k1].1 = 0 → qTag L[k2].1 = 0 →
      trimDigest L[k1].2 = trimDigest L[k2].2 → L[k1].2 = L[k2].2)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hfix : trimDigest t = t)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    let s' := semXIR (crTape c π L) (lookTIR 1 bX pL) s
    let idx := L.findIdx? fun e => decide (qTag e.1 = 0 ∧ trimDigest e.2 = t)
    (∀ k, idx = some k → ∃ b < L.length,
      Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (idx = none → Lvm.X.rd s'.M rFd = 0) ∧
    (∀ x, regs ≤ x → Lvm.X.rd s'.M x = Lvm.X.rd s.M x) ∧
    Inv s'.M ∧
    (∀ r, 117 ≤ r → r < regs → Lvm.X.rd s'.M r = Lvm.X.rd s.M r) := by
  set I := crTape c π L
  set T := packBytes t.toList
  have hTlen : T.length = 4 := by simp [T, packBytes_digest_length]
  have hTfix : lanesLabel T = T := by
    change lanesLabel (Multiproof.TruncatedMerkle.lanes t) = Multiproof.TruncatedMerkle.lanes t
    rw [lanesLabel_digest, hfix]
  have hn : I.getD pL 0 = toWord L.length := by
    show (extractorInput c π L).toArray.getD pL 0 = _; rw [getD_toArray]; exact tape_getD_posL4 c π L hD.hs
  have hn2 : L.length < 2 ^ 62 := by
    have := tape_entries_end4 c π L hD.hs
    have h5 : 5 * L.length ≤ entryOff L L.length := by
      have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
    have := hD.ht; omega
  obtain ⟨hM1, hR1, hH1⟩ := lookHi_core hbX hbX2 hpL I s hM 3 hn hn2 hT hXs
  have hS' : semXIR I (lookTIR 1 bX pL) s =
      semXIR I eqTag3IR (semXIR I (foundProjectedIR bX) (semXIR I (.seq (lookPre4 pL) (.loopK rCB rNB 64 (bsBodyHi 3 bX))) s)) := by
    simp only [lookTIR, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, semXIR_seq]
  generalize semXIR I (.seq (lookPre4 pL) (.loopK rCB rNB 64 (bsBodyHi 3 bX))) s = s1 at hM1 hR1 hH1 hS'
  have hle := bsRun_le (p := ltTHi I Xi 3 T) (n := L.length) 64 0 L.length (by omega)
  have hbl : (bsRun (ltTHi I Xi 3 T) 64 (0, L.length)).1 ≤ L.length := le_trans (Nat.le_add_right _ _) hle
  obtain ⟨hf1, hf2⟩ := foundProjectedIR_sem hbX hbX2 I s1 hM1 hR1 hbl hn2
  have hfx := foundProjectedIR_rX hbX hbX2 I s1 hM1 hR1 hbl hn2
  have hwfF : WF (foundProjectedIR bX) := by
    simp +decide [foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord, WF, Prim.dst, rKc, rAd, rX, rQL, rT2, rPa, rFd, rKa, rH]
  have hM2 := inv_sem I hwfF hM1
  obtain ⟨he1, he2, _⟩ := eqTag3IR_sem I (semXIR I (foundProjectedIR bX) s1) hM2 hf1
  obtain ⟨hmono, _⟩ := lookup_pureHi_full c π L hD hX (.inl rfl) t
  obtain ⟨_, hlo, hhi⟩ := bsRun_spec (show L.length < 2 ^ 64 by omega) hmono
  change ∀ a < (bsRun (ltTHi I Xi 3 T) 64 (0, L.length)).1, ltTHi I Xi 3 T a = true at hlo
  change ∀ a, (bsRun (ltTHi I Xi 3 T) 64 (0, L.length)).1 ≤ a → a < L.length → ltTHi I Xi 3 T a = false at hhi
  generalize (bsRun (ltTHi I Xi 3 T) 64 (0, L.length)).1 = b at hR1 hbl hf1 hf2 hfx he1 hlo hhi
  have hTagEq : ∀ {k : ℕ} (hk : k < L.length),
      sortTagW (I.getD (toWord (posE4 pL L k)).toNat 0) = toWord 3 ↔ qTag L[k].1 = 0 := fun {k} hk => by
    rw [tagW_entry4 c π L hD.hs hD.hq hD.ht hk]
    have hlt := sortTagLen_lt L[k].1.size
    constructor
    · intro h; have h1 := congrArg BitVec.toNat h
      rw [toNat_toWord (by omega), toNat_toWord (by decide)] at h1
      exact (sortTagLen_eq_3_iff _).mp h1
    · intro h; exact congrArg toWord ((sortTagLen_eq_3_iff _).mpr h)
  have hKeySplit : ∀ a1 a2, a1 < a2 → a2 < L.length →
      lexW (keyPrefixT I (Xi a1)) (keyPrefixT I (Xi a2)) = true ∨
      (keyPrefixT I (Xi a1) = keyPrefixT I (Xi a2) ∧ Xi a1 < Xi a2) := fun a1 a2 hab hb2 => by
    have := hX.srt a1 a2 hab hb2
    rw [keyLtT, keyWT, keyWT, lexW_append (keyPrefixT I (Xi a1)) (keyPrefixT I (Xi a2)) (by simp)] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hMemEq : Lvm.X.rd s1.M (bX + b) = Lvm.X.rd s.M (bX + b) := hH1 _ (by simp only [regs] at hbX ⊢; omega)
  refine ⟨fun k hk => ?_, fun hno => ?_,
    fun x hx => hframeK I (lookTIR 1 bX pL) s (loK_lookTIR 1 bX pL) x hx,
    inv_sem I (wf_lookTIR 1 bX pL) hM,
    fun r hr1 hr2 => frame I (lookTIR 1 bX pL) s (wf_lookTIR 1 bX pL) hM r hr2 (nw_lookTIR 1 bX pL hr1)⟩
  · obtain ⟨hkl, hkt, hfirst⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [decide_eq_true_eq] at hkt
    obtain ⟨a0, ha0, e0⟩ := hX.all k hkl
    have htg0 : sortTagW (I.getD (Xi a0).toNat 0) = toWord 3 := by rw [e0]; exact (hTagEq hkl).mpr hkt.1
    have hA0 : ansW I (Xi a0) = packBytes L[k].2.toList := by rw [e0]; exact ansW_entry4 c π L hD.hs hD.hq hD.ht hkl
    have hL0 : lanesLabel (ansW I (Xi a0)) = T := by
      rw [hA0]; change lanesLabel (Multiproof.TruncatedMerkle.lanes L[k].2) = Multiproof.TruncatedMerkle.lanes t; rw [lanesLabel_digest, hkt.2]
    have hf0 : ltTHi I Xi 3 T a0 = false := by
      unfold ltTHi; rw [htg0]; simp only [lexW, lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and]
      exact lexW_ansW_of_lanesLabel_eq (ansW_length ..) hTlen hL0 hTfix
    have hb1 : b ≤ a0 := by by_contra h; exact absurd (hlo a0 (by omega)) (by rw [hf0]; decide)
    have hlt_b : b < L.length := by omega
    have hba : b = a0 := by
      by_contra hne
      have hblta0 : b < a0 := by omega
      have hbf : ltTHi I Xi 3 T b = false := hhi b le_rfl hlt_b
      obtain ⟨k', hk', eb⟩ := hX.cov b hlt_b
      -- `Xi b` has `(sortTag, ansW) ≥ (3, T)` and `< keyWT (Xi a0)`
      have htg_le : sortTagW (I.getD (Xi b).toNat 0) = toWord 3 := by
        have hgt : ¬ (sortTagW (I.getD (Xi b).toNat 0) < toWord 3) := by
          intro hlt; unfold ltTHi at hbf; simp only [lexW, hlt, decide_true, Bool.true_or] at hbf; exact absurd hbf (by decide)
        have hle3 : ¬ (toWord 3 < sortTagW (I.getD (Xi b).toNat 0)) := by
          intro hlt
          rcases hKeySplit b a0 hblta0 ha0 with h' | ⟨h', _⟩
          · simp only [keyPrefixT, htg0, lexW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
            rcases h' with h1 | ⟨h1, _⟩
            · rw [BitVec.lt_def] at hlt h1; omega
            · rw [h1, BitVec.lt_def] at hlt; omega
          · have := congrArg List.head? h'; simp only [keyPrefixT, htg0, List.head?_cons, Option.some.injEq] at this
            rw [this, BitVec.lt_def] at hlt; omega
        apply BitVec.eq_of_toNat_eq; rw [BitVec.lt_def] at hgt hle3; omega
      have hqt' : qTag L[k'].1 = 0 := (hTagEq hk').mp (by rwa [← eb])
      have hAb : ansW I (Xi b) = packBytes L[k'].2.toList := by rw [eb]; exact ansW_entry4 c π L hD.hs hD.hq hD.ht hk'
      have hgt2b : ¬ sortTagLen (I.getD (Xi b).toNat 0).toNat ≤ 2 := by
        have h1 := congrArg BitVec.toNat htg_le
        have hlt5 := sortTagLen_lt (I.getD (Xi b).toNat 0).toNat
        rw [sortTagW, toNat_toWord (by omega), toNat_toWord (by decide)] at h1; omega
      have hgt20 : ¬ sortTagLen (I.getD (Xi a0).toNat 0).toNat ≤ 2 := by
        have h1 := congrArg BitVec.toNat htg0
        have hlt5 := sortTagLen_lt (I.getD (Xi a0).toNat 0).toNat
        rw [sortTagW, toNat_toWord (by omega), toNat_toWord (by decide)] at h1; omega
      obtain ⟨hhb, hab⟩ := ansWMchg_of_gt2 hgt2b
      obtain ⟨hh0, ha0'⟩ := ansWMchg_of_gt2 hgt20
      have hnotltT : lexW (ansW I (Xi b)) T = false := by
        unfold ltTHi at hbf; rw [htg_le] at hbf; simpa [lexW] using hbf
      rcases hKeySplit b a0 hblta0 ha0 with h' | ⟨h', hltPos⟩
      · have hltA : lexW (ansW I (Xi b)) (ansW I (Xi a0)) = true := by
          rw [keyPrefixT, keyPrefixT, htg_le, htg0, hhb, hh0, hab, ha0'] at h'
          simp only [lexW, BitVec.lt_def, lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and] at h'
          exact h'
        -- `T ≤ ansW b < ansW a0` with `lanesLabel (ansW a0) = T` forces `lanesLabel (ansW b) = T`!
        have hLb : lanesLabel (ansW I (Xi b)) = T :=
          lanesLabel_eq_of_between (ansW_length I (Xi b)) (ansW_length I (Xi a0)) hTlen hL0 hnotltT hltA
        have htrim' : trimDigest L[k'].2 = t := by
          apply packBytes_digest_inj
          change Multiproof.TruncatedMerkle.lanes (trimDigest L[k'].2) = T
          rw [← lanesLabel_digest]
          change lanesLabel (packBytes L[k'].2.toList) = T
          rw [← hAb, hLb]
        have hdigEq := hlabels k' hk' k hkl hqt' hkt.1 (by rw [htrim', hkt.2])
        rw [hAb, hA0, hdigEq, lexW_irrefl] at hltA
        exact absurd hltA (by decide)
      · have hAEq : ansW I (Xi b) = ansW I (Xi a0) := by
          have := congrArg (fun l => l.drop 2) h'; simpa [keyPrefixT, hab, ha0'] using this
        have hdigEq : L[k'].2 = L[k].2 := packBytes_digest_inj (by rw [← hAb, hAEq, hA0])
        rw [eb, e0, BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hk'),
          toNat_toWord (posE_lt4 c π L hD.hs hD.ht hkl)] at hltPos
        have hkk : k' < k := by
          by_contra hge
          rcases Nat.lt_or_ge k k' with h2 | h2
          · have := entryOff_lt L h2 hk'.le; simp only [posE4] at hltPos; omega
          · have : k = k' := by omega
            subst this; omega
        have := hfirst k' hkk; simp [hqt', hdigEq, hkt.2] at this
    subst hba
    have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b ha0]
    refine ⟨b, ha0, ?_, ?_, e0⟩
    · rw [hS', he2, hf2]
    · rw [hS', he1, hfx, hXeq, htg0, hL0]; simp [ha0, bW]
  · rw [hS', he1, hfx]
    by_cases hblt : b < L.length
    · have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
      obtain ⟨k, hk, ek⟩ := hX.cov b hblt
      rw [hXeq]
      by_cases h1 : lanesLabel (ansW I (Xi b)) = T
      · have h2 : sortTagW (I.getD (Xi b).toNat 0) ≠ toWord 3 := by
          intro htg
          have hqt := (hTagEq hk).mp (by rwa [← ek])
          have htrim : trimDigest L[k].2 = t := by
            apply packBytes_digest_inj
            change Multiproof.TruncatedMerkle.lanes (trimDigest L[k].2) = T
            rw [← lanesLabel_digest]
            change lanesLabel (packBytes L[k].2.toList) = T
            rw [← ansW_entry4 c π L hD.hs hD.hq hD.ht hk, ← ek, h1]
          have := List.findIdx?_eq_none_iff.mp hno L[k] (List.getElem_mem hk)
          simp [hqt, htrim] at this
        simp only [hblt, h1, h2, decide_true, decide_false, Bool.true_and, Bool.and_false, bW]; rfl
      · simp [hblt, h1, bW]
    · simp [hblt, bW]

/-! ### Semantics of `lookMchgDyn` (`st ∈ {0, 1, 2}`, ZERO `Nodup`, exact `L.take jSep` freeze) -/

def ltTMchg (I : Array Word) (X : ℕ → Word) (st : ℕ) (hdr : Word) (T : List Word) (a : ℕ) : Bool :=
  lexW (keyPrefixT I (X a)) (toWord st :: hdr :: T)

private theorem sortTagW_eq_iff_targetLen {st : ℕ} (hst : st ≤ 2) (v : Word) :
    sortTagW v = toWord st ↔ v = toWord (targetLenMchg st) := by
  have hlt := sortTagLen_lt v.toNat
  have htl : targetLenMchg st < 2 ^ 64 := by rcases (show st = 0 ∨ st = 1 ∨ st = 2 by omega) with rfl | rfl | rfl <;> decide
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [sortTagW, toNat_toWord (by omega), toNat_toWord (by omega)] at h1
    exact word_eq_of_toNat htl ((sortTagLen_eq_mchg hst v.toNat).mp h1)
  · intro h
    subst h
    unfold sortTagW
    rw [toNat_toWord htl]
    exact congrArg toWord ((sortTagLen_eq_mchg hst _).mpr rfl)

private theorem ansLtMchgBody_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hsz : sortTagLen (I.getD (Lvm.X.rd s.M rX).toNat 0).toNat ≤ 2)
    (hMk : Lvm.X.rd s.M rMkM = mchgMask64 ((Lvm.X.rd s.M rHdr).toNat % 16))
    (hV : Lvm.X.rd s.M rV = mchgMask2_64 ((Lvm.X.rd s.M rHdr).toNat % 16)) :
    Lvm.X.rd (semXIR I ansLtMchgBody s).M rF =
      bW (lexW (mchgHdrKey I (Lvm.X.rd s.M rX) :: ansWMchg I (Lvm.X.rd s.M rX))
        (Lvm.X.rd s.M rHdr :: [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3])) := by
  set x := Lvm.X.rd s.M rX
  have hHdrVal : I.getD (aposW I x - 1).toNat 0 = mchgHdrKey I x := by
    unfold mchgHdrKey; rw [ite_eq_left hsz]
  have hM1 := inv_sem I wf_aposIR' hM
  have ha1 := aposIR_sem I s hM (.inl ⟨rfl, rfl⟩)
  have hfr1 : ∀ q ∈ [rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I (aposIR rPa rX) s).M q = Lvm.X.rd s.M q := fun q hq =>
    frame I _ s wf_aposIR' hM q ((by decide : ∀ r ∈ [rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], r < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [aposIR, ceil8Ps, Writes, Prim.dst, rQL, rKc, rT2, rPa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3])
  rw [ansLtMchgBody, semXIR_seq]
  generalize semXIR I (aposIR rPa rX) s = s1 at hM1 ha1 hfr1
  -- Load `rHa := I[rPa - 1]`
  let pHa : XIR := .seq (.blk [.op .sub rAd rPa cOne]) (.input rHa rAd)
  let pA3 : XIR := .seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.input rKa rAd)
  let pRest : XIR := .seq (.blk [.op .and rKa rKa rMkM])
    (.seq (.blk [.op .ltu rF rKa rQ3])
      (.seq cmpTWord2Mchg (.seq (cmpTWord 1 rQ1) (.seq (cmpTWord 0 rQ0)
        (.blk [.op .ltu rG rHa rHdr, .op .eq rH rHa rHdr, .op .and rH rH rF, .op .or rF rG rH])))))
  have hwfHa : WF pHa := by simp +decide [pHa, WF, Prim.dst, rAd, rHa]
  have hM2 := inv_sem I hwfHa hM1
  have hHa2 : Lvm.X.rd (semXIR I pHa s1).M rHa = mchgHdrKey I x := by
    have hs1 := hM1.1; have hc1 : Lvm.X.rd s1.M cOne = 1 := hM1.2 0 (by decide); simp only [regs] at hs1
    simp only [pHa, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [ha1, hc1]
    exact hHdrVal
  have hfr2 : ∀ q ∈ [rPa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I pHa s1).M q = Lvm.X.rd s1.M q := fun q hq =>
    frame I pHa s1 hwfHa hM1 q ((by decide : ∀ r ∈ [rPa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], r < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [pHa, Writes, Prim.dst, rAd, rHa, rPa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3])
  have hDec1 : semXIR I (.seq (.blk [.op .sub rAd rPa cOne]) (.seq (.input rHa rAd)
      (.seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.seq (.input rKa rAd) pRest)))) s1 =
      semXIR I pRest (semXIR I pA3 (semXIR I pHa s1)) := by
    simp only [pHa, pA3, semXIR_seq]
  rw [hDec1]
  generalize semXIR I pHa s1 = s2 at hM2 hHa2 hfr2 ⊢
  -- Load `rKa := I[rPa + 3]`
  have hwfA3 : WF pA3 := by simp +decide [pA3, WF, Prim.dst, rKc, rAd, rKa]
  have hM3 := inv_sem I hwfA3 hM2
  have hKa3 : Lvm.X.rd (semXIR I pA3 s2).M rKa = (ansW I x).getD 3 0 := by
    have hs2 := hM2.1; simp only [regs] at hs2
    simp only [pA3, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hfr2 rPa (by simp), ha1, XOp.eval]
    exact (ansW_getD I x (by decide : 3 < 4)).symm
  have hfr3 : ∀ q ∈ [rPa, rHa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I pA3 s2).M q = Lvm.X.rd s2.M q := fun q hq =>
    frame I pA3 s2 hwfA3 hM2 q ((by decide : ∀ r ∈ [rPa, rHa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], r < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [pA3, Writes, Prim.dst, rKc, rAd, rKa, rPa, rHa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3])
  generalize semXIR I pA3 s2 = s3 at hM3 hKa3 hfr3 ⊢
  -- Mask `rKa := rKa &&& rMkM = mchgMaskWord (Lvm.X.rd s.M rHdr) rKa` (using hoisted `rMkM`)
  have hwfMk : WF (.blk [.op .and rKa rKa rMkM]) := by simp +decide [WF, Prim.dst, rKa]
  have hM4 := inv_sem I hwfMk hM3
  have hKa4 : Lvm.X.rd (semXIR I (.blk [.op .and rKa rKa rMkM]) s3).M rKa =
      mchgMaskWord (Lvm.X.rd s.M rHdr) ((ansW I x).getD 3 0) := by
    have hs3 := hM3.1; simp only [regs] at hs3
    simp only [semXIR, runPrims, List.foldl, Prim.run, rd_set_self (show rKa < s3.M.size by unfold rKa; omega),
      hKa3, hfr3 rMkM (by simp), hfr2 rMkM (by simp), hfr1 rMkM (by simp), hMk]
    rfl
  have hfr4 : ∀ q ∈ [rPa, rHa, rV, rHdr, rQ0, rQ1, rQ2, rQ3],
      Lvm.X.rd (semXIR I (.blk [.op .and rKa rKa rMkM]) s3).M q = Lvm.X.rd s3.M q := fun q hq =>
    frame I _ s3 hwfMk hM3 q ((by decide : ∀ r ∈ [rPa, rHa, rV, rHdr, rQ0, rQ1, rQ2, rQ3], r < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [Writes, Prim.dst, rKa, rPa, rHa, rV, rHdr, rQ0, rQ1, rQ2, rQ3])
  unfold pRest; rw [semXIR_seq]
  generalize semXIR I (.blk [.op .and rKa rKa rMkM]) s3 = s4 at hM4 hKa4 hfr4 ⊢
  -- `rF := rKa < rQ3`
  have hwfLt3 : WF (.blk [.op .ltu rF rKa rQ3]) := by simp +decide [WF, Prim.dst, rF]
  have hM5 := inv_sem I hwfLt3 hM4
  have hF5 : Lvm.X.rd (semXIR I (.blk [.op .ltu rF rKa rQ3]) s4).M rF =
      bW (decide (mchgMaskWord (Lvm.X.rd s.M rHdr) ((ansW I x).getD 3 0) < Lvm.X.rd s.M rQ3)) := by
    have hs4 := hM4.1; simp only [regs] at hs4
    simp only [semXIR, runPrims, List.foldl, Prim.run, rd_set_self (show rF < s4.M.size by unfold rF; omega),
      hKa4, hfr4 rQ3 (by simp), hfr3 rQ3 (by simp), hfr2 rQ3 (by simp), hfr1 rQ3 (by simp)]
    exact ltu_bW _ _
  have hfr5 : ∀ q ∈ [rPa, rHa, rV, rHdr, rQ0, rQ1, rQ2, rQ3],
      Lvm.X.rd (semXIR I (.blk [.op .ltu rF rKa rQ3]) s4).M q = Lvm.X.rd s4.M q := fun q hq =>
    frame I _ s4 hwfLt3 hM4 q ((by decide : ∀ r ∈ [rPa, rHa, rV, rHdr, rQ0, rQ1, rQ2, rQ3], r < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [Writes, Prim.dst, rF, rPa, rHa, rV, rHdr, rQ0, rQ1, rQ2, rQ3])
  rw [semXIR_seq]
  generalize semXIR I (.blk [.op .ltu rF rKa rQ3]) s4 = s5 at hM5 hF5 hfr5
  -- Fold masked word `2` via `cmpTWord2Mchg`, then words `1, 0` via `cmpTWord`
  have step : ∀ (s' : St), Inv s'.M → Lvm.X.rd s'.M rPa = aposW I x →
      Lvm.X.rd s'.M rHa = mchgHdrKey I x → Lvm.X.rd s'.M rHdr = Lvm.X.rd s.M rHdr →
      (∀ q ∈ [rQ0, rQ1, rQ2, rQ3], Lvm.X.rd s'.M q = Lvm.X.rd s.M q) →
      ∀ (w r : ℕ) (p : Bool), w < 4 → (r = rQ0 ∨ r = rQ1 ∨ r = rQ2 ∨ r = rQ3) → Lvm.X.rd s'.M rF = bW p →
      Lvm.X.rd (semXIR I (cmpTWord w r) s').M rF = bW (decide ((ansW I x).getD w 0 < Lvm.X.rd s.M r) ||
        (decide ((ansW I x).getD w 0 = Lvm.X.rd s.M r) && p)) ∧
      Inv (semXIR I (cmpTWord w r) s').M ∧ Lvm.X.rd (semXIR I (cmpTWord w r) s').M rPa = aposW I x ∧
      Lvm.X.rd (semXIR I (cmpTWord w r) s').M rHa = mchgHdrKey I x ∧
      Lvm.X.rd (semXIR I (cmpTWord w r) s').M rHdr = Lvm.X.rd s.M rHdr ∧
      (∀ q ∈ [rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I (cmpTWord w r) s').M q = Lvm.X.rd s.M q) :=
    fun s' hM' ha hha hhdr hq w r p hw hr hf => by
      have hrq : Lvm.X.rd s'.M r = Lvm.X.rd s.M r := hq r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)
      have hFr : ∀ q, q = rHa ∨ q = rHdr → Lvm.X.rd (semXIR I (cmpTWord w r) s').M q = Lvm.X.rd s'.M q := fun q hqm =>
        frame I _ s' (wf_cmpTWord w r) hM' q (by rcases hqm with rfl | rfl <;> decide) (by
          rcases hqm with rfl | rfl <;> simp +decide [cmpTWord, Writes, Prim.dst, rKc, rAd, rKa, rG, rH, rF, rHa, rHdr])
      refine ⟨?_, inv_sem I (wf_cmpTWord w r) hM',
        by rw [cmpTWord_frame I s' hM' w r (by simp), ha],
        by rw [hFr _ (.inl rfl), hha], by rw [hFr _ (.inr rfl), hhdr], fun q hqm => by
          rw [cmpTWord_frame I s' hM' w r
            ((by decide : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], r ∈ [rPa, rX, rHf, rMd] ++ srL) q hqm), hq q hqm]⟩
      rw [cmpTWord_sem I s' hM' hw hr, ha, hf, hrq, ansW_getD I x hw, fold_bW]
  have ha5 : Lvm.X.rd s5.M rPa = aposW I x := by rw [hfr5 rPa (by simp), hfr4 rPa (by simp), hfr3 rPa (by simp), hfr2 rPa (by simp), ha1]
  have hha5 : Lvm.X.rd s5.M rHa = mchgHdrKey I x := by rw [hfr5 rHa (by simp), hfr4 rHa (by simp), hfr3 rHa (by simp), hHa2]
  have hV5 : Lvm.X.rd s5.M rV = mchgMask2_64 ((Lvm.X.rd s.M rHdr).toNat % 16) := by
    rw [hfr5 rV (by simp), hfr4 rV (by simp), hfr3 rV (by simp), hfr2 rV (by simp), hfr1 rV (by simp), hV]
  have hhdr5 : Lvm.X.rd s5.M rHdr = Lvm.X.rd s.M rHdr := by rw [hfr5 rHdr (by simp), hfr4 rHdr (by simp), hfr3 rHdr (by simp), hfr2 rHdr (by simp), hfr1 rHdr (by simp)]
  have hq5 : ∀ q ∈ [rQ0, rQ1, rQ2, rQ3], Lvm.X.rd s5.M q = Lvm.X.rd s.M q := fun q hq => by
    have hq' : q ∈ [rPa, rHa, rV, rHdr, rQ0, rQ1, rQ2, rQ3] := by rcases (by simpa using hq : q = rQ0 ∨ q = rQ1 ∨ q = rQ2 ∨ q = rQ3) with rfl | rfl | rfl | rfl <;> simp
    have hq3 : q ∈ [rPa, rHa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3] := by rcases (by simpa using hq : q = rQ0 ∨ q = rQ1 ∨ q = rQ2 ∨ q = rQ3) with rfl | rfl | rfl | rfl <;> simp
    have hq2 : q ∈ [rPa, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3] := by rcases (by simpa using hq : q = rQ0 ∨ q = rQ1 ∨ q = rQ2 ∨ q = rQ3) with rfl | rfl | rfl | rfl <;> simp
    have hq1 : q ∈ [rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3] := by rcases (by simpa using hq : q = rQ0 ∨ q = rQ1 ∨ q = rQ2 ∨ q = rQ3) with rfl | rfl | rfl | rfl <;> simp
    rw [hfr5 q hq', hfr4 q hq', hfr3 q hq3, hfr2 q hq2, hfr1 q hq1]
  rw [semXIR_seq]
  have hwfW2 : WF cmpTWord2Mchg := by simp +decide [cmpTWord2Mchg, WF, Prim.dst, rKc, rAd, rKa, rG, rH, rF]
  have m2 : Inv (semXIR I cmpTWord2Mchg s5).M := inv_sem I hwfW2 hM5
  have hfrW2 : ∀ q ∈ [rPa, rHa, rHdr, rQ0, rQ1, rQ2, rQ3],
      Lvm.X.rd (semXIR I cmpTWord2Mchg s5).M q = Lvm.X.rd s5.M q := fun q hq =>
    frame I _ s5 hwfW2 hM5 q ((by decide : ∀ z ∈ [rPa, rHa, rHdr, rQ0, rQ1, rQ2, rQ3], z < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [cmpTWord2Mchg, Writes, Prim.dst, rKc, rAd, rKa, rG, rH, rF, rPa, rHa, rHdr, rQ0, rQ1, rQ2, rQ3])
  have f2 : Lvm.X.rd (semXIR I cmpTWord2Mchg s5).M rF =
      bW (decide (mchgMask2Word (Lvm.X.rd s.M rHdr) ((ansW I x).getD 2 0) < Lvm.X.rd s.M rQ2) ||
        (decide (mchgMask2Word (Lvm.X.rd s.M rHdr) ((ansW I x).getD 2 0) = Lvm.X.rd s.M rQ2) &&
          decide (mchgMaskWord (Lvm.X.rd s.M rHdr) ((ansW I x).getD 3 0) < Lvm.X.rd s.M rQ3))) := by
    have hs5 := hM5.1; simp only [regs] at hs5
    simp only [cmpTWord2Mchg, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rV, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne, rQ2]); omega)) only [rd_set_self, rd_set_ne]
    simp only [ha5, hV5, hq5 rQ2 (by simp), hF5, XOp.eval]
    rw [← ansW_getD I x (by decide : 2 < 4)]
    exact fold_bW _ _ _
  have a2 : Lvm.X.rd (semXIR I cmpTWord2Mchg s5).M rPa = aposW I x := (hfrW2 rPa (by simp)).trans ha5
  have ha2' : Lvm.X.rd (semXIR I cmpTWord2Mchg s5).M rHa = mchgHdrKey I x := (hfrW2 rHa (by simp)).trans hha5
  have hd2 : Lvm.X.rd (semXIR I cmpTWord2Mchg s5).M rHdr = Lvm.X.rd s.M rHdr := (hfrW2 rHdr (by simp)).trans hhdr5
  have q2 : ∀ q ∈ [rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I cmpTWord2Mchg s5).M q = Lvm.X.rd s.M q := fun q hq =>
    (hfrW2 q (by rcases (by simpa using hq : q = rQ0 ∨ q = rQ1 ∨ q = rQ2 ∨ q = rQ3) with rfl | rfl | rfl | rfl <;> simp)).trans (hq5 q hq)
  generalize semXIR I cmpTWord2Mchg s5 = s6 at f2 m2 a2 ha2' hd2 q2
  rw [semXIR_seq]
  obtain ⟨f1, m1, a1, ha1', hd1, q1⟩ := step s6 m2 a2 ha2' hd2 q2 1 rQ1 _ (by decide) (.inr (.inl rfl)) f2
  generalize semXIR I (cmpTWord 1 rQ1) s6 = s7 at f1 m1 a1 ha1' hd1 q1
  rw [semXIR_seq]
  obtain ⟨f0, m0, -, ha0', hd0, -⟩ := step s7 m1 a1 ha1' hd1 q1 0 rQ0 _ (by decide) (.inl rfl) f1
  generalize semXIR I (cmpTWord 0 rQ0) s7 = s8 at f0 m0 ha0' hd0
  have hs8 := m0.1; simp only [regs] at hs8
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [ha0', hd0, f0, fold_bW]
  congr 1
  unfold ansWMchg
  have hl := ansW_length I x
  match hA : ansW I x, hl with
  | [w0, w1, w2, w3], _ =>
    by_cases hhe : mchgHdrKey I x = Lvm.X.rd s.M rHdr
    · rw [hhe]; simp [lexW]
    · simp [lexW, hhe]

private theorem ansLtMchgIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {st : ℕ} (hst : st ≤ 2)
    (hMk : Lvm.X.rd s.M rMkM = mchgMask64 ((Lvm.X.rd s.M rHdr).toNat % 16))
    (hV : Lvm.X.rd s.M rV = mchgMask2_64 ((Lvm.X.rd s.M rHdr).toNat % 16)) :
    Lvm.X.rd (semXIR I (ansLtMchgIR st) s).M rF =
      bW (lexW (keyPrefixT I (Lvm.X.rd s.M rX))
        (toWord st :: Lvm.X.rd s.M rHdr :: [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3])) := by
  set x := Lvm.X.rd s.M rX
  set v := I.getD x.toNat 0
  have hs := hM.1; simp only [regs] at hs
  let pre : XIR := .seq (.input rQL rX) (.blk [.const rKc (toWord (targetLenMchg st)), .op .eq rH rQL rKc])
  have hwfPre : WF pre := by simp +decide [pre, WF, Prim.dst, rQL, rKc, rH]
  have hM1 := inv_sem I hwfPre hM
  have hQL1 : Lvm.X.rd (semXIR I pre s).M rQL = v := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; rfl
  have hH1 : Lvm.X.rd (semXIR I pre s).M rH = bW (decide (v = toWord (targetLenMchg st))) := by
    simp only [pre, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; exact eq_bW _ _
  have hfr1 : ∀ q ∈ [rX, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I pre s).M q = Lvm.X.rd s.M q := fun q hq =>
    frame I pre s hwfPre hM q ((by decide : ∀ r ∈ [rX, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3], r < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [pre, Writes, Prim.dst, rQL, rKc, rH, rX, rMkM, rV, rHdr, rQ0, rQ1, rQ2, rQ3])
  rw [show semXIR I (ansLtMchgIR st) s = semXIR I (.ite rH ansLtMchgBody (.blk (tagLtMchgPs st))) (semXIR I pre s) from by
    simp [ansLtMchgIR, pre, semXIR_seq]]
  generalize semXIR I pre s = s1 at hM1 hQL1 hH1 hfr1
  rw [semXIR_ite, hH1]
  by_cases heq : v = toWord (targetLenMchg st)
  · rw [decide_eq_true heq, ite_eq_right bW_ne_zero]
    have htg : sortTagW v = toWord st := (sortTagW_eq_iff_targetLen hst v).mpr heq
    have hsz : sortTagLen v.toNat ≤ 2 := by
      have h1 := congrArg BitVec.toNat htg
      have hlt5 := sortTagLen_lt v.toNat
      rw [sortTagW, toNat_toWord (by omega), toNat_toWord (by omega)] at h1; omega
    have hMk1 : Lvm.X.rd s1.M rMkM = mchgMask64 ((Lvm.X.rd s1.M rHdr).toNat % 16) := by
      rw [hfr1 rMkM (by simp), hfr1 rHdr (by simp)]; exact hMk
    have hV1 : Lvm.X.rd s1.M rV = mchgMask2_64 ((Lvm.X.rd s1.M rHdr).toNat % 16) := by
      rw [hfr1 rV (by simp), hfr1 rHdr (by simp)]; exact hV
    rw [ansLtMchgBody_sem I s1 hM1 (by rw [hfr1 rX (by simp)]; exact hsz) hMk1 hV1,
      hfr1 rX (by simp), hfr1 rHdr (by simp), hfr1 rQ0 (by simp), hfr1 rQ1 (by simp),
      hfr1 rQ2 (by simp), hfr1 rQ3 (by simp)]
    unfold keyPrefixT; rw [htg]; simp only [lexW, BitVec.lt_def, lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and]; rfl
  · rw [decide_eq_false heq, ite_eq_left bW_false]
    have hne : sortTagW v ≠ toWord st := fun h => heq ((sortTagW_eq_iff_targetLen hst v).mp h)
    have hhs1 := hM1.1; simp only [regs] at hhs1
    have hlt_iff : sortTagW v < toWord st ↔ sortTagLen v.toNat < st := by
      have hlt5 := sortTagLen_lt v.toNat
      rw [sortTagW, BitVec.lt_def, toNat_toWord (by omega), toNat_toWord (by omega)]
    unfold keyPrefixT
    rw [show I.getD x.toNat 0 = v from rfl]
    simp only [lexW, hne, decide_false, Bool.false_and, Bool.or_false]
    rcases (show st = 0 ∨ st = 1 ∨ st = 2 by omega) with rfl | rfl | rfl
    · simp only [tagLtMchgPs, semXIR, runPrims, List.foldl, Prim.run,
        rd_set_self (show rF < s1.M.size by unfold rF; omega)]
      have hnot : ¬ (sortTagW v < toWord 0) := by rw [hlt_iff]; omega
      rw [decide_eq_false hnot]; rfl
    · simp only [tagLtMchgPs, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hQL1, eq_bW]
      congr 1
      have hiff : v = 69 ↔ sortTagW v < toWord 1 := by
        rw [hlt_iff, show sortTagLen v.toNat < 1 ↔ sortTagLen v.toNat = 0 by omega,
          sortTagLen_eq_mchg (st := 0) (by decide), targetLenMchg]
        constructor
        · intro h; rw [h]; rfl
        · intro h; exact word_eq_of_toNat (by decide) h
      exact decide_eq_decide.mpr hiff
    · simp only [tagLtMchgPs, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hQL1, eq_bW, bW_or]
      congr 1
      have hiff : (v = 69 ∨ v = 349) ↔ sortTagW v < toWord 2 := by
        rw [hlt_iff, show sortTagLen v.toNat < 2 ↔ sortTagLen v.toNat = 0 ∨ sortTagLen v.toNat = 1 by omega,
          sortTagLen_eq_mchg (st := 0) (by decide), sortTagLen_eq_mchg (st := 1) (by decide)]
        simp only [targetLenMchg]
        constructor
        · rintro (h | h) <;> rw [h] <;> decide
        · rintro (h | h)
          · exact .inl (word_eq_of_toNat (by decide) h)
          · exact .inr (word_eq_of_toNat (by decide) h)
      by_cases h1 : v = 69 <;> by_cases h2 : v = 349
      · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true (hiff.mp (.inl h1))]; rfl
      · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true (hiff.mp (.inl h1))]; rfl
      · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true (hiff.mp (.inr h2))]; rfl
      · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false (fun h => by rcases hiff.mpr h with h' | h' <;> contradiction)]; rfl

private theorem nw_ansLtMchgIR (st : ℕ) :
    ∀ r ∈ [rHf, rMd, rHdr, crSep, rMkM, rV] ++ srL, ¬ Writes (ansLtMchgIR st) r := by
  intro r hr
  simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
  match st with
  | 0 | 1 | _ + 2 =>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [ansLtMchgIR, ansLtMchgBody, tagLtMchgPs, aposIR, ceil8Ps, cmpTWord2Mchg, cmpTWord,
        Writes, Prim.dst, rQL, rKc, rT1, rT2, rPa, rAd, rHa, rKa, rMkM, rV, rF, rG, rH,
        rHf, rMd, rHdr, crSep, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3]

private theorem bsBodyMchg_sem {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) {st : ℕ} (hst : st ≤ 2)
    {n lo len : ℕ} {hdr sep : Word} {T : List Word} {X : ℕ → Word}
    (hR : SRegs s.M n lo len T) (hHdr : Lvm.X.rd s.M rHdr = hdr) (hSep : Lvm.X.rd s.M crSep = sep)
    (hMk : Lvm.X.rd s.M rMkM = mchgMask64 (hdr.toNat % 16))
    (hV : Lvm.X.rd s.M rV = mchgMask2_64 (hdr.toNat % 16))
    (hb : lo + len ≤ n) (hn : n < 2 ^ 62) (hX : ∀ a < n, Lvm.X.rd s.M (bX + a) = X a) :
    SRegs (semXIR I (bsBodyMchg st bX) s).M n (bsStep (ltTMchg I X st hdr T) (lo, len)).1
      (bsStep (ltTMchg I X st hdr T) (lo, len)).2 T ∧
    Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M rHdr = hdr ∧
    Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M crSep = sep ∧
    Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M rMkM = mchgMask64 (hdr.toNat % 16) ∧
    Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M rV = mchgMask2_64 (hdr.toNat % 16) := by
  have hKeep : Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M rHdr = hdr ∧
      Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M crSep = sep ∧
      Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M rMkM = mchgMask64 (hdr.toNat % 16) ∧
      Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M rV = mchgMask2_64 (hdr.toNat % 16) := by
    have hf : ∀ r, (r = rHdr ∨ r = crSep ∨ r = rMkM ∨ r = rV) → Lvm.X.rd (semXIR I (bsBodyMchg st bX) s).M r = Lvm.X.rd s.M r := fun r hr =>
      frame I _ s (wf_bsBodyMchg st bX) hM r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by
        match st with
        | 0 | 1 | _ + 2 =>
          rcases hr with rfl | rfl | rfl | rfl <;>
            simp +decide [bsBodyMchg, ansLtMchgIR, ansLtMchgBody, tagLtMchgPs, aposIR, ceil8Ps,
              cmpTWord2Mchg, cmpTWord, Writes, Prim.dst, rKc, rHf, rMd, rAd, rX, rQL, rT1, rT2,
              rPa, rHa, rKa, rMkM, rV, rF, rG, rH, rLo, rLn, rHdr, crSep])
    exact ⟨(hf _ (.inl rfl)).trans hHdr, (hf _ (.inr (.inl rfl))).trans hSep,
      (hf _ (.inr (.inr (.inl rfl)))).trans hMk, (hf _ (.inr (.inr (.inr rfl)))).trans hV⟩
  refine ⟨?_, hKeep⟩
  have hs := hM.1; simp only [regs] at hs
  rw [bsBodyMchg, semXIR_ite, hR.len]
  by_cases h0 : len = 0
  · subst h0; simp only [show toWord 0 = 0 from rfl, ↓reduceIte, bsStep]; exact hR
  have hne : toWord len ≠ 0 := fun h => h0 (by
    have := congrArg BitVec.toNat h; rwa [toNat_toWord (by omega)] at this)
  rw [if_neg hne]
  have e : bsStep (ltTMchg I X st hdr T) (lo, len) = if ltTMchg I X st hdr T (lo + len / 2) = true then
      (lo + len / 2 + 1, len - len / 2 - 1) else (lo, len / 2) := by simp [bsStep, h0]
  rw [e]
  have hwf1 : WF (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
      .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) := by
    simp +decide [WF, Prim.dst, rKc, rHf, rMd, rAd]
  have h1 : Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rHf = toWord (len / 2) ∧
      Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rMd = toWord (lo + len / 2) ∧
      Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rAd = toWord (lo + len / 2 + bX) ∧
      Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rHdr = hdr ∧
      Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rMkM = mchgMask64 (hdr.toNat % 16) ∧
      Lvm.X.rd (semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s).M rV = mchgMask2_64 (hdr.toNat % 16) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rKc, rHf, rMd, rAd, rHdr, rMkM, rV]; omega)) only [rd_set_self, rd_set_ne]
    · rw [hR.len, shr_one_toWord (by omega)]
    · rw [hR.len, shr_one_toWord (by omega), hR.lo, add_toWord]
    · rw [hR.len, shr_one_toWord (by omega), hR.lo, add_toWord]; exact add_toWord _ _
    · exact hHdr
    · exact hMk
    · exact hV
  have hR1 := hR.sem (I := I) hM hwf1 (by simp +decide [srL, Writes, Prim.dst, rKc, rHf, rMd, rAd, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  have hM1 := inv_sem I hwf1 hM
  have hH1 := hframe I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
    .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s (by simp +decide [Lo, Prim.dst, regs, rKc, rHf, rMd, rAd])
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
    .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) s = s1 at h1 hR1 hM1 hH1
  obtain ⟨hf1, hd1, ha1, hhdr1, hmk1, hv1⟩ := h1; have hs1 := hM1.1; simp only [regs] at hs1
  have hx2 : Lvm.X.rd (semXIR I (.load rX rAd) s1).M rX = X (lo + len / 2) := by
    simp only [semXIR]
    rw [rd_set_self (by unfold rX; omega), ha1, toNat_toWord (by omega),
      hH1 _ (by simp only [regs] at hbX ⊢; omega), Nat.add_comm (lo + len / 2) bX, hX _ (by omega)]
  have hfr2 : ∀ q ∈ [rHf, rMd, rHdr, rMkM, rV] ++ srL, Lvm.X.rd (semXIR I (.load rX rAd) s1).M q = Lvm.X.rd s1.M q := fun q hq => by
    simp only [semXIR]; exact rd_set_ne ((by decide : ∀ r ∈ [rHf, rMd, rHdr, rMkM, rV] ++ srL, rX ≠ r) q hq)
  have hR2 := hR1.sem (I := I) (P := .load rX rAd) hM1 (by simp +decide [WF, rX])
    (by simp +decide [srL, Writes, rX, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  have hM2 := inv_sem I (P := .load rX rAd) (by simp +decide [WF, rX]) hM1
  rw [semXIR_seq]
  generalize semXIR I (.load rX rAd) s1 = s2 at hx2 hfr2 hR2 hM2
  have hMk2 : Lvm.X.rd s2.M rMkM = mchgMask64 ((Lvm.X.rd s2.M rHdr).toNat % 16) := by
    rw [hfr2 rMkM (by simp), hfr2 rHdr (by simp), hhdr1]; exact hmk1
  have hV2 : Lvm.X.rd s2.M rV = mchgMask2_64 ((Lvm.X.rd s2.M rHdr).toNat % 16) := by
    rw [hfr2 rV (by simp), hfr2 rHdr (by simp), hhdr1]; exact hv1
  have hF3 : Lvm.X.rd (semXIR I (ansLtMchgIR st) s2).M rF = bW (ltTMchg I X st hdr T (lo + len / 2)) := by
    rw [ansLtMchgIR_sem I s2 hM2 hst hMk2 hV2, hx2, hfr2 rHdr (by simp), hhdr1, hR2.q]; rfl
  have hfr3 : ∀ q ∈ [rHf, rMd, rHdr, crSep, rMkM, rV] ++ srL, Lvm.X.rd (semXIR I (ansLtMchgIR st) s2).M q = Lvm.X.rd s2.M q := fun q hq =>
    frame I _ s2 (wf_ansLtMchgIR st) hM2 q ((by decide : ∀ r ∈ [rHf, rMd, rHdr, crSep, rMkM, rV] ++ srL, r < regs) q hq) (nw_ansLtMchgIR st q hq)
  have hR3 := hR2.sem (I := I) (P := ansLtMchgIR st) hM2 (wf_ansLtMchgIR st)
    (fun r hr => nw_ansLtMchgIR st r (List.mem_append_right _ hr))
  have hM3 := inv_sem I (wf_ansLtMchgIR st) hM2
  have hhf3 : Lvm.X.rd (semXIR I (ansLtMchgIR st) s2).M rHf = toWord (len / 2) := by rw [hfr3 _ (by simp), hfr2 _ (by simp), hf1]
  have hmd3 : Lvm.X.rd (semXIR I (ansLtMchgIR st) s2).M rMd = toWord (lo + len / 2) := by rw [hfr3 _ (by simp), hfr2 _ (by simp), hd1]
  rw [semXIR_seq]
  generalize semXIR I (ansLtMchgIR st) s2 = s3 at hF3 hR3 hM3 hhf3 hmd3
  have hs3 := hM3.1; have hc3 : Lvm.X.rd s3.M cOne = 1 := hM3.2 0 (by decide); simp only [regs] at hs3
  rw [semXIR_ite, hF3]
  by_cases hp : ltTMchg I X st hdr T (lo + len / 2) = true
  · rw [hp, if_neg bW_ne_zero, if_pos rfl]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [semXIR, runPrims, List.foldl, Prim.run] <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn]; omega)) only [rd_set_self, rd_set_ne]
    · rw [hmd3, hc3, add_one_toWord]
    · rw [hR3.len, hhf3, hc3, sub_toWord (by omega) (by omega), show (1 : Word) = toWord 1 from rfl, sub_toWord (by omega) (by omega)]
    · exact hR3.n
    · exact hR3.q
  · rw [(Bool.not_eq_true _).mp hp, if_pos bW_false, if_neg (by simp)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [semXIR, runPrims, List.foldl, Prim.run] <;>
    simp (disch := first | decide | (simp only [size_set, rLn]; omega)) only [rd_set_self, rd_set_ne]
    · exact hR3.lo
    · rw [hhf3, or_self_eval]
    · exact hR3.n
    · exact hR3.q

private theorem bsLoopMchg {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) {st : ℕ} (hst : st ≤ 2) {n : ℕ} {hdr sep : Word} {T : List Word} {X : ℕ → Word}
    (hn : n < 2 ^ 62) :
    ∀ (m : ℕ) (s : St) (lo len : ℕ), Inv s.M → SRegs s.M n lo len T →
      Lvm.X.rd s.M rHdr = hdr → Lvm.X.rd s.M crSep = sep →
      Lvm.X.rd s.M rMkM = mchgMask64 (hdr.toNat % 16) →
      Lvm.X.rd s.M rV = mchgMask2_64 (hdr.toNat % 16) → lo + len ≤ n →
      (∀ a < n, Lvm.X.rd s.M (bX + a) = X a) →
      Inv (iterL (semXIR I (bsBodyMchg st bX)) rCB m s).M ∧
      SRegs (iterL (semXIR I (bsBodyMchg st bX)) rCB m s).M n (bsRun (ltTMchg I X st hdr T) m (lo, len)).1
        (bsRun (ltTMchg I X st hdr T) m (lo, len)).2 T ∧
      Lvm.X.rd (iterL (semXIR I (bsBodyMchg st bX)) rCB m s).M rHdr = hdr ∧
      Lvm.X.rd (iterL (semXIR I (bsBodyMchg st bX)) rCB m s).M crSep = sep ∧
      ∀ x, regs ≤ x → Lvm.X.rd (iterL (semXIR I (bsBodyMchg st bX)) rCB m s).M x = Lvm.X.rd s.M x
  | 0, _, _, _, hM, hR, hHdr, hSep, _, _, _, _ => ⟨hM, hR, hHdr, hSep, fun _ _ => rfl⟩
  | m + 1, s, lo, len, hM, hR, hHdr, hSep, hMk, hV, hb, hX => by
    obtain ⟨h1, hH', hS', hMk', hV'⟩ := bsBodyMchg_sem hbX hbX2 I s hM hst hR hHdr hSep hMk hV hb hn hX
    have hH := hframe I (bsBodyMchg st bX) s (lo_bsBodyMchg st bX)
    have hM1 := inv_sem I (wf_bsBodyMchg st bX) hM
    have hM' : Inv (decS rCB (semXIR I (bsBodyMchg st bX) s)).M := inv_of_frame hM1 (size_decS ..)
      fun i hi => rd_decS (by simp only [rCB]; omega) _
    have hHeap : ∀ x, regs ≤ x → Lvm.X.rd (decS rCB (semXIR I (bsBodyMchg st bX) s)).M x = Lvm.X.rd s.M x :=
      fun x hx => (rd_decS (by simp only [rCB, regs] at hx ⊢; omega) _).trans (hH x hx)
    obtain ⟨a, b, c, d, e⟩ := bsLoopMchg hbX hbX2 I hst hn m _ _ _ hM' h1.decS
      ((rd_decS (by decide) _).trans hH') ((rd_decS (by decide) _).trans hS')
      ((rd_decS (by decide) _).trans hMk') ((rd_decS (by decide) _).trans hV')
      (bsStep_le hb) (fun a ha => by rw [hHeap _ (by simp only [regs] at hbX ⊢; omega), hX a ha])
    simp only [iterL, bsRun]
    exact ⟨a, b, c, d, fun x hx => (e x hx).trans (hHeap x hx)⟩

private theorem foundMchgIR_sem {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) {st : ℕ} (hst : st ≤ 2)
    {n lo len : ℕ} {hdr sep : Word} {T : List Word}
    (hR : SRegs s.M n lo len T) (hHdr : Lvm.X.rd s.M rHdr = hdr) (hSep : Lvm.X.rd s.M crSep = sep)
    (hlo : lo ≤ n) (hn : n < 2 ^ 62) :
    Lvm.X.rd (semXIR I (foundMchgIR st bX) s).M rFd =
      bW (decide (lo < n) && decide (keyPrefixT I (Lvm.X.rd s.M (bX + lo)) = toWord st :: hdr :: T) &&
          decide (Lvm.X.rd s.M (bX + lo) < sep)) ∧
    Lvm.X.rd (semXIR I (foundMchgIR st bX) s).M rLo = toWord lo ∧
    Lvm.X.rd (semXIR I (foundMchgIR st bX) s).M rX = Lvm.X.rd s.M (bX + lo) := by
  have hs := hM.1; simp only [regs] at hs
  set x := Lvm.X.rd s.M (bX + lo)
  -- Step 1: load `rX := M[bX + lo]`
  let p1 : XIR := .seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)
  let p3 : XIR := .seq (.input rQL rX) (.seq (.blk [.op .sub rAd rPa cOne]) (.input rHa rAd))
  let p4 : XIR := .blk [.op .ltu rFd rLo rN,
      .const rKc (toWord (targetLenMchg st)), .op .eq rH rQL rKc, .op .and rFd rFd rH,
      .op .eq rH rHa rHdr, .op .and rFd rFd rH,
      .op .ltu rH rX crSep, .op .and rFd rFd rH]
  let pW2 : XIR := .seq (.blk [.const rKc 2, .op .add rAd rPa rKc]) (.input rKa rAd)
  let pEq2 : XIR := .blk [.op .eq rH rKa rQ2, .op .and rFd rFd rH]
  let pW3 : XIR := .seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.input rKa rAd)
  let pEnd : XIR := .blk [.op .eq rH rKa rQ3, .op .and rFd rFd rH]
  have hDecF : semXIR I (foundMchgIR st bX) s =
      semXIR I pEnd (semXIR I (.blk (mchgMaskPs rKa rHa)) (semXIR I pW3
        (semXIR I pEq2 (semXIR I (.blk (mchgMask2Ps rKa rHa)) (semXIR I pW2
          (semXIR I (eqTWord 1 rQ1) (semXIR I (eqTWord 0 rQ0)
            (semXIR I p4 (semXIR I p3 (semXIR I (aposIR rPa rX) (semXIR I p1 s))))))))))) := by
    unfold foundMchgIR; simp only [p1, p3, p4, pW2, pEq2, pW3, pEnd, semXIR_seq]
  rw [hDecF]
  have hwf1 : WF p1 := by simp +decide [p1, WF, Prim.dst, rKc, rAd, rX]
  have hx1 : Lvm.X.rd (semXIR I p1 s).M rX = x := by
    simp only [p1, semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rX]; omega)]
    simp (disch := first | decide | (simp only [size_set, rKc, rAd]; omega)) only [rd_set_self, rd_set_ne]
    rw [hR.lo, show XOp.add.eval (toWord lo) (BitVec.ofNat 64 bX) = toWord (lo + bX) from add_toWord _ _,
      toNat_toWord (by omega), rd_set_ne (by simp only [rAd, regs] at hbX ⊢; omega),
      rd_set_ne (by simp only [rKc, regs] at hbX ⊢; omega), Nat.add_comm lo bX]
  have hfr1 : ∀ q ∈ [rHdr, crSep] ++ srL, Lvm.X.rd (semXIR I p1 s).M q = Lvm.X.rd s.M q := fun q hq =>
    frame I p1 s hwf1 hM q ((by decide : ∀ r ∈ [rHdr, crSep] ++ srL, r < regs) q hq) (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [p1, Writes, Prim.dst, rKc, rAd, rX, rHdr, crSep, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  have hM1 := inv_sem I hwf1 hM
  generalize semXIR I p1 s = s1 at hx1 hfr1 hM1 ⊢
  -- Step 2: `aposIR rPa rX`, `.input rQL rX`, `rHa := I[rPa - 1]`
  have hM2 := inv_sem I wf_aposIR' hM1
  have ha2 : Lvm.X.rd (semXIR I (aposIR rPa rX) s1).M rPa = aposW I x := by rw [aposIR_sem I s1 hM1 (.inl ⟨rfl, rfl⟩), hx1]
  have hfr2 : ∀ q ∈ [rX, rHdr, crSep] ++ srL, Lvm.X.rd (semXIR I (aposIR rPa rX) s1).M q = Lvm.X.rd s1.M q := fun q hq =>
    frame I _ s1 wf_aposIR' hM1 q ((by decide : ∀ r ∈ [rX, rHdr, crSep] ++ srL, r < regs) q hq) (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [aposIR, ceil8Ps, Writes, Prim.dst, rQL, rKc, rT2, rPa, rX, rHdr, crSep, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  generalize semXIR I (aposIR rPa rX) s1 = s2 at hM2 ha2 hfr2 ⊢
  have hwf3 : WF p3 := by simp +decide [p3, WF, Prim.dst, rQL, rAd, rHa]
  have hM3 := inv_sem I hwf3 hM2
  have hQL3 : Lvm.X.rd (semXIR I p3 s2).M rQL = I.getD x.toNat 0 := by
    have hs2 := hM2.1; simp only [regs] at hs2
    simp only [p3, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hfr2 rX (by simp), hx1]
  have hHa3 : Lvm.X.rd (semXIR I p3 s2).M rHa = I.getD (aposW I x - 1).toNat 0 := by
    have hs2 := hM2.1; have hc2 : Lvm.X.rd s2.M cOne = 1 := hM2.2 0 (by decide); simp only [regs] at hs2
    simp only [p3, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [ha2, hc2, XOp.eval]
  have hfr3 : ∀ q ∈ [rPa, rX, rHdr, crSep] ++ srL, Lvm.X.rd (semXIR I p3 s2).M q = Lvm.X.rd s2.M q := fun q hq =>
    frame I p3 s2 hwf3 hM2 q ((by decide : ∀ r ∈ [rPa, rX, rHdr, crSep] ++ srL, r < regs) q hq) (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [p3, Writes, Prim.dst, rQL, rAd, rHa, rPa, rX, rHdr, crSep, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  generalize semXIR I p3 s2 = s3 at hM3 hQL3 hHa3 hfr3 ⊢
  -- Step 3: initial flag block (`lo < n ∧ rQL = targetLen ∧ rHa = rHdr ∧ rX < crSep`)
  have hwf4 : WF p4 := by simp +decide [p4, WF, Prim.dst, rFd, rKc, rH]
  have hM4 := inv_sem I hwf4 hM3
  have hLo3 : Lvm.X.rd s3.M rLo = toWord lo := by rw [hfr3 rLo (by decide), hfr2 rLo (by decide), hfr1 rLo (by decide), hR.lo]
  have hN3 : Lvm.X.rd s3.M rN = toWord n := by rw [hfr3 rN (by decide), hfr2 rN (by decide), hfr1 rN (by decide), hR.n]
  have hX3 : Lvm.X.rd s3.M rX = x := by rw [hfr3 rX (by decide), hfr2 rX (by decide), hx1]
  have hHdr3 : Lvm.X.rd s3.M rHdr = hdr := by rw [hfr3 rHdr (by decide), hfr2 rHdr (by decide), hfr1 rHdr (by decide), hHdr]
  have hSep3 : Lvm.X.rd s3.M crSep = sep := by rw [hfr3 crSep (by decide), hfr2 crSep (by decide), hfr1 crSep (by decide), hSep]
  have hFd4 : Lvm.X.rd (semXIR I p4 s3).M rFd = bW (decide (lo < n) &&
      decide (I.getD x.toNat 0 = toWord (targetLenMchg st)) &&
      decide (I.getD (aposW I x - 1).toNat 0 = hdr) && decide (x < sep)) := by
    have hs3 := hM3.1; simp only [regs] at hs3
    simp only [p4, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
    simp only [hLo3, hN3, hQL3, hHa3, hHdr3, hX3, hSep3,
      ltW_toWord (a := lo) (b := n) (by omega) (by omega), ltu_bW, eq_bW, bW_and]
  have hfr4 : ∀ q ∈ [rPa, rX, rHa] ++ srL, Lvm.X.rd (semXIR I p4 s3).M q = Lvm.X.rd s3.M q := fun q hq =>
    frame I p4 s3 hwf4 hM3 q ((by decide : ∀ r ∈ [rPa, rX, rHa] ++ srL, r < regs) q hq) (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [p4, Writes, Prim.dst, rFd, rKc, rH, rPa, rX, rHa, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  generalize semXIR I p4 s3 = s4 at hM4 hFd4 hfr4 ⊢
  -- Step 4: `eqTWord 0, 1, 2` and masked word 3
  have step : ∀ (s' : St), Inv s'.M → (∀ q ∈ [rPa, rX, rHa] ++ srL, Lvm.X.rd s'.M q = Lvm.X.rd s3.M q) →
      ∀ (w r : ℕ) (p : Bool), w < 4 → (r = rQ0 ∨ r = rQ1 ∨ r = rQ2 ∨ r = rQ3) → Lvm.X.rd s'.M rFd = bW p →
      Lvm.X.rd (semXIR I (eqTWord w r) s').M rFd = bW (p && decide ((ansW I x).getD w 0 = Lvm.X.rd s3.M r)) ∧
      Inv (semXIR I (eqTWord w r) s').M ∧
      (∀ q ∈ [rPa, rX, rHa] ++ srL, Lvm.X.rd (semXIR I (eqTWord w r) s').M q = Lvm.X.rd s3.M q) :=
    fun s' hM' hq w r p hw hr hf => by
      have hrq : Lvm.X.rd s'.M r = Lvm.X.rd s3.M r := hq r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
      refine ⟨?_, inv_sem I (wf_eqTWord w r) hM', fun q hqm => by
        have hfw : Lvm.X.rd (semXIR I (eqTWord w r) s').M q = Lvm.X.rd s'.M q :=
          frame I _ s' (wf_eqTWord w r) hM' q ((by decide : ∀ z ∈ [rPa, rX, rHa] ++ srL, z < regs) q hqm) (by
            simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp +decide [eqTWord, Writes, Prim.dst, rKc, rAd, rKa, rH, rFd, rPa, rX, rHa, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
        rw [hfw, hq q hqm]⟩
      rw [eqTWord_sem I s' hM' hr, hf, hrq, hq rPa (by decide), hfr3 rPa (by decide), ha2, ansW_getD I x hw, eq_bW, bW_and]
  obtain ⟨f0, m0, q0⟩ := step s4 hM4 hfr4 0 rQ0 _ (by decide) (.inl rfl) hFd4
  generalize semXIR I (eqTWord 0 rQ0) s4 = s5 at f0 m0 q0 ⊢
  obtain ⟨f1, m1, q1⟩ := step s5 m0 q0 1 rQ1 _ (by decide) (.inr (.inl rfl)) f0
  generalize semXIR I (eqTWord 1 rQ1) s5 = s6 at f1 m1 q1 ⊢
  -- Masked word 2 check
  have hwfW2 : WF pW2 := by simp +decide [pW2, WF, Prim.dst, rKc, rAd, rKa]
  have hM6a := inv_sem I hwfW2 m1
  have hKa6a : Lvm.X.rd (semXIR I pW2 s6).M rKa = (ansW I x).getD 2 0 := by
    have hs6 := m1.1; simp only [regs] at hs6
    simp only [pW2, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [q1 rPa (by decide), hfr3 rPa (by decide), ha2, XOp.eval]
    exact (ansW_getD I x (by decide : 2 < 4)).symm
  have hfr6a : ∀ q ∈ [rFd, rPa, rX, rHa, rLo, rQ2, rQ3], Lvm.X.rd (semXIR I pW2 s6).M q = Lvm.X.rd s6.M q := fun q hq =>
    frame I pW2 s6 hwfW2 m1 q ((by decide : ∀ z ∈ [rFd, rPa, rX, rHa, rLo, rQ2, rQ3], z < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [pW2, Writes, Prim.dst, rKc, rAd, rKa, rFd, rPa, rX, rHa, rLo, rQ2, rQ3])
  generalize semXIR I pW2 s6 = s6a at hM6a hKa6a hfr6a ⊢
  have hwfMk2 : WF (.blk (mchgMask2Ps rKa rHa)) := wf_mchgMask2Ps rKa rHa (by decide)
  have hM6b := inv_sem I hwfMk2 hM6a
  have hKa6b : Lvm.X.rd (semXIR I (.blk (mchgMask2Ps rKa rHa)) s6a).M rKa =
      mchgMask2Word (I.getD (aposW I x - 1).toNat 0) ((ansW I x).getD 2 0) := by
    rw [mchgMask2Ps_sem I s6a hM6a (.inl rfl) (.inl rfl), hfr6a rHa (by simp), q1 rHa (by decide), hHa3, hKa6a]
  have hfr6b : ∀ q ∈ [rFd, rPa, rX, rHa, rLo, rQ2, rQ3], Lvm.X.rd (semXIR I (.blk (mchgMask2Ps rKa rHa)) s6a).M q = Lvm.X.rd s6a.M q := fun q hq =>
    frame I _ s6a hwfMk2 hM6a q ((by decide : ∀ z ∈ [rFd, rPa, rX, rHa, rLo, rQ2, rQ3], z < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact nw_mchgMask2Ps _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  generalize semXIR I (.blk (mchgMask2Ps rKa rHa)) s6a = s6b at hM6b hKa6b hfr6b ⊢
  have hwfEq2 : WF pEq2 := by simp +decide [pEq2, WF, Prim.dst, rH, rFd]
  have m2 := inv_sem I hwfEq2 hM6b
  have f2 : Lvm.X.rd (semXIR I pEq2 s6b).M rFd =
      bW (decide (lo < n) && decide (I.getD x.toNat 0 = toWord (targetLenMchg st)) &&
          decide (I.getD (aposW I x - 1).toNat 0 = hdr) && decide (x < sep) &&
          decide ((ansW I x).getD 0 0 = Lvm.X.rd s3.M rQ0) &&
          decide ((ansW I x).getD 1 0 = Lvm.X.rd s3.M rQ1) &&
          decide (mchgMask2Word (I.getD (aposW I x - 1).toNat 0) ((ansW I x).getD 2 0) = Lvm.X.rd s3.M rQ2)) := by
    have hs6b := hM6b.1; simp only [regs] at hs6b
    simp only [pEq2, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne, rQ2]); omega)) only [rd_set_self, rd_set_ne]
    simp only [hfr6b rFd (by simp), hfr6a rFd (by simp), f1, hKa6b, hfr6b rQ2 (by simp), hfr6a rQ2 (by simp), q1 rQ2 (by decide), eq_bW, bW_and]
  have q2 : ∀ q ∈ [rPa, rX, rHa, rLo, rQ3], Lvm.X.rd (semXIR I pEq2 s6b).M q = Lvm.X.rd s3.M q := fun q hq => by
    have hfrEq2 : Lvm.X.rd (semXIR I pEq2 s6b).M q = Lvm.X.rd s6b.M q :=
      frame I pEq2 s6b hwfEq2 hM6b q ((by decide : ∀ z ∈ [rPa, rX, rHa, rLo, rQ3], z < regs) q hq) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          simp +decide [pEq2, Writes, Prim.dst, rH, rFd, rPa, rX, rHa, rLo, rQ3])
    have hq' : q ∈ [rFd, rPa, rX, rHa, rLo, rQ2, rQ3] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
    have hq1 : q ∈ [rPa, rX, rHa] ++ srL := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hfrEq2, hfr6b q hq', hfr6a q hq', q1 q hq1]
  generalize semXIR I pEq2 s6b = s7 at f2 m2 q2 ⊢
  -- Masked word 3 check
  have hwfW3 : WF pW3 := by simp +decide [pW3, WF, Prim.dst, rKc, rAd, rKa]
  have hM8 := inv_sem I hwfW3 m2
  have hKa8 : Lvm.X.rd (semXIR I pW3 s7).M rKa = (ansW I x).getD 3 0 := by
    have hs7 := m2.1; simp only [regs] at hs7
    simp only [pW3, semXIR, runPrims, List.foldl, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [q2 rPa (by decide), hfr3 rPa (by decide), ha2, XOp.eval]
    exact (ansW_getD I x (by decide : 3 < 4)).symm
  have hfr8 : ∀ q ∈ [rFd, rX, rHa, rLo, rQ3], Lvm.X.rd (semXIR I pW3 s7).M q = Lvm.X.rd s7.M q := fun q hq =>
    frame I pW3 s7 hwfW3 m2 q ((by decide : ∀ z ∈ [rFd, rX, rHa, rLo, rQ3], z < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [pW3, Writes, Prim.dst, rKc, rAd, rKa, rFd, rX, rHa, rLo, rQ3])
  generalize semXIR I pW3 s7 = s8 at hM8 hKa8 hfr8 ⊢
  have hwfMk : WF (.blk (mchgMaskPs rKa rHa)) := wf_mchgMaskPs rKa rHa (by decide)
  have hM9 := inv_sem I hwfMk hM8
  have hKa9 : Lvm.X.rd (semXIR I (.blk (mchgMaskPs rKa rHa)) s8).M rKa =
      mchgMaskWord (I.getD (aposW I x - 1).toNat 0) ((ansW I x).getD 3 0) := by
    rw [mchgMaskPs_sem I s8 hM8 (.inl rfl) (.inl rfl), hfr8 rHa (by simp), q2 rHa (by decide), hHa3, hKa8]
  have hfr9 : ∀ q ∈ [rFd, rX, rLo, rQ3], Lvm.X.rd (semXIR I (.blk (mchgMaskPs rKa rHa)) s8).M q = Lvm.X.rd s8.M q := fun q hq =>
    frame I _ s8 hwfMk hM8 q ((by decide : ∀ z ∈ [rFd, rX, rLo, rQ3], z < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        exact nw_mchgMaskPs _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  generalize semXIR I (.blk (mchgMaskPs rKa rHa)) s8 = s9 at hM9 hKa9 hfr9 ⊢
  unfold pEnd
  have hs9 := hM9.1; simp only [regs] at hs9
  have hQ3 : [Lvm.X.rd s3.M rQ0, Lvm.X.rd s3.M rQ1, Lvm.X.rd s3.M rQ2, Lvm.X.rd s3.M rQ3] = T := by
    rw [hfr3 rQ0 (by decide), hfr2 rQ0 (by decide), hfr1 rQ0 (by decide),
      hfr3 rQ1 (by decide), hfr2 rQ1 (by decide), hfr1 rQ1 (by decide),
      hfr3 rQ2 (by decide), hfr2 rQ2 (by decide), hfr1 rQ2 (by decide),
      hfr3 rQ3 (by decide), hfr2 rQ3 (by decide), hfr1 rQ3 (by decide)]
    exact hR.q
  refine ⟨?_, ?_, ?_⟩
  · simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]; simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]
    simp only [hfr9 rFd (by simp), hfr8 rFd (by simp), hfr9 rQ3 (by simp), hfr8 rQ3 (by simp),
      q2 rQ3 (by decide), f2, hKa9, eq_bW, bW_and]
    congr 1
    rw [← hQ3]
    have hl := ansW_length I x
    match hA : ansW I x, hl with
    | [w0, w1, w2, w3], _ =>
      by_cases htg : I.getD x.toNat 0 = toWord (targetLenMchg st)
      · have hstW := (sortTagW_eq_iff_targetLen hst _).mpr htg
        have hsz : sortTagLen (I.getD x.toNat 0).toNat ≤ 2 := by
          have h1 := congrArg BitVec.toNat hstW
          have hlt5 := sortTagLen_lt (I.getD x.toNat 0).toNat
          rw [sortTagW, toNat_toWord (a := sortTagLen _) (by omega), toNat_toWord (a := st) (by omega)] at h1; omega
        have hHkey : mchgHdrKey I x = I.getD (aposW I x - 1).toNat 0 := by unfold mchgHdrKey; rw [ite_eq_left hsz]
        unfold keyPrefixT ansWMchg
        rw [hstW, hHkey, hA, htg]
        generalize I.getD (aposW I x - 1).toNat 0 = hv
        simp only [decide_true, Bool.and_true, List.take_succ_cons, List.take_zero, List.cons_append,
          List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, true_and]
        cases decide (lo < n) <;> cases decide (x < sep) <;>
          by_cases he0 : hv = hdr
        all_goals (
          try subst he0
          by_cases he1 : w0 = Lvm.X.rd s3.M rQ0 <;> by_cases he2 : w1 = Lvm.X.rd s3.M rQ1 <;>
          by_cases he3 : mchgMask2Word hv w2 = Lvm.X.rd s3.M rQ2 <;>
          by_cases he4 : mchgMaskWord hv w3 = Lvm.X.rd s3.M rQ3 <;>
          simp only [*, decide_true, decide_false, Bool.true_and, Bool.false_and,
            Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_false_eq_true])
      · have hneW : sortTagW (I.getD x.toNat 0) ≠ toWord st := fun h => htg ((sortTagW_eq_iff_targetLen hst _).mp h)
        unfold keyPrefixT
        simp only [htg, hneW, decide_false, Bool.and_false, Bool.false_and, List.cons.injEq, false_and]
  · simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, size_set,
      rd_set_ne (show rFd ≠ rLo by decide), rd_set_ne (show rH ≠ rLo by decide),
      hfr9 rLo (by simp), hfr8 rLo (by simp), q2 rLo (by decide), hLo3]
  · simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, size_set,
      rd_set_ne (show rFd ≠ rX by decide), rd_set_ne (show rH ≠ rX by decide),
      hfr9 rX (by simp), hfr8 rX (by simp), q2 rX (by decide), hX3]

/-- Predicate matching a log entry for MCHG `(isInt, tree, d, j, t)` (matches `canonEntry`). -/
def mchgEntryPred (isInt : Bool) (tree d j : ℕ) (t : Digest) (e : ByteArray × Digest) : Bool :=
  decide (mchgMeta e.1 = some (isInt, tree, d, j, mchgBytes tree d) ∧ trimMchg (mchgBytes tree d) e.2 = t)

theorem lookMchgDyn_spec {bX pL pLAddr : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (isInt : Bool) (tree d j jSep : ℕ)
    (htree : tree < 3) (hd : if isInt then d < mchgTreeHt tree else d = mchgTreeHt tree)
    (hj : j < 2 ^ d) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : Lvm.X.rd s.M pLAddr = toWord pL)
    (hSep : Lvm.X.rd s.M crSep = toWord (posE4 pL L jSep))
    (hHdr : Lvm.X.rd s.M rHdr = hdr5Word (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree) (mchgNodeId tree d j))
    (hXs : ∀ a < L.length, Lvm.X.rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [Lvm.X.rd s.M rQ0, Lvm.X.rd s.M rQ1, Lvm.X.rd s.M rQ2, Lvm.X.rd s.M rQ3] = packBytes t.toList) :
    let st := mchgSortTag isInt tree
    let s' := semXIR (crTape c π L) (lookMchgDyn st bX pLAddr) s
    let idx := (L.take jSep).findIdx? (mchgEntryPred isInt tree d j t)
    (∀ k, idx = some k → k < jSep ∧ ∃ b < L.length,
      Lvm.X.rd s'.M rLo = toWord b ∧ Lvm.X.rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (idx = none → Lvm.X.rd s'.M rFd = 0) ∧
    (∀ x, regs ≤ x → Lvm.X.rd s'.M x = Lvm.X.rd s.M x) ∧
    Inv s'.M ∧
    (∀ r, 117 ≤ r → r < regs → r ≠ rHa → r ≠ rMkM → Lvm.X.rd s'.M r = Lvm.X.rd s.M r) := by
  set I := crTape c π L
  set st := mchgSortTag isInt tree
  set hdr := hdr5Word (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree) (mchgNodeId tree d j)
  set sep := toWord (posE4 pL L jSep)
  set T := packBytes t.toList
  have hst : st ≤ 2 := by unfold st mchgSortTag; split_ifs <;> omega
  have hn : I.getD pL 0 = toWord L.length := by
    show (extractorInput c π L).toArray.getD pL 0 = _; rw [getD_toArray]; exact tape_getD_posL4 c π L hD.hs
  have hn2 : L.length < 2 ^ 62 := by
    have := tape_entries_end4 c π L hD.hs
    have h5 : 5 * L.length ≤ entryOff L L.length := by
      have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
    have := hD.ht; omega
  -- Run `lookPre4Dyn` (= `lookPre4`) + `bsLoopMchg` + `foundMchgIR`
  have hwf0 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn, rNB]
  have hlo0 : Lo (lookPre4 pL) := by simp +decide [lookPre4, readAt, Lo, Prim.dst, regs, rN, rA, rLo, rLn, rNB]
  have hR0 : SRegs (semXIR I (lookPre4 pL) s).M L.length 0 L.length T ∧
      Lvm.X.rd (semXIR I (lookPre4 pL) s).M rNB = 64 ∧
      Lvm.X.rd (semXIR I (lookPre4 pL) s).M rHdr = hdr ∧
      Lvm.X.rd (semXIR I (lookPre4 pL) s).M crSep = sep := by
    have hN := rd_readAt I s hM (d := rN) (pos := pL) (by decide) (by omega)
    have hwfr : WF (readAt rN pL) := by simp +decide [readAt, WF, Prim.dst, rN, rA]
    have hM' := inv_sem I hwfr hM
    have hfr' : ∀ r ∈ [rHdr, crSep, rQ0, rQ1, rQ2, rQ3], Lvm.X.rd (semXIR I (readAt rN pL) s).M r = Lvm.X.rd s.M r := fun r hr =>
      frame I _ s hwfr hM r ((by decide : ∀ z ∈ [rHdr, crSep, rQ0, rQ1, rQ2, rQ3], z < regs) r hr) (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp +decide [readAt, Writes, Prim.dst, rN, rA, rHdr, crSep, rQ0, rQ1, rQ2, rQ3])
    rw [hn] at hN; rw [lookPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) s = s' at hN hM' hfr'
    have hs' := hM'.1; simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn, rNB, rHdr, crSep]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · rw [hN, or_self_eval]
    · exact hN
    · rw [hfr' rQ0 (by simp), hfr' rQ1 (by simp), hfr' rQ2 (by simp), hfr' rQ3 (by simp)]; exact hT
    · rw [hfr' rHdr (by simp), hHdr]
    · rw [hfr' crSep (by simp), hSep]
  have hM0 := inv_sem I hwf0 hM
  have hH0 := hframe I (lookPre4 pL) s hlo0
  have heq : semXIR I (lookMchgDyn st bX pLAddr) s =
      semXIR I (foundMchgIR st bX)
        (semXIR I (.loopK rCB rNB 64 (bsBodyMchg st bX))
          (semXIR I (.blk (mchgMaskRegPs rHdr)) (semXIR I (lookPre4 pL) s))) := by
    unfold lookMchgDyn; simp only [semXIR_seq, lookPre4Dyn_eq I s hM hpR hp64 hPL]
  generalize semXIR I (lookPre4 pL) s = s0a at hR0 hM0 hH0 heq
  obtain ⟨hR0a, hB0a, hHdr0a, hSep0a⟩ := hR0
  have hwfMk0 : WF (.blk (mchgMaskRegPs rHdr)) := by
    simp +decide [mchgMaskRegPs, WF, Prim.dst, rKc, rT1, rT2, rMkM, rV]
  have hloMk0 : Lo (.blk (mchgMaskRegPs rHdr)) := by
    simp +decide [mchgMaskRegPs, Lo, Prim.dst, regs, rKc, rT1, rT2, rMkM, rV]
  have hfrMk0 : ∀ q ∈ [rNB, rHdr, crSep] ++ srL,
      Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M q = Lvm.X.rd s0a.M q := fun q hq =>
    frame I _ s0a hwfMk0 hM0 q ((by decide : ∀ r ∈ [rNB, rHdr, crSep] ++ srL, r < regs) q hq) (by
      simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [mchgMaskRegPs, Writes, Prim.dst, rKc, rT1, rT2, rMkM, rV,
          rNB, rHdr, crSep, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  have hMkV0 := mchgMaskRegPs_sem I s0a hM0
  rw [hHdr0a] at hMkV0
  obtain ⟨hMk0, hV0⟩ := hMkV0
  have hM0' := inv_sem I hwfMk0 hM0
  have hH0' : ∀ x, regs ≤ x → Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M x = Lvm.X.rd s.M x :=
    fun x hx => (hframe I _ s0a hloMk0 x hx).trans (hH0 x hx)
  have hR0 : SRegs (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M L.length 0 L.length T :=
    ⟨(hfrMk0 rLo (by simp [srL])).trans hR0a.lo, (hfrMk0 rLn (by simp [srL])).trans hR0a.len,
     (hfrMk0 rN (by simp [srL])).trans hR0a.n, by
       rw [hfrMk0 rQ0 (by simp [srL]), hfrMk0 rQ1 (by simp [srL]),
           hfrMk0 rQ2 (by simp [srL]), hfrMk0 rQ3 (by simp [srL])]; exact hR0a.q⟩
  have hB0 : Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M rNB = 64 := (hfrMk0 rNB (by simp)).trans hB0a
  have hHdr0 : Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M rHdr = hdr := (hfrMk0 rHdr (by simp)).trans hHdr0a
  have hSep0 : Lvm.X.rd (semXIR I (.blk (mchgMaskRegPs rHdr)) s0a).M crSep = sep := (hfrMk0 crSep (by simp)).trans hSep0a
  generalize semXIR I (.blk (mchgMaskRegPs rHdr)) s0a = s0 at hR0 hB0 hHdr0 hSep0 hMk0 hV0 hM0' hH0' heq
  have eLoop : semXIR I (.loopK rCB rNB 64 (bsBodyMchg st bX)) s0 =
      iterL (semXIR I (bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryKB hM0' hB0]; rfl
  have hE : ∀ i, i ≠ rCB → i ≠ cTmp → Lvm.X.rd (entryK rCB rNB 64 s0.M) i = Lvm.X.rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCB rNB 64 s0.M) := inv_of_frame hM0' (size_entryK ..)
    fun i hi => hE i (by simp only [rCB]; omega) (by simp only [cTmp]; omega)
  have hRE : SRegs (entryK rCB rNB 64 s0.M) L.length 0 L.length T :=
    ⟨(hE _ (by decide) (by decide)).trans hR0.lo, (hE _ (by decide) (by decide)).trans hR0.len,
      (hE _ (by decide) (by decide)).trans hR0.n, by
        rw [hE rQ0 (by decide) (by decide), hE rQ1 (by decide) (by decide),
          hE rQ2 (by decide) (by decide), hE rQ3 (by decide) (by decide)]; exact hR0.q⟩
  have hHE : ∀ x, regs ≤ x → Lvm.X.rd (entryK rCB rNB 64 s0.M) x = Lvm.X.rd s.M x := fun x hx => by
    rw [hE x (by simp only [rCB, regs] at hx ⊢; omega) (by simp only [cTmp, regs] at hx ⊢; omega), hH0' x hx]
  obtain ⟨l1, l2, lHdr, lSep, lHeap⟩ := bsLoopMchg hbX hbX2 I hst (X := Xi) hn2 64
    ⟨entryK rCB rNB 64 s0.M, s0.o⟩ 0 L.length (by exact hME) (by exact hRE)
    ((hE _ (by decide) (by decide)).trans hHdr0) ((hE _ (by decide) (by decide)).trans hSep0)
    ((hE _ (by decide) (by decide)).trans hMk0) ((hE _ (by decide) (by decide)).trans hV0) (by omega)
    (fun a ha => by rw [hHE (bX + a) (by simp only [regs] at hbX ⊢; omega), hXs a ha])
  have hS' : semXIR I (lookMchgDyn st bX pLAddr) s =
      semXIR I (foundMchgIR st bX) (iterL (semXIR I (bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩) := by
    rw [heq, eLoop]
  generalize iterL (semXIR I (bsBodyMchg st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ = s1 at l1 l2 lHdr lSep lHeap hS'
  have hle := bsRun_le (p := ltTMchg I Xi st hdr T) (n := L.length) 64 0 L.length (by omega)
  have hbl : (bsRun (ltTMchg I Xi st hdr T) 64 (0, L.length)).1 ≤ L.length := le_trans (Nat.le_add_right _ _) hle
  obtain ⟨hf1, hf2, _⟩ := foundMchgIR_sem hbX hbX2 I s1 l1 hst l2 lHdr lSep hbl hn2
  -- Pure key correspondence: `keyPrefixT I (posE4 k) = [st, hdr, T] ↔ mchgEntryPred L[k]`
  have hMatch : ∀ {k : ℕ} (hk : k < L.length),
      keyPrefixT I (toWord (posE4 pL L k)) = toWord st :: hdr :: T ↔
      mchgEntryPred isInt tree d j t L[k] = true := fun {k} hk => by
    unfold mchgEntryPred
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have htg : sortTagW (I.getD (toWord (posE4 pL L k)).toNat 0) = toWord st := by
        simpa [keyPrefixT] using congrArg List.head? h
      have htagLen : sortTagLen L[k].1.size = st := by
        rw [tagW_entry4 c π L hD.hs hD.hq hD.ht hk] at htg
        have h1 := congrArg BitVec.toNat htg
        rwa [toNat_toWord (by have := sortTagLen_lt L[k].1.size; omega), toNat_toWord (by omega)] at h1
      have hsz_in : L[k].1.size = 69 ∨ L[k].1.size = 349 ∨ L[k].1.size = 261 :=
        (sortTagLen_le_2_iff _).mp (by omega)
      have hhdrEq : mchgHdrKey I (toWord (posE4 pL L k)) = hdr := by
        have := congrArg (fun l => l.getD 1 0) h; simpa [keyPrefixT] using this
      rw [mchgHdrKey_entry4 c π L hD.hs hD.hq hD.ht hk, ite_eq_left hsz_in] at hhdrEq
      have hmeta : mchgMeta L[k].1 = some (isInt, tree, d, j, mchgBytes tree d) :=
        mchgMeta_of_sortTag_hdr htree hd hj htagLen hhdrEq
      obtain ⟨_, _, hA⟩ := ansWMchg_entry4_mchg c π L hD.hs hD.hq hD.ht hk hmeta
      have hAEq : ansWMchg I (toWord (posE4 pL L k)) = T := by
        have := congrArg (fun l => l.drop 2) h; simpa [keyPrefixT] using this
      rw [hA] at hAEq
      exact ⟨hmeta, packBytes_digest_inj hAEq⟩
    · rintro ⟨hmeta, htrim⟩
      obtain ⟨h1, h2, h3⟩ := ansWMchg_entry4_mchg c π L hD.hs hD.hq hD.ht hk hmeta
      unfold keyPrefixT; rw [h1, h2, h3, htrim]; rfl
  -- Monotonicity & lower-bound boundary of `ltTMchg` on `SortedT4`
  have hKeySplit : ∀ a1 a2, a1 < a2 → a2 < L.length →
      lexW (keyPrefixT I (Xi a1)) (keyPrefixT I (Xi a2)) = true ∨
      (keyPrefixT I (Xi a1) = keyPrefixT I (Xi a2) ∧ Xi a1 < Xi a2) := fun a1 a2 hab hb2 => by
    have := hX.srt a1 a2 hab hb2
    rw [keyLtT, keyWT, keyWT, lexW_append (keyPrefixT I (Xi a1)) (keyPrefixT I (Xi a2)) (by simp)] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hmono : ∀ a1 a2, a1 < a2 → a2 < L.length →
      ltTMchg I Xi st hdr T a2 = true → ltTMchg I Xi st hdr T a1 = true := fun a1 a2 hab hb2 h => by
    rcases hKeySplit a1 a2 hab hb2 with h' | ⟨h', -⟩
    · exact lexW_trans _ _ _ h' h
    · simpa [ltTMchg, h'] using h
  obtain ⟨_, hlo, hhi⟩ := bsRun_spec (show L.length < 2 ^ 64 by omega) hmono
  generalize (bsRun (ltTMchg I Xi st hdr T) 64 (0, L.length)).1 = b at hbl hf1 hf2 hlo hhi
  clear hle l2 eLoop heq
  have hMemEq : Lvm.X.rd s1.M (bX + b) = Lvm.X.rd s.M (bX + b) :=
    (lHeap _ (by simp only [regs] at hbX ⊢; omega)).trans (hHE _ (by simp only [regs] at hbX ⊢; omega))
  -- Key property of `b`: if ANY `k < L.length` matches, then `b` points to the MINIMUM matching `k`!
  have hMin : ∀ k (hkl : k < L.length), mchgEntryPred isInt tree d j t L[k] = true →
      (∀ k' (hk' : k' < k), mchgEntryPred isInt tree d j t (L[k']'(lt_trans hk' hkl)) = false) →
      b < L.length ∧ Xi b = toWord (posE4 pL L k) := fun k hkl hkt hfirst => by
    obtain ⟨a0, ha0, e0⟩ := hX.all k hkl
    have hP0 : keyPrefixT I (Xi a0) = toWord st :: hdr :: T := by rw [e0]; exact (hMatch hkl).mpr hkt
    have hf0 : ltTMchg I Xi st hdr T a0 = false := by simp [ltTMchg, hP0, lexW_irrefl]
    have ht0 : ∀ a < a0, ltTMchg I Xi st hdr T a = true := fun a ha => by
      rcases hKeySplit a a0 ha ha0 with h' | ⟨h', hlt⟩
      · simpa [ltTMchg, hP0] using h'
      · exfalso
        obtain ⟨k', hk', e'⟩ := hX.cov a (by omega)
        have hkt' := (hMatch hk').mp (by rw [← e', h', hP0])
        rw [e', e0, BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hk'),
          toNat_toWord (posE_lt4 c π L hD.hs hD.ht hkl)] at hlt
        have hkk : k' < k := by
          by_contra hge
          rcases Nat.lt_or_ge k k' with h2 | h2
          · have := entryOff_lt L h2 hk'.le; simp only [posE4] at hlt; omega
          · have : k = k' := by omega
            subst this; omega
        have := hfirst k' hkk; rw [this] at hkt'; exact absurd hkt' (by decide)
    have hb1 : b ≤ a0 := by by_contra h; exact absurd (hlo a0 (by omega)) (by rw [hf0]; decide)
    have hb2 : a0 ≤ b := by by_contra h; exact absurd (ht0 b (by omega)) (by rw [hhi b le_rfl (by omega)]; decide)
    have hba : b = a0 := by omega
    subst hba; exact ⟨ha0, e0⟩
  refine ⟨fun k hk => ?_, fun hno => ?_,
    fun x hx => hframeK I (lookMchgDyn st bX pLAddr) s (loK_lookMchgDyn st bX pLAddr) x hx,
    inv_sem I (wf_lookMchgDyn st bX pLAddr) hM,
    fun r hr1 hr2 hne1 hne2 =>
      frame I (lookMchgDyn st bX pLAddr) s (wf_lookMchgDyn st bX pLAddr) hM r hr2 (nw_lookMchgDyn st bX pLAddr hr1 hne1 hne2)⟩
  · obtain ⟨hktk, hpred, hfirst⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    have hkj : k < jSep := by simp only [List.length_take] at hktk; omega
    have hkl : k < L.length := lt_trans hkj hjSep
    rw [List.getElem_take] at hpred
    have hfirst' : ∀ k' (hk' : k' < k), mchgEntryPred isInt tree d j t (L[k']'(lt_trans hk' hkl)) = false := fun k' hk' => by
      have := hfirst k' hk'; simpa [List.getElem_take] using this
    obtain ⟨hblt, hXb⟩ := hMin k hkl hpred hfirst'
    have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
    have hltSep : Xi b < sep := by
      rw [hXb, BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hkl),
        toNat_toWord (posE_lt4 c π L hD.hs hD.ht hjSep)]
      have := entryOff_lt L hkj hjSep.le
      simp only [posE4]; omega
    refine ⟨hkj, b, hblt, ?_, ?_, hXb⟩
    · rw [hS', hf2]
    · rw [hS', hf1, hXeq, hXb, (hMatch hkl).mpr hpred, ← hXb]
      simp [hblt, hltSep, bW]
  · rw [hS', hf1]
    by_cases hblt : b < L.length
    · have hXeq : Lvm.X.rd s1.M (bX + b) = Xi b := by rw [hMemEq, hXs b hblt]
      obtain ⟨k, hk, ek⟩ := hX.cov b hblt
      rw [hXeq]
      by_cases hP : keyPrefixT I (Xi b) = toWord st :: hdr :: T
      · have hpred := (hMatch hk).mp (by rwa [← ek])
        have hkge : jSep ≤ k := by
          by_contra hlt
          have hmem : L[k] ∈ L.take jSep := by
            rw [List.mem_iff_getElem]
            exact ⟨k, by simp only [List.length_take]; omega, by simp [List.getElem_take]⟩
          have := List.findIdx?_eq_none_iff.mp hno L[k] hmem
          rw [hpred] at this; exact absurd this (by decide)
        have hnotlt : ¬ (Xi b < sep) := by
          rw [ek, BitVec.lt_def, toNat_toWord (posE_lt4 c π L hD.hs hD.ht hk),
            toNat_toWord (posE_lt4 c π L hD.hs hD.ht hjSep)]
          have hleOff : entryOff L jSep ≤ entryOff L k := by
            rcases Nat.eq_or_lt_of_le hkge with rfl | hlt
            · exact le_rfl
            · exact (entryOff_lt L hlt hk.le).le
          simp only [posE4]; omega
        simp [hblt, hP, hnotlt, bW]
      · simp [hblt, hP, bW]
    · simp [hblt, bW]

end Lvm.Bip
