-- MCHG-Merkle height-graded byte-aligned truncation (`28/26/25/24 B` with 5-byte odd-length domain headers
-- `hdr5`, leaving legacy P17 228-bit `TruncatedDigest`/`TruncatedMerkleBad` untouched):
-- * `trimMchg` & `card_trimMchg_fiber` (`32/28/26/25/24 B`, clearing low `32 - bw` bytes of word 3)
-- * `hdr5Internal` / `hdr5Leaf` / `pathQueryMchg` (`69 B`) / `leafQueryMchg` (`349/261 B`) / `mchgMeta`
-- * Top-band `28 B` quadratic potential `PTop` (`≤ 1025 · 2^-139`) & P17 tag-0 `BadP17`
-- * Exact zero-drift supermartingale `g_C` (`BadMchg`, `≤ 31 · n · 2^-145`)
-- * Base-`33/32` exponential Chernoff bound (`BadPow`, `BadLoad0`, `BadLoad1`, `BadOff ≤ n · 2^-139`)
-- * Exact tree combinatorics: `reachEntries`, `reachDigestsAt` (`≤ mchgRMax`), `NonCanon` (`≤ deltaA`),
--   and `|reachEntries H| ≤ 2^H + deltaA`.
import LvmLog
import PackedBundle0043
import PackedBundle0171Part1


import RecursionFast.Library.Prob

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm.Bip

open RecursionFast Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open LeanVM.Parameters (E E2 K e2OfE eSplit card_E2)
open Lvm6 (powOKT powOK6T powOK6T_iff card_powOKT_prod)
open scoped NNReal

attribute [local irreducible] Finset.univ

/-! ## 1. Byte-aligned digest truncation `trimMchg` (`32 / 28 / 26 / 25 / 24 / 23 B`) -/

/-- Bytes preserved by `bw`-byte MCHG truncation (`23 ≤ bw ≤ 32`):
for `24 ≤ bw ≤ 32`, bytes `0..23` and `24 + (32 - bw)..31` (clearing the low `32 - bw` bytes of word 3);
for `bw = 23`, bytes `0..22` (clearing byte 23 = high byte of word 2 and all of word 3). -/
def keptMchg (bw : ℕ) (i : Fin 32) : Prop :=
  if bw = 23 then i.val < 23
  else i.val < 24 ∨ 24 + (32 - bw) ≤ i.val

instance (bw : ℕ) (i : Fin 32) : Decidable (keptMchg bw i) := by
  unfold keptMchg; infer_instance

/-- Bit width (`225..247` for `bw < 23`, `8 * bw` for `23 ≤ bw ≤ 32`). -/
def mchgBitWidth (bw : ℕ) : ℕ := if bw < 23 then 225 + bw else 8 * bw

/-- Number of dropped low bits (`256 - mchgBitWidth bw`). -/
def mchgDropBits (bw : ℕ) : ℕ := 256 - mchgBitWidth bw

/-- Inverse of `mchgDropBits` on Step-16 1-bit drop counts `z ∈ {0, 8, 9..31}`. -/
def mchgBwOfDrop (z : ℕ) : ℕ :=
  if z = 0 then 32
  else if z = 8 then 31
  else if 9 ≤ z ∧ z ≤ 31 then 31 - z
  else 32

/-- Single-byte projection for `trimMchg bw`:
    for `bw < 23` (`z = 31 - bw ∈ {9..31}` dropped low bits of word 3), preserves bytes `0..23`,
    clears bytes `24 .. 24 + z/8 - 1`, clears low `z % 8` bits of byte `24 + z/8`, and preserves higher bytes;
    for `23 ≤ bw`, identical to byte-aligned `keptMchg bw`. -/
def trimMchgByte (bw : ℕ) (b : UInt8) (i : Fin 32) : UInt8 :=
  if bw < 23 then
    let z := 31 - bw
    if i.val < 24 then b
    else if i.val < 24 + z / 8 then 0
    else if i.val = 24 + z / 8 then ((b.toNat / 2 ^ (z % 8)) * 2 ^ (z % 8)).toUInt8
    else b
  else if keptMchg bw i then b else 0

/-- Clear the `mchgDropBits bw` dropped bits of a digest (`bw ≤ 32`). -/
def trimMchg (bw : ℕ) (d : Digest) : Digest :=
  Vector.ofFn fun i : Fin 32 => trimMchgByte bw d[i] i

/-- Trailing cleared bytes (`32 - bw` contiguous bytes starting at offset `23` for `bw = 23`, `24` otherwise). -/
def trailingBytesMchg (bw : ℕ) (hbw : 23 ≤ bw) (d : Digest) : Fin (32 - bw) → Fin 256 :=
  fun j => digestEquiv d ⟨(if bw = 23 then 23 else 24) + j.val, by have := j.isLt; split_ifs <;> omega⟩

private theorem trimMchgByte_idem (bw : ℕ) (b : UInt8) (i : Fin 32) :
    trimMchgByte bw (trimMchgByte bw b i) i = trimMchgByte bw b i := by
  unfold trimMchgByte
  by_cases hlt : bw < 23
  · simp only [hlt, ↓reduceIte]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · set r := (31 - bw) % 8
      have hb : (b.toNat / 2 ^ r) * 2 ^ r < 256 :=
        (Nat.div_mul_le_self _ _).trans_lt b.toNat_lt
      simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb,
        Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ r)]
    · rfl
  · simp only [hlt, ↓reduceIte]
    by_cases hk : keptMchg bw i <;> simp [hk]

theorem trimMchg_byte {bw : ℕ} (hbw : 23 ≤ bw) (d : Digest) (i : Fin 32) :
    digestEquiv (trimMchg bw d) i = if keptMchg bw i then digestEquiv d i else 0 := by
  have hnot : ¬ bw < 23 := by omega
  by_cases h : keptMchg bw i <;> simp [trimMchg, trimMchgByte, hnot, digestEquiv, h]

theorem trimMchg_idempotent (bw : ℕ) (d : Digest) : trimMchg bw (trimMchg bw d) = trimMchg bw d := by
  ext i hi
  simp [trimMchg, trimMchgByte_idem]

theorem trimMchg_32 (d : Digest) : trimMchg 32 d = d := by
  apply digestEquiv.injective; funext i
  have hk : keptMchg 32 i := by unfold keptMchg; simp only [show (32 : ℕ) ≠ 23 by decide, ↓reduceIte]; omega
  simp [trimMchg_byte (by decide : 23 ≤ 32), hk]

theorem restoreMchg_injective {bw : ℕ} (hbw : 23 ≤ bw) {a b : Digest}
    (front : trimMchg bw a = trimMchg bw b)
    (back : trailingBytesMchg bw hbw a = trailingBytesMchg bw hbw b) : a = b := by
  apply digestEquiv.injective; funext i
  by_cases low : keptMchg bw i
  · have hfront := congrArg (fun d => digestEquiv d i) front
    simpa only [trimMchg_byte hbw, ite_eq_left low] using hfront
  · by_cases h23 : bw = 23
    · subst h23
      have hrange : 23 ≤ i.val ∧ i.val < 32 := by
        unfold keptMchg at low; simp only [↓reduceIte] at low; exact ⟨by omega, i.isLt⟩
      let j : Fin (32 - 23) := ⟨i.val - 23, by omega⟩
      have hidx : (⟨(if (23 : ℕ) = 23 then 23 else 24) + j.val, by have := j.isLt; split_ifs <;> omega⟩ : Fin 32) = i := by
        apply Fin.ext; simp only [↓reduceIte]; change 23 + (i.val - 23) = i.val; omega
      have hbytes : digestEquiv a ⟨(if (23 : ℕ) = 23 then 23 else 24) + j.val, by have := j.isLt; split_ifs <;> omega⟩ =
          digestEquiv b ⟨(if (23 : ℕ) = 23 then 23 else 24) + j.val, by have := j.isLt; split_ifs <;> omega⟩ :=
        congrFun back j
      rwa [hidx] at hbytes
    · have hrange : 24 ≤ i.val ∧ i.val < 24 + (32 - bw) := by
        unfold keptMchg at low; simp only [h23, ↓reduceIte] at low; omega
      let j : Fin (32 - bw) := ⟨i.val - 24, by omega⟩
      have hidx : (⟨(if bw = 23 then 23 else 24) + j.val, by have := j.isLt; split_ifs <;> omega⟩ : Fin 32) = i := by
        apply Fin.ext; simp only [h23, ↓reduceIte]; change 24 + (i.val - 24) = i.val; omega
      have hbytes := congrFun back j
      simpa only [trailingBytesMchg, hidx] using hbytes

theorem card_trailingMchg (bw : ℕ) : Fintype.card (Fin (32 - bw) → Fin 256) = 2 ^ (8 * (32 - bw)) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

open Classical in
theorem card_trimMchg_fiber {bw : ℕ} (hbw : 23 ≤ bw) (target : Digest) :
    (satisfying fun a : Digest => trimMchg bw a = target).card ≤ 2 ^ (8 * (32 - bw)) :=
  (card_fiber_le (A := Digest) (B := Digest) (C := Fin (32 - bw) → Fin 256)
    (trimMchg bw) (trailingBytesMchg bw hbw) target
    (fun _ _ => restoreMchg_injective hbw)).trans (card_trailingMchg bw).le

/-- Trailing cleared bits for `bw < 23` (`q = (31 - bw)/8` full bytes + `r = (31 - bw)%8` low bits). -/
def trailingBitsMchg (bw : ℕ) (hbw : bw < 23) (d : Digest) :
    (Fin ((31 - bw) / 8) → Fin 256) × Fin (2 ^ ((31 - bw) % 8)) :=
  (fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩,
   ⟨(digestEquiv d ⟨24 + (31 - bw) / 8, by omega⟩).val % 2 ^ ((31 - bw) % 8),
    Nat.mod_lt _ (by positivity)⟩)

private theorem restoreBitsMchg_injective {bw : ℕ} (hbw : bw < 23) {a b : Digest}
    (front : trimMchg bw a = trimMchg bw b)
    (back : trailingBitsMchg bw hbw a = trailingBitsMchg bw hbw b) : a = b := by
  apply digestEquiv.injective; funext i
  have hf := congrArg (fun d : Digest => d[i.val]'i.isLt) front
  simp only [trimMchg, Vector.getElem_ofFn, trimMchgByte, hbw, ↓reduceIte] at hf
  by_cases h24 : i.val < 24
  · simp only [h24, ↓reduceIte] at hf
    exact Fin.ext (congrArg UInt8.toNat hf)
  · simp only [h24, ↓reduceIte] at hf
    by_cases hq : i.val < 24 + (31 - bw) / 8
    · let j : Fin ((31 - bw) / 8) := ⟨i.val - 24, by omega⟩
      have hj := congrFun (congrArg Prod.fst back) j
      have hidx : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
        apply Fin.ext; dsimp [j]; omega
      simpa only [trailingBitsMchg, hidx] using hj
    · simp only [hq, ↓reduceIte] at hf
      by_cases heq : i.val = 24 + (31 - bw) / 8
      · rw [ite_eq_left heq, ite_eq_left heq] at hf
        have hidx : (⟨24 + (31 - bw) / 8, by omega⟩ : Fin 32) = i := Fin.ext heq.symm
        set m := 2 ^ ((31 - bw) % 8)
        have hm : 0 < m := by positivity
        have ha_lt : (a[i].toNat / m) * m < 2 ^ 8 :=
          (Nat.div_mul_le_self _ _).trans_lt a[i].toNat_lt
        have hb_lt : (b[i].toNat / m) * m < 2 ^ 8 :=
          (Nat.div_mul_le_self _ _).trans_lt b[i].toNat_lt
        have hmul : (a[i].toNat / m) * m = (b[i].toNat / m) * m := by
          have h1 := congrArg UInt8.toNat hf
          have hm_eq : 2 ^ ((31 - bw) % 8) = m := rfl
          simpa only [Fin.eta, hm_eq, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using h1
        have hdiv : a[i].toNat / m = b[i].toNat / m :=
          Nat.eq_of_mul_eq_mul_right hm hmul
        have hmod : a[i].toNat % m = b[i].toNat % m := by
          have hm0 : (digestEquiv a ⟨24 + (31 - bw) / 8, by omega⟩).val % m =
              (digestEquiv b ⟨24 + (31 - bw) / 8, by omega⟩).val % m :=
            congrArg Fin.val (congrArg Prod.snd back)
          rw [hidx] at hm0
          exact hm0
        apply Fin.ext
        change a[i].toNat = b[i].toNat
        calc a[i].toNat
            = m * (a[i].toNat / m) + a[i].toNat % m := (Nat.div_add_mod _ _).symm
          _ = m * (b[i].toNat / m) + b[i].toNat % m := by rw [hdiv, hmod]
          _ = b[i].toNat := Nat.div_add_mod _ _
      · simp only [heq, ↓reduceIte] at hf
        exact Fin.ext (congrArg UInt8.toNat hf)

open Classical in
theorem card_trimMchg_any_fiber {bw : ℕ} (hbw : bw ≤ 32) (target : Digest) :
    (satisfying fun a : Digest => trimMchg bw a = target).card ≤ 2 ^ (mchgDropBits bw) := by
  by_cases hlt : bw < 23
  · have hcard : Fintype.card ((Fin ((31 - bw) / 8) → Fin 256) × Fin (2 ^ ((31 - bw) % 8))) =
        2 ^ (mchgDropBits bw) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_add]
      congr 1
      unfold mchgDropBits mchgBitWidth
      rw [ite_eq_left hlt]
      have := Nat.div_add_mod (31 - bw) 8
      omega
    exact (card_fiber_le (trimMchg bw) (trailingBitsMchg bw hlt) target
      (fun _ _ => restoreBitsMchg_injective hlt)).trans hcard.le
  · have hge : 23 ≤ bw := by omega
    have hdrop : mchgDropBits bw = 8 * (32 - bw) := by
      unfold mchgDropBits mchgBitWidth; rw [ite_eq_right hlt]; omega
    rw [hdrop]
    exact card_trimMchg_fiber hge target

/-- Legacy 224-bit alias (`trimMchg 28`). -/
abbrev kept224 := keptMchg 28
abbrev trimDigest224 := trimMchg 28

theorem trimDigest224_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest224 d) i = if kept224 i then digestEquiv d i else 0 :=
  trimMchg_byte (by decide : 23 ≤ 28) d i

theorem trimDigest224_idempotent (d : Digest) : trimDigest224 (trimDigest224 d) = trimDigest224 d :=
  trimMchg_idempotent 28 d

open Classical in
theorem card_trim224_fiber (target : Digest) :
    (satisfying fun a : Digest => trimDigest224 a = target).card ≤ 2 ^ 32 :=
  card_trimMchg_fiber (bw := 28) (by decide) target

/-- Word-level projection of the third 64-bit answer word for `bw`-byte MCHG truncation (`23 B` clears byte 23). -/
def wordLabelMchg2 (bw : ℕ) (w : BitVec 64) : BitVec 64 :=
  if bw = 23 then w &&& BitVec.ofNat 64 0x00FFFFFFFFFFFFFF else w

/-- Word-level projection of the fourth 64-bit answer word for `bw` MCHG truncation (`bw < 23` clears low `31 - bw` bits). -/
def wordLabelMchg (bw : ℕ) (w : BitVec 64) : BitVec 64 :=
  if bw < 23 then (w >>> (31 - bw)) <<< (31 - bw)
  else if bw ≤ 24 then 0
  else (w >>> (8 * (32 - bw))) <<< (8 * (32 - bw))

def wordLabel224 (w : BitVec 64) : BitVec 64 := wordLabelMchg 28 w

/-! ## 2. Five-byte odd-length domain headers `hdr5` and MCHG queries (`69 / 261 / 349 B`) -/

/-- Tree height `H` for WHIR tree `tree ∈ {0, 1, 2}` (`[25, 24, 24]` for `M_32 = 21` Step-16 `1-SP`). -/
def mchgTreeHt : ℕ → ℕ
  | 0 => 25
  | 1 => 24
  | 2 => 24
  | _ => 0

/-- Raw leaf byte length for WHIR tree `tree ∈ {0, 1, 2}` (`[256, 256, 256]`). -/
def mchgLeafBytes : ℕ → ℕ
  | 0 => 256
  | 1 => 256
  | 2 => 256
  | _ => 0

/-- Profile upper bound on log length (`2 ^ logCapBits`: `2^96` at `96`, `2^120` at `120`). -/
def logCapBound : ℕ := 2 ^ logCapBits

/-- Profile link: `Contract/Security.lean::logCap ≤ 2 ^ logCapBits`. -/
theorem logCap_le_bound : logCap ≤ logCapBound := by
  unfold logCap logCapBound logCapBits; norm_num

theorem mchgBytesOfCode_widthCode {bw : ℕ} (h : mchgWidthValid bw) :
    mchgBytesOfCode (mchgWidthCode bw) = bw := by
  unfold mchgWidthValid at h
  unfold mchgBytesOfCode mchgWidthCode
  split_ifs at h ⊢
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem mchgWidthCode_le5 {bw : ℕ} (h : mchgWidthValid bw) : mchgWidthCode bw ≤ 5 := by
  unfold mchgWidthValid at h
  unfold mchgWidthCode
  split_ifs at h ⊢
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Unique 32-bit node ID `((tree << 29) | ((1 << d) + j))` for `tree < 3`, `d ≤ 26`, `j < 2^d`. -/
def mchgNodeId (tree d j : ℕ) : ℕ := tree * 2 ^ 29 + (2 ^ d + j)

theorem mchgNodeId_lt (tree d j : ℕ) (ht : tree < 3) (hd : d ≤ 26) (hj : j < 2 ^ d) :
    mchgNodeId tree d j < 2 ^ 32 := by
  unfold mchgNodeId
  have h1 : 2 ^ d ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hd
  omega

theorem mchgNodeId_inj {t1 d1 j1 t2 d2 j2 : ℕ}
    (ht1 : t1 < 3) (hd1 : d1 ≤ 26) (hj1 : j1 < 2 ^ d1)
    (ht2 : t2 < 3) (hd2 : d2 ≤ 26) (hj2 : j2 < 2 ^ d2)
    (heq : mchgNodeId t1 d1 j1 = mchgNodeId t2 d2 j2) :
    t1 = t2 ∧ d1 = d2 ∧ j1 = j2 := by
  unfold mchgNodeId at heq
  have hp1 : 2 ^ d1 ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hd1
  have hp2 : 2 ^ d2 ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hd2
  have hrem1 : 2 ^ d1 + j1 < 2 ^ 29 := by omega
  have hrem2 : 2 ^ d2 + j2 < 2 ^ 29 := by omega
  have ht : t1 = t2 := by
    have hdiv := congrArg (· / 2 ^ 29) heq
    have hpos : 0 < 2 ^ 29 := by decide
    have hd1' : (t1 * 2 ^ 29 + (2 ^ d1 + j1)) / 2 ^ 29 = t1 := by
      rw [Nat.mul_comm t1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem1, add_zero]
    have hd2' : (t2 * 2 ^ 29 + (2 ^ d2 + j2)) / 2 ^ 29 = t2 := by
      rw [Nat.mul_comm t2, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem2, add_zero]
    rw [hd1', hd2'] at hdiv; exact hdiv
  subst ht
  have hsum : 2 ^ d1 + j1 = 2 ^ d2 + j2 := by omega
  have hd : d1 = d2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (d1 + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by omega) hlt
      rw [Nat.pow_succ] at this; omega
    · have : 2 ^ (d2 + 1) ≤ 2 ^ d1 := Nat.pow_le_pow_right (by omega) hgt
      rw [Nat.pow_succ] at this; omega
  subst hd
  exact ⟨rfl, rfl, by omega⟩

/-- Little-endian 4-byte encoding of a 32-bit natural number. -/
def u32LE (n : ℕ) : Bytes :=
  [(n % 256).toUInt8, ((n / 256) % 256).toUInt8,
   ((n / 65536) % 256).toUInt8, ((n / 16777216) % 256).toUInt8]

@[simp] theorem u32LE_length (n : ℕ) : (u32LE n).length = 4 := rfl

/-- Decode a 4-byte little-endian integer. -/
def ofU32LE (b0 b1 b2 b3 : UInt8) : ℕ :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

theorem ofU32LE_u32LE {n : ℕ} (hn : n < 2 ^ 32) :
    ofU32LE (n % 256).toUInt8 ((n / 256) % 256).toUInt8
      ((n / 65536) % 256).toUInt8 ((n / 16777216) % 256).toUInt8 = n := by
  unfold ofU32LE
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  omega

/-- Five-byte domain header `[tag] ++ u32LE nodeId`. -/
def hdr5Bytes (tag : UInt8) (nodeId : ℕ) : Bytes := tag :: u32LE nodeId

@[simp] theorem hdr5Bytes_length (tag : UInt8) (nodeId : ℕ) : (hdr5Bytes tag nodeId).length = 5 := rfl

/-- Internal-node tag byte `0xF0 + widthCode(mchgBytes tree d)`. -/
def hdr5InternalTag (tree d : ℕ) : UInt8 := (0xF0 + mchgWidthCode (mchgBytes tree d)).toUInt8

/-- Leaf tag byte `0xE0 + widthCode(mchgBytes tree (mchgTreeHt tree))`. -/
def hdr5LeafTag (tree : ℕ) : UInt8 :=
  (0xE0 + mchgWidthCode (mchgBytes tree (mchgTreeHt tree))).toUInt8

/-- Internal-node 5-byte domain suffix for `(tree, d, j)`. -/
def hdr5Internal (tree d j : ℕ) : Bytes := hdr5Bytes (hdr5InternalTag tree d) (mchgNodeId tree d j)

/-- Leaf 5-byte domain suffix for `(tree, p)`. -/
def hdr5Leaf (tree p : ℕ) : Bytes :=
  hdr5Bytes (hdr5LeafTag tree) (mchgNodeId tree (mchgTreeHt tree) p)

/-- Little-endian 64-bit word representation of a 5-byte `hdr5` suffix (top 3 bytes zero). -/
def hdr5Word (tag : UInt8) (nodeId : ℕ) : BitVec 64 :=
  BitVec.ofNat 64 (tag.toNat + 256 * (nodeId % 2 ^ 32))

/-- MCHG internal-node query (`69 B`, odd): `left_trimmed(32 B) || right_trimmed(32 B) || hdr5Internal(tree, d, j)`.
Here `(tree, d, j)` is the parent node (`0 ≤ d < H`), and `dChild` is its child at depth `d + 1` on side `b ∈ {0, 1}`. -/
def pathQueryMchg (tree d j : ℕ) (dChild sibling : Digest) (b : ℕ) : ByteArray :=
  let bw := mchgBytes tree (d + 1)
  let cur := trimMchg bw dChild
  let sib := trimMchg bw sibling
  let pair := if b = 0 then cur.toList ++ sib.toList else sib.toList ++ cur.toList
  toQ (pair ++ hdr5Internal tree d j)

/-- MCHG leaf query (`349 B` for tree 0, `261 B` for trees 1/2, all odd): `rowBytes || hdr5Leaf(tree, p)`. -/
def leafQueryMchg (tree p : ℕ) (rowBytes : Bytes) : ByteArray :=
  toQ (rowBytes ++ hdr5Leaf tree p)

@[simp] theorem pathQueryMchg_size (tree d j : ℕ) (dC s : Digest) (b : ℕ) :
    (pathQueryMchg tree d j dC s b).size = 69 := by
  unfold pathQueryMchg hdr5Internal
  by_cases hb : b = 0 <;> simp [hb]

@[simp] theorem leafQueryMchg_size (tree p : ℕ) (rowBytes : Bytes) :
    (leafQueryMchg tree p rowBytes).size = rowBytes.length + 5 := by
  unfold leafQueryMchg hdr5Leaf; simp

/-- Extract `bw`-byte trimmed child `b ∈ {0, 1}` from a `69 B` internal-node query. -/
def childMchg (bw : ℕ) (q : ByteArray) (b : ℕ) : Digest :=
  trimMchg bw (if b = 0 then win q 0 else win q 32)

private theorem dg_toList_append_mchg (d : Digest) (r : Bytes) : dg (d.toList ++ r) = d := by
  unfold dg; ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]; simp [hi]

private theorem dg_drop_32_append_mchg (a b : Digest) (r : Bytes) :
    dg ((a.toList ++ b.toList ++ r).drop 32) = b := by
  rw [List.append_assoc, List.drop_left' (by simp)]
  exact dg_toList_append_mchg b r

theorem childMchg_pathQueryMchg (tree d j : ℕ) (dC s : Digest) (b : ℕ) :
    childMchg (mchgBytes tree (d + 1)) (pathQueryMchg tree d j dC s b) b =
      trimMchg (mchgBytes tree (d + 1)) dC := by
  unfold childMchg pathQueryMchg win
  by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte, Lvm.FS.qb_toQ, List.drop_zero]
  · rw [List.append_assoc, dg_toList_append_mchg, trimMchg_idempotent]
  · rw [dg_drop_32_append_mchg, trimMchg_idempotent]

/-- Allowed MCHG odd leaf query lengths (`payload + 5 B hdr5`):
  * `245 B` (`240 B` = `15 E2` via `L1Recover`, `1SP-M19/M20-[7,4]` L1),
  * `261 B` (`256 B` = `16 E2` / `32 u64`, `3L` & `1SP-M19/M20-[7,4]` full L1),
  * `349 B` (`344 B` legacy `3L` L0),
  * `373 B` (`368 B` = `46 u64` = `92 u32`, `3`-perm `32 B`-salted `1SP-M19/M20` `Mask92` L0),
  * `501 B` (`496 B` = `31 E2` via `L1Recover`, `4`-perm `32 B`-salted `1SP-M21-[8,5]` L1),
  * `509 B` (`504 B` = `63 u64` = `126 u32`, `4`-perm `32 B`-salted `1SP-M20-[7,4]` `Mask126` L0),
  * `645 B` (`640 B` = `80 u64` = `160 u32`, `5`-perm `32 B`-salted `1SP-M21-[8,5]` `Mask160` L0). -/
def isMchgLeafLen (n : ℕ) : Prop :=
  n = 245 ∨ n = 261 ∨ n = 349 ∨ n = 373 ∨ n = 501 ∨ n = 509 ∨ n = 645

/-- Query bucket by byte length:
  * `0`: legacy P17 & Pure-Leaf_16 228-bit Merkle (`64` internal node, `256`/`512`/`1024` leaves),
  * `1`: Shape-B & 2L MCHG-Merkle (`69` internal node, `245`/`261`/`349`/`373`/`501`/`509`/`645` leaves — all odd),
  * `3`: Fiat-Shamir and all other queries (full 256-bit answer, zero truncation loss). -/
def qTagLen (n : ℕ) : Fin 4 :=
  if n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024 then 0
  else if n = 69 ∨ n = 245 ∨ n = 261 ∨ n = 349 ∨ n = 373 ∨ n = 501 ∨ n = 509 ∨ n = 645 then 1
  else 3

def qTag (q : ByteArray) : Fin 4 := qTagLen q.size

theorem qTagLen_64 : qTagLen 64 = 0 := rfl
theorem qTagLen_256 : qTagLen 256 = 0 := rfl
theorem qTagLen_512 : qTagLen 512 = 0 := rfl
theorem qTagLen_1024 : qTagLen 1024 = 0 := rfl
theorem qTagLen_69 : qTagLen 69 = 1 := rfl
theorem qTagLen_245 : qTagLen 245 = 1 := rfl
theorem qTagLen_261 : qTagLen 261 = 1 := rfl
theorem qTagLen_349 : qTagLen 349 = 1 := rfl
theorem qTagLen_373 : qTagLen 373 = 1 := rfl
theorem qTagLen_501 : qTagLen 501 = 1 := rfl
theorem qTagLen_509 : qTagLen 509 = 1 := rfl
theorem qTagLen_645 : qTagLen 645 = 1 := rfl

/-- Extract the last 5 bytes of an MCHG query as `(tag, nodeId)`. -/
def mchgHdr5Parts (q : ByteArray) : Option (UInt8 × ℕ) :=
  if h : 5 ≤ q.size then
    have hq : 5 ≤ q.data.size := h
    let o := q.data.size - 5
    some (q.data[o]'(by omega),
      ofU32LE (q.data[o + 1]'(by omega)) (q.data[o + 2]'(by omega))
        (q.data[o + 3]'(by omega)) (q.data[o + 4]'(by omega)))
  else none

/-- Little-endian 64-bit word of the trailing `hdr5` bytes of `q` (`0` if `q.size < 5`). -/
def mchgHdr5OfQuery (q : ByteArray) : BitVec 64 :=
  match mchgHdr5Parts q with
  | some (tag, nid) => hdr5Word tag nid
  | none => 0

/-- Digest byte width signaled by the trailing `hdr5` tag byte of `q` (`32` if not a valid MCHG tag). -/
def mchgWidthOfQuery (q : ByteArray) : ℕ :=
  match mchgHdr5Parts q with
  | some (tag, _) =>
    if 0xF0 ≤ tag.toNat ∧ tag.toNat ≤ 0xF5 then mchgBytesOfCode (tag.toNat - 0xF0)
    else if 0xE0 ≤ tag.toNat ∧ tag.toNat ≤ 0xE5 then mchgBytesOfCode (tag.toNat - 0xE0)
    else if 0x80 ≤ tag.toNat ∧ tag.toNat < 0xC0 then mchgBwOfDrop (tag.toNat % 32)
    else 32
  | none => 32

/-- Decode `(isInternal, tree, d, j, bw)` from an MCHG query, validating shape, bounds, and schedule width. -/
def mchgMeta (q : ByteArray) : Option (Bool × ℕ × ℕ × ℕ × ℕ) :=
  if q.size = 69 ∨ q.size = 245 ∨ q.size = 261 ∨ q.size = 349 ∨
      q.size = 373 ∨ q.size = 501 ∨ q.size = 509 ∨ q.size = 645 then
    match mchgHdr5Parts q with
    | none => none
    | some (tag, nid) =>
      let tree := nid / 2 ^ 29
      let rem := nid % 2 ^ 29
      if tree < 3 ∧ 1 ≤ rem then
        let d := Nat.log 2 rem
        let j := rem - 2 ^ d
        let H := mchgTreeHt tree
        if d ≤ H ∧ j < 2 ^ d then
          let bw := mchgBytes tree d
          if q.size = 69 then
            if d < H ∧ tag = hdr5InternalTag tree d then some (true, tree, d, j, bw) else none
          else
            if d = H ∧ q.size = mchgLeafBytes tree + 5 ∧ tag = hdr5LeafTag tree then
              some (false, tree, d, j, bw)
            else none
        else none
      else none
  else none

theorem mchgBytes_valid : ∀ tree d, tree < 3 → d ≤ mchgTreeHt tree →
    mchgWidthValid (mchgBytes tree d) := by
  have hcheck : (List.range 3).all (fun tree =>
      (List.range (mchgTreeHt tree + 1)).all (fun d =>
        mchgWidthValidB (mchgBytes tree d))) = true := by decide +kernel
  intro tree d ht hd
  have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (by omega))
  unfold mchgWidthValidB at h2
  unfold mchgWidthValid
  split_ifs at h2 ⊢ <;> (simp only [Bool.or_eq_true, beq_iff_eq] at h2; tauto)

theorem mchgBytes_range {tree d : ℕ} (ht : tree < 3) (hd : d ≤ mchgTreeHt tree) :
    23 ≤ mchgBytes tree d ∧ mchgBytes tree d ≤ 32 := by
  have h := mchgBytes_valid tree d ht hd
  unfold mchgWidthValid at h
  split_ifs at h
  · rcases h with h | h | h | h | h | h <;> omega
  · rcases h with h | h | h | h <;> omega

theorem mchgBytes_parent_ge28 : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ mchgTreeHt tree →
    mchgBytes tree d = mchgTopBytes → mchgTopBytes ≤ mchgBytes tree (d - 1) := by
  have hcheck : (List.range 3).all (fun tree =>
      (List.range (mchgTreeHt tree)).all (fun k =>
        let d := k + 1
        !(mchgBytes tree d == mchgTopBytes) || decide (mchgTopBytes ≤ mchgBytes tree (d - 1)))) = true := by decide +kernel
  intro tree d ht hd1 hd2 htop
  have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
  have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
  have hd : d - 1 + 1 = d := by omega
  rw [hd] at h2
  simp only [htop, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
  exact h2

theorem mchgTreeHt_le26 {tree : ℕ} (ht : tree < 3) : mchgTreeHt tree ≤ 26 := by
  rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem mchgHdr5Parts_toQ_append (pref : Bytes) (tag : UInt8) (nid : ℕ) (hn : nid < 2 ^ 32) :
    mchgHdr5Parts (toQ (pref ++ hdr5Bytes tag nid)) = some (tag, nid) := by
  unfold mchgHdr5Parts
  have hsz : (toQ (pref ++ hdr5Bytes tag nid)).size = pref.length + 5 := by simp
  have hdsz : (toQ (pref ++ hdr5Bytes tag nid)).data.size = pref.length + 5 := hsz
  rw [dite_eq_left (by omega)]
  have hget : ∀ k (hk : k < 5),
      (toQ (pref ++ hdr5Bytes tag nid)).data[pref.length + k]'(by omega) =
        (hdr5Bytes tag nid)[k]'(by simp [hdr5Bytes]; omega) := by
    intro k hk
    change (pref ++ hdr5Bytes tag nid)[pref.length + k]'(by simp; omega) = _
    rw [List.getElem_append_right (by omega)]
    simp
  have ho : (toQ (pref ++ hdr5Bytes tag nid)).data.size - 5 = pref.length := by omega
  dsimp only
  simp only [ho]
  have g0 := hget 0 (by omega)
  have g1 := hget 1 (by omega)
  have g2 := hget 2 (by omega)
  have g3 := hget 3 (by omega)
  have g4 := hget 4 (by omega)
  simp only [Nat.add_zero] at g0
  rw [g0, g1, g2, g3, g4]
  simp only [hdr5Bytes, u32LE, List.getElem_cons_zero, List.getElem_cons_succ, ofU32LE_u32LE hn]

private theorem log2_pow_add {d j : ℕ} (hj : j < 2 ^ d) : Nat.log 2 (2 ^ d + j) = d := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr (by rw [Nat.pow_succ]; omega))
  · exact (Nat.le_log_iff_pow_le (by omega) (by positivity)).mpr (by omega)

theorem mchgMeta_pathQueryMchg {tree d j : ℕ} (ht : tree < 3) (hd : d < mchgTreeHt tree)
    (hj : j < 2 ^ d) (dC s : Digest) (b : ℕ) :
    mchgMeta (pathQueryMchg tree d j dC s b) = some (true, tree, d, j, mchgBytes tree d) := by
  have hd26 : d ≤ 26 := le_trans (Nat.le_of_lt hd) (mchgTreeHt_le26 ht)
  have hn : mchgNodeId tree d j < 2 ^ 32 := mchgNodeId_lt tree d j ht hd26 hj
  have hp : mchgHdr5Parts (pathQueryMchg tree d j dC s b) =
      some (hdr5InternalTag tree d, mchgNodeId tree d j) := by
    unfold pathQueryMchg hdr5Internal
    exact mchgHdr5Parts_toQ_append _ _ _ hn
  have hsz : (pathQueryMchg tree d j dC s b).size = 69 := pathQueryMchg_size tree d j dC s b
  have hp26 : 2 ^ d ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hd26
  have hrem_lt : 2 ^ d + j < 2 ^ 29 := by omega
  have hdiv : mchgNodeId tree d j / 2 ^ 29 = tree := by unfold mchgNodeId; omega
  have hmod : mchgNodeId tree d j % 2 ^ 29 = 2 ^ d + j := by unfold mchgNodeId; omega
  have hlog : Nat.log 2 (2 ^ d + j) = d := log2_pow_add hj
  have hpos : 1 ≤ 2 ^ d + j := by have := Nat.two_pow_pos d; omega
  unfold mchgMeta
  simp only [hsz, true_or, ↓reduceIte, hp, hdiv, hmod, ht, hpos, and_self, hlog,
    Nat.add_sub_cancel_left, hd.le, hj, hd]

theorem mchgMeta_leafQueryMchg {tree p : ℕ} (ht : tree < 3) (hp : p < 2 ^ mchgTreeHt tree)
    {rowBytes : Bytes} (hlen : rowBytes.length = mchgLeafBytes tree) :
    mchgMeta (leafQueryMchg tree p rowBytes) =
      some (false, tree, mchgTreeHt tree, p, mchgBytes tree (mchgTreeHt tree)) := by
  have hd26 : mchgTreeHt tree ≤ 26 := mchgTreeHt_le26 ht
  have hn : mchgNodeId tree (mchgTreeHt tree) p < 2 ^ 32 := mchgNodeId_lt tree _ p ht hd26 hp
  have hparts : mchgHdr5Parts (leafQueryMchg tree p rowBytes) =
      some (hdr5LeafTag tree, mchgNodeId tree (mchgTreeHt tree) p) := by
    unfold leafQueryMchg hdr5Leaf
    exact mchgHdr5Parts_toQ_append _ _ _ hn
  have hsz : (leafQueryMchg tree p rowBytes).size = mchgLeafBytes tree + 5 := by
    rw [leafQueryMchg_size, hlen]
  have hsz_in : (leafQueryMchg tree p rowBytes).size = 69 ∨
      (leafQueryMchg tree p rowBytes).size = 245 ∨ (leafQueryMchg tree p rowBytes).size = 261 ∨
      (leafQueryMchg tree p rowBytes).size = 349 ∨ (leafQueryMchg tree p rowBytes).size = 373 ∨
      (leafQueryMchg tree p rowBytes).size = 501 ∨ (leafQueryMchg tree p rowBytes).size = 509 ∨
      (leafQueryMchg tree p rowBytes).size = 645 := by
    rw [hsz]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  have hne69 : (leafQueryMchg tree p rowBytes).size ≠ 69 := by
    rw [hsz]; rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  have hp26 : 2 ^ mchgTreeHt tree ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hd26
  have hrem_lt : 2 ^ mchgTreeHt tree + p < 2 ^ 29 := by omega
  have hdiv : mchgNodeId tree (mchgTreeHt tree) p / 2 ^ 29 = tree := by unfold mchgNodeId; omega
  have hmod : mchgNodeId tree (mchgTreeHt tree) p % 2 ^ 29 = 2 ^ mchgTreeHt tree + p := by
    unfold mchgNodeId; omega
  have hlog : Nat.log 2 (2 ^ mchgTreeHt tree + p) = mchgTreeHt tree := log2_pow_add hp
  have hpos : 1 ≤ 2 ^ mchgTreeHt tree + p := by have := Nat.two_pow_pos (mchgTreeHt tree); omega
  unfold mchgMeta
  rw [ite_eq_left hsz_in, hparts]
  dsimp only
  rw [hdiv, hmod, ite_eq_left ⟨ht, hpos⟩]
  rw [hlog, Nat.add_sub_cancel_left, ite_eq_left ⟨le_rfl, hp⟩]
  rw [ite_eq_right hne69, ite_eq_left ⟨rfl, hsz, rfl⟩]

theorem mchgMeta_qTag {q : ByteArray} {m} (h : mchgMeta q = some m) : qTag q = 1 := by
  unfold mchgMeta at h
  by_cases hsz : q.size = 69 ∨ q.size = 245 ∨ q.size = 261 ∨ q.size = 349 ∨
      q.size = 373 ∨ q.size = 501 ∨ q.size = 509 ∨ q.size = 645
  · unfold qTag qTagLen
    rcases hsz with hsz | hsz | hsz | hsz | hsz | hsz | hsz | hsz <;> simp [hsz]
  · rw [ite_eq_right hsz] at h; cases h

theorem mchgMeta_bounds {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : mchgMeta q = some (isInt, tree, d, j, bw)) :
    tree < 3 ∧ d ≤ mchgTreeHt tree ∧ j < 2 ^ d ∧ bw = mchgBytes tree d ∧
      (isInt = true ↔ d < mchgTreeHt tree) ∧
      (isInt = true → q.size = 69) ∧
      (isInt = false → d = mchgTreeHt tree ∧ q.size = mchgLeafBytes tree + 5) := by
  unfold mchgMeta at h
  by_cases hsz : q.size = 69 ∨ q.size = 245 ∨ q.size = 261 ∨ q.size = 349 ∨
      q.size = 373 ∨ q.size = 501 ∨ q.size = 509 ∨ q.size = 645
  · rw [ite_eq_left hsz] at h
    cases hp : mchgHdr5Parts q with
    | none => rw [hp] at h; simp at h
    | some pr =>
      rw [hp] at h; rcases pr with ⟨tag, nid⟩; dsimp only at h
      by_cases h1 : nid / 2 ^ 29 < 3 ∧ 1 ≤ nid % 2 ^ 29
      · rw [ite_eq_left h1] at h
        by_cases h2 : Nat.log 2 (nid % 2 ^ 29) ≤ mchgTreeHt (nid / 2 ^ 29) ∧
            nid % 2 ^ 29 - 2 ^ Nat.log 2 (nid % 2 ^ 29) < 2 ^ Nat.log 2 (nid % 2 ^ 29)
        · rw [ite_eq_left h2] at h
          by_cases h69 : q.size = 69
          · rw [ite_eq_left h69] at h
            by_cases h3 : Nat.log 2 (nid % 2 ^ 29) < mchgTreeHt (nid / 2 ^ 29) ∧
                tag = hdr5InternalTag (nid / 2 ^ 29) (Nat.log 2 (nid % 2 ^ 29))
            · rw [ite_eq_left h3] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
              exact ⟨h1.1, h2.1, h2.2, rfl, by simp only [true_iff]; exact h3.1, fun _ => h69, fun hc => Bool.noConfusion hc⟩
            · rw [ite_eq_right h3] at h; cases h
          · rw [ite_eq_right h69] at h
            by_cases h4 : Nat.log 2 (nid % 2 ^ 29) = mchgTreeHt (nid / 2 ^ 29) ∧
                q.size = mchgLeafBytes (nid / 2 ^ 29) + 5 ∧ tag = hdr5LeafTag (nid / 2 ^ 29)
            · rw [ite_eq_left h4] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
              exact ⟨h1.1, h2.1, h2.2, rfl, ⟨fun hc => Bool.noConfusion hc, fun hlt => by omega⟩, fun hc => Bool.noConfusion hc, fun _ => ⟨h4.1, h4.2.1⟩⟩
            · rw [ite_eq_right h4] at h; cases h
        · rw [ite_eq_right h2] at h; cases h
      · rw [ite_eq_right h1] at h; cases h
  · rw [ite_eq_right hsz] at h; cases h

theorem mchgHdr5_of_meta {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : mchgMeta q = some (isInt, tree, d, j, bw)) :
    mchgHdr5OfQuery q = hdr5Word (if isInt then hdr5InternalTag tree d else hdr5LeafTag tree)
      (mchgNodeId tree d j) ∧
    mchgWidthOfQuery q = bw := by
  unfold mchgMeta at h
  by_cases hsz : q.size = 69 ∨ q.size = 245 ∨ q.size = 261 ∨ q.size = 349 ∨
      q.size = 373 ∨ q.size = 501 ∨ q.size = 509 ∨ q.size = 645
  · rw [ite_eq_left hsz] at h
    cases hp : mchgHdr5Parts q with
    | none => rw [hp] at h; simp at h
    | some pr =>
      rw [hp] at h; rcases pr with ⟨tag, nid⟩; dsimp only at h
      by_cases h1 : nid / 2 ^ 29 < 3 ∧ 1 ≤ nid % 2 ^ 29
      · rw [ite_eq_left h1] at h
        by_cases h2 : Nat.log 2 (nid % 2 ^ 29) ≤ mchgTreeHt (nid / 2 ^ 29) ∧
            nid % 2 ^ 29 - 2 ^ Nat.log 2 (nid % 2 ^ 29) < 2 ^ Nat.log 2 (nid % 2 ^ 29)
        · rw [ite_eq_left h2] at h
          have hpow : 2 ^ Nat.log 2 (nid % 2 ^ 29) ≤ nid % 2 ^ 29 := Nat.pow_log_le_self 2 (by omega)
          have hnid : nid = mchgNodeId (nid / 2 ^ 29) (Nat.log 2 (nid % 2 ^ 29))
              (nid % 2 ^ 29 - 2 ^ Nat.log 2 (nid % 2 ^ 29)) := by
            unfold mchgNodeId; omega
          by_cases h69 : q.size = 69
          · rw [ite_eq_left h69] at h
            by_cases h3 : Nat.log 2 (nid % 2 ^ 29) < mchgTreeHt (nid / 2 ^ 29) ∧
                tag = hdr5InternalTag (nid / 2 ^ 29) (Nat.log 2 (nid % 2 ^ 29))
            · rw [ite_eq_left h3] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
              have hwc : mchgWidthCode (mchgBytes (nid / 2 ^ 29) (Nat.log 2 (nid % 2 ^ 29))) ≤ 5 :=
                mchgWidthCode_le5 (mchgBytes_valid _ _ h1.1 h2.1)
              have htval : (hdr5InternalTag (nid / 2 ^ 29) (Nat.log 2 (nid % 2 ^ 29))).toNat =
                  0xF0 + mchgWidthCode (mchgBytes (nid / 2 ^ 29) (Nat.log 2 (nid % 2 ^ 29))) := by
                unfold hdr5InternalTag
                simp only [Nat.toUInt8, UInt8.toNat_ofNat']
                exact Nat.mod_eq_of_lt (by omega)
              constructor
              · unfold mchgHdr5OfQuery; rw [hp, h3.2, ← hnid]; rfl
              · unfold mchgWidthOfQuery; rw [hp, h3.2]; dsimp only
                rw [ite_eq_left (by omega), htval, Nat.add_sub_cancel_left]
                exact mchgBytesOfCode_widthCode (mchgBytes_valid _ _ h1.1 h2.1)
            · rw [ite_eq_right h3] at h; cases h
          · rw [ite_eq_right h69] at h
            by_cases h4 : Nat.log 2 (nid % 2 ^ 29) = mchgTreeHt (nid / 2 ^ 29) ∧
                q.size = mchgLeafBytes (nid / 2 ^ 29) + 5 ∧ tag = hdr5LeafTag (nid / 2 ^ 29)
            · rw [ite_eq_left h4] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
              have hwc : mchgWidthCode (mchgBytes (nid / 2 ^ 29) (mchgTreeHt (nid / 2 ^ 29))) ≤ 5 :=
                mchgWidthCode_le5 (mchgBytes_valid _ _ h1.1 le_rfl)
              have htval : (hdr5LeafTag (nid / 2 ^ 29)).toNat =
                  0xE0 + mchgWidthCode (mchgBytes (nid / 2 ^ 29) (mchgTreeHt (nid / 2 ^ 29))) := by
                unfold hdr5LeafTag
                simp only [Nat.toUInt8, UInt8.toNat_ofNat']
                exact Nat.mod_eq_of_lt (by omega)
              constructor
              · unfold mchgHdr5OfQuery; rw [hp, h4.2.2, ← hnid]; rfl
              · unfold mchgWidthOfQuery; rw [hp, h4.2.2]; dsimp only
                rw [ite_eq_right (by omega), ite_eq_left (by omega), htval, Nat.add_sub_cancel_left, h4.1]
                exact mchgBytesOfCode_widthCode (mchgBytes_valid _ _ h1.1 le_rfl)
            · rw [ite_eq_right h4] at h; cases h
        · rw [ite_eq_right h2] at h; cases h
      · rw [ite_eq_right h1] at h; cases h
  · rw [ite_eq_right hsz] at h; cases h

/-! ## 3. Legacy P17 tag-0 (`BadP17`) and top-band `28 B` (`BadTop28`, `PTop`) -/

/-- Digest truncation corresponding to each tag bucket (tag 0 = P17 228-bit, tag 1 = MCHG per-query width, tag 3 = full). -/
def trimForTag (t : Fin 4) (q : ByteArray) (d : Digest) : Digest :=
  match t with
  | ⟨0, _⟩ => trimDigest d
  | ⟨1, _⟩ => trimMchg (mchgWidthOfQuery q) d
  | _ => d

/-- Tagged projected label (`P17` tag-0 uses `(0, trimDigest a)`). -/
abbrev ProjLabel : Type := Fin 4 × Digest

/-- Tagged answer projection of a query-answer pair (for legacy P17 tag-0 compatibility). -/
def projectAnswerBip (q : ByteArray) (a : Digest) : ProjLabel :=
  (qTag q, trimForTag (qTag q) q a)

def logicalAnswerBip (e : ByteArray × Digest) : ProjLabel :=
  projectAnswerBip e.1 e.2

open Classical in
/-- Legacy P17 tag-0 referenced children (`64 B` internal nodes only). -/
noncomputable def refDigests0 (q : ByteArray) : Finset Digest :=
  if q.size = 64 then {trimDigest (win q 0), trimDigest (win q 32)} else ∅

theorem card_refDigests0_le (q : ByteArray) : (refDigests0 q).card ≤ 2 := by
  classical
  unfold refDigests0
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

/-- P17 tag-0 (`64/256/512 B`) projected bad event: duplicate tag-0 228-bit label or tag-0 child hit. -/
def BadP17 (L : Log) : Prop :=
  (∃ i j : ℕ, ∃ (_hij : i < j) (hj : j < L.length),
    qTag (L[i]'(by omega)).1 = 0 ∧ qTag L[j].1 = 0 ∧
      trimDigest (L[i]'(by omega)).2 = trimDigest L[j].2) ∨
  (∃ i j : ℕ, ∃ (_hij : i ≤ j) (hj : j < L.length),
    qTag L[j].1 = 0 ∧ trimDigest L[j].2 ∈ refDigests0 (L[i]'(by omega)).1)

theorem not_badP17_nil : ¬ BadP17 [] := by
  rintro (⟨_, _, _, hj, _⟩ | ⟨_, _, _, hj, _⟩) <;> simp at hj

theorem not_badP17_of_append {L suffix : Log} (h : ¬ BadP17 (L ++ suffix)) : ¬ BadP17 L := by
  rintro (⟨i, j, hij, hj, h0, h1, heq⟩ | ⟨i, j, hij, hj, h0, hhit⟩)
  · apply h; left
    refine ⟨i, j, hij, by simp; omega, ?_, ?_, ?_⟩
    · rwa [List.getElem_append_left (by omega)]
    · rwa [List.getElem_append_left hj]
    · rwa [List.getElem_append_left (by omega), List.getElem_append_left hj]
  · apply h; right
    refine ⟨i, j, hij, by simp; omega, ?_, ?_⟩
    · rwa [List.getElem_append_left hj]
    · rwa [List.getElem_append_left hj, List.getElem_append_left (by omega)]

open Classical in
/-- Exposed P17 tag-0 228-bit digests. -/
noncomputable def exposedP17 (L : Log) (q : ByteArray) : Finset Digest :=
  (((L.filter fun e => decide (qTag e.1 = 0)).map fun e => trimDigest e.2).toFinset ∪
    (L.filter fun e => decide (e.1.size = 64)).toFinset.biUnion fun e => refDigests0 e.1) ∪
    refDigests0 q

open Classical in
theorem badP17_snoc_exposed {L : Log} {q : ByteArray} {a : Digest}
    (old : ¬ BadP17 L) (new : BadP17 (L ++ [(q, a)])) :
    qTag q = 0 ∧ trimDigest a ∈ exposedP17 L q := by
  unfold exposedP17
  rcases new with ⟨i, j, hij, hj, hi0, hj0, heq⟩ | ⟨i, j, hij, hj, hj0, hhit⟩
  · have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases hlt : j < L.length
    · apply (old (Or.inl ⟨i, j, hij, hlt, ?_, ?_, ?_⟩)).elim
      · rwa [List.getElem_append_left (by omega)] at hi0
      · rwa [List.getElem_append_left hlt] at hj0
      · rwa [List.getElem_append_left (by omega), List.getElem_append_left hlt] at heq
    · have hjL : j = L.length := by omega
      subst j
      rw [List.getElem_concat_length rfl] at hj0 heq
      rw [List.getElem_append_left (by omega)] at hi0 heq
      refine ⟨hj0, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨L[i], List.mem_filter.mpr ⟨List.getElem_mem (by omega), decide_eq_true hi0⟩, heq⟩
  · have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases hlt : j < L.length
    · apply (old (Or.inr ⟨i, j, hij, hlt, ?_, ?_⟩)).elim
      · rwa [List.getElem_append_left hlt] at hj0
      · rwa [List.getElem_append_left hlt, List.getElem_append_left (by omega)] at hhit
    · have hjL : j = L.length := by omega
      subst j
      rw [List.getElem_concat_length rfl] at hj0 hhit
      refine ⟨hj0, ?_⟩
      by_cases hiL : i < L.length
      · rw [List.getElem_append_left hiL] at hhit
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        have h64 : L[i].1.size = 64 := by
          unfold refDigests0 at hhit; split_ifs at hhit with h64; exact h64; simp at hhit
        exact Finset.mem_biUnion.mpr ⟨L[i], List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨List.getElem_mem hiL, decide_eq_true h64⟩), hhit⟩
      · have hiEq : i = L.length := by omega
        subst i
        rw [List.getElem_concat_length rfl] at hhit
        exact Finset.mem_union_right _ hhit

open Classical in
theorem card_badP17_snoc {L : Log} {q : ByteArray} (old : ¬ BadP17 L) (hlen : L.length < logCap) :
    (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card ≤ if qTag q = 0 then 3 * logCap * trimFiberCap else 0 := by
  by_cases ht : qTag q = 0
  · rw [ite_eq_left ht]
    have hexp : (exposedP17 L q).card ≤ 3 * logCap := by
      unfold exposedP17
      have h1 : (((L.filter fun e => decide (qTag e.1 = 0)).map fun e => trimDigest e.2).toFinset).card ≤ L.length := by
        refine (List.toFinset_card_le _).trans ?_; rw [List.length_map]; exact List.length_filter_le _ _
      have h2 : ((L.filter fun e => decide (e.1.size = 64)).toFinset.biUnion fun e => refDigests0 e.1).card ≤
          L.length * 2 := by
        refine (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_refDigests0_le e.1).trans ?_
        exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (List.length_filter_le _ _))
      have h3 : (refDigests0 q).card ≤ 2 := card_refDigests0_le q
      have hu1 := Finset.card_union_le
        (((L.filter fun e => decide (qTag e.1 = 0)).map fun e => trimDigest e.2).toFinset)
        ((L.filter fun e => decide (e.1.size = 64)).toFinset.biUnion fun e => refDigests0 e.1)
      have hu2 := Finset.card_union_le
        ((((L.filter fun e => decide (qTag e.1 = 0)).map fun e => trimDigest e.2).toFinset) ∪
          ((L.filter fun e => decide (e.1.size = 64)).toFinset.biUnion fun e => refDigests0 e.1))
        (refDigests0 q)
      omega
    have hsub : (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])) ⊆
        satisfying fun a : Digest => trimDigest a ∈ exposedP17 L q := by
      intro a ha; rw [mem_satisfying]
      exact (badP17_snoc_exposed old ((mem_satisfying _ a).mp ha)).2
    calc (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card
        ≤ (satisfying fun a : Digest => trimDigest a ∈ exposedP17 L q).card := Finset.card_le_card hsub
      _ ≤ (exposedP17 L q).card * trimFiberCap :=
          card_filter_mem_le trimDigest (exposedP17 L q) trimFiberCap card_trim_fiber
      _ ≤ 3 * logCap * trimFiberCap := Nat.mul_le_mul_right _ hexp
  · rw [ite_eq_right ht]
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    exact ht (badP17_snoc_exposed old hbad).1

/-! ### MCHG exposed targets, top-band `28 B` (`BadTop28`, `PTop`), and truncated hits (`mchgHits`) -/

open Classical in
/-- Digests exposed at MCHG node `(tree, d, j)` (`1 ≤ d ≤ H`, width `bw = mchgBytes tree d`) by log `L`:
all earlier answers at `(tree, d, j)` plus child `j % 2` of all earlier parent queries at `(tree, d - 1, j / 2)`. -/
noncomputable def exposedMchg (L : Log) (tree d j : ℕ) : Finset Digest :=
  let bw := mchgBytes tree d
  ((L.filter fun e => match mchgMeta e.1 with
      | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
      | none => false).map fun e => trimMchg bw e.2).toFinset ∪
  ((L.filter fun e => match mchgMeta e.1 with
      | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
      | _ => false).map fun e => childMchg bw e.1 (j % 2)).toFinset

/-- Predicate: query `q` is a top-band MCHG query (`bw ≥ mchgTopBytes`, i.e., `d = 0` or `bw = mchgTopBytes`). -/
def isTopMchg (q : ByteArray) : Bool :=
  match mchgMeta q with
  | some (_, _, _, _, bw) => decide (mchgTopBytes ≤ bw)
  | none => false

/-- Count of top-band MCHG queries (`bw ∈ {32, mchgTopBytes}`) in `L`. -/
def mTop (L : Log) : ℕ := (L.filter fun e => isTopMchg e.1).length

@[simp] theorem mTop_nil : mTop [] = 0 := rfl

theorem mTop_snoc (L : Log) (q : ByteArray) (a : Digest) :
    mTop (L ++ [(q, a)]) = mTop L + if isTopMchg q = true then 1 else 0 := by
  unfold mTop; rw [List.filter_append, List.length_append]
  cases h : isTopMchg q <;> simp [h]

theorem mTop_le_length (L : Log) : mTop L ≤ L.length := List.length_filter_le _ _

/-- Step `t` of `L` is a hit at MCHG node `(tree, d)` (`1 ≤ d ≤ H`). -/
def isMchgHitAt (Lprev : Log) (tree d : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt j, mchgMeta q = some (isInt, tree, d, j, mchgBytes tree d) ∧
    trimMchg (mchgBytes tree d) a ∈ exposedMchg Lprev tree d j

/-- Top-band `mchgTopBytes` bad event: any step in `L` hits an exposed target at a top-band depth (`C = 1`). -/
def BadTop28 (L : Log) : Prop :=
  ∃ t : ℕ, ∃ (ht : t < L.length), ∃ tree d,
    1 ≤ d ∧ mchgBytes tree d = mchgTopBytes ∧ isMchgHitAt (L.take t) tree d L[t].1 L[t].2

theorem not_badTop28_nil : ¬ BadTop28 [] := by
  rintro ⟨_, ht, _⟩; simp at ht

theorem not_badTop28_of_append {L suffix : Log} (h : ¬ BadTop28 (L ++ suffix)) : ¬ BadTop28 L := by
  rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
  apply h
  refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
  rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]

theorem badTop28_snoc_iff {L : Log} {q : ByteArray} {a : Digest} :
    BadTop28 (L ++ [(q, a)]) ↔
      BadTop28 L ∨ ∃ tree d, 1 ≤ d ∧ mchgBytes tree d = mchgTopBytes ∧ isMchgHitAt L tree d q a := by
  constructor
  · rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
    have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases hlt : t < L.length
    · left
      rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt] at hhit
      exact ⟨t, hlt, tree, d, hd1, h28, hhit⟩
    · right
      have htL : t = L.length := by omega
      subst t
      rw [List.take_left, List.getElem_concat_length rfl] at hhit
      exact ⟨tree, d, hd1, h28, hhit⟩
  · rintro (⟨t, ht, tree, d, hd1, h28, hhit⟩ | ⟨tree, d, hd1, h28, hhit⟩)
    · refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
      rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]
    · refine ⟨L.length, by simp, tree, d, hd1, h28, ?_⟩
      rwa [List.take_left, List.getElem_concat_length rfl]

private theorem countP_disjoint_add {α : Type} (p q r : α → Bool)
    (hp : ∀ x, p x = true → r x = true)
    (hq : ∀ x, q x = true → r x = true)
    (hdisj : ∀ x, p x = true → q x = false) :
    ∀ l : List α, (l.filter p).length + (l.filter q).length ≤ (l.filter r).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countP_disjoint_add p q r hp hq hdisj xs
    cases hpx : p x
    · cases hqx : q x
      · simp only [List.filter_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte]
        cases r x <;> simp <;> omega
      · have hrx := hq x hqx
        simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    · have hqx := hdisj x hpx
      have hrx := hp x hpx
      simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

open Classical in
theorem card_exposedMchg_le_mTop {L : Log} {tree d j : ℕ}
    (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) (h28 : mchgBytes tree d = mchgTopBytes) :
    (exposedMchg L tree d j).card ≤ mTop L := by
  unfold exposedMchg mTop
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add ((List.toFinset_card_le _).trans (by rw [List.length_map]))
    ((List.toFinset_card_le _).trans (by rw [List.length_map]))).trans ?_
  refine countP_disjoint_add _ _ _ ?_ ?_ ?_ L
  · intro e he
    cases hm : mchgMeta e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hb := (mchgMeta_bounds hm).2.2.2.1
      unfold isTopMchg; rw [hm, hb, h28]; exact decide_eq_true le_rfl
  · intro e he
    cases hm : mchgMeta e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      cases isInt
      · simp [hm] at he
      · simp only [hm, decide_eq_true_eq] at he
        obtain ⟨rfl, hd', rfl⟩ := he
        have hb := (mchgMeta_bounds hm).2.2.2.1
        have hge : mchgTopBytes ≤ mchgBytes t (d - 1) := mchgBytes_parent_ge28 t d ht hd1 hd2 h28
        unfold isTopMchg; rw [hm, hb, hd']; exact decide_eq_true hge
  · intro e he
    cases hm : mchgMeta e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases isInt <;> simp; omega

open Classical in
theorem card_badTop28_snoc {L : Log} {q : ByteArray} (old : ¬ BadTop28 L) :
    (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card ≤
      match mchgMeta q with
      | some (_, _, d, _, bw) => if bw = mchgTopBytes ∧ 1 ≤ d then mTop L * 2 ^ (8 * (32 - mchgTopBytes)) else 0
      | none => 0 := by
  cases hm : mchgMeta q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases badTop28_snoc_iff.mp hbad with h1 | ⟨tree, d, _, _, isInt, j, hmq, _⟩
    · exact old h1
    · rw [hm] at hmq; cases hmq
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    dsimp only
    by_cases hcond : bw = mchgTopBytes ∧ 1 ≤ d
    · rw [ite_eq_left hcond]
      obtain ⟨rfl, hd1⟩ := hcond
      have hb := mchgMeta_bounds hm
      have h28 : mchgBytes tree d = mchgTopBytes := hb.2.2.2.1.symm
      have hge23 : 23 ≤ mchgTopBytes := by unfold mchgTopBytes; split_ifs <;> decide
      have hsub : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])) ⊆
          satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ exposedMchg L tree d j := by
        intro a ha
        rw [mem_satisfying]
        rcases badTop28_snoc_iff.mp ((mem_satisfying _ a).mp ha) with h1 | ⟨t', d', _, _, isInt', j', hmq, hmem⟩
        · exact (old h1).elim
        · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
          obtain ⟨rfl, rfl, rfl, rfl, hbw⟩ := hmq
          rwa [h28] at hmem
      calc (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card
          ≤ (satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ exposedMchg L tree d j).card := Finset.card_le_card hsub
        _ ≤ (exposedMchg L tree d j).card * 2 ^ (8 * (32 - mchgTopBytes)) :=
            card_filter_mem_le (trimMchg mchgTopBytes) (exposedMchg L tree d j) (2 ^ (8 * (32 - mchgTopBytes)))
              (card_trimMchg_fiber hge23)
        _ ≤ mTop L * 2 ^ (8 * (32 - mchgTopBytes)) :=
            Nat.mul_le_mul_right _ (card_exposedMchg_le_mTop hb.1 hd1 hb.2.1 h28)
    · rw [ite_eq_right hcond]
      refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
      rcases badTop28_snoc_iff.mp hbad with h1 | ⟨t', d', hd1', h28', isInt', j', hmq, _⟩
      · exact old h1
      · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
        obtain ⟨_, rfl, rfl, _, hbw⟩ := hmq
        exact hcond ⟨hbw.trans h28', hd1'⟩

/-- Top-band 1-variable quadratic potential numerator: `logCap * m - m * m`. -/
def PTopNum (m : ℕ) : ℕ := logCap * m - m * m

theorem PTopNum_le {m : ℕ} (h : m ≤ logCap) : m * m ≤ logCap * m :=
  Nat.mul_le_mul_right m h

/-- Top-band 1-variable quadratic potential: `(logCap * m - m^2) / (2 * 2^(8 * mchgTopBytes))`. -/
noncomputable def PTop (m : ℕ) : ℝ≥0 := (PTopNum m : ℝ≥0) / (2 * (2 : ℝ≥0) ^ (8 * mchgTopBytes))

@[simp] theorem PTop_zero : PTop 0 = 0 := by simp [PTop, PTopNum]

theorem PTop_step_real {m : ℕ} (h : m < logCap) :
    ((m : ℝ) * (2 : ℝ) ^ (8 * (32 - mchgTopBytes))) + (2 : ℝ) ^ 256 * ((PTop (m + 1) : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ 256 * ((PTop m : ℝ≥0) : ℝ) + (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) * ((logCap : ℝ) - 1) := by
  have hle1 : m * m ≤ logCap * m := PTopNum_le (by omega)
  have hle2 : (m + 1) * (m + 1) ≤ logCap * (m + 1) := PTopNum_le (by omega)
  have hc1 : ((PTopNum m : ℕ) : ℝ) = (logCap : ℝ) * m - m * m := by
    unfold PTopNum; rw [Nat.cast_sub hle1]; push_cast; ring
  have hc2 : ((PTopNum (m + 1) : ℕ) : ℝ) = (logCap : ℝ) * (m + 1) - (m + 1) * (m + 1) := by
    unfold PTopNum; rw [Nat.cast_sub hle2]; push_cast; ring
  have hp : (2 : ℝ) ^ 256 * (2 * (2 : ℝ) ^ (8 * mchgTopBytes))⁻¹ = (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) := by
    unfold mchgTopBytes; split_ifs <;> norm_num
  have hpow2 : (2 : ℝ) ^ (8 * (32 - mchgTopBytes)) = 2 * (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) := by
    unfold mchgTopBytes; split_ifs <;> norm_num
  have hmul : ∀ x : ℝ, (2 : ℝ) ^ 256 * (x / (2 * (2 : ℝ) ^ (8 * mchgTopBytes))) =
      (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) * x := fun x => by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ 256) x, mul_assoc, hp, mul_comm]
  simp only [PTop, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [hmul, hmul, hc1, hc2, hpow2]; ring

theorem PTop_step_nohit_real {m : ℕ} (h : m < logCap) :
    (2 : ℝ) ^ 256 * ((PTop (m + 1) : ℝ≥0) : ℝ) ≤
      (2 : ℝ) ^ 256 * ((PTop m : ℝ≥0) : ℝ) + (2 : ℝ) ^ (8 * (32 - mchgTopBytes) - 1) * ((logCap : ℝ) - 1) := by
  have h1 := PTop_step_real h
  have hnn : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (8 * (32 - mchgTopBytes)) := by positivity
  linarith

/-! ## 4. Exact zero-drift Theorem II `PHI-DISJ-E1` supermartingale `Ψ` for truncated MCHG depths (`26 / 25 / 24 / 23 B`) -/

/-- `q` is a query at node `(tree, d, j)` whose trimmed answer hits `exposedMchg L tree d j`. -/
def isMchgHitAtNode (L : Log) (tree d j : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt, mchgMeta q = some (isInt, tree, d, j, mchgBytes tree d) ∧
    trimMchg (mchgBytes tree d) a ∈ exposedMchg L tree d j

open Classical in
/-- Distinct nodes `j < 2^d` at `(tree, d)` that experienced an MCHG hit along `L`. -/
noncomputable def mchgHitNodes (tree d : ℕ) (L : Log) : Finset ℕ :=
  (Finset.range (2 ^ d)).filter fun j =>
    ∃ t < L.length, match L[t]? with
      | some (q, a) => isMchgHitAtNode (L.take t) tree d j q a
      | none => False

open Classical in
/-- Number of distinct hit nodes at `(tree, d)` along `L`. -/
noncomputable def mchgNodeHits (tree d : ℕ) (L : Log) : ℕ := (mchgHitNodes tree d L).card

theorem mchgHitNodes_nil (tree d : ℕ) : mchgHitNodes tree d [] = ∅ := by
  simp [mchgHitNodes]

theorem mchgNodeHits_nil (tree d : ℕ) : mchgNodeHits tree d [] = 0 := by
  simp [mchgNodeHits, mchgHitNodes_nil]

open Classical in
theorem mchgHitNodes_snoc_hit {tree d j : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hj : j < 2 ^ d) (hhit : isMchgHitAtNode L tree d j q a) :
    mchgHitNodes tree d (L ++ [(q, a)]) = insert j (mchgHitNodes tree d L) := by
  ext j'
  simp only [mchgHitNodes, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · right
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      obtain ⟨_, hmq1, _⟩ := hhit
      obtain ⟨_, hmq2, _⟩ := hm
      rw [hmq1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq2
      left; exact hmq2.2.2.2.1.symm
  · rintro (rfl | ⟨hj', t, htl, hm⟩)
    · refine ⟨hj, L.length, by omega, ?_⟩
      rw [List.getElem?_concat_length, List.take_left]
      exact hhit
    · refine ⟨hj', t, by omega, ?_⟩
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
      exact hm

open Classical in
theorem mchgHitNodes_snoc_nohit {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hno : ∀ j, ¬ isMchgHitAtNode L tree d j q a) :
    mchgHitNodes tree d (L ++ [(q, a)]) = mchgHitNodes tree d L := by
  ext j'
  simp only [mchgHitNodes, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      exact (hno j' hm).elim
  · rintro ⟨hj', t, htl, hm⟩
    refine ⟨hj', t, by omega, ?_⟩
    rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    exact hm

open Classical in
theorem mchgHitNodes_subset_append (tree d : ℕ) {L suffix : Log} :
    mchgHitNodes tree d L ⊆ mchgHitNodes tree d (L ++ suffix) := by
  intro j hj
  simp only [mchgHitNodes, Finset.mem_filter, Finset.mem_range] at hj ⊢
  obtain ⟨hj2, t, htl, hm⟩ := hj
  refine ⟨hj2, t, by simp; omega, ?_⟩
  rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
  exact hm

theorem mchgNodeHits_mono (tree d : ℕ) {L suffix : Log} :
    mchgNodeHits tree d L ≤ mchgNodeHits tree d (L ++ suffix) :=
  Finset.card_le_card (mchgHitNodes_subset_append tree d)

/-- Count of queries in `L` at depth `d` or parent depth `d - 1` of `tree`. -/
def mchgPairCount (tree d : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match mchgMeta e.1 with
    | some (_, t, d', _, _) => decide (t = tree ∧ d' = d)
    | none => false).length +
  (L.filter fun e => match mchgMeta e.1 with
    | some (true, t, d', _, _) => decide (t = tree ∧ d' = d - 1)
    | _ => false).length

theorem mchgPairCount_nil (tree d : ℕ) : mchgPairCount tree d [] = 0 := rfl

theorem mchgPairCount_le_length {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    mchgPairCount tree d L ≤ L.length := by
  unfold mchgPairCount
  have h := countP_disjoint_add
    (fun e : ByteArray × Digest => match mchgMeta e.1 with
      | some (_, t, d', _, _) => decide (t = tree ∧ d' = d) | none => false)
    (fun e : ByteArray × Digest => match mchgMeta e.1 with
      | some (true, t, d', _, _) => decide (t = tree ∧ d' = d - 1) | _ => false)
    (fun _ => true)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e he => by
      cases hm : mchgMeta e.1 with
      | none => simp [hm] at he
      | some v =>
        rcases v with ⟨isInt, t, d', j', bw⟩
        simp only [hm, decide_eq_true_eq] at he
        cases isInt <;> simp [hm]; omega) L
  simpa using h

theorem mchgPairCount_snoc {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) (q : ByteArray) (a : Digest) :
    mchgPairCount tree d (L ++ [(q, a)]) = mchgPairCount tree d L +
      match mchgMeta q with
      | some (isInt, t, d', _, _) =>
        if t = tree ∧ d' = d then 1
        else if isInt = true ∧ t = tree ∧ d' = d - 1 then 1
        else 0
      | none => 0 := by
  unfold mchgPairCount
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  cases hm : mchgMeta q with
  | none => simp [hm]
  | some v =>
    rcases v with ⟨isInt, t, d', j', bw⟩
    by_cases h1 : t = tree ∧ d' = d
    · have hne : d' ≠ d - 1 := by omega
      obtain ⟨rfl, rfl⟩ := h1
      cases isInt <;> simp [hm, hne] <;> omega
    · cases isInt
      · simp [hm, h1]
      · by_cases h2 : t = tree ∧ d' = d - 1
        · obtain ⟨rfl, rfl⟩ := h2
          have hne : d - 1 ≠ d := by omega
          simp [hm, hne]; omega
        · simp [hm, h1, h2]

/-- Un-deduplicated query pool count at `(tree, d, j)`: self queries at `(tree, d, j)` plus
parent internal queries at `(tree, d - 1, j / 2)`. -/
def mchgNodePool (tree d j : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match mchgMeta e.1 with
    | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
    | none => false).length +
  (L.filter fun e => match mchgMeta e.1 with
    | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
    | _ => false).length

theorem mchgNodePool_nil (tree d j : ℕ) : mchgNodePool tree d j [] = 0 := rfl

open Classical in
theorem card_exposedMchg_le_nodePool {L : Log} {tree d j : ℕ} :
    (exposedMchg L tree d j).card ≤ mchgNodePool tree d j L := by
  unfold exposedMchg mchgNodePool
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ?_ ?_
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map]
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map]

theorem mchgNodePool_snoc {tree d j : ℕ} (hd1 : 1 ≤ d) (L : Log) (q : ByteArray) (a : Digest) :
    mchgNodePool tree d j (L ++ [(q, a)]) = mchgNodePool tree d j L +
      match mchgMeta q with
      | some (isInt, t, d', j', _) =>
        if t = tree ∧ d' = d ∧ j' = j then 1
        else if isInt = true ∧ t = tree ∧ d' = d - 1 ∧ j' = j / 2 then 1
        else 0
      | none => 0 := by
  unfold mchgNodePool
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  cases hm : mchgMeta q with
  | none => simp [hm]
  | some v =>
    rcases v with ⟨isInt, t, d', j', bw⟩
    by_cases h1 : t = tree ∧ d' = d ∧ j' = j
    · have hne : d' ≠ d - 1 := by omega
      obtain ⟨rfl, rfl, rfl⟩ := h1
      cases isInt <;> simp [hm, hne] <;> omega
    · cases isInt
      · simp [hm, h1]
      · by_cases h2 : t = tree ∧ d' = d - 1 ∧ j' = j / 2
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have hne : d - 1 ≠ d := by omega
          simp [hm, hne]; omega
        · simp [hm, h1, h2]

theorem mchgPairCount_le_sum_nodePool {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    mchgPairCount tree d L ≤ ∑ j ∈ Finset.range (2 ^ d), mchgNodePool tree d j L := by
  induction L using List.reverseRecOn with
  | nil => simp [mchgPairCount_nil, mchgNodePool_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q, a⟩
    rw [mchgPairCount_snoc hd1]
    have hge_each : ∀ j ∈ Finset.range (2 ^ d), mchgNodePool tree d j L ≤ mchgNodePool tree d j (L ++ [(q, a)]) :=
      fun j _ => by rw [mchgNodePool_snoc hd1]; omega
    cases hm : mchgMeta q with
    | none =>
      simp only [hm, add_zero]
      exact ih.trans (Finset.sum_le_sum hge_each)
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      have hb := mchgMeta_bounds hm
      by_cases h1 : t = tree ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := h1
        have hj' : j' ∈ Finset.range (2 ^ d') := Finset.mem_range.mpr hb.2.2.1
        have hstep : mchgNodePool t d' j' (L ++ [(q, a)]) = mchgNodePool t d' j' L + 1 := by
          rw [mchgNodePool_snoc hd1, hm]; simp
        have hsum_add : (∑ j ∈ Finset.range (2 ^ d'), mchgNodePool t d' j L) + 1 ≤
            ∑ j ∈ Finset.range (2 ^ d'), mchgNodePool t d' j (L ++ [(q, a)]) := by
          rw [← Finset.add_sum_erase _ _ hj', ← Finset.add_sum_erase _ (fun j => mchgNodePool t d' j (L ++ [(q, a)])) hj',
            hstep]
          have herase := Finset.sum_le_sum (s := (Finset.range (2 ^ d')).erase j')
            (fun j hj => hge_each j (Finset.mem_of_mem_erase hj))
          omega
        simp only [hm, and_self, ↓reduceIte]
        omega
      · by_cases h2 : isInt = true ∧ t = tree ∧ d' = d - 1
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
            rw [← pow_succ', show d - 1 + 1 = d by omega]
          have hj0 : 2 * j' ∈ Finset.range (2 ^ d) := Finset.mem_range.mpr (by have := hb.2.2.1; omega)
          have hdiv : (2 * j') / 2 = j' := by omega
          have hstep : mchgNodePool t d (2 * j') (L ++ [(q, a)]) = mchgNodePool t d (2 * j') L + 1 := by
            rw [mchgNodePool_snoc hd1, hm]; dsimp only
            have hne1 : ¬ (t = t ∧ d - 1 = d ∧ j' = 2 * j') := by omega
            rw [if_neg hne1, if_pos ⟨rfl, rfl, rfl, hdiv.symm⟩]
          have hsum_add : (∑ j ∈ Finset.range (2 ^ d), mchgNodePool t d j L) + 1 ≤
              ∑ j ∈ Finset.range (2 ^ d), mchgNodePool t d j (L ++ [(q, a)]) := by
            rw [← Finset.add_sum_erase _ _ hj0, ← Finset.add_sum_erase _ (fun j => mchgNodePool t d j (L ++ [(q, a)])) hj0,
              hstep]
            have herase := Finset.sum_le_sum (s := (Finset.range (2 ^ d)).erase (2 * j'))
              (fun j hj => hge_each j (Finset.mem_of_mem_erase hj))
            omega
          have hne_pair : ¬ (t = t ∧ d - 1 = d) := by omega
          dsimp only; rw [ite_eq_right hne_pair, ite_eq_left ⟨rfl, rfl, rfl⟩]
          omega
        · simp only [hm, h1, h2, ↓reduceIte, add_zero]
          exact ih.trans (Finset.sum_le_sum hge_each)

/-! ### Elementary symmetric polynomial `esym` and exact `PHI-DISJ-E1` supermartingale `psiDisj` -/

/-- Elementary symmetric polynomial `e_a(p)` over active unhit nodes `S : Finset ℕ`. -/
noncomputable def esym (S : Finset ℕ) (p : ℕ → ℝ≥0) (a : ℕ) : ℝ≥0 :=
  ∑ T ∈ S.powersetCard a, ∏ x ∈ T, p x

@[simp] theorem esym_zero (S : Finset ℕ) (p : ℕ → ℝ≥0) : esym S p 0 = 1 := by
  simp [esym]

theorem esym_one (S : Finset ℕ) (p : ℕ → ℝ≥0) : esym S p 1 = ∑ x ∈ S, p x := by
  unfold esym
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

theorem esym_congr {S : Finset ℕ} {p₁ p₂ : ℕ → ℝ≥0} (h : ∀ x ∈ S, p₁ x = p₂ x) (a : ℕ) :
    esym S p₁ a = esym S p₂ a := by
  unfold esym
  refine Finset.sum_congr rfl fun T hT => Finset.prod_congr rfl fun x hx =>
    h x ((Finset.mem_powersetCard.mp hT).1 hx)

theorem esym_subset_le {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) (p : ℕ → ℝ≥0) (a : ℕ) :
    esym S₁ p a ≤ esym S₂ p a :=
  Finset.sum_le_sum_of_subset (Finset.powersetCard_mono hsub)

open Classical in
theorem esym_insert {S : Finset ℕ} {j : ℕ} (hj : j ∉ S) (p : ℕ → ℝ≥0) (a : ℕ) :
    esym (insert j S) p (a + 1) = esym S p (a + 1) + p j * esym S p a := by
  unfold esym
  rw [Finset.powersetCard_succ_insert hj]
  have hdisj : Disjoint (S.powersetCard (a + 1)) ((S.powersetCard a).image (insert j)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
    exact hj ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self j U))
  rw [Finset.sum_union hdisj]
  congr 1
  have hinj : Set.InjOn (insert j) (S.powersetCard a : Set (Finset ℕ)) := by
    intro U₁ hU₁ U₂ hU₂ heq
    have hj1 : j ∉ U₁ := fun h => hj ((Finset.mem_powersetCard.mp hU₁).1 h)
    have hj2 : j ∉ U₂ := fun h => hj ((Finset.mem_powersetCard.mp hU₂).1 h)
    have := congrArg (fun X => X.erase j) heq
    simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hjU : j ∉ U := fun h => hj ((Finset.mem_powersetCard.mp hU).1 h)
  exact Finset.prod_insert hjU

open Classical in
theorem esym_erase_add {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) (p : ℕ → ℝ≥0) (a : ℕ) :
    esym S p (a + 1) = esym (S.erase j) p (a + 1) + p j * esym (S.erase j) p a := by
  have h1 := esym_insert (S := S.erase j) (j := j) (Finset.notMem_erase j S) p a
  rwa [Finset.insert_erase hj] at h1

open Classical in
theorem esym_update_one {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) (p : ℕ → ℝ≥0) (a : ℕ) :
    esym S (Function.update p j (p j + 1)) (a + 1) = esym S p (a + 1) + esym (S.erase j) p a := by
  have hcongr : ∀ k, esym (S.erase j) (Function.update p j (p j + 1)) k = esym (S.erase j) p k := fun k =>
    esym_congr (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ p) k
  rw [esym_erase_add hj, esym_erase_add hj, hcongr, hcongr, Function.update_self]
  ring

open Classical in
theorem esym_update_notMem {S : Finset ℕ} {j : ℕ} (hj : j ∉ S) (p : ℕ → ℝ≥0) (v : ℝ≥0) (a : ℕ) :
    esym S (Function.update p j v) a = esym S p a :=
  esym_congr (fun x hx => Function.update_of_ne (f := p) (fun h : x = j => hj (h ▸ hx)) v) a

open Classical in
theorem esym_update_one_le (S : Finset ℕ) (j : ℕ) (p : ℕ → ℝ≥0) (a : ℕ) :
    esym S (Function.update p j (p j + 1)) (a + 1) ≤ esym S p (a + 1) + esym S p a := by
  by_cases hj : j ∈ S
  · rw [esym_update_one hj]
    exact add_le_add le_rfl (esym_subset_le (Finset.erase_subset j S) p a)
  · rw [esym_update_notMem hj]; exact le_self_add

open Classical in
theorem esym_update_two_one_le (S : Finset ℕ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (p : ℕ → ℝ≥0) :
    esym S (Function.update (Function.update p j₁ (p j₁ + 1)) j₂ (p j₂ + 1)) 1 ≤
      esym S p 1 + 2 * esym S p 0 := by
  set p₁ := Function.update p j₁ (p j₁ + 1)
  have hp1_j2 : p₁ j₂ = p j₂ := Function.update_of_ne hne.symm _ p
  have h2 := esym_update_one_le S j₂ p₁ 0
  rw [hp1_j2] at h2
  have h1 := esym_update_one_le S j₁ p 0
  have h0 : esym S p₁ 0 = esym S p 0 := by simp
  rw [h0] at h2
  calc esym S (Function.update p₁ j₂ (p j₂ + 1)) 1
      ≤ esym S p₁ 1 + esym S p 0 := h2
    _ ≤ (esym S p 1 + esym S p 0) + esym S p 0 := add_le_add h1 le_rfl
    _ = esym S p 1 + 2 * esym S p 0 := by ring

open Classical in
theorem esym_update_two_le (S : Finset ℕ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (p : ℕ → ℝ≥0) (a : ℕ) :
    esym S (Function.update (Function.update p j₁ (p j₁ + 1)) j₂ (p j₂ + 1)) (a + 2) ≤
      esym S p (a + 2) + 2 * esym S p (a + 1) + esym S p a := by
  set p₁ := Function.update p j₁ (p j₁ + 1)
  have hp1_j2 : p₁ j₂ = p j₂ := Function.update_of_ne hne.symm _ p
  have h2 := esym_update_one_le S j₂ p₁ (a + 1)
  rw [hp1_j2] at h2
  have h1a := esym_update_one_le S j₁ p (a + 1)
  have h1b := esym_update_one_le S j₁ p a
  calc esym S (Function.update p₁ j₂ (p j₂ + 1)) (a + 2)
      ≤ esym S p₁ (a + 2) + esym S p₁ (a + 1) := h2
    _ ≤ (esym S p (a + 2) + esym S p (a + 1)) + (esym S p (a + 1) + esym S p a) := add_le_add h1a h1b
    _ = esym S p (a + 2) + 2 * esym S p (a + 1) + esym S p a := by ring

private theorem pow_add_ge_lin {a b : ℝ≥0} : ∀ r : ℕ, 1 ≤ r →
    a ^ r + (r : ℝ≥0) * a ^ (r - 1) * b ≤ (a + b) ^ r
  | 0, h => by omega
  | 1, _ => by simp [pow_one, mul_comm]
  | r + 2, _ => by
    have ih := pow_add_ge_lin (r + 1) (by omega) (a := a) (b := b)
    have hmul : (a ^ (r + 1) + ((r + 1 : ℕ) : ℝ≥0) * a ^ r * b) * (a + b) ≤ (a + b) ^ (r + 1) * (a + b) :=
      mul_le_mul_of_nonneg_right ih zero_le
    rw [← pow_succ] at hmul
    refine le_trans ?_ hmul
    have hexp : (a ^ (r + 1) + ((r + 1 : ℕ) : ℝ≥0) * a ^ r * b) * (a + b) =
        (a ^ (r + 2) + ((r + 2 : ℕ) : ℝ≥0) * a ^ (r + 1) * b) + ((r + 1 : ℕ) : ℝ≥0) * a ^ r * b * b := by
      push_cast; ring
    rw [hexp]
    exact le_self_add

private theorem pow_add_one_ge_quad (u : ℝ≥0) : ∀ m : ℕ, 2 ≤ m →
    4 * u ^ m + 4 * (m : ℝ≥0) * u ^ (m - 1) + (m : ℝ≥0) * ((m - 1 : ℕ) : ℝ≥0) * u ^ (m - 2) ≤
      4 * (u + 1) ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have hexp : 4 * (u + 1) ^ 2 = (4 * u ^ 2 + 4 * 2 * u ^ 1 + 2 * 1 * u ^ 0) + 2 := by ring
    rw [hexp]; simpa using le_self_add
  | m + 3, _ => by
    have ih := pow_add_one_ge_quad u (m + 2) (by omega)
    have hmul := mul_le_mul_of_nonneg_right ih (zero_le (a := u + 1))
    rw [mul_assoc 4 ((u + 1) ^ (m + 2)) (u + 1), ← pow_succ] at hmul
    refine le_trans ?_ hmul
    have hm1 : m + 3 - 1 = m + 2 := by omega
    have hm2 : m + 3 - 2 = m + 1 := by omega
    have hm21 : m + 2 - 1 = m + 1 := by omega
    have hm22 : m + 2 - 2 = m := by omega
    rw [hm1, hm2, hm21, hm22]
    have hexp : (4 * u ^ (m + 2) + 4 * ((m + 2 : ℕ) : ℝ≥0) * u ^ (m + 1) +
          ((m + 2 : ℕ) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) * u ^ m) * (u + 1) =
        (4 * u ^ (m + 3) + 4 * ((m + 3 : ℕ) : ℝ≥0) * u ^ (m + 2) +
          ((m + 3 : ℕ) : ℝ≥0) * ((m + 2 : ℕ) : ℝ≥0) * u ^ (m + 1)) +
        (2 * ((m + 2 : ℕ) : ℝ≥0) * u ^ (m + 1) + ((m + 2 : ℕ) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) * u ^ m) := by
      push_cast; ring
    rw [hexp]
    exact le_self_add

/-- Coefficient `c(B, r, u, a) = 2^(r - a) * u^(2*r - a) / ((2*r - a)! * 2^(B * r))`. -/
noncomputable def psiCoeff (B r u a : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ (r - a) * (u : ℝ≥0) ^ (2 * r - a) /
    ((Nat.factorial (2 * r - a) : ℝ≥0) * (2 : ℝ≥0) ^ (B * r))

theorem psiCoeff_mono_u {B r u₁ u₂ a : ℕ} (h : u₁ ≤ u₂) :
    psiCoeff B r u₁ a ≤ psiCoeff B r u₂ a := by
  unfold psiCoeff
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le (by exact_mod_cast h) _) bot_le) bot_le

private theorem psiCoeff_add_succ_le {B r u a : ℕ} (har : a < r) :
    psiCoeff B r u a + 2 * psiCoeff B r u (a + 1) ≤ psiCoeff B r (u + 1) a := by
  set m := 2 * r - a
  have hm2 : 2 ≤ m := by omega
  have hm1 : 2 * r - (a + 1) = m - 1 := by omega
  have hr1 : r - a = (r - (a + 1)) + 1 := by omega
  have hfac : (Nat.factorial m : ℝ≥0) = (m : ℝ≥0) * (Nat.factorial (m - 1) : ℝ≥0) := by
    have heq : m = (m - 1) + 1 := by omega
    have hc : (((m - 1) + 1 : ℕ) : ℝ≥0) = (m : ℝ≥0) := by exact_mod_cast heq.symm
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [Nat.cast_mul, hc]
  unfold psiCoeff
  rw [hm1]
  have h2 : 2 * ((2 : ℝ≥0) ^ (r - (a + 1)) * (u : ℝ≥0) ^ (m - 1) /
      ((Nat.factorial (m - 1) : ℝ≥0) * (2 : ℝ≥0) ^ (B * r))) =
      ((2 : ℝ≥0) ^ (r - a) * ((m : ℝ≥0) * (u : ℝ≥0) ^ (m - 1))) /
        ((Nat.factorial m : ℝ≥0) * (2 : ℝ≥0) ^ (B * r)) := by
    have hm0 : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hf0 : (Nat.factorial (m - 1) : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m - 1)).ne'
    have hp0 : (2 : ℝ≥0) ^ (B * r) ≠ 0 := by positivity
    rw [hfac, hr1, pow_succ, mul_div_assoc']
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [h2, ← add_div, ← mul_add]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
  have hlin := pow_add_ge_lin m (by omega) (a := (u : ℝ≥0)) (b := 1)
  simpa [mul_one, Nat.cast_add, Nat.cast_one] using hlin

private theorem psiCoeff_add_one_le {B r u a : ℕ} (har : a < r) :
    psiCoeff B r u a + psiCoeff B r u (a + 1) ≤ psiCoeff B r (u + 1) a := by
  calc psiCoeff B r u a + psiCoeff B r u (a + 1)
      ≤ psiCoeff B r u a + 2 * psiCoeff B r u (a + 1) := by
        refine add_le_add le_rfl ?_
        have : psiCoeff B r u (a + 1) + 0 ≤ psiCoeff B r u (a + 1) + psiCoeff B r u (a + 1) :=
          add_le_add le_rfl bot_le
        simpa [two_mul] using this
    _ ≤ psiCoeff B r (u + 1) a := psiCoeff_add_succ_le har

private theorem psiCoeff_hit_le {B r u b : ℕ} (hr1 : 1 ≤ r) (hb : b < r) :
    psiCoeff B r u (b + 1) + ((2 : ℝ≥0) ^ B)⁻¹ * psiCoeff B (r - 1) u b ≤ psiCoeff B r (u + 1) (b + 1) := by
  set m := 2 * r - (b + 1)
  have hm1 : 1 ≤ m := by omega
  have h2r : 2 * (r - 1) - b = m - 1 := by omega
  have hrb : r - 1 - b = r - (b + 1) := by omega
  have hBr : B * r = B + B * (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
    omega
  have hfac : (Nat.factorial m : ℝ≥0) = (m : ℝ≥0) * (Nat.factorial (m - 1) : ℝ≥0) := by
    have heq : m = (m - 1) + 1 := by omega
    have hc : (((m - 1) + 1 : ℕ) : ℝ≥0) = (m : ℝ≥0) := by exact_mod_cast heq.symm
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [Nat.cast_mul, hc]
  unfold psiCoeff
  rw [h2r, hrb]
  have hterm : ((2 : ℝ≥0) ^ B)⁻¹ * ((2 : ℝ≥0) ^ (r - (b + 1)) * (u : ℝ≥0) ^ (m - 1) /
      ((Nat.factorial (m - 1) : ℝ≥0) * (2 : ℝ≥0) ^ (B * (r - 1)))) =
      ((2 : ℝ≥0) ^ (r - (b + 1)) * ((m : ℝ≥0) * (u : ℝ≥0) ^ (m - 1))) /
        ((Nat.factorial m : ℝ≥0) * (2 : ℝ≥0) ^ (B * r)) := by
    have hm0 : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hf0 : (Nat.factorial (m - 1) : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m - 1)).ne'
    have hB0 : (2 : ℝ≥0) ^ B ≠ 0 := by positivity
    have hBr0 : (2 : ℝ≥0) ^ (B * (r - 1)) ≠ 0 := by positivity
    rw [hfac, hBr, pow_add, ← div_eq_inv_mul, div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hterm, ← add_div, ← mul_add]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
  have hlin := pow_add_ge_lin m hm1 (a := (u : ℝ≥0)) (b := 1)
  simpa [mul_one, Nat.cast_add, Nat.cast_one] using hlin

private theorem psiCoeff_add_two_le {B r u a : ℕ} (har : a + 2 ≤ r) :
    psiCoeff B r u a + 2 * psiCoeff B r u (a + 1) + psiCoeff B r u (a + 2) ≤ psiCoeff B r (u + 1) a := by
  set m := 2 * r - a
  have hm2 : 2 ≤ m := by omega
  have hm1 : 2 * r - (a + 1) = m - 1 := by omega
  have hm2eq : 2 * r - (a + 2) = m - 2 := by omega
  have hr1 : r - a = (r - (a + 1)) + 1 := by omega
  have hr2 : r - a = (r - (a + 2)) + 2 := by omega
  have hfac1 : (Nat.factorial m : ℝ≥0) = (m : ℝ≥0) * (Nat.factorial (m - 1) : ℝ≥0) := by
    have heq : m = (m - 1) + 1 := by omega
    have hc : (((m - 1) + 1 : ℕ) : ℝ≥0) = (m : ℝ≥0) := by exact_mod_cast heq.symm
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [Nat.cast_mul, hc]
  have hfac2 : (Nat.factorial m : ℝ≥0) = (m : ℝ≥0) * ((m - 1 : ℕ) : ℝ≥0) * (Nat.factorial (m - 2) : ℝ≥0) := by
    have heq : m - 1 = (m - 2) + 1 := by omega
    have hc : (((m - 2) + 1 : ℕ) : ℝ≥0) = ((m - 1 : ℕ) : ℝ≥0) := by exact_mod_cast heq.symm
    rw [hfac1]
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [Nat.cast_mul, hc]; ring
  unfold psiCoeff
  rw [hm1, hm2eq]
  set D : ℝ≥0 := (Nat.factorial m : ℝ≥0) * (2 : ℝ≥0) ^ (B * r)
  have hDpos : (0 : ℝ≥0) < D := by have := Nat.factorial_pos m; positivity
  have ht0 : (2 : ℝ≥0) ^ (r - a) * (u : ℝ≥0) ^ m / D =
      ((2 : ℝ≥0) ^ (r - a) * (4 * (u : ℝ≥0) ^ m)) / (4 * D) := by
    rw [div_eq_div_iff hDpos.ne' (by positivity)]; ring
  have ht1 : 2 * ((2 : ℝ≥0) ^ (r - (a + 1)) * (u : ℝ≥0) ^ (m - 1) /
      ((Nat.factorial (m - 1) : ℝ≥0) * (2 : ℝ≥0) ^ (B * r))) =
      ((2 : ℝ≥0) ^ (r - a) * (4 * (m : ℝ≥0) * (u : ℝ≥0) ^ (m - 1))) / (4 * D) := by
    have hf0 : (Nat.factorial (m - 1) : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m - 1)).ne'
    have hp0 : (2 : ℝ≥0) ^ (B * r) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    simp only [D]; rw [hfac1, hr1, pow_succ]; ring
  have ht2 : (2 : ℝ≥0) ^ (r - (a + 2)) * (u : ℝ≥0) ^ (m - 2) /
      ((Nat.factorial (m - 2) : ℝ≥0) * (2 : ℝ≥0) ^ (B * r)) =
      ((2 : ℝ≥0) ^ (r - a) * ((m : ℝ≥0) * ((m - 1 : ℕ) : ℝ≥0) * (u : ℝ≥0) ^ (m - 2))) / (4 * D) := by
    have hf0 : (Nat.factorial (m - 2) : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m - 2)).ne'
    have hp0 : (2 : ℝ≥0) ^ (B * r) ≠ 0 := by positivity
    rw [div_eq_div_iff (by positivity) (by positivity)]
    simp only [D]; rw [hfac2, hr2, pow_add]; ring
  have hrhs : (2 : ℝ≥0) ^ (r - a) * ((u + 1 : ℕ) : ℝ≥0) ^ m / D =
      ((2 : ℝ≥0) ^ (r - a) * (4 * ((u : ℝ≥0) + 1) ^ m)) / (4 * D) := by
    rw [div_eq_div_iff hDpos.ne' (by positivity)]; push_cast; ring
  change (2 : ℝ≥0) ^ (r - a) * (u : ℝ≥0) ^ m / D + _ + _ ≤ (2 : ℝ≥0) ^ (r - a) * ((u + 1 : ℕ) : ℝ≥0) ^ m / D
  rw [ht0, ht1, ht2, hrhs, ← add_div, ← add_div, ← mul_add, ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_add_one_ge_quad (u : ℝ≥0) m hm2) bot_le) bot_le

/-- Theorem II `PHI-DISJ-E1` exact supermartingale `Ψ(B, r, u, S, p) = ∑_{a=0}^r e_a(S, p) · c(B, r, u, a)`.
When `r = 0` (`k ≥ C`), this evaluates identically to `1`! -/
noncomputable def psiDisj (B r u : ℕ) (S : Finset ℕ) (p : ℕ → ℝ≥0) : ℝ≥0 :=
  ∑ a ∈ Finset.range (r + 1), esym S p a * psiCoeff B r u a

@[simp] theorem psiDisj_zero_r (B u : ℕ) (S : Finset ℕ) (p : ℕ → ℝ≥0) :
    psiDisj B 0 u S p = 1 := by
  simp [psiDisj, psiCoeff]

theorem psiDisj_mono_u {B r u₁ u₂ : ℕ} (h : u₁ ≤ u₂) (S : Finset ℕ) (p : ℕ → ℝ≥0) :
    psiDisj B r u₁ S p ≤ psiDisj B r u₂ S p :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (psiCoeff_mono_u h) bot_le

theorem psiDisj_congr {B r u : ℕ} {S : Finset ℕ} {p₁ p₂ : ℕ → ℝ≥0}
    (h : ∀ x ∈ S, p₁ x = p₂ x) : psiDisj B r u S p₁ = psiDisj B r u S p₂ :=
  Finset.sum_congr rfl fun a _ => congrArg (· * _) (esym_congr h a)

open Classical in
/-- Exact 1-step self-query inequality for `psiDisj` at an unhit node `j ∈ S` (ZERO assumption `p j ≤ M`). -/
theorem psiDisj_step_self_unhit {B r u : ℕ} (hr1 : 1 ≤ r) {S : Finset ℕ} {j : ℕ} (hj : j ∈ S)
    (p : ℕ → ℝ≥0) :
    psiDisj B r u S (Function.update p j (p j + 1)) +
      (p j / (2 : ℝ≥0) ^ B) * psiDisj B (r - 1) u (S.erase j) p ≤
      psiDisj B r (u + 1) S p := by
  set S' := S.erase j
  set p' := Function.update p j (p j + 1)
  have hsplit : ∀ (q : ℕ → ℝ≥0) (w : ℕ) (hq : ∀ x ∈ S', q x = p x),
      psiDisj B r w S q =
        esym S' p r * psiCoeff B r w r +
          ∑ b ∈ Finset.range r, esym S' p b * (psiCoeff B r w b + q j * psiCoeff B r w (b + 1)) := by
    intro q w hq
    unfold psiDisj
    rw [Finset.sum_range_succ']
    have hsplit_b : ∀ b ∈ Finset.range r,
        esym S q (b + 1) * psiCoeff B r w (b + 1) =
          esym S' p (b + 1) * psiCoeff B r w (b + 1) +
            q j * esym S' p b * psiCoeff B r w (b + 1) := by
      intro b _
      rw [esym_erase_add hj, esym_congr hq, esym_congr hq]; ring
    rw [Finset.sum_congr rfl hsplit_b, Finset.sum_add_distrib]
    have hshift : ∑ b ∈ Finset.range r, esym S' p (b + 1) * psiCoeff B r w (b + 1) +
        esym S q 0 * psiCoeff B r w 0 =
        esym S' p r * psiCoeff B r w r + ∑ b ∈ Finset.range r, esym S' p b * psiCoeff B r w b := by
      rw [esym_zero, ← esym_zero S' p]
      have h1 := Finset.sum_range_succ' (fun a => esym S' p a * psiCoeff B r w a) r
      have h2 := Finset.sum_range_succ (fun a => esym S' p a * psiCoeff B r w a) r
      rw [← h1, h2, add_comm]
    have hcomb : (∑ b ∈ Finset.range r, esym S' p (b + 1) * psiCoeff B r w (b + 1)) +
        (∑ b ∈ Finset.range r, q j * esym S' p b * psiCoeff B r w (b + 1)) +
        esym S q 0 * psiCoeff B r w 0 =
        ((∑ b ∈ Finset.range r, esym S' p (b + 1) * psiCoeff B r w (b + 1)) +
          esym S q 0 * psiCoeff B r w 0) +
        ∑ b ∈ Finset.range r, q j * esym S' p b * psiCoeff B r w (b + 1) := by ring
    rw [hcomb, hshift, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit p' u (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ p),
    hsplit p (u + 1) (fun _ _ => rfl)]
  have hp'j : p' j = p j + 1 := Function.update_self j _ p
  rw [hp'j]
  have hr_eq : r - 1 + 1 = r := by omega
  have hhit_sum : (p j / (2 : ℝ≥0) ^ B) * psiDisj B (r - 1) u S' p =
      ∑ b ∈ Finset.range r, esym S' p b * (p j * (((2 : ℝ≥0) ^ B)⁻¹ * psiCoeff B (r - 1) u b)) := by
    unfold psiDisj
    rw [hr_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [div_eq_mul_inv]; ring
  rw [hhit_sum, add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add (mul_le_mul_of_nonneg_left (psiCoeff_mono_u (by omega)) bot_le)
    (Finset.sum_le_sum fun b hb => ?_)
  have hbr : b < r := Finset.mem_range.mp hb
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  calc psiCoeff B r u b + (p j + 1) * psiCoeff B r u (b + 1) +
          p j * (((2 : ℝ≥0) ^ B)⁻¹ * psiCoeff B (r - 1) u b)
      = (psiCoeff B r u b + psiCoeff B r u (b + 1)) +
          p j * (psiCoeff B r u (b + 1) + ((2 : ℝ≥0) ^ B)⁻¹ * psiCoeff B (r - 1) u b) := by ring
    _ ≤ psiCoeff B r (u + 1) b + p j * psiCoeff B r (u + 1) (b + 1) :=
        add_le_add (psiCoeff_add_one_le hbr) (mul_le_mul_of_nonneg_left (psiCoeff_hit_le hr1 hbr) bot_le)

open Classical in
/-- Exact 1-step parent-query inequality for `psiDisj` updating two distinct child pools `j₁ ≠ j₂`. -/
theorem psiDisj_step_parent {B r u : ℕ} (S : Finset ℕ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (p : ℕ → ℝ≥0) :
    psiDisj B r u S (Function.update (Function.update p j₁ (p j₁ + 1)) j₂ (p j₂ + 1)) ≤
      psiDisj B r (u + 1) S p := by
  set p₂ := Function.update (Function.update p j₁ (p j₁ + 1)) j₂ (p j₂ + 1)
  cases r with
  | zero => simp
  | succ r' =>
    cases r' with
    | zero =>
      unfold psiDisj
      rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : esym S p₂ 0 = esym S p 0 := by simp
      have h1 := esym_update_two_one_le S hne p
      calc esym S p₂ 0 * psiCoeff B 1 u 0 + esym S p₂ 1 * psiCoeff B 1 u 1
          ≤ esym S p 0 * psiCoeff B 1 u 0 + (esym S p 1 + 2 * esym S p 0) * psiCoeff B 1 u 1 := by
            rw [h0]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 bot_le)
        _ = esym S p 0 * (psiCoeff B 1 u 0 + 2 * psiCoeff B 1 u 1) + esym S p 1 * psiCoeff B 1 u 1 := by ring
        _ ≤ esym S p 0 * psiCoeff B 1 (u + 1) 0 + esym S p 1 * psiCoeff B 1 (u + 1) 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (psiCoeff_add_succ_le (by omega)) bot_le)
              (mul_le_mul_of_nonneg_left (psiCoeff_mono_u (by omega)) bot_le)
    | succ r'' =>
      set r := r'' + 2
      unfold psiDisj
      -- Split `∑_{a=0}^r` into `a = 0`, `a = 1`, and `a = b + 2` for `b ∈ range (r - 1)`
      have hsplit : ∀ f : ℕ → ℝ≥0, ∑ a ∈ Finset.range (r + 1), f a =
          f 0 + f 1 + ∑ b ∈ Finset.range (r - 1), f (b + 2) := fun f => by
        rw [show r + 1 = (r - 1) + 2 by omega]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        ring
      rw [hsplit]
      have h0 : esym S p₂ 0 = esym S p 0 := by simp
      have h1 := esym_update_two_one_le S hne p
      have h2 : ∀ b ∈ Finset.range (r - 1), esym S p₂ (b + 2) * psiCoeff B r u (b + 2) ≤
          (esym S p (b + 2) + 2 * esym S p (b + 1) + esym S p b) * psiCoeff B r u (b + 2) :=
        fun b _ => mul_le_mul_of_nonneg_right (esym_update_two_le S hne p b) bot_le
      have hle1 : esym S p₂ 0 * psiCoeff B r u 0 + esym S p₂ 1 * psiCoeff B r u 1 +
            ∑ b ∈ Finset.range (r - 1), esym S p₂ (b + 2) * psiCoeff B r u (b + 2) ≤
          esym S p 0 * psiCoeff B r u 0 + (esym S p 1 + 2 * esym S p 0) * psiCoeff B r u 1 +
            ∑ b ∈ Finset.range (r - 1),
              (esym S p (b + 2) * psiCoeff B r u (b + 2) +
                2 * esym S p (b + 1) * psiCoeff B r u (b + 2) +
                esym S p b * psiCoeff B r u (b + 2)) := by
        rw [h0]
        refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 bot_le))
          (Finset.sum_le_sum fun b hb => by simpa [add_mul] using h2 b hb)
      refine hle1.trans ?_
      -- Re-index all three sums onto `a ∈ Finset.range (r + 1)`
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hA : esym S p 0 * psiCoeff B r u 0 + esym S p 1 * psiCoeff B r u 1 +
            ∑ b ∈ Finset.range (r - 1), esym S p (b + 2) * psiCoeff B r u (b + 2) =
          ∑ a ∈ Finset.range (r + 1), esym S p a * psiCoeff B r u a :=
        (hsplit (fun a => esym S p a * psiCoeff B r u a)).symm
      have hB : 2 * esym S p 0 * psiCoeff B r u 1 +
            ∑ b ∈ Finset.range (r - 1), 2 * esym S p (b + 1) * psiCoeff B r u (b + 2) =
          ∑ a ∈ Finset.range (r + 1), esym S p a * (if a < r then 2 * psiCoeff B r u (a + 1) else 0) := by
        rw [Finset.sum_range_succ, ite_eq_right (by omega), mul_zero, add_zero]
        have hrr : Finset.range r = Finset.range ((r - 1) + 1) := rfl
        rw [hrr, Finset.sum_range_succ', ite_eq_left (by omega)]
        conv_rhs => rw [add_comm]
        congr 1
        · simp only [Nat.zero_add]; ring
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hlt : b + 1 < r := by have := Finset.mem_range.mp hb; omega
          rw [ite_eq_left hlt]; ring
      have hC : ∑ b ∈ Finset.range (r - 1), esym S p b * psiCoeff B r u (b + 2) =
          ∑ a ∈ Finset.range (r + 1), esym S p a * (if a + 2 ≤ r then psiCoeff B r u (a + 2) else 0) := by
        rw [Finset.sum_range_succ, ite_eq_right (by omega), mul_zero, add_zero]
        have hrr : Finset.range r = Finset.range ((r - 1) + 1) := rfl
        rw [hrr, Finset.sum_range_succ, ite_eq_right (by omega), mul_zero, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hle : b + 2 ≤ r := by have := Finset.mem_range.mp hb; omega
        rw [ite_eq_left hle]
      have hrearr : esym S p 0 * psiCoeff B r u 0 + (esym S p 1 + 2 * esym S p 0) * psiCoeff B r u 1 +
            ((∑ b ∈ Finset.range (r - 1), esym S p (b + 2) * psiCoeff B r u (b + 2)) +
              (∑ b ∈ Finset.range (r - 1), 2 * esym S p (b + 1) * psiCoeff B r u (b + 2)) +
              ∑ b ∈ Finset.range (r - 1), esym S p b * psiCoeff B r u (b + 2)) =
          (esym S p 0 * psiCoeff B r u 0 + esym S p 1 * psiCoeff B r u 1 +
            ∑ b ∈ Finset.range (r - 1), esym S p (b + 2) * psiCoeff B r u (b + 2)) +
          (2 * esym S p 0 * psiCoeff B r u 1 +
            ∑ b ∈ Finset.range (r - 1), 2 * esym S p (b + 1) * psiCoeff B r u (b + 2)) +
          ∑ b ∈ Finset.range (r - 1), esym S p b * psiCoeff B r u (b + 2) := by ring
      rw [hrearr, hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      by_cases h2le : a + 2 ≤ r
      · rw [if_pos (by omega), if_pos h2le]
        exact psiCoeff_add_two_le h2le
      · by_cases h1lt : a < r
        · rw [if_pos h1lt, if_neg h2le, add_zero]
          exact psiCoeff_add_succ_le h1lt
        · rw [if_neg h1lt, if_neg h2le, add_zero, add_zero]
          exact psiCoeff_mono_u (by omega)

/-- Truncated MCHG depth list `(tree, d)` across all 3 trees with `mchgBytes tree d < mchgTopBytes`. -/
def mchgTruncDepths : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun tree =>
    ((List.range (mchgTreeHt tree)).map fun k => (tree, k + 1)).filter fun p =>
      decide (mchgBytes p.1 p.2 < mchgTopBytes)

theorem mchgTruncDepths_length_le : mchgTruncDepths.length ≤ 64 := by decide +kernel

theorem mchgTruncDepths_nodup : mchgTruncDepths.Nodup := by decide +kernel

theorem mchgTruncDepths_ok : ∀ p ∈ mchgTruncDepths,
    p.1 < 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ mchgTreeHt p.1 ∧ mchgBytes p.1 p.2 < mchgTopBytes ∧
      mchgDepthOK (mchgBytes p.1 p.2) (mchgCap p.1 p.2) = true := by
  have h : mchgTruncDepths.all (fun p =>
      decide (p.1 < 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ mchgTreeHt p.1 ∧ mchgBytes p.1 p.2 < mchgTopBytes) &&
        mchgDepthOK (mchgBytes p.1 p.2) (mchgCap p.1 p.2)) = true := by decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2, h1.2⟩

theorem mem_mchgTruncDepths {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree)
    (hlt : mchgBytes tree d < mchgTopBytes) : (tree, d) ∈ mchgTruncDepths := by
  unfold mchgTruncDepths
  rw [List.mem_flatMap]
  refine ⟨tree, List.mem_range.mpr ht, ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by ext <;> dsimp <;> omega⟩,
    decide_eq_true hlt⟩

/-- MCHG multi-collision bad event across all 40 truncated depths: `≥ C(tree, d)` distinct hit nodes. -/
def BadMchg (L : Log) : Prop :=
  ∃ p ∈ mchgTruncDepths, mchgCap p.1 p.2 ≤ mchgNodeHits p.1 p.2 L

theorem not_badMchg_nil : ¬ BadMchg [] := by
  rintro ⟨p, hp, hge⟩
  rw [mchgNodeHits_nil] at hge
  have hok := (mchgTruncDepths_ok p hp).2.2.2.2
  have hlt := (mchgTruncDepths_ok p hp).2.2.2.1
  unfold mchgDepthOK at hok
  have hne : (mchgBytes p.1 p.2 == mchgTopBytes) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
  omega

theorem badMchg_mono {L suffix : Log} (h : BadMchg L) : BadMchg (L ++ suffix) := by
  obtain ⟨p, hp, hge⟩ := h
  exact ⟨p, hp, hge.trans (mchgNodeHits_mono p.1 p.2)⟩

/-! ### Supporting-tangent potential `H_C` for `PHI-DISJ-E1` (`sumHMchg`) -/

private theorem one_sub_pow_mul_one_add_le_one (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : ℕ, (1 - t) ^ m * (1 + (m : ℝ) * t) ≤ 1
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_pow_mul_one_add_le_one t ht0 ht1 m
    have hpow : 0 ≤ (1 - t) ^ m := pow_nonneg (by linarith) m
    have hstep : (1 - t) * (1 + ((m + 1 : ℕ) : ℝ) * t) ≤ 1 + (m : ℝ) * t := by
      push_cast; nlinarith [sq_nonneg t]
    calc (1 - t) ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * t)
        = (1 - t) ^ m * ((1 - t) * (1 + ((m + 1 : ℕ) : ℝ) * t)) := by rw [pow_succ]; ring
      _ ≤ (1 - t) ^ m * (1 + (m : ℝ) * t) := mul_le_mul_of_nonneg_left hstep hpow
      _ ≤ 1 := ih

private theorem tangent_phiDisj (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ C : ℕ, 1 ≤ C → 1 - (C : ℝ) * t ≤ (1 - t) ^ (2 * C - 1) * (1 + ((C - 1 : ℕ) : ℝ) * t)
  | 0, h => by omega
  | 1, _ => by simp
  | C + 2, _ => by
    have ih := tangent_phiDisj t ht0 ht1 (C + 1) (by omega)
    have h1 := one_sub_pow_mul_one_add_le_one t ht0 ht1 (2 * (C + 1) - 1)
    have hpow : 0 ≤ (1 - t) ^ (2 * (C + 1) - 1) := pow_nonneg (by linarith) _
    have heq2 : 2 * (C + 2) - 1 = (2 * (C + 1) - 1) + 2 := by omega
    have hc1 : (((2 * (C + 1) - 1 : ℕ) : ℝ)) = 2 * (C : ℝ) + 1 := by
      have : 2 * (C + 1) - 1 = 2 * C + 1 := by omega
      rw [this]; push_cast; ring
    have hsub : 1 + (2 * (C : ℝ) + 1) * t - ((C : ℝ) + 1) * t ^ 2 ≤ 1 + (((2 * (C + 1) - 1 : ℕ) : ℝ)) * t := by
      rw [hc1]; nlinarith [sq_nonneg t]
    have hbd : (1 - t) ^ (2 * (C + 1) - 1) * (1 + (2 * (C : ℝ) + 1) * t - ((C : ℝ) + 1) * t ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsub hpow).trans h1
    have hdiff : (1 - t) ^ (2 * (C + 2) - 1) * (1 + (((C + 2) - 1 : ℕ) : ℝ) * t) =
        (1 - t) ^ (2 * (C + 1) - 1) * (1 + (((C + 1) - 1 : ℕ) : ℝ) * t) -
          t * ((1 - t) ^ (2 * (C + 1) - 1) * (1 + (2 * (C : ℝ) + 1) * t - ((C : ℝ) + 1) * t ^ 2)) := by
      rw [heq2, pow_add]
      have hC1 : C + 2 - 1 = C + 1 := by omega
      have hC0 : C + 1 - 1 = C := by omega
      rw [hC1, hC0]; push_cast; ring
    rw [hdiff]
    have htbd : t * ((1 - t) ^ (2 * (C + 1) - 1) * (1 + (2 * (C : ℝ) + 1) * t - ((C : ℝ) + 1) * t ^ 2)) ≤ t := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hbd ht0
    push_cast at ih ⊢
    linarith

-- Bernoulli's inequality controls both sides after splitting each
-- factor into A parts. This uses the same 33/32 base as the tail bound.
private theorem pow_le_chernoff_base {M A : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (bound : 33 * M * x ≤ (A : ℝ)) :
    (1 + x) ^ M ≤ ((33 : ℝ) / 32) ^ A := by
  by_cases hm : M = 0
  · rw [hm,pow_zero]
    exact one_le_pow₀ (by norm_num)
  have m1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  by_cases ha : A = 0
  · rw [ha,Nat.cast_zero] at bound
    have x0 : x = 0 := by nlinarith
    simp [ha,x0]
  have ap : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  let y := x / A
  have yp : 0 ≤ y := div_nonneg hx ap.le
  have my : M * y ≤ (1 : ℝ) / 33 := by
    unfold y
    rw [← mul_div_assoc,div_le_div_iff₀ ap (by norm_num)]
    linarith
  have small : y ≤ 1 := by nlinarith
  have split : 1 + x ≤ (1 + y) ^ A := by
    have h := one_add_mul_le_pow (show -2 ≤ y by linarith) A
    rwa [show (A : ℝ) * y = x from mul_div_cancel₀ _ ap.ne'] at h
  have low : (32 : ℝ) / 33 ≤ (1 - y) ^ M := by
    have h := one_add_mul_le_pow (show -2 ≤ -y by linarith) M
    rw [← sub_eq_add_neg] at h
    linarith
  have part : (1 + y) ^ M ≤ (33 : ℝ) / 32 := by
    have sq : (1 + y) * (1 - y) ≤ 1 := by nlinarith [sq_nonneg y]
    have h := mul_le_mul_of_nonneg_left low (show 0 ≤ (1 + y) ^ M by positivity)
    rw [← mul_pow] at h
    have upper := pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr small)) sq (n := M)
    linarith
  calc (1 + x) ^ M ≤ ((1 + y) ^ A) ^ M := pow_le_pow_left₀ (by positivity) split M
    _ = ((1 + y) ^ M) ^ A := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ ((33 : ℝ) / 32) ^ A := pow_le_pow_left₀ (by positivity) part A

private theorem one_sub_pow_ge_one_eighth {t : ℝ} {C r : ℕ} (hC : 2 ≤ C) (hr : r < C)
    (ht0 : 0 ≤ t) (htC : (C : ℝ) * t < 1) :
    (1 : ℝ) / 8 ≤ (1 - t) ^ (2 * r) := by
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hCm1 : (0 : ℝ) < ((C - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < C - 1 by omega)
  have ht_le : t ≤ 1 / (C : ℝ) := by rw [le_div_iff₀ hCpos]; linarith
  have h1sub_ge : 1 - 1 / (C : ℝ) ≤ 1 - t := by linarith
  have h1sub_pos : 0 < 1 - 1 / (C : ℝ) := by
    have hC1 : (1 : ℝ) < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
    rw [sub_pos, div_lt_one hCpos]; exact hC1
  have h1sub_le1 : 1 - t ≤ 1 := by linarith
  have h2r_le : 2 * r ≤ 2 * (C - 1) := by omega
  have hmono1 : (1 - t) ^ (2 * (C - 1)) ≤ (1 - t) ^ (2 * r) :=
    pow_le_pow_of_le_one (by linarith) h1sub_le1 h2r_le
  have hmono2 : (1 - 1 / (C : ℝ)) ^ (2 * (C - 1)) ≤ (1 - t) ^ (2 * (C - 1)) :=
    pow_le_pow_left₀ h1sub_pos.le h1sub_ge _
  have hinv_eq : (1 - 1 / (C : ℝ))⁻¹ = 1 + 1 / ((C - 1 : ℕ) : ℝ) := by
    have hc : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
    rw [hc]; field_simp [hCpos.ne', (show (C : ℝ) - 1 ≠ 0 by rw [← hc]; exact hCm1.ne')]
    ring
  have hexp_pow : ((1 - 1 / (C : ℝ))⁻¹) ^ (2 * (C - 1)) ≤ (8 : ℝ) := by
    rw [hinv_eq]
    refine le_trans (pow_le_chernoff_base (A := 66) (by positivity) ?_) (by norm_num)
    push_cast
    field_simp
    norm_num
  have hge8 : (1 : ℝ) / 8 ≤ (1 - 1 / (C : ℝ)) ^ (2 * (C - 1)) := by
    rw [inv_pow] at hexp_pow
    have hp : (0 : ℝ) < (1 - 1 / (C : ℝ)) ^ (2 * (C - 1)) := pow_pos h1sub_pos _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
    rw [inv_le_iff_one_le_mul₀ hp] at hexp_pow
    linarith
  exact hge8.trans (hmono2.trans hmono1)

private theorem mchgDepthOK_unpack {b C : ℕ} (hltTop : b < mchgTopBytes) (hok : mchgDepthOK b C = true) :
    2 ≤ C ∧
    2 ^ (mchgExpMul * C) * 2 ^ 30 ≤ Nat.factorial (2 * C) * 2 ^ (8 * b * C) ∧
    (∀ r < C, 8 * 2 ^ (mchgExpMul * C) * Nat.factorial (2 * r) * 2 ^ (8 * b * r) ≤
      Nat.factorial (2 * C) * 2 ^ (8 * b * C) * 2 ^ (mchgExpMul * r)) ∧
    C * 2 ^ (mchgExpMul * C) * 2 ^ mchgDriftShift ≤
      mchgDeltaU b * (Nat.factorial (2 * C) * 2 ^ (8 * b * C) - 2 ^ (mchgExpMul * C)) := by
  unfold mchgDepthOK at hok
  have hneTop : (b == mchgTopBytes) = false := beq_false_of_ne (by omega)
  simp only [hneTop, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    factNat_eq_factorial] at hok
  obtain ⟨⟨⟨hC2, h30⟩, hall⟩, h43⟩ := hok
  refine ⟨hC2, h30, fun r hr => ?_, h43⟩
  have hr' := List.all_eq_true.mp hall r (List.mem_range.mpr hr)
  simpa [decide_eq_true_eq, factNat_eq_factorial] using hr'

/-- Initial value `g_0(b, r) = psiCoeff (8 * b) r logCapBound 0 = 2^(mchgExpMul * r) / ((2r)! * 2^(8 * b * r))`. -/
noncomputable def psiG0 (b r : ℕ) : ℝ≥0 := psiCoeff (8 * b) r logCapBound 0

private theorem psiG0_eq_num_div_den (b r : ℕ) :
    psiG0 b r = ((2 ^ (mchgExpMul * r) : ℕ) : ℝ≥0) / ((Nat.factorial (2 * r) * 2 ^ (8 * b * r) : ℕ) : ℝ≥0) := by
  unfold psiG0 psiCoeff
  simp only [Nat.sub_zero]
  congr 1
  · have hnat : 2 ^ r * logCapBound ^ (2 * r) = 2 ^ (mchgExpMul * r) := by
      unfold logCapBound
      rw [← pow_mul, ← pow_add]; congr 1
      unfold mchgExpMul; ring
    exact_mod_cast hnat
  · push_cast; rfl

private theorem psiG0_lt_one {b C : ℕ} (hltTop : b < mchgTopBytes) (hok : mchgDepthOK b C = true) :
    psiG0 b C < 1 := by
  obtain ⟨_, h30, _, _⟩ := mchgDepthOK_unpack hltTop hok
  rw [psiG0_eq_num_div_den]
  rw [div_lt_one (by have := Nat.factorial_pos (2 * C); positivity)]
  have hpos : 0 < 2 ^ (mchgExpMul * C) := by positivity
  exact_mod_cast lt_of_lt_of_le (lt_mul_of_one_lt_right hpos (by decide)) h30

open Classical in
/-- Log-evaluated `PHI-DISJ-E1` potential for cell `(tree, d)`. -/
noncomputable def psiCell (tree d : ℕ) (L : Log) : ℝ≥0 :=
  psiDisj (8 * mchgBytes tree d) (mchgCap tree d - mchgNodeHits tree d L)
    (logCapBound - mchgPairCount tree d L)
    ((Finset.range (2 ^ d)) \ mchgHitNodes tree d L)
    (fun j => (mchgNodePool tree d j L : ℝ≥0))

theorem psiCell_nil (tree d : ℕ) : psiCell tree d [] = psiG0 (mchgBytes tree d) (mchgCap tree d) := by
  unfold psiCell psiDisj psiG0
  simp only [mchgNodeHits_nil, Nat.sub_zero, mchgPairCount_nil, mchgHitNodes_nil, Finset.sdiff_empty,
    mchgNodePool_nil, Nat.cast_zero]
  rw [Finset.sum_range_succ']
  have hz : ∀ a ∈ Finset.range (mchgCap tree d),
      esym (Finset.range (2 ^ d)) (fun _ => 0) (a + 1) * psiCoeff (8 * mchgBytes tree d) (mchgCap tree d) logCapBound (a + 1) = 0 := by
    intro a _
    suffices esym (Finset.range (2 ^ d)) (fun _ => 0) (a + 1) = 0 by rw [this, zero_mul]
    unfold esym
    refine Finset.sum_eq_zero fun T hT => ?_
    have hcard : T.card = a + 1 := (Finset.mem_powersetCard.mp hT).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact Finset.prod_eq_zero hx rfl
  rw [Finset.sum_eq_zero hz, zero_add, esym_zero, one_mul]

open Classical in
private theorem psiCell_ge_tangent {tree d : ℕ} {L : Log} (hp : (tree, d) ∈ mchgTruncDepths)
    (hs : mchgPairCount tree d L ≤ logCapBound) :
    psiG0 (mchgBytes tree d) (mchgCap tree d) *
        (1 - (mchgCap tree d : ℝ≥0) * (mchgPairCount tree d L : ℝ≥0) / (logCapBound : ℝ≥0)) ≤
      psiCell tree d L := by
  have hok := mchgTruncDepths_ok (tree, d) hp
  obtain ⟨hC2, h30, hr8, _⟩ := mchgDepthOK_unpack hok.2.2.2.1 hok.2.2.2.2
  set b := mchgBytes tree d
  set C := mchgCap tree d
  set k := mchgNodeHits tree d L
  set s := mchgPairCount tree d L
  set u := logCapBound - s
  set S := (Finset.range (2 ^ d)) \ mchgHitNodes tree d L
  set p : ℕ → ℝ≥0 := fun j => (mchgNodePool tree d j L : ℝ≥0)
  have hg0_lt : psiG0 b C < 1 := psiG0_lt_one hok.2.2.2.1 hok.2.2.2.2
  by_cases h1le : 1 ≤ (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)
  · rw [tsub_eq_zero_of_le h1le, mul_zero]; exact bot_le
  · push Not at h1le
    by_cases hkC : C ≤ k
    · have hr0 : C - k = 0 := by omega
      have h1 : psiCell tree d L = 1 := by unfold psiCell; change psiDisj _ (C - k) _ _ _ = 1; rw [hr0, psiDisj_zero_r]
      rw [h1]
      calc psiG0 b C * (1 - _) ≤ psiG0 b C * 1 := mul_le_mul_of_nonneg_left tsub_le_self bot_le
        _ ≤ 1 := by rw [mul_one]; exact hg0_lt.le
    · push Not at hkC
      set t : ℝ := (s : ℝ) / (logCapBound : ℝ)
      have hlogpos : (0 : ℝ) < (logCapBound : ℝ) := by unfold logCapBound; positivity
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg s) hlogpos.le
      have ht1 : t ≤ 1 := (div_le_one hlogpos).mpr (by exact_mod_cast hs)
      have hCt1 : (C : ℝ) * t < 1 := by
        have : (((C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0) : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h1le
        simpa [t, mul_div_assoc] using this
      have huR : (u : ℝ) / (logCapBound : ℝ) = 1 - t := by
        have : (u : ℝ) = (logCapBound : ℝ) - (s : ℝ) := Nat.cast_sub hs
        rw [this, sub_div, div_self hlogpos.ne']
      by_cases hk0 : k = 0
      · -- `k = 0`: keep `a = 0` and `a = 1` terms of `psiDisj`
        have hhit_empty : mchgHitNodes tree d L = ∅ := Finset.card_eq_zero.mp hk0
        have hS_eq : S = Finset.range (2 ^ d) := by simp [S, hhit_empty]
        have he1_ge : (s : ℝ≥0) ≤ esym S p 1 := by
          rw [esym_one, hS_eq]
          have hle := mchgPairCount_le_sum_nodePool (tree := tree) hok.2.1 L
          simpa [p, s] using (Nat.cast_le (α := ℝ≥0).mpr hle)
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (C - k + 1) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [Finset.mem_range]; omega
        have hge2 : esym S p 0 * psiCoeff (8 * b) C u 0 + esym S p 1 * psiCoeff (8 * b) C u 1 ≤ psiCell tree d L := by
          unfold psiCell
          change _ ≤ psiDisj (8 * b) (C - k) u S p
          rw [hk0, Nat.sub_zero]
          have hsum2 : ∑ a ∈ ({0, 1} : Finset ℕ), esym S p a * psiCoeff (8 * b) C u a =
              esym S p 0 * psiCoeff (8 * b) C u 0 + esym S p 1 * psiCoeff (8 * b) C u 1 := by
            rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
          rw [← hsum2]
          exact Finset.sum_le_sum_of_subset (by simpa [hk0] using hsub)
        refine le_trans ?_ hge2
        rw [esym_zero, one_mul]
        refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right he1_ge bot_le))
        rw [← NNReal.coe_le_coe]
        rw [NNReal.coe_mul, NNReal.coe_sub h1le.le, NNReal.coe_one, NNReal.coe_div, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_natCast]
        have h0_eq : ((psiCoeff (8 * b) C u 0 : ℝ≥0) : ℝ) = ((psiG0 b C : ℝ≥0) : ℝ) * (1 - t) ^ (2 * C) := by
          unfold psiG0 psiCoeff
          simp only [Nat.sub_zero, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
            NNReal.coe_ofNat]
          rw [← huR, div_pow]
          have hlp : (logCapBound : ℝ) ^ (2 * C) ≠ 0 := pow_ne_zero _ hlogpos.ne'
          field_simp [hlp]
        have h1_eq : ((s : ℝ≥0) : ℝ) * ((psiCoeff (8 * b) C u 1 : ℝ≥0) : ℝ) =
            ((psiG0 b C : ℝ≥0) : ℝ) * ((C : ℝ) * t * (1 - t) ^ (2 * C - 1)) := by
          unfold psiG0 psiCoeff
          simp only [Nat.sub_zero, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
            NNReal.coe_ofNat]
          rw [← huR, div_pow]
          have hCeq : C = (C - 1) + 1 := by omega
          have h2Ceq : 2 * C = (2 * C - 1) + 1 := by omega
          have hfac : (Nat.factorial (2 * C) : ℝ) = (2 * (C : ℝ)) * (Nat.factorial (2 * C - 1) : ℝ) := by
            conv_lhs => rw [h2Ceq, Nat.factorial_succ]
            push_cast
            have : ((2 * C - 1 : ℕ) : ℝ) + 1 = 2 * (C : ℝ) := by
              have h1 : 2 * C - 1 + 1 = 2 * C := by omega
              exact_mod_cast h1
            rw [this]
          have hpow2 : (2 : ℝ) ^ C = 2 * (2 : ℝ) ^ (C - 1) := by conv_lhs => rw [hCeq, pow_succ']
          have hpowL : (logCapBound : ℝ) ^ (2 * C) = (logCapBound : ℝ) * (logCapBound : ℝ) ^ (2 * C - 1) := by
            conv_lhs => rw [h2Ceq, pow_succ']
          have hf0 : (Nat.factorial (2 * C - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have h2B0 : (2 : ℝ) ^ (8 * b * C) ≠ 0 := by positivity
          have hlp0 : (logCapBound : ℝ) ^ (2 * C - 1) ≠ 0 := pow_ne_zero _ hlogpos.ne'
          have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
          rw [hfac, hpow2, hpowL]
          dsimp only [t]
          field_simp [hf0, h2B0, hlp0, hlogpos.ne', hC0]
        rw [NNReal.coe_add, NNReal.coe_mul, h0_eq, h1_eq, ← mul_add]
        have hC_cast : ((C : ℝ) * (s : ℝ) / (logCapBound : ℝ)) = (C : ℝ) * t := by dsimp [t]; ring
        rw [hC_cast]
        refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        have hfac_rhs : (1 - t) ^ (2 * C) + (C : ℝ) * t * (1 - t) ^ (2 * C - 1) =
            (1 - t) ^ (2 * C - 1) * (1 + ((C - 1 : ℕ) : ℝ) * t) := by
          have h2Ceq : 2 * C = (2 * C - 1) + 1 := by omega
          have hC1 : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          conv_lhs => arg 1; rw [h2Ceq, pow_succ]
          rw [hC1]; ring
        rw [hfac_rhs]
        exact tangent_phiDisj t ht0 ht1 C (by omega)
      · -- `1 ≤ k < C`: keep `a = 0` term, giving `g_0(r) * (1 - t)^(2r) ≥ g_0(r) / 8 ≥ g_0(C)`
        set r := C - k
        have hr_lt : r < C := by omega
        have hge0 : psiCoeff (8 * b) r u 0 ≤ psiCell tree d L := by
          unfold psiCell
          change _ ≤ psiDisj (8 * b) r u S p
          have h0mem : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          have h1 := Finset.single_le_sum (f := fun a => esym S p a * psiCoeff (8 * b) r u a)
            (fun _ _ => zero_le) h0mem
          simpa [esym_zero, psiDisj] using h1
        refine le_trans ?_ hge0
        rw [← NNReal.coe_le_coe]
        have h0_eq : ((psiCoeff (8 * b) r u 0 : ℝ≥0) : ℝ) = ((psiG0 b r : ℝ≥0) : ℝ) * (1 - t) ^ (2 * r) := by
          unfold psiG0 psiCoeff
          simp only [Nat.sub_zero, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
            NNReal.coe_ofNat]
          rw [← huR, div_pow]
          have hlp : (logCapBound : ℝ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hlogpos.ne'
          field_simp [hlp]
        rw [h0_eq]
        have h8 : 8 * ((psiG0 b C : ℝ≥0) : ℝ) ≤ ((psiG0 b r : ℝ≥0) : ℝ) := by
          rw [psiG0_eq_num_div_den, psiG0_eq_num_div_den]
          push_cast
          have hdC : (0 : ℝ) < (Nat.factorial (2 * C) : ℝ) * (2 : ℝ) ^ (8 * b * C) := by
            have := Nat.factorial_pos (2 * C); positivity
          have hdr : (0 : ℝ) < (Nat.factorial (2 * r) : ℝ) * (2 : ℝ) ^ (8 * b * r) := by
            have := Nat.factorial_pos (2 * r); positivity
          rw [mul_div_assoc', div_le_div_iff₀ hdC hdr]
          have hnat := hr8 r hr_lt
          have hR : (8 : ℝ) * (2 : ℝ) ^ (mchgExpMul * C) * ((Nat.factorial (2 * r) : ℝ) * (2 : ℝ) ^ (8 * b * r)) ≤
              ((Nat.factorial (2 * C) : ℝ) * (2 : ℝ) ^ (8 * b * C)) * (2 : ℝ) ^ (mchgExpMul * r) := by
            exact_mod_cast (by simpa [mul_assoc] using hnat)
          linarith
        have hpow8 := one_sub_pow_ge_one_eighth hC2 hr_lt ht0 hCt1
        calc ((psiG0 b C * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)) : ℝ≥0) : ℝ)
            ≤ ((psiG0 b C : ℝ≥0) : ℝ) := by
              have : psiG0 b C * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)) ≤ psiG0 b C * 1 :=
                mul_le_mul_of_nonneg_left tsub_le_self bot_le
              simpa [mul_one] using (NNReal.coe_le_coe.mpr this)
          _ ≤ ((psiG0 b r : ℝ≥0) : ℝ) * ((1 : ℝ) / 8) := by linarith
          _ ≤ ((psiG0 b r : ℝ≥0) : ℝ) * (1 - t) ^ (2 * r) :=
              mul_le_mul_of_nonneg_left hpow8 (NNReal.coe_nonneg _)

private theorem hMchg_drift_le {b C : ℕ} (hltTop : b < mchgTopBytes) (hok : mchgDepthOK b C = true) :
    (psiG0 b C * (C : ℝ≥0) / (logCapBound : ℝ≥0)) / (1 - psiG0 b C) ≤
      (mchgDeltaU b : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  obtain ⟨_, h30, _, h43⟩ := mchgDepthOK_unpack hltTop hok
  set num : ℕ := 2 ^ (mchgExpMul * C)
  set den : ℕ := Nat.factorial (2 * C) * 2 ^ (8 * b * C)
  have hnum_lt_den : num < den := by
    have hpos : 0 < num := by positivity
    omega
  have hg0_eq : psiG0 b C = (num : ℝ≥0) / (den : ℝ≥0) := psiG0_eq_num_div_den b C
  have hden_pos : (0 : ℝ≥0) < (den : ℝ≥0) := by exact_mod_cast (show 0 < den by omega)
  have h1sub : (1 : ℝ≥0) - psiG0 b C = ((den - num : ℕ) : ℝ≥0) / (den : ℝ≥0) := by
    rw [hg0_eq, ← NNReal.coe_inj, NNReal.coe_sub (by rw [div_le_one hden_pos]; exact_mod_cast hnum_lt_den.le),
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      NNReal.coe_natCast, Nat.cast_sub hnum_lt_den.le]
    have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast (show den ≠ 0 by omega)
    field_simp [hdenR]
  rw [h1sub, hg0_eq, ← NNReal.coe_le_coe]
  push_cast
  have hlog_eq : (logCapBound : ℝ) = (2 : ℝ) ^ logCapBits := by unfold logCapBound; push_cast; rfl
  rw [hlog_eq]
  have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast (show den ≠ 0 by omega)
  have hsub_ne : ((den - num : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show den - num ≠ 0 by omega)
  have h43R : (C : ℝ) * (num : ℝ) * (2 : ℝ) ^ mchgDriftShift ≤ (mchgDeltaU b : ℝ) * ((den - num : ℕ) : ℝ) := by
    exact_mod_cast h43
  have hpow139 : (2 : ℝ) ^ 139 = (2 : ℝ) ^ logCapBits * (2 : ℝ) ^ mchgDriftShift := by
    rw [← pow_add, show logCapBits + mchgDriftShift = 139 by unfold mchgDriftShift logCapBits; omega]
  rw [inv_pow]
  field_simp [hden_ne, hsub_ne]
  rw [div_le_iff₀ (by
    rw [NNReal.coe_sub (by exact_mod_cast hnum_lt_den.le), NNReal.coe_natCast, NNReal.coe_natCast]
    have : (num : ℝ) < (den : ℝ) := by exact_mod_cast hnum_lt_den
    linarith)]
  rw [NNReal.coe_sub (by exact_mod_cast hnum_lt_den.le), NNReal.coe_natCast, NNReal.coe_natCast]
  rw [Nat.cast_sub hnum_lt_den.le] at h43R
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ logCapBits := by positivity
  have hgoal : (num : ℝ) * (C : ℝ) * ((2 : ℝ) ^ logCapBits * (2 : ℝ) ^ mchgDriftShift) ≤
      (mchgDeltaU b : ℝ) * (2 : ℝ) ^ logCapBits * ((den : ℝ) - (num : ℝ)) := by
    nlinarith
  rw [hpow139]; linarith

open Classical in
/-- Scaled supporting-tangent potential cell `H_C(L) = (Ψ(L) - g_0·(1 - C·s/n)) / (1 - g_0)`. -/
noncomputable def hMchgCell (tree d : ℕ) (L : Log) : ℝ≥0 :=
  let b := mchgBytes tree d
  let C := mchgCap tree d
  let g0 := psiG0 b C
  let s := mchgPairCount tree d L
  (psiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0)

theorem hMchgCell_nil (tree d : ℕ) : hMchgCell tree d [] = 0 := by
  unfold hMchgCell
  simp [psiCell_nil, mchgPairCount_nil]

theorem hMchgCell_ge_one {tree d : ℕ} {L : Log} (hp : (tree, d) ∈ mchgTruncDepths)
    (hk : mchgCap tree d ≤ mchgNodeHits tree d L) : 1 ≤ hMchgCell tree d L := by
  have hok := mchgTruncDepths_ok (tree, d) hp
  have hg0_lt : psiG0 (mchgBytes tree d) (mchgCap tree d) < 1 :=
    psiG0_lt_one hok.2.2.2.1 hok.2.2.2.2
  have h1sub_pos : (0 : ℝ≥0) < 1 - psiG0 (mchgBytes tree d) (mchgCap tree d) :=
    tsub_pos_of_lt hg0_lt
  unfold hMchgCell
  dsimp only
  have hpsi1 : psiCell tree d L = 1 := by
    unfold psiCell
    have hr0 : mchgCap tree d - mchgNodeHits tree d L = 0 := by omega
    rw [hr0, psiDisj_zero_r]
  rw [hpsi1, one_le_div h1sub_pos]
  refine tsub_le_tsub_left ?_ 1
  calc psiG0 (mchgBytes tree d) (mchgCap tree d) * (1 - _)
      ≤ psiG0 (mchgBytes tree d) (mchgCap tree d) * 1 :=
        mul_le_mul_of_nonneg_left tsub_le_self bot_le
    _ = psiG0 (mchgBytes tree d) (mchgCap tree d) := mul_one _

private theorem mchgDeltaAt_eq_of_mem {tree d : ℕ} (hp : (tree, d) ∈ mchgTruncDepths) :
    mchgDeltaAt tree d = mchgDeltaU (mchgBytes tree d) := by
  have hok := mchgTruncDepths_ok (tree, d) hp
  unfold mchgDeltaAt; dsimp only
  have hH : (levels.getD tree (0, 0, 0, 0, [])).1 + (levels.getD tree (0, 0, 0, 0, [])).2.1 = mchgTreeHt tree := by
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hH, ite_eq_left ⟨hok.2.1, hok.2.2.1⟩]

private theorem baseline_step_le (g0 C : ℝ≥0) (s : ℕ) :
    g0 * (1 - C * (s : ℝ≥0) / (logCapBound : ℝ≥0)) ≤
      g0 * (1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + g0 * C / (logCapBound : ℝ≥0) := by
  have h1 : (1 : ℝ≥0) - C * (s : ℝ≥0) / (logCapBound : ℝ≥0) ≤
      (1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + C / (logCapBound : ℝ≥0) := by
    rw [tsub_le_iff_right]
    have hadd : C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0) =
        C / (logCapBound : ℝ≥0) + C * (s : ℝ≥0) / (logCapBound : ℝ≥0) := by
      push_cast; ring
    rw [add_assoc, ← hadd]
    exact le_tsub_add
  calc g0 * (1 - C * (s : ℝ≥0) / (logCapBound : ℝ≥0))
      ≤ g0 * ((1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + C / (logCapBound : ℝ≥0)) :=
        mul_le_mul_of_nonneg_left h1 bot_le
    _ = g0 * (1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + g0 * C / (logCapBound : ℝ≥0) := by ring

open Classical in
theorem hMchgCell_step_parent {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hp : (tree, d) ∈ mchgTruncDepths) (hl : L.length < logCap)
    (hm : ∃ j_p bw, mchgMeta q = some (true, tree, d - 1, j_p, bw)) :
    hMchgCell tree d (L ++ [(q, a)]) ≤ hMchgCell tree d L + (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  obtain ⟨j_p, bw, hmq⟩ := hm
  have hok := mchgTruncDepths_ok (tree, d) hp
  set b := mchgBytes tree d
  set C := mchgCap tree d
  set g0 := psiG0 b C
  set s := mchgPairCount tree d L
  have hs_lt : s < logCapBound := lt_of_lt_of_le (lt_of_le_of_lt (mchgPairCount_le_length hok.2.1 L) hl) logCap_le_bound
  have hnohit : ∀ j, ¬ isMchgHitAtNode L tree d j q a := by
    rintro j ⟨_, hmq', _⟩
    rw [hmq, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq'
    have := hok.2.1; omega
  have hnodes : mchgHitNodes tree d (L ++ [(q, a)]) = mchgHitNodes tree d L :=
    mchgHitNodes_snoc_nohit hnohit
  have hpair : mchgPairCount tree d (L ++ [(q, a)]) = s + 1 := by
    rw [mchgPairCount_snoc hok.2.1, hmq]; dsimp only
    have hne : ¬ (tree = tree ∧ d - 1 = d) := by have := hok.2.1; omega
    rw [if_neg hne, if_pos ⟨rfl, rfl, rfl⟩]
  have hpool : ∀ j, (mchgNodePool tree d j (L ++ [(q, a)]) : ℝ≥0) =
      Function.update (Function.update (fun j' => (mchgNodePool tree d j' L : ℝ≥0))
        (2 * j_p) ((mchgNodePool tree d (2 * j_p) L : ℝ≥0) + 1))
        (2 * j_p + 1) ((mchgNodePool tree d (2 * j_p + 1) L : ℝ≥0) + 1) j := by
    intro j
    rw [mchgNodePool_snoc hok.2.1, hmq]; dsimp only
    have hne1 : ¬ (tree = tree ∧ d - 1 = d ∧ j_p = j) := by have := hok.2.1; omega
    rw [if_neg hne1]
    by_cases h2 : j = 2 * j_p + 1
    · subst h2
      rw [if_pos ⟨rfl, rfl, rfl, by omega⟩, Function.update_self]; push_cast; rfl
    · rw [Function.update_of_ne h2]
      by_cases h1 : j = 2 * j_p
      · subst h1
        rw [if_pos ⟨rfl, rfl, rfl, by omega⟩, Function.update_self]; push_cast; rfl
      · rw [Function.update_of_ne h1, if_neg (by intro ⟨_, _, _, hd⟩; omega), add_zero]
  have hpsi_le : psiCell tree d (L ++ [(q, a)]) ≤ psiCell tree d L := by
    unfold psiCell
    simp only [mchgNodeHits, hnodes, hpair]
    have hu_eq : logCapBound - s = (logCapBound - (s + 1)) + 1 := by omega
    rw [hu_eq]
    rw [psiDisj_congr (fun j _ => hpool j)]
    exact psiDisj_step_parent _ (by omega : 2 * j_p ≠ 2 * j_p + 1) _
  have hnum : psiCell tree d (L ++ [(q, a)]) - g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) ≤
      (psiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0) := by
    rw [tsub_le_iff_right]
    calc psiCell tree d (L ++ [(q, a)])
        ≤ psiCell tree d L := hpsi_le
      _ ≤ (psiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) +
            g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)) := le_tsub_add
      _ ≤ (psiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) +
            (g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) :=
          add_le_add le_rfl (baseline_step_le g0 (C : ℝ≥0) s)
      _ = _ := by ring
  unfold hMchgCell
  dsimp only
  rw [hpair]
  calc (psiCell tree d (L ++ [(q, a)]) - g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0)
      ≤ ((psiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) +
          g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) / (1 - g0) := div_le_div_of_nonneg_right hnum bot_le
    _ = (psiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0) +
          (g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) / (1 - g0) := add_div _ _ _
    _ ≤ (psiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0) +
          (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
        rw [mchgDeltaAt_eq_of_mem hp]
        exact add_le_add le_rfl (hMchg_drift_le hok.2.2.2.1 hok.2.2.2.2)

open Classical in
theorem hMchgCell_step_self {tree d : ℕ} {L : Log} {q : ByteArray}
    (hp : (tree, d) ∈ mchgTruncDepths) (hl : L.length < logCap)
    (hm : ∃ isInt j bw, mchgMeta q = some (isInt, tree, d, j, bw)) :
    ∑ a : Digest, hMchgCell tree d (L ++ [(q, a)]) ≤
      (hMchgCell tree d L + (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  obtain ⟨isInt, j, bw, hmq⟩ := hm
  have hok := mchgTruncDepths_ok (tree, d) hp
  have hb := mchgMeta_bounds hmq
  have hj_lt : j < 2 ^ d := hb.2.2.1
  set b := mchgBytes tree d
  set C := mchgCap tree d
  set k := mchgNodeHits tree d L
  set s := mchgPairCount tree d L
  set u' := logCapBound - (s + 1)
  set g0 := psiG0 b C
  set B0 : ℝ≥0 := g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))
  set B1 : ℝ≥0 := g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0))
  have hs_lt : s < logCapBound := lt_of_lt_of_le (lt_of_le_of_lt (mchgPairCount_le_length hok.2.1 L) hl) logCap_le_bound
  have hu_eq : logCapBound - s = u' + 1 := by omega
  have hpair : ∀ a, mchgPairCount tree d (L ++ [(q, a)]) = s + 1 := fun a => by
    rw [mchgPairCount_snoc hok.2.1, hmq]; simp [s]
  have hbw_ge : 23 ≤ b := (mchgBytes_range hok.1 hok.2.2.1).1
  have hbw_le : b ≤ 32 := (mchgBytes_range hok.1 hok.2.2.1).2
  have hpool : ∀ a j', (mchgNodePool tree d j' (L ++ [(q, a)]) : ℝ≥0) =
      Function.update (fun x => (mchgNodePool tree d x L : ℝ≥0)) j ((mchgNodePool tree d j L : ℝ≥0) + 1) j' := by
    intro a j'
    rw [mchgNodePool_snoc hok.2.1, hmq]; dsimp only
    by_cases hje : j' = j
    · subst hje; rw [if_pos ⟨rfl, rfl, rfl⟩, Function.update_self]; push_cast; rfl
    · have hne1 : ¬ (tree = tree ∧ d = d ∧ j = j') := fun h => hje h.2.2.symm
      have hne2 : ¬ (isInt = true ∧ tree = tree ∧ d = d - 1 ∧ j = j' / 2) := by have := hok.2.1; omega
      rw [if_neg hne1, if_neg hne2, add_zero, Function.update_of_ne hje]
  have hsum_psi : ∑ a : Digest, psiCell tree d (L ++ [(q, a)]) ≤ psiCell tree d L * 2 ^ 256 := by
    by_cases hdone : C ≤ k
    · have h1 : psiCell tree d L = 1 := by
        unfold psiCell; have hr0 : C - k = 0 := by omega
        change psiDisj _ (C - k) _ _ _ = 1; rw [hr0, psiDisj_zero_r]
      have h2 : ∀ a, psiCell tree d (L ++ [(q, a)]) = 1 := fun a => by
        unfold psiCell
        have hge : C ≤ mchgNodeHits tree d (L ++ [(q, a)]) := hdone.trans (mchgNodeHits_mono tree d)
        have hr0 : C - mchgNodeHits tree d (L ++ [(q, a)]) = 0 := by omega
        change psiDisj _ (C - mchgNodeHits tree d (L ++ [(q, a)])) _ _ _ = 1; rw [hr0, psiDisj_zero_r]
      simp_rw [h2]; rw [h1, one_mul, Finset.sum_const, Finset.card_univ, fintype_card_digest,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · push Not at hdone
      set S := (Finset.range (2 ^ d)) \ mchgHitNodes tree d L
      set p : ℕ → ℝ≥0 := fun x => (mchgNodePool tree d x L : ℝ≥0)
      by_cases hjm : j ∈ mchgHitNodes tree d L
      · -- `j` was already hit: `mchgHitNodes` is unchanged and `j ∉ S`, so only `u → u - 1`
        have heach : ∀ a : Digest, psiCell tree d (L ++ [(q, a)]) ≤ psiCell tree d L := fun a => by
          have hnodes : mchgHitNodes tree d (L ++ [(q, a)]) = mchgHitNodes tree d L := by
            by_cases hh : isMchgHitAtNode L tree d j q a
            · rw [mchgHitNodes_snoc_hit hj_lt hh, Finset.insert_eq_of_mem hjm]
            · refine mchgHitNodes_snoc_nohit fun j' hj' => ?_
              rcases hj' with ⟨isInt', hmq', hmem'⟩
              have hmq_eq := hmq'.symm.trans hmq
              simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
              obtain ⟨_, _, _, rfl, _⟩ := hmq_eq
              exact hh ⟨isInt', hmq', hmem'⟩
          have hnh : mchgNodeHits tree d (L ++ [(q, a)]) = mchgNodeHits tree d L := by
            unfold mchgNodeHits; rw [hnodes]
          have hcongr : psiDisj (8 * b) (C - k) u' S (fun x => (mchgNodePool tree d x (L ++ [(q, a)]) : ℝ≥0)) =
              psiDisj (8 * b) (C - k) u' S p := by
            refine psiDisj_congr fun x hx => ?_
            rw [hpool a x]
            exact Function.update_of_ne (f := p) (fun h : x = j => (Finset.mem_sdiff.mp hx).2 (h ▸ hjm)) _
          unfold psiCell
          rw [hnh, hnodes, hpair a]
          change psiDisj (8 * b) (C - k) u' S (fun x => (mchgNodePool tree d x (L ++ [(q, a)]) : ℝ≥0)) ≤
            psiDisj (8 * b) (C - k) (logCapBound - s) S p
          rw [hcongr]
          exact psiDisj_mono_u (by omega) S p
        calc ∑ a : Digest, psiCell tree d (L ++ [(q, a)])
            ≤ ∑ _a : Digest, psiCell tree d L := Finset.sum_le_sum fun a _ => heach a
          _ = psiCell tree d L * 2 ^ 256 := by
              rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                Nat.cast_pow, Nat.cast_ofNat]
      · -- `j` is NOT yet hit (`j ∈ S`): split by `isMchgHitAtNode L tree d j q a`
        have hjS : j ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj_lt, hjm⟩
        set hit : Digest → Prop := fun a => isMchgHitAtNode L tree d j q a
        have hval : ∀ a : Digest, psiCell tree d (L ++ [(q, a)]) ≤
            (if hit a then psiDisj (8 * b) (C - k - 1) u' (S.erase j) p else 0) +
              psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) := fun a => by
          by_cases hh : hit a
          · rw [ite_eq_left hh]
            have hnodes : mchgHitNodes tree d (L ++ [(q, a)]) = insert j (mchgHitNodes tree d L) :=
              mchgHitNodes_snoc_hit hj_lt hh
            have hcard_ins : mchgNodeHits tree d (L ++ [(q, a)]) = k + 1 := by
              unfold mchgNodeHits; rw [hnodes, Finset.card_insert_of_notMem hjm]; rfl
            have hsdiff : (Finset.range (2 ^ d)) \ insert j (mchgHitNodes tree d L) = S.erase j := by
              ext x; simp [S]; tauto
            have hpsi_eq : psiCell tree d (L ++ [(q, a)]) = psiDisj (8 * b) (C - k - 1) u' (S.erase j) p := by
              unfold psiCell
              rw [hcard_ins, hnodes, hsdiff, hpair a]
              have hr_sub : C - (k + 1) = C - k - 1 := by omega
              change psiDisj (8 * b) (C - (k + 1)) u' (S.erase j) _ = _
              rw [hr_sub]
              exact psiDisj_congr fun x hx => by
                rw [hpool a x]
                exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
            rw [hpsi_eq]; exact le_self_add
          · rw [ite_eq_right hh, zero_add]
            have hnodes : mchgHitNodes tree d (L ++ [(q, a)]) = mchgHitNodes tree d L := by
              refine mchgHitNodes_snoc_nohit fun j' hj' => ?_
              rcases hj' with ⟨isInt', hmq', hmem'⟩
              have hmq_eq := hmq'.symm.trans hmq
              simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
              obtain ⟨_, _, _, rfl, _⟩ := hmq_eq
              exact hh ⟨isInt', hmq', hmem'⟩
            have hnh : mchgNodeHits tree d (L ++ [(q, a)]) = k := by
              unfold mchgNodeHits; rw [hnodes]; rfl
            unfold psiCell
            rw [hnh, hnodes, hpair a]
            exact le_of_eq (psiDisj_congr (fun x _ => hpool a x))
        have hcard : (satisfying hit).card ≤ mchgNodePool tree d j L * 2 ^ (256 - 8 * b) := by
          have hsub : satisfying hit ⊆ satisfying fun a => trimMchg b a ∈ exposedMchg L tree d j := by
            intro a ha; rw [mem_satisfying]
            obtain ⟨_, _, hmem⟩ := (mem_satisfying _ a).mp ha
            exact hmem
          calc (satisfying hit).card
              ≤ (satisfying fun a => trimMchg b a ∈ exposedMchg L tree d j).card := Finset.card_le_card hsub
            _ ≤ (exposedMchg L tree d j).card * 2 ^ (8 * (32 - b)) :=
                card_filter_mem_le _ _ _ (card_trimMchg_fiber hbw_ge)
            _ ≤ mchgNodePool tree d j L * 2 ^ (256 - 8 * b) := by
                rw [show 8 * (32 - b) = 256 - 8 * b by omega]
                exact Nat.mul_le_mul_right _ card_exposedMchg_le_nodePool
        have hcard_mul : ((satisfying hit).card : ℝ≥0) ≤ (p j / (2 : ℝ≥0) ^ (8 * b)) * 2 ^ 256 := by
          have h256 : (2 : ℝ≥0) ^ 256 = (2 : ℝ≥0) ^ (256 - 8 * b) * (2 : ℝ≥0) ^ (8 * b) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h8b0 : (2 : ℝ≥0) ^ (8 * b) ≠ 0 := by positivity
          have hcR : ((satisfying hit).card : ℝ≥0) ≤ p j * (2 : ℝ≥0) ^ (256 - 8 * b) := by
            simpa [p] using (Nat.cast_le (α := ℝ≥0).mpr hcard)
          refine hcR.trans_eq ?_
          rw [h256, div_eq_mul_inv]
          calc p j * (2 : ℝ≥0) ^ (256 - 8 * b)
              = p j * (2 : ℝ≥0) ^ (256 - 8 * b) * (((2 : ℝ≥0) ^ (8 * b))⁻¹ * (2 : ℝ≥0) ^ (8 * b)) := by
                  rw [inv_mul_cancel₀ h8b0, mul_one]
            _ = _ := by ring
        calc ∑ a : Digest, psiCell tree d (L ++ [(q, a)])
            ≤ ∑ a : Digest, ((if hit a then psiDisj (8 * b) (C - k - 1) u' (S.erase j) p else 0) +
                psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1))) :=
              Finset.sum_le_sum fun a _ => hval a
          _ = ((satisfying hit).card : ℝ≥0) * psiDisj (8 * b) (C - k - 1) u' (S.erase j) p +
                psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) * 2 ^ 256 := by
              rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, nsmul_eq_mul,
                mul_comm ((2 ^ 256 : ℕ) : ℝ≥0), Nat.cast_pow, Nat.cast_ofNat]
              rfl
          _ ≤ ((p j / (2 : ℝ≥0) ^ (8 * b)) * 2 ^ 256) * psiDisj (8 * b) (C - k - 1) u' (S.erase j) p +
                psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) * 2 ^ 256 :=
              add_le_add (mul_le_mul_of_nonneg_right hcard_mul bot_le) le_rfl
          _ = (psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) +
                (p j / (2 : ℝ≥0) ^ (8 * b)) * psiDisj (8 * b) (C - k - 1) u' (S.erase j) p) * 2 ^ 256 := by ring
          _ ≤ psiDisj (8 * b) (C - k) (u' + 1) S p * 2 ^ 256 :=
              mul_le_mul_of_nonneg_right (psiDisj_step_self_unhit (by omega) hjS p) bot_le
          _ = psiCell tree d L * 2 ^ 256 := by unfold psiCell; rw [← hu_eq]
  have hsum_sub : ∑ a : Digest, (psiCell tree d (L ++ [(q, a)]) - B1) ≤
      ((psiCell tree d L - B0) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) * 2 ^ 256 := by
    have hadd : ∑ a : Digest, (psiCell tree d (L ++ [(q, a)]) - B1) + B1 * 2 ^ 256 =
        ∑ a : Digest, psiCell tree d (L ++ [(q, a)]) := by
      have hB1sum : B1 * 2 ^ 256 = ∑ _a : Digest, B1 := by
        rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hB1sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ht := psiCell_ge_tangent (L := L ++ [(q, a)]) hp (by rw [hpair a]; omega)
      rw [hpair a] at ht
      exact tsub_add_cancel_of_le ht
    refine le_of_add_le_add_right (a := B1 * 2 ^ 256) ?_
    rw [hadd]
    calc ∑ a : Digest, psiCell tree d (L ++ [(q, a)])
        ≤ psiCell tree d L * 2 ^ 256 := hsum_psi
      _ ≤ ((psiCell tree d L - B0) + B0) * 2 ^ 256 := mul_le_mul_of_nonneg_right le_tsub_add bot_le
      _ ≤ ((psiCell tree d L - B0) + (B1 + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0))) * 2 ^ 256 :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl (baseline_step_le g0 (C : ℝ≥0) s)) bot_le
      _ = ((psiCell tree d L - B0) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) * 2 ^ 256 + B1 * 2 ^ 256 := by ring
  unfold hMchgCell
  dsimp only
  simp_rw [hpair]
  rw [← Finset.sum_div]
  calc (∑ a : Digest, (psiCell tree d (L ++ [(q, a)]) - B1)) / (1 - g0)
      ≤ (((psiCell tree d L - B0) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) * 2 ^ 256) / (1 - g0) :=
        div_le_div_of_nonneg_right hsum_sub bot_le
    _ = ((psiCell tree d L - B0) / (1 - g0) + (g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) / (1 - g0)) * 2 ^ 256 := by
        rw [mul_div_right_comm, add_div]
    _ ≤ ((psiCell tree d L - B0) / (1 - g0) + (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
        rw [mchgDeltaAt_eq_of_mem hp]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hMchg_drift_le hok.2.2.2.1 hok.2.2.2.2)) bot_le

/-- Sum of scaled supporting-tangent `PHI-DISJ-E1` potentials across all 40 truncated depths. -/
noncomputable def sumHMchg (L : Log) : ℝ≥0 :=
  ∑ i : Fin mchgTruncDepths.length, hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L

theorem sumHMchg_nil : sumHMchg [] = 0 := by
  unfold sumHMchg
  simp [hMchgCell_nil]

theorem not_badMchg_of_sumHMchg_lt_one {L : Log} (h : sumHMchg L < 1) : ¬ BadMchg L := by
  rintro ⟨p, hp, hge⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  set idx : Fin mchgTruncDepths.length := ⟨i, hi⟩
  have h1 : (1 : ℝ≥0) ≤ hMchgCell (mchgTruncDepths[idx]).1 (mchgTruncDepths[idx]).2 L :=
    hMchgCell_ge_one (List.getElem_mem hi) hge
  set f : Fin mchgTruncDepths.length → ℝ≥0 := fun j =>
    hMchgCell (mchgTruncDepths[j]).1 (mchgTruncDepths[j]).2 L
  have hle : f idx ≤ sumHMchg L := Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ idx)
  exact not_lt.mpr (h1.trans hle) h

/-- Coupled `(d, d + 1)` per-query `sumHMchg` drift ceiling in units of `2^-139`. -/
def stepDeltaH (q : ByteArray) : ℕ :=
  match mchgMeta q with
  | some (_, tree, d, _, _) => mchgDeltaAt tree d + mchgDeltaAt tree (d + 1)
  | none => 0

private theorem hMchgCell_snoc_unchanged {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hd1 : 1 ≤ d)
    (h1 : ∀ isInt j bw, mchgMeta q ≠ some (isInt, tree, d, j, bw))
    (h2 : ∀ j bw, mchgMeta q ≠ some (true, tree, d - 1, j, bw)) :
    hMchgCell tree d (L ++ [(q, a)]) = hMchgCell tree d L := by
  have hnohit : ∀ j, ¬ isMchgHitAtNode L tree d j q a := by
    rintro j ⟨isInt, hmq, _⟩; exact h1 isInt j (mchgBytes tree d) hmq
  have hnodes : mchgHitNodes tree d (L ++ [(q, a)]) = mchgHitNodes tree d L :=
    mchgHitNodes_snoc_nohit hnohit
  have hpair : mchgPairCount tree d (L ++ [(q, a)]) = mchgPairCount tree d L := by
    rw [mchgPairCount_snoc hd1]
    cases hm : mchgMeta q with
    | none => simp
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      dsimp only
      have ha : ¬ (t = tree ∧ d' = d) := by rintro ⟨rfl, rfl⟩; exact h1 isInt j' bw hm
      have hb : ¬ (isInt = true ∧ t = tree ∧ d' = d - 1) := by rintro ⟨rfl, rfl, rfl⟩; exact h2 j' bw hm
      rw [if_neg ha, if_neg hb, add_zero]
  have hpool : ∀ j, mchgNodePool tree d j (L ++ [(q, a)]) = mchgNodePool tree d j L := by
    intro j; rw [mchgNodePool_snoc hd1]
    cases hm : mchgMeta q with
    | none => simp
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      dsimp only
      have ha : ¬ (t = tree ∧ d' = d ∧ j' = j) := by rintro ⟨rfl, rfl, _⟩; exact h1 isInt j' bw hm
      have hb : ¬ (isInt = true ∧ t = tree ∧ d' = d - 1 ∧ j' = j / 2) := by
        rintro ⟨rfl, rfl, rfl, _⟩; exact h2 j' bw hm
      rw [if_neg ha, if_neg hb, add_zero]
  unfold hMchgCell psiCell
  simp only [mchgNodeHits, hnodes, hpair]
  congr 2
  exact psiDisj_congr fun j _ => congrArg Nat.cast (hpool j)

theorem sumHMchg_snoc_of_none {L : Log} {q : ByteArray} (hm : mchgMeta q = none) (a : Digest) :
    sumHMchg (L ++ [(q, a)]) = sumHMchg L := by
  unfold sumHMchg
  refine Finset.sum_congr rfl fun i _ => ?_
  have hok := mchgTruncDepths_ok mchgTruncDepths[i] (List.getElem_mem i.isLt)
  exact hMchgCell_snoc_unchanged hok.2.1 (fun _ _ _ h => by rw [hm] at h; cases h)
    (fun _ _ h => by rw [hm] at h; cases h)

private theorem sum_ite_nodup_le {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (x : α) (c : ℝ≥0) :
    (∑ i : Fin l.length, if l[i] = x then c else 0) ≤ c := by
  by_cases hx : ∃ i : Fin l.length, l[i] = x
  · obtain ⟨i₀, hi₀⟩ := hx
    have huniq : ∀ i : Fin l.length, l[i] = x → i = i₀ := fun i hi =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hi.trans hi₀.symm))
    calc (∑ i : Fin l.length, if l[i] = x then c else 0)
        = ∑ i : Fin l.length, if i = i₀ then c else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases h : i = i₀
            · subst h; rw [ite_eq_left hi₀, ite_eq_left rfl]
            · have hne : l[i] ≠ x := fun heq => h (huniq i heq)
              rw [ite_eq_right hne, ite_eq_right h]
      _ = c := by simp
      _ ≤ c := le_rfl
  · push Not at hx
    have hz : ∀ i : Fin l.length, (if l[i] = x then c else 0) = 0 := fun i => ite_eq_right (hx i)
    rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_const_zero]
    exact zero_le

open Classical in
/-- Master one-step drift bound for `sumHMchg`: at most `(mchgDeltaAt tree d + mchgDeltaAt tree (d+1)) * 2^-139`! -/
theorem sumHMchg_step {L : Log} {q : ByteArray} (hl : L.length < logCap) :
    ∑ a : Digest, sumHMchg (L ++ [(q, a)]) ≤
      (sumHMchg L + (stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  cases hm : mchgMeta q with
  | none =>
    simp_rw [sumHMchg_snoc_of_none hm]
    unfold stepDeltaH; rw [hm]
    rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    unfold sumHMchg
    rw [Finset.sum_comm]
    have hcell : ∀ i : Fin mchgTruncDepths.length,
        ∑ a : Digest, hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 (L ++ [(q, a)]) ≤
          (hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L +
            ((if mchgTruncDepths[i] = (tree, d) then (mchgDeltaAt tree d : ℝ≥0) else 0) +
             (if mchgTruncDepths[i] = (tree, d + 1) then (mchgDeltaAt tree (d + 1) : ℝ≥0) else 0)) *
              (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
      intro i
      set p := mchgTruncDepths[i]
      have hmem : p ∈ mchgTruncDepths := List.getElem_mem i.isLt
      have hok := mchgTruncDepths_ok p hmem
      by_cases hself : p = (tree, d)
      · have hne : p ≠ (tree, d + 1) := by rw [hself]; simp
        rw [if_pos hself, if_neg hne, add_zero]
        have hp1 : p.1 = tree := congrArg Prod.fst hself
        have hp2 : p.2 = d := congrArg Prod.snd hself
        rw [← hp1, ← hp2]
        exact hMchgCell_step_self hmem hl ⟨isInt, j, bw, by rwa [hp1, hp2]⟩
      · by_cases hpar : p = (tree, d + 1)
        · rw [if_neg hself, if_pos hpar, zero_add]
          have hp1 : p.1 = tree := congrArg Prod.fst hpar
          have hp2 : p.2 = d + 1 := congrArg Prod.snd hpar
          have hstep_a : ∀ a : Digest, hMchgCell p.1 p.2 (L ++ [(q, a)]) ≤
              hMchgCell p.1 p.2 L + (mchgDeltaAt tree (d + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := fun a => by
            cases isInt with
            | false =>
              rw [hMchgCell_snoc_unchanged hok.2.1
                (fun _ _ _ h => by rw [hm] at h; cases h; exact hself rfl)
                (fun _ _ h => by rw [hm] at h; cases h)]
              exact le_self_add
            | true =>
              rw [← hp1, ← hp2]
              exact hMchgCell_step_parent hmem hl ⟨j, bw, by rwa [hp1, hp2, Nat.add_sub_cancel]⟩
          calc ∑ a : Digest, hMchgCell p.1 p.2 (L ++ [(q, a)])
              ≤ ∑ _a : Digest, (hMchgCell p.1 p.2 L + (mchgDeltaAt tree (d + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) :=
                Finset.sum_le_sum fun a _ => hstep_a a
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                  Nat.cast_pow, Nat.cast_ofNat]
        · rw [if_neg hself, if_neg hpar, add_zero, zero_mul, add_zero]
          have hsame : ∀ a : Digest, hMchgCell p.1 p.2 (L ++ [(q, a)]) = hMchgCell p.1 p.2 L := fun a =>
            hMchgCell_snoc_unchanged hok.2.1
              (fun _ _ _ h => by rw [hm] at h; cases h; exact hself rfl)
              (fun _ _ h => by
                rw [hm] at h; cases h
                exact hpar (Prod.ext rfl (by have := hok.2.1; omega)))
          simp_rw [hsame]
          rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat]
    calc ∑ i : Fin mchgTruncDepths.length, _
        ≤ ∑ i : Fin mchgTruncDepths.length,
            ((hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L +
              ((if mchgTruncDepths[i] = (tree, d) then (mchgDeltaAt tree d : ℝ≥0) else 0) +
               (if mchgTruncDepths[i] = (tree, d + 1) then (mchgDeltaAt tree (d + 1) : ℝ≥0) else 0)) *
                (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256) := Finset.sum_le_sum fun i _ => hcell i
      _ = (∑ i : Fin mchgTruncDepths.length, hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L +
            ((∑ i : Fin mchgTruncDepths.length,
                if mchgTruncDepths[i] = (tree, d) then (mchgDeltaAt tree d : ℝ≥0) else 0) +
             (∑ i : Fin mchgTruncDepths.length,
                if mchgTruncDepths[i] = (tree, d + 1) then (mchgDeltaAt tree (d + 1) : ℝ≥0) else 0)) *
              (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ (∑ i : Fin mchgTruncDepths.length, hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L +
            (stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
          unfold stepDeltaH; rw [hm]; push_cast
          exact mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (add_le_add (sum_ite_nodup_le mchgTruncDepths mchgTruncDepths_nodup (tree, d) _)
                (sum_ite_nodup_le mchgTruncDepths mchgTruncDepths_nodup (tree, d + 1) _)) bot_le)) bot_le

/-! ## 5. One-shot base-`33/32` Chernoff lemma -> `BadPow`, `BadLoad0`, `BadLoad1`, `BadOff` -/

open Classical in
/-- Count of active steps up to index `t` in `L`. -/
noncomputable def activeCount (active : Log → ByteArray → Prop) (L : Log) : ℕ :=
  ((Finset.range L.length).filter fun t =>
    match L[t]? with
    | some (q, _) => active (L.take t) q
    | none => false).card

open Classical in
/-- Count of active hitting steps in `L` capped at the first `M` active steps. -/
noncomputable def boundedCount (active : Log → ByteArray → Prop) (hit : Log → ByteArray → Digest → Prop)
    (M : ℕ) (L : Log) : ℕ :=
  ((Finset.range L.length).filter fun t =>
    match L[t]? with
    | some (q, a) => active (L.take t) q ∧ activeCount active (L.take t) < M ∧ hit (L.take t) q a
    | none => false).card

theorem activeCount_nil (active : Log → ByteArray → Prop) : activeCount active [] = 0 := by
  simp [activeCount]

theorem boundedCount_nil (active : Log → ByteArray → Prop) (hit : Log → ByteArray → Digest → Prop) (M : ℕ) :
    boundedCount active hit M [] = 0 := by
  simp [boundedCount]

open Classical in
theorem activeCount_snoc (active : Log → ByteArray → Prop) (L : Log) (q : ByteArray) (a : Digest) :
    activeCount active (L ++ [(q, a)]) = activeCount active L + if active L q then 1 else 0 := by
  unfold activeCount
  have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
  rw [hlen, Finset.range_add_one, Finset.filter_insert]
  have hleft : (Finset.range L.length).filter (fun t => match (L ++ [(q, a)])[t]? with
      | some (q', _) => active ((L ++ [(q, a)]).take t) q' | none => false) =
      (Finset.range L.length).filter (fun t => match L[t]? with
      | some (q', _) => active (L.take t) q' | none => false) := by
    refine Finset.filter_congr fun t ht => ?_
    have hlt := Finset.mem_range.mp ht
    rw [List.getElem?_append_left hlt, List.take_append_of_le_length (by omega)]
  rw [hleft, List.getElem?_concat_length, List.take_left]
  split_ifs <;> simp

open Classical in
theorem boundedCount_snoc (active : Log → ByteArray → Prop) (hit : Log → ByteArray → Digest → Prop)
    (M : ℕ) (L : Log) (q : ByteArray) (a : Digest) :
    boundedCount active hit M (L ++ [(q, a)]) = boundedCount active hit M L +
      if active L q ∧ activeCount active L < M ∧ hit L q a then 1 else 0 := by
  unfold boundedCount
  have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
  rw [hlen, Finset.range_add_one, Finset.filter_insert]
  have hleft : (Finset.range L.length).filter (fun t => match (L ++ [(q, a)])[t]? with
      | some (q', a') => active ((L ++ [(q, a)]).take t) q' ∧
          activeCount active ((L ++ [(q, a)]).take t) < M ∧ hit ((L ++ [(q, a)]).take t) q' a'
      | none => false) =
      (Finset.range L.length).filter (fun t => match L[t]? with
      | some (q', a') => active (L.take t) q' ∧ activeCount active (L.take t) < M ∧ hit (L.take t) q' a'
      | none => false) := by
    refine Finset.filter_congr fun t ht => ?_
    have hlt := Finset.mem_range.mp ht
    rw [List.getElem?_append_left hlt, List.take_append_of_le_length (by omega)]
  rw [hleft, List.getElem?_concat_length, List.take_left]
  split_ifs <;> simp

theorem boundedCount_mono (active : Log → ByteArray → Prop) (hit : Log → ByteArray → Digest → Prop)
    (M : ℕ) {L suffix : Log} :
    boundedCount active hit M L ≤ boundedCount active hit M (L ++ suffix) := by
  induction suffix using List.reverseRecOn with
  | nil => simp
  | append_singleton s e ih => rw [← List.append_assoc, boundedCount_snoc]; omega

/-- Exponential supermartingale `Φ_exp(L) = (33/32)^X * (1 + p/32)^(M - min M A)`. -/
noncomputable def chernoffPhi (active : Log → ByteArray → Prop) (hit : Log → ByteArray → Digest → Prop)
    (M : ℕ) (p : ℝ≥0) (L : Log) : ℝ≥0 :=
  ((33 : ℝ≥0) / 32) ^ boundedCount active hit M L *
    (1 + p / 32) ^ (M - activeCount active L)

open Classical in
theorem expect_chernoffPhi_le {α : Type} (active : Log → ByteArray → Prop) (hit : Log → ByteArray → Digest → Prop)
    (M : ℕ) (p : ℝ≥0)
    (hstep : ∀ L q, active L q →
      ((satisfying fun a => hit L q a).card : ℝ≥0) / (2 : ℝ≥0) ^ 256 ≤ p) :
    ∀ (G : OProg α) (L : Log),
      expect (fun _ L' => chernoffPhi active hit M p L') G L ≤ chernoffPhi active hit M p L
  | .ret _, L => le_rfl
  | .query q c, L => by
    simp only [expect]
    cases hf : L.find? (fun e => decide (e.1 = q)) with
    | some e =>
      exact expect_chernoffPhi_le active hit M p hstep (c e.2) L
    | none =>
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        expect_chernoffPhi_le active hit M p hstep (c a) (L ++ [(q, a)])) bot_le).trans ?_
      unfold chernoffPhi
      simp_rw [boundedCount_snoc, activeCount_snoc]
      by_cases hact : active L q ∧ activeCount active L < M
      · obtain ⟨ha, hlt⟩ := hact
        have hsub : M - (activeCount active L + 1) + 1 = M - activeCount active L := by omega
        have hstep' : ((2 : ℝ≥0) ^ 256)⁻¹ * ∑ a : Digest,
            ((33 : ℝ≥0) / 32) ^ (boundedCount active hit M L + if hit L q a then 1 else 0) ≤
            ((33 : ℝ≥0) / 32) ^ boundedCount active hit M L * (1 + p / 32) := by
          have hrew : ∀ a : Digest,
              ((33 : ℝ≥0) / 32) ^ (boundedCount active hit M L + if hit L q a then 1 else 0) =
              ((33 : ℝ≥0) / 32) ^ boundedCount active hit M L *
                (1 + if hit L q a then (1 : ℝ≥0) / 32 else 0) := by
            intro a; split_ifs <;> [rw [pow_succ]; rw [add_zero]] <;> ring_nf <;> norm_num
          simp_rw [hrew, ← Finset.mul_sum]
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, fintype_card_digest,
            nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_add, Nat.cast_pow, Nat.cast_ofNat]
          rw [inv_mul_cancel₀ (by positivity)]
          refine add_le_add le_rfl ?_
          have hp := hstep L q ha
          calc ((2 : ℝ≥0) ^ 256)⁻¹ * (((satisfying fun a => hit L q a).card : ℝ≥0) * ((1 : ℝ≥0) / 32))
              = (((satisfying fun a => hit L q a).card : ℝ≥0) / (2 : ℝ≥0) ^ 256) / 32 := by
                  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
            _ ≤ p / 32 := div_le_div_of_nonneg_right hp (by norm_num)
        have hcond : ∀ a : Digest,
            (if active L q ∧ activeCount active L < M ∧ hit L q a then 1 else 0) =
            (if hit L q a then 1 else 0) := fun a => by simp [ha, hlt]
        simp_rw [hcond, ite_eq_left ha, ← Finset.sum_mul, ← mul_assoc]
        calc ((2 : ℝ≥0) ^ 256)⁻¹ * (∑ a : Digest, ((33 : ℝ≥0) / 32) ^
                (boundedCount active hit M L + if hit L q a then 1 else 0)) *
                (1 + p / 32) ^ (M - (activeCount active L + 1))
            ≤ ((33 : ℝ≥0) / 32) ^ boundedCount active hit M L * (1 + p / 32) *
                (1 + p / 32) ^ (M - (activeCount active L + 1)) :=
              mul_le_mul_of_nonneg_right hstep' bot_le
          _ = ((33 : ℝ≥0) / 32) ^ boundedCount active hit M L *
                (1 + p / 32) ^ (M - activeCount active L) := by
              rw [mul_assoc, ← pow_succ', hsub]
      · have hzero : ∀ a : Digest,
            (if active L q ∧ activeCount active L < M ∧ hit L q a then 1 else 0) = 0 := fun a => by
          rw [ite_eq_right]; rintro ⟨h1, h2, _⟩; exact hact ⟨h1, h2⟩
        simp_rw [hzero, add_zero]
        have hpow_le : (1 + p / 32) ^ (M - (activeCount active L + if active L q then 1 else 0)) ≤
            (1 + p / 32) ^ (M - activeCount active L) := by
          refine pow_le_pow_right₀ (by exact le_self_add) (by omega)
        exact avg_le fun _ => mul_le_mul_of_nonneg_left hpow_le bot_le

/-- Pure-algebraic Chernoff tail inequality: if `33 * M * p ≤ 32 * A` and `K = A + 4440`, then
`(1 + p / 32)^M / (33 / 32)^K ≤ 2^-185`. -/
theorem chernoff_tail_le {M A K : ℕ} {p : ℝ≥0}
    (hA : (33 : ℝ≥0) * (M : ℝ≥0) * p ≤ (32 : ℝ≥0) * (A : ℝ≥0)) (hK : A + 4440 ≤ K) :
    (1 + p / 32) ^ M / ((33 : ℝ≥0) / 32) ^ K ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have h1 : (1 + (p : ℝ) / 32) ^ M ≤ ((33 : ℝ) / 32) ^ A := by
    have hAR : (33 : ℝ) * (M : ℝ) * (p : ℝ) ≤ (32 : ℝ) * (A : ℝ) := by exact_mod_cast hA
    exact pow_le_chernoff_base (by positivity) (by linarith)
  have h24 : ((32 : ℝ) / 33) ^ 24 ≤ (2 : ℝ)⁻¹ := by norm_num
  have h4440 : ((32 : ℝ) / 33) ^ 4440 ≤ (2 : ℝ)⁻¹ ^ 185 := by
    rw [show (4440 : ℕ) = 24 * 185 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h24 185
  have hKpow : ((33 : ℝ) / 32) ^ (A + 4440) ≤ ((33 : ℝ) / 32) ^ K :=
    pow_le_pow_right₀ (by norm_num) hK
  calc (1 + (p : ℝ) / 32) ^ M / ((33 : ℝ) / 32) ^ K
      ≤ ((33 : ℝ) / 32) ^ A / ((33 : ℝ) / 32) ^ (A + 4440) :=
        div_le_div₀ (by positivity) h1 (by positivity) hKpow
    _ = ((32 : ℝ) / 33) ^ 4440 := by
        rw [pow_add, div_mul_eq_div_div, div_self (by positivity), one_div, ← inv_pow, inv_div]
    _ ≤ (2 : ℝ)⁻¹ ^ 185 := h4440

/-- One-shot Chernoff probability bound: `Pr[boundedCount > K] ≤ 2^-185`. -/
theorem prob_boundedCount_gt_le {α : Type} (active : Log → ByteArray → Prop)
    (hit : Log → ByteArray → Digest → Prop) (M A K : ℕ) (p : ℝ≥0)
    (hstep : ∀ L q, active L q →
      ((satisfying fun a => hit L q a).card : ℝ≥0) / (2 : ℝ≥0) ^ 256 ≤ p)
    (hA : (33 : ℝ≥0) * (M : ℝ≥0) * p ≤ (32 : ℝ≥0) * (A : ℝ≥0)) (hK : A + 4440 ≤ K)
    (G : OProg α) :
    prob (fun _ L => K < boundedCount active hit M L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  rw [prob_eq_expect]
  have hden : (0 : ℝ≥0) < ((33 : ℝ≥0) / 32) ^ K := by positivity
  have hind : ∀ (_x : α) (L : Log), ind (fun _ L => K < boundedCount active hit M L) _x L ≤
      chernoffPhi active hit M p L / ((33 : ℝ≥0) / 32) ^ K := by
    intro x L
    refine ind_le fun hgt => ?_
    rw [one_le_div hden]
    unfold chernoffPhi
    have h1 : ((33 : ℝ≥0) / 32) ^ K ≤ ((33 : ℝ≥0) / 32) ^ boundedCount active hit M L :=
      pow_le_pow_right₀ (by rw [le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 32)]; norm_num) (by omega)
    have h2 : (1 : ℝ≥0) ≤ (1 + p / 32) ^ (M - activeCount active L) :=
      one_le_pow₀ le_self_add
    simpa using mul_le_mul' h1 h2
  have hexp_div : ∀ (p0 : OProg α) (L : Log),
      expect (fun _ L' => chernoffPhi active hit M p L' / ((33 : ℝ≥0) / 32) ^ K) p0 L =
        expect (fun _ L' => chernoffPhi active hit M p L') p0 L / ((33 : ℝ≥0) / 32) ^ K := by
    intro p0
    induction p0 with
    | ret x => intro L; rfl
    | query q c ih =>
      intro L; simp only [expect]
      split
      · exact ih _ L
      · simp_rw [ih, ← Finset.sum_div, mul_div_assoc]
  calc expect (ind _) G []
      ≤ expect (fun _ L => chernoffPhi active hit M p L / ((33 : ℝ≥0) / 32) ^ K) G [] :=
        expect_mono hind G []
    _ = expect (fun _ L => chernoffPhi active hit M p L) G [] / ((33 : ℝ≥0) / 32) ^ K :=
        hexp_div G []
    _ ≤ chernoffPhi active hit M p [] / ((33 : ℝ≥0) / 32) ^ K :=
        div_le_div_of_nonneg_right (expect_chernoffPhi_le active hit M p hstep G []) hden.le
    _ = (1 + p / 32) ^ M / ((33 : ℝ≥0) / 32) ^ K := by
        simp [chernoffPhi, boundedCount_nil, activeCount_nil]
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 185 := chernoff_tail_le hA hK

/-! ### Instantiating `BadPow`, `BadLoad0`, `BadLoad1`, `BadOff` -/

/-- Position `r < c` extracted from digest `a` for tree `tree` (matching `posE2` via `e2Nat (e2OfE (chalOf a))`). -/
def drawPosAt (tree r : ℕ) (a : Digest) : ℕ :=
  e2Nat (e2OfE (chalOf a)) / (2 ^ mchgTreeHt tree) ^ r % 2 ^ mchgTreeHt tree

/-- Predicate: digest `a` hits node `(tree, d, j)` in at least one of its `mchgDrawC tree` position slots. -/
def drawHitsNode (tree d j : ℕ) (a : Digest) : Prop :=
  ∃ r < mchgDrawC tree, drawPosAt tree r a / 2 ^ (mchgTreeHt tree - d) = j

open Classical in
theorem card_e2_slot_hits_node {h c d j r : ℕ} (hc : 0 < c) (hch : c * h ≤ 128) (hd : d ≤ h)
    (hj : j < 2 ^ d) (hr : r < c) :
    (Finset.univ.filter fun y : E2 =>
      (e2Nat y / (2 ^ h) ^ r % 2 ^ h) / 2 ^ (h - d) = j).card = 2 ^ (128 - d) := by
  have hB : 0 < 2 ^ h := by positivity
  set R := 2 ^ (128 - c * h)
  have hRB : (2 ^ 64) ^ 2 = R * (2 ^ h) ^ c := by
    rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm h c]; congr 1; omega
  set S : Finset (Fin (2 ^ h)) := Finset.univ.filter fun x : Fin (2 ^ h) => (x : ℕ) / 2 ^ (h - d) = j
  have hScard : S.card = 2 ^ (h - d) := by
    let emb : Fin (2 ^ (h - d)) ↪ Fin (2 ^ h) :=
      ⟨fun t => ⟨j * 2 ^ (h - d) + t.val, by
          have htlt := t.isLt
          have hpow : 2 ^ d * 2 ^ (h - d) = 2 ^ h := by rw [← pow_add, Nat.add_sub_cancel' hd]
          have hmul : (j + 1) * 2 ^ (h - d) ≤ 2 ^ d * 2 ^ (h - d) := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega⟩,
       fun t1 t2 ht => Fin.ext (by have ht' := congrArg Fin.val ht; dsimp only at ht'; omega)⟩
    have hbij : S = (Finset.univ : Finset (Fin (2 ^ (h - d)))).map emb := by
      ext x
      simp only [S, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hdiv
        refine ⟨⟨x.val % 2 ^ (h - d), Nat.mod_lt _ (by positivity)⟩, Fin.ext ?_⟩
        change j * 2 ^ (h - d) + x.val % 2 ^ (h - d) = x.val
        rw [← hdiv, Nat.mul_comm, Nat.div_add_mod]
      · rintro ⟨t, rfl⟩
        change (j * 2 ^ (h - d) + t.val) / 2 ^ (h - d) = j
        have hpos : 0 < 2 ^ (h - d) := by positivity
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt t.isLt, add_zero]
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let e1 : E2 ≃ (Fin 1 → Fin (R * (2 ^ h) ^ c)) :=
    (e2NatEquiv.trans (finCongr hRB)).trans
      ⟨fun x _ => x, fun f => f 0, fun _ => rfl, fun f => funext fun i => by rw [Subsingleton.elim i 0]⟩
  let eAll : E2 ≃ (Fin (1 * c) → Fin (2 ^ h)) × (Fin 1 → Fin R) := e1.trans (digEquiv (2 ^ h) c R 1)
  have hslot : ∀ y : E2, (eAll y).1 ⟨r, by omega⟩ =
      ⟨e2Nat y / (2 ^ h) ^ r % 2 ^ h, Nat.mod_lt _ hB⟩ := by
    intro y
    change (digEquiv (2 ^ h) c R 1 (e1 y)).1 ⟨r, by omega⟩ = _
    rw [digEquiv_fst hB]
    ext
    simp only [digF, finProdFinEquiv_symm_apply, Fin.modNat]
    have hrm : r % c = r := Nat.mod_eq_of_lt hr
    have he1y : (e1 y (⟨r, by omega⟩ : Fin (1 * c)).divNat : ℕ) = e2Nat y := by
      change ((finCongr hRB (e2NatEquiv y)) : ℕ) = e2Nat y
      rw [finCongr_apply, Fin.val_cast, e2NatEquiv_val]
    rw [hrm, he1y]
  have hmap : (Finset.univ.filter fun y : E2 =>
      (e2Nat y / (2 ^ h) ^ r % 2 ^ h) / 2 ^ (h - d) = j).map eAll.toEmbedding =
      Fintype.piFinset (fun k : Fin (1 * c) => if k.val = r then S else Finset.univ) ×ˢ Finset.univ := by
    ext ⟨v, rem⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, Fintype.mem_piFinset]
    have hv := hslot (eAll.symm (v, rem))
    rw [eAll.apply_symm_apply] at hv
    have hv' : (v ⟨r, by omega⟩ : ℕ) = e2Nat (eAll.symm (v, rem)) / (2 ^ h) ^ r % 2 ^ h :=
      congrArg Fin.val hv
    constructor
    · intro hhit k
      split_ifs with hkr
      · have hk : k = ⟨r, by omega⟩ := Fin.ext hkr
        rw [hk]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hv']
        exact hhit
      · exact Finset.mem_univ _
    · intro hall
      have h := hall ⟨r, by omega⟩
      simp only [↓reduceIte, S, Finset.mem_filter, Finset.mem_univ, true_and, hv'] at h
      exact h
  rw [← Finset.card_map eAll.toEmbedding, hmap, Finset.card_product, Fintype.card_piFinset,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
  simp only [apply_ite Finset.card, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : Fin (1 * c) => k.val = r).card = 1 := by
    have : (Finset.univ.filter fun k : Fin (1 * c) => k.val = r) = {⟨r, by omega⟩} := by
      ext k; simp [Fin.ext_iff]
    rw [this, Finset.card_singleton]
  have hf2 : (Finset.univ.filter fun k : Fin (1 * c) => ¬ k.val = r).card = c - 1 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (1 * c))))
      (fun k => k.val = r)
    simp only [Finset.card_univ, Fintype.card_fin, one_mul] at hsum
    have h1eq : (Finset.univ.filter fun k : Fin (1 * c) => k.val = r).card = 1 := by convert hf1
    have h2eq : (Finset.univ.filter fun k : Fin (1 * c) => ¬ k.val = r).card =
        c - (Finset.univ.filter fun k : Fin (1 * c) => k.val = r).card := by
      convert Nat.eq_sub_of_add_eq' hsum
    rw [h2eq, h1eq]
  rw [hf1, hf2, pow_one, hScard]
  have h1 : 2 ^ (h - d) * (2 ^ h) ^ (c - 1) * R = 2 ^ (128 - d) := by
    simp only [R, ← pow_mul, ← pow_add]
    congr 1
    have hmul : h * (c - 1) + h = c * h := by
      cases c with | zero => omega | succ c' => simp; ring
    omega
  exact h1

open Classical in
theorem card_powOK6T_le (T : ℕ) (hT : T ≤ 2 ^ 64) :
    ((satisfying fun a : Digest => powOK6T T a = true).card : ℝ≥0) / (2 : ℝ≥0) ^ 256 ≤
      (T : ℝ≥0) / (2 : ℝ≥0) ^ 64 := by
  have hsum : ((satisfying fun a : Digest => powOK6T T a = true).card : ℝ≥0) =
      ∑ a : Digest, if powOKT T (chalOf a) then (1 : ℝ≥0) else 0 := by
    simp_rw [← powOK6T_iff]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext a; simp [mem_satisfying]
  rw [hsum, chalOf_sum (fun c => if powOKT T c then (1 : ℝ≥0) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun c : E => powOKT T c).card = Fintype.card E2 * T := by
    have h := card_powOKT_prod hT (fun _ : E2 => True)
    simpa using h
  rw [hcard, card_E2]
  push_cast
  have h256 : (2 : ℝ≥0) ^ 256 = (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ 128 * (2 : ℝ≥0) ^ 64 := by ring
  rw [h256]
  have hne : (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ 128 ≠ 0 := by positivity
  field_simp; norm_num

open Classical in
theorem card_drawHitsNode_le {tree d j : ℕ} (ht : tree < 3) (hd : d ≤ mchgTreeHt tree) (hj : j < 2 ^ d) :
    ((satisfying fun a : Digest => drawHitsNode tree d j a).card : ℝ≥0) / (2 : ℝ≥0) ^ 256 ≤
      (mchgDrawC tree : ℝ≥0) / (2 : ℝ≥0) ^ d := by
  have hch : 0 < mchgDrawC tree ∧ mchgDrawC tree * mchgTreeHt tree ≤ 128 := by
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  set P : E2 → Prop := fun y => ∃ r < mchgDrawC tree,
    (e2Nat y / (2 ^ mchgTreeHt tree) ^ r % 2 ^ mchgTreeHt tree) / 2 ^ (mchgTreeHt tree - d) = j
  have hPcard : (Finset.univ.filter P).card ≤ mchgDrawC tree * 2 ^ (128 - d) := by
    have hsub : Finset.univ.filter P ⊆ (Finset.range (mchgDrawC tree)).biUnion fun r =>
        Finset.univ.filter fun y : E2 =>
          (e2Nat y / (2 ^ mchgTreeHt tree) ^ r % 2 ^ mchgTreeHt tree) / 2 ^ (mchgTreeHt tree - d) = j := by
      intro y hy
      obtain ⟨r, hr, hhit⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩⟩
    calc (Finset.univ.filter P).card
        ≤ ∑ r ∈ Finset.range (mchgDrawC tree),
            (Finset.univ.filter fun y : E2 =>
              (e2Nat y / (2 ^ mchgTreeHt tree) ^ r % 2 ^ mchgTreeHt tree) / 2 ^ (mchgTreeHt tree - d) = j).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _r ∈ Finset.range (mchgDrawC tree), 2 ^ (128 - d) :=
          Finset.sum_congr rfl fun r hr => card_e2_slot_hits_node hch.1 hch.2 hd hj (Finset.mem_range.mp hr)
      _ = mchgDrawC tree * 2 ^ (128 - d) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum : ((satisfying fun a : Digest => drawHitsNode tree d j a).card : ℝ≥0) =
      ∑ a : Digest, if P (e2OfE (chalOf a)) then (1 : ℝ≥0) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext a; simp [mem_satisfying, P, drawHitsNode, drawPosAt]
  rw [hsum, chalOf_sum (fun c => if P (e2OfE c) then (1 : ℝ≥0) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hEcard : (Finset.univ.filter fun c : E => P (e2OfE c)).card = (Finset.univ.filter P).card * 2 ^ 64 := by
    have h := card_powOKT_prod (T := 2 ^ 64) le_rfl P
    have hall : ∀ c : E, powOKT (2 ^ 64) c := fun c => (c.limb 2).toBitVec.isLt
    have hfilt : (Finset.univ.filter fun c : E => powOKT (2 ^ 64) c ∧ P (e2OfE c)) =
        Finset.univ.filter fun c : E => P (e2OfE c) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall c]
    rw [← hfilt]; exact h
  rw [hEcard]
  have hd128 : d ≤ 128 := le_trans hd (le_trans (mchgTreeHt_le26 ht) (by decide))
  calc ((2 : ℝ≥0) ^ 64 * (((Finset.univ.filter P).card * 2 ^ 64 : ℕ) : ℝ≥0)) / (2 : ℝ≥0) ^ 256
      ≤ ((2 : ℝ≥0) ^ 64 * ((mchgDrawC tree * 2 ^ (128 - d) * 2 ^ 64 : ℕ) : ℝ≥0)) / (2 : ℝ≥0) ^ 256 := by
        gcongr
    _ = (mchgDrawC tree : ℝ≥0) / (2 : ℝ≥0) ^ d := by
        push_cast
        have h256 : (2 : ℝ≥0) ^ 256 = (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ (128 - d) * (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ d := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        rw [h256]
        have hne : (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ (128 - d) * (2 : ℝ≥0) ^ 64 ≠ 0 := by positivity
        field_simp; ring

open Classical in
theorem card_pow_and_drawHitsNode_le {tree d j : ℕ} (ht : tree < 3) (hd : d ≤ mchgTreeHt tree) (hj : j < 2 ^ d)
    (T : ℕ) (hT : T ≤ 2 ^ 64) :
    ((satisfying fun a : Digest => powOK6T T a = true ∧ drawHitsNode tree d j a).card : ℝ≥0) / (2 : ℝ≥0) ^ 256 ≤
      ((mchgDrawC tree : ℝ≥0) * (T : ℝ≥0)) / ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ d) := by
  have hch : 0 < mchgDrawC tree ∧ mchgDrawC tree * mchgTreeHt tree ≤ 128 := by
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide
  set P : E2 → Prop := fun y => ∃ r < mchgDrawC tree,
    (e2Nat y / (2 ^ mchgTreeHt tree) ^ r % 2 ^ mchgTreeHt tree) / 2 ^ (mchgTreeHt tree - d) = j
  have hPcard : (Finset.univ.filter P).card ≤ mchgDrawC tree * 2 ^ (128 - d) := by
    have hsub : Finset.univ.filter P ⊆ (Finset.range (mchgDrawC tree)).biUnion fun r =>
        Finset.univ.filter fun y : E2 =>
          (e2Nat y / (2 ^ mchgTreeHt tree) ^ r % 2 ^ mchgTreeHt tree) / 2 ^ (mchgTreeHt tree - d) = j := by
      intro y hy
      obtain ⟨r, hr, hhit⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩⟩
    calc (Finset.univ.filter P).card
        ≤ ∑ r ∈ Finset.range (mchgDrawC tree),
            (Finset.univ.filter fun y : E2 =>
              (e2Nat y / (2 ^ mchgTreeHt tree) ^ r % 2 ^ mchgTreeHt tree) / 2 ^ (mchgTreeHt tree - d) = j).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _r ∈ Finset.range (mchgDrawC tree), 2 ^ (128 - d) :=
          Finset.sum_congr rfl fun r hr => card_e2_slot_hits_node hch.1 hch.2 hd hj (Finset.mem_range.mp hr)
      _ = mchgDrawC tree * 2 ^ (128 - d) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum : ((satisfying fun a : Digest => powOK6T T a = true ∧ drawHitsNode tree d j a).card : ℝ≥0) =
      ∑ a : Digest, if powOKT T (chalOf a) ∧ P (e2OfE (chalOf a)) then (1 : ℝ≥0) else 0 := by
    simp_rw [← powOK6T_iff]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext a; simp [mem_satisfying, P, drawHitsNode, drawPosAt]
  rw [hsum, chalOf_sum (fun c => if powOKT T c ∧ P (e2OfE c) then (1 : ℝ≥0) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_powOKT_prod hT P]
  have hd128 : d ≤ 128 := le_trans hd (le_trans (mchgTreeHt_le26 ht) (by decide))
  calc ((2 : ℝ≥0) ^ 64 * (((Finset.univ.filter P).card * T : ℕ) : ℝ≥0)) / (2 : ℝ≥0) ^ 256
      ≤ ((2 : ℝ≥0) ^ 64 * ((mchgDrawC tree * 2 ^ (128 - d) * T : ℕ) : ℝ≥0)) / (2 : ℝ≥0) ^ 256 := by
        gcongr
    _ = ((mchgDrawC tree : ℝ≥0) * (T : ℝ≥0)) / ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ d) := by
        push_cast
        have h256 : (2 : ℝ≥0) ^ 256 = (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ (128 - d) * ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ d) := by
          rw [← mul_assoc, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        rw [h256]
        have hne : (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ (128 - d) ≠ 0 := by positivity
        field_simp

/-- Predicate: `q` continues a chain of length `m` (`1 ≤ m ≤ mchgDrawKq tree`) rooted at a PoW-passing entry for `tree`. -/
def isPowChainStep (tree : ℕ) (L : Log) : ℕ → ByteArray → Prop
  | 0, _ => False
  | 1, q => ∃ e ∈ L, powOK6T (queryT.getD tree 0) e.2 = true ∧ q = toQ e.2.toList
  | m + 2, q => ∃ e ∈ L, isPowChainStep tree L (m + 1) e.1 ∧ q = toQ e.2.toList

/-- Predicate: `q` is a continuation draw (`m ∈ 1..kq`) of some PoW-passing query group for `tree`. -/
def isPowCont (tree : ℕ) (L : Log) (q : ByteArray) : Prop :=
  ∃ m, 1 ≤ m ∧ m ≤ mchgDrawKq tree ∧ isPowChainStep tree L m q

/-- Off-potential global PoW count violation (`BadPow`). -/
def BadPow (L : Log) : Prop :=
  ∃ tree < 3, mchgPMax tree < boundedCount (fun _ _ => True)
    (fun _ _ a => powOK6T (queryT.getD tree 0) a = true) logCap L

/-- Off-potential ground-draw (`m = 0`) node load violation (`BadLoad0`). -/
def BadLoad0 (L : Log) : Prop :=
  ∃ p ∈ mchgTruncDepths, ∃ j < 2 ^ p.2,
    mchgL0Max p.1 p.2 < boundedCount (fun _ _ => True)
      (fun _ _ a => powOK6T (queryT.getD p.1 0) a = true ∧ drawHitsNode p.1 p.2 j a) logCap L

/-- Off-potential continuation-draw (`m = 1..kq`) node load violation (`BadLoad1`). -/
def BadLoad1 (L : Log) : Prop :=
  ∃ p ∈ mchgTruncDepths, ∃ j < 2 ^ p.2,
    mchgL1Max p.1 p.2 < boundedCount (isPowCont p.1)
      (fun _ _ a => drawHitsNode p.1 p.2 j a) (mchgDrawKq p.1 * mchgPMax p.1) L

/-- Combined off-potential bad event (`prob BadOff ≤ 2^-150 ≤ n * 2^-139`; `BadMchg` lives inside `μMchg` via `sumHMchg`). -/
def BadOff (L : Log) : Prop := BadPow L ∨ BadLoad0 L ∨ BadLoad1 L

theorem not_badOff_nil : ¬ BadOff [] := by
  rintro (⟨t, _, h⟩ | ⟨p, _, j, _, h⟩ | ⟨p, _, j, _, h⟩)
  · simp [boundedCount_nil] at h
  · simp [boundedCount_nil] at h
  · simp [boundedCount_nil] at h

theorem badOff_mono {L suffix : Log} (h : BadOff L) : BadOff (L ++ suffix) := by
  rcases h with ⟨t, ht, h⟩ | ⟨p, hp, j, hj, h⟩ | ⟨p, hp, j, hj, h⟩
  · exact Or.inl ⟨t, ht, lt_of_lt_of_le h (boundedCount_mono _ _ _)⟩
  · exact Or.inr (Or.inl ⟨p, hp, j, hj, lt_of_lt_of_le h (boundedCount_mono _ _ _)⟩)
  · exact Or.inr (Or.inr ⟨p, hp, j, hj, lt_of_lt_of_le h (boundedCount_mono _ _ _)⟩)

private theorem queryT_le_2_64 {tree : ℕ} (ht : tree < 3) : queryT.getD tree 0 ≤ 2 ^ 64 := by
  rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide

theorem prob_badPow_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadPow L) G [] ≤ 3 * (2 : ℝ≥0)⁻¹ ^ 185 := by
  classical
  have hsub : ∀ (_x : α) (L : Log), BadPow L → ∃ t ∈ (Finset.univ : Finset (Fin 3)), mchgPMax t.val < boundedCount (fun _ _ => True)
      (fun _ _ a => powOK6T (queryT.getD t.val 0) a = true) logCap L := by
    intro _ L ⟨t, ht, h⟩; exact ⟨⟨t, ht⟩, Finset.mem_univ _, h⟩
  refine (prob_mono (fun x L h => hsub x L h) G []).trans ?_
  refine (prob_exists_le Finset.univ _ G []).trans ?_
  have heach : ∀ t : Fin 3,
      prob (fun _ L => mchgPMax t.val < boundedCount (fun _ _ => True)
        (fun _ _ a => powOK6T (queryT.getD t.val 0) a = true) logCap L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
    intro t
    refine prob_boundedCount_gt_le _ _ logCap (33 * 2 ^ (logCapBits - 69) * queryT.getD t.val 0) (mchgPMax t.val)
      ((queryT.getD t.val 0 : ℝ≥0) / 2 ^ 64)
      (fun _ _ _ => card_powOK6T_le _ (queryT_le_2_64 t.isLt)) ?_ (le_rfl) G
    have hlog : (logCap : ℝ≥0) ≤ (2 : ℝ≥0) ^ (logCapBits - 69) * (2 : ℝ≥0) ^ 64 * 32 := by
      calc (logCap : ℝ≥0) ≤ (logCapBound : ℝ≥0) := by exact_mod_cast logCap_le_bound
        _ = (2 : ℝ≥0) ^ (logCapBits - 69) * (2 : ℝ≥0) ^ 64 * 32 := by
            unfold logCapBound logCapBits; norm_num
    calc (33 : ℝ≥0) * (logCap : ℝ≥0) * ((queryT.getD t.val 0 : ℝ≥0) / 2 ^ 64)
        ≤ 33 * ((2 : ℝ≥0) ^ (logCapBits - 69) * (2 : ℝ≥0) ^ 64 * 32) * ((queryT.getD t.val 0 : ℝ≥0) / 2 ^ 64) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog bot_le) bot_le
      _ = 32 * ((33 * 2 ^ (logCapBits - 69) * queryT.getD t.val 0 : ℕ) : ℝ≥0) := by
          push_cast; field_simp
  calc ∑ t : Fin 3, _ ≤ ∑ _t : Fin 3, ((2 : ℝ≥0)⁻¹ ^ 185) := Finset.sum_le_sum fun t _ => heach t
    _ = 3 * (2 : ℝ≥0)⁻¹ ^ 185 := by simp

theorem prob_badLoad0_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadLoad0 L) G [] ≤ 64 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
  classical
  have hsub : ∀ (_x : α) (L : Log), BadLoad0 L → ∃ i ∈ (Finset.univ : Finset (Fin mchgTruncDepths.length)),
      ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))),
      j.val < 2 ^ (mchgTruncDepths[i]).2 ∧
      mchgL0Max (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 <
        boundedCount (fun _ _ => True)
          (fun _ _ a => powOK6T (queryT.getD (mchgTruncDepths[i]).1 0) a = true ∧
            drawHitsNode (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 j.val a) logCap L := by
    intro _ L ⟨p, hp, j, hj, hgt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hok := mchgTruncDepths_ok mchgTruncDepths[i] (List.getElem_mem hi)
    have hd26 : (mchgTruncDepths[i]).2 ≤ 26 := le_trans hok.2.2.1 (mchgTreeHt_le26 hok.1)
    have hj26 : j < 2 ^ 26 := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) hd26)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, ⟨j, hj26⟩, Finset.mem_univ _, hj, hgt⟩
  refine (prob_mono (fun x L h => hsub x L h) G []).trans ?_
  refine (prob_exists_le Finset.univ _ G []).trans ?_
  have heach : ∀ i : Fin mchgTruncDepths.length,
      prob (fun _ L => ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))), j.val < 2 ^ (mchgTruncDepths[i]).2 ∧
          mchgL0Max (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 <
            boundedCount (fun _ _ => True)
              (fun _ _ a => powOK6T (queryT.getD (mchgTruncDepths[i]).1 0) a = true ∧
                drawHitsNode (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 j.val a) logCap L) G [] ≤
        (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
    intro i
    set p := mchgTruncDepths[i]
    have hok := mchgTruncDepths_ok p (List.getElem_mem i.isLt)
    refine (prob_exists_le Finset.univ _ G []).trans ?_
    have hj_le : ∀ j : Fin (2 ^ 26),
        prob (fun _ L => j.val < 2 ^ p.2 ∧ mchgL0Max p.1 p.2 <
          boundedCount (fun _ _ => True)
            (fun _ _ a => powOK6T (queryT.getD p.1 0) a = true ∧ drawHitsNode p.1 p.2 j.val a) logCap L) G [] ≤
        (2 : ℝ≥0)⁻¹ ^ 185 := by
      intro j
      by_cases hj : j.val < 2 ^ p.2
      · refine (prob_mono (fun _ _ h => h.2) G []).trans ?_
        set num := 33 * mchgDrawC p.1 * 2 ^ (logCapBits - 64) * queryT.getD p.1 0
        set den := 32 * 2 ^ p.2
        refine prob_boundedCount_gt_le _ _ logCap ((num + den - 1) / den) (mchgL0Max p.1 p.2)
          (((mchgDrawC p.1 : ℝ≥0) * (queryT.getD p.1 0 : ℝ≥0)) / ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ p.2))
          (fun _ _ _ => card_pow_and_drawHitsNode_le hok.1 hok.2.2.1 hj _ (queryT_le_2_64 hok.1))
          ?_ (le_rfl) G
        have hden0 : 0 < den := by positivity
        have hceil : num ≤ den * ((num + den - 1) / den) := by
          have := Nat.div_add_mod (num + den - 1) den
          have hmod := Nat.mod_lt (num + den - 1) hden0
          omega
        have hceilR : (num : ℝ≥0) ≤ (den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0) := by
          exact_mod_cast hceil
        have hlog : (logCap : ℝ≥0) ≤ (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ (logCapBits - 64) := by
          calc (logCap : ℝ≥0) ≤ (logCapBound : ℝ≥0) := by exact_mod_cast logCap_le_bound
            _ = (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ (logCapBits - 64) := by
                unfold logCapBound logCapBits; norm_num
        have hne : (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ p.2 ≠ 0 := by positivity
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        calc (33 : ℝ≥0) * (logCap : ℝ≥0) * ((mchgDrawC p.1 : ℝ≥0) * (queryT.getD p.1 0 : ℝ≥0))
            ≤ 33 * ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ (logCapBits - 64)) * ((mchgDrawC p.1 : ℝ≥0) * (queryT.getD p.1 0 : ℝ≥0)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog bot_le) bot_le
          _ = (2 : ℝ≥0) ^ 64 * (num : ℝ≥0) := by simp only [num]; push_cast; ring
          _ ≤ (2 : ℝ≥0) ^ 64 * ((den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0)) :=
              mul_le_mul_of_nonneg_left hceilR bot_le
          _ = 32 * (((num + den - 1) / den : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ p.2) := by
              simp only [den]; push_cast; ring
      · have : prob (fun _ L => j.val < 2 ^ p.2 ∧ mchgL0Max p.1 p.2 <
          boundedCount (fun _ _ => True)
            (fun _ _ a => powOK6T (queryT.getD p.1 0) a = true ∧ drawHitsNode p.1 p.2 j.val a) logCap L) G [] = 0 := by
          rw [prob_eq_expect]
          refine le_antisymm ?_ bot_le
          calc expect (ind _) G []
              ≤ expect (fun _ _ => 0) G [] := expect_mono (fun _ _ => by simp [ind, hj]) G []
            _ = 0 := expect_const 0 G []
        rw [this]; exact bot_le
    calc ∑ j : Fin (2 ^ 26), _ ≤ ∑ _j : Fin (2 ^ 26), ((2 : ℝ≥0)⁻¹ ^ 185) := Finset.sum_le_sum fun j _ => hj_le j
      _ = (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc ∑ i : Fin mchgTruncDepths.length, _
      ≤ ∑ _i : Fin mchgTruncDepths.length, ((2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185) :=
        Finset.sum_le_sum fun i _ => heach i
    _ ≤ 64 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (64 : ℝ≥0)]
        have hle : (mchgTruncDepths.length : ℝ≥0) ≤ 64 := by exact_mod_cast mchgTruncDepths_length_le
        exact mul_le_mul_of_nonneg_right hle bot_le

theorem prob_badLoad1_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadLoad1 L) G [] ≤ 64 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
  classical
  have hsub : ∀ (_x : α) (L : Log), BadLoad1 L → ∃ i ∈ (Finset.univ : Finset (Fin mchgTruncDepths.length)),
      ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))),
      j.val < 2 ^ (mchgTruncDepths[i]).2 ∧
      mchgL1Max (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 <
        boundedCount (isPowCont (mchgTruncDepths[i]).1)
          (fun _ _ a => drawHitsNode (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 j.val a)
          (mchgDrawKq (mchgTruncDepths[i]).1 * mchgPMax (mchgTruncDepths[i]).1) L := by
    intro _ L ⟨p, hp, j, hj, hgt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hok := mchgTruncDepths_ok mchgTruncDepths[i] (List.getElem_mem hi)
    have hd26 : (mchgTruncDepths[i]).2 ≤ 26 := le_trans hok.2.2.1 (mchgTreeHt_le26 hok.1)
    have hj26 : j < 2 ^ 26 := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) hd26)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, ⟨j, hj26⟩, Finset.mem_univ _, hj, hgt⟩
  refine (prob_mono (fun x L h => hsub x L h) G []).trans ?_
  refine (prob_exists_le Finset.univ _ G []).trans ?_
  have heach : ∀ i : Fin mchgTruncDepths.length,
      prob (fun _ L => ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))), j.val < 2 ^ (mchgTruncDepths[i]).2 ∧
          mchgL1Max (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 <
            boundedCount (isPowCont (mchgTruncDepths[i]).1)
              (fun _ _ a => drawHitsNode (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 j.val a)
              (mchgDrawKq (mchgTruncDepths[i]).1 * mchgPMax (mchgTruncDepths[i]).1) L) G [] ≤
        (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
    intro i
    set p := mchgTruncDepths[i]
    have hok := mchgTruncDepths_ok p (List.getElem_mem i.isLt)
    refine (prob_exists_le Finset.univ _ G []).trans ?_
    have hj_le : ∀ j : Fin (2 ^ 26),
        prob (fun _ L => j.val < 2 ^ p.2 ∧ mchgL1Max p.1 p.2 <
          boundedCount (isPowCont p.1) (fun _ _ a => drawHitsNode p.1 p.2 j.val a)
            (mchgDrawKq p.1 * mchgPMax p.1) L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
      intro j
      by_cases hj : j.val < 2 ^ p.2
      · refine (prob_mono (fun _ _ h => h.2) G []).trans ?_
        set num := 33 * mchgDrawKq p.1 * mchgDrawC p.1 * mchgPMax p.1
        set den := 32 * 2 ^ p.2
        refine prob_boundedCount_gt_le _ _ (mchgDrawKq p.1 * mchgPMax p.1)
          ((num + den - 1) / den) (mchgL1Max p.1 p.2)
          ((mchgDrawC p.1 : ℝ≥0) / (2 : ℝ≥0) ^ p.2)
          (fun _ _ _ => card_drawHitsNode_le hok.1 hok.2.2.1 hj) ?_ (le_rfl) G
        have hden0 : 0 < den := by positivity
        have hceil : num ≤ den * ((num + den - 1) / den) := by
          have := Nat.div_add_mod (num + den - 1) den
          have hmod := Nat.mod_lt (num + den - 1) hden0
          omega
        have hceilR : (num : ℝ≥0) ≤ (den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0) := by
          exact_mod_cast hceil
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        calc (33 : ℝ≥0) * ((mchgDrawKq p.1 * mchgPMax p.1 : ℕ) : ℝ≥0) * (mchgDrawC p.1 : ℝ≥0)
            = (num : ℝ≥0) := by simp only [num]; push_cast; ring
          _ ≤ (den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0) := hceilR
          _ = 32 * (((num + den - 1) / den : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ p.2 := by
              simp only [den]; push_cast; ring
      · have : prob (fun _ L => j.val < 2 ^ p.2 ∧ mchgL1Max p.1 p.2 <
          boundedCount (isPowCont p.1) (fun _ _ a => drawHitsNode p.1 p.2 j.val a)
            (mchgDrawKq p.1 * mchgPMax p.1) L) G [] = 0 := by
          rw [prob_eq_expect]
          refine le_antisymm ?_ bot_le
          calc expect (ind _) G []
              ≤ expect (fun _ _ => 0) G [] := expect_mono (fun _ _ => by simp [ind, hj]) G []
            _ = 0 := expect_const 0 G []
        rw [this]; exact bot_le
    calc ∑ j : Fin (2 ^ 26), _ ≤ ∑ _j : Fin (2 ^ 26), ((2 : ℝ≥0)⁻¹ ^ 185) := Finset.sum_le_sum fun j _ => hj_le j
      _ = (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc ∑ i : Fin mchgTruncDepths.length, _
      ≤ ∑ _i : Fin mchgTruncDepths.length, ((2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185) :=
        Finset.sum_le_sum fun i _ => heach i
    _ ≤ 64 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (64 : ℝ≥0)]
        have hle : (mchgTruncDepths.length : ℝ≥0) ≤ 64 := by exact_mod_cast mchgTruncDepths_length_le
        exact mul_le_mul_of_nonneg_right hle bot_le

theorem prob_badOff_le {α : Type} (G : OProg α) (n : ℕ)
    (hG : ∀ H, (G.queries H).length ≤ n) (_hn : n ≤ logCap) :
    prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  by_cases hn0 : n = 0
  · subst hn0
    cases G with
    | ret x => simp [prob, ind, not_badOff_nil]
    | query q c =>
      exfalso; obtain ⟨H, hH⟩ := exists_consistent []
      exact Nat.not_succ_le_zero _ (hG H)
  · have h1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (show 1 ≤ n by omega)
    have hP := prob_badPow_le G
    have hL0 := prob_badLoad0_le G
    have hL1 := prob_badLoad1_le G
    have hu1 : prob (fun _ L => BadOff L) G [] ≤
        prob (fun _ L => BadPow L) G [] +
        (prob (fun _ L => BadLoad0 L) G [] + prob (fun _ L => BadLoad1 L) G []) := by
      refine (prob_or_le _ _ G []).trans (add_le_add le_rfl ?_)
      exact prob_or_le _ _ G []
    refine hu1.trans ?_
    refine (add_le_add hP (add_le_add hL0 hL1)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 bot_le)
    rw [one_mul, ← NNReal.coe_le_coe]; push_cast; norm_num

/-! ## 6. Exact MCHG Tree Combinatorics (`reachEntries`, `reachDigestsAt`, `NonCanon`, `ValidRows`) -/

open Classical in
/-- Reachable `(j, entry)` pairs at depth `d` of `tree` from `root` using entries in `L`. -/
noncomputable def reachEntries (L : Log) (tree : ℕ) (root : Digest) :
    ℕ → Finset (ℕ × (ByteArray × Digest))
  | 0 => (L.toFinset.filter fun e =>
      e.2 = root ∧ mchgMeta e.1 = some (true, tree, 0, 0, 32)).image fun e => (0, e)
  | d + 1 =>
    let bw := mchgBytes tree (d + 1)
    let prev := reachEntries L tree root d
    let targets : Finset (ℕ × Digest) := prev.biUnion fun pe =>
      {(2 * pe.1, childMchg bw pe.2.1 0), (2 * pe.1 + 1, childMchg bw pe.2.1 1)}
    (L.toFinset.filter fun e =>
      match mchgMeta e.1 with
      | some (_, t, d', j, _) => t = tree ∧ d' = d + 1 ∧ (j, trimMchg bw e.2) ∈ targets
      | none => false).image fun e =>
        match mchgMeta e.1 with
        | some (_, _, _, j, _) => (j, e)
        | none => (0, e)

open Classical in
/-- Reachable target digests at node `(tree, d, j)` (`1 ≤ d`) from `root` using parents in `L`. -/
noncomputable def reachDigestsAt (L : Log) (tree : ℕ) (root : Digest) (d j : ℕ) : Finset Digest :=
  ((reachEntries L tree root (d - 1)).filter fun pe => pe.1 = j / 2).image fun pe =>
    childMchg (mchgBytes tree d) pe.2.1 (j % 2)

/-- Canonical first-preimage descent in frozen commit log `Lc` down to `(tree, d, j)`. -/
def canonEntry (Lc : Log) (tree : ℕ) (root : Digest) : ℕ → ℕ → Option (ByteArray × Digest)
  | 0, j =>
    if j = 0 then Lc.find? fun e => decide (e.2 = root ∧ mchgMeta e.1 = some (true, tree, 0, 0, 32))
    else none
  | d + 1, j =>
    let bw := mchgBytes tree (d + 1)
    (canonEntry Lc tree root d (j / 2)).bind fun ep =>
      Lc.find? fun e =>
        (match mchgMeta e.1 with | some (_, t, d', j', _) => decide (t = tree ∧ d' = d + 1 ∧ j' = j) | none => false) &&
        decide (trimMchg bw e.2 = childMchg bw ep.1 (j % 2))

open Classical in
theorem mem_reachEntries_succ {L : Log} {tree d j : ℕ} {root : Digest} {e : ByteArray × Digest} :
    (j, e) ∈ reachEntries L tree root (d + 1) ↔
      e ∈ L ∧ (∃ isInt bw, mchgMeta e.1 = some (isInt, tree, d + 1, j, bw)) ∧
      ∃ ep, (j / 2, ep) ∈ reachEntries L tree root d ∧
        trimMchg (mchgBytes tree (d + 1)) e.2 = childMchg (mchgBytes tree (d + 1)) ep.1 (j % 2) := by
  conv_lhs => unfold reachEntries
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨e', ⟨he', hmeta⟩, heq⟩
    cases hm : mchgMeta e'.1 with
    | none => simp [hm] at hmeta
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm] at hmeta heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, rfl, pe, hpe, hside⟩ := hmeta
      refine ⟨he', ⟨isInt, bw, hm⟩, pe.2, ?_⟩
      rcases hside with ⟨hj0, hdig⟩ | ⟨hj1, hdig⟩
      · have hdiv : j / 2 = pe.1 := by omega
        have hmod : j % 2 = 0 := by omega
        rw [hdiv, hmod]; exact ⟨hpe, hdig⟩
      · have hdiv : j / 2 = pe.1 := by omega
        have hmod : j % 2 = 1 := by omega
        rw [hdiv, hmod]; exact ⟨hpe, hdig⟩
  · rintro ⟨he, ⟨isInt, bw, hm⟩, ep, hep, hdig⟩
    refine ⟨e, ⟨he, ?_⟩, ?_⟩
    · simp only [hm, true_and]
      refine ⟨(j / 2, ep), hep, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
      · left; exact ⟨by omega, by simpa [h0] using hdig⟩
      · right; exact ⟨by omega, by simpa [h1] using hdig⟩
    · simp [hm]

open Classical in
/-- Under `¬ BadTop28 L ∧ ¬ BadMchg L`, the distinct hit-node count at any valid depth `d ∈ [1..H]` is `≤ mchgCap tree d - 1`. -/
theorem mchgNodeHits_lt_cap {L : Log} (h28 : ¬ BadTop28 L) (hM : ¬ BadMchg L)
    {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) :
    mchgNodeHits tree d L ≤ mchgCap tree d - 1 := by
  by_cases hlt : mchgBytes tree d < mchgTopBytes
  · have hmem := mem_mchgTruncDepths ht hd1 hd2 hlt
    have hnot : ¬ mchgCap tree d ≤ mchgNodeHits tree d L := fun hge => hM ⟨(tree, d), hmem, hge⟩
    omega
  · have h28eq : mchgBytes tree d = mchgTopBytes := by
      have hle : mchgBytes tree d ≤ mchgTopBytes := by
        have hcheck : (List.range 3).all (fun t =>
            (List.range (mchgTreeHt t)).all (fun k => decide (mchgBytes t (k + 1) ≤ mchgTopBytes))) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
        have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
        have hd' : d - 1 + 1 = d := by omega
        rw [hd'] at h2
        exact of_decide_eq_true h2
      omega
    have hempty : mchgHitNodes tree d L = ∅ := by
      unfold mchgHitNodes
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨t, htl, hm⟩
      rw [List.getElem?_eq_getElem htl] at hm
      obtain ⟨isInt, hmq, hmem⟩ := hm
      exact h28 ⟨t, htl, tree, d, hd1, h28eq, isInt, j, hmq, hmem⟩
    simp [mchgNodeHits, hempty]

open Classical in
/-- `CANON-RETRO` canonical target set: `reachDigestsAt` if unique (`card ≤ 1`), else `∅`. -/
noncomputable def canonTarget (Lq : Log) (tree : ℕ) (root : Digest) (d j : ℕ) : Finset Digest :=
  if (reachDigestsAt Lq tree root d j).card ≤ 1 then reachDigestsAt Lq tree root d j else ∅

open Classical in
/-- Unconditional `CANON-RETRO` cardinality bound: `(canonTarget ...).card ≤ mchgRMax tree d = 1`. -/
theorem card_canonTarget_le (Lq : Log) (tree : ℕ) (root : Digest) (d j : ℕ) :
    (canonTarget Lq tree root d j).card ≤ mchgRMax tree d := by
  unfold canonTarget mchgRMax
  split_ifs with h
  · exact h
  · simp

open Classical in
/-- Ambiguous leaf set at log `L` for `tree`: union of all leaf subtrees descending from any hit node `j ∈ mchgHitNodes tree d L`. -/
noncomputable def mchgAmbigLeaves (L : Log) (tree : ℕ) : Finset ℕ :=
  (Finset.range (mchgTreeHt tree)).biUnion fun k =>
    let d := k + 1
    let H := mchgTreeHt tree
    (mchgHitNodes tree d L).biUnion fun j =>
      (Finset.range (2 ^ (H - d))).image fun r => j * 2 ^ (H - d) + r

open Classical in
/-- Exact `PHI-DISJ-E1` ambiguous leaf cardinality bound: `(mchgAmbigLeaves L tree).card ≤ deltaA tree`. -/
theorem card_mchgAmbigLeaves_le {L : Log} (h28 : ¬ BadTop28 L) (hM : ¬ BadMchg L)
    {tree : ℕ} (ht : tree < 3) :
    (mchgAmbigLeaves L tree).card ≤ deltaA tree := by
  unfold mchgAmbigLeaves
  have h1 : ((Finset.range (mchgTreeHt tree)).biUnion fun k =>
      (mchgHitNodes tree (k + 1) L).biUnion fun j =>
        (Finset.range (2 ^ (mchgTreeHt tree - (k + 1)))).image fun r =>
          j * 2 ^ (mchgTreeHt tree - (k + 1)) + r).card ≤
      ∑ k ∈ Finset.range (mchgTreeHt tree), (mchgCap tree (k + 1) - 1) * 2 ^ (mchgTreeHt tree - (k + 1)) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k hk => ?_)
    have hklt : k < mchgTreeHt tree := Finset.mem_range.mp hk
    refine (Finset.card_biUnion_le_card_mul _ _ (2 ^ (mchgTreeHt tree - (k + 1))) fun j _ => ?_).trans ?_
    · exact Finset.card_image_le.trans (by rw [Finset.card_range])
    · exact Nat.mul_le_mul_right _ (mchgNodeHits_lt_cap h28 hM ht (by omega) (by omega))
  have hsum_eq : ∀ (n : ℕ) (f : ℕ → ℕ), ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
  have hda : ∑ k ∈ Finset.range (mchgTreeHt tree), (mchgCap tree (k + 1) - 1) * 2 ^ (mchgTreeHt tree - (k + 1)) =
      deltaA tree := by
    rw [hsum_eq]
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> rfl
  exact h1.trans_eq hda

open Classical in
theorem not_mem_hitNodes_of_clean {L : Log} {tree p d : ℕ}
    (hp_lt : p < 2 ^ mchgTreeHt tree) (hclean : p ∉ mchgAmbigLeaves L tree)
    (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) :
    p / 2 ^ (mchgTreeHt tree - d) ∉ mchgHitNodes tree d L := by
  intro hhit
  apply hclean
  unfold mchgAmbigLeaves
  refine Finset.mem_biUnion.mpr ⟨d - 1, Finset.mem_range.mpr (by omega), ?_⟩
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq]
  refine Finset.mem_biUnion.mpr ⟨p / 2 ^ (mchgTreeHt tree - d), hhit, ?_⟩
  refine Finset.mem_image.mpr ⟨p % 2 ^ (mchgTreeHt tree - d), Finset.mem_range.mpr (Nat.mod_lt p (by positivity)), ?_⟩
  have hdiv := Nat.div_add_mod p (2 ^ (mchgTreeHt tree - d))
  rw [Nat.mul_comm] at hdiv
  exact hdiv

open Classical in
/-- Core `CANON-RETRO` uniqueness theorem: for any clean leaf `p < 2^H` with `p ∉ mchgAmbigLeaves (L.take jq) tree`,
every reachable entry at every ancestor `(d, p / 2^(H - d))` in `L.take jq` equals `canonEntry (L.take jc)`. -/
theorem clean_leaf_unique_canon {L : Log} (hfb : ¬ FullBad L)
    {tree jc jq p : ℕ} (ht : tree < 3) (hjcq : jc ≤ jq) (hjq : jq ≤ L.length) (root : Digest)
    (hroot_before : ∀ e ∈ L.take jq, e.2 = root → e ∈ L.take jc)
    (hp_lt : p < 2 ^ mchgTreeHt tree) (hclean : p ∉ mchgAmbigLeaves (L.take jq) tree) :
    ∀ d ≤ mchgTreeHt tree, ∀ e,
      (p / 2 ^ (mchgTreeHt tree - d), e) ∈ reachEntries (L.take jq) tree root d →
      some e = canonEntry (L.take jc) tree root d (p / 2 ^ (mchgTreeHt tree - d)) := by
  set H := mchgTreeHt tree
  set Lc := L.take jc
  set Lq := L.take jq
  have hpre : Lc <+: Lq := by
    have htake : Lc = Lq.take jc := by simp only [Lc, Lq, List.take_take, Nat.min_eq_left hjcq]
    rw [htake]; exact List.take_prefix _ _
  have hLq_pre : Lq <+: L := List.take_prefix _ _
  obtain ⟨suf, hsuf⟩ := hLq_pre
  have hfb_q : ¬ FullBad Lq := not_fullBad_of_append (hsuf ▸ hfb)
  have hndF : (Lq.map Prod.fst).Nodup := Classical.byContradiction fun h => hfb_q (Or.inl h)
  have hndS : (Lq.map Prod.snd).Nodup := Classical.byContradiction fun h => hfb_q (Or.inr (Or.inl h))
  intro d
  induction d with
  | zero =>
    intro _ e heR
    have hj0 : p / 2 ^ (H - 0) = 0 := Nat.div_eq_of_lt (by simpa [H] using hp_lt)
    rw [hj0] at heR ⊢
    simp only [reachEntries, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Prod.mk.injEq] at heR
    obtain ⟨e', ⟨heq, her, hem⟩, _, hre⟩ := heR
    subst hre
    have hec : e' ∈ Lc := hroot_before e' heq her
    unfold canonEntry; rw [ite_eq_left rfl]
    cases hf : Lc.find? (fun x => decide (x.2 = root ∧ mchgMeta x.1 = some (true, tree, 0, 0, 32))) with
    | none =>
      have := List.find?_eq_none.mp hf e' hec; simp [her, hem] at this
    | some e₁ =>
      have h1 : e₁ ∈ Lq := hpre.subset (List.mem_of_find?_eq_some hf)
      have h2 : e₁.2 = root := (of_decide_eq_true (List.find?_some
        (p := fun x : ByteArray × Digest => decide (x.2 = root ∧ mchgMeta x.1 = some (true, tree, 0, 0, 32))) hf)).1
      rw [List.inj_on_of_nodup_map hndS h1 heq (h2.trans her.symm)]
  | succ d ih =>
    intro hd e heR
    set bw := mchgBytes tree (d + 1)
    set j := p / 2 ^ (H - (d + 1))
    have hj_lt : j < 2 ^ (d + 1) := by
      have hpow : 2 ^ H = 2 ^ (d + 1) * 2 ^ (H - (d + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hd]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hp_lt)
    have hj_div : j / 2 = p / 2 ^ (H - d) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show H - (d + 1) + 1 = H - d by omega]
    obtain ⟨heLq, ⟨isInt, bw', hm⟩, ep, hepR, hdig⟩ := mem_reachEntries_succ.mp heR
    have hbw' : bw' = bw := (mchgMeta_bounds hm).2.2.2.1
    rw [hbw'] at hm
    have hep_can : some ep = canonEntry Lc tree root d (j / 2) := by
      rw [hj_div] at hepR ⊢
      exact ih (by omega) ep hepR
    have hep_in_Lc : ep ∈ Lc := by
      cases d with
      | zero =>
        unfold canonEntry at hep_can; split_ifs at hep_can
        exact List.mem_of_find?_eq_some hep_can.symm
      | succ d' =>
        unfold canonEntry at hep_can
        obtain ⟨_, _, hf⟩ := Option.bind_eq_some_iff.mp hep_can.symm
        exact List.mem_of_find?_eq_some hf
    have hep_meta : ∃ bwp, mchgMeta ep.1 = some (true, tree, d, j / 2, bwp) := by
      cases d with
      | zero =>
        simp only [reachEntries, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Prod.mk.injEq] at hepR
        obtain ⟨e', ⟨_, _, hm'⟩, hj0', rfl⟩ := hepR
        exact ⟨32, by rwa [← hj0']⟩
      | succ d' =>
        obtain ⟨_, ⟨isIntP, bwp, hmP⟩, _⟩ := mem_reachEntries_succ.mp hepR
        have hbP := mchgMeta_bounds hmP
        have hltH : d' + 1 < mchgTreeHt tree := by omega
        have htP : isIntP = true := hbP.2.2.2.2.1.mpr hltH
        exact ⟨bwp, htP ▸ hmP⟩
    have hj_notHit : j ∉ mchgHitNodes tree (d + 1) Lq :=
      not_mem_hitNodes_of_clean hp_lt hclean (by omega) hd
    let idxOf : (ByteArray × Digest) → ℕ := fun x => Lq.idxOf x
    have hlt : idxOf e < Lq.length := List.idxOf_lt_length_of_mem heLq
    have hget : Lq[idxOf e]'hlt = e := List.getElem_idxOf _
    have hLc_len : Lc.length = jc := by rw [List.length_take]; exact Nat.min_eq_left (by omega)
    have hLq_len : Lq.length = jq := by rw [List.length_take]; exact Nat.min_eq_left hjq
    -- First show `e ∈ Lc`; otherwise `idxOf e ≥ jc > idxOf ep`, triggering a parent hit at `j`!
    have heLc : e ∈ Lc := by
      by_contra hnotLc
      have hidx_ge_jc : jc ≤ idxOf e := by
        by_contra hlt_jc
        apply hnotLc
        have htake : Lc = Lq.take jc := by rw [List.take_take, Nat.min_eq_left hjcq]
        rw [htake, ← hget]
        have ht2 : idxOf e < (Lq.take jc).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := idxOf e) (h := ht2)]
        exact List.getElem_mem ht2
      have hep_in_take : ep ∈ Lq.take (idxOf e) := by
        have htake : Lc = (Lq.take (idxOf e)).take jc := by
          simp only [Lc, Lq, List.take_take]; congr 1; omega
        rw [htake] at hep_in_Lc
        exact List.mem_of_mem_take hep_in_Lc
      obtain ⟨bwp, hmp⟩ := hep_meta
      apply hj_notHit
      unfold mchgHitNodes
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, idxOf e, hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, hget]
      refine ⟨isInt, hm, Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨ep, List.mem_filter.mpr ⟨hep_in_take, ?_⟩, hdig.symm⟩))⟩
      simp [hmp]
    -- Now `e ∈ Lc` satisfies `pred`; if `canonEntry` returned an earlier `e₁ ≠ e`, it triggers a self hit at `j`!
    let pred : (ByteArray × Digest) → Bool := fun x =>
      (match mchgMeta x.1 with | some (_, t, d', j', _) => decide (t = tree ∧ d' = d + 1 ∧ j' = j) | none => false) &&
      decide (trimMchg bw x.2 = childMchg bw ep.1 (j % 2))
    have hcan_eq : canonEntry Lc tree root (d + 1) j = Lc.find? pred := by
      unfold canonEntry; rw [← hep_can]; rfl
    have hpred_e : pred e = true := by
      simp only [pred, hm, bw, hdig, Bool.and_eq_true, decide_eq_true_eq, and_self]
    rw [hcan_eq]
    cases hf : Lc.find? pred with
    | none =>
      exact absurd hpred_e (List.find?_eq_none.mp hf e heLc)
    | some e₁ =>
      by_contra hne1
      have hne_e : e ≠ e₁ := fun h => hne1 (by rw [h])
      obtain ⟨hp1, i1, hi1_lt, hLc_i1, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
      have hLq_i1 : Lq[i1]'(by omega) = e₁ := by
        rw [← hLc_i1]; simp only [Lc, Lq, List.getElem_take]
      have hidx_e_lt_jc : idxOf e < jc := by
        obtain ⟨i2, hi2, hLc_i2⟩ := List.mem_iff_getElem.mp heLc
        have hLq_i2 : Lq[i2]'(by omega) = e := by
          rw [← hLc_i2]; simp only [Lc, Lq, List.getElem_take]
        have heq_q : (Lq[idxOf e]'hlt).1 = (Lq[i2]'(by omega)).1 := by rw [hget, hLq_i2]
        have := List.nodup_iff_injective_getElem.mp hndF (a₁ := ⟨idxOf e, by simpa using hlt⟩)
          (a₂ := ⟨i2, by simpa using (show i2 < Lq.length by omega)⟩) (by simpa using heq_q)
        have hi_eq : idxOf e = i2 := congrArg Fin.val this
        omega
      have hi1_lt_e : i1 < idxOf e := by
        by_contra hge
        have hlt_or : idxOf e < i1 := by
          have hne_idx : idxOf e ≠ i1 := fun h => hne_e (by rw [← hget, ← hLq_i1]; simp [h])
          omega
        have hnot := hmin (idxOf e) hlt_or
        have hLc_e : Lc[idxOf e]'(by omega) = e := by
          calc Lc[idxOf e]'(by omega) = L[idxOf e]'(by omega) := List.getElem_take
            _ = Lq[idxOf e]'hlt := List.getElem_take.symm
            _ = e := hget
        rw [hLc_e] at hnot
        simp [hpred_e] at hnot
      have he1_take : e₁ ∈ Lq.take (idxOf e) := by
        rw [← hLq_i1]
        have ht1 : i1 < (Lq.take (idxOf e)).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := i1) (h := ht1)]
        exact List.getElem_mem ht1
      obtain ⟨hp1a, hp1b⟩ := Bool.and_eq_true_iff.mp hp1
      have htrim1 : trimMchg bw e₁.2 = trimMchg bw e.2 := (of_decide_eq_true hp1b).trans hdig.symm
      apply hj_notHit
      unfold mchgHitNodes
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, idxOf e, hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, hget]
      exact ⟨isInt, hm, Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨e₁, List.mem_filter.mpr ⟨he1_take, hp1a⟩, htrim1⟩))⟩

open Classical in
/-- Along any clean leaf `p ∉ mchgAmbigLeaves (L.take jq) tree`, every ancestor `(d', p / 2^(H - d'))`
has at most one reachable digest, so `canonTarget = reachDigestsAt`! -/
theorem canonTarget_eq_of_clean {L : Log} (hfb : ¬ FullBad L)
    {tree jc jq p d' : ℕ} (ht : tree < 3) (hjcq : jc ≤ jq) (hjq : jq ≤ L.length) (root : Digest)
    (hroot_before : ∀ e ∈ L.take jq, e.2 = root → e ∈ L.take jc)
    (hp_lt : p < 2 ^ mchgTreeHt tree) (hclean : p ∉ mchgAmbigLeaves (L.take jq) tree)
    (hd1 : 1 ≤ d') (hd2 : d' ≤ mchgTreeHt tree) :
    canonTarget (L.take jq) tree root d' (p / 2 ^ (mchgTreeHt tree - d')) =
      reachDigestsAt (L.take jq) tree root d' (p / 2 ^ (mchgTreeHt tree - d')) := by
  unfold canonTarget
  refine if_pos ?_
  unfold reachDigestsAt
  refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun x hx y hy => ?_)
  obtain ⟨hxR, hx1⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyR, hy1⟩ := Finset.mem_filter.mp hy
  have hdiv : p / 2 ^ (mchgTreeHt tree - d') / 2 = p / 2 ^ (mchgTreeHt tree - (d' - 1)) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show mchgTreeHt tree - d' + 1 = mchgTreeHt tree - (d' - 1) by omega]
  rw [hdiv] at hx1 hy1
  have hcx := clean_leaf_unique_canon hfb ht hjcq hjq root hroot_before hp_lt hclean (d' - 1) (by omega) x.2
    (by rwa [← hx1])
  have hcy := clean_leaf_unique_canon hfb ht hjcq hjq root hroot_before hp_lt hclean (d' - 1) (by omega) y.2
    (by rwa [← hy1])
  have h2 : x.2 = y.2 := Option.some.inj (hcx.trans hcy.symm)
  exact Prod.ext (hx1.trans hy1.symm) h2

/-! ## Parameterized 2-level (`tree < 2`) MCHG query codec for exact odd leaf tags (`245, 261, 373, 501, 509, 645 B`) -/

/-- Parameterized 2-level MCHG internal-node tag byte (`0xF0 + widthCode`). -/
def hdr5InternalTag2L (wcode : ℕ → ℕ) (bytesFn : ℕ → ℕ → ℕ) (tree d : ℕ) : UInt8 :=
  (0xF0 + wcode (bytesFn tree d)).toUInt8

/-- Parameterized 2-level MCHG leaf tag byte (`0xE0 + widthCode`). -/
def hdr5LeafTag2L (wcode : ℕ → ℕ) (htFn : ℕ → ℕ) (bytesFn : ℕ → ℕ → ℕ) (tree : ℕ) : UInt8 :=
  (0xE0 + wcode (bytesFn tree (htFn tree))).toUInt8

/-- Parameterized 2-level MCHG internal query (`69 B`, `tree < 2`). -/
def pathQueryMchg2L (wcode : ℕ → ℕ) (bytesFn : ℕ → ℕ → ℕ) (tree d j : ℕ)
    (dChild sibling : Digest) (b : ℕ) : ByteArray :=
  let bw := bytesFn tree (d + 1)
  let cur := trimMchg bw dChild
  let sib := trimMchg bw sibling
  let pair := if b = 0 then cur.toList ++ sib.toList else sib.toList ++ cur.toList
  toQ (pair ++ hdr5Bytes (hdr5InternalTag2L wcode bytesFn tree d) (mchgNodeId tree d j))

/-- Parameterized 2-level MCHG leaf query (`rowBytes.length + 5`, odd tag in `{245, 261, 373, 501, 509, 645}`). -/
def leafQueryMchg2L (wcode : ℕ → ℕ) (htFn : ℕ → ℕ) (bytesFn : ℕ → ℕ → ℕ)
    (tree p : ℕ) (rowBytes : Bytes) : ByteArray :=
  toQ (rowBytes ++ hdr5Bytes (hdr5LeafTag2L wcode htFn bytesFn tree) (mchgNodeId tree (htFn tree) p))

/-- Parameterized 2-level (`tree < 2`) MCHG metadata decoder supporting all exact odd leaf tags
(`245, 261, 349, 373, 501, 509, 645 B`). -/
def mchgMeta2L (wcode : ℕ → ℕ) (htFn leafBytesFn : ℕ → ℕ) (bytesFn : ℕ → ℕ → ℕ)
    (q : ByteArray) : Option (Bool × ℕ × ℕ × ℕ × ℕ) :=
  if q.size = 69 ∨ q.size = 245 ∨ q.size = 261 ∨ q.size = 349 ∨
      q.size = 373 ∨ q.size = 501 ∨ q.size = 509 ∨ q.size = 645 then
    match mchgHdr5Parts q with
    | none => none
    | some (tag, nid) =>
      let tree := nid / 2 ^ 29
      let rem := nid % 2 ^ 29
      if tree < 2 ∧ 1 ≤ rem then
        let d := Nat.log 2 rem
        let j := rem - 2 ^ d
        let H := htFn tree
        if d ≤ H ∧ j < 2 ^ d then
          let bw := bytesFn tree d
          if q.size = 69 then
            if d < H ∧ tag = hdr5InternalTag2L wcode bytesFn tree d then some (true, tree, d, j, bw) else none
          else
            if d = H ∧ q.size = leafBytesFn tree + 5 ∧ tag = hdr5LeafTag2L wcode htFn bytesFn tree then
              some (false, tree, d, j, bw)
            else none
        else none
      else none
  else none

theorem mchgMeta2L_qTag {wcode htFn leafBytesFn bytesFn} {q : ByteArray} {m}
    (h : mchgMeta2L wcode htFn leafBytesFn bytesFn q = some m) : qTag q = 1 := by
  unfold mchgMeta2L at h
  by_cases hsz : q.size = 69 ∨ q.size = 245 ∨ q.size = 261 ∨ q.size = 349 ∨
      q.size = 373 ∨ q.size = 501 ∨ q.size = 509 ∨ q.size = 645
  · unfold qTag qTagLen
    rcases hsz with hsz | hsz | hsz | hsz | hsz | hsz | hsz | hsz <;> simp [hsz]
  · rw [ite_eq_right hsz] at h; cases h

theorem mchgMeta2L_pathQuery {wcode htFn leafBytesFn bytesFn} {tree d j : ℕ}
    (ht : tree < 2) (hH : htFn tree ≤ 26) (hd : d < htFn tree) (hj : j < 2 ^ d)
    (dC s : Digest) (b : ℕ) :
    mchgMeta2L wcode htFn leafBytesFn bytesFn (pathQueryMchg2L wcode bytesFn tree d j dC s b) =
      some (true, tree, d, j, bytesFn tree d) := by
  have hd26 : d ≤ 26 := le_trans (Nat.le_of_lt hd) hH
  have hn : mchgNodeId tree d j < 2 ^ 32 := mchgNodeId_lt tree d j (by omega) hd26 hj
  have hp : mchgHdr5Parts (pathQueryMchg2L wcode bytesFn tree d j dC s b) =
      some (hdr5InternalTag2L wcode bytesFn tree d, mchgNodeId tree d j) := by
    unfold pathQueryMchg2L; exact mchgHdr5Parts_toQ_append _ _ _ hn
  have hsz : (pathQueryMchg2L wcode bytesFn tree d j dC s b).size = 69 := by
    unfold pathQueryMchg2L; by_cases hb : b = 0 <;> simp [hb]
  have hp26 : 2 ^ d ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hd26
  have hrem_lt : 2 ^ d + j < 2 ^ 29 := by omega
  have hdiv : mchgNodeId tree d j / 2 ^ 29 = tree := by unfold mchgNodeId; omega
  have hmod : mchgNodeId tree d j % 2 ^ 29 = 2 ^ d + j := by unfold mchgNodeId; omega
  have hlog : Nat.log 2 (2 ^ d + j) = d := log2_pow_add hj
  have hpos : 1 ≤ 2 ^ d + j := by have := Nat.two_pow_pos d; omega
  unfold mchgMeta2L
  simp only [hsz, true_or, ↓reduceIte, hp, hdiv, hmod, ht, hpos, and_self, hlog,
    Nat.add_sub_cancel_left, hd.le, hj, hd]

theorem mchgMeta2L_leafQuery {wcode htFn leafBytesFn bytesFn} {tree p : ℕ}
    (ht : tree < 2) (hH : htFn tree ≤ 26) (hp : p < 2 ^ htFn tree)
    {rowBytes : Bytes} (hlen : rowBytes.length = leafBytesFn tree)
    (htag : isMchgLeafLen (leafBytesFn tree + 5)) :
    mchgMeta2L wcode htFn leafBytesFn bytesFn (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes) =
      some (false, tree, htFn tree, p, bytesFn tree (htFn tree)) := by
  have hn : mchgNodeId tree (htFn tree) p < 2 ^ 32 := mchgNodeId_lt tree _ p (by omega) hH hp
  have hparts : mchgHdr5Parts (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes) =
      some (hdr5LeafTag2L wcode htFn bytesFn tree, mchgNodeId tree (htFn tree) p) := by
    unfold leafQueryMchg2L; exact mchgHdr5Parts_toQ_append _ _ _ hn
  have hsz : (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = leafBytesFn tree + 5 := by
    unfold leafQueryMchg2L; simp [hlen]
  have hsz_in : (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 69 ∨
      (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 245 ∨
      (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 261 ∨
      (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 349 ∨
      (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 373 ∨
      (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 501 ∨
      (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 509 ∨
      (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size = 645 := by
    rw [hsz]; exact Or.inr htag
  have hne69 : (leafQueryMchg2L wcode htFn bytesFn tree p rowBytes).size ≠ 69 := by
    rw [hsz]; unfold isMchgLeafLen at htag; rcases htag with h | h | h | h | h | h | h <;> omega
  have hp26 : 2 ^ htFn tree ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hH
  have hrem_lt : 2 ^ htFn tree + p < 2 ^ 29 := by omega
  have hdiv : mchgNodeId tree (htFn tree) p / 2 ^ 29 = tree := by unfold mchgNodeId; omega
  have hmod : mchgNodeId tree (htFn tree) p % 2 ^ 29 = 2 ^ htFn tree + p := by unfold mchgNodeId; omega
  have hlog : Nat.log 2 (2 ^ htFn tree + p) = htFn tree := log2_pow_add hp
  have hpos : 1 ≤ 2 ^ htFn tree + p := by have := Nat.two_pow_pos (htFn tree); omega
  unfold mchgMeta2L
  rw [ite_eq_left hsz_in, hparts]
  dsimp only
  rw [hdiv, hmod, ite_eq_left ⟨ht, hpos⟩]
  rw [hlog, Nat.add_sub_cancel_left, ite_eq_left ⟨le_rfl, hp⟩]
  rw [ite_eq_right hne69, ite_eq_left ⟨rfl, hsz, rfl⟩]

end Lvm.Bip
