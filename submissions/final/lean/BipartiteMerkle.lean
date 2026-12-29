-- Bit-width adaptation from GumbiiDigital, recursion.fast PR 1161, ac56026f (Apache-2.0).
-- MCHG-Merkle height-graded byte-aligned truncation (`28/26/25/24 B` with 5-byte odd-length domain headers
-- `hdr5`, leaving legacy P17 228-bit `TruncatedDigest`/`TruncatedMerkleBad` untouched):
-- * `trimMchg` & `card_trimMchg_fiber` (`32/28/26/25/24 B`, clearing low `32 - bw` bytes of word 3)
-- * `hdr5Internal` / `hdr5Leaf` / `pathQueryMchg` (`69 B`) / `leafQueryMchg` (`261 B`) / `mchgMeta`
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

abbrev trimDigest224 := trimMchg 28

/-- Word-level projection of the third 64-bit answer word for `bw`-byte MCHG truncation (`23 B` clears byte 23). -/
def wordLabelMchg2 (bw : ℕ) (w : BitVec 64) : BitVec 64 :=
  if bw = 23 then w &&& BitVec.ofNat 64 0x00FFFFFFFFFFFFFF else w

/-- Word-level projection of the fourth 64-bit answer word for `bw`-byte MCHG truncation. -/
def wordLabelMchg (bw : ℕ) (w : BitVec 64) : BitVec 64 :=
  if bw < 23 then (w >>> (31 - bw)) <<< (31 - bw)
  else if bw ≤ 24 then 0
  else (w >>> (8 * (32 - bw))) <<< (8 * (32 - bw))

/-! ## 2. Five-byte odd-length domain headers `hdr5` and MCHG queries (`69 / 261 / 229 B`) -/

/-- Tree height `H` for WHIR tree `tree ∈ {0, 1, 2}` (`[25, 24, 24]` for `M_32 = 21` Step-16 `1-SP`). -/
def mchgTreeHt : ℕ → ℕ
  | 0 => 25
  | 1 => 24
  | 2 => 24
  | _ => 0

/-- Profile upper bound on log length (`2 ^ logCapBits`: `2^96` at `96`, `2^120` at `120`). -/
def logCapBound : ℕ := 2 ^ logCapBits

/-- Profile link: `Contract/Security.lean::logCap ≤ 2 ^ logCapBits`. -/
theorem logCap_le_bound : logCap ≤ logCapBound := by
  unfold logCap logCapBound logCapBits; norm_num

/-- Unique 32-bit node ID `((tree << 29) | ((1 << d) + j))` for `tree < 3`, `d ≤ 26`, `j < 2^d`. -/
def mchgNodeId (tree d j : ℕ) : ℕ := tree * 2 ^ 29 + (2 ^ d + j)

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

/-- MCHG leaf query (`261 B` for all three legacy trees): `rowBytes || hdr5Leaf(tree, p)`. -/
def leafQueryMchg (tree p : ℕ) (rowBytes : Bytes) : ByteArray :=
  toQ (rowBytes ++ hdr5Leaf tree p)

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

/-- Query bucket by byte length:
  * `0`: legacy P17 & Pure-Leaf_16 228-bit Merkle (`64` internal node, `256`/`512`/`1024` leaves),
  * `1`: Shape-B & 2L MCHG-Merkle (`69` internal node, `245`/`261`/`229`/`373`/`501`/`509`/`645` leaves — all odd),
  * `3`: Fiat-Shamir and all other queries (full 256-bit answer, zero truncation loss). -/
def qTagLen (n : ℕ) : Fin 4 :=
  if n = 64 ∨ n = 256 ∨ n = 512 ∨ n = 1024 then 0
  else if n = 69 ∨ n = 245 ∨ n = 261 ∨ n = 229 ∨ n = 373 ∨ n = 501 ∨ n = 509 ∨ n = 645 then 1
  else 3

def qTag (q : ByteArray) : Fin 4 := qTagLen q.size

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

theorem mchgTreeHt_le26 {tree : ℕ} (ht : tree < 3) : mchgTreeHt tree ≤ 26 := by
  rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide

/-! ### MCHG exposed targets, top-band `28 B` (`BadTop28`, `PTop`), and truncated hits (`mchgHits`) -/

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

/-! ### Elementary symmetric polynomial `esym` and exact `PHI-DISJ-E1` supermartingale `psiDisj` -/

/-- Truncated MCHG depth list `(tree, d)` across all 3 trees with `mchgBytes tree d < mchgTopBytes`. -/
def mchgTruncDepths : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun tree =>
    ((List.range (mchgTreeHt tree)).map fun k => (tree, k + 1)).filter fun p =>
      decide (mchgBytes p.1 p.2 < mchgTopBytes)

theorem mchgTruncDepths_length_le : mchgTruncDepths.length ≤ 64 := by decide +kernel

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

/-! ### Supporting-tangent potential `H_C` for `PHI-DISJ-E1` (`sumHMchg`) -/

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



/-! ### Track A1: Disjoint `0x40..0x7F` 6-bit MCHG Codec & Idempotence (Zero Legacy Changes) -/

/-- Extended bit width covering `z ∈ 32..63` (`bw ∈ 33..64` -> `193..224` kept bits). -/
def mchgBitWidth6 (bw : ℕ) : ℕ :=
  if bw < 23 then 225 + bw
  else if 33 ≤ bw ∧ bw ≤ 64 then 256 - (bw - 1)
  else 8 * bw

/-- Dropped low bits for `mchgBitWidth6`. -/
def mchgDropBits6 (bw : ℕ) : ℕ := 256 - mchgBitWidth6 bw

/-- Inverse of `mchgDropBits6` across `z ∈ {0, 8, 9..63}`. -/
def mchgBwOfDrop6 (z : ℕ) : ℕ :=
  if z = 0 then 32
  else if z = 8 then 31
  else if 9 ≤ z ∧ z ≤ 31 then 31 - z
  else if 32 ≤ z ∧ z ≤ 63 then z + 1
  else 32

/-- Disjoint `0x40..0x7F` 6-bit tag byte for drop count `z ∈ 32..63`. -/
def tag6Bit (z : ℕ) : ℕ := 64 + z

/-- Single-byte projection for `z ∈ 9..63` (strictly inside word 3: bytes `28..31` for `z ∈ 32..63`). -/
def trimMchgByte6 (z : ℕ) (b : UInt8) (i : ℕ) : UInt8 :=
  if i < 24 then b
  else if i < 24 + z / 8 then 0
  else if i = 24 + z / 8 then ((b.toNat / 2 ^ (z % 8)) * 2 ^ (z % 8)).toUInt8
  else b

theorem trimMchgByte6_in_word3 (z : ℕ) (hz1 : 32 ≤ z) (hz2 : z ≤ 63) :
    28 ≤ 24 + z / 8 ∧ 24 + z / 8 ≤ 31 := by omega

theorem trimMchgByte6_idem (z : ℕ) (b : UInt8) (i : ℕ) :
    trimMchgByte6 z (trimMchgByte6 z b i) i = trimMchgByte6 z b i := by
  unfold trimMchgByte6
  by_cases h1 : i < 24
  · simp [h1]
  · by_cases h2 : i < 24 + z / 8
    · simp [h1, h2]
    · by_cases h3 : i = 24 + z / 8
      · subst h3
        have hn : ¬ (24 + z / 8 < 24) := by omega
        have hn2 : ¬ (24 + z / 8 < 24 + z / 8) := by omega
        have hp : 0 < 2 ^ (z % 8) := Nat.pow_pos (by decide)
        have hb : (b.toNat / 2 ^ (z % 8)) * 2 ^ (z % 8) < 256 :=
          Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) b.toNat_lt
        simp only [hn, hn2, ↓reduceIte, Nat.toUInt8, UInt8.toNat_ofNat',
          Nat.mod_eq_of_lt hb, Nat.mul_div_cancel _ hp]
      · simp [h1, h2, h3]

theorem mchgDropBits6_roundtrip :
    (List.range 64).all (fun z =>
      if z = 0 || z = 8 || (9 ≤ z && z ≤ 63) then
        mchgDropBits6 (mchgBwOfDrop6 z) == z
      else true) = true := by decide

theorem tag6Bit_disjoint_q2_q3 :
    (List.range 32).all (fun i =>
      let b := tag6Bit (32 + i)
      (b / 64) % 4 == 1 && !(128 ≤ b && b ≤ 191) && !(224 ≤ b && b ≤ 255)) = true := by decide

/-- Query width decoder extended with the disjoint `0x40..0x7F` 6-bit band (`H2 v4`). -/
def mchgWidthOfQuery6 (q : ByteArray) : ℕ :=
  match mchgHdr5Parts q with
  | some (tag, _) =>
    if 0xF0 ≤ tag.toNat ∧ tag.toNat ≤ 0xF5 then mchgBytesOfCode (tag.toNat - 0xF0)
    else if 0xE0 ≤ tag.toNat ∧ tag.toNat ≤ 0xE5 then mchgBytesOfCode (tag.toNat - 0xE0)
    else if 0x40 ≤ tag.toNat ∧ tag.toNat < 0x80 then mchgBwOfDrop6 (tag.toNat % 64)
    else if 0x80 ≤ tag.toNat ∧ tag.toNat < 0xC0 then mchgBwOfDrop (tag.toNat % 32)
    else 32
  | none => 32

end Lvm.Bip
