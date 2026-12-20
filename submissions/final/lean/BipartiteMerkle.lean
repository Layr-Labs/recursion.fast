-- MCHG-Merkle height-graded byte-aligned truncation (`31/30/29 B` at logCap `2^120`, with 5-byte odd-length domain
-- headers `hdr5`, leaving the tag-0 `TruncatedDigest`/`TruncatedMerkleBad` untouched):
-- * `trimMchg` & `card_trimMchg_fiber` (`32/31/30/29 B`, clearing low `32 - bw` bytes of word 3)
-- * `hdr5Internal` / `hdr5Leaf` / `pathQueryMchg` (`69 B`) / `leafQueryMchg` (`373/365 B`) / `mchgMeta`
-- * Top-band `31 B` quadratic potential `PTop` (`≤ 1024 · 2^-139` per query) & P17 tag-0 `BadP17`
-- * Exact zero-drift supermartingale `g_C` (`BadMchg`, `≤ 31 · n · 2^-145`)
-- * Base-`33/32` exponential Chernoff bound (`BadPow`, `BadLoad0`, `BadLoad1`, `BadOff ≤ n · 2^-139`)
-- * Exact tree combinatorics: `reachEntries`, `reachDigestsAt` (`≤ mchgRMax`), `NonCanon` (`≤ deltaA`),
--   and `|reachEntries H| ≤ 2^H + deltaA`.
import TruncatedMerkleBad
import Lvm6Params17BS
import Lvm6FSGroupT
import Lvm6WhirPos
import LvmCompileCodec
import RecursionFast.Library.Prob
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm.Bip

open RecursionFast Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimBits projCount)
open LeanVM.Parameters (E E2 K e2OfE eSplit card_E2)
open Lvm6 (powOKT powOK6T powOK6T_iff card_powOKT_prod)
open scoped NNReal

attribute [local irreducible] Finset.univ

/-! ## 1. Byte-aligned digest truncation `trimMchg` (`32 / 31 / 30 / 29 B`) -/

/-- Bytes preserved by `bw`-byte MCHG truncation (`24 ≤ bw ≤ 32`): bytes `0..23` and `24 + (32 - bw)..31`.
Clearing the low `32 - bw` bytes of the fourth 64-bit word preserves lexicographic word order. -/
def keptMchg (bw : ℕ) (i : Fin 32) : Prop := i.val < 24 ∨ 24 + (32 - bw) ≤ i.val

instance (bw : ℕ) (i : Fin 32) : Decidable (keptMchg bw i) := by
  unfold keptMchg; infer_instance

/-- Clear bytes `24 .. 24 + (32 - bw) - 1` of a digest (low `8 * (32 - bw)` bits of word 3). -/
def trimMchg (bw : ℕ) (d : Digest) : Digest :=
  Vector.ofFn fun i : Fin 32 => if keptMchg bw i then d[i] else 0

/-- Trailing cleared bytes (`32 - bw` bytes starting at offset `24`). -/
def trailingBytesMchg (bw : ℕ) (hbw : 24 ≤ bw) (d : Digest) : Fin (32 - bw) → Fin 256 :=
  fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩

theorem trimMchg_byte (bw : ℕ) (d : Digest) (i : Fin 32) :
    digestEquiv (trimMchg bw d) i = if keptMchg bw i then digestEquiv d i else 0 := by
  by_cases h : keptMchg bw i <;> simp [trimMchg, digestEquiv, h]

theorem trimMchg_idempotent (bw : ℕ) (d : Digest) : trimMchg bw (trimMchg bw d) = trimMchg bw d := by
  apply digestEquiv.injective; funext i
  by_cases h : keptMchg bw i <;> simp [trimMchg_byte, h]

theorem trimMchg_32 (d : Digest) : trimMchg 32 d = d := by
  apply digestEquiv.injective; funext i
  have hk : keptMchg 32 i := by unfold keptMchg; omega
  simp [trimMchg_byte, hk]

theorem restoreMchg_injective {bw : ℕ} (hbw : 24 ≤ bw) {a b : Digest}
    (front : trimMchg bw a = trimMchg bw b)
    (back : trailingBytesMchg bw hbw a = trailingBytesMchg bw hbw b) : a = b := by
  apply digestEquiv.injective; funext i
  by_cases low : keptMchg bw i
  · have hfront := congrArg (fun d => digestEquiv d i) front
    simpa only [trimMchg_byte, ite_eq_left low] using hfront
  · have hrange : 24 ≤ i.val ∧ i.val < 24 + (32 - bw) := by unfold keptMchg at low; omega
    let j : Fin (32 - bw) := ⟨i.val - 24, by omega⟩
    have hidx : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
      apply Fin.ext; change 24 + (i.val - 24) = i.val; omega
    have hbytes := congrFun back j
    simpa only [trailingBytesMchg, hidx] using hbytes

theorem card_trailingMchg (bw : ℕ) : Fintype.card (Fin (32 - bw) → Fin 256) = 2 ^ (8 * (32 - bw)) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

open Classical in
theorem card_trimMchg_fiber {bw : ℕ} (hbw : 24 ≤ bw) (target : Digest) :
    (satisfying fun a : Digest => trimMchg bw a = target).card ≤ 2 ^ (8 * (32 - bw)) :=
  (card_fiber_le (A := Digest) (B := Digest) (C := Fin (32 - bw) → Fin 256)
    (trimMchg bw) (trailingBytesMchg bw hbw) target
    (fun _ _ => restoreMchg_injective hbw)).trans (card_trailingMchg bw).le

/-- Word-level projection of the fourth 64-bit answer word for `bw`-byte MCHG truncation. -/
def wordLabelMchg (bw : ℕ) (w : BitVec 64) : BitVec 64 :=
  if bw ≤ 24 then 0 else (w >>> (8 * (32 - bw))) <<< (8 * (32 - bw))

/-! ## 2. Five-byte odd-length domain headers `hdr5` and MCHG queries (`69 / 365 / 373 B`) -/

/-- Tree height `H` for WHIR tree `tree ∈ {0, 1, 2}` (`[26, 25, 23]`). -/
def mchgTreeHt : ℕ → ℕ
  | 0 => 23
  | 1 => 22
  | 2 => 22
  | _ => 0

/-- Raw leaf byte length for WHIR tree `tree ∈ {0, 1, 2}` (`[344, 256, 256]`). -/
def mchgLeafBytes : ℕ → ℕ
  | 0 => 344
  | 1 => 256
  | 2 => 256
  | _ => 0

/-- Constant zero prefix of a leaf query for WHIR tree `tree ∈ {0, 1, 2}` (`[24, 104, 104]` bytes).
With the 32-byte key, a `104 B` zero prefix fills the first Keccak block with input-independent bytes, so the
prover absorbs it once per run; trees 1/2's `365 B` leaf queries then cost 2 permutations each instead of 3.
Tree 0's honest rows begin with ten zero words (the half-slots above the plane lane), so a `24 B` prefix gives
its `373 B` leaf queries the same first block. -/
def mchgLeafPad : ℕ → ℕ
  | 0 => 24
  | _ => 104

/-- Compact width code `0..3` for `{32, 31, 30, 29}` bytes (`32 − bw`). -/
def mchgWidthCode : ℕ → ℕ
  | 32 => 0
  | 31 => 1
  | 30 => 2
  | 29 => 3
  | _ => 0

/-- Inverse of `mchgWidthCode`. -/
def mchgBytesOfCode : ℕ → ℕ
  | 0 => 32
  | 1 => 31
  | 2 => 30
  | 3 => 29
  | _ => 32

theorem mchgBytesOfCode_widthCode {bw : ℕ}
    (h : bw = 32 ∨ bw = 31 ∨ bw = 30 ∨ bw = 29) :
    mchgBytesOfCode (mchgWidthCode bw) = bw := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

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

/-- MCHG leaf query (`373 B` for tree 0, `365 B` for trees 1/2, all odd):
`0^(mchgLeafPad tree) || rowBytes || hdr5Leaf(tree, p)`. -/
def leafQueryMchg (tree p : ℕ) (rowBytes : Bytes) : ByteArray :=
  toQ (List.replicate (mchgLeafPad tree) 0 ++ rowBytes ++ hdr5Leaf tree p)

@[simp] theorem pathQueryMchg_size (tree d j : ℕ) (dC s : Digest) (b : ℕ) :
    (pathQueryMchg tree d j dC s b).size = 69 := by
  unfold pathQueryMchg hdr5Internal
  by_cases hb : b = 0 <;> simp [hb]

@[simp] theorem leafQueryMchg_size (tree p : ℕ) (rowBytes : Bytes) :
    (leafQueryMchg tree p rowBytes).size = mchgLeafPad tree + rowBytes.length + 5 := by
  unfold leafQueryMchg hdr5Leaf; simp; omega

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

/-- Query bucket by byte length:
  * `0`: legacy P17 252-bit Merkle (`64` internal node, `216` (Mask27 level 0), `256`, `512` leaves),
  * `1`: Shape-B MCHG-Merkle (`69` internal node, `365`/`373` leaves — all odd),
  * `3`: Fiat-Shamir and all other queries (full 256-bit answer, zero truncation loss). -/
def qTagLen (n : ℕ) : Fin 4 :=
  if n = 64 ∨ n = 216 ∨ n = 256 ∨ n = 512 then 0
  else if n = 69 ∨ n = 365 ∨ n = 373 then 1
  else 3

def qTag (q : ByteArray) : Fin 4 := qTagLen q.size

theorem qTagLen_64 : qTagLen 64 = 0 := rfl
/-- Control (positive): the Mask27 level-zero leaf length `216` (27 half-slots) is a tag-0 (P17) leaf. -/
theorem qTagLen_216 : qTagLen 216 = 0 := rfl
theorem qTagLen_256 : qTagLen 256 = 0 := rfl
/-- Control (negative): lengths next to `216` that are not leaf lengths keep the full-answer class `3`. -/
theorem qTagLen_208 : qTagLen 208 = 3 := rfl
/-- Control (negative): `224`, the next length above `216`, keeps the full-answer class `3`. -/
theorem qTagLen_224 : qTagLen 224 = 3 := rfl
theorem qTagLen_512 : qTagLen 512 = 0 := rfl
theorem qTagLen_69 : qTagLen 69 = 1 := rfl
theorem qTagLen_365 : qTagLen 365 = 1 := rfl
theorem qTagLen_373 : qTagLen 373 = 1 := rfl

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
    if 0xF0 ≤ tag.toNat ∧ tag.toNat ≤ 0xF3 then mchgBytesOfCode (tag.toNat - 0xF0)
    else if 0xE0 ≤ tag.toNat ∧ tag.toNat ≤ 0xE3 then mchgBytesOfCode (tag.toNat - 0xE0)
    else 32
  | none => 32

/-- Decode `(isInternal, tree, d, j, bw)` from an MCHG query, validating shape, bounds, and schedule width. -/
def mchgMeta (q : ByteArray) : Option (Bool × ℕ × ℕ × ℕ × ℕ) :=
  if q.size = 69 ∨ q.size = 365 ∨ q.size = 373 then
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
            if d = H ∧ q.size = mchgLeafPad tree + mchgLeafBytes tree + 5 ∧ tag = hdr5LeafTag tree then
              some (false, tree, d, j, bw)
            else none
        else none
      else none
  else none

theorem mchgBytes_valid : ∀ tree d, tree < 3 → d ≤ mchgTreeHt tree →
    mchgBytes tree d = 32 ∨ mchgBytes tree d = 31 ∨ mchgBytes tree d = 30 ∨ mchgBytes tree d = 29 := by
  have hcheck : (List.range 3).all (fun tree =>
      (List.range (mchgTreeHt tree + 1)).all (fun d =>
        let b := mchgBytes tree d
        b == 32 || b == 31 || b == 30 || b == 29)) = true := by decide +kernel
  intro tree d ht hd
  have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  tauto

theorem mchgBytes_range {tree d : ℕ} (ht : tree < 3) (hd : d ≤ mchgTreeHt tree) :
    24 ≤ mchgBytes tree d ∧ mchgBytes tree d ≤ 32 := by
  rcases mchgBytes_valid tree d ht hd with h | h | h | h <;> omega

theorem mchgBytes_parent_ge31 : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ mchgTreeHt tree →
    mchgBytes tree d = 31 → 31 ≤ mchgBytes tree (d - 1) := by
  have hcheck : (List.range 3).all (fun tree =>
      (List.range (mchgTreeHt tree)).all (fun k =>
        let d := k + 1
        !(mchgBytes tree d == 31) || decide (31 ≤ mchgBytes tree (d - 1)))) = true := by decide +kernel
  intro tree d ht hd1 hd2 h28
  have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
  have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
  have hd : d - 1 + 1 = d := by omega
  rw [hd] at h2
  simp only [h28, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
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
  have hsz : (leafQueryMchg tree p rowBytes).size = mchgLeafPad tree + mchgLeafBytes tree + 5 := by
    rw [leafQueryMchg_size, hlen]
  have hsz_in : (leafQueryMchg tree p rowBytes).size = 69 ∨
      (leafQueryMchg tree p rowBytes).size = 365 ∨ (leafQueryMchg tree p rowBytes).size = 373 := by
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
  by_cases hsz : q.size = 69 ∨ q.size = 365 ∨ q.size = 373
  · unfold qTag qTagLen
    rcases hsz with hsz | hsz | hsz <;> simp [hsz]
  · rw [ite_eq_right hsz] at h; cases h

theorem mchgMeta_bounds {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : mchgMeta q = some (isInt, tree, d, j, bw)) :
    tree < 3 ∧ d ≤ mchgTreeHt tree ∧ j < 2 ^ d ∧ bw = mchgBytes tree d ∧
      (isInt = true ↔ d < mchgTreeHt tree) ∧
      (isInt = true → q.size = 69) ∧
      (isInt = false → d = mchgTreeHt tree ∧ q.size = mchgLeafPad tree + mchgLeafBytes tree + 5) := by
  unfold mchgMeta at h
  by_cases hsz : q.size = 69 ∨ q.size = 365 ∨ q.size = 373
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
                q.size = mchgLeafPad (nid / 2 ^ 29) + mchgLeafBytes (nid / 2 ^ 29) + 5 ∧ tag = hdr5LeafTag (nid / 2 ^ 29)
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
  by_cases hsz : q.size = 69 ∨ q.size = 365 ∨ q.size = 373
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
              have hwc : mchgWidthCode (mchgBytes (nid / 2 ^ 29) (Nat.log 2 (nid % 2 ^ 29))) ≤ 3 := by
                rcases mchgBytes_valid _ _ h1.1 h2.1 with hv | hv | hv | hv <;> simp only [hv, mchgWidthCode] <;> omega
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
                q.size = mchgLeafPad (nid / 2 ^ 29) + mchgLeafBytes (nid / 2 ^ 29) + 5 ∧ tag = hdr5LeafTag (nid / 2 ^ 29)
            · rw [ite_eq_left h4] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
              have hwc : mchgWidthCode (mchgBytes (nid / 2 ^ 29) (mchgTreeHt (nid / 2 ^ 29))) ≤ 3 := by
                rcases mchgBytes_valid _ _ h1.1 le_rfl with hv | hv | hv | hv <;> simp only [hv, mchgWidthCode] <;> omega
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

/-! ## 3. Legacy P17 tag-0 (`BadP17`) and top-band `31 B` (`BadTop`, `PTop`) -/

/-- Digest truncation corresponding to each tag bucket (tag 0 = P17 252-bit, tag 1 = MCHG per-query width, tag 3 = full). -/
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

/-- P17 tag-0 (`64/256/512 B`) projected bad event: duplicate tag-0 252-bit label or tag-0 child hit. -/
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
/-- Exposed P17 tag-0 252-bit digests. -/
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
    (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card ≤ if qTag q = 0 then projCount else 0 := by
  by_cases ht : qTag q = 0
  · rw [ite_eq_left ht]
    have hexp : (exposedP17 L q).card ≤ 3 * 2 ^ 120 := by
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
      unfold logCap at hlen; omega
    have hsub : (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])) ⊆
        satisfying fun a : Digest => trimDigest a ∈ exposedP17 L q := by
      intro a ha; rw [mem_satisfying]
      exact (badP17_snoc_exposed old ((mem_satisfying _ a).mp ha)).2
    calc (satisfying fun a : Digest => BadP17 (L ++ [(q, a)])).card
        ≤ (satisfying fun a : Digest => trimDigest a ∈ exposedP17 L q).card := Finset.card_le_card hsub
      _ ≤ (exposedP17 L q).card * 2 ^ trimBits :=
          card_filter_mem_le trimDigest (exposedP17 L q) (2 ^ trimBits) card_trim_fiber
      _ ≤ (3 * 2 ^ 120) * 2 ^ trimBits := Nat.mul_le_mul_right _ hexp
      _ = projCount := by rw [projCount, Nat.pow_add]; ring
  · rw [ite_eq_right ht]
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    exact ht (badP17_snoc_exposed old hbad).1

/-! ### MCHG exposed targets, top-band `31 B` (`BadTop`, `PTop`), and truncated hits (`mchgHits`) -/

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

/-- Predicate: query `q` is a top-band MCHG query (`bw ≥ 31`, i.e., `d = 0` or `bw = 31`). -/
def isTopMchg (q : ByteArray) : Bool :=
  match mchgMeta q with
  | some (_, _, _, _, bw) => decide (31 ≤ bw)
  | none => false

/-- Count of top-band MCHG queries (`bw ∈ {32, 31}`) in `L`. -/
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

/-- Top-band `31 B` bad event: any step in `L` hits an exposed target at a `31 B` depth (`C = 1`). -/
def BadTop (L : Log) : Prop :=
  ∃ t : ℕ, ∃ (ht : t < L.length), ∃ tree d,
    1 ≤ d ∧ mchgBytes tree d = 31 ∧ isMchgHitAt (L.take t) tree d L[t].1 L[t].2

theorem not_badTop_nil : ¬ BadTop [] := by
  rintro ⟨_, ht, _⟩; simp at ht

theorem not_badTop_of_append {L suffix : Log} (h : ¬ BadTop (L ++ suffix)) : ¬ BadTop L := by
  rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
  apply h
  refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
  rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]

theorem badTop_snoc_iff {L : Log} {q : ByteArray} {a : Digest} :
    BadTop (L ++ [(q, a)]) ↔
      BadTop L ∨ ∃ tree d, 1 ≤ d ∧ mchgBytes tree d = 31 ∧ isMchgHitAt L tree d q a := by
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
    (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) (h28 : mchgBytes tree d = 31) :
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
      unfold isTopMchg; rw [hm, hb, h28]; rfl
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
        have hge : 31 ≤ mchgBytes t (d - 1) := mchgBytes_parent_ge31 t d ht hd1 hd2 h28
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
theorem card_badTop_snoc {L : Log} {q : ByteArray} (old : ¬ BadTop L) :
    (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card ≤
      match mchgMeta q with
      | some (_, _, d, _, 31) => if 1 ≤ d then mTop L * 2 ^ 8 else 0
      | _ => 0 := by
  cases hm : mchgMeta q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases badTop_snoc_iff.mp hbad with h1 | ⟨tree, d, _, _, isInt, j, hmq, _⟩
    · exact old h1
    · rw [hm] at hmq; cases hmq
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    by_cases hcond : bw = 31 ∧ 1 ≤ d
    · obtain ⟨rfl, hd1⟩ := hcond
      simp only [ite_eq_left hd1]
      have hb := mchgMeta_bounds hm
      have h28 : mchgBytes tree d = 31 := hb.2.2.2.1.symm
      have hsub : (satisfying fun a : Digest => BadTop (L ++ [(q, a)])) ⊆
          satisfying fun a : Digest => trimMchg 31 a ∈ exposedMchg L tree d j := by
        intro a ha
        rw [mem_satisfying]
        rcases badTop_snoc_iff.mp ((mem_satisfying _ a).mp ha) with h1 | ⟨t', d', _, _, isInt', j', hmq, hmem⟩
        · exact (old h1).elim
        · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
          obtain ⟨rfl, rfl, rfl, rfl, hbw⟩ := hmq
          rwa [h28] at hmem
      calc (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card
          ≤ (satisfying fun a : Digest => trimMchg 31 a ∈ exposedMchg L tree d j).card := Finset.card_le_card hsub
        _ ≤ (exposedMchg L tree d j).card * 2 ^ 8 :=
            card_filter_mem_le (trimMchg 31) (exposedMchg L tree d j) (2 ^ 8)
              (card_trimMchg_fiber (bw := 31) (by decide))
        _ ≤ mTop L * 2 ^ 8 := Nat.mul_le_mul_right _ (card_exposedMchg_le_mTop hb.1 hd1 hb.2.1 h28)
    · have hempty : (satisfying fun a : Digest => BadTop (L ++ [(q, a)])).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_)
        rcases badTop_snoc_iff.mp hbad with h1 | ⟨t', d', hd1', h28', isInt', j', hmq, _⟩
        · exact old h1
        · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
          obtain ⟨_, rfl, rfl, _, hbw⟩ := hmq
          exact hcond ⟨hbw.trans h28', hd1'⟩
      rw [hempty]; exact Nat.zero_le _

/-- An MCHG depth-0 (root) query: `mchgMeta` decodes it at depth `0` (it then forces `j = 0`, internal, `32 B`). -/
def IsRootQ (q : ByteArray) : Prop := ∃ b tree j bw, mchgMeta q = some (b, tree, 0, j, bw)

/-- **A root cap hit** (`d = 0` row): an MCHG root query (`IsRootQ`, 69 bytes) whose answer is a cap node of a message
asked before it or by the same entry, the window at `32 + o` of that query for `o ∈ offs` of the message's length
(the format's cap offsets, `KCertMchg.capOffs`). -/
def BadRootCap (offs : ℕ → List ℕ) (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (hij : i ≤ j) (hj : j < L.length), IsRootQ L[j].1 ∧
    ∃ o ∈ offs ((L[i]'(by omega)).1.size - 32), L[j].2 = win (L[i]'(by omega)).1 (32 + o)

theorem not_badRootCap_nil (offs : ℕ → List ℕ) : ¬ BadRootCap offs [] := by
  rintro ⟨_, _, _, hj, _⟩; simp at hj

theorem not_badRootCap_of_append {offs : ℕ → List ℕ} {L suffix : Log} (h : ¬ BadRootCap offs (L ++ suffix)) :
    ¬ BadRootCap offs L := by
  rintro ⟨i, j, hij, hj, hr, o, ho, he⟩
  apply h
  refine ⟨i, j, hij, by simp; omega, ?_, o, ?_, ?_⟩
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left (by omega)]
  · rwa [List.getElem_append_left hj, List.getElem_append_left (by omega)]

/-- Controls for `BadRootCap`: a root query of tree 0 answering its own cap window at offset `32 + 0` is a root cap
hit when `0` is a cap offset, and is not one when the format has no cap offsets. -/
theorem badRootCap_ctl (d : Digest) :
    BadRootCap (fun _ => [0]) [(pathQueryMchg 0 0 0 d d 0, win (pathQueryMchg 0 0 0 d d 0) 32)] ∧
      ¬ BadRootCap (fun _ => []) [(pathQueryMchg 0 0 0 d d 0, win (pathQueryMchg 0 0 0 d d 0) 32)] := by
  refine ⟨⟨0, 0, le_rfl, by simp, ⟨true, 0, 0, _, mchgMeta_pathQueryMchg (by decide) (by decide) (by decide) d d 0⟩,
    0, by simp, rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, o, ho, _⟩
  simp at ho

/-- Depth-1 negative control for `BadRootCap`: the same answer (its own cap window at `32 + 0`, `0` a cap offset) to a
depth-1 MCHG node query of tree 0 is not a root cap hit. -/
theorem badRootCap_depth1_ctl (d : Digest) :
    ¬ BadRootCap (fun _ => [0]) [(pathQueryMchg 0 1 0 d d 0, win (pathQueryMchg 0 1 0 d d 0) 32)] := by
  rintro ⟨i, j, hij, hj, ⟨b, t, j', bw, h⟩, -⟩
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  have hm := mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) d d 0
  simp only [List.getElem_cons_zero] at h
  rw [hm] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  omega

open Classical in
/-- **The root cap hits of a fresh step**: at most `N·(|L| + 1)` of the `2^256` answers to an MCHG root query hit a
cap node (`N` per message, `|L| + 1` messages), none for any other query. -/
theorem card_badRootCap_snoc {offs : ℕ → List ℕ} {N : ℕ} (hN : ∀ n, (offs n).length ≤ N) {L : Log} {q : ByteArray}
    (old : ¬ BadRootCap offs L) :
    (satisfying fun a : Digest => BadRootCap offs (L ++ [(q, a)])).card ≤
      if IsRootQ q then N * (L.length + 1) else 0 := by
  set capsOf : ByteArray → Finset Digest := fun m => ((offs (m.size - 32)).map fun o => win m (32 + o)).toFinset
  set T : Finset Digest := ((q :: L.map Prod.fst).toFinset).biUnion capsOf
  have hsub : (satisfying fun a : Digest => BadRootCap offs (L ++ [(q, a)])) ⊆
      (if IsRootQ q then T else ∅) := by
    intro a ha
    obtain ⟨i, j, hij, hj, hr, o, ho, he⟩ := (mem_satisfying _ a).mp ha
    have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases hjL : j < L.length
    · exfalso
      refine old ⟨i, j, hij, hjL, ?_, o, ?_, ?_⟩
      · rwa [List.getElem_append_left hjL] at hr
      · rwa [List.getElem_append_left (by omega)] at ho
      · rwa [List.getElem_append_left hjL, List.getElem_append_left (by omega)] at he
    · have hjeq : j = L.length := by omega
      subst hjeq
      have hlast : (L ++ [(q, a)])[L.length]'hj = (q, a) := by simp
      rw [hlast] at hr he
      rw [if_pos hr]
      refine Finset.mem_biUnion.mpr ⟨(L ++ [(q, a)])[i].1, ?_, ?_⟩
      · rw [List.mem_toFinset]
        by_cases hiL : i < L.length
        · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨L[i], List.getElem_mem hiL, ?_⟩)
          rw [List.getElem_append_left hiL]
        · have hieq : i = L.length := by omega
          subst hieq
          rw [hlast]; exact List.mem_cons_self
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨o, ho, he.symm⟩)
  have hT : T.card ≤ N * (L.length + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ m ∈ (q :: L.map Prod.fst).toFinset, (capsOf m).card
        ≤ ∑ _m ∈ (q :: L.map Prod.fst).toFinset, N := Finset.sum_le_sum fun m _ =>
          (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hN _)
      _ = (q :: L.map Prod.fst).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (L.length + 1) * N := Nat.mul_le_mul_right _
          ((List.toFinset_card_le _).trans (by simp))
      _ = N * (L.length + 1) := Nat.mul_comm _ _
  refine (Finset.card_le_card hsub).trans ?_
  split_ifs with h
  · exact hT
  · simp

/-- Top-band `31 B` 1-variable quadratic potential numerator: `logCap * m - m * m`. -/
def PTopNum (m : ℕ) : ℕ := logCap * m - m * m

theorem PTopNum_le {m : ℕ} (h : m ≤ logCap) : m * m ≤ logCap * m :=
  Nat.mul_le_mul_right m h

/-- Top-band `31 B` 1-variable quadratic potential: `(logCap * m - m^2) / (2 * 2^248)`. -/
noncomputable def PTop (m : ℕ) : ℝ≥0 := (PTopNum m : ℝ≥0) / (2 * (2 : ℝ≥0) ^ 248)

@[simp] theorem PTop_zero : PTop 0 = 0 := by simp [PTop, PTopNum]

theorem PTop_step_real {m : ℕ} (h : m < logCap) :
    ((m : ℝ) * (2 : ℝ) ^ 8) + (2 : ℝ) ^ 256 * ((PTop (m + 1) : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ 256 * ((PTop m : ℝ≥0) : ℝ) + (2 : ℝ) ^ 7 * ((logCap : ℝ) - 1) := by
  have hle1 : m * m ≤ logCap * m := PTopNum_le (by omega)
  have hle2 : (m + 1) * (m + 1) ≤ logCap * (m + 1) := PTopNum_le (by omega)
  have hc1 : ((PTopNum m : ℕ) : ℝ) = (logCap : ℝ) * m - m * m := by
    unfold PTopNum; rw [Nat.cast_sub hle1]; push_cast; ring
  have hc2 : ((PTopNum (m + 1) : ℕ) : ℝ) = (logCap : ℝ) * (m + 1) - (m + 1) * (m + 1) := by
    unfold PTopNum; rw [Nat.cast_sub hle2]; push_cast; ring
  have hmul : ∀ x : ℝ, (2 : ℝ) ^ 256 * (x / (2 * (2 : ℝ) ^ 248)) = (2 : ℝ) ^ 7 * x := fun x => by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ 256) x, mul_assoc]
    have hp : (2 : ℝ) ^ 256 * (2 * (2 : ℝ) ^ 248)⁻¹ = (2 : ℝ) ^ 7 := by norm_num
    rw [hp, mul_comm]
  simp only [PTop, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [hmul, hmul, hc1, hc2]; ring

theorem PTop_step_nohit_real {m : ℕ} (h : m < logCap) :
    (2 : ℝ) ^ 256 * ((PTop (m + 1) : ℝ≥0) : ℝ) ≤
      (2 : ℝ) ^ 256 * ((PTop m : ℝ≥0) : ℝ) + (2 : ℝ) ^ 7 * ((logCap : ℝ) - 1) := by
  have h1 := PTop_step_real h
  have hnn : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ 8 := by positivity
  linarith

/-! ## 4. Exact zero-drift supermartingale `g_C` for truncated MCHG depths (`30 / 29 B`) -/

open Classical in
/-- Indices `t < L.length` that are MCHG hits at `(tree, d)`. -/
noncomputable def mchgHitIndices (tree d : ℕ) (L : Log) : Finset ℕ :=
  (Finset.range L.length).filter fun t =>
    match L[t]? with
    | some (q, a) => isMchgHitAt (L.take t) tree d q a
    | none => false

open Classical in
/-- Total MCHG hit count at `(tree, d)` along `L`. -/
noncomputable def mchgHits (tree d : ℕ) (L : Log) : ℕ := (mchgHitIndices tree d L).card

theorem mchgHits_nil (tree d : ℕ) : mchgHits tree d [] = 0 := by
  simp [mchgHits, mchgHitIndices]

open Classical in
theorem mchgHits_snoc (tree d : ℕ) (L : Log) (q : ByteArray) (a : Digest) :
    mchgHits tree d (L ++ [(q, a)]) = mchgHits tree d L + if isMchgHitAt L tree d q a then 1 else 0 := by
  unfold mchgHits mchgHitIndices
  have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
  rw [hlen, Finset.range_add_one, Finset.filter_insert]
  have hgetL : (L ++ [(q, a)])[L.length]? = some (q, a) := List.getElem?_concat_length
  have htakeL : (L ++ [(q, a)]).take L.length = L := List.take_left
  simp only [hgetL, htakeL]
  split_ifs with hh
  · rw [Finset.card_insert_of_notMem (by simp)]
    congr 1; congr 1
    refine Finset.filter_congr fun t ht => ?_
    have hlt : t < L.length := Finset.mem_range.mp ht
    rw [List.getElem?_append_left hlt, List.take_append_of_le_length (by omega)]
  · rw [add_zero]
    congr 1
    refine Finset.filter_congr fun t ht => ?_
    have hlt : t < L.length := Finset.mem_range.mp ht
    rw [List.getElem?_append_left hlt, List.take_append_of_le_length (by omega)]

theorem mchgHits_mono (tree d : ℕ) {L suffix : Log} :
    mchgHits tree d L ≤ mchgHits tree d (L ++ suffix) := by
  induction suffix using List.reverseRecOn with
  | nil => simp
  | append_singleton s e ih =>
    rw [← List.append_assoc, mchgHits_snoc]
    omega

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

open Classical in
theorem card_exposedMchg_le_pairCount {L : Log} {tree d j : ℕ} :
    (exposedMchg L tree d j).card ≤ mchgPairCount tree d L := by
  unfold exposedMchg mchgPairCount
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ?_ ?_
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map]
    have h := countP_disjoint_add
      (fun e : ByteArray × Digest => match mchgMeta e.1 with
        | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j) | none => false)
      (fun _ => false)
      (fun e : ByteArray × Digest => match mchgMeta e.1 with
        | some (_, t, d', _, _) => decide (t = tree ∧ d' = d) | none => false)
      (fun e he => by
        cases hm : mchgMeta e.1 with
        | none => simp [hm] at he
        | some v =>
          rcases v with ⟨_, t, d', j', _⟩
          simp only [hm, decide_eq_true_eq] at he ⊢
          exact ⟨he.1, he.2.1⟩)
      (fun _ h => by simp at h) (fun _ _ => rfl) L
    simpa using h
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map]
    have h := countP_disjoint_add
      (fun e : ByteArray × Digest => match mchgMeta e.1 with
        | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2) | _ => false)
      (fun _ => false)
      (fun e : ByteArray × Digest => match mchgMeta e.1 with
        | some (true, t, d', _, _) => decide (t = tree ∧ d' = d - 1) | _ => false)
      (fun e he => by
        cases hm : mchgMeta e.1 with
        | none => simp [hm] at he
        | some v =>
          rcases v with ⟨isInt, t, d', j', _⟩
          cases isInt
          · simp [hm] at he
          · simp only [hm, decide_eq_true_eq] at he ⊢
            exact ⟨he.1, he.2.1⟩)
      (fun _ h => by simp at h) (fun _ _ => rfl) L
    simpa using h

/-- Exact zero-drift supermartingale `g_C(k, s) = ((n^2 - s^2) / 2^(B+1))^(C-k) / (C-k)!` (`1` if `k ≥ C`). -/
noncomputable def gC (n B C k s : ℕ) : ℝ≥0 :=
  if C ≤ k then 1
  else ((n * n - s * s : ℕ) : ℝ≥0) ^ (C - k) /
    ((Nat.factorial (C - k) : ℝ≥0) * (2 : ℝ≥0) ^ ((C - k) * (B + 1)))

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

open Classical in
theorem gC_step_hit {n B C k s : ℕ} {hit : Digest → Prop}
    (hs : s < n) (hk : k < C) (hB : B ≤ 256)
    (hcard : (satisfying hit).card ≤ s * 2 ^ (256 - B)) :
    ((2 : ℝ≥0) ^ 256)⁻¹ * ∑ a : Digest, gC n B C (k + if hit a then 1 else 0) (s + 1) ≤ gC n B C k s := by
  set r := C - k
  have hr1 : 1 ≤ r := by omega
  have hr_eq : C - (k + 1) = r - 1 := by omega
  have h1 : ∀ a : Digest, gC n B C (k + if hit a then 1 else 0) (s + 1) =
      if hit a then gC n B C (k + 1) (s + 1) else gC n B C k (s + 1) := by
    intro a; split_ifs <;> simp
  simp_rw [h1]
  have hle_sum : ∑ a : Digest, (if hit a then gC n B C (k + 1) (s + 1) else gC n B C k (s + 1)) ≤
      ∑ a : Digest, ((if hit a then gC n B C (k + 1) (s + 1) else 0) + gC n B C k (s + 1)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs <;> simp
  have hsum_eval : ∑ a : Digest, ((if hit a then gC n B C (k + 1) (s + 1) else 0) + gC n B C k (s + 1)) =
      ((satisfying hit).card : ℝ≥0) * gC n B C (k + 1) (s + 1) +
        (2 : ℝ≥0) ^ 256 * gC n B C k (s + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rfl
  refine (mul_le_mul_of_nonneg_left (hle_sum.trans_eq hsum_eval) bot_le).trans ?_
  have h256 : (2 : ℝ≥0) ^ 256 ≠ 0 := by positivity
  rw [mul_add, ← mul_assoc ((2 : ℝ≥0) ^ 256)⁻¹, ← mul_assoc ((2 : ℝ≥0) ^ 256)⁻¹,
    inv_mul_cancel₀ h256, one_mul]
  -- Now bound `card / 2^256 ≤ (2*s + 1) / 2^(B + 1)`
  have hp_le : ((2 : ℝ≥0) ^ 256)⁻¹ * ((satisfying hit).card : ℝ≥0) ≤
      ((2 * s + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (B + 1) := by
    rw [div_eq_mul_inv, inv_mul_le_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ 256)]
    have hcR : ((satisfying hit).card : ℝ≥0) ≤ (s : ℝ≥0) * (2 : ℝ≥0) ^ (256 - B) := by
      exact_mod_cast hcard
    refine hcR.trans ?_
    have hpow : (2 : ℝ≥0) ^ 256 * ((2 : ℝ≥0) ^ (B + 1))⁻¹ = (2 : ℝ≥0) ^ (256 - B) / 2 := by
      have h256eq : (2 : ℝ≥0) ^ 256 = (2 : ℝ≥0) ^ (256 - B) * (2 : ℝ≥0) ^ B := by
        rw [← pow_add, Nat.sub_add_cancel hB]
      rw [h256eq, pow_succ, mul_inv, div_eq_mul_inv]
      have hB0 : (2 : ℝ≥0) ^ B ≠ 0 := by positivity
      calc (2 : ℝ≥0) ^ (256 - B) * (2 : ℝ≥0) ^ B * (((2 : ℝ≥0) ^ B)⁻¹ * 2⁻¹)
          = (2 : ℝ≥0) ^ (256 - B) * ((2 : ℝ≥0) ^ B * ((2 : ℝ≥0) ^ B)⁻¹) * 2⁻¹ := by ring
        _ = (2 : ℝ≥0) ^ (256 - B) * 2⁻¹ := by rw [mul_inv_cancel₀ hB0, mul_one]
    calc (s : ℝ≥0) * (2 : ℝ≥0) ^ (256 - B)
        = (2 * (s : ℝ≥0)) * ((2 : ℝ≥0) ^ (256 - B) / 2) := by
            rw [div_eq_mul_inv]; ring_nf
      _ ≤ ((2 * s + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (256 - B) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le; push_cast; exact le_self_add
      _ = (2 : ℝ≥0) ^ 256 * (((2 * s + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (B + 1))⁻¹) := by
            rw [← hpow]; ring
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hp_le bot_le) _).trans ?_
  -- Exact algebraic inequality: `((2s+1)/2^(B+1)) * gC(k+1, s+1) + gC(k, s+1) ≤ gC(k, s)`
  have hu_eq : (n * n - s * s : ℕ) = (n * n - (s + 1) * (s + 1)) + (2 * s + 1) := by
    have hsq1 : (s + 1) * (s + 1) ≤ n * n := Nat.mul_le_mul hs hs
    have hsq2 : s * s ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    have hdiff : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by ring
    omega
  set u' : ℝ≥0 := ((n * n - (s + 1) * (s + 1) : ℕ) : ℝ≥0)
  set δ : ℝ≥0 := ((2 * s + 1 : ℕ) : ℝ≥0)
  have hu_cast : ((n * n - s * s : ℕ) : ℝ≥0) = u' + δ := by
    rw [hu_eq, Nat.cast_add]
  have hgk : gC n B C k s = (u' + δ) ^ r / ((Nat.factorial r : ℝ≥0) * (2 : ℝ≥0) ^ (r * (B + 1))) := by
    unfold gC; rw [ite_eq_right (by omega), hu_cast]
  have hgk' : gC n B C k (s + 1) = u' ^ r / ((Nat.factorial r : ℝ≥0) * (2 : ℝ≥0) ^ (r * (B + 1))) := by
    unfold gC; rw [ite_eq_right (by omega)]
  have hgk1 : gC n B C (k + 1) (s + 1) =
      u' ^ (r - 1) / ((Nat.factorial (r - 1) : ℝ≥0) * (2 : ℝ≥0) ^ ((r - 1) * (B + 1))) := by
    unfold gC
    by_cases hlast : C ≤ k + 1
    · have hr0 : r - 1 = 0 := by omega
      rw [ite_eq_left hlast, hr0]; simp
    · rw [ite_eq_right hlast, hr_eq]
  rw [hgk, hgk', hgk1]
  have hfac : (Nat.factorial r : ℝ≥0) = (r : ℝ≥0) * (Nat.factorial (r - 1) : ℝ≥0) := by
    have hr' : r = (r - 1) + 1 := by omega
    have hcast : (((r - 1) + 1 : ℕ) : ℝ≥0) = (r : ℝ≥0) := by exact_mod_cast hr'.symm
    conv_lhs => rw [hr', Nat.factorial_succ]
    rw [Nat.cast_mul, hcast]
  have hpowr : (2 : ℝ≥0) ^ (r * (B + 1)) = (2 : ℝ≥0) ^ (B + 1) * (2 : ℝ≥0) ^ ((r - 1) * (B + 1)) := by
    rw [← pow_add]; congr 1
    have : r = (r - 1) + 1 := by omega
    rw [show r * (B + 1) = (B + 1) + (r - 1) * (B + 1) by
      conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
      omega]
  have hden_pos : (0 : ℝ≥0) < (Nat.factorial r : ℝ≥0) * (2 : ℝ≥0) ^ (r * (B + 1)) := by
    have := Nat.factorial_pos r; positivity
  have hterm1 : δ / (2 : ℝ≥0) ^ (B + 1) *
      (u' ^ (r - 1) / ((Nat.factorial (r - 1) : ℝ≥0) * (2 : ℝ≥0) ^ ((r - 1) * (B + 1)))) =
      ((r : ℝ≥0) * u' ^ (r - 1) * δ) / ((Nat.factorial r : ℝ≥0) * (2 : ℝ≥0) ^ (r * (B + 1))) := by
    have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hf0 : (Nat.factorial (r - 1) : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (r - 1)).ne'
    have hp1 : (2 : ℝ≥0) ^ (B + 1) ≠ 0 := by positivity
    have hp2 : (2 : ℝ≥0) ^ ((r - 1) * (B + 1)) ≠ 0 := by positivity
    rw [hfac, hpowr, div_mul_div_comm]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hterm1, ← add_div, add_comm]
  exact div_le_div_of_nonneg_right (pow_add_ge_lin r hr1) hden_pos.le

theorem gC_mono_s {n B C k s : ℕ} (hs : s < n) : gC n B C k (s + 1) ≤ gC n B C k s := by
  unfold gC
  split_ifs
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (pow_le_pow_left₀ bot_le ?_ _) bot_le
    exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul (by omega) (by omega)) (n * n)

/-- Zero-drift supermartingale expectation bound for `gC` on any oracle program asking `≤ m` more queries. -/
theorem expect_gC_le (tree d n B C : ℕ) (hd1 : 1 ≤ d) (hB : B = 8 * mchgBytes tree d) (hB256 : B ≤ 256) :
    ∀ {α : Type} (p : OProg α) (m : ℕ) (L : Log),
      (∀ H, Consistent H L → (p.queries H).length ≤ m) →
      L.length + m ≤ n →
      expect (fun _ L' => gC n B C (mchgHits tree d L') (mchgPairCount tree d L')) p L ≤
        gC n B C (mchgHits tree d L) (mchgPairCount tree d L)
  | _, .ret _, _, L, _, _ => le_rfl
  | _, .query q c, 0, L, h, _ => by
    exfalso; obtain ⟨H, hH⟩ := exists_consistent L
    exact Nat.not_succ_le_zero _ (h H hH)
  | _, .query q c, m + 1, L, h, hlen => by
    simp only [expect]
    split
    · rename_i e he
      exact expect_gC_le tree d n B C hd1 hB hB256 _ m L
        (fun H hH => hH q e he ▸ Nat.le_of_succ_le_succ (h H hH)) (by omega)
    · rename_i hf
      have hih : ∀ a : Digest,
          expect (fun _ L' => gC n B C (mchgHits tree d L') (mchgPairCount tree d L')) (c a) (L ++ [(q, a)]) ≤
            gC n B C (mchgHits tree d (L ++ [(q, a)])) (mchgPairCount tree d (L ++ [(q, a)])) :=
        fun a => expect_gC_le tree d n B C hd1 hB hB256 _ m _
          (fun H hH => have ⟨hL, ha⟩ := consistent_append hf hH
            ha ▸ Nat.le_of_succ_le_succ (h H hL)) (by simp; omega)
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hih a) bot_le).trans ?_
      have hs_lt : mchgPairCount tree d L < n := lt_of_le_of_lt (mchgPairCount_le_length hd1 L) (by omega)
      by_cases hdone : C ≤ mchgHits tree d L
      · have h1 : gC n B C (mchgHits tree d L) (mchgPairCount tree d L) = 1 := by
          unfold gC; rw [ite_eq_left hdone]
        have h2 : ∀ a, gC n B C (mchgHits tree d (L ++ [(q, a)])) (mchgPairCount tree d (L ++ [(q, a)])) = 1 := by
          intro a; unfold gC; rw [ite_eq_left (hdone.trans (by rw [mchgHits_snoc]; omega))]
        simp_rw [h2]; rw [h1]; exact (avg_const 1).le
      · push Not at hdone
        -- Split by whether `q` is at `(tree, d)`, at parent `(tree, d-1)`, or elsewhere
        cases hm : mchgMeta q with
        | none =>
          have hhits : ∀ a, mchgHits tree d (L ++ [(q, a)]) = mchgHits tree d L := fun a => by
            rw [mchgHits_snoc]; suffices ¬ isMchgHitAt L tree d q a by simp [this]
            rintro ⟨_, _, hmq, _⟩; rw [hm] at hmq; cases hmq
          have hpair : ∀ a, mchgPairCount tree d (L ++ [(q, a)]) = mchgPairCount tree d L := fun a => by
            rw [mchgPairCount_snoc hd1]; simp [hm]
          simp_rw [hhits, hpair]; exact (avg_const _).le
        | some v =>
          rcases v with ⟨isInt, t, d', j, bw⟩
          by_cases hme : t = tree ∧ d' = d
          · obtain ⟨rfl, rfl⟩ := hme
            have hbw : bw = mchgBytes t d' := (mchgMeta_bounds hm).2.2.2.1
            have hbw24 : 24 ≤ mchgBytes t d' := (mchgBytes_range (mchgMeta_bounds hm).1 (mchgMeta_bounds hm).2.1).1
            have hpair : ∀ a, mchgPairCount t d' (L ++ [(q, a)]) = mchgPairCount t d' L + 1 := fun a => by
              rw [mchgPairCount_snoc hd1]; simp [hm]
            simp_rw [mchgHits_snoc, hpair]
            refine gC_step_hit hs_lt hdone hB256 ?_
            have hsub : (satisfying fun a => isMchgHitAt L t d' q a) ⊆
                satisfying fun a => trimMchg (mchgBytes t d') a ∈ exposedMchg L t d' j := by
              intro a ha; rw [mem_satisfying]
              obtain ⟨_, j', hmq, hmem⟩ := (mem_satisfying _ a).mp ha
              rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
              obtain ⟨_, _, _, rfl, _⟩ := hmq; exact hmem
            calc (satisfying fun a => isMchgHitAt L t d' q a).card
                ≤ (satisfying fun a => trimMchg (mchgBytes t d') a ∈ exposedMchg L t d' j).card :=
                  Finset.card_le_card hsub
              _ ≤ (exposedMchg L t d' j).card * 2 ^ (8 * (32 - mchgBytes t d')) :=
                  card_filter_mem_le _ _ _ (card_trimMchg_fiber hbw24)
              _ ≤ mchgPairCount t d' L * 2 ^ (256 - B) := by
                  rw [hB, show 8 * (32 - mchgBytes t d') = 256 - 8 * mchgBytes t d' by omega]
                  exact Nat.mul_le_mul_right _ card_exposedMchg_le_pairCount
          · have hhits : ∀ a, mchgHits tree d (L ++ [(q, a)]) = mchgHits tree d L := fun a => by
              rw [mchgHits_snoc]; suffices ¬ isMchgHitAt L tree d q a by simp [this]
              rintro ⟨_, _, hmq, _⟩
              rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
              exact hme ⟨hmq.2.1, hmq.2.2.1⟩
            simp_rw [hhits]
            refine avg_le fun a => ?_
            rw [mchgPairCount_snoc hd1, hm]; dsimp only
            rw [ite_eq_right hme]
            split_ifs
            · exact gC_mono_s hs_lt
            · exact le_rfl

/-- Truncated MCHG depth list `(tree, d)` across all 3 trees with `mchgBytes tree d < 31` (exact length 19). -/
def mchgTruncDepths : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun tree =>
    ((List.range (mchgTreeHt tree)).map fun k => (tree, k + 1)).filter fun p =>
      decide (mchgBytes p.1 p.2 < 31)

theorem mchgTruncDepths_length : mchgTruncDepths.length = 19 := by decide +kernel

theorem mchgTruncDepths_nodup : mchgTruncDepths.Nodup := by decide +kernel

theorem mchgTruncDepths_ok : ∀ p ∈ mchgTruncDepths,
    p.1 < 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ mchgTreeHt p.1 ∧ mchgBytes p.1 p.2 < 31 ∧
      mchgDepthOK (mchgBytes p.1 p.2) (mchgCap p.1 p.2) = true := by
  have h : mchgTruncDepths.all (fun p =>
      decide (p.1 < 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ mchgTreeHt p.1 ∧ mchgBytes p.1 p.2 < 31) &&
        mchgDepthOK (mchgBytes p.1 p.2) (mchgCap p.1 p.2)) = true := by decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2, h1.2⟩

theorem mem_mchgTruncDepths {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree)
    (hlt : mchgBytes tree d < 31) : (tree, d) ∈ mchgTruncDepths := by
  unfold mchgTruncDepths
  rw [List.mem_flatMap]
  refine ⟨tree, List.mem_range.mpr ht, ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by ext <;> dsimp <;> omega⟩,
    decide_eq_true hlt⟩

/-- MCHG multi-collision bad event across all 19 truncated depths (absorbed into `μMchg` via `sumHMchg`). -/
def BadMchg (L : Log) : Prop :=
  ∃ p ∈ mchgTruncDepths, mchgCap p.1 p.2 ≤ mchgHits p.1 p.2 L

theorem not_badMchg_nil : ¬ BadMchg [] := by
  rintro ⟨p, hp, hge⟩
  rw [mchgHits_nil] at hge
  have hok := (mchgTruncDepths_ok p hp).2.2.2.2
  have hlt := (mchgTruncDepths_ok p hp).2.2.2.1
  unfold mchgDepthOK mchgDepthOKL at hok
  have hne : (mchgBytes p.1 p.2 == 31) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
  omega

theorem badMchg_mono {L suffix : Log} (h : BadMchg L) : BadMchg (L ++ suffix) := by
  obtain ⟨p, hp, hge⟩ := h
  exact ⟨p, hp, hge.trans (mchgHits_mono p.1 p.2)⟩

/-! ### On-potential supporting-tangent supermartingale `H_C` (`sumHMchg`) -/

private theorem fact_le_pow : ∀ {m n : ℕ}, m ≤ n → Nat.factorial m ≤ n ^ m
  | 0, _, _ => by simp
  | m + 1, n, h => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul h (fact_le_pow (by omega))

private theorem fact_pow_le_pow_fact {r : ℕ} : ∀ {C : ℕ}, r ≤ C →
    Nat.factorial r ^ C ≤ Nat.factorial C ^ r
  | C, h => by
    induction C with
    | zero =>
      have : r = 0 := by omega
      subst this; simp
    | succ C ih =>
      by_cases hrc : r ≤ C
      · rw [pow_succ, Nat.factorial_succ, mul_pow]
        have h1 := ih hrc
        have h2 : Nat.factorial r ≤ (C + 1) ^ r := fact_le_pow (by omega)
        calc Nat.factorial r ^ C * Nat.factorial r
            ≤ Nat.factorial C ^ r * (C + 1) ^ r := Nat.mul_le_mul h1 h2
          _ = (C + 1) ^ r * Nat.factorial C ^ r := mul_comm _ _
      · have : r = C + 1 := by omega
        subst this; exact le_rfl

private theorem gC_zero_le_gC_k {n B C k s : ℕ} (hC : 1 ≤ C) (hk : k < C)
    (hg0 : gC n B C 0 0 ≤ 1) : gC n B C 0 s ≤ gC n B C k s := by
  set r := C - k
  have hr1 : 1 ≤ r := by omega
  have hrC : r ≤ C := by omega
  have hCr : C = r + k := by omega
  unfold gC at hg0 ⊢
  rw [ite_eq_right (by omega : ¬ C ≤ 0)] at hg0 ⊢
  rw [ite_eq_right (by omega : ¬ C ≤ k)]
  simp only [Nat.sub_zero, Nat.mul_zero] at hg0 ⊢
  set y0 : ℝ≥0 := ((n * n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (B + 1)
  set y : ℝ≥0 := ((n * n - s * s : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (B + 1)
  have hy_le : y ≤ y0 := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (n * n) (s * s)) bot_le
  have hpow_div : ∀ (u : ℝ≥0) (m : ℕ), u ^ m / ((Nat.factorial m : ℝ≥0) * (2 : ℝ≥0) ^ (m * (B + 1))) =
      (u / (2 : ℝ≥0) ^ (B + 1)) ^ m / (Nat.factorial m : ℝ≥0) := by
    intro u m
    rw [div_pow, div_div, ← pow_mul, mul_comm (Nat.factorial m : ℝ≥0), mul_comm m (B + 1)]
  rw [hpow_div] at hg0 ⊢
  rw [hpow_div]
  have hy0_le : y0 ^ C ≤ (Nat.factorial C : ℝ≥0) := by
    have hfpos : (0 : ℝ≥0) < (Nat.factorial C : ℝ≥0) := by exact_mod_cast Nat.factorial_pos C
    rwa [div_le_one hfpos] at hg0
  have hyC_le : y ^ C ≤ (Nat.factorial C : ℝ≥0) := (pow_le_pow_left₀ bot_le hy_le C).trans hy0_le
  have hyk : y ^ k * (Nat.factorial r : ℝ≥0) ≤ (Nat.factorial C : ℝ≥0) := by
    refine le_of_pow_le_pow_left₀ (by omega : C ≠ 0) bot_le ?_
    rw [mul_pow, ← pow_mul, mul_comm k C, pow_mul]
    have hfp : (Nat.factorial r : ℝ≥0) ^ C ≤ (Nat.factorial C : ℝ≥0) ^ r := by
      exact_mod_cast fact_pow_le_pow_fact hrC
    calc (y ^ C) ^ k * (Nat.factorial r : ℝ≥0) ^ C
        ≤ (Nat.factorial C : ℝ≥0) ^ k * (Nat.factorial C : ℝ≥0) ^ r :=
          mul_le_mul' (pow_le_pow_left₀ bot_le hyC_le k) hfp
      _ = (Nat.factorial C : ℝ≥0) ^ (r + k) := by rw [← pow_add, add_comm]
      _ = (Nat.factorial C : ℝ≥0) ^ C := by rw [← hCr]
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos C) (by exact_mod_cast Nat.factorial_pos r)]
  calc y ^ C * (Nat.factorial r : ℝ≥0)
      = y ^ r * (y ^ k * (Nat.factorial r : ℝ≥0)) := by rw [hCr, pow_add, mul_assoc]
    _ ≤ y ^ r * (Nat.factorial C : ℝ≥0) := mul_le_mul_of_nonneg_left hyk bot_le

private theorem one_sub_pow_ge_one_sub_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ C : ℕ, 1 - (C : ℝ) * x ≤ (1 - x) ^ C
  | 0 => by simp
  | C + 1 => by
    have ih := one_sub_pow_ge_one_sub_mul x hx0 hx1 C
    rw [pow_succ]
    have hmul : (1 - (C : ℝ) * x) * (1 - x) ≤ (1 - x) ^ C * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    push_cast
    nlinarith [sq_nonneg x]

private theorem tangent_C2 (t : ℝ) (ht : 0 ≤ t) :
    1 - (11 / 10 : ℝ) * t ≤ (1 - t ^ 2) ^ 2 := by
  have hsq : 0 ≤ (t - 9 / 11 : ℝ) ^ 2 * (t + 18 / 11) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

private theorem mchgDepthOK_unpack {b C : ℕ} (hlt28 : b < 31) (hok : mchgDepthOK b C = true) :
    2 ≤ C ∧
    ((C = 2 ∧ mchgLNum C = 11 ∧ mchgLDen C = 10) ∨ (C ≤ mchgLNum C * mchgLNum C ∧ mchgLDen C = 1)) ∧
    2 ^ (240 * C) * 2 ^ 30 ≤ Nat.factorial C * 2 ^ (C * (8 * b + 1)) ∧
    mchgLNum C * 2 ^ (240 * C) * 2 ^ 19 ≤
      mchgLDen C * mchgDeltaU b * (Nat.factorial C * 2 ^ (C * (8 * b + 1)) - 2 ^ (240 * C)) := by
  unfold mchgDepthOK mchgDepthOKL at hok
  have hne28 : (b == 31) = false := beq_false_of_ne (by omega)
  simp only [hne28, Bool.false_and, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, factNat_eq_factorial] at hok
  obtain ⟨⟨⟨hC2, hslope⟩, h30⟩, h43⟩ := hok
  refine ⟨hC2, ?_, h30, h43⟩
  rcases hslope with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2⟩

private theorem gC_zero_lt_one {b C : ℕ} (hlt28 : b < 31) (hok : mchgDepthOK b C = true) :
    gC logCap (8 * b) C 0 0 < 1 := by
  obtain ⟨hC2, _, h30, _⟩ := mchgDepthOK_unpack hlt28 hok
  unfold gC
  rw [ite_eq_right (by omega : ¬ C ≤ 0)]
  simp only [Nat.sub_zero, Nat.mul_zero]
  rw [div_lt_one (by have := Nat.factorial_pos C; positivity)]
  have hlog : (logCap * logCap) ^ C = 2 ^ (240 * C) := by
    unfold logCap; rw [← pow_add, ← pow_mul]
  have hnat : (logCap * logCap) ^ C < Nat.factorial C * 2 ^ (C * (8 * b + 1)) := by
    rw [hlog]
    have hpos : 0 < 2 ^ (240 * C) := by positivity
    exact lt_of_lt_of_le (lt_mul_of_one_lt_right hpos (by decide)) h30
  exact_mod_cast hnat

private theorem gC_ge_tangent {b C k s : ℕ} (hs : s ≤ logCap) (hlt28 : b < 31) (hok : mchgDepthOK b C = true) :
    gC logCap (8 * b) C 0 0 * (1 - ((mchgLNum C : ℝ≥0) / (mchgLDen C : ℝ≥0)) * (s : ℝ≥0) / (logCap : ℝ≥0)) ≤
      gC logCap (8 * b) C k s := by
  obtain ⟨hC2, hslope, _, _⟩ := mchgDepthOK_unpack hlt28 hok
  have hg0_lt : gC logCap (8 * b) C 0 0 < 1 := gC_zero_lt_one hlt28 hok
  by_cases hk : C ≤ k
  · have h1 : gC logCap (8 * b) C k s = 1 := by unfold gC; rw [ite_eq_left hk]
    rw [h1]
    calc gC logCap (8 * b) C 0 0 * (1 - _)
        ≤ gC logCap (8 * b) C 0 0 * 1 := mul_le_mul_of_nonneg_left tsub_le_self bot_le
      _ ≤ 1 := by rw [mul_one]; exact hg0_lt.le
  · push Not at hk
    refine le_trans ?_ (gC_zero_le_gC_k (by omega) hk hg0_lt.le)
    -- Reduce to `1 - Lr * s / logCap ≤ ((logCap^2 - s^2) / logCap^2)^C`
    set Lr : ℝ≥0 := (mchgLNum C : ℝ≥0) / (mchgLDen C : ℝ≥0)
    have hratio : gC logCap (8 * b) C 0 s =
        gC logCap (8 * b) C 0 0 * (((logCap * logCap - s * s : ℕ) : ℝ≥0) / ((logCap * logCap : ℕ) : ℝ≥0)) ^ C := by
      unfold gC
      rw [ite_eq_right (by omega : ¬ C ≤ 0), ite_eq_right (by omega : ¬ C ≤ 0)]
      simp only [Nat.sub_zero, Nat.mul_zero]
      have hne : ((logCap * logCap : ℕ) : ℝ≥0) ^ C ≠ 0 := by unfold logCap; positivity
      rw [div_pow, div_mul_div_comm, mul_comm (((logCap * logCap : ℕ) : ℝ≥0) ^ C),
        mul_div_mul_right _ _ hne]
    rw [hratio]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    by_cases h1le : 1 ≤ Lr * (s : ℝ≥0) / (logCap : ℝ≥0)
    · rw [tsub_eq_zero_of_le h1le]; exact bot_le
    · push Not at h1le
      rw [← NNReal.coe_le_coe]
      set t : ℝ := (s : ℝ) / (logCap : ℝ)
      have hlogpos : (0 : ℝ) < (logCap : ℝ) := by unfold logCap; positivity
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg s) hlogpos.le
      have ht1 : t ≤ 1 := (div_le_one hlogpos).mpr (by exact_mod_cast hs)
      have hsq_le : s * s ≤ logCap * logCap := Nat.mul_le_mul hs hs
      have hbase : ((((logCap * logCap - s * s : ℕ) : ℝ≥0) / ((logCap * logCap : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) =
          1 - t ^ 2 := by
        rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hsq_le]
        push_cast [t]
        field_simp [hlogpos.ne']
      have hlhs : ((1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0) : ℝ≥0) : ℝ) = 1 - (Lr : ℝ) * t := by
        rw [NNReal.coe_sub h1le.le]
        push_cast [t]
        ring
      rw [NNReal.coe_pow, hbase, hlhs]
      rcases hslope with ⟨hCeq, hln, hld⟩ | ⟨hCsq, hld⟩
      · subst hCeq
        have hLr : (Lr : ℝ) = 11 / 10 := by simp [Lr, hln, hld]
        rw [hLr]
        exact tangent_C2 t ht0
      · have hLr : (Lr : ℝ) = (mchgLNum C : ℝ) := by simp [Lr, hld]
        rw [hLr]
        have hLt1 : (mchgLNum C : ℝ) * t < 1 := by
          have : ((Lr * (s : ℝ≥0) / (logCap : ℝ≥0) : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h1le
          rw [NNReal.coe_div, NNReal.coe_mul, hLr] at this
          simpa [t, mul_div_assoc] using this
        have hbern := one_sub_pow_ge_one_sub_mul (t ^ 2) (sq_nonneg t) (by nlinarith) C
        have hCsqR : (C : ℝ) ≤ (mchgLNum C : ℝ) ^ 2 := by
          have : (C : ℝ) ≤ ((mchgLNum C * mchgLNum C : ℕ) : ℝ) := by exact_mod_cast hCsq
          push_cast at this; linarith
        have h1 : (C : ℝ) * t ^ 2 ≤ ((mchgLNum C : ℝ) * t) ^ 2 := by
          calc (C : ℝ) * t ^ 2 ≤ (mchgLNum C : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hCsqR (sq_nonneg t)
            _ = ((mchgLNum C : ℝ) * t) ^ 2 := by ring
        have h2 : ((mchgLNum C : ℝ) * t) ^ 2 ≤ (mchgLNum C : ℝ) * t := by
          have hnn : 0 ≤ (mchgLNum C : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
          nlinarith
        linarith

private theorem hMchg_drift_le {b C : ℕ} (hlt28 : b < 31) (hok : mchgDepthOK b C = true) :
    (gC logCap (8 * b) C 0 0 * ((mchgLNum C : ℝ≥0) / (mchgLDen C : ℝ≥0)) / (logCap : ℝ≥0)) /
      (1 - gC logCap (8 * b) C 0 0) ≤ (mchgDeltaU b : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  obtain ⟨hC2, hslope, h30, h43⟩ := mchgDepthOK_unpack hlt28 hok
  have hld_pos : 0 < mchgLDen C := by
    rcases hslope with ⟨_, _, hld⟩ | ⟨_, hld⟩ <;> omega
  set num : ℕ := 2 ^ (240 * C)
  set den : ℕ := Nat.factorial C * 2 ^ (C * (8 * b + 1))
  have hnum_lt_den : num < den := by
    have hpos : 0 < num := by positivity
    omega
  have hg0_eq : gC logCap (8 * b) C 0 0 = (num : ℝ≥0) / (den : ℝ≥0) := by
    unfold gC
    rw [ite_eq_right (by omega : ¬ C ≤ 0)]
    simp only [Nat.sub_zero, Nat.mul_zero]
    congr 1
    · have hlog : (logCap * logCap) ^ C = num := by
        unfold logCap num; rw [← pow_add, ← pow_mul]
      exact_mod_cast hlog
    · simp only [den]; push_cast; rfl
  have hden_pos : (0 : ℝ≥0) < (den : ℝ≥0) := by exact_mod_cast (show 0 < den by omega)
  have hsub_pos : (0 : ℝ≥0) < ((den - num : ℕ) : ℝ≥0) := by exact_mod_cast (show 0 < den - num by omega)
  have h1sub : (1 : ℝ≥0) - gC logCap (8 * b) C 0 0 = ((den - num : ℕ) : ℝ≥0) / (den : ℝ≥0) := by
    rw [hg0_eq, ← NNReal.coe_inj, NNReal.coe_sub (by rw [div_le_one hden_pos]; exact_mod_cast hnum_lt_den.le),
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      NNReal.coe_natCast, Nat.cast_sub hnum_lt_den.le]
    have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast (show den ≠ 0 by omega)
    field_simp [hdenR]
  rw [h1sub, hg0_eq, ← NNReal.coe_le_coe]
  push_cast
  have hld_ne : (mchgLDen C : ℝ) ≠ 0 := by exact_mod_cast hld_pos.ne'
  have hlog_eq : (logCap : ℝ) = (2 : ℝ) ^ 120 := by unfold logCap; norm_num
  rw [hlog_eq]
  have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast (show den ≠ 0 by omega)
  have hsub_ne : ((den - num : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show den - num ≠ 0 by omega)
  have h43R : (mchgLNum C : ℝ) * (num : ℝ) * (2 : ℝ) ^ 19 ≤
      (mchgLDen C : ℝ) * (mchgDeltaU b : ℝ) * ((den - num : ℕ) : ℝ) := by
    exact_mod_cast h43
  rw [inv_pow]
  field_simp [hld_ne, hden_ne, hsub_ne]
  rw [div_le_iff₀ (by
    rw [NNReal.coe_sub (by exact_mod_cast hnum_lt_den.le), NNReal.coe_natCast, NNReal.coe_natCast]
    have : (num : ℝ) < (den : ℝ) := by exact_mod_cast hnum_lt_den
    linarith)]
  rw [NNReal.coe_sub (by exact_mod_cast hnum_lt_den.le), NNReal.coe_natCast, NNReal.coe_natCast]
  rw [Nat.cast_sub hnum_lt_den.le] at h43R
  linarith

/-- Scaled supporting-tangent potential cell `H_C(k, s) = (g_C(k, s) - g_0·(1 - L_rat·s/n)) / (1 - g_0)`. -/
noncomputable def hMchgCell (tree d k s : ℕ) : ℝ≥0 :=
  let b := mchgBytes tree d
  let C := mchgCap tree d
  let g0 := gC logCap (8 * b) C 0 0
  let Lr : ℝ≥0 := (mchgLNum C : ℝ≥0) / (mchgLDen C : ℝ≥0)
  (gC logCap (8 * b) C k s - g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))) / (1 - g0)

theorem hMchgCell_zero (tree d : ℕ) : hMchgCell tree d 0 0 = 0 := by
  unfold hMchgCell
  simp

theorem hMchgCell_ge_one {tree d k s : ℕ} (hp : (tree, d) ∈ mchgTruncDepths)
    (hk : mchgCap tree d ≤ k) : 1 ≤ hMchgCell tree d k s := by
  have hok := mchgTruncDepths_ok (tree, d) hp
  have hg0_lt : gC logCap (8 * mchgBytes tree d) (mchgCap tree d) 0 0 < 1 :=
    gC_zero_lt_one hok.2.2.2.1 hok.2.2.2.2
  have h1sub_pos : (0 : ℝ≥0) < 1 - gC logCap (8 * mchgBytes tree d) (mchgCap tree d) 0 0 :=
    tsub_pos_of_lt hg0_lt
  unfold hMchgCell
  dsimp only
  have hgk : gC logCap (8 * mchgBytes tree d) (mchgCap tree d) k s = 1 := by
    unfold gC; rw [ite_eq_left hk]
  rw [hgk, one_le_div h1sub_pos]
  refine tsub_le_tsub_left ?_ 1
  calc gC logCap (8 * mchgBytes tree d) (mchgCap tree d) 0 0 * (1 - _)
      ≤ gC logCap (8 * mchgBytes tree d) (mchgCap tree d) 0 0 * 1 :=
        mul_le_mul_of_nonneg_left tsub_le_self bot_le
    _ = gC logCap (8 * mchgBytes tree d) (mchgCap tree d) 0 0 := mul_one _

private theorem mchgDeltaAt_eq_of_mem {tree d : ℕ} (hp : (tree, d) ∈ mchgTruncDepths) :
    mchgDeltaAt tree d = mchgDeltaU (mchgBytes tree d) := by
  have hok := mchgTruncDepths_ok (tree, d) hp
  unfold mchgDeltaAt; dsimp only
  have hH : (levels.getD tree (0, 0, 0, 0, [])).1 + (levels.getD tree (0, 0, 0, 0, [])).2.1 = mchgTreeHt tree := by
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hH, ite_eq_left ⟨hok.2.1, hok.2.2.1⟩]

private theorem baseline_step_le (g0 Lr : ℝ≥0) (s : ℕ) :
    g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0)) ≤
      g0 * (1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0)) + g0 * Lr / (logCap : ℝ≥0) := by
  have h1 : (1 : ℝ≥0) - Lr * (s : ℝ≥0) / (logCap : ℝ≥0) ≤
      (1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0)) + Lr / (logCap : ℝ≥0) := by
    rw [tsub_le_iff_right]
    have hadd : Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0) =
        Lr / (logCap : ℝ≥0) + Lr * (s : ℝ≥0) / (logCap : ℝ≥0) := by
      push_cast; ring
    rw [add_assoc, ← hadd]
    exact le_tsub_add
  calc g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))
      ≤ g0 * ((1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0)) + Lr / (logCap : ℝ≥0)) :=
        mul_le_mul_of_nonneg_left h1 bot_le
    _ = g0 * (1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0)) + g0 * Lr / (logCap : ℝ≥0) := by ring

theorem hMchgCell_step_parent {tree d k s : ℕ} (hp : (tree, d) ∈ mchgTruncDepths) (hs : s < logCap) :
    hMchgCell tree d k (s + 1) ≤ hMchgCell tree d k s + (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  have hok := mchgTruncDepths_ok (tree, d) hp
  set b := mchgBytes tree d
  set C := mchgCap tree d
  set g0 := gC logCap (8 * b) C 0 0
  set Lr : ℝ≥0 := (mchgLNum C : ℝ≥0) / (mchgLDen C : ℝ≥0)
  have hnum : gC logCap (8 * b) C k (s + 1) - g0 * (1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0)) ≤
      (gC logCap (8 * b) C k s - g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))) + g0 * Lr / (logCap : ℝ≥0) := by
    rw [tsub_le_iff_right]
    calc gC logCap (8 * b) C k (s + 1)
        ≤ gC logCap (8 * b) C k s := gC_mono_s hs
      _ ≤ (gC logCap (8 * b) C k s - g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))) +
            g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0)) := le_tsub_add
      _ ≤ (gC logCap (8 * b) C k s - g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))) +
            (g0 * (1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0)) + g0 * Lr / (logCap : ℝ≥0)) :=
          add_le_add le_rfl (baseline_step_le g0 Lr s)
      _ = _ := by ring
  unfold hMchgCell
  dsimp only
  calc (gC logCap (8 * b) C k (s + 1) - g0 * (1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0))) / (1 - g0)
      ≤ ((gC logCap (8 * b) C k s - g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))) +
          g0 * Lr / (logCap : ℝ≥0)) / (1 - g0) := div_le_div_of_nonneg_right hnum bot_le
    _ = (gC logCap (8 * b) C k s - g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))) / (1 - g0) +
          (g0 * Lr / (logCap : ℝ≥0)) / (1 - g0) := add_div _ _ _
    _ ≤ (gC logCap (8 * b) C k s - g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))) / (1 - g0) +
          (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
        rw [mchgDeltaAt_eq_of_mem hp]
        exact add_le_add le_rfl (hMchg_drift_le hok.2.2.2.1 hok.2.2.2.2)

open Classical in
theorem hMchgCell_step_self {tree d : ℕ} {L : Log} {q : ByteArray}
    (hp : (tree, d) ∈ mchgTruncDepths) (hl : L.length < logCap)
    (hm : ∃ isInt j bw, mchgMeta q = some (isInt, tree, d, j, bw)) :
    ∑ a : Digest, hMchgCell tree d (mchgHits tree d (L ++ [(q, a)])) (mchgPairCount tree d (L ++ [(q, a)])) ≤
      (hMchgCell tree d (mchgHits tree d L) (mchgPairCount tree d L) +
        (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  obtain ⟨isInt, j, bw, hmq⟩ := hm
  have hok := mchgTruncDepths_ok (tree, d) hp
  set b := mchgBytes tree d
  set C := mchgCap tree d
  set k := mchgHits tree d L
  set s := mchgPairCount tree d L
  set g0 := gC logCap (8 * b) C 0 0
  set Lr : ℝ≥0 := (mchgLNum C : ℝ≥0) / (mchgLDen C : ℝ≥0)
  set B0 : ℝ≥0 := g0 * (1 - Lr * (s : ℝ≥0) / (logCap : ℝ≥0))
  set B1 : ℝ≥0 := g0 * (1 - Lr * ((s + 1 : ℕ) : ℝ≥0) / (logCap : ℝ≥0))
  have hs_lt : s < logCap := lt_of_le_of_lt (mchgPairCount_le_length hok.2.1 L) hl
  have hpair : ∀ a, mchgPairCount tree d (L ++ [(q, a)]) = s + 1 := fun a => by
    rw [mchgPairCount_snoc hok.2.1, hmq]; simp [s]
  have hB256 : 8 * b ≤ 256 := by have := (mchgBytes_range hok.1 hok.2.2.1).2; omega
  have hbw24 : 24 ≤ b := (mchgBytes_range hok.1 hok.2.2.1).1
  have hsum_gC : ∑ a : Digest, gC logCap (8 * b) C (mchgHits tree d (L ++ [(q, a)])) (s + 1) ≤
      gC logCap (8 * b) C k s * 2 ^ 256 := by
    by_cases hdone : C ≤ k
    · have h1 : gC logCap (8 * b) C k s = 1 := by unfold gC; rw [ite_eq_left hdone]
      have h2 : ∀ a, gC logCap (8 * b) C (mchgHits tree d (L ++ [(q, a)])) (s + 1) = 1 := fun a => by
        unfold gC; rw [ite_eq_left (hdone.trans (by rw [mchgHits_snoc]; omega))]
      simp_rw [h2]; rw [h1, one_mul, Finset.sum_const, Finset.card_univ, fintype_card_digest,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · push Not at hdone
      simp_rw [mchgHits_snoc]
      have hcard : (satisfying fun a => isMchgHitAt L tree d q a).card ≤ s * 2 ^ (256 - 8 * b) := by
        have hsub : (satisfying fun a => isMchgHitAt L tree d q a) ⊆
            satisfying fun a => trimMchg b a ∈ exposedMchg L tree d j := by
          intro a ha; rw [mem_satisfying]
          obtain ⟨_, j', hmq', hmem⟩ := (mem_satisfying _ a).mp ha
          rw [hmq, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq'
          obtain ⟨_, _, _, rfl, _⟩ := hmq'; exact hmem
        calc (satisfying fun a => isMchgHitAt L tree d q a).card
            ≤ (satisfying fun a => trimMchg b a ∈ exposedMchg L tree d j).card := Finset.card_le_card hsub
          _ ≤ (exposedMchg L tree d j).card * 2 ^ (8 * (32 - b)) :=
              card_filter_mem_le _ _ _ (card_trimMchg_fiber hbw24)
          _ ≤ s * 2 ^ (256 - 8 * b) := by
              rw [show 8 * (32 - b) = 256 - 8 * b by omega]
              exact Nat.mul_le_mul_right _ card_exposedMchg_le_pairCount
      have hstep := gC_step_hit hs_lt hdone hB256 hcard
      have h256 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ 256 := by positivity
      rw [inv_mul_le_iff₀ h256] at hstep
      simpa [k, mul_comm ((2 : ℝ≥0) ^ 256)] using hstep
  have hsum_sub : ∑ a : Digest, (gC logCap (8 * b) C (mchgHits tree d (L ++ [(q, a)])) (s + 1) - B1) ≤
      ((gC logCap (8 * b) C k s - B0) + g0 * Lr / (logCap : ℝ≥0)) * 2 ^ 256 := by
    have hadd : ∑ a : Digest, (gC logCap (8 * b) C (mchgHits tree d (L ++ [(q, a)])) (s + 1) - B1) +
        B1 * 2 ^ 256 = ∑ a : Digest, gC logCap (8 * b) C (mchgHits tree d (L ++ [(q, a)])) (s + 1) := by
      have hB1sum : B1 * 2 ^ 256 = ∑ _a : Digest, B1 := by
        rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hB1sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ =>
        tsub_add_cancel_of_le (gC_ge_tangent (by omega) hok.2.2.2.1 hok.2.2.2.2)
    refine le_of_add_le_add_right (a := B1 * 2 ^ 256) ?_
    rw [hadd]
    calc ∑ a : Digest, gC logCap (8 * b) C (mchgHits tree d (L ++ [(q, a)])) (s + 1)
        ≤ gC logCap (8 * b) C k s * 2 ^ 256 := hsum_gC
      _ ≤ ((gC logCap (8 * b) C k s - B0) + B0) * 2 ^ 256 :=
          mul_le_mul_of_nonneg_right le_tsub_add bot_le
      _ ≤ ((gC logCap (8 * b) C k s - B0) + (B1 + g0 * Lr / (logCap : ℝ≥0))) * 2 ^ 256 :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl (baseline_step_le g0 Lr s)) bot_le
      _ = ((gC logCap (8 * b) C k s - B0) + g0 * Lr / (logCap : ℝ≥0)) * 2 ^ 256 + B1 * 2 ^ 256 := by ring
  simp_rw [hpair]
  unfold hMchgCell
  dsimp only
  rw [← Finset.sum_div]
  calc (∑ a : Digest, (gC logCap (8 * b) C (mchgHits tree d (L ++ [(q, a)])) (s + 1) - B1)) / (1 - g0)
      ≤ (((gC logCap (8 * b) C k s - B0) + g0 * Lr / (logCap : ℝ≥0)) * 2 ^ 256) / (1 - g0) :=
        div_le_div_of_nonneg_right hsum_sub bot_le
    _ = ((gC logCap (8 * b) C k s - B0) / (1 - g0) + (g0 * Lr / (logCap : ℝ≥0)) / (1 - g0)) * 2 ^ 256 := by
        rw [mul_div_right_comm, add_div]
    _ ≤ ((gC logCap (8 * b) C k s - B0) / (1 - g0) + (mchgDeltaAt tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
        rw [mchgDeltaAt_eq_of_mem hp]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hMchg_drift_le hok.2.2.2.1 hok.2.2.2.2)) bot_le

/-- Sum of scaled supporting-tangent MCHG potentials across all 19 truncated depths (`= 0` at `[]`, `≥ 1` on `BadMchg`). -/
noncomputable def sumHMchg (L : Log) : ℝ≥0 :=
  ∑ i : Fin mchgTruncDepths.length,
    hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2
      (mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L)
      (mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L)

theorem sumHMchg_nil : sumHMchg [] = 0 := by
  unfold sumHMchg
  simp [mchgHits_nil, mchgPairCount_nil, hMchgCell_zero]

theorem not_badMchg_of_sumHMchg_lt_one {L : Log} (h : sumHMchg L < 1) : ¬ BadMchg L := by
  rintro ⟨p, hp, hge⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  set idx : Fin mchgTruncDepths.length := ⟨i, hi⟩
  have h1 : (1 : ℝ≥0) ≤ hMchgCell (mchgTruncDepths[idx]).1 (mchgTruncDepths[idx]).2
      (mchgHits (mchgTruncDepths[idx]).1 (mchgTruncDepths[idx]).2 L)
      (mchgPairCount (mchgTruncDepths[idx]).1 (mchgTruncDepths[idx]).2 L) :=
    hMchgCell_ge_one (List.getElem_mem hi) hge
  set f : Fin mchgTruncDepths.length → ℝ≥0 := fun j =>
    hMchgCell (mchgTruncDepths[j]).1 (mchgTruncDepths[j]).2
      (mchgHits (mchgTruncDepths[j]).1 (mchgTruncDepths[j]).2 L)
      (mchgPairCount (mchgTruncDepths[j]).1 (mchgTruncDepths[j]).2 L)
  have hle : f idx ≤ sumHMchg L := Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ idx)
  exact not_lt.mpr (h1.trans hle) h

/-- Coupled `(d, d + 1)` per-query `sumHMchg` drift ceiling in units of `2^-139`. -/
def stepDeltaH (q : ByteArray) : ℕ :=
  match mchgMeta q with
  | some (_, tree, d, _, _) => mchgDeltaAt tree d + mchgDeltaAt tree (d + 1)
  | none => 0

theorem sumHMchg_snoc_of_none {L : Log} {q : ByteArray} (hm : mchgMeta q = none) (a : Digest) :
    sumHMchg (L ++ [(q, a)]) = sumHMchg L := by
  unfold sumHMchg
  refine Finset.sum_congr rfl fun i _ => ?_
  have hok := mchgTruncDepths_ok mchgTruncDepths[i] (List.getElem_mem i.isLt)
  have hh : mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 (L ++ [(q, a)]) =
      mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L := by
    rw [mchgHits_snoc]
    have hnh : ¬ isMchgHitAt L (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 q a := by
      rintro ⟨_, _, hmq, _⟩; rw [hm] at hmq; cases hmq
    rw [ite_eq_right hnh, add_zero]
  have hp : mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 (L ++ [(q, a)]) =
      mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L := by
    rw [mchgPairCount_snoc hok.2.1, hm]; simp
  rw [hh, hp]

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
        ∑ a : Digest, hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2
            (mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 (L ++ [(q, a)]))
            (mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 (L ++ [(q, a)])) ≤
          (hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2
            (mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L)
            (mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L) +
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
      · have hhits : ∀ a, mchgHits p.1 p.2 (L ++ [(q, a)]) = mchgHits p.1 p.2 L := fun a => by
          rw [mchgHits_snoc]
          suffices ¬ isMchgHitAt L p.1 p.2 q a by simp [this]
          rintro ⟨_, _, hmq, _⟩
          rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
          exact hself (Prod.ext hmq.2.1.symm hmq.2.2.1.symm)
        simp_rw [hhits]
        by_cases hpar : p = (tree, d + 1)
        · rw [if_neg hself, if_pos hpar, zero_add]
          have hp1 : p.1 = tree := congrArg Prod.fst hpar
          have hp2 : p.2 = d + 1 := congrArg Prod.snd hpar
          have hhs : mchgPairCount p.1 p.2 L < logCap :=
            lt_of_le_of_lt (mchgPairCount_le_length hok.2.1 L) hl
          have hstep_a : ∀ a : Digest, hMchgCell p.1 p.2 (mchgHits p.1 p.2 L)
                (mchgPairCount p.1 p.2 (L ++ [(q, a)])) ≤
              hMchgCell p.1 p.2 (mchgHits p.1 p.2 L) (mchgPairCount p.1 p.2 L) +
                (mchgDeltaAt tree (d + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := fun a => by
            rw [mchgPairCount_snoc hok.2.1, hm]; dsimp only
            have hne1 : ¬ (tree = p.1 ∧ d = p.2) := by omega
            rw [if_neg hne1]
            split_ifs
            · rw [← hp1, ← hp2]; exact hMchgCell_step_parent hmem hhs
            · rw [add_zero]; exact le_self_add
          calc ∑ a : Digest, _
              ≤ ∑ _a : Digest, (hMchgCell p.1 p.2 (mchgHits p.1 p.2 L) (mchgPairCount p.1 p.2 L) +
                  (mchgDeltaAt tree (d + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) :=
                Finset.sum_le_sum fun a _ => hstep_a a
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                  Nat.cast_pow, Nat.cast_ofNat]
        · rw [if_neg hself, if_neg hpar, add_zero, zero_mul, add_zero]
          have hpair : ∀ a, mchgPairCount p.1 p.2 (L ++ [(q, a)]) = mchgPairCount p.1 p.2 L := fun a => by
            rw [mchgPairCount_snoc hok.2.1, hm]; dsimp only
            have hne1 : ¬ (tree = p.1 ∧ d = p.2) := fun ⟨h1, h2⟩ => hself (Prod.ext h1.symm h2.symm)
            have hne2 : ¬ (isInt = true ∧ tree = p.1 ∧ d = p.2 - 1) := by
              rintro ⟨_, h1, h2⟩
              exact hpar (Prod.ext h1.symm (by have := hok.2.1; omega))
            rw [if_neg hne1, if_neg hne2, add_zero]
          simp_rw [hpair]
          rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat]
    calc ∑ i : Fin mchgTruncDepths.length, _
        ≤ ∑ i : Fin mchgTruncDepths.length,
            ((hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2
              (mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L)
              (mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L) +
              ((if mchgTruncDepths[i] = (tree, d) then (mchgDeltaAt tree d : ℝ≥0) else 0) +
               (if mchgTruncDepths[i] = (tree, d + 1) then (mchgDeltaAt tree (d + 1) : ℝ≥0) else 0)) *
                (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256) := Finset.sum_le_sum fun i _ => hcell i
      _ = (∑ i : Fin mchgTruncDepths.length,
              hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2
                (mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L)
                (mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L) +
            ((∑ i : Fin mchgTruncDepths.length,
                if mchgTruncDepths[i] = (tree, d) then (mchgDeltaAt tree d : ℝ≥0) else 0) +
             (∑ i : Fin mchgTruncDepths.length,
                if mchgTruncDepths[i] = (tree, d + 1) then (mchgDeltaAt tree (d + 1) : ℝ≥0) else 0)) *
              (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ (∑ i : Fin mchgTruncDepths.length,
              hMchgCell (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2
                (mchgHits (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L)
                (mchgPairCount (mchgTruncDepths[i]).1 (mchgTruncDepths[i]).2 L) +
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
  have hexp1 : Real.exp 1 ≤ ((33 : ℝ) / 32) ^ 33 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : (2.7182818286 : ℝ) ≤ ((33 : ℝ) / 32) ^ 33 := by norm_num
    exact h1.le.trans h2
  have h1 : (1 + (p : ℝ) / 32) ^ M ≤ ((33 : ℝ) / 32) ^ A := by
    have hle : 1 + (p : ℝ) / 32 ≤ Real.exp ((p : ℝ) / 32) := by
      have := Real.add_one_le_exp ((p : ℝ) / 32); linarith
    have hpow : (1 + (p : ℝ) / 32) ^ M ≤ Real.exp ((M : ℝ) * ((p : ℝ) / 32)) := by
      calc (1 + (p : ℝ) / 32) ^ M
          ≤ (Real.exp ((p : ℝ) / 32)) ^ M := pow_le_pow_left₀ (by positivity) hle M
        _ = Real.exp ((M : ℝ) * ((p : ℝ) / 32)) := (Real.exp_nat_mul _ M).symm
    have h33 : (Real.exp ((M : ℝ) * ((p : ℝ) / 32))) ^ 33 ≤ (((33 : ℝ) / 32) ^ A) ^ 33 := by
      rw [← Real.exp_nat_mul]
      have harg : (33 : ℝ) * ((M : ℝ) * ((p : ℝ) / 32)) ≤ (A : ℝ) := by
        have hAR : (33 : ℝ) * (M : ℝ) * (p : ℝ) ≤ (32 : ℝ) * (A : ℝ) := by exact_mod_cast hA
        linarith
      calc Real.exp ((33 : ℝ) * ((M : ℝ) * ((p : ℝ) / 32)))
          ≤ Real.exp (A : ℝ) := Real.exp_le_exp.mpr harg
        _ = Real.exp ((A : ℝ) * 1) := by ring_nf
        _ = (Real.exp 1) ^ A := Real.exp_nat_mul 1 A
        _ ≤ (((33 : ℝ) / 32) ^ 33) ^ A := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 A
        _ = (((33 : ℝ) / 32) ^ A) ^ 33 := by rw [← pow_mul, ← pow_mul, mul_comm]
    refine hpow.trans ?_
    by_contra hgt
    push Not at hgt
    have : (((33 : ℝ) / 32) ^ A) ^ 33 < (Real.exp ((M : ℝ) * ((p : ℝ) / 32))) ^ 33 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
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
    refine prob_boundedCount_gt_le _ _ logCap (33 * 2 ^ 51 * queryT.getD t.val 0) (mchgPMax t.val)
      ((queryT.getD t.val 0 : ℝ≥0) / 2 ^ 64)
      (fun _ _ _ => card_powOK6T_le _ (queryT_le_2_64 t.isLt)) ?_ (le_rfl) G
    have hlog : (logCap : ℝ≥0) = (2 : ℝ≥0) ^ 120 := by unfold logCap; norm_num
    rw [hlog]; push_cast; field_simp; ring_nf; exact le_rfl
  calc ∑ t : Fin 3, _ ≤ ∑ _t : Fin 3, ((2 : ℝ≥0)⁻¹ ^ 185) := Finset.sum_le_sum fun t _ => heach t
    _ = 3 * (2 : ℝ≥0)⁻¹ ^ 185 := by simp

theorem prob_badLoad0_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadLoad0 L) G [] ≤ 22 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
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
        set num := 33 * mchgDrawC p.1 * 2 ^ 56 * queryT.getD p.1 0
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
        have hlog : (logCap : ℝ≥0) = (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ 56 := by unfold logCap; norm_num
        rw [hlog]
        have hne : (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ p.2 ≠ 0 := by positivity
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        calc (33 : ℝ≥0) * ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ 56) * ((mchgDrawC p.1 : ℝ≥0) * (queryT.getD p.1 0 : ℝ≥0))
            = (2 : ℝ≥0) ^ 64 * (num : ℝ≥0) := by simp only [num]; push_cast; ring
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
    _ = 19 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mchgTruncDepths_length, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 22 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by gcongr; norm_num

theorem prob_badLoad1_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadLoad1 L) G [] ≤ 22 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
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
    _ = 19 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mchgTruncDepths_length, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 22 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by gcongr; norm_num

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
/-- Under `¬ BadTop L ∧ ¬ BadMchg L`, the hit count at any valid depth `d ∈ [1..H]` is `< mchgCap tree d`. -/
theorem mchgHits_lt_cap {L : Log} (h28 : ¬ BadTop L) (hM : ¬ BadMchg L)
    {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) :
    mchgHits tree d L ≤ mchgCap tree d - 1 := by
  by_cases hlt : mchgBytes tree d < 31
  · have hmem := mem_mchgTruncDepths ht hd1 hd2 hlt
    have hnot : ¬ mchgCap tree d ≤ mchgHits tree d L := fun hge => hM ⟨(tree, d), hmem, hge⟩
    omega
  · have h28eq : mchgBytes tree d = 31 := by
      have hv := mchgBytes_valid tree d ht hd2
      have hne32 : mchgBytes tree d ≠ 32 := by
        have hcheck : (List.range 3).all (fun t =>
            (List.range (mchgTreeHt t)).all (fun k => decide (mchgBytes t (k + 1) ≠ 32))) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
        have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
        have hd' : d - 1 + 1 = d := by omega
        rw [hd'] at h2
        exact of_decide_eq_true h2
      rcases hv with h | h | h | h <;> omega
    have hempty : mchgHitIndices tree d L = ∅ := by
      unfold mchgHitIndices
      rw [Finset.filter_eq_empty_iff]
      intro t ht' hhit
      have hlt' := Finset.mem_range.mp ht'
      rw [List.getElem?_eq_getElem hlt'] at hhit
      exact h28 ⟨t, hlt', tree, d, hd1, h28eq, hhit⟩
    simp [mchgHits, hempty]

open Classical in
/-- Key counting lemma: for any set `S ⊆ reachEntries L tree root (d+1)` whose targets `(j, trim e.2)` lie
in a finite set `T`, at most `T.card + mchgHits tree (d+1) L` elements can lie in `S` (under `¬ FullBad L`). -/
theorem card_subset_reach_le_targets_add_hits {L : Log} (hnd : (L.map Prod.fst).Nodup)
    {tree d : ℕ} {root : Digest} {S : Finset (ℕ × (ByteArray × Digest))} {T : Finset (ℕ × Digest)}
    (hS : ∀ je ∈ S, je ∈ reachEntries L tree root (d + 1) ∧
      (je.1, trimMchg (mchgBytes tree (d + 1)) je.2.2) ∈ T) :
    S.card ≤ T.card + mchgHits tree (d + 1) L := by
  set bw := mchgBytes tree (d + 1)
  let key : ℕ × (ByteArray × Digest) → ℕ × Digest := fun je => (je.1, trimMchg bw je.2.2)
  let idxOf : (ByteArray × Digest) → ℕ := fun e => L.idxOf e
  let isFirst : ℕ × (ByteArray × Digest) → Prop := fun je =>
    ∀ je' ∈ S, key je' = key je → idxOf je.2 ≤ idxOf je'.2
  have hS_mem : ∀ je ∈ S, je.2 ∈ L := fun je hje => (mem_reachEntries_succ.mp (hS je hje).1).1
  have hidx_inj : ∀ {e1 e2}, e1 ∈ L → e2 ∈ L → idxOf e1 = idxOf e2 → e1 = e2 := by
    intro e1 e2 h1 h2 heq
    have hg1 : L[idxOf e1]'(List.idxOf_lt_length_of_mem h1) = e1 := List.getElem_idxOf _
    have hg2 : L[idxOf e2]'(List.idxOf_lt_length_of_mem h2) = e2 := List.getElem_idxOf _
    rw [← hg1, ← hg2]; simp [heq]
  have hpart : S.card = (S.filter isFirst).card + (S.filter fun je => ¬ isFirst je).card :=
    (Finset.card_filter_add_card_filter_not (s := S) isFirst).symm
  rw [hpart]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.card_le_card_of_injOn key (fun je hje => (hS je (Finset.mem_filter.mp hje).1).2) ?_
    intro je1 h1 je2 h2 hkeq
    obtain ⟨h1S, hf1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, hf2⟩ := Finset.mem_filter.mp h2
    have hle1 : idxOf je1.2 ≤ idxOf je2.2 := hf1 je2 h2S hkeq.symm
    have hle2 : idxOf je2.2 ≤ idxOf je1.2 := hf2 je1 h1S hkeq
    have heq2 : je1.2 = je2.2 := hidx_inj (hS_mem je1 h1S) (hS_mem je2 h2S) (le_antisymm hle1 hle2)
    have heq1 : je1.1 = je2.1 := (Prod.mk.inj hkeq).1
    exact Prod.ext heq1 heq2
  · refine Finset.card_le_card_of_injOn (fun je => idxOf je.2) ?_ ?_
    · intro je hje
      obtain ⟨hjeS, hnf⟩ := Finset.mem_filter.mp hje
      have hmem := hS_mem je hjeS
      have hlt : idxOf je.2 < L.length := List.idxOf_lt_length_of_mem hmem
      have hget : L[idxOf je.2]'hlt = je.2 := List.getElem_idxOf _
      simp only [isFirst, not_forall, not_le] at hnf
      obtain ⟨je', hje'S, hkeq, hidx_lt⟩ := hnf
      have hmem' := hS_mem je' hje'S
      have hlt' : idxOf je'.2 < L.length := List.idxOf_lt_length_of_mem hmem'
      have hget' : L[idxOf je'.2]'hlt' = je'.2 := List.getElem_idxOf _
      have hje'_in_take : je'.2 ∈ L.take (idxOf je.2) := by
        rw [← hget']
        have hlt_take : idxOf je'.2 < (L.take (idxOf je.2)).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := idxOf je'.2) (h := hlt_take)]
        exact List.getElem_mem hlt_take
      obtain ⟨_, ⟨isInt, bw', hm⟩, _⟩ := mem_reachEntries_succ.mp (hS je hjeS).1
      obtain ⟨_, ⟨isInt', bw'', hm'⟩, _⟩ := mem_reachEntries_succ.mp (hS je' hje'S).1
      have hbw' : bw' = bw := (mchgMeta_bounds hm).2.2.2.1
      rw [hbw'] at hm
      unfold mchgHitIndices
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, hget]
      refine ⟨isInt, je.1, hm, ?_⟩
      unfold exposedMchg
      refine Finset.mem_union_left _ ?_
      rw [List.mem_toFinset]
      have hj_eq : je'.1 = je.1 := (Prod.mk.inj hkeq).1
      have htrim_eq : trimMchg (mchgBytes tree (d + 1)) je'.2.2 = trimMchg (mchgBytes tree (d + 1)) je.2.2 :=
        (Prod.mk.inj hkeq).2
      refine List.mem_map.mpr ⟨je'.2, List.mem_filter.mpr ⟨hje'_in_take, ?_⟩, htrim_eq⟩
      rw [hm']; exact decide_eq_true ⟨rfl, rfl, hj_eq⟩
    · intro je1 h1 je2 h2 heq
      obtain ⟨h1S, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, _⟩ := Finset.mem_filter.mp h2
      have he2 : je1.2 = je2.2 := hidx_inj (hS_mem je1 h1S) (hS_mem je2 h2S) heq
      obtain ⟨_, ⟨_, _, hm1⟩, _⟩ := mem_reachEntries_succ.mp (hS je1 h1S).1
      obtain ⟨_, ⟨_, _, hm2⟩, _⟩ := mem_reachEntries_succ.mp (hS je2 h2S).1
      rw [he2] at hm1; rw [hm1] at hm2
      simp only [Option.some.injEq, Prod.mk.injEq] at hm2
      exact Prod.ext hm2.2.2.2.1 he2

open Classical in
/-- Per-node reachable entries bound along a single path: `≤ mchgRMax tree (d + 1)`. -/
theorem card_reachEntries_node_le {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hM : ¬ BadMchg L)
    {tree : ℕ} (ht : tree < 3) (root : Digest) :
    ∀ d ≤ mchgTreeHt tree, ∀ j,
      ((reachEntries L tree root d).filter fun pe => pe.1 = j).card ≤ mchgRMax tree (d + 1) := by
  have hndF : (L.map Prod.fst).Nodup := Classical.byContradiction fun h => hfb (Or.inl h)
  have hndS : (L.map Prod.snd).Nodup := Classical.byContradiction fun h => hfb (Or.inr (Or.inl h))
  intro d
  induction d with
  | zero =>
    intro _ j
    unfold mchgRMax; simp only [Nat.sub_self, List.range_zero, List.map_nil, List.sum_nil, add_zero]
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [Finset.mem_filter, reachEntries, Finset.mem_image, List.mem_toFinset] at hx hy
    obtain ⟨⟨ex, ⟨hexL, hexr, _⟩, rfl⟩, _⟩ := hx
    obtain ⟨⟨ey, ⟨heyL, heyr, _⟩, rfl⟩, _⟩ := hy
    have heq : ex = ey := List.inj_on_of_nodup_map hndS hexL heyL (hexr.trans heyr.symm)
    rw [heq]
  | succ d ih =>
    intro hd j
    have hd_le : d ≤ mchgTreeHt tree := by omega
    set S := (reachEntries L tree root (d + 1)).filter fun pe => pe.1 = j
    set T := ((reachEntries L tree root d).filter fun pe => pe.1 = j / 2).image fun pe =>
      (j, childMchg (mchgBytes tree (d + 1)) pe.2.1 (j % 2))
    have hST : ∀ je ∈ S, je ∈ reachEntries L tree root (d + 1) ∧
        (je.1, trimMchg (mchgBytes tree (d + 1)) je.2.2) ∈ T := by
      intro je hje
      obtain ⟨hr, hje1⟩ := Finset.mem_filter.mp hje
      subst hje1
      obtain ⟨_, _, ep, hep, hdig⟩ := mem_reachEntries_succ.mp hr
      refine ⟨hr, Finset.mem_image.mpr ⟨(je.1 / 2, ep), Finset.mem_filter.mpr ⟨hep, rfl⟩, ?_⟩⟩
      exact Prod.ext rfl hdig.symm
    have hc1 := card_subset_reach_le_targets_add_hits hndF hST
    have hcT : T.card ≤ ((reachEntries L tree root d).filter fun pe => pe.1 = j / 2).card :=
      Finset.card_image_le
    have hih := ih hd_le (j / 2)
    have hhits := mchgHits_lt_cap h28 hM ht (by omega) hd
    have hR : mchgRMax tree (d + 1 + 1) = mchgRMax tree (d + 1) + (mchgCap tree (d + 1) - 1) := by
      unfold mchgRMax
      have h1 : d + 1 + 1 - 1 = d + 1 := by omega
      have h2 : d + 1 - 1 = d := by omega
      rw [h1, h2, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    omega

open Classical in
/-- Per-node reachable digests bound: `(reachDigestsAt L tree root d j).card ≤ mchgRMax tree d`. -/
theorem card_reachDigestsAt_le {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hM : ¬ BadMchg L)
    {tree d j : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ mchgTreeHt tree) (root : Digest) :
    (reachDigestsAt L tree root d j).card ≤ mchgRMax tree d := by
  unfold reachDigestsAt
  refine Finset.card_image_le.trans ?_
  have h := card_reachEntries_node_le hfb h28 hM ht root (d - 1) (by omega) (j / 2)
  rwa [show d - 1 + 1 = d by omega] at h

open Classical in
/-- Total reachable entries bound: `(reachEntries L tree root d).card ≤ 2^d + ∑_{k=1}^d (C(k)-1)·2^(d-k)`. -/
theorem card_reachEntries_le {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hM : ¬ BadMchg L)
    {tree : ℕ} (ht : tree < 3) (root : Digest) :
    ∀ d ≤ mchgTreeHt tree,
      (reachEntries L tree root d).card ≤
        2 ^ d + ((List.range d).map fun k => (mchgCap tree (k + 1) - 1) * 2 ^ (d - (k + 1))).sum := by
  have hndF : (L.map Prod.fst).Nodup := Classical.byContradiction fun h => hfb (Or.inl h)
  have hndS : (L.map Prod.snd).Nodup := Classical.byContradiction fun h => hfb (Or.inr (Or.inl h))
  intro d
  induction d with
  | zero =>
    intro _
    simp only [pow_zero, List.range_zero, List.map_nil, List.sum_nil, add_zero]
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [reachEntries, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hx hy
    obtain ⟨ex, ⟨hexL, hexr, _⟩, rfl⟩ := hx
    obtain ⟨ey, ⟨heyL, heyr, _⟩, rfl⟩ := hy
    have heq : ex = ey := List.inj_on_of_nodup_map hndS hexL heyL (hexr.trans heyr.symm)
    rw [heq]
  | succ d ih =>
    intro hd
    set bw := mchgBytes tree (d + 1)
    set prev := reachEntries L tree root d
    set T : Finset (ℕ × Digest) := prev.biUnion fun pe =>
      {(2 * pe.1, childMchg bw pe.2.1 0), (2 * pe.1 + 1, childMchg bw pe.2.1 1)}
    have hST : ∀ je ∈ reachEntries L tree root (d + 1),
        je ∈ reachEntries L tree root (d + 1) ∧ (je.1, trimMchg bw je.2.2) ∈ T := by
      intro je hje
      obtain ⟨_, _, ep, hep, hdig⟩ := mem_reachEntries_succ.mp hje
      refine ⟨hje, Finset.mem_biUnion.mpr ⟨(je.1 / 2, ep), hep, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases Nat.mod_two_eq_zero_or_one je.1 with h0 | h1
      · left; exact ⟨by omega, by simpa [bw, h0] using hdig⟩
      · right; exact ⟨by omega, by simpa [bw, h1] using hdig⟩
    have hc1 := card_subset_reach_le_targets_add_hits hndF hST
    have hcT : T.card ≤ 2 * prev.card := by
      calc T.card ≤ ∑ pe ∈ prev, ({(2 * pe.1, childMchg bw pe.2.1 0), (2 * pe.1 + 1, childMchg bw pe.2.1 1)} :
              Finset (ℕ × Digest)).card := Finset.card_biUnion_le
        _ ≤ ∑ _pe ∈ prev, 2 := Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
        _ = 2 * prev.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hih := ih (by omega)
    have hhits := mchgHits_lt_cap h28 hM ht (by omega) hd
    have hsum_succ : ((List.range (d + 1)).map fun k => (mchgCap tree (k + 1) - 1) * 2 ^ (d + 1 - (k + 1))).sum =
        2 * ((List.range d).map fun k => (mchgCap tree (k + 1) - 1) * 2 ^ (d - (k + 1))).sum +
          (mchgCap tree (d + 1) - 1) := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.sub_self, pow_zero, mul_one]
      congr 1
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      have hkd : k < d := List.mem_range.mp hk
      rw [show d + 1 - (k + 1) = (d - (k + 1)) + 1 by omega, pow_succ]
      ring
    rw [hsum_succ, pow_succ']
    omega

open Classical in
/-- Total leaf reachable entries bound: `(reachEntries L tree root H).card ≤ 2^H + deltaA tree`. -/
theorem card_reachEntries_H_le {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hM : ¬ BadMchg L)
    {tree : ℕ} (ht : tree < 3) (root : Digest) :
    (reachEntries L tree root (mchgTreeHt tree)).card ≤ 2 ^ mchgTreeHt tree + deltaA tree := by
  have h := card_reachEntries_le hfb h28 hM ht root (mchgTreeHt tree) le_rfl
  have hda : ((List.range (mchgTreeHt tree)).map fun k =>
      (mchgCap tree (k + 1) - 1) * 2 ^ (mchgTreeHt tree - (k + 1))).sum = deltaA tree := by
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> rfl
  rwa [hda] at h

open Classical in
/-- Exact non-canonical entries bound across commit-to-query log growth `Lc = L.take jc ⊆ Lq = L.take jq`:
every `(j, e) ∈ reachEntries Lq tree root d` differing from `canonEntry Lc tree root d j` is accounted for by
at most `∑_{k=1}^d (C(k) - 1) · 2^(d - k)` entries (`≤ deltaA tree` at `d = H`). -/
theorem card_nonCanon_le {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hM : ¬ BadMchg L)
    {tree jc jq : ℕ} (ht : tree < 3) (hjcq : jc ≤ jq) (hjq : jq ≤ L.length) (root : Digest)
    (hroot_before : ∀ e ∈ L.take jq, e.2 = root → IsRootQ e.1 → e ∈ L.take jc) :
    ∀ d ≤ mchgTreeHt tree,
      ((reachEntries (L.take jq) tree root d).filter fun je =>
        some je.2 ≠ canonEntry (L.take jc) tree root d je.1).card ≤
      ((List.range d).map fun k => (mchgCap tree (k + 1) - 1) * 2 ^ (d - (k + 1))).sum := by
  set Lc := L.take jc
  set Lq := L.take jq
  have hpre : Lc <+: Lq := by
    have htake : Lc = Lq.take jc := by simp only [Lc, Lq, List.take_take, Nat.min_eq_left hjcq]
    rw [htake]; exact List.take_prefix _ _
  have hLq_pre : Lq <+: L := List.take_prefix _ _
  obtain ⟨suf, hsuf⟩ := hLq_pre
  have hfb_q : ¬ FullBad Lq := not_fullBad_of_append (hsuf ▸ hfb)
  have h28_q : ¬ BadTop Lq := not_badTop_of_append (hsuf ▸ h28)
  have hM_q : ¬ BadMchg Lq := fun hm => hM (hsuf ▸ badMchg_mono hm)
  have hndF : (Lq.map Prod.fst).Nodup := Classical.byContradiction fun h => hfb_q (Or.inl h)
  have hndS : (Lq.map Prod.snd).Nodup := Classical.byContradiction fun h => hfb_q (Or.inr (Or.inl h))
  intro d
  induction d with
  | zero =>
    intro _
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun je hje hne => ?_))
    simp only [reachEntries, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hje
    obtain ⟨e, ⟨heq, her, hem⟩, rfl⟩ := hje
    have hec : e ∈ Lc := hroot_before e heq her ⟨true, tree, 0, 32, hem⟩
    have hfind : canonEntry Lc tree root 0 0 = some e := by
      unfold canonEntry; rw [ite_eq_left rfl]
      cases hf : Lc.find? (fun e' => decide (e'.2 = root ∧ mchgMeta e'.1 = some (true, tree, 0, 0, 32))) with
      | none =>
        have := List.find?_eq_none.mp hf e hec; simp [her, hem] at this
      | some e' =>
        have h1 : e' ∈ Lq := hpre.subset (List.mem_of_find?_eq_some hf)
        have h2 : e'.2 = root := (of_decide_eq_true (List.find?_some
          (p := fun e' : ByteArray × Digest => decide (e'.2 = root ∧ mchgMeta e'.1 = some (true, tree, 0, 0, 32))) hf)).1
        rw [List.inj_on_of_nodup_map hndS h1 heq (h2.trans her.symm)]
    exact hne hfind.symm
  | succ d ih =>
    intro hd
    set bw := mchgBytes tree (d + 1)
    set NCd := (reachEntries Lq tree root d).filter fun je => some je.2 ≠ canonEntry Lc tree root d je.1
    set NC1 := (reachEntries Lq tree root (d + 1)).filter fun je =>
      some je.2 ≠ canonEntry Lc tree root (d + 1) je.1
    set T_nc : Finset (ℕ × Digest) := NCd.biUnion fun pe =>
      {(2 * pe.1, childMchg bw pe.2.1 0), (2 * pe.1 + 1, childMchg bw pe.2.1 1)}
    let key : ℕ × (ByteArray × Digest) → ℕ × Digest := fun je => (je.1, trimMchg bw je.2.2)
    let idxOf : (ByteArray × Digest) → ℕ := fun e => Lq.idxOf e
    let isFirstNC : ℕ × (ByteArray × Digest) → Prop := fun je =>
      key je ∈ T_nc ∧ ∀ je' ∈ NC1, key je' = key je → idxOf je.2 ≤ idxOf je'.2
    have hNC1_mem : ∀ je ∈ NC1, je.2 ∈ Lq := fun je hje =>
      (mem_reachEntries_succ.mp (Finset.mem_filter.mp hje).1).1
    have hidx_inj : ∀ {e1 e2}, e1 ∈ Lq → e2 ∈ Lq → idxOf e1 = idxOf e2 → e1 = e2 := by
      intro e1 e2 h1 h2 heq
      have hg1 : Lq[idxOf e1]'(List.idxOf_lt_length_of_mem h1) = e1 := List.getElem_idxOf _
      have hg2 : Lq[idxOf e2]'(List.idxOf_lt_length_of_mem h2) = e2 := List.getElem_idxOf _
      rw [← hg1, ← hg2]; simp [heq]
    have hpart : NC1.card = (NC1.filter isFirstNC).card + (NC1.filter fun je => ¬ isFirstNC je).card :=
      (Finset.card_filter_add_card_filter_not (s := NC1) isFirstNC).symm
    have hfirst_le : (NC1.filter isFirstNC).card ≤ T_nc.card := by
      refine Finset.card_le_card_of_injOn key (fun je hje => (Finset.mem_filter.mp hje).2.1) ?_
      intro je1 h1 je2 h2 hkeq
      obtain ⟨h1S, _, hf1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, _, hf2⟩ := Finset.mem_filter.mp h2
      have heq2 : je1.2 = je2.2 := hidx_inj (hNC1_mem je1 h1S) (hNC1_mem je2 h2S)
        (le_antisymm (hf1 je2 h2S hkeq.symm) (hf2 je1 h1S hkeq))
      have heq1 : je1.1 = je2.1 := (Prod.mk.inj hkeq).1
      exact Prod.ext heq1 heq2
    have hextra_le : (NC1.filter fun je => ¬ isFirstNC je).card ≤ mchgHits tree (d + 1) Lq := by
      refine Finset.card_le_card_of_injOn (fun je => idxOf je.2) ?_ ?_
      · intro je hje
        obtain ⟨hjeNC, hnf⟩ := Finset.mem_filter.mp hje
        obtain ⟨hjeR, hne_can⟩ := Finset.mem_filter.mp hjeNC
        obtain ⟨heLq, ⟨isInt, bw', hm⟩, ep, hepR, hdig⟩ := mem_reachEntries_succ.mp hjeR
        have hbw' : bw' = bw := (mchgMeta_bounds hm).2.2.2.1
        rw [hbw'] at hm
        have hlt : idxOf je.2 < Lq.length := List.idxOf_lt_length_of_mem heLq
        have hget : Lq[idxOf je.2]'hlt = je.2 := List.getElem_idxOf _
        unfold mchgHitIndices
        dsimp only
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr hlt, ?_⟩
        rw [List.getElem?_eq_getElem hlt, hget]
        refine ⟨isInt, je.1, hm, ?_⟩
        by_cases hkT : key je ∈ T_nc
        · -- Not earliest in `NC1` -> earlier `je' ∈ NC1` has same `(je.1, trimMchg bw je.2.2)`
          have hnotf : ¬ ∀ je' ∈ NC1, key je' = key je → idxOf je.2 ≤ idxOf je'.2 :=
            fun h => hnf ⟨hkT, h⟩
          simp only [not_forall, not_le] at hnotf
          obtain ⟨je', hje'NC, hkeq, hidx_lt⟩ := hnotf
          have hmem' := hNC1_mem je' hje'NC
          have hlt' : idxOf je'.2 < Lq.length := List.idxOf_lt_length_of_mem hmem'
          have hget' : Lq[idxOf je'.2]'hlt' = je'.2 := List.getElem_idxOf _
          have hje'_in_take : je'.2 ∈ Lq.take (idxOf je.2) := by
            rw [← hget']
            have hlt_take : idxOf je'.2 < (Lq.take (idxOf je.2)).length := by rw [List.length_take]; omega
            rw [← List.getElem_take (i := idxOf je'.2) (h := hlt_take)]
            exact List.getElem_mem hlt_take
          obtain ⟨_, ⟨_, _, hm'⟩, _⟩ := mem_reachEntries_succ.mp (Finset.mem_filter.mp hje'NC).1
          have hj_eq : je'.1 = je.1 := (Prod.mk.inj hkeq).1
          have htrim_eq : trimMchg (mchgBytes tree (d + 1)) je'.2.2 = trimMchg (mchgBytes tree (d + 1)) je.2.2 :=
            (Prod.mk.inj hkeq).2
          unfold exposedMchg
          refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨je'.2, List.mem_filter.mpr ⟨hje'_in_take, ?_⟩, htrim_eq⟩))
          rw [hm']; exact decide_eq_true ⟨rfl, rfl, hj_eq⟩
        · -- `key je ∉ T_nc` -> parent `(je.1 / 2, ep)` CANNOT be in `NCd`, so `some ep = canonEntry Lc tree root d (je.1 / 2)`!
          have hep_can : some ep = canonEntry Lc tree root d (je.1 / 2) := by
            by_contra hne_p
            have hpNC : (je.1 / 2, ep) ∈ NCd := Finset.mem_filter.mpr ⟨hepR, hne_p⟩
            apply hkT
            refine Finset.mem_biUnion.mpr ⟨(je.1 / 2, ep), hpNC, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, key]
            rcases Nat.mod_two_eq_zero_or_one je.1 with h0 | h1
            · left; exact ⟨by omega, by simpa [bw, h0] using hdig⟩
            · right; exact ⟨by omega, by simpa [bw, h1] using hdig⟩
          -- `ep ∈ Lc` (so `idxOf ep < jc`), and `ep` is internal at `(tree, d, je.1 / 2)`!
          have hep_in_Lc : ep ∈ Lc := by
            cases d with
            | zero =>
              unfold canonEntry at hep_can; split_ifs at hep_can
              exact List.mem_of_find?_eq_some hep_can.symm
            | succ d' =>
              unfold canonEntry at hep_can
              obtain ⟨_, _, hf⟩ := Option.bind_eq_some_iff.mp hep_can.symm
              exact List.mem_of_find?_eq_some hf
          have hep_meta : ∃ bwp, mchgMeta ep.1 = some (true, tree, d, je.1 / 2, bwp) := by
            cases d with
            | zero =>
              simp only [reachEntries, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Prod.mk.injEq] at hepR
              obtain ⟨e', ⟨_, _, hm'⟩, hj0, rfl⟩ := hepR
              exact ⟨32, by rwa [← hj0]⟩
            | succ d' =>
              obtain ⟨_, ⟨isIntP, bwp, hmP⟩, _⟩ := mem_reachEntries_succ.mp hepR
              have hbP := mchgMeta_bounds hmP
              have hltH : d' + 1 < mchgTreeHt tree := by omega
              have htP : isIntP = true := hbP.2.2.2.2.1.mpr hltH
              exact ⟨bwp, htP ▸ hmP⟩
          -- Split on whether `je.2 ∈ Lc` or `je.2 ∉ Lc`!
          by_cases heLc : je.2 ∈ Lc
          · -- `je.2 ∈ Lc`, so `canonEntry Lc tree root (d+1) je.1 = some e1` with `idxOf e1 < idxOf je.2`!
            let pred : (ByteArray × Digest) → Bool := fun e =>
              (match mchgMeta e.1 with | some (_, t, d', j', _) => decide (t = tree ∧ d' = d + 1 ∧ j' = je.1) | none => false) &&
              decide (trimMchg bw e.2 = childMchg bw ep.1 (je.1 % 2))
            have hcan_eq : canonEntry Lc tree root (d + 1) je.1 = Lc.find? pred := by
              unfold canonEntry; rw [← hep_can]; rfl
            have hpred_je : pred je.2 = true := by
              simp only [pred, hm, bw, hdig, Bool.and_eq_true, decide_eq_true_eq, and_self]
            cases hf : Lc.find? pred with
            | none =>
              have hnone := List.find?_eq_none.mp hf je.2 heLc
              exact absurd hpred_je hnone
            | some e1 =>
              rw [hf] at hcan_eq
              obtain ⟨hp1, i1, hi1_lt, hLc_i1, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
              have hne1 : je.2 ≠ e1 := fun h => hne_can (by rw [h, hcan_eq])
              have hLc_len : Lc.length = jc := by
                rw [List.length_take]; exact Nat.min_eq_left (by omega)
              have hLq_len : Lq.length = jq := by
                rw [List.length_take]; exact Nat.min_eq_left hjq
              have hLq_i1 : Lq[i1]'(by omega) = e1 := by
                rw [← hLc_i1]; simp only [Lc, Lq, List.getElem_take]
              have hidx_je_lt_jc : idxOf je.2 < jc := by
                obtain ⟨i2, hi2, hLc_i2⟩ := List.mem_iff_getElem.mp heLc
                have hLq_i2 : Lq[i2]'(by omega) = je.2 := by
                  rw [← hLc_i2]; simp only [Lc, Lq, List.getElem_take]
                have heq_q : (Lq[idxOf je.2]'hlt).1 = (Lq[i2]'(by omega)).1 := by rw [hget, hLq_i2]
                have := List.nodup_iff_injective_getElem.mp hndF (a₁ := ⟨idxOf je.2, by simpa using hlt⟩)
                  (a₂ := ⟨i2, by simpa using (show i2 < Lq.length by omega)⟩) (by simpa using heq_q)
                have hi_eq : idxOf je.2 = i2 := congrArg Fin.val this
                omega
              have hi1_lt_je : i1 < idxOf je.2 := by
                by_contra hge
                have hlt_or : idxOf je.2 < i1 := by
                  have hne_idx : idxOf je.2 ≠ i1 := fun h => hne1 (by rw [← hget, ← hLq_i1]; simp [h])
                  omega
                have hnot := hmin (idxOf je.2) hlt_or
                have hLc_je : Lc[idxOf je.2]'(by omega) = je.2 := by
                  calc Lc[idxOf je.2]'(by omega) = L[idxOf je.2]'(by omega) := List.getElem_take
                    _ = Lq[idxOf je.2]'hlt := List.getElem_take.symm
                    _ = je.2 := hget
                rw [hLc_je] at hnot
                simp [hpred_je] at hnot
              have he1_take : e1 ∈ Lq.take (idxOf je.2) := by
                rw [← hLq_i1]
                have ht1 : i1 < (Lq.take (idxOf je.2)).length := by rw [List.length_take]; omega
                rw [← List.getElem_take (i := i1) (h := ht1)]
                exact List.getElem_mem ht1
              obtain ⟨hp1a, hp1b⟩ := Bool.and_eq_true_iff.mp hp1
              have hp1b' : trimMchg bw e1.2 = childMchg bw ep.1 (je.1 % 2) := of_decide_eq_true hp1b
              have htrim1 : trimMchg (mchgBytes tree (d + 1)) e1.2 = trimMchg (mchgBytes tree (d + 1)) je.2.2 :=
                hp1b'.trans hdig.symm
              unfold exposedMchg
              refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨e1, List.mem_filter.mpr ⟨he1_take, hp1a⟩, htrim1⟩))
          · -- `je.2 ∉ Lc` -> `idxOf je.2 ≥ jc > idxOf ep`, so parent `ep ∈ Lq.take (idxOf je.2)`!
            have hidx_ge_jc : jc ≤ idxOf je.2 := by
              by_contra hlt_jc
              apply heLc
              have htake : Lc = Lq.take jc := by rw [List.take_take, Nat.min_eq_left hjcq]
              rw [htake, ← hget]
              have ht2 : idxOf je.2 < (Lq.take jc).length := by rw [List.length_take]; omega
              rw [← List.getElem_take (i := idxOf je.2) (h := ht2)]
              exact List.getElem_mem ht2
            have hep_in_take : ep ∈ Lq.take (idxOf je.2) := by
              have htake : Lc = (Lq.take (idxOf je.2)).take jc := by
                simp only [Lc, Lq, List.take_take]; congr 1; omega
              rw [htake] at hep_in_Lc
              exact List.mem_of_mem_take hep_in_Lc
            obtain ⟨bwp, hmp⟩ := hep_meta
            unfold exposedMchg
            refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨ep, List.mem_filter.mpr ⟨hep_in_take, ?_⟩, hdig.symm⟩))
            simp [hmp]
      · intro je1 h1 je2 h2 heq
        obtain ⟨h1S, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, _⟩ := Finset.mem_filter.mp h2
        have he2 : je1.2 = je2.2 := hidx_inj (hNC1_mem je1 h1S) (hNC1_mem je2 h2S) heq
        obtain ⟨_, ⟨_, _, hm1⟩, _⟩ := mem_reachEntries_succ.mp (Finset.mem_filter.mp h1S).1
        obtain ⟨_, ⟨_, _, hm2⟩, _⟩ := mem_reachEntries_succ.mp (Finset.mem_filter.mp h2S).1
        rw [he2] at hm1; rw [hm1] at hm2
        simp only [Option.some.injEq, Prod.mk.injEq] at hm2
        exact Prod.ext hm2.2.2.2.1 he2
    have hcT : T_nc.card ≤ 2 * NCd.card := by
      calc T_nc.card ≤ ∑ pe ∈ NCd, ({(2 * pe.1, childMchg bw pe.2.1 0), (2 * pe.1 + 1, childMchg bw pe.2.1 1)} :
              Finset (ℕ × Digest)).card := Finset.card_biUnion_le
        _ ≤ ∑ _pe ∈ NCd, 2 := Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
        _ = 2 * NCd.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hih := ih (by omega)
    have hhits := mchgHits_lt_cap h28_q hM_q ht (by omega) hd
    have hsum_succ : ((List.range (d + 1)).map fun k => (mchgCap tree (k + 1) - 1) * 2 ^ (d + 1 - (k + 1))).sum =
        2 * ((List.range d).map fun k => (mchgCap tree (k + 1) - 1) * 2 ^ (d - (k + 1))).sum +
          (mchgCap tree (d + 1) - 1) := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.sub_self, pow_zero, mul_one]
      congr 1
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      have hkd : k < d := List.mem_range.mp hk
      rw [show d + 1 - (k + 1) = (d - (k + 1)) + 1 by omega, pow_succ]
      ring
    rw [hsum_succ]
    omega

open Classical in
/-- Non-canonical leaf entries bound at `d = H`: `≤ deltaA tree`. -/
theorem card_nonCanon_H_le {L : Log} (hfb : ¬ FullBad L) (h28 : ¬ BadTop L) (hM : ¬ BadMchg L)
    {tree jc jq : ℕ} (ht : tree < 3) (hjcq : jc ≤ jq) (hjq : jq ≤ L.length) (root : Digest)
    (hroot_before : ∀ e ∈ L.take jq, e.2 = root → IsRootQ e.1 → e ∈ L.take jc) :
    ((reachEntries (L.take jq) tree root (mchgTreeHt tree)).filter fun je =>
      some je.2 ≠ canonEntry (L.take jc) tree root (mchgTreeHt tree) je.1).card ≤ deltaA tree := by
  have h := card_nonCanon_le hfb h28 hM ht hjcq hjq root hroot_before (mchgTreeHt tree) le_rfl
  have hda : ((List.range (mchgTreeHt tree)).map fun k =>
      (mchgCap tree (k + 1) - 1) * 2 ^ (mchgTreeHt tree - (k + 1))).sum = deltaA tree := by
    rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> rfl
  rwa [hda] at h

end Lvm.Bip
