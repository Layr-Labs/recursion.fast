-- Packed front layout (`DIET-Wire v2`, `no-fold`) for compact Shape B (`P17B`, Wave 5 `A3b`,
-- `26x26x25-TIGHT-b224`, `M = 21` / `M_32 = 22`, 3-level `ht=[26,26,25]`, `D=4, S=6`, `080` 9-rd, zero `pB`).
-- Compresses the 14,744-byte logical front (1,843 8-byte words) down to 12,976 physical bytes with an 8-byte
-- prefix (`0x53` + 48 tail nonce bits + `0x03`), 1,604 kept 8-byte aligned data words (`12,832 B`, omitting
-- header constants `magic`, `b=1`, `n=2^17` and the three grind-0 OOD nonces), and 1,088 trailing main nonce
-- bits (`136 B`, 0 padding bits).
-- Total: 236 nonce words, 233 of them in 1,136 bits (the three grind-0 OOD nonces are zero words).
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false

namespace Lvm6.CompactB

/-- Logical uncompressed front length (`20,776 B = 2,597` 8-byte words). -/
abbrev logicalFrontB : Nat := 20776

/-- Physical compressed front length (`19,622 B = 8 B prefix + 19,440 B data + 174 B trailing nonces`). -/
abbrev shortFrontBytes : Nat := 19622

/-- Number of 8-byte logical words in the Shape-B front (`20,776 / 8 = 2,597`). -/
abbrev denseWordsB : Nat := 2597

/-- Number of kept 8-byte data words in the physical prefix (`2,430 * 8 = 19,440 B`). -/
abbrev wireDataWordsB : Nat := 2430

/-- Byte offset where the trailing main nonce bit stream starts (`8 + 19,440 = 19,448`). -/
abbrev wireDataEndB : Nat := 19448

/-- Nonce bits in the trailing stream (`1,392` bits in `174 B`, 0 padding bits; remaining 48 bits sit in bytes `1..7`). -/
abbrev wireMainNonceBitsB : Nat := 1392

/-- Total nonce bits packed across trailing stream and header bytes `1..7` (`1,440` bits). -/
abbrev wireNonceBitsB : Nat := 1440

/-- Zero padding bits at the end of the trailing nonce stream (`8·shortFrontBytes − 8·wireDataEndB −
wireMainNonceBitsB`: `0` with this ladder). The expansion rejects a nonzero padding bit, the top
`wirePadBitsB` bits of the last byte (the stream is little-endian: its last bit is the byte's low bits). -/
abbrev wirePadBitsB : Nat := 0

/-- Compact `(tag, arg)` specification of all 2,597 logical words (`310` entries, zero-backtrack GW):
  - `(0, count)`: `count` consecutive kept 8-byte data words at `8 + 8 * dWord`,
  - `(1, count)`: `count` guaranteed-zero words (the nonces of the three grind-0 OOD groups),
  - `(2, srcDataWord)`: copy of kept data word `srcDataWord` at `8 + 8 * srcDataWord`,
  - `(3, bitWidth)`: little-endian nonce of `bitWidth` bits (`nBit < 1392` in trailing stream, else bytes `1..7`),
  - `(4, constVal)`: constant 64-bit header word (`MAGIC_B`, `b=1`, `n=2^17`). -/
def frontSpec : Array (Nat × Nat) := #[
  (4, 216173015878495315), (4, 1), (4, 131072), (0, 106), (1, 1), (0, 4), (3, 11), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 8), (3, 8), (0, 8),
  (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8),
  (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 18), (3, 8), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 8), (3, 8), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 8), (3, 8), (3, 6), (3, 6), (3, 6),
  (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6),
  (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7),
  (0, 4), (3, 7), (0, 4), (3, 7), (0, 2), (3, 7), (0, 62), (3, 20), (0, 8), (3, 22),
  (0, 8), (3, 22), (0, 8), (3, 22), (0, 8), (3, 22), (0, 8), (3, 22), (0, 8), (3, 22),
  (0, 16), (1, 1), (0, 4), (3, 30), (0, 704), (3, 22), (0, 8), (3, 22), (0, 8), (3, 22),
  (0, 8), (3, 22), (0, 8), (3, 22), (0, 12), (1, 1), (0, 4), (3, 30), (0, 544), (3, 22),
  (0, 8), (3, 22), (0, 8), (3, 22), (0, 8), (3, 22), (0, 8), (3, 21), (0, 264), (3, 27)
]

/-- Static 8-byte zero buffer for single-buffer `copySlice` expansion. -/
def zeroPad8 : ByteArray := ⟨Array.replicate 8 0⟩

/-- Encode the low 64 bits of `v` as an 8-byte little-endian `ByteArray`. -/
def putLE64 (v : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat v, UInt8.ofNat (v / 2 ^ 8), UInt8.ofNat (v / 2 ^ 16), UInt8.ofNat (v / 2 ^ 24),
     UInt8.ofNat (v / 2 ^ 32), UInt8.ofNat (v / 2 ^ 40), UInt8.ofNat (v / 2 ^ 48), UInt8.ofNat (v / 2 ^ 56)]⟩

/-- Push the 8 little-endian bytes of a `UInt64` onto `out`. -/
@[inline] def pushU64LE (out : ByteArray) (v : UInt64) : ByteArray :=
  let out := out.push v.toUInt8
  let out := out.push (v >>> 8).toUInt8
  let out := out.push (v >>> 16).toUInt8
  let out := out.push (v >>> 24).toUInt8
  let out := out.push (v >>> 32).toUInt8
  let out := out.push (v >>> 40).toUInt8
  let out := out.push (v >>> 48).toUInt8
  out.push (v >>> 56).toUInt8

private theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_ofNat_toNat (k : Nat) (hk : k < 64) : (UInt64.ofNat k).toNat = k := by
  change (BitVec.ofNat 64 k).toNat = k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem u64_shr_toNat (v : UInt64) (k : Nat) (hk : k < 64) :
    (v >>> UInt64.ofNat k).toNat = v.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, u64_ofNat_toNat k hk, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem u8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256
  rw [BitVec.toNat_ofNat]

private theorem u64_toUInt8_eq (v : UInt64) : v.toUInt8 = UInt8.ofNat v.toNat := by
  apply u8_eq_of_toNat
  rw [UInt64.toNat_toUInt8, u8_ofNat_toNat]

theorem pushU64LE_eq (out : ByteArray) (v : UInt64) :
    pushU64LE out v = out ++ putLE64 v.toNat := by
  have hshift (k : Nat) (hk : k < 64) :
      (v >>> UInt64.ofNat k).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ k) := by
    rw [u64_toUInt8_eq, u64_shr_toNat v k hk]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (pushU64LE out v).data.toList = (out ++ putLE64 v.toNat).data.toList
  unfold pushU64LE putLE64
  have s8 : (v >>> 8).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ 8) := hshift 8 (by decide)
  have s16 : (v >>> 16).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ 16) := hshift 16 (by decide)
  have s24 : (v >>> 24).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ 24) := hshift 24 (by decide)
  have s32 : (v >>> 32).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ 32) := hshift 32 (by decide)
  have s40 : (v >>> 40).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ 40) := hshift 40 (by decide)
  have s48 : (v >>> 48).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ 48) := hshift 48 (by decide)
  have s56 : (v >>> 56).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ 56) := hshift 56 (by decide)
  rw [u64_toUInt8_eq, s8, s16, s24, s32, s40, s48, s56]
  simp only [ByteArray.data_push, ByteArray.data_append, Array.toList_push, Array.toList_append,
    List.append_assoc, List.cons_append, List.nil_append]

/-- Total byte read at index `i`, defaulting to `0` past `p.size`. -/
@[inline] def byteNatD (p : ByteArray) (i : Nat) : Nat :=
  if h : i < p.size then (p[i]'h).toNat else 0

/-- Little-endian 64-bit natural number at byte offset `off` in `p` (zero-padded past `p.size`). -/
def getLE64Nat (p : ByteArray) (off : Nat) : Nat :=
  byteNatD p off +
  2 ^ 8 * byteNatD p (off + 1) +
  2 ^ 16 * byteNatD p (off + 2) +
  2 ^ 24 * byteNatD p (off + 3) +
  2 ^ 32 * byteNatD p (off + 4) +
  2 ^ 40 * byteNatD p (off + 5) +
  2 ^ 48 * byteNatD p (off + 6) +
  2 ^ 56 * byteNatD p (off + 7)

theorem byteNatD_lt (p : ByteArray) (i : Nat) : byteNatD p i < 256 := by
  unfold byteNatD
  split
  · exact UInt8.toNat_lt _
  · decide

theorem getLE64Nat_lt (p : ByteArray) (off : Nat) : getLE64Nat p off < 2 ^ 64 := by
  unfold getLE64Nat
  have h0 := byteNatD_lt p off
  have h1 := byteNatD_lt p (off + 1)
  have h2 := byteNatD_lt p (off + 2)
  have h3 := byteNatD_lt p (off + 3)
  have h4 := byteNatD_lt p (off + 4)
  have h5 := byteNatD_lt p (off + 5)
  have h6 := byteNatD_lt p (off + 6)
  have h7 := byteNatD_lt p (off + 7)
  omega

/-- Fast `UInt64` little-endian load at byte offset `off` in `p` (zero-padded past `p.size`). -/
@[inline] def getLE64U64 (p : ByteArray) (off : Nat) : UInt64 :=
  let b (i : Nat) : UInt64 := if h : i < p.size then (p[i]'h).toUInt64 else 0
  b off + (b (off + 1) <<< 8) + (b (off + 2) <<< 16) + (b (off + 3) <<< 24) +
    (b (off + 4) <<< 32) + (b (off + 5) <<< 40) + (b (off + 6) <<< 48) + (b (off + 7) <<< 56)

private theorem u64_b_toNat (p : ByteArray) (i : Nat) :
    (if h : i < p.size then (p[i]'h).toUInt64 else (0 : UInt64)).toNat = byteNatD p i := by
  unfold byteNatD
  split
  · exact UInt8.toNat_toUInt64 _
  · rfl

private theorem u64_shl_toNat (x : UInt64) (k : Nat) (hk : k < 64) (hx : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< UInt64.ofNat k).toNat = x.toNat * 2 ^ k := by
  rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat k hk, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hx]

private theorem u64_add_toNat_of_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem getLE64U64_toNat (p : ByteArray) (off : Nat) :
    (getLE64U64 p off).toNat = getLE64Nat p off := by
  unfold getLE64U64 getLE64Nat
  dsimp only
  have h0 := byteNatD_lt p off
  have h1 := byteNatD_lt p (off + 1)
  have h2 := byteNatD_lt p (off + 2)
  have h3 := byteNatD_lt p (off + 3)
  have h4 := byteNatD_lt p (off + 4)
  have h5 := byteNatD_lt p (off + 5)
  have h6 := byteNatD_lt p (off + 6)
  have h7 := byteNatD_lt p (off + 7)
  have hb (k : Nat) : (if h : off + k < p.size then (p[off + k]'h).toUInt64 else (0 : UInt64)).toNat = byteNatD p (off + k) :=
    u64_b_toNat p (off + k)
  have s1 : ((if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) <<< 8).toNat =
      byteNatD p (off + 1) * 2 ^ 8 := by
    have := u64_shl_toNat (if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) 8 (by decide) (by rw [hb 1]; omega)
    rw [hb 1] at this; exact this
  have s2 : ((if h : off + 2 < p.size then (p[off + 2]'h).toUInt64 else 0) <<< 16).toNat =
      byteNatD p (off + 2) * 2 ^ 16 := by
    have := u64_shl_toNat (if h : off + 2 < p.size then (p[off + 2]'h).toUInt64 else 0) 16 (by decide) (by rw [hb 2]; omega)
    rw [hb 2] at this; exact this
  have s3 : ((if h : off + 3 < p.size then (p[off + 3]'h).toUInt64 else 0) <<< 24).toNat =
      byteNatD p (off + 3) * 2 ^ 24 := by
    have := u64_shl_toNat (if h : off + 3 < p.size then (p[off + 3]'h).toUInt64 else 0) 24 (by decide) (by rw [hb 3]; omega)
    rw [hb 3] at this; exact this
  have s4 : ((if h : off + 4 < p.size then (p[off + 4]'h).toUInt64 else 0) <<< 32).toNat =
      byteNatD p (off + 4) * 2 ^ 32 := by
    have := u64_shl_toNat (if h : off + 4 < p.size then (p[off + 4]'h).toUInt64 else 0) 32 (by decide) (by rw [hb 4]; omega)
    rw [hb 4] at this; exact this
  have s5 : ((if h : off + 5 < p.size then (p[off + 5]'h).toUInt64 else 0) <<< 40).toNat =
      byteNatD p (off + 5) * 2 ^ 40 := by
    have := u64_shl_toNat (if h : off + 5 < p.size then (p[off + 5]'h).toUInt64 else 0) 40 (by decide) (by rw [hb 5]; omega)
    rw [hb 5] at this; exact this
  have s6 : ((if h : off + 6 < p.size then (p[off + 6]'h).toUInt64 else 0) <<< 48).toNat =
      byteNatD p (off + 6) * 2 ^ 48 := by
    have := u64_shl_toNat (if h : off + 6 < p.size then (p[off + 6]'h).toUInt64 else 0) 48 (by decide) (by rw [hb 6]; omega)
    rw [hb 6] at this; exact this
  have s7 : ((if h : off + 7 < p.size then (p[off + 7]'h).toUInt64 else 0) <<< 56).toNat =
      byteNatD p (off + 7) * 2 ^ 56 := by
    have := u64_shl_toNat (if h : off + 7 < p.size then (p[off + 7]'h).toUInt64 else 0) 56 (by decide) (by rw [hb 7]; omega)
    rw [hb 7] at this; exact this
  have a1 : ((if h : off < p.size then (p[off]'h).toUInt64 else 0) +
      ((if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) <<< 8)).toNat =
      byteNatD p off + byteNatD p (off + 1) * 2 ^ 8 := by
    rw [u64_add_toNat_of_lt _ _ (by rw [u64_b_toNat, s1]; omega), u64_b_toNat, s1]
  have a2 : ((if h : off < p.size then (p[off]'h).toUInt64 else 0) +
      ((if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) <<< 8) +
      ((if h : off + 2 < p.size then (p[off + 2]'h).toUInt64 else 0) <<< 16)).toNat =
      byteNatD p off + byteNatD p (off + 1) * 2 ^ 8 + byteNatD p (off + 2) * 2 ^ 16 := by
    rw [u64_add_toNat_of_lt _ _ (by rw [a1, s2]; omega), a1, s2]
  have a3 : ((if h : off < p.size then (p[off]'h).toUInt64 else 0) +
      ((if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) <<< 8) +
      ((if h : off + 2 < p.size then (p[off + 2]'h).toUInt64 else 0) <<< 16) +
      ((if h : off + 3 < p.size then (p[off + 3]'h).toUInt64 else 0) <<< 24)).toNat =
      byteNatD p off + byteNatD p (off + 1) * 2 ^ 8 + byteNatD p (off + 2) * 2 ^ 16 +
        byteNatD p (off + 3) * 2 ^ 24 := by
    rw [u64_add_toNat_of_lt _ _ (by rw [a2, s3]; omega), a2, s3]
  have a4 : ((if h : off < p.size then (p[off]'h).toUInt64 else 0) +
      ((if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) <<< 8) +
      ((if h : off + 2 < p.size then (p[off + 2]'h).toUInt64 else 0) <<< 16) +
      ((if h : off + 3 < p.size then (p[off + 3]'h).toUInt64 else 0) <<< 24) +
      ((if h : off + 4 < p.size then (p[off + 4]'h).toUInt64 else 0) <<< 32)).toNat =
      byteNatD p off + byteNatD p (off + 1) * 2 ^ 8 + byteNatD p (off + 2) * 2 ^ 16 +
        byteNatD p (off + 3) * 2 ^ 24 + byteNatD p (off + 4) * 2 ^ 32 := by
    rw [u64_add_toNat_of_lt _ _ (by rw [a3, s4]; omega), a3, s4]
  have a5 : ((if h : off < p.size then (p[off]'h).toUInt64 else 0) +
      ((if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) <<< 8) +
      ((if h : off + 2 < p.size then (p[off + 2]'h).toUInt64 else 0) <<< 16) +
      ((if h : off + 3 < p.size then (p[off + 3]'h).toUInt64 else 0) <<< 24) +
      ((if h : off + 4 < p.size then (p[off + 4]'h).toUInt64 else 0) <<< 32) +
      ((if h : off + 5 < p.size then (p[off + 5]'h).toUInt64 else 0) <<< 40)).toNat =
      byteNatD p off + byteNatD p (off + 1) * 2 ^ 8 + byteNatD p (off + 2) * 2 ^ 16 +
        byteNatD p (off + 3) * 2 ^ 24 + byteNatD p (off + 4) * 2 ^ 32 +
        byteNatD p (off + 5) * 2 ^ 40 := by
    rw [u64_add_toNat_of_lt _ _ (by rw [a4, s5]; omega), a4, s5]
  have a6 : ((if h : off < p.size then (p[off]'h).toUInt64 else 0) +
      ((if h : off + 1 < p.size then (p[off + 1]'h).toUInt64 else 0) <<< 8) +
      ((if h : off + 2 < p.size then (p[off + 2]'h).toUInt64 else 0) <<< 16) +
      ((if h : off + 3 < p.size then (p[off + 3]'h).toUInt64 else 0) <<< 24) +
      ((if h : off + 4 < p.size then (p[off + 4]'h).toUInt64 else 0) <<< 32) +
      ((if h : off + 5 < p.size then (p[off + 5]'h).toUInt64 else 0) <<< 40) +
      ((if h : off + 6 < p.size then (p[off + 6]'h).toUInt64 else 0) <<< 48)).toNat =
      byteNatD p off + byteNatD p (off + 1) * 2 ^ 8 + byteNatD p (off + 2) * 2 ^ 16 +
        byteNatD p (off + 3) * 2 ^ 24 + byteNatD p (off + 4) * 2 ^ 32 +
        byteNatD p (off + 5) * 2 ^ 40 + byteNatD p (off + 6) * 2 ^ 48 := by
    rw [u64_add_toNat_of_lt _ _ (by rw [a5, s6]; omega), a5, s6]
  rw [u64_add_toNat_of_lt _ _ (by rw [a6, s7]; omega), a6, s7]
  omega

/-- Extract `bitWidth` little-endian bits starting at bit offset `bitOff` in `p`. -/
def extractBitsNat (p : ByteArray) (bitOff bitWidth : Nat) : Nat :=
  let wIdx := bitOff / 64
  let sh := bitOff % 64
  let lo := getLE64Nat p (8 * wIdx)
  let hi := getLE64Nat p (8 * (wIdx + 1))
  let joined := (lo / 2 ^ sh + 2 ^ (64 - sh) * hi) % 2 ^ 64
  joined % 2 ^ bitWidth

/-- Fast `UInt64` bit-field extraction matching `extractBitsNat` for `bitWidth < 64`. -/
@[inline] def extractBitsU64 (p : ByteArray) (bitOff bitWidth : Nat) : UInt64 :=
  let wIdx := bitOff / 64
  let sh := bitOff % 64
  let lo := getLE64U64 p (8 * wIdx)
  let joined :=
    if sh = 0 then lo
    else (lo >>> UInt64.ofNat sh) + (getLE64U64 p (8 * (wIdx + 1)) <<< UInt64.ofNat (64 - sh))
  let mask : UInt64 := (1 <<< UInt64.ofNat bitWidth) - 1
  joined &&& mask

theorem extractBitsU64_toNat (p : ByteArray) (bitOff bitWidth : Nat) (hw : bitWidth < 64) :
    (extractBitsU64 p bitOff bitWidth).toNat = extractBitsNat p bitOff bitWidth := by
  unfold extractBitsU64 extractBitsNat
  dsimp only
  let wIdx := bitOff / 64
  let sh := bitOff % 64
  have hsh : sh < 64 := Nat.mod_lt bitOff (by decide)
  have hlo : (getLE64U64 p (8 * wIdx)).toNat = getLE64Nat p (8 * wIdx) := getLE64U64_toNat p _
  have hhi : (getLE64U64 p (8 * (wIdx + 1))).toNat = getLE64Nat p (8 * (wIdx + 1)) := getLE64U64_toNat p _
  have hjoined :
      (if sh = 0 then getLE64U64 p (8 * wIdx)
       else (getLE64U64 p (8 * wIdx) >>> UInt64.ofNat sh) +
         (getLE64U64 p (8 * (wIdx + 1)) <<< UInt64.ofNat (64 - sh))).toNat =
      (getLE64Nat p (8 * wIdx) / 2 ^ sh + 2 ^ (64 - sh) * getLE64Nat p (8 * (wIdx + 1))) % 2 ^ 64 := by
    by_cases hz : sh = 0
    · rw [ite_eq_left hz, hlo, hz]
      simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (getLE64Nat_lt p _)]
    · rw [ite_eq_right hz, UInt64.toNat_add]
      have hs1 : (getLE64U64 p (8 * wIdx) >>> UInt64.ofNat sh).toNat = getLE64Nat p (8 * wIdx) / 2 ^ sh := by
        rw [u64_shr_toNat _ sh hsh, hlo]
      have hs2 : (getLE64U64 p (8 * (wIdx + 1)) <<< UInt64.ofNat (64 - sh)).toNat =
          (getLE64Nat p (8 * (wIdx + 1)) * 2 ^ (64 - sh)) % 2 ^ 64 := by
        have h64s : 64 - sh < 64 := by omega
        rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat (64 - sh) h64s, Nat.mod_eq_of_lt h64s,
          Nat.shiftLeft_eq, hhi]
      rw [hs1, hs2, Nat.add_mod_mod, Nat.mul_comm (getLE64Nat p (8 * (wIdx + 1)))]
  have hmask : (((1 : UInt64) <<< UInt64.ofNat bitWidth) - 1).toNat = 2 ^ bitWidth - 1 := by
    have hpow : 2 ^ bitWidth < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hw
    have hpowPos : 1 ≤ 2 ^ bitWidth := Nat.one_le_pow _ _ (by decide)
    have h1 : ((1 : UInt64) <<< UInt64.ofNat bitWidth).toNat = 2 ^ bitWidth := by
      rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat bitWidth hw, Nat.mod_eq_of_lt hw,
        Nat.shiftLeft_eq]
      change (1 * 2 ^ bitWidth) % 2 ^ 64 = 2 ^ bitWidth
      rw [Nat.one_mul, Nat.mod_eq_of_lt hpow]
    have hle : (1 : UInt64) ≤ (1 : UInt64) <<< UInt64.ofNat bitWidth := by
      change (1 : Nat) ≤ ((1 : UInt64) <<< UInt64.ofNat bitWidth).toNat
      omega
    rw [UInt64.toNat_sub_of_le _ _ hle, h1]
    rfl
  rw [UInt64.toNat_and, hjoined, hmask, Nat.and_two_pow_sub_one_eq_mod]

/-- Inflate one `(arg, width)` slot to an 8-byte little-endian word (`width = 65` is constant `arg`). -/
def inflateWord (p : ByteArray) (slot : Nat × Nat) : ByteArray :=
  if slot.2 = 65 then putLE64 slot.1 else putLE64 (extractBitsNat p slot.1 slot.2)

theorem inflateWord_size (p : ByteArray) (slot : Nat × Nat) :
    (inflateWord p slot).size = 8 := by
  unfold inflateWord
  split <;> rfl

theorem putLE64_getLE64Nat (p : ByteArray) (off : Nat) (h : off + 8 ≤ p.size) :
    putLE64 (getLE64Nat p off) = p.extract off (off + 8) := by
  have hp : p.size = p.data.size := rfl
  have h' : off + 8 ≤ p.data.size := by rw [← hp]; exact h
  have hb (k : Nat) (hk : k < 8) : byteNatD p (off + k) = (p.data[off + k]'(by omega)).toNat := by
    unfold byteNatD
    rw [dite_eq_left (by omega)]
    rfl
  have hlt (k : Nat) (hk : k < 8) : (p.data[off + k]'(by omega)).toNat < 256 := UInt8.toNat_lt _
  have hb0 : byteNatD p off = (p.data[off]'(by omega)).toNat := by
    unfold byteNatD; rw [dite_eq_left (by omega)]; rfl
  have hv : getLE64Nat p off =
      (p.data[off]'(by omega)).toNat +
      2 ^ 8 * (p.data[off + 1]'(by omega)).toNat +
      2 ^ 16 * (p.data[off + 2]'(by omega)).toNat +
      2 ^ 24 * (p.data[off + 3]'(by omega)).toNat +
      2 ^ 32 * (p.data[off + 4]'(by omega)).toNat +
      2 ^ 40 * (p.data[off + 5]'(by omega)).toNat +
      2 ^ 48 * (p.data[off + 6]'(by omega)).toNat +
      2 ^ 56 * (p.data[off + 7]'(by omega)).toNat := by
    unfold getLE64Nat
    rw [hb0, hb 1 (by decide), hb 2 (by decide),
      hb 3 (by decide), hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  have h0 : (p.data[off]'(by omega)).toNat < 256 := UInt8.toNat_lt _
  have h1 := hlt 1 (by decide)
  have h2 := hlt 2 (by decide); have h3 := hlt 3 (by decide)
  have h4 := hlt 4 (by decide); have h5 := hlt 5 (by decide)
  have h6 := hlt 6 (by decide); have h7 := hlt 7 (by decide)
  apply ByteArray.ext
  apply Array.ext
  · simp [putLE64, ByteArray.data_extract, Array.size_extract]
    omega
  · intro i hi1 hi2
    simp only [ByteArray.data_extract, Array.getElem_extract]
    have hbyte (k : Nat) (hk : k < 8) (val : Nat) (heq : val % 256 = (p.data[off + k]'(by omega)).toNat) :
        UInt8.ofNat val = p.data[off + k]'(by omega) := by
      apply u8_eq_of_toNat
      rw [u8_ofNat_toNat]
      exact heq
    match i, hi1, hi2 with
    | 0, _, _ => exact hbyte 0 (by decide) _ (by rw [hv]; change _ = (p.data[off]'(by omega)).toNat; omega)
    | 1, _, _ => exact hbyte 1 (by decide) _ (by rw [hv]; omega)
    | 2, _, _ => exact hbyte 2 (by decide) _ (by rw [hv]; omega)
    | 3, _, _ => exact hbyte 3 (by decide) _ (by rw [hv]; omega)
    | 4, _, _ => exact hbyte 4 (by decide) _ (by rw [hv]; omega)
    | 5, _, _ => exact hbyte 5 (by decide) _ (by rw [hv]; omega)
    | 6, _, _ => exact hbyte 6 (by decide) _ (by rw [hv]; omega)
    | 7, _, _ => exact hbyte 7 (by decide) _ (by rw [hv]; omega)
    | _ + 8, hi1', _ => exact absurd hi1' (by simp [putLE64])

theorem inflateWord_aligned64 (p : ByteArray) (k : Nat) (h : 8 * k + 8 ≤ p.size) :
    inflateWord p (64 * k, 64) = p.extract (8 * k) (8 * k + 8) := by
  unfold inflateWord extractBitsNat
  simp only [show (64 : Nat) ≠ 65 by decide, ↓reduceIte]
  have hdiv : 64 * k / 64 = k := by omega
  have hmod : 64 * k % 64 = 0 := by omega
  rw [hdiv, hmod]
  simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (getLE64Nat_lt p _)]
  exact putLE64_getLE64Nat p (8 * k) h

/-- Bit offset of nonce stream bit `nBit`: trailing stream for `nBit < 1472`, header bytes `1..7` for `1472..1520`. -/
@[inline] def nonceBitOff (nBit : Nat) : Nat :=
  if nBit < wireMainNonceBitsB then 8 * wireDataEndB + nBit else 8 + (nBit - wireMainNonceBitsB)

/-- Expand the `(tag, arg)` specification list into per-word `(arg, width)` slots. -/
def specSlots : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | (tag, arg) :: rest, dWord, nBit =>
    if tag = 0 then
      (List.range arg).map (fun i => (64 * (1 + dWord + i), 64)) ++
        specSlots rest (dWord + arg) nBit
    else if tag = 1 then
      List.replicate arg (0, 0) ++ specSlots rest dWord nBit
    else if tag = 2 then
      (64 * (1 + arg), 64) :: specSlots rest dWord nBit
    else if tag = 3 then
      (nonceBitOff nBit, arg) :: specSlots rest dWord (nBit + arg)
    else
      (arg, 65) :: specSlots rest dWord nBit

/-- The 1,867 `(arg, width)` slots of the DIET-Wire v2 Shape-B front. -/
def frontSlots : List (Nat × Nat) := specSlots frontSpec.toList 0 0

/-- Concatenate a list of byte arrays. -/
def concatBytes (parts : List ByteArray) : ByteArray :=
  parts.foldr ByteArray.append ByteArray.empty

theorem concatBytes_append (a b : List ByteArray) :
    concatBytes (a ++ b) = concatBytes a ++ concatBytes b := by
  induction a with
  | nil => simp [concatBytes]
  | cons x xs ih =>
    change x ++ concatBytes (xs ++ b) = (x ++ concatBytes xs) ++ concatBytes b
    rw [ih, ByteArray.append_assoc]

/-- Logical front word index of each Shape-B Merkle cap (`mapRawOff / 8`). -/
def capFrontWord : Nat → Nat
  | 0 => 105
  | 1 => 982
  | _ => 1741

/-- Append `count` zero words (`8 * count` zero bytes) using `copySlice`. -/
def pushZerosFast : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => pushZerosFast n (zeroPad8.copySlice 0 out out.size 8 false)

/-- Fast array-indexed inflation of all `frontSpec` entries into a pre-allocated buffer. -/
def expandSpecArr (packed : ByteArray) (spec : Array (Nat × Nat))
    (idx dWord nBit : Nat) (front : ByteArray) : ByteArray × Nat × Nat :=
  if h : idx < spec.size then
    let entry := spec[idx]
    let tag := entry.1
    let arg := entry.2
    if tag = 0 then
      let front := packed.copySlice (8 * (1 + dWord)) front front.size (8 * arg) false
      expandSpecArr packed spec (idx + 1) (dWord + arg) nBit front
    else if tag = 1 then
      let front := pushZerosFast arg front
      expandSpecArr packed spec (idx + 1) dWord nBit front
    else if tag = 2 then
      let front := packed.copySlice (8 * (1 + arg)) front front.size 8 false
      expandSpecArr packed spec (idx + 1) dWord nBit front
    else if tag = 3 then
      let v := extractBitsU64 packed (nonceBitOff nBit) arg
      let front := pushU64LE front v
      expandSpecArr packed spec (idx + 1) dWord (nBit + arg) front
    else
      let front := pushU64LE front (UInt64.ofNat arg)
      expandSpecArr packed spec (idx + 1) dWord nBit front
  else
    (front, dWord, nBit)
termination_by spec.size - idx

/-- Expand the DIET-Wire v2 physical front prefix of `packed` into the 16,520-byte logical front.
Rejects if `packed.size < shortFrontBytes` or if any of the `wirePadBitsB` trailing padding bits of the last byte
is nonzero. -/
def expandFront (packed : ByteArray) : Option ByteArray :=
  if h : packed.size < shortFrontBytes then none
  else if (packed[shortFrontBytes - 1]'(by unfold shortFrontBytes at h ⊢; omega)).toNat >>> (8 - wirePadBitsB) ≠ 0 then none
  else
    let (front, dWord, nBit) := expandSpecArr packed frontSpec 0 0 0 (ByteArray.emptyWithCapacity logicalFrontB)
    if front.size = logicalFrontB ∧ dWord = wireDataWordsB ∧ nBit = wireNonceBitsB then some front else none

attribute [local irreducible] frontSlots expandFront

end Lvm6.CompactB
