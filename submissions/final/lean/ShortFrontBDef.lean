-- Packed front layout (`DIET-Wire`) for compact Shape B (`P17B`, 3-level B1, Hotwire lookup).
-- Compresses the 18,720-byte logical front (2,340 8-byte words) down to 16,832 physical bytes:
-- 2,071 kept 8-byte data words (`16,568 B`, including the 824-byte header at bytes `0..824` and
-- all 3 WHIR caps), 4 copied data words (`zerocheck r0 c2 = c1`, `h1[0] = accIn.y`), 2 zero words
-- (`L0 hi[4]`), and 263 bit-packed nonces (`2,112` bits = `264 B`, no padding bits: `one-fold` dropped `t₂`'s).
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false

namespace Lvm6.CompactB

/-- Logical uncompressed front length (`18,720 B = 2,340` 8-byte words). -/
abbrev logicalFrontB : Nat := 18720

/-- Physical compressed front length (`16,832 B = 16,568 B data + 264 B nonces`). -/
abbrev shortFrontBytes : Nat := 16832

/-- Number of 8-byte logical words in the Shape-B front (`18,720 / 8 = 2,340`). -/
abbrev denseWordsB : Nat := 2340

/-- Number of kept 8-byte data words in the physical prefix (`2,071 * 8 = 16,568 B`). -/
abbrev wireDataWordsB : Nat := 2071

/-- Byte length of the kept data-word prefix (`16,568 B`). -/
abbrev wireDataBytesB : Nat := 16568

/-- Total nonce bits packed into the trailing bit stream (`2,112` bits -> `264 B`, no trailing padding bits). -/
abbrev wireNonceBitsB : Nat := 2112

/-- Zero padding bits at the end of the nonce stream (`8·shortFrontBytes − 8·wireDataBytesB − wireNonceBitsB`; `0` with
`one-fold`, `5` before). The expansion rejects a nonzero padding bit, the top `wirePadBitsB` bits of the last byte; with
none there is nothing to check (`b.toNat >>> 8 = 0` for a byte). -/
abbrev wirePadBitsB : Nat := 0

/-- The wire front's bytes are the data words, the nonce stream and its padding, exactly. -/
theorem wirePad_eq : 8 * shortFrontBytes = 8 * wireDataBytesB + wireNonceBitsB + wirePadBitsB ∧ wirePadBitsB < 8 := by
  decide

/-- Compact `(tag, arg)` specification of all 2,340 logical words (`481` entries):
  - `(0, count)`: `count` consecutive kept 8-byte data words in the data prefix,
  - `(1, count)`: `count` guaranteed-zero words (`L0 hi[4]`),
  - `(2, srcDataWord)`: copy of kept data word `srcDataWord`,
  - `(3, bitWidth)`: little-endian nonce of `bitWidth` bits in the trailing bit stream. -/
def frontSpec : Array (Nat × Nat) := #[
  (0, 193), (3, 25), (0, 2), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6),
  (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (0, 50), (3, 9), (0, 6), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6), (3, 7), (0, 6),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 6), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 128), (3, 6), (3, 6),
  (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6),
  (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 8), (3, 6), (3, 6),
  (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6),
  (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (3, 6), (0, 2), (2, 925), (2, 926), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 6), (3, 9), (0, 2), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 18), (3, 6), (3, 6), (2, 101), (2, 102), (0, 86), (3, 11),
  (3, 6), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8),
  (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8), (3, 8), (0, 8),
  (3, 8), (0, 64), (3, 24), (0, 8), (3, 15), (0, 8), (3, 15), (0, 8), (3, 15), (0, 8), (3, 15), (0, 8),
  (3, 15), (0, 8), (1, 2), (0, 4), (3, 25), (0, 2), (3, 43), (0, 8), (3, 15), (0, 8), (3, 15), (0, 8),
  (3, 15), (0, 8), (3, 15), (0, 8), (3, 15), (0, 14), (3, 26), (0, 2), (3, 42), (0, 8), (3, 17), (0, 8),
  (3, 17), (0, 8), (3, 17), (0, 8), (3, 17), (0, 8), (3, 17), (0, 522), (3, 42), (0, 4), (3, 7), (0, 4),
  (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4), (3, 7), (0, 4),
  (3, 7)
]

/-- Static 8-byte zero buffer for single-buffer `copySlice` expansion. -/
def zeroPad8 : ByteArray := ⟨Array.replicate 8 0⟩

theorem copySlice_append_end (src dest : ByteArray) (srcOff len : Nat) (exact : Bool) :
    src.copySlice srcOff dest dest.size len exact = dest ++ src.extract srcOff (srcOff + len) := by
  rw [ByteArray.copySlice_eq_append]
  have h1 : dest.extract 0 dest.size = dest := ByteArray.extract_zero_size
  have h2 : dest.extract (dest.size + min len (src.data.size - srcOff)) dest.data.size = ByteArray.empty := by
    rw [ByteArray.extract_eq_empty_iff, ByteArray.size_data]
    omega
  rw [h1, h2, ByteArray.append_empty]

/-- Encode the low 64 bits of `v` as an 8-byte little-endian `ByteArray`. -/
def putLE64 (v : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat v, UInt8.ofNat (v / 2 ^ 8), UInt8.ofNat (v / 2 ^ 16), UInt8.ofNat (v / 2 ^ 24),
     UInt8.ofNat (v / 2 ^ 32), UInt8.ofNat (v / 2 ^ 40), UInt8.ofNat (v / 2 ^ 48), UInt8.ofNat (v / 2 ^ 56)]⟩

theorem putLE64_size (v : Nat) : (putLE64 v).size = 8 := rfl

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

/-- Inflate one `(bitOff, bitWidth)` slot to an 8-byte little-endian word. -/
def inflateWord (p : ByteArray) (slot : Nat × Nat) : ByteArray :=
  putLE64 (extractBitsNat p slot.1 slot.2)

theorem inflateWord_size (p : ByteArray) (slot : Nat × Nat) :
    (inflateWord p slot).size = 8 := rfl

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
  have hdiv : 64 * k / 64 = k := by omega
  have hmod : 64 * k % 64 = 0 := by omega
  dsimp only
  rw [hdiv, hmod]
  simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (getLE64Nat_lt p _)]
  exact putLE64_getLE64Nat p (8 * k) h

theorem inflateWord_zero (p : ByteArray) : inflateWord p (0, 0) = zeroPad8 := by
  unfold inflateWord extractBitsNat
  dsimp only
  simp only [Nat.pow_zero, Nat.mod_one]
  rfl

/-- Expand the `(tag, arg)` specification list into per-word `(bitOff, bitWidth)` slots. -/
def specSlots : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | (tag, arg) :: rest, dWord, nBit =>
    if tag = 0 then
      (List.range arg).map (fun i => (64 * (dWord + i), 64)) ++
        specSlots rest (dWord + arg) nBit
    else if tag = 1 then
      List.replicate arg (0, 0) ++ specSlots rest dWord nBit
    else if tag = 2 then
      (64 * arg, 64) :: specSlots rest dWord nBit
    else
      (8 * wireDataBytesB + nBit, arg) :: specSlots rest dWord (nBit + arg)

/-- The 2,340 `(bitOff, bitWidth)` slots of the DIET-Wire Shape-B front. -/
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
  | 0 => 189
  | 1 => 1661
  | _ => 1724

set_option maxRecDepth 24000 in
theorem frontSlots_length : frontSlots.length = denseWordsB := by
  decide +kernel

set_option maxRecDepth 24000 in
theorem frontSlots_valid :
    frontSlots.all (fun w => decide (w.2 ≤ 64 ∧ w.1 + w.2 ≤ 8 * shortFrontBytes)) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
/-- Check that `frontSpec` is well-formed: every `(tag, arg)` entry satisfies its range invariants. -/
theorem frontSpec_valid :
    (frontSpec.toList.all fun e =>
      if e.1 = 0 then decide (0 < e.2)
      else if e.1 = 1 then decide (0 < e.2)
      else if e.1 = 2 then decide (e.2 < wireDataWordsB)
      else decide (e.1 = 3 ∧ 1 ≤ e.2 ∧ e.2 < 64)) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
/-- Check that all 12 cap words are stored uncompressed as aligned 64-bit data words. -/
theorem caps_width8B : (List.range 3).all (fun i => (List.range 4).all fun k =>
    let s := frontSlots.getD (capFrontWord i + k) (0, 0)
    s.2 == 64 && s.1 % 64 == 0) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
/-- Check that the first 103 words (824-byte header) are uncompressed at physical bytes `0..824`. -/
theorem hdr_keptB : (List.range 103).all (fun k =>
    let s := frontSlots.getD k (0, 0)
    s.2 == 64 && s.1 == 64 * k) = true := by
  decide +kernel

/-- Append `count` zero words (`8 * count` zero bytes) using `copySlice`. -/
def pushZerosFast : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => pushZerosFast n (zeroPad8.copySlice 0 out out.size 8 false)

theorem pushZerosFast_eq (p : ByteArray) (n : Nat) (out : ByteArray) :
    pushZerosFast n out = out ++ concatBytes ((List.replicate n (0, 0)).map (inflateWord p)) := by
  induction n generalizing out with
  | zero => simp [pushZerosFast, concatBytes]
  | succ n ih =>
    rw [pushZerosFast, ih, copySlice_append_end, Nat.zero_add]
    have hz : zeroPad8.extract 0 8 = zeroPad8 := ByteArray.extract_zero_size
    rw [hz, List.replicate_succ, List.map_cons]
    change (out ++ zeroPad8) ++ _ = out ++ (inflateWord p (0, 0) ++ _)
    rw [inflateWord_zero, ByteArray.append_assoc]
    rfl

/-- Reference specification loop inflating `frontSpec` sequentially. -/
def expandSpec (packed : ByteArray) : List (Nat × Nat) → Nat → Nat → ByteArray → ByteArray × Nat × Nat
  | [], dWord, nBit, front => (front, dWord, nBit)
  | (tag, arg) :: rest, dWord, nBit, front =>
    if tag = 0 then
      let front := packed.copySlice (8 * dWord) front front.size (8 * arg) false
      expandSpec packed rest (dWord + arg) nBit front
    else if tag = 1 then
      let front := pushZerosFast arg front
      expandSpec packed rest dWord nBit front
    else if tag = 2 then
      let front := packed.copySlice (8 * arg) front front.size 8 false
      expandSpec packed rest dWord nBit front
    else
      let v := extractBitsU64 packed (8 * wireDataBytesB + nBit) arg
      let front := pushU64LE front v
      expandSpec packed rest dWord (nBit + arg) front

/-- Fast array-indexed inflation of all `frontSpec` entries into a pre-allocated buffer. -/
def expandSpecArr (packed : ByteArray) (spec : Array (Nat × Nat))
    (idx dWord nBit : Nat) (front : ByteArray) : ByteArray × Nat × Nat :=
  if h : idx < spec.size then
    let entry := spec[idx]
    let tag := entry.1
    let arg := entry.2
    if tag = 0 then
      let front := packed.copySlice (8 * dWord) front front.size (8 * arg) false
      expandSpecArr packed spec (idx + 1) (dWord + arg) nBit front
    else if tag = 1 then
      let front := pushZerosFast arg front
      expandSpecArr packed spec (idx + 1) dWord nBit front
    else if tag = 2 then
      let front := packed.copySlice (8 * arg) front front.size 8 false
      expandSpecArr packed spec (idx + 1) dWord nBit front
    else
      let v := extractBitsU64 packed (8 * wireDataBytesB + nBit) arg
      let front := pushU64LE front v
      expandSpecArr packed spec (idx + 1) dWord (nBit + arg) front
  else
    (front, dWord, nBit)
termination_by spec.size - idx

theorem expandSpecArr_eq (packed : ByteArray) (spec : Array (Nat × Nat)) :
    ∀ (idx dWord nBit : Nat) (front : ByteArray),
      expandSpecArr packed spec idx dWord nBit front =
        expandSpec packed (spec.toList.drop idx) dWord nBit front := by
  intro idx
  induction hrem : spec.size - idx generalizing idx with
  | zero =>
    intro dWord nBit front
    have hge : spec.size ≤ idx := by omega
    rw [expandSpecArr, dite_eq_right (by omega), List.drop_of_length_le (by simpa using hge)]
    rfl
  | succ rem ih =>
    intro dWord nBit front
    have hlt : idx < spec.size := by omega
    have hltL : idx < spec.toList.length := by simpa using hlt
    rw [expandSpecArr, dite_eq_left hlt, List.drop_eq_getElem_cons hltL]
    have hget : spec.toList[idx]'hltL = spec[idx]'hlt := rfl
    rw [hget]
    cases hpair : spec[idx]'hlt with
    | mk tag arg =>
      dsimp only
      rw [expandSpec]
      by_cases h0 : tag = 0
      · rw [ite_eq_left h0, ite_eq_left h0]; exact ih (idx + 1) (by omega) _ _ _
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : tag = 1
        · rw [ite_eq_left h1, ite_eq_left h1]; exact ih (idx + 1) (by omega) _ _ _
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : tag = 2
          · rw [ite_eq_left h2, ite_eq_left h2]; exact ih (idx + 1) (by omega) _ _ _
          · rw [ite_eq_right h2, ite_eq_right h2]; exact ih (idx + 1) (by omega) _ _ _

/-- Expand the DIET-Wire physical front prefix of `packed` into the 18,720-byte logical front.
Rejects if `packed.size < shortFrontBytes` or if any of the `wirePadBitsB` trailing padding bits of the last byte is nonzero. -/
def expandFront (packed : ByteArray) : Option ByteArray :=
  if h : packed.size < shortFrontBytes then none
  else if (packed[shortFrontBytes - 1]'(by unfold shortFrontBytes at h ⊢; omega)).toNat >>> (8 - wirePadBitsB) ≠ 0 then none
  else
    let (front, dWord, nBit) := expandSpecArr packed frontSpec 0 0 0 (ByteArray.emptyWithCapacity logicalFrontB)
    if front.size = logicalFrontB ∧ dWord = wireDataWordsB ∧ nBit = wireNonceBitsB then some front else none

theorem expandFront_eq_spec (packed : ByteArray) :
    expandFront packed =
      if h : packed.size < shortFrontBytes then none
      else if (packed[shortFrontBytes - 1]'(by unfold shortFrontBytes at h ⊢; omega)).toNat >>> (8 - wirePadBitsB) ≠ 0 then none
      else
        let (front, dWord, nBit) := expandSpec packed frontSpec.toList 0 0 ByteArray.empty
        if front.size = logicalFrontB ∧ dWord = wireDataWordsB ∧ nBit = wireNonceBitsB then some front else none := by
  unfold expandFront
  have h : expandSpecArr packed frontSpec 0 0 0 (ByteArray.emptyWithCapacity logicalFrontB) =
      expandSpec packed frontSpec.toList 0 0 ByteArray.empty := by
    rw [expandSpecArr_eq, List.drop_zero]
    rfl
  rw [h]

private theorem dataRun_eq (p : ByteArray) (dWord count : Nat) (h : 8 * (dWord + count) ≤ p.size) :
    concatBytes (((List.range count).map fun i => (64 * (dWord + i), 64)).map (inflateWord p)) =
      p.extract (8 * dWord) (8 * dWord + 8 * count) := by
  induction count generalizing dWord with
  | zero =>
    simp [concatBytes]
  | succ count ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons]
    have hmap : ((List.range count).map (· + 1)).map (fun i => (64 * (dWord + i), 64)) =
        (List.range count).map (fun i => (64 * (dWord + 1 + i), 64)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1; omega
    rw [hmap]
    change inflateWord p (64 * (dWord + 0), 64) ++
      concatBytes (((List.range count).map (fun i => (64 * (dWord + 1 + i), 64))).map (inflateWord p)) = _
    rw [Nat.add_zero, ih (dWord + 1) (by omega), inflateWord_aligned64 p dWord (by omega)]
    rw [show 8 * (dWord + 1) = 8 * dWord + 8 by omega, ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1; omega

private theorem specDataCount_mono (xs : List (Nat × Nat)) (p : ByteArray) (dWord nBit : Nat) (pref : ByteArray) :
    dWord ≤ (expandSpec p xs dWord nBit pref).2.1 := by
  induction xs generalizing dWord nBit pref with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    rcases e with ⟨tag, arg⟩
    unfold expandSpec
    by_cases h0 : tag = 0
    · simp only [ite_eq_left h0]; exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _ _)
    · simp only [ite_eq_right h0]
      by_cases h1 : tag = 1
      · simp only [ite_eq_left h1]; exact ih _ _ _
      · simp only [ite_eq_right h1]
        by_cases h2 : tag = 2
        · simp only [ite_eq_left h2]; exact ih _ _ _
        · simp only [ite_eq_right h2]; exact ih _ _ _

private theorem expandSpec_eq (p : ByteArray) (xs : List (Nat × Nat)) (dWord nBit : Nat) (pref : ByteArray)
    (hp : shortFrontBytes ≤ p.size)
    (hvalid : ∀ e ∈ xs,
      if e.1 = 0 then 0 < e.2
      else if e.1 = 1 then 0 < e.2
      else if e.1 = 2 then e.2 < wireDataWordsB
      else e.1 = 3 ∧ 1 ≤ e.2 ∧ e.2 < 64)
    (hfin : (expandSpec p xs dWord nBit pref).2.1 ≤ wireDataWordsB) :
    (expandSpec p xs dWord nBit pref).1 =
      pref ++ concatBytes ((specSlots xs dWord nBit).map (inflateWord p)) := by
  induction xs generalizing dWord nBit pref with
  | nil => simp [expandSpec, specSlots, concatBytes]
  | cons e rest ih =>
    rcases e with ⟨tag, arg⟩
    have he := hvalid (tag, arg) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest,
        if x.1 = 0 then 0 < x.2
        else if x.1 = 1 then 0 < x.2
        else if x.1 = 2 then x.2 < wireDataWordsB
        else x.1 = 3 ∧ 1 ≤ x.2 ∧ x.2 < 64 :=
      fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    rw [expandSpec] at hfin ⊢
    rw [specSlots]
    by_cases h0 : tag = 0
    · simp only [ite_eq_left h0] at hfin ⊢
      have hdw : dWord + arg ≤ wireDataWordsB :=
        Nat.le_trans (specDataCount_mono rest p (dWord + arg) nBit _) hfin
      have hfit : 8 * (dWord + arg) ≤ p.size := by
        unfold wireDataWordsB shortFrontBytes at *; omega
      rw [ih (dWord + arg) nBit _ hrest hfin, List.map_append, concatBytes_append,
        copySlice_append_end, dataRun_eq p dWord arg hfit, ByteArray.append_assoc]
    · simp only [ite_eq_right h0] at hfin ⊢
      by_cases h1 : tag = 1
      · simp only [ite_eq_left h1] at hfin ⊢
        rw [ih dWord nBit _ hrest hfin, List.map_append, concatBytes_append,
          pushZerosFast_eq p arg pref, ByteArray.append_assoc]
      · simp only [ite_eq_right h1] at hfin ⊢
        by_cases h2 : tag = 2
        · simp only [ite_eq_left h2] at hfin ⊢
          simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at he
          have hfit : 8 * arg + 8 ≤ p.size := by
            unfold wireDataWordsB shortFrontBytes at *; omega
          rw [ih dWord nBit _ hrest hfin, List.map_cons, copySlice_append_end]
          change (pref ++ p.extract (8 * arg) (8 * arg + 8)) ++ _ =
            pref ++ (inflateWord p (64 * arg, 64) ++ _)
          rw [inflateWord_aligned64 p arg hfit, ByteArray.append_assoc]
          rfl
        · simp only [ite_eq_right h2] at hfin ⊢
          simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] at he
          rw [ih dWord (nBit + arg) _ hrest hfin, List.map_cons, pushU64LE_eq,
            extractBitsU64_toNat p (8 * wireDataBytesB + nBit) arg he.2.2]
          change (pref ++ inflateWord p (8 * wireDataBytesB + nBit, arg)) ++ _ =
            pref ++ (inflateWord p (8 * wireDataBytesB + nBit, arg) ++ _)
          rw [ByteArray.append_assoc]
          rfl

theorem expandedFront_words {packed front : ByteArray} (h : expandFront packed = some front) :
    front = concatBytes (frontSlots.map (inflateWord packed)) := by
  rw [expandFront_eq_spec] at h
  split at h
  · cases h
  · rename_i hge
    split at h
    · cases h
    · generalize hres : expandSpec packed frontSpec.toList 0 0 ByteArray.empty = res at h
      rcases res with ⟨f, dWord, nBit⟩
      dsimp only at h
      split at h
      · rename_i hok
        cases h
        have hvalid : ∀ e ∈ frontSpec.toList,
            if e.1 = 0 then 0 < e.2
            else if e.1 = 1 then 0 < e.2
            else if e.1 = 2 then e.2 < wireDataWordsB
            else e.1 = 3 ∧ 1 ≤ e.2 ∧ e.2 < 64 := by
          intro e he
          have hb := List.all_eq_true.mp frontSpec_valid e he
          by_cases h0 : e.1 = 0
          · simp only [ite_eq_left h0] at hb ⊢; exact of_decide_eq_true hb
          · simp only [ite_eq_right h0] at hb ⊢
            by_cases h1 : e.1 = 1
            · simp only [ite_eq_left h1] at hb ⊢; exact of_decide_eq_true hb
            · simp only [ite_eq_right h1] at hb ⊢
              by_cases h2 : e.1 = 2
              · simp only [ite_eq_left h2] at hb ⊢; exact of_decide_eq_true hb
              · simp only [ite_eq_right h2] at hb ⊢; exact of_decide_eq_true hb
        have h1 : front = (expandSpec packed frontSpec.toList 0 0 ByteArray.empty).1 := by
          rw [hres]
        have hfin : (expandSpec packed frontSpec.toList 0 0 ByteArray.empty).2.1 ≤ wireDataWordsB := by
          rw [hres]; dsimp only; omega
        rw [h1, expandSpec_eq packed frontSpec.toList 0 0 ByteArray.empty (Nat.not_lt.mp hge) hvalid hfin,
          ByteArray.empty_append]
        rfl
      · cases h

theorem expandFront_size {packed front : ByteArray} (h : expandFront packed = some front) :
    front.size = logicalFrontB ∧ shortFrontBytes ≤ packed.size := by
  rw [expandFront_eq_spec] at h
  split at h
  · cases h
  · rename_i hge
    split at h
    · cases h
    · generalize hres : expandSpec packed frontSpec.toList 0 0 ByteArray.empty = res at h
      rcases res with ⟨f, dWord, nBit⟩
      dsimp only at h
      split at h
      · rename_i hok
        cases h
        exact ⟨hok.1, Nat.not_lt.mp hge⟩
      · cases h

theorem extractInflated (p : ByteArray) (slots : List (Nat × Nat)) {j : Nat} (hj : j < slots.length) :
    (concatBytes (slots.map (inflateWord p))).extract (8 * j) (8 * j + 8) = inflateWord p slots[j] := by
  induction slots generalizing j with
  | nil => simp at hj
  | cons head tail ih =>
    have headSize : (inflateWord p head).size = 8 := inflateWord_size p head
    change (inflateWord p head ++ concatBytes (tail.map (inflateWord p))).extract (8 * j) (8 * j + 8) = _
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [← headSize, ByteArray.extract_append]
      simp
    | succ j =>
      rw [show 8 * (j + 1) = (inflateWord p head).size + 8 * j by omega,
        show (inflateWord p head).size + 8 * j + 8 =
          (inflateWord p head).size + (8 * j + 8) by omega, ByteArray.extract_append_size_add]
      exact ih (by simpa using hj)

attribute [local irreducible] frontSlots expandFront

theorem expanded_read {p front : ByteArray} (h : expandFront p = some front) {j : Nat} (hj : j < denseWordsB) :
    ∃ f, frontSlots[j]? = some f ∧ front.extract (8 * j) (8 * j + 8) = inflateWord p f := by
  have ix : j < frontSlots.length := by rwa [frontSlots_length]
  let slot := frontSlots[j]
  have record : frontSlots[j]? = some slot := List.getElem?_eq_getElem ix
  have e := extractInflated p frontSlots ix
  rw [← expandedFront_words h] at e
  exact ⟨slot, record, e⟩

theorem hdrSlotB {k : Nat} (hk : k < 103) :
    frontSlots[k]? = some (64 * k, 64) := by
  have hit := List.all_eq_true.mp hdr_keptB k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  have bound : k < frontSlots.length := by rw [frontSlots_length]; unfold denseWordsB; omega
  have hgetD : frontSlots.getD k (0, 0) = frontSlots[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some]
  rw [List.getElem?_eq_getElem bound]
  apply congrArg some
  apply Prod.ext
  · rw [← hgetD]; exact hit.2
  · rw [← hgetD]; exact hit.1

/-- The first 824 bytes (header) of the expanded front are identical to the physical proof's first 824 bytes. -/
theorem expandedFront_hdr824 {p front : ByteArray} (h : expandFront p = some front) :
    front.extract 0 824 = p.extract 0 824 := by
  have ⟨hfSz, hpGe⟩ := expandFront_size h
  have hfSz' : front.data.size = 18720 := hfSz
  have hpGe' : 16832 ≤ p.data.size := hpGe
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.data_extract, Array.size_extract, hfSz']
    omega
  · intro idx h1 h2
    have hidx : idx < 824 := by
      simp only [ByteArray.data_extract, Array.size_extract, hfSz'] at h1
      omega
    let w := idx / 8
    let b := idx % 8
    have hw : w < 103 := by omega
    have hb : b < 8 := Nat.mod_lt idx (by decide)
    obtain ⟨f, hslot, hword⟩ := expanded_read h (j := w) (by unfold denseWordsB; omega)
    have hfEq : f = (64 * w, 64) := Option.some.inj (hslot.symm.trans (hdrSlotB hw))
    subst hfEq
    rw [inflateWord_aligned64 p w (by change 8 * w + 8 ≤ p.data.size; omega)] at hword
    have hget := congrArg (fun ba : ByteArray => ba.data[b]?) hword
    have hbF : b < (front.data.extract (8 * w) (8 * w + 8)).size := by
      rw [Array.size_extract, hfSz', Nat.min_eq_left (by omega : 8 * w + 8 ≤ 18720)]
      omega
    have hbP : b < (p.data.extract (8 * w) (8 * w + 8)).size := by
      rw [Array.size_extract, Nat.min_eq_left (by omega : 8 * w + 8 ≤ p.data.size)]
      omega
    have hidxEq : 8 * w + b = idx := by omega
    rw [ByteArray.data_extract, Array.getElem?_eq_getElem hbF, Array.getElem_extract,
        ByteArray.data_extract, Array.getElem?_eq_getElem hbP, Array.getElem_extract] at hget
    have hbyte : front.data[idx]'(by omega) = p.data[idx]'(by omega) := by
      have h' := Option.some.inj hget
      simpa only [hidxEq] using h'
    simp only [ByteArray.data_extract, Array.getElem_extract, Nat.zero_add]
    exact hbyte

end Lvm6.CompactB
