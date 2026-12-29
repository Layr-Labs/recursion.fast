/-
  Project Hoist — Clean-Sheet Unified Codec (Module #3, Lean 4.36.0)
  Unites:
    1. `inplace30` header reuse (`[0..24)` and `[1064..1072)` disjoint from payload `>= 1072`)
    2. 6-bit `MCHG` word-3 byte trimming (`z ∈ 32..63`, `24 + z/8 ∈ 28..31`, idempotent)
    3. Reversible final-proof tail-pack selector (top 2 bits of byte 3767)
    4. Prefix-free Merkle `PathTag` serialization & exact decode
  Zero sorry, zero warnings, strictly standard axioms only.
-/
import CleanSheetCore
import CleanSheetSoundness

namespace CleanSheetCodec

open CleanSheetCore

/-- Single-byte projection for 6-bit `MCHG` word-3 truncation (`z ∈ 9..63`). -/
def trimByte (z : Nat) (b : UInt8) (i : Nat) : UInt8 :=
  if i < 24 then b
  else if i < 24 + z / 8 then 0
  else if i = 24 + z / 8 then ((b.toNat / 2 ^ (z % 8)) * 2 ^ (z % 8)).toUInt8
  else b

theorem trimByte_word3_bounds (z : Nat) (hz1 : 32 ≤ z) (hz2 : z ≤ 63) :
    28 ≤ 24 + z / 8 ∧ 24 + z / 8 ≤ 31 := by omega

theorem trimByte_idem (z : Nat) (b : UInt8) (i : Nat) :
    trimByte z (trimByte z b i) i = trimByte z b i := by
  unfold trimByte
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

/-- Disjointness of `inplace30` slots (`[0..24)` & `[1064..1072)`) from payload `>= 1072`. -/
theorem inplace30_slots_disjoint (off : Nat) (hoff : 1072 ≤ off) :
    24 ≤ off ∧ 1072 ≤ off := by omega

/-- Top-2-bit mode selector encoded in padding byte `3767` (4 disjoint modes: `0..3`). -/
def packMode (b : UInt8) : Nat := b.toNat / 64

def packPayload (b : UInt8) : Nat := b.toNat % 64

theorem pack_mode_byte_roundtrip (b : UInt8) :
    packMode b * 64 + packPayload b = b.toNat ∧ packMode b < 4 ∧ packPayload b < 64 := by
  unfold packMode packPayload
  have hb := b.toNat_lt
  omega

/-- Combined frame codec packet: `(pathTags, dropBits6, byte3767)`. -/
structure FramePacket where
  tags : List PathTag
  dropZ : Nat
  modeByte : UInt8
  deriving DecidableEq, Repr

def encodeHeader (p : FramePacket) : List Bool × Nat × Nat :=
  (encTags p.tags, tag6Bit p.dropZ, packMode p.modeByte)

theorem encodeHeader_sound (p : FramePacket) (hz1 : 32 ≤ p.dropZ) (hz2 : p.dropZ ≤ 63) :
    decTags p.tags.length (encodeHeader p).1 = (p.tags, []) ∧
    ((encodeHeader p).2.1 / 64) % 4 = 1 ∧
    mchgDropBits6 (mchgBwOfDrop6 ((encodeHeader p).2.1 % 64)) = p.dropZ ∧
    (encodeHeader p).2.2 < 4 := by
  refine ⟨prefix_merkle_roundtrip p.tags, ?_, ?_, ?_⟩
  · dsimp only [encodeHeader, tag6Bit]; omega
  · unfold encodeHeader tag6Bit
    have hmod : (64 + p.dropZ) % 64 = p.dropZ := by omega
    rw [hmod]
    have hq := List.all_eq_true.mp tag6Bit_roundtrip_and_disjoint (p.dropZ - 32)
      (List.mem_range.mpr (by omega))
    have hdz : 32 + (p.dropZ - 32) = p.dropZ := by omega
    simp only [hdz, Bool.and_eq_true, beq_iff_eq] at hq
    exact hq.1.2
  · exact (pack_mode_byte_roundtrip p.modeByte).2.1

#print axioms trimByte_word3_bounds
#print axioms trimByte_idem
#print axioms inplace30_slots_disjoint
#print axioms pack_mode_byte_roundtrip
#print axioms encodeHeader_sound

end CleanSheetCodec
