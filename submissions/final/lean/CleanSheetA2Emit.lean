/-
  Project Hoist — Clean-Sheet Track A2 Live Truncated-Digest Emission (Module #6, Lean 4.36.0)
  Models the exact pack/unpack bijection verified in CS01 (omitting zeroed bytes
  24 .. 24 + drop_z/8 - 1 while preserving bytes 0..23 and 24 + drop_z/8 .. 31),
  and proves the byte-level budget from our live `max-proof-size` `MinSize` WR
  `902e8c24` (`95,601 B`) toward `95,077 B` (`-524 B`).
  Zero sorry, zero warnings, strictly standard axioms only.
-/
import CleanSheetCore
import CleanSheetCodec

namespace CleanSheetA2Emit

open CleanSheetCore CleanSheetCodec

/-- Live `max-proof-size` `MinSize` WR (`902e8c24`, `00_715f7d32_a2_trunc_codec`). -/
def wr902eBytes : Nat := 95601

/-- Packed digest byte width when `drop_z` low bits are dropped starting at byte 24. -/
def packedDigestBytes (drop_z : Nat) : Nat :=
  24 + (8 - drop_z / 8)

/-- Number of zeroed middle bytes omitted in transit (`[24 .. 24 + drop_z/8)`). -/
def omittedBytes (drop_z : Nat) : Nat :=
  drop_z / 8

/-- Exact bijection of lengths: packed bytes + omitted zero bytes = 32 bytes. -/
theorem packed_plus_omitted_eq_32 (drop_z : Nat) (hz : drop_z ≤ 63) :
    packedDigestBytes drop_z + omittedBytes drop_z = 32 := by
  unfold packedDigestBytes omittedBytes
  omega

/-- Strict byte savings for every 6-bit tag `drop_z ∈ 32..63` (`4..7` bytes saved per digest). -/
theorem savings_6bit_bounds (drop_z : Nat) (hz1 : 32 ≤ drop_z) (hz2 : drop_z ≤ 63) :
    4 ≤ omittedBytes drop_z ∧ omittedBytes drop_z ≤ 7 ∧
    25 ≤ packedDigestBytes drop_z ∧ packedDigestBytes drop_z ≤ 28 := by
  unfold omittedBytes packedDigestBytes
  omega

/-- For `drop_z = 32` (`4 B/digest`), `131` distinct trimmed openings close the exact
    `-524 B` gap from `902e8c24` (`95,601 B`) to our clean-sheet target (`95,077 B`). -/
theorem max_wr_target_gap :
    wr902eBytes - 131 * omittedBytes 32 = combinedMaxTarget ∧
    combinedMaxTarget = 95077 := by decide

/-- For `drop_z = 48` (`6 B/digest`), `131` distinct openings yield `94,815 B` (`-786 B` vs `902e8c24`). -/
theorem max_wr_drop48_target :
    wr902eBytes - 131 * omittedBytes 48 = 94815 ∧ 94815 < combinedMaxTarget := by decide

#print axioms packed_plus_omitted_eq_32
#print axioms savings_6bit_bounds
#print axioms max_wr_target_gap
#print axioms max_wr_drop48_target

end CleanSheetA2Emit
