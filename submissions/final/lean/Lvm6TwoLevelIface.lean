-- Frozen Day-0 Interface Contract (`Lvm6TwoLevelIface`) between Workstream A (shared 2L WHIR backend)
-- and Workstream B (`1-SP` circuit), calibrated to real-silicon `32 B` `rf-oracle` salt physics:
--   * `3` Keccak perms/leaf: `<= 370 B` (`368 B` = `46 u64` = `92 u32`, odd tag `373 B`),
--   * `4` Keccak perms/leaf: `<= 506 B` (`496 B` = `31 E2` via `L1Recover`, odd tag `501 B`),
--   * `5` Keccak perms/leaf: `<= 642 B` (`640 B` = `80 u64` = `160 u32`, odd tag `645 B`).
-- Supports BOTH `1SP-M19-[7,4]` (`ht = [26, 25]`, `368 B` L0 + `240/256 B` L1, `402.7M` perms)
-- AND `1SP-M21-[8,5]` (`ht = [26, 25]` `570.4M` perms / `ht = [26, 24]` `486.6M` perms, `640 B` L0 + `496 B` L1 `L1Recover`),
-- under BOTH `logCap = 2^96` (`PTop28`, `εIB = 2046·2^-139`) and `logCap = 2^120` (`PTop31`, `εIB = 1983·2^-139`).
import BipartiteMerkle
import Subfield32Weights
import LvmFieldE2Fast

set_option autoImplicit false

namespace Lvm6.TwoLevel

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile Lvm.Bip Lvm6.Subfield32.Deployed
open scoped NNReal ENNReal

/-! ## 1. Security profile (`logCap ∈ {2^96, 2^120}`) -/

/-- Frozen security profile parameterized over `logCapBits ∈ {96, 120}`. -/
structure LogCapProfile where
  /-- Exponent `b` in `logCap = 2^b` (`96` today, `120` under PR #417). -/
  logCapBits   : Nat
  /-- Top-band MCHG byte width (`28` for `PTop28` at `2^96`, `31` for `PTop31` at `2^120`, or `32`). -/
  topBytes     : Nat
  /-- Inner Steps `1..15` Merkle digest width in bytes (`28` legacy at `2^96`, `32` full 256-bit at `2^120`). -/
  innerBytes   : Nat
  /-- Per-query `FullMerkleLog` `refOffsets` target cap (`K_ref = 7` covers P17, Leaf, P17B, and 1-SP). -/
  kRefFull     : Nat
  /-- Units of `2^-139` charged to `fullBadCount / 2^256` (`1` at `2^96`, `64` at `2^120`). -/
  fullBadUnits : Nat
  /-- Interactive escape numerator `epsIBNum` in `εIB = epsIBNum · 2^-139` (`2046` at `2^96`, `1983` at `2^120`). -/
  epsIBNum     : Nat

namespace LogCapProfile

/-- Current `Contract/Security.lean` profile (`logCap = 2^96`, `PTop28`, `εIB = 2046·2^-139`). -/
def p96 : LogCapProfile where
  logCapBits   := 96
  topBytes     := 28
  innerBytes   := 28
  kRefFull     := 7
  fullBadUnits := 1
  epsIBNum     := 2046

/-- PR #417 profile (`logCap = 2^120`, `PTop31`, full `32 B` inner digests, `εIB = 1983·2^-139`). -/
def p120 : LogCapProfile where
  logCapBits   := 120
  topBytes     := 31
  innerBytes   := 32
  kRefFull     := 7
  fullBadUnits := 64
  epsIBNum     := 1983

/-- Interactive error ceiling `εIB = epsIBNum · 2^-139` in `ℝ≥0`. -/
noncomputable def εIB (p : LogCapProfile) : ℝ≥0 := (p.epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139

/-- Interactive error ceiling `εIB` lifted to `ℝ≥0∞`. -/
noncomputable def εIB_enn (p : LogCapProfile) : ℝ≥0∞ := (p.epsIBNum : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139

theorem εIB_coe (p : LogCapProfile) : ((p.εIB : ℝ≥0) : ℝ≥0∞) = p.εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.inv_pow]

/-- Exact total error-ledger check: `epsIBNum + fullBadUnits + 1 (BadOff) ≤ 2048 = 2^-128 / 2^-139`
and `kRefFull ≤ 256 = 2^8` (per-query `FullMerkleLog` target cap at `logCap = 2^120`). -/
def ledgerOK (p : LogCapProfile) : Bool :=
  decide (p.logCapBits = 96 ∨ p.logCapBits = 120) &&
  decide (p.epsIBNum + p.fullBadUnits + 1 ≤ 2048) &&
  decide (p.kRefFull ≤ 256)

theorem p96_ledger_ok : p96.ledgerOK = true := by decide
theorem p120_ledger_ok : p120.ledgerOK = true := by decide

theorem εIB_lt_one_of_ledger {p : LogCapProfile} (h : p.ledgerOK = true) : p.εIB_enn < 1 := by
  unfold ledgerOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← p.εIB_coe, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  unfold εIB
  have heNat : p.epsIBNum ≤ 2 ^ 11 := by omega
  have he : (p.epsIBNum : ℝ≥0) ≤ (2 : ℝ≥0) ^ 11 := by
    have hcast : ((p.epsIBNum : ℕ) : ℝ≥0) ≤ (((2 ^ 11 : ℕ) : ℝ≥0)) := Nat.cast_le.mpr heNat
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact hcast
  have h2ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have h1 : (2 : ℝ≥0)⁻¹ < 1 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  have h127 : (2 : ℝ≥0)⁻¹ ^ 127 ≤ 1 := pow_le_one₀ zero_le h1.le
  have hsplit : (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 11 * ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127) := by
    rw [← pow_succ', ← pow_add]
  calc (p.epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139
      ≤ (2 : ℝ≥0) ^ 11 * (2 : ℝ≥0)⁻¹ ^ 139 := mul_le_mul_of_nonneg_right he zero_le
    _ = ((2 : ℝ≥0) ^ 11 * (2 : ℝ≥0)⁻¹ ^ 11) * ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127) := by
          rw [hsplit, mul_assoc]
    _ = (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127 := by
          rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow, one_mul]
    _ ≤ (2 : ℝ≥0)⁻¹ * 1 := mul_le_mul_of_nonneg_left h127 zero_le
    _ = (2 : ℝ≥0)⁻¹ := mul_one _
    _ < 1 := h1

/-- `PHI-DISJ-E1` exponent multiplier `2 * logCapBits + 1` (`193` at `2^96`, `241` at `2^120`). -/
def expMul (p : LogCapProfile) : Nat := 2 * p.logCapBits + 1

/-- `PHI-DISJ-E1` drift shift `139 - logCapBits` (`43` at `2^96`, `19` at `2^120`). -/
def driftShift (p : LogCapProfile) : Nat := 139 - p.logCapBits

/-- Top-band base drift units `1024 + fullBadUnits` (`1025` at `2^96`, `1088` at `2^120`). -/
def topStepUnits (p : LogCapProfile) : Nat := 1024 + p.fullBadUnits

/-- Profile-specific compact MCHG width code `0..5` (`32/28/26/25/24/23` at `96`; `32/31/30/29` at `120`). -/
def widthCode (p : LogCapProfile) (bw : Nat) : Nat :=
  if p.logCapBits = 96 then
    match bw with | 32 => 0 | 28 => 1 | 26 => 2 | 25 => 3 | 24 => 4 | 23 => 5 | _ => 0
  else
    match bw with | 32 => 0 | 31 => 1 | 30 => 2 | 29 => 3 | _ => 0

/-- Profile-specific MCHG width validity predicate (`{32, 31, 30, 29}` ONLY at `2^120`). -/
def widthValidB (p : LogCapProfile) (bw : Nat) : Bool :=
  if p.logCapBits = 96 then
    bw == 32 || bw == 28 || bw == 26 || bw == 25 || bw == 24 || bw == 23
  else
    bw == 32 || bw == 31 || bw == 30 || bw == 29

end LogCapProfile

/-! ## 2. Real-silicon `32 B`-salt Keccak leaf-width physics -/

/-- Exact Keccak-f[1600] permutation count for an `rf-oracle` MCHG leaf query:
`32 B` salt + `payloadBytes` + `5 B` `hdr5` + `≥ 1 B` Keccak-256 domain/pad, rate `136 B`.
Max payload for `k` perms is `136 * k - 38` (`3p: ≤ 370 B`, `4p: ≤ 506 B`, `5p: ≤ 642 B`). -/
def keccakPermsSalted (payloadBytes : Nat) : Nat :=
  (32 + payloadBytes + 5 + 1 + 135) / 136

/-- Exact `32 B`-salt permutation counts and cliffs (verified by kernel `decide`). -/
theorem salted_perm_cliffs :
    keccakPermsSalted 240 = 3 ∧ keccakPermsSalted 256 = 3 ∧
    keccakPermsSalted 368 = 3 ∧ keccakPermsSalted 370 = 3 ∧ keccakPermsSalted 384 = 4 ∧
    keccakPermsSalted 496 = 4 ∧ keccakPermsSalted 504 = 4 ∧ keccakPermsSalted 506 = 4 ∧
    keccakPermsSalted 512 = 5 ∧ keccakPermsSalted 640 = 5 ∧ keccakPermsSalted 642 = 5 := by
  decide

/-- Leaf payload and recovery profile for a 2-level WHIR Merkle commitment (`tree < 2`). -/
structure LeafWidthProfile where
  /-- L0 leaf wire/hash payload bytes (`368 B` = `46 u64` = `92 u32` `3p`, or `640 B` = `80 u64` = `160 u32` `5p`). -/
  l0PayloadBytes : Nat
  /-- L1 leaf wire/hash payload bytes (`240 B` = `15 E2` / `256 B` = `16 E2`, or `496 B` = `31 E2` `4p`). -/
  l1PayloadBytes : Nat
  /-- Full recovered L1 row width in `E2` elements (`16` for `fold = 4`, `32` for `fold = 5`). -/
  l1FullE2       : Nat
  /-- Omitted L1 tail bytes recovered algebraically via `L1Recover` (`16` when recovering last lane, `0` if full). -/
  l1OmitBytes    : Nat

namespace LeafWidthProfile

def l0QueryTag (lp : LeafWidthProfile) : Nat := lp.l0PayloadBytes + 5
def l1QueryTag (lp : LeafWidthProfile) : Nat := lp.l1PayloadBytes + 5
def l0Perms (lp : LeafWidthProfile) : Nat := keccakPermsSalted lp.l0PayloadBytes
def l1Perms (lp : LeafWidthProfile) : Nat := keccakPermsSalted lp.l1PayloadBytes

/-- Leaf payload bytes indexed by `tree ∈ {0, 1}`. -/
def leafBytesAt (lp : LeafWidthProfile) : Nat → Nat
  | 0 => lp.l0PayloadBytes
  | _ => lp.l1PayloadBytes

/-- Total Merkle Keccak permutations across both trees `(h0, h1)` (`(perms + 1) * 2^h`, since every
`69 B` internal node `+ 32 B` salt `+ 1 B` pad = `102 B ≤ 136 B` costs `1` perm). -/
def merklePerms2L (lp : LeafWidthProfile) (h0 h1 : Nat) : Nat :=
  2 ^ h0 * (lp.l0Perms + 1) + 2 ^ h1 * (lp.l1Perms + 1)

/-- `1SP-M19-[7,4]` L0 `368 B` (`46 u64` = `92 u32`, `3p`, tag `373 B`) + L1 `240 B` (`15 E2` `L1Recover`, tag `245 B`). -/
def m19_368_240 : LeafWidthProfile where
  l0PayloadBytes := 368
  l1PayloadBytes := 240
  l1FullE2       := 16
  l1OmitBytes    := 16

/-- `1SP-M19-[7,4]` L0 `368 B` (`3p`, tag `373 B`) + L1 full `256 B` (`16 E2`, tag `261 B`). -/
def m19_368_256 : LeafWidthProfile where
  l0PayloadBytes := 368
  l1PayloadBytes := 256
  l1FullE2       := 16
  l1OmitBytes    := 0

/-- `1SP-M20-[7,4]` `Mask126`: L0 `504 B` (`63 u64` = `126 u32`, `4p`, tag `509 B`)
+ L1 `240 B` (`15 E2` `L1Recover`, `3p`, tag `245 B`). -/
def m20_504_240 : LeafWidthProfile where
  l0PayloadBytes := 504
  l1PayloadBytes := 240
  l1FullE2       := 16
  l1OmitBytes    := 16

/-- `1SP-M20-[7,4]` `Mask126`: L0 `504 B` (`63 u64` = `126 u32`, `4p`, tag `509 B`)
+ L1 full `256 B` (`16 E2`, `3p`, tag `261 B`). -/
def m20_504_256 : LeafWidthProfile where
  l0PayloadBytes := 504
  l1PayloadBytes := 256
  l1FullE2       := 16
  l1OmitBytes    := 0

/-- `1SP-M20-[7,5]` `Mask92`: L0 `368 B` (`46 u64` = `92 u32`, `3p`, tag `373 B`)
+ L1 `496 B` (`31 E2` `L1Recover`, `4p`, tag `501 B`, `residualLog = 8`). -/
def m20_368_496 : LeafWidthProfile where
  l0PayloadBytes := 368
  l1PayloadBytes := 496
  l1FullE2       := 32
  l1OmitBytes    := 16

/-- `1SP-M20-[7,5]` `Mask126`: L0 `504 B` (`63 u64` = `126 u32`, `4p`, tag `509 B`)
+ L1 `496 B` (`31 E2` `L1Recover`, `4p`, tag `501 B`, `residualLog = 8`). -/
def m20_504_496 : LeafWidthProfile where
  l0PayloadBytes := 504
  l1PayloadBytes := 496
  l1FullE2       := 32
  l1OmitBytes    := 16

/-- `1SP-M21-[8,5]` zero-leaf-rewrite: L0 `640 B` (`80 u64` = `160 u32` `Mask160`, `5p`, tag `645 B`)
+ L1 `496 B` (`31 E2` `L1Recover`, `4p`, tag `501 B`). -/
def m21_640_496 : LeafWidthProfile where
  l0PayloadBytes := 640
  l1PayloadBytes := 496
  l1FullE2       := 32
  l1OmitBytes    := 16

/-- Exact odd wire tags & `qTagLen = 1` compatibility across all real-EPYC 2L profiles. -/
theorem tags_mchg_valid :
    m19_368_240.l0QueryTag = 373 ∧ m19_368_240.l1QueryTag = 245 ∧
    m19_368_256.l0QueryTag = 373 ∧ m19_368_256.l1QueryTag = 261 ∧
    m20_504_240.l0QueryTag = 509 ∧ m20_504_240.l1QueryTag = 245 ∧
    m20_504_256.l0QueryTag = 509 ∧ m20_504_256.l1QueryTag = 261 ∧
    m20_368_496.l0QueryTag = 373 ∧ m20_368_496.l1QueryTag = 501 ∧
    m20_504_496.l0QueryTag = 509 ∧ m20_504_496.l1QueryTag = 501 ∧
    m21_640_496.l0QueryTag = 645 ∧ m21_640_496.l1QueryTag = 501 ∧
    qTagLen m19_368_240.l0QueryTag = 1 ∧ qTagLen m19_368_240.l1QueryTag = 1 ∧
    qTagLen m19_368_256.l1QueryTag = 1 ∧
    qTagLen m20_504_240.l0QueryTag = 1 ∧ qTagLen m20_504_240.l1QueryTag = 1 ∧
    qTagLen m20_504_256.l1QueryTag = 1 ∧
    qTagLen m20_368_496.l0QueryTag = 1 ∧ qTagLen m20_368_496.l1QueryTag = 1 ∧
    qTagLen m20_504_496.l0QueryTag = 1 ∧ qTagLen m20_504_496.l1QueryTag = 1 ∧
    qTagLen m21_640_496.l0QueryTag = 1 ∧ qTagLen m21_640_496.l1QueryTag = 1 := by
  decide

/-- Exact `32 B`-salt Merkle permutation totals on real 16c EPYC (`ht = [27, 26]` excluded as DOA):
  * `M20-[7,5] Mask92` `ht = [26, 24]`: `352,321,536` (`352.3M` perms, `PT-15` KING `0/100k`!),
  * `M20-[7,5] Mask92` `ht = [26, 25]`: `436,207,616` (`436.2M` perms, `PT-15` `0/100k`!),
  * `M20-[7,5] Mask126` `ht = [26, 24]`: `419,430,400` (`419.4M` perms, `1M`-cap `PT-15` KING `0/100k`!),
  * `M20-[7,5] Mask126` `ht = [25, 24]`: `251,658,240` (`251.7M` perms, ultra-safe `PT-15` fallback!),
  * `Mask92` `ht = [26, 25]`: `402,653,184`, `ht = [26, 26]`: `536,870,912`,
  * `Mask126` `ht = [26, 25]`: `469,762,048`, `ht = [26, 26]`: `603,979,776`,
  * `Mask160` `ht = [26, 25]`: `570,425,344`, `ht = [26, 24]`: `486,539,264`. -/
theorem merkle_perms_exact :
    m19_368_240.merklePerms2L 26 25 = 402653184 ∧
    m19_368_256.merklePerms2L 26 25 = 402653184 ∧
    m19_368_240.merklePerms2L 26 26 = 536870912 ∧
    m20_368_496.merklePerms2L 26 24 = 352321536 ∧
    m20_368_496.merklePerms2L 26 25 = 436207616 ∧
    m20_504_496.merklePerms2L 26 24 = 419430400 ∧
    m20_504_496.merklePerms2L 25 24 = 251658240 ∧
    m20_504_240.merklePerms2L 26 25 = 469762048 ∧
    m20_504_256.merklePerms2L 26 25 = 469762048 ∧
    m20_504_240.merklePerms2L 26 26 = 603979776 ∧
    m21_640_496.merklePerms2L 26 25 = 570425344 ∧
    m21_640_496.merklePerms2L 26 24 = 486539264 := by
  decide

theorem isMchgLeaf_m19_240 : isMchgLeafLen m19_368_240.l0QueryTag ∧ isMchgLeafLen m19_368_240.l1QueryTag := by
  unfold isMchgLeafLen m19_368_240 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m19_256 : isMchgLeafLen m19_368_256.l0QueryTag ∧ isMchgLeafLen m19_368_256.l1QueryTag := by
  unfold isMchgLeafLen m19_368_256 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_240 : isMchgLeafLen m20_504_240.l0QueryTag ∧ isMchgLeafLen m20_504_240.l1QueryTag := by
  unfold isMchgLeafLen m20_504_240 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_256 : isMchgLeafLen m20_504_256.l0QueryTag ∧ isMchgLeafLen m20_504_256.l1QueryTag := by
  unfold isMchgLeafLen m20_504_256 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_368_496 : isMchgLeafLen m20_368_496.l0QueryTag ∧ isMchgLeafLen m20_368_496.l1QueryTag := by
  unfold isMchgLeafLen m20_368_496 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_504_496 : isMchgLeafLen m20_504_496.l0QueryTag ∧ isMchgLeafLen m20_504_496.l1QueryTag := by
  unfold isMchgLeafLen m20_504_496 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m21_496 : isMchgLeafLen m21_640_496.l0QueryTag ∧ isMchgLeafLen m21_640_496.l1QueryTag := by
  unfold isMchgLeafLen m21_640_496 l0QueryTag l1QueryTag; decide

/-- Exact `32 B`-salted Merkle permutation count for `1SP-M21-[8,5]-Mask160` at `ht = [25, 24]`:
`2^25 * (5 + 1) + 2^24 * (4 + 1) = 285,212,672` (`285.2M` perms = `11.4 s` `NoPoW @ 30.5M`, `0/100k` Floor-safe!). -/
theorem merkle_perms_m21_2524 : m21_640_496.merklePerms2L 25 24 = 285212672 := by decide

end LeafWidthProfile

/-! ## 3. Frozen `StackCommitIface` contract & verified dummy test instances -/

/-- Frozen Day-0 handoff contract from a `1-SP` circuit front (Workstream B) to the shared
2-level WHIR commitment & opening backend (Workstream A). -/
structure StackCommitIface where
  /-- Log2 of `u32` stack size (`M_32 = 19` for `1SP-M19-[7,4]`, `M_32 = 21` for `1SP-M21-[8,5]`). -/
  stackLog32  : Nat
  /-- Active occupied `u32` cells (`≤ l0WordsU64 * 2 * 2^(residualLog + l1Fold)`). -/
  activeU32   : Nat
  /-- Packed `u64` words per L0 leaf (`46` -> `368 B` = `92 u32` `3p`; `80` -> `640 B` = `160 u32` `5p`). -/
  l0WordsU64  : Nat
  /-- Level-0 fold exponent (`7` for `M_32 = 19`, `8` for `M_32 = 21`). -/
  l0Fold      : Nat
  /-- Level-1 fold exponent (`4` for `M_32 = 19`, `5` for `M_32 = 21`). -/
  l1Fold      : Nat
  /-- Final polynomial variable count after L1 (`8`, leaving `256 + l1Fold` coefficients). -/
  residualLog : Nat
  /-- Number of linear claims handed from Front to WHIR batching (`J₀`, e.g. `7`). -/
  stackedJ0   : Nat
  /-- Physical `shortFront` byte length. -/
  frontBytes  : Nat
  /-- Exact `32 B`-salted leaf payload & `L1Recover` profile. -/
  leafProfile : LeafWidthProfile
  /-- Ideal verifier front program returning `stackedJ0` linear claims `(weight, target)` on the L0 tuple. -/
  frontProg   : Digest → List UInt8 → VerifierProgram (List (WtE.Wt (0 + l0Fold) × E2))
  /-- Fast executable front verifier returning `(claimPoints, remainingBytes)`. -/
  frontFast   : Digest → ByteArray → Option (List (List (UInt64 × UInt64) × (UInt64 × UInt64)) × ByteArray)

namespace StackCommitIface

/-- Active L0 `u32` lanes (`2 * l0WordsU64`: `92` for `368 B`, `160` for `640 B`). -/
def activeL0Lanes (I : StackCommitIface) : Nat := 2 * I.l0WordsU64

/-- L0 polynomial log-degree `κ₀ = residualLog + l1Fold` (`12` for `M19`, `13` for `M21`). -/
def kappa0 (I : StackCommitIface) : Nat := I.residualLog + I.l1Fold

/-- Structural consistency check for a `StackCommitIface` (`residualLog ∈ {8, 9}`). -/
def validB (I : StackCommitIface) : Bool :=
  decide (I.stackLog32 = I.residualLog + I.l1Fold + I.l0Fold) &&
  decide (I.residualLog = 8 ∨ I.residualLog = 9) &&
  decide (I.l0WordsU64 * 8 = I.leafProfile.l0PayloadBytes) &&
  decide (I.activeL0Lanes ≤ 2 ^ I.l0Fold) &&
  decide (I.activeU32 ≤ I.activeL0Lanes * 2 ^ I.kappa0) &&
  decide (I.leafProfile.l1FullE2 = 2 ^ I.l1Fold) &&
  decide (I.leafProfile.l1PayloadBytes + I.leafProfile.l1OmitBytes = 16 * I.leafProfile.l1FullE2) &&
  decide (qTagLen I.leafProfile.l0QueryTag = 1) &&
  decide (qTagLen I.leafProfile.l1QueryTag = 1)

/-- Constant zero weight on `(κ₀, 0 + l0Fold)` used by the dummy test instances. -/
noncomputable def zeroClaim (κ₀ l0Fold : Nat) : WtE.Wt (0 + l0Fold) × E2 :=
  ((κ₀, fun _ => 0), 0)

/-- Dummy `StackCommitIface` for `1SP-M19-[7,4]` (`M_32 = 19`, `46 u64 = 368 B` `3p` L0 tag `373 B`,
`240 B` `15 E2` `L1Recover` L1 tag `245 B`, `J₀ = 7`, `activeU32 = 376,832 = 92 * 2^12`). -/
noncomputable def dummyM19 : StackCommitIface where
  stackLog32  := 19
  activeU32   := 376832
  l0WordsU64  := 46
  l0Fold      := 7
  l1Fold      := 4
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10637
  leafProfile := LeafWidthProfile.m19_368_240
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 12 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- Dummy `StackCommitIface` for `1SP-M20-[7,4]` `Mask92` (`residualLog = 9`, honest `frontBytes = 14,733 B`
including `516 E2 = 8,256 B` `final_poly`; dominated by `dummyM20_75_Mask92`). -/
noncomputable def dummyM20_Mask92 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 753664
  l0WordsU64  := 46
  l0Fold      := 7
  l1Fold      := 4
  residualLog := 9
  stackedJ0   := 7
  frontBytes  := 14733
  leafProfile := LeafWidthProfile.m19_368_240
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- Dummy `StackCommitIface` for `1SP-M20-[7,4]` `Mask126` (`residualLog = 9`, honest `frontBytes = 14,733 B`;
dominated by `dummyM20_75_Mask126`). -/
noncomputable def dummyM20_Mask126 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 1032192
  l0WordsU64  := 63
  l0Fold      := 7
  l1Fold      := 4
  residualLog := 9
  stackedJ0   := 7
  frontBytes  := 14733
  leafProfile := LeafWidthProfile.m20_504_240
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- **Pareto-dominant dummy `StackCommitIface` for `1SP-M20-[7,5]` `Mask92`** (`M_32 = 20`, `residualLog = 8`,
`46 u64 = 368 B` `3p` L0 tag `373 B` + `496 B` `31 E2` `L1Recover` L1 tag `501 B`, `frontBytes = 10,701 B`). -/
noncomputable def dummyM20_75_Mask92 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 753664
  l0WordsU64  := 46
  l0Fold      := 7
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10701
  leafProfile := LeafWidthProfile.m20_368_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- **Pareto-dominant dummy `StackCommitIface` for `1SP-M20-[7,5]` `Mask126`** (`M_32 = 20`, `residualLog = 8`,
`63 u64 = 504 B` `4p` L0 tag `509 B` + `496 B` `31 E2` `L1Recover` L1 tag `501 B`, `frontBytes = 10,701 B`). -/
noncomputable def dummyM20_75_Mask126 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 1032192
  l0WordsU64  := 63
  l0Fold      := 7
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10701
  leafProfile := LeafWidthProfile.m20_504_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- Dummy `StackCommitIface` for `1SP-M21-[8,5]` (`M_32 = 21`, `80 u64 = 640 B` `5p` `Mask160` L0 tag `645 B`,
`496 B` `31 E2` `4p` `L1Recover` L1 tag `501 B`, `J₀ = 7`, `activeU32 = 1,297,728 ≤ 160 * 2^13`). -/
noncomputable def dummyM21 : StackCommitIface where
  stackLog32  := 21
  activeU32   := 1297728
  l0WordsU64  := 80
  l0Fold      := 8
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10604
  leafProfile := LeafWidthProfile.m21_640_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 8))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

theorem dummyM19_valid : dummyM19.validB = true := by decide
theorem dummyM20_Mask92_valid : dummyM20_Mask92.validB = true := by decide
theorem dummyM20_Mask126_valid : dummyM20_Mask126.validB = true := by decide
theorem dummyM20_75_Mask92_valid : dummyM20_75_Mask92.validB = true := by decide
theorem dummyM20_75_Mask126_valid : dummyM20_75_Mask126.validB = true := by decide
theorem dummyM21_valid : dummyM21.validB = true := by decide

end StackCommitIface

end Lvm6.TwoLevel
