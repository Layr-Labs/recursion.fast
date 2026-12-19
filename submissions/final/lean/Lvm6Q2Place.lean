-- Two-copy stack placement at `M = 22` (`placeB`, `slotLog = 16`, 58 occupied half-slots,
-- `sp_log = 13`, `hLog = 12`, zero mini-bus, zero Hotwire, zero comRuns).
import Lvm6Place
import Lvm6FormatP17B

/-!
# The two-copy placement (`PlaceB`, `PlaceB.Ok`, `placeB`, `M = 22`)

Clean power-of-2-aligned layout for `D = 3, S = 8` multi-segment Sponge GKR (`κ_s = 13`, `hLog = 12`)
and two copies of `Q` (`com` occupies half-slots `0..12` per copy):

| half-slots (`2^16` words) | block | `placeB` |
|---|---|---|
| `0..24` (`sub-slots 0..199`) | active `SP` (`2^13` rows × 200) | `spOff = 0` (`spSel = 0`, 1 bit) |
| `25..28` (`sub-slots 200..224`) | `Y` (25 lanes × `2^13`) | `yBase = 200·2^13` |
| `29` (`blocks 928..944`) | `X` (17 lanes × `2^11`, grp `2^5`) | `xBase = 29·2^16` |
| `30` | `STREAM_A` + `σ_A` (`+31·2^11`) | `recA = 30` |
| `31` | `STREAM_B` + `σ_B` (`+31·2^11`) | `recB = 31` |
| `32..57` | `com` copy 0 & 1 (13 half-slots each) | `resultBase = 32·2^16 = 2^21` |
| `58..63` | zero padding (6 half-slots) | `lanes = 58` |

Sponge rows: half `t` (row bit 12) is copy `t`; trace rows `[0, B = 3021)`, key walks from `split = 3072`
(`K₁ = 3471`, `K₂ = 3936`), all `+ 4096·t`.
-/

set_option autoImplicit false

namespace Lvm6

/-- **The two-copy placement** at `M = 22` (no mini-bus, no Hotwire). -/
structure PlaceB where
  M : ℕ
  slotLog : ℕ
  lanes : ℕ
  used : ℕ
  /-- Base of the interleaved `com` region (`2^21`, 13 half-slots per copy = 26 half-slots). -/
  resultBase : ℕ
  comLog : ℕ
  /-- `SP`: `2^yLog` rows × 200 active sub-slots from `spOff`. -/
  spOff : ℕ
  spSelBits : ℕ
  /-- `Y`: 25 lanes of `2^yLog` words. -/
  yBase : ℕ
  yLog : ℕ
  /-- The half bit: half `t` holds rows `[t·2^hLog, (t+1)·2^hLog)`. -/
  hLog : ℕ
  /-- `STREAM` half-slots of copy A and B; each is a full `2^relay = 2^16` window (trace + `σ`). -/
  recA : ℕ
  recB : ℕ
  relay : ℕ
  /-- The stream word of `σ′` in each stream (`31·2^11 = 63,488`); `σ_leaf` at `sB + 597`. -/
  sB : ℕ
  sigLog : ℕ
  /-- `X`: 17 lanes of `2^xLog` words, lane group `2^xGrp`. -/
  xBase : ℕ
  xLog : ℕ
  xGrp : ℕ
  /-- Sponge rows per half. -/
  B : ℕ
  K₁ : ℕ
  K₂ : ℕ
  split : ℕ
  deriving DecidableEq, Repr

namespace PlaceB

variable (pl : PlaceB)

/-- `C_rec`'s offset on the stack, per copy. -/
def recOffA : ℕ := pl.recA * 2 ^ pl.slotLog
def recOffB : ℕ := pl.recB * 2 ^ pl.slotLog

/-- The physical blocks `(base, words)`. -/
def blocks : List (ℕ × ℕ) :=
  [(pl.spOff, 200 * 2 ^ pl.yLog), (pl.yBase, 25 * 2 ^ pl.yLog), (pl.xBase, 17 * 2 ^ pl.xLog),
    (pl.recOffA, 2 ^ pl.relay), (pl.recOffB, 2 ^ pl.relay), (pl.resultBase, 10 * 2 ^ pl.slotLog),
    (42 * 2 ^ pl.slotLog, 2 ^ pl.slotLog)]

/-- **The interface of the two-copy placement.** -/
structure Ok : Prop where
  resultAl : 2 ^ pl.slotLog ∣ pl.resultBase
  spAl : 2 ^ (pl.yLog + 8) ∣ pl.spOff
  yAl : 2 ^ pl.yLog ∣ pl.yBase
  xAl : 2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase
  -- 2. disjointness and bounds
  apart : pl.blocks.Pairwise Place.Apart
  inUsed : ∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ pl.slotLog
  usedLe : pl.used ≤ pl.lanes
  lanesLe : pl.lanes * 2 ^ pl.slotLog ≤ 2 ^ pl.M
  recW : pl.relay = pl.slotLog
  -- 3. the streams (each child's: `place17`'s `2^16` window)
  mFit : 17 * pl.split ≤ pl.sB
  sigFit : pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay
  sigLen : 2 * 597 ≤ 2 ^ pl.sigLog
  sigAl : 2 ^ pl.sigLog ∣ pl.sB
  -- 4. the sponge: two halves of `2^hLog` rows, each `place17`'s row map
  halves : pl.hLog + 1 = pl.yLog
  bLe : pl.B ≤ pl.split
  splitX : pl.split + 2 ^ (pl.xLog - 1) = 2 ^ pl.hLog
  k1 : pl.K₁ = pl.split + 399
  k2 : pl.K₂ = pl.split + 864
  k2Lt : pl.K₂ + 31 ≤ 2 ^ pl.hLog
  -- 5. selectors
  spSelLt : pl.spOff / 2 ^ (pl.yLog + 8) < 2 ^ pl.spSelBits
  spBits : pl.spSelBits + pl.yLog + 8 = pl.M
  yIdxFit : pl.yBase / 2 ^ pl.yLog + 25 ≤ 2 ^ (pl.M - pl.yLog)
  xLe : pl.xLog + pl.xGrp ≤ pl.M
  xGrpFit : 17 ≤ 2 ^ pl.xGrp
  recSel : pl.recA < 2 ^ (pl.M - pl.relay) ∧ pl.recB < 2 ^ (pl.M - pl.relay)

/-- **`Ok` as one Boolean.** -/
def okB : Bool :=
  decide (2 ^ pl.slotLog ∣ pl.resultBase) &&
  decide (2 ^ (pl.yLog + 8) ∣ pl.spOff) && decide (2 ^ pl.yLog ∣ pl.yBase) &&
  decide (2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase) &&
  decide (pl.blocks.Pairwise Place.Apart) && decide (∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ pl.slotLog) &&
  decide (pl.used ≤ pl.lanes) && decide (pl.lanes * 2 ^ pl.slotLog ≤ 2 ^ pl.M) && decide (pl.relay = pl.slotLog) &&
  decide (17 * pl.split ≤ pl.sB) && decide (pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay) &&
  decide (2 * 597 ≤ 2 ^ pl.sigLog) && decide (2 ^ pl.sigLog ∣ pl.sB) &&
  decide (pl.hLog + 1 = pl.yLog) && decide (pl.B ≤ pl.split) && decide (pl.split + 2 ^ (pl.xLog - 1) = 2 ^ pl.hLog) &&
  decide (pl.K₁ = pl.split + 399) && decide (pl.K₂ = pl.split + 864) && decide (pl.K₂ + 31 ≤ 2 ^ pl.hLog) &&
  decide (pl.spOff / 2 ^ (pl.yLog + 8) < 2 ^ pl.spSelBits) && decide (pl.spSelBits + pl.yLog + 8 = pl.M) &&
  decide (pl.yBase / 2 ^ pl.yLog + 25 ≤ 2 ^ (pl.M - pl.yLog)) && decide (pl.xLog + pl.xGrp ≤ pl.M) &&
  decide (17 ≤ 2 ^ pl.xGrp) && decide (pl.recA < 2 ^ (pl.M - pl.relay) ∧ pl.recB < 2 ^ (pl.M - pl.relay))

theorem ok_of_okB (h : pl.okB = true) : pl.Ok := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25⟩

/-- **A two-copy placement fits a shape**: stack `M`, half-slot size `M - fold0`, occupied lanes, sponge batch `κs`. -/
def Fits (sh : Shape) : Prop :=
  pl.M = sh.M ∧ pl.slotLog = sh.M - (sh.lvl 0).fold ∧ pl.lanes = sh.lanes ∧ pl.yLog = sh.κs

instance (sh : Shape) : Decidable (pl.Fits sh) := by unfold Fits; infer_instance

end PlaceB

/-- **Shape B's `M = 22` placement** (`D = 3, S = 8`, `κ_s = 13`, 43 occupied `2^16`-word lanes, `W = h42`). -/
def placeB : PlaceB where
  M := 22
  slotLog := 16
  lanes := 43
  used := 43
  resultBase := 32 * 2 ^ 16
  comLog := 20
  spOff := 0
  spSelBits := 1
  yBase := 200 * 2 ^ 13
  yLog := 13
  hLog := 12
  recA := 30
  recB := 31
  relay := 16
  sB := 31 * 2 ^ 11
  sigLog := 11
  xBase := 29 * 2 ^ 16
  xLog := 11
  xGrp := 5
  B := 3021
  K₁ := 3471
  K₂ := 3936
  split := 3072

theorem placeB_okB : placeB.okB = true := by decide +kernel

/-- **Shape B's placement meets the interface.** -/
theorem placeB_ok : placeB.Ok := placeB.ok_of_okB placeB_okB

theorem placeB_fits : placeB.Fits P17B := by decide

/-- The stack offsets of shape B's `M = 22` placement, as numbers. -/
theorem placeB_offsets :
    placeB.recOffA = 30 * 2 ^ 16 ∧ placeB.recOffB = 31 * 2 ^ 16 ∧ placeB.spOff / 2 ^ 21 = 0 ∧
      placeB.yBase / 2 ^ 13 = 200 ∧ placeB.yBase + 25 * 2 ^ 13 - 1 = 1843199 ∧
      placeB.xBase / 2 ^ 16 = 29 ∧ placeB.xBase / 2 ^ 11 = 928 ∧
      placeB.resultBase = 2 ^ 21 := by
  decide

/-- **Each copy has `place17`'s block sizes, stream window and sponge row map.** -/
theorem placeB_copyView :
    placeB.comLog = place17.comLog ∧ placeB.relay = place17.relay ∧ placeB.sB = place17.sB ∧
      placeB.sigLog = place17.sigLog ∧ placeB.B = place17.B ∧ placeB.K₁ = place17.K₁ ∧ placeB.K₂ = place17.K₂ ∧
      placeB.split = place17.split ∧ placeB.hLog = place17.yLog ∧
      placeB.xLog = place17.xLog + 1 := by
  decide

end Lvm6
