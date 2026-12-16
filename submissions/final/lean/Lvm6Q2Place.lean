-- Two-copy `M = 21` `K`-word (`M_32 = 22` `GF(2^32)`-word) stack placement (`placeB`, `slotLog = 16`,
-- 32 `K` half-slots = 64 `u32` lanes = `256 B` `2p` L0, `D = 4, S = 6` `7,168`-row sponge, `W = h31` `13` planes).
import Lvm6Place
import Lvm6FormatP17B

set_option autoImplicit false

namespace Lvm6

/-- **The two-copy placement** at `M = 21` `K`-words (`M_32 = 22` `GF(2^32)`-words). -/
structure PlaceB where
  M : ℕ
  slotLog : ℕ
  lanes : ℕ
  used : ℕ
  /-- Base of the dedicated `com` region (`25·2^16`, 6 half-slots `h25..h30`). -/
  resultBase : ℕ
  comLog : ℕ
  /-- `SP`: `2^yLog` rows × 150 active sub-slots (`D = 4, S = 6`) from `spOff`. -/
  spOff : ℕ
  spSelBits : ℕ
  /-- `Y`: 25 lanes of `2^yLog` words (`150..174`). -/
  yBase : ℕ
  yLog : ℕ
  /-- The half bit: half `t` holds rows `[t·2^hLog, (t+1)·2^hLog)`. -/
  hLog : ℕ
  /-- `STREAM` half-slots of copy A (`h23`) and copy B (`h24`); each is a full `2^relay = 2^16` window. -/
  recA : ℕ
  recB : ℕ
  relay : ℕ
  /-- The stream word of `σ′` in Copy A (`31·2^11 = 63,488`). -/
  sB : ℕ
  sigLog : ℕ
  /-- `X`: 17 lanes of `2^xLog` words (`h22`, blocks `704..720`). -/
  xBase : ℕ
  xLog : ℕ
  xGrp : ℕ
  /-- Sponge rows per half (Copy A). -/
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

/-- The physical blocks `(base, words)` in `K`-words (`[0, 2^21)`). -/
def blocks : List (ℕ × ℕ) :=
  [(pl.spOff, 150 * 2 ^ pl.yLog), (pl.yBase, 25 * 2 ^ pl.yLog), (pl.xBase, 17 * 2 ^ pl.xLog),
    (pl.recOffA, 2 ^ pl.relay), (pl.recOffB, 2 ^ pl.relay), (pl.resultBase, 6 * 2 ^ pl.slotLog),
    (31 * 2 ^ pl.slotLog, 2 ^ pl.slotLog)]

/-- **The interface of the two-copy placement (`M = 21` `K`-words).** -/
structure Ok : Prop where
  resultAl : 2 ^ pl.slotLog ∣ pl.resultBase
  spAl : 2 ^ (pl.yLog + 8) ∣ pl.spOff
  yAl : 2 ^ pl.yLog ∣ pl.yBase
  xAl : 2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase
  apart : pl.blocks.Pairwise Place.Apart
  inUsed : ∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ pl.slotLog
  usedLe : pl.used ≤ pl.lanes
  lanesLe : pl.lanes * 2 ^ pl.slotLog ≤ 2 ^ pl.M
  recW : pl.relay = pl.slotLog
  mFit : 17 * pl.split ≤ pl.sB
  sigFit : pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay
  sigLen : 2 * 597 ≤ 2 ^ pl.sigLog
  sigAl : 2 ^ pl.sigLog ∣ pl.sB
  halves : pl.hLog + 1 = pl.yLog
  bLe : pl.B ≤ pl.split
  splitX : pl.split + 2 ^ (pl.xLog - 1) = 2 ^ pl.hLog
  k1 : pl.K₁ = pl.split + 399
  k2 : pl.K₂ = pl.split + 864
  k2Lt : pl.K₂ + 31 ≤ 2 ^ pl.hLog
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

/-- **A two-copy `M = 21` `K`-word placement fits a `GF(2^32)` shape `sh` (`M_32 = M + 1 = 22`).** -/
def Fits (sh : Shape) : Prop :=
  pl.M + 1 = sh.M ∧ pl.slotLog = sh.M - (sh.lvl 0).fold ∧ pl.lanes = sh.lanes ∧ pl.yLog = sh.κs

instance (sh : Shape) : Decidable (pl.Fits sh) := by unfold Fits; infer_instance

end PlaceB

/-- **Shape B's `M = 21` `K`-word (`M_32 = 22` `GF(2^32)`-word) placement** (`D = 4, S = 6`, `κ_s = 13`,
32 `K` half-slots = 64 `u32` lanes = `256 B` `2p` L0, `W = h31`). -/
def placeB : PlaceB where
  M := 21
  slotLog := 16
  lanes := 32
  used := 32
  resultBase := 25 * 2 ^ 16
  comLog := 20
  spOff := 0
  spSelBits := 0
  yBase := 150 * 2 ^ 13
  yLog := 13
  hLog := 12
  recA := 23
  recB := 24
  relay := 16
  sB := 31 * 2 ^ 11
  sigLog := 11
  xBase := 22 * 2 ^ 16
  xLog := 11
  xGrp := 5
  B := 2954
  K₁ := 3471
  K₂ := 3936
  split := 3072

theorem placeB_okB : placeB.okB = true := by decide +kernel

/-- **Shape B's placement meets the interface.** -/
theorem placeB_ok : placeB.Ok := placeB.ok_of_okB placeB_okB

theorem placeB_fits : placeB.Fits P17B := by decide

/-- The stack offsets of shape B's `M = 21` placement, as numbers. -/
theorem placeB_offsets :
    placeB.recOffA = 23 * 2 ^ 16 ∧ placeB.recOffB = 24 * 2 ^ 16 ∧ placeB.spOff / 2 ^ 21 = 0 ∧
      placeB.yBase / 2 ^ 13 = 150 ∧ placeB.yBase + 25 * 2 ^ 13 - 1 = 1433599 ∧
      placeB.xBase / 2 ^ 16 = 22 ∧ placeB.xBase / 2 ^ 11 = 704 ∧
      placeB.resultBase = 25 * 2 ^ 16 := by
  decide

/-- **Copy A has `place17`'s block sizes, stream window and sponge row map.** -/
theorem placeB_copyView :
    placeB.comLog = place17.comLog ∧ placeB.relay = place17.relay ∧ placeB.sB = place17.sB ∧
      placeB.sigLog = place17.sigLog ∧ placeB.B = place17.B ∧ placeB.K₁ = place17.K₁ ∧ placeB.K₂ = place17.K₂ ∧
      placeB.split = place17.split ∧ placeB.hLog = place17.yLog ∧
      placeB.xLog = place17.xLog + 1 := by
  decide

end Lvm6
