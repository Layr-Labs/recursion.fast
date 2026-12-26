-- New for lvm6 (PORT17, package L2). The node circuit's stack placement as one record (`Place`) with one decided
-- interface (`Place.Ok`), its two instances `place18` (deployed until PORT17;(in `Lvm6P18Park` since INT11)) and `place17` (P17-freeze §3.3, with the
-- coordinator's fallback: `X` at slot 42); the shapes are `P18` and L1's `P17` (`Lvm6FormatP17`).
import Lvm6NodeBK
import Lvm6FormatP17

/-!
# The stack placement of the node circuit (`Place`, PORT17 L2)

The committed stack has `2^M` words in `lanes` slots of `2^slotLog` words. The node circuit `Q` places its claims
on these blocks (P17-freeze §3.3; FORMAT6 §T, §6.5):

| Block | Words | `place18` | `place17` |
|---|---|---|---|
| tree inputs, middle state | `33·2^slotLog` | slots 0–32 | slots 0–32 |
| `STREAM` = `C_rec` | `2^relay` | slot 33 | slot 33 |
| `SP` | `2^19` | slot 35 (`spSel` 35 on 6 bits) | slots 34–35 (`spSel` 17 on 5 bits) |
| `com` | `2^comLog` | slots 38–39 | slots 36–39 |
| `Y` | `25·2^yLog` | slot 36, low half | slot 40 |
| mini-bus counts | `2^12 + 64·reads` | slot 36 from `2^18` | slot 41 |
| `X` | `17·2^xLog` | slot 37 | slot 42 (fallback, coordinator) |

* **`Place`**: the record (stack geometry, `STREAM`'s window and `σ` words, the block bases, the sponge rows
  `B K₁ K₂ split`, the mini-bus counts `seeds reads readLeaves`).
* **`Place.Ok`**: the six groups of decidable conditions of P17-freeze §3.3 (alignment, disjointness and bounds,
  stream, sponge, mini-bus, selectors), in an order-free form (pairwise disjoint blocks) so that both instances
  meet the same interface. `Place.okB` is the same as one Boolean; `Place.ok_of_okB` turns `okB = true` into `Ok`.
* Derived quantities: `recOff`, `sLB`, `spSel`, `yIdx`, `xIdx` (the block bases in the units the claims use).
* **`place18_ok`, `place17_ok`**: one `decide` each.
* **`Place.Fits`**: a placement against a shape (`place18` against `P18`, `place17` against L1's `P17`).
-/

set_option autoImplicit false

namespace Lvm6

/-- **The stack placement of the node circuit** (P17-freeze §3.3). -/
structure Place where
  /-- The stack has `2^M` words. -/
  M : ℕ
  /-- A slot has `2^slotLog` words. -/
  slotLog : ℕ
  /-- The slots the stack hashes (a level-0 leaf's lanes). -/
  lanes : ℕ
  /-- The slots the circuit uses (`[0, used)`; the rest are zero). -/
  used : ℕ
  /-- `STREAM`'s slot. -/
  recSlot : ℕ
  /-- `C_rec`'s window: `2^relay` words (the relayout rounds). -/
  relay : ℕ
  /-- The stream word of `σ′` (`σ_leaf` follows at `sB + 597`). -/
  sB : ℕ
  /-- `log₂` of the `σ` region. -/
  sigLog : ℕ
  /-- `SP`'s first stack word (`2^19` words: `2^13` rows of 64 lanes). -/
  spOff : ℕ
  /-- `SP`'s selector bits (`spSel = spOff / 2^19` on `spSelBits` bits). -/
  spSelBits : ℕ
  /-- `com`'s first stack word and its `log₂` size. -/
  comOff : ℕ
  comLog : ℕ
  /-- `Y`'s first stack word; a lane has `2^yLog` words (the sponge batch). -/
  yBase : ℕ
  yLog : ℕ
  /-- `X`'s first stack word; a lane has `2^xLog` words; the lane group is `2^xGrp` lanes. -/
  xBase : ℕ
  xLog : ℕ
  xGrp : ℕ
  /-- The sponge trace rows `B`, the signature rows `K₁`, `K₂`, the row split. -/
  B : ℕ
  K₁ : ℕ
  K₂ : ℕ
  split : ℕ
  /-- The sponge's segments `S` (`SP`'s active window is `25·S` lanes of `2^yLog` words; M-s1: was the literal
  `200` in `blocks`, i.e. `S = 8`, which stays the default so that `place17` is unchanged). -/
  spSegs : ℕ := 8
  deriving DecidableEq, Repr

namespace Place

variable (pl : Place)

/-- `C_rec`'s offset on the stack (`recSlot * 2^relay`). -/
def recOff : ℕ := pl.recSlot * 2 ^ pl.relay

/-- The stream word of `σ_leaf`. -/
def sLB : ℕ := pl.sB + 597

/-- `SP`'s selector value (`SP` is a block of `2^20` words: `2^12` rows of `2^8` sub-slots). -/
def spSel : ℕ := pl.spOff / 2 ^ 20

/-- `Y`'s first lane index (in lanes of `2^yLog` words). -/
def yIdx : ℕ := pl.yBase / 2 ^ pl.yLog

/-- `SP`'s first lane index (in lanes of `2^yLog` words). -/
def spIdx : ℕ := pl.spOff / 2 ^ pl.yLog

/-- `X`'s first lane index (in lanes of `2^xLog` words). -/
def xIdx : ℕ := pl.xBase / 2 ^ pl.xLog

/-- **The blocks `(base, words)`**: zero-midstate tree inputs (`[0, 2^21)`, half-slots `0..15`),
`SP` active window (`25·S·2^12` words from `2^21`: `200·2^12` at `S = 8`), `X`, `STREAM` (`2^16` words at
`45·2^16` in `place17`), `Y`, and `com` (`2^20` words at `3·2^20`). -/
def blocks : List (ℕ × ℕ) :=
  [(0, 16 * 2 ^ pl.slotLog), (pl.spOff, 25 * pl.spSegs * 2 ^ pl.yLog), (pl.xBase, 17 * 2 ^ pl.xLog),
    (pl.recOff, 2 ^ pl.relay), (pl.yBase, 25 * 2 ^ pl.yLog), (pl.comOff, 2 ^ pl.comLog)]

/-- Two blocks do not meet. -/
def Apart (a b : ℕ × ℕ) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

instance (a b : ℕ × ℕ) : Decidable (Apart a b) := by unfold Apart; infer_instance

/-- **The placement's interface** (42-lane Blueprint A-2, no mini-bus). -/
structure Ok : Prop where
  -- 1. alignment
  recAl : 2 ^ pl.relay ∣ pl.recOff
  spAl : 2 ^ 20 ∣ pl.spOff
  comAl : 2 ^ pl.comLog ∣ pl.comOff
  yAl : 2 ^ (pl.yLog + 5) ∣ pl.yBase
  spLaneAl : 2 ^ (pl.yLog + 5) ∣ pl.spOff
  xAl : 2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase
  -- 2. order, disjointness, bounds
  apart : pl.blocks.Pairwise Apart
  inUsed : ∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ pl.slotLog
  usedLe : pl.used * 2 ^ pl.slotLog ≤ 2 ^ pl.M
  lanesLe : pl.lanes ≤ pl.used
  recSlotW : pl.relay ≤ pl.slotLog
  relayLe : pl.relay ≤ pl.M
  -- 3. stream
  mFit : 17 * pl.split ≤ pl.sB
  sigFit : pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay
  sigLen : 2 * 597 ≤ 2 ^ pl.sigLog
  sigAl : 2 ^ pl.sigLog ∣ pl.sB
  -- 4. sponge
  bLe : pl.B ≤ pl.split
  k1 : pl.K₁ = pl.split + 399
  k2 : pl.K₂ = pl.split + 864
  -- 5. selectors
  spSelLt : pl.spSel < 2 ^ pl.spSelBits
  spBits : pl.spSelBits + 20 = pl.M
  spLanes : pl.yLog + 8 = 20
  recSel : pl.recSlot < 2 ^ (pl.M - pl.relay)
  yLt : pl.yLog < pl.M
  yIdxFit : pl.yIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)
  spIdxFit : pl.spIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)
  xLe : pl.xLog + pl.xGrp ≤ pl.M
  xGrpFit : 17 ≤ 2 ^ pl.xGrp
  xSel : pl.xIdx / 2 ^ pl.xGrp < 2 ^ (pl.M - pl.xLog - pl.xGrp)

/-- **`Ok` as one Boolean** (one kernel evaluation decides an instance). -/
def okB : Bool :=
  decide (2 ^ pl.relay ∣ pl.recOff) && decide (2 ^ 20 ∣ pl.spOff) && decide (2 ^ pl.comLog ∣ pl.comOff) &&
  decide (2 ^ (pl.yLog + 5) ∣ pl.yBase) && decide (2 ^ (pl.yLog + 5) ∣ pl.spOff) &&
  decide (2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase) &&
  decide (pl.blocks.Pairwise Apart) && decide (∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ pl.slotLog) &&
  decide (pl.used * 2 ^ pl.slotLog ≤ 2 ^ pl.M) && decide (pl.lanes ≤ pl.used) &&
  decide (pl.relay ≤ pl.slotLog) && decide (pl.relay ≤ pl.M) &&
  decide (17 * pl.split ≤ pl.sB) && decide (pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay) &&
  decide (2 * 597 ≤ 2 ^ pl.sigLog) && decide (2 ^ pl.sigLog ∣ pl.sB) &&
  decide (pl.B ≤ pl.split) && decide (pl.K₁ = pl.split + 399) && decide (pl.K₂ = pl.split + 864) &&
  decide (pl.spSel < 2 ^ pl.spSelBits) && decide (pl.spSelBits + 20 = pl.M) && decide (pl.yLog + 8 = 20) &&
  decide (pl.recSlot < 2 ^ (pl.M - pl.relay)) && decide (pl.yLog < pl.M) &&
  decide (pl.yIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)) && decide (pl.spIdx + 25 ≤ 2 ^ (pl.M - pl.yLog)) &&
  decide (pl.xLog + pl.xGrp ≤ pl.M) && decide (17 ≤ 2 ^ pl.xGrp) &&
  decide (pl.xIdx / 2 ^ pl.xGrp < 2 ^ (pl.M - pl.xLog - pl.xGrp))

theorem ok_of_okB (h : pl.okB = true) : pl.Ok := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29⟩

end Place

/-! ## The deployed instance -/

/-- **The `P17` placement (Strike 2B, `M = 22`, 32 half-slots of `2^17` words, `sp_log = 12`)**:
zero-midstate tree inputs at `[0, 2^21)` (half-slots `0..15`), `SP` active at `2^21` (`200·2^12`),
`X` at `2^21 + 200·2^12 = 2848·2^10`, `STREAM` at `2^21 + 208·2^12 = 45·2^16`, `Y` at `2^21 + 224·2^12 = 736·2^12`,
`com` at `3·2^20` (half-slots `24..31`); all 32 half-slots used and hashed. -/
def place17 : Place where
  M := 22
  slotLog := 17
  lanes := 24
  used := 32
  recSlot := 39
  relay := 16
  sB := 31 * 2 ^ 11
  sigLog := 11
  spOff := 2 ^ 21
  spSelBits := 2
  comOff := 3 * 2 ^ 20
  comLog := 20
  yBase := 2 ^ 21 + 128 * 2 ^ 12
  yLog := 12
  xBase := 2 ^ 21 + 104 * 2 ^ 12
  xLog := 10
  xGrp := 5
  B := Lvm6.nodeB
  K₁ := 3471
  K₂ := 3936
  split := 3072
  spSegs := 4

theorem place17_okB : place17.okB = true := by decide +kernel

/-- **The `P17` placement meets the interface.** -/
theorem place17_ok : place17.Ok := place17.ok_of_okB place17_okB

/-- The stack offsets at S4 (`M = 22`), as numbers (before S4: `recOff 2949120`, `yBase 3014656`,
`xBase 2916352`, `yIdx 736`, `xIdx 2848`). -/
theorem place17_offsets :
    place17.recOff = 2555904 ∧ place17.spOff = 2097152 ∧ place17.comOff = 3145728 ∧
      place17.yBase = 2621440 ∧ place17.xBase = 2523136 ∧
      place17.spSel = 2 ∧ place17.yIdx = 640 ∧ place17.spIdx = 512 ∧ place17.xIdx = 2464 ∧
      place17.sLB = 31 * 2 ^ 11 + 597 ∧ place17.blocks.length = 6 := by
  decide

/-! ## The S4 name (M-s1's `place17s4`, folded into `place17` by M-s3; dropped when its users switch) -/

abbrev place17s4 : Place := place17

theorem place17s4_okB : place17s4.okB = true := place17_okB

theorem place17s4_ok : place17s4.Ok := place17_ok

theorem place17s4_offsets :
    place17s4.recOff = 2555904 ∧ place17s4.spOff = 2097152 ∧ place17s4.comOff = 3145728 ∧
      place17s4.yBase = 2621440 ∧ place17s4.xBase = 2523136 ∧
      place17s4.spSel = 2 ∧ place17s4.yIdx = 640 ∧ place17s4.spIdx = 512 ∧ place17s4.xIdx = 2464 ∧
      place17s4.sLB = 31 * 2 ^ 11 + 597 ∧ place17s4.blocks.length = 6 := place17_offsets

/-- **A placement fits a shape**: the same stack, slots of `2^(M - fold0)` words, the leaf's lanes. -/
def Place.Fits (pl : Place) (sh : Shape) : Prop :=
  pl.M = sh.M ∧ pl.slotLog = sh.M - (sh.lvl 0).fold ∧ pl.lanes = sh.lanes ∧ pl.yLog = sh.κs

instance (pl : Place) (sh : Shape) : Decidable (pl.Fits sh) := by unfold Place.Fits; infer_instance

theorem place17_fits : place17.Fits P17 := by decide

end Lvm6
