-- New for H6 (shape B): the stack placement of the two copies of `Q` (SPEC-B v1 §3.1, §3.2), one record with a
-- decided interface. `Place.Ok` (`Lvm6Place`) pins `yLog + 6 = 19` (one κ_s = 13 sponge batch); shape B has one
-- κ_s = 14 batch over two halves of `2^13` rows, so it has its own interface `PlaceB.Ok`.
import Lvm6Place
import Lvm6FormatP17B

/-!
# The two-copy placement (`PlaceB`, `PlaceB.Ok`, `placeB`)

Tight spare-slot packing for `D = 3, S = 8` multi-segment Sponge GKR (`slotBits = 8`, 256 sub-slots of `2^14`
in slots `0..15`; active sponge sub-slots `0..199`, spare sub-slots `200..255` hold `Y`, `counts`, `X`, `STREAM_0`):

| slots / sub-slots | block | `placeB` |
|---|---|---|
| sub-slots 0–199 (in slots 0–12) | active `SP` (`2^14` rows × 200) | `spOff = 0` (`spSel = 0` on 1 bit) |
| sub-slots 200–224 | `Y` (25 lanes × `2^14`) | `yBase = 200·2^14` |
| sub-slot 225 | counts A (`+0`), counts B (`+8192`) | `cntA = 225·2^14`, `cntB = 225·2^14 + 8192` |
| sub-slots 228–231 | `X` (17 × `2^11`, lane group `2^5`) | `xBase = 228·2^14` (`57·2^16`) |
| lanes 30, 32 | trace windows | `recA = 15`, `recB = 16` |
| lanes 29, 31, 33–42 | result pieces 13, 14, 12, 2–6, 8–11 | copy bit 16 |

w44: result pieces 0 and 7 have no lane; their referenced 1024-word blocks and both signature prefixes sit in
unreferenced blocks of pieces 2, 3, 12 and 14 (`NodeB.comB`, `NodeB.stB`). w43: piece 1 has no lane either; its
referenced 64-word blocks sit in unreferenced 64-word blocks of pieces 2–6 and 12, and piece 12 uses lane 33.
`lanes` and `used` count lanes of `2^(slotLog − 1)` words (43 is odd).

Sponge rows: half `t` (row bit 13) is copy `t`; trace rows `[0, B)`, key walks from `split = 7168`
(`K₁ = split + 399`, `K₂ = split + 864`), all `+ 8192·t`.

* `PlaceB.blocks`: the physical blocks `(base, words)`; `PlaceB.Ok`: alignment, pairwise disjointness and bounds, the
  streams, the two sponge halves, the mini-bus counts, the selectors; `PlaceB.okB`, `PlaceB.ok_of_okB`.
* **`placeB_ok`** (one `decide`), `placeB_offsets`, `placeB_fits : placeB.Fits P17B`.
* **`PlaceB.copyView`**: each copy's blocks have `place17`'s sizes and alignments (`com` `2^20`, `STREAM` `2^18`
  with `σ′` at `2^17`, counts `cntLen`), so the copy's region claims are P17's at relocated bases.
-/

set_option autoImplicit false

namespace Lvm6

/-- **The two-copy placement** (SPEC-B §3). -/
structure PlaceB where
  M : ℕ
  slotLog : ℕ
  lanes : ℕ
  used : ℕ
  /-- First physical result lane and the original per-copy result region size. -/
  resultBase : ℕ
  comLog : ℕ
  /-- `SP`: `2^yLog` rows × 64 lanes from `spOff`. -/
  spOff : ℕ
  spSelBits : ℕ
  /-- `Y`: 25 lanes of `2^yLog` words. -/
  yBase : ℕ
  yLog : ℕ
  /-- The half bit: half `t` holds rows `[t·2^hLog, (t+1)·2^hLog)`. -/
  hLog : ℕ
  /-- `STREAM` slots of copy A and B; a window of `2^relay` words. -/
  recA : ℕ
  recB : ℕ
  relay : ℕ
  /-- The stream word of `σ′` (in each stream); `σ_leaf` at `sB + 597`. -/
  sB : ℕ
  sigLog : ℕ
  /-- `X`: 17 lanes of `2^xLog` words, lane group `2^xGrp`. -/
  xBase : ℕ
  xLog : ℕ
  xGrp : ℕ
  /-- The mini-bus count words of copy A and B. -/
  cntA : ℕ
  cntB : ℕ
  /-- Sponge rows per half. -/
  B : ℕ
  K₁ : ℕ
  K₂ : ℕ
  split : ℕ
  /-- The mini-bus of one copy (P17's). -/
  seeds : ℕ
  reads : ℕ
  readLeaves : ℕ
  deriving DecidableEq, Repr

namespace PlaceB

variable (pl : PlaceB)

/-- `C_rec`'s offset on the stack, per copy. -/
def recOffA : ℕ := pl.recA * 2 ^ pl.slotLog
def recOffB : ℕ := pl.recB * 2 ^ pl.slotLog

/-- The count region of one copy: `2^12` finalize words, then 64 per read. -/
def cntLen : ℕ := 2 ^ 12 + 64 * pl.reads

/-- The physical blocks. The traces occupy only the low halves of their slots.
w44: result pieces 0, 7 and 15 have no lane; the moved blocks and the signature prefixes are within the spans
(w43: piece 1 has no lane, so the last span is ten lanes). -/
def blocks : List (ℕ × ℕ) :=
  let n := 2 ^ (pl.slotLog - 1)
  [(pl.resultBase, n), (pl.resultBase + 2 * n, n), (pl.resultBase + 4 * n, 10 * n),
    (pl.spOff, 200 * 2 ^ pl.yLog), (pl.yBase, 25 * 2 ^ pl.yLog),
    (pl.recOffA, n), (pl.recOffB, n), (pl.xBase, 17 * 2 ^ pl.xLog),
    (pl.cntA, pl.cntLen), (pl.cntB, pl.cntLen)]

/-- **The interface of the two-copy placement.** -/
structure Ok : Prop where
  resultAl : 2 ^ (pl.slotLog - 1) ∣ pl.resultBase
  traceLen : pl.sB = 2 ^ (pl.slotLog - 1)
  spAl : 2 ^ (pl.yLog + 8) ∣ pl.spOff
  yAl : 2 ^ pl.yLog ∣ pl.yBase
  xAl : 2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase
  finAlA : 2 ^ 4 ∣ pl.cntA
  finAlB : 2 ^ 4 ∣ pl.cntB
  cntAlA : 2 ^ 6 ∣ pl.cntA + 2 ^ 12
  cntAlB : 2 ^ 6 ∣ pl.cntB + 2 ^ 12
  -- 2. disjointness and bounds
  apart : pl.blocks.Pairwise Place.Apart
  inUsed : ∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ (pl.slotLog - 1)
  usedLe : pl.used ≤ pl.lanes
  lanesLe : pl.lanes * 2 ^ (pl.slotLog - 1) ≤ 2 ^ pl.M
  recW : pl.relay = pl.slotLog
  -- 3. the streams (each child's: `P17`'s window)
  mFit : 17 * pl.split ≤ pl.sB
  sigFit : pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay
  sigLen : 2 * 597 ≤ 2 ^ pl.sigLog
  sigAl : 2 ^ pl.sigLog ∣ pl.sB
  -- 4. the sponge: two halves of `2^hLog` rows, each P17's row map
  halves : pl.hLog + 1 = pl.yLog
  bLe : pl.B ≤ pl.split
  splitX : pl.split + 2 ^ (pl.xLog - 1) = 2 ^ pl.hLog
  k1 : pl.K₁ = pl.split + 399
  k2 : pl.K₂ = pl.split + 864
  k2Lt : pl.K₂ + 31 ≤ 2 ^ pl.hLog
  -- 5. the mini-bus (per copy, P17's)
  finLen : 2 ^ 4 * pl.seeds ≤ 2 ^ 12
  leavesLo : 2 ^ 11 < 2 ^ 4 * pl.seeds + pl.readLeaves
  leavesHi : 2 ^ 4 * pl.seeds + pl.readLeaves ≤ 2 ^ 12
  cntGap : pl.cntA + pl.cntLen ≤ pl.cntB
  -- 6. selectors
  spSelLt : pl.spOff / 2 ^ (pl.yLog + 8) < 2 ^ pl.spSelBits
  spBits : pl.spSelBits + pl.yLog + 8 = pl.M
  yIdxFit : pl.yBase / 2 ^ pl.yLog + 25 ≤ 2 ^ (pl.M - pl.yLog)
  xLe : pl.xLog + pl.xGrp ≤ pl.M
  xGrpFit : 17 ≤ 2 ^ pl.xGrp
  recSel : pl.recA < 2 ^ (pl.M - pl.relay) ∧ pl.recB < 2 ^ (pl.M - pl.relay)

/-- **`Ok` as one Boolean.** -/
def okB : Bool :=
  decide (2 ^ (pl.slotLog - 1) ∣ pl.resultBase) && decide (pl.sB = 2 ^ (pl.slotLog - 1)) &&
  decide (2 ^ (pl.yLog + 8) ∣ pl.spOff) && decide (2 ^ pl.yLog ∣ pl.yBase) &&
  decide (2 ^ (pl.xLog + pl.xGrp) ∣ pl.xBase) && decide (2 ^ 4 ∣ pl.cntA) && decide (2 ^ 4 ∣ pl.cntB) &&
  decide (2 ^ 6 ∣ pl.cntA + 2 ^ 12) && decide (2 ^ 6 ∣ pl.cntB + 2 ^ 12) &&
  decide (pl.blocks.Pairwise Place.Apart) && decide (∀ b ∈ pl.blocks, b.1 + b.2 ≤ pl.used * 2 ^ (pl.slotLog - 1)) &&
  decide (pl.used ≤ pl.lanes) && decide (pl.lanes * 2 ^ (pl.slotLog - 1) ≤ 2 ^ pl.M) && decide (pl.relay = pl.slotLog) &&
  decide (17 * pl.split ≤ pl.sB) && decide (pl.sB + 2 ^ pl.sigLog ≤ 2 ^ pl.relay) &&
  decide (2 * 597 ≤ 2 ^ pl.sigLog) && decide (2 ^ pl.sigLog ∣ pl.sB) &&
  decide (pl.hLog + 1 = pl.yLog) && decide (pl.B ≤ pl.split) && decide (pl.split + 2 ^ (pl.xLog - 1) = 2 ^ pl.hLog) &&
  decide (pl.K₁ = pl.split + 399) && decide (pl.K₂ = pl.split + 864) && decide (pl.K₂ + 31 ≤ 2 ^ pl.hLog) &&
  decide (2 ^ 4 * pl.seeds ≤ 2 ^ 12) && decide (2 ^ 11 < 2 ^ 4 * pl.seeds + pl.readLeaves) &&
  decide (2 ^ 4 * pl.seeds + pl.readLeaves ≤ 2 ^ 12) && decide (pl.cntA + pl.cntLen ≤ pl.cntB) &&
  decide (pl.spOff / 2 ^ (pl.yLog + 8) < 2 ^ pl.spSelBits) && decide (pl.spSelBits + pl.yLog + 8 = pl.M) &&
  decide (pl.yBase / 2 ^ pl.yLog + 25 ≤ 2 ^ (pl.M - pl.yLog)) && decide (pl.xLog + pl.xGrp ≤ pl.M) &&
  decide (17 ≤ 2 ^ pl.xGrp) && decide (pl.recA < 2 ^ (pl.M - pl.relay) ∧ pl.recB < 2 ^ (pl.M - pl.relay))

theorem ok_of_okB (h : pl.okB = true) : pl.Ok := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩,
    h30⟩, h31⟩, h32⟩, h33⟩, h34⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34⟩

/-- **A two-copy placement fits a shape**: the stack, slots of `2^κ` words, the leaf's lanes (w43: `used` lanes of
`2^(κ − 1)` words), one sponge batch of `2^κs` rows. -/
def Fits (sh : Shape) : Prop :=
  pl.M = sh.M ∧ pl.slotLog = sh.κ ∧ pl.used * 2 ^ (pl.slotLog - 1) ≤ sh.lanes * 2 ^ (sh.M - (sh.lvl 0).fold) ∧
    pl.yLog = sh.κs

instance (sh : Shape) : Decidable (pl.Fits sh) := by unfold Fits; infer_instance

end PlaceB

/-- **Shape B's tight placement** (`D = 3, S = 8` spare-slot packing, 43 lanes, w43). -/
def placeB : PlaceB where
  M := 23
  slotLog := 18
  lanes := 43
  used := 43
  resultBase := 29 * 2 ^ 17
  comLog := 20
  spOff := 0
  spSelBits := 1
  yBase := 200 * 2 ^ 14
  yLog := 14
  hLog := 13
  recA := 15
  recB := 16
  relay := 18
  sB := 2 ^ 17
  sigLog := 11
  xBase := 228 * 2 ^ 14
  xLog := 11
  xGrp := 5
  cntA := 225 * 2 ^ 14
  cntB := 225 * 2 ^ 14 + 8192
  B := 4032
  K₁ := 7567
  K₂ := 8032
  split := 7168
  seeds := 101
  reads := 40
  readLeaves := 1152

theorem placeB_okB : placeB.okB = true := by decide +kernel

/-- **Shape B's placement meets the interface.** -/
theorem placeB_ok : placeB.Ok := placeB.ok_of_okB placeB_okB

theorem placeB_fits : placeB.Fits P17B := by decide

/-- The stack offsets of shape B's tight placement, as numbers. -/
theorem placeB_offsets :
    placeB.recOffA = 15 * 2 ^ 18 ∧ placeB.recOffB = 16 * 2 ^ 18 ∧ placeB.spOff / 2 ^ 22 = 0 ∧
      placeB.yBase / 2 ^ 14 = 200 ∧ placeB.yBase + 25 * 2 ^ 14 - 1 = 3686399 ∧ placeB.xBase / 2 ^ 16 = 57 ∧
      placeB.cntLen = 6656 ∧ placeB.cntLen ≤ 8192 := by
  decide

/-- **Each copy has `place17`'s block sizes, stream window and mini-bus** (the copy's region claims are P17's at
relocated bases), and the two halves together are the sponge batch. -/
theorem placeB_copyView :
    placeB.comLog = place17.comLog ∧ placeB.relay = place17.relay ∧ placeB.sB = place17.sB ∧
      placeB.sigLog = place17.sigLog ∧ placeB.B = place17.B ∧ placeB.K₁ = place17.K₁ ∧ placeB.K₂ = place17.K₂ ∧
      placeB.split = place17.split ∧ placeB.seeds = place17.seeds ∧ placeB.reads = place17.reads ∧
      placeB.readLeaves = place17.readLeaves ∧ placeB.hLog = place17.yLog ∧ placeB.cntLen = place17.cntLen ∧
      placeB.xLog = place17.xLog + 1 := by
  decide

end Lvm6
