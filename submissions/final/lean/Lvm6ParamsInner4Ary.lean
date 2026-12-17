-- Milestone B1 foundation for 100%-sound 2-child Unified-`Q` `1-SP` (`VInner4`, `0x02`):
-- * 4-ary `32 B` Merkle internal nodes (`133 B = 4 * 32 B + 5 B hdr5 <= 135 B`, 1 unsalted Keccak perm,
--   odd length -> automatic domain separation from even FS chain queries and even leaf widths),
-- * `lv = 6` cap-lift (`K = 64` cap roots = `2,048 B`) absorbed in `4` chunks of `16` roots (`544 B`/chunk
--   with `buf = 0`), giving `K_ref = 18 <= 2^8` for `FullMerkleLog` at BOTH `logCap = 2^96` (`epsIBNum = 2046`)
--   and `logCap = 2^120` (`epsIBNum = 1895`, `19 * 2^120 / 2^256 = 152 * 2^-139`),
-- * 2-level WHIR (`M = 22`, `fold = [7, 6]`, `kappa = [15, 9]`, `residualLog = 9`, `finalLen = 518`, `2`-OOD,
--   `open-before-lam`) verified across BOTH `VInner4_2626` (row-minimal `<= 4,096`-row Step-16 fit)
--   and `VInner4_2220` (fast inner prover `39.5M` perms/step),
-- * Exact `VInner4` schedule counts (`qS`, `piLen << 1 MiB`, `hashedLen`, `nBlk`, `fsLenOK4`),
--   Step-16 2-child sponge row & `M_32 = 20` `u32` cell budgets, and `StackCommitIface` instances
--   (`iface1SP_M20_Mask126`, `iface1SP_M20_Mask92`) wired into `Lvm6Params2L.TwoLevelCert` at `2^96` & `2^120`.
import Lvm6Params2L
import Lvm6Params17
import Lvm6Format

set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast LeanVM.Parameters Lvm6.TwoLevel
open scoped NNReal ENNReal

/-! ## 1. 4-ary `32 B` Merkle & chunked `lv = 6` `FullMerkleLog` ledger (`2^96` & `2^120`) -/

/-- Merkle arity of `VInner4`. -/
def arity4 : ℕ := 4

/-- Internal 4-ary node payload: `4 * 32 B` child digests + `5 B` `hdr5` (`133 B`, odd). -/
def nodePayloadBytes4 : ℕ := 4 * 32 + 5

/-- Unsalted Keccak-f[1600] permutation count for `b` payload bytes (`rate = 136 B`, `>= 1 B` domain/pad). -/
def keccakPermsUnsalted (b : ℕ) : ℕ := (b + 1 + 135) / 136

/-- Cap depth `lv = 6` (`2^6 = 64` cap roots = `2,048 B`), chunked into `4` absorbs of `16` roots (`512 B`). -/
def capLog4 : ℕ := 6
def capRoots4 : ℕ := 2 ^ capLog4
def capChunkRoots4 : ℕ := 16
def capChunkCount4 : ℕ := capRoots4 / capChunkRoots4
def capChunkQueryBytes4 : ℕ := 32 + 32 * capChunkRoots4

/-- Exact 4-ary Merkle and cap-chunk geometry checks. -/
theorem geom4_ok :
    nodePayloadBytes4 = 133 ∧ nodePayloadBytes4 ≤ 135 ∧
    keccakPermsUnsalted nodePayloadBytes4 = 1 ∧
    nodePayloadBytes4 % 2 = 1 ∧
    capRoots4 = 64 ∧ capChunkCount4 = 4 ∧ capChunkQueryBytes4 = 544 := by
  decide

/-- Structured 32-byte reference offsets (`K_ref = 18 <= 256 = 2^8`) for a query of length `n`:
* `0`: FS previous state `st`, continuation draw, 4-ary child 0;
* `32, 64, 96`: 4-ary children `1, 2, 3`, and cap-chunk roots `0, 1, 2`;
* `128 .. 512` (step `32`): remaining cap-chunk roots `3 .. 15` in every `544 B` chunk absorb;
* `n - 40`: `lv = 0` cap digest immediately before an 8-byte `.G` nonce. -/
def refOffsets4Ary (n : ℕ) : List ℕ :=
  [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480, 512, n - 40]

/-- Exact reference count `K_ref = 18 <= 2^8`. -/
def kRef4Ary : ℕ := 18

theorem refOffsets4Ary_length (n : ℕ) : (refOffsets4Ary n).length = kRef4Ary := rfl

theorem kRef4Ary_le_256 : kRef4Ary ≤ 2 ^ 8 := by decide

theorem refOffsets4Ary_covers_4ary (n : ℕ) :
    0 ∈ refOffsets4Ary n ∧ 32 ∈ refOffsets4Ary n ∧
    64 ∈ refOffsets4Ary n ∧ 96 ∈ refOffsets4Ary n := by
  simp [refOffsets4Ary]

theorem refOffsets4Ary_covers_capChunk (n : ℕ) :
    ∀ i < capChunkRoots4, 32 * (i + 1) ∈ refOffsets4Ary n := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp [refOffsets4Ary]
  | _ + 16 => simp [capChunkRoots4] at hi

/-- Units of `2^-139` charged to `fullBadCount4 / 2^256 = (1 + 18) * logCap / 2^256`:
* at `logCap = 2^96`: `19 * 2^96 / 2^256 < 1 * 2^-139` (`1` unit -> `epsIBNum = 2046`),
* at `logCap = 2^120`: `19 * 2^120 / 2^256 = 152 * 2^-139` (`152` units -> `epsIBNum = 1895`). -/
def fullBadUnits4_96  : ℕ := 1
def epsIBNum4_96      : ℕ := 2046
def fullBadUnits4_120 : ℕ := 152
def epsIBNum4_120     : ℕ := 1895

/-- Exact integer ledger checks (`epsIBNum + fullBadUnits + 1 (BadOff) <= 2048 = 2^-128 / 2^-139`). -/
theorem fullBad_arith_ok :
    (1 + kRef4Ary) * 2 ^ 96 ≤ fullBadUnits4_96 * 2 ^ (256 - 139) ∧
    (1 + kRef4Ary) * 2 ^ 120 = fullBadUnits4_120 * 2 ^ (256 - 139) ∧
    epsIBNum4_96 + fullBadUnits4_96 + 1 ≤ 2048 ∧
    epsIBNum4_120 + fullBadUnits4_120 + 1 ≤ 2048 ∧
    epsIBNum4_120 ≤ epsIBNum4_96 := by
  decide

/-- Total error ledger in `ℝ≥0` for `VInner4` at `logCap = 2^96`: `ε_IB + ε_FullBad + ε_BadOff <= 2^-128`. -/
theorem ledger_total4_96 :
    (epsIBNum4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
      (fullBadUnits4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
      (1 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [← NNReal.coe_le_coe]; unfold epsIBNum4_96 fullBadUnits4_96; push_cast; norm_num

/-- Total error ledger in `ℝ≥0` for `VInner4` at `logCap = 2^120`: `ε_IB + ε_FullBad + ε_BadOff <= 2^-128`. -/
theorem ledger_total4_120 :
    (epsIBNum4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
      (fullBadUnits4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
      (1 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [← NNReal.coe_le_coe]; unfold epsIBNum4_120 fullBadUnits4_120; push_cast; norm_num

/-! ## 2. Exact 2-level `4`-ary `lv = 6` WHIR checker (`2^96` & `2^120`, `2`-OOD, `open-before-lam`) -/

/-- Exact admission predicate for `ε_IB = epsNum * 2^-139 = (epsNum / 2048) * 2^-128`:
a group with escape count `c / |E|` after a `g`-bit grind passes iff `2048 * c <= epsNum * 2^g`. -/
def admits4 (c g epsNum : ℕ) : Bool := decide (2048 * c ≤ epsNum * 2 ^ g)

/-- Fold escape budget out of `|E|` at grind `g` for ceiling `epsNum * 2^-139`. -/
def foldBudget4 (g epsNum : ℕ) : ℕ := epsNum * 2 ^ g / 2048

/-- Every fold round of a level passes `Lvm6.Params17.foldRoundOK` at `foldBudget4 g epsNum`. -/
def levelRoundsOK4 (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g epsNum : ℕ) : Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi =>
      Lvm6.Params17.foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1
        (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget4 g epsNum)

/-- Johnson list bound `ℓ(Aend - k, d)` at the start of a level. -/
def listOf4 (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : ℕ :=
  Lvm6.Params17.jl (Lvm6.Params17.roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1)
    (Lvm6.Params17.roundD lv.1 lv.2.2.1)

/-- `2`-OOD escape check (two independent OOD points in `E^μ` with `g`-bit grind):
`2048 * C(ℓ, 2) * μ^2 <= epsNum * 2^g * |E|`. -/
def ood2OK4 (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (gOod epsNum : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := Lvm6.Params17.roundN κ R; let d := Lvm6.Params17.roundD κ k; let ℓ := Lvm6.Params17.jl n A0 d
  decide (n * d < A0 * A0) &&
    decide (2048 * (ℓ * (ℓ - 1) / 2) * (κ + k) ^ 2 ≤ epsNum * 2 ^ gOod * Lvm6.Params17.qE)

/-- `open-before-lam` query escape check: `(Aend - 1)^w / n^w * 2^-g <= epsNum * 2^-139`. -/
def queryMsgOK4 (κ R Aend w g epsNum : ℕ) : Bool :=
  let n := Lvm6.Params17.roundN κ R
  decide (2048 * (Aend - 1) ^ w * Lvm6.Params17.qE ≤ epsNum * 2 ^ g * n ^ w)

/-- Exact query minimality check: `w` passes and `w - 1` fails. -/
def queryOK4 (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w g epsNum : ℕ) : Bool :=
  queryMsgOK4 lv.1 lv.2.1 lv.2.2.2.1 w g epsNum &&
    decide (w ≤ Lvm6.Params17.roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOK4 lv.1 lv.2.1 lv.2.2.2.1 (w - 1) g epsNum)

/-- Complete 2-level 4-ary `lv = 6` WHIR parameter bundle for `VInner4`. -/
structure Whir4Params where
  stackLog    : ℕ
  residualLog : ℕ
  leaf0Lanes  : ℕ
  stackedJ0   : ℕ
  ringSwNum   : ℕ
  levels      : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))
  logCaps     : List ℕ
  queries     : List ℕ
  foldGrind   : List ℕ
  oodGrind    : List ℕ
  queryGrind  : List ℕ
  batchGrind  : ℕ
  lamGrind    : ℕ

/-- Complete 2-level 4-ary WHIR admissibility check at error ceiling `epsNum * 2^-139`:
checks ladder dimensions (`κ₀ + f₀ = M`, `κ₁ + f₁ = κ₀`, `κ₁ = residualLog ≤ 9`),
4-ary even-depth condition `(ht - lv) % 2 = 0` with `lv = 6`, every `foldRoundOK`,
`2`-OOD, `open-before-lam` query minimality, L0 batching `(J₀ + rs - 1) * ℓ₀`, and
L0->L1 combination `(w₀ + 2) * ℓ₁`. -/
def whirOK4 (p : Whir4Params) (epsNum : ℕ) : Bool :=
  match p.levels with
  | [l0, l1] =>
    let ht0 := l0.1 + l0.2.1; let ht1 := l1.1 + l1.2.1
    let lv0 := p.logCaps.getD 0 0; let lv1 := p.logCaps.getD 1 0
    let q0  := p.queries.getD 0 0; let q1  := p.queries.getD 1 0
    let ℓ0  := listOf4 l0; let ℓ1 := listOf4 l1
    decide (l0.1 + l0.2.2.1 = p.stackLog) &&
    decide (l1.1 + l1.2.2.1 = l0.1) &&
    decide (l1.1 = p.residualLog) &&
    decide (p.residualLog ≤ 9) &&
    decide (p.leaf0Lanes ≤ 2 ^ l0.2.2.1) &&
    decide (lv0 = 6 ∧ lv1 = 6) &&
    decide (lv0 < ht0 ∧ lv1 < ht1) &&
    decide ((ht0 - lv0) % 2 = 0 ∧ (ht1 - lv1) % 2 = 0) &&
    levelRoundsOK4 l0 (p.foldGrind.getD 0 0) epsNum &&
    levelRoundsOK4 l1 (p.foldGrind.getD 1 0) epsNum &&
    ood2OK4 l0 (p.oodGrind.getD 0 0) epsNum &&
    ood2OK4 l1 (p.oodGrind.getD 1 0) epsNum &&
    queryOK4 l0 q0 (p.queryGrind.getD 0 0) epsNum &&
    queryOK4 l1 q1 (p.queryGrind.getD 1 0) epsNum &&
    admits4 ((p.stackedJ0 + p.ringSwNum - 1) * ℓ0) p.batchGrind epsNum &&
    admits4 ((q0 + 2) * ℓ1) p.lamGrind epsNum
  | _ => false

/-- **Row-minimal `VInner4_2626` (`M = 22`, `fold = [7, 6]`, `ht = [26, 26]`, `lv = [6, 6]`, `path4 = [10, 10]`,
`q = [19, 13]`, `L0 = 88 u64 = 704 B`, `L1 = 64 E2 = 1024 B`)**: fits `Copy 0 (b=1) + Copy 1 (b=0)`
inside a single `4,096`-row (`κs = 12`) Step-16 sponge (`4,083 <= 4,096` with static `Lvm6QSig`!). -/
def whir4_2626 : Whir4Params where
  stackLog    := 22
  residualLog := 9
  leaf0Lanes  := 88
  stackedJ0   := 64
  ringSwNum   := 4
  levels := [
    (15, 11, 7, 1494910, [
      (150, 405059, 1492537), (150, 405059, 1492537), (150, 405059, 1492538),
      (150, 405059, 1492539), (150, 405059, 1492540), (150, 405059, 1492541),
      (150, 405059, 1492541)]),
    (9, 17, 6, 195579, [
      (48, 144976, 195117), (48, 144976, 195118), (48, 144976, 195119),
      (48, 144976, 195120), (48, 144984, 195121), (48, 144984, 195122)])]
  logCaps    := [6, 6]
  queries    := [19, 13]
  foldGrind  := [16, 16]
  oodGrind   := [0, 0]
  queryGrind := [24, 20]
  batchGrind := 18
  lamGrind   := 17

/-- **Fast-prover `VInner4_2220` (`M = 22`, `fold = [7, 6]`, `ht = [22, 20]`, `lv = [6, 6]`, `path4 = [8, 7]`,
`q = [30, 20]`, `L0 = 112 u64 = 896 B`, `L1 = 64 E2 = 1024 B`)**: only `39.5M` inner Merkle perms/step
(`592M` across Steps `1..15`), self-closed at `κs = 12` (`2,833 <= 4,096`). -/
def whir4_2220 : Whir4Params where
  stackLog    := 22
  residualLog := 9
  leaf0Lanes  := 112
  stackedJ0   := 64
  ringSwNum   := 4
  levels := [
    (15, 7, 7, 372940, [
      (300, 260695, 370800), (300, 260815, 370800), (300, 260935, 370800),
      (300, 261055, 370800), (300, 261175, 370800), (300, 261295, 370800),
      (300, 261415, 370800)]),
    (9, 11, 6, 24174, [
      (300, 132849, 23315), (300, 132999, 23315), (300, 133149, 23315),
      (300, 133299, 23315), (300, 133449, 23315), (300, 133599, 23315)])]
  logCaps    := [6, 6]
  queries    := [30, 20]
  foldGrind  := [16, 16]
  oodGrind   := [0, 0]
  queryGrind := [24, 20]
  batchGrind := 17
  lamGrind   := 15

/-- Non-WHIR sumcheck / Keccak / typed groups of `VInner4` (same exact degrees & grinds as `P17`,
bus-free since `lv = 6` uses chunked cap absorbs + inline selection). -/
def groupsInner4 : List (ℕ × ℕ) :=
  [(17, 5), (1, 1), (6, 3), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2),
   (1, 1), (8, 4), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (2, 2),
   (1, 1), (2, 2), (3, 2), (8, 4), (2, 2), (1, 1), (45, 6), (2, 2)]

def groupsOK4 (epsNum : ℕ) : Bool := groupsInner4.all fun cg => admits4 cg.1 cg.2 epsNum

theorem whir_ok_2626_120 : whirOK4 whir4_2626 epsIBNum4_120 = true := by decide +kernel
theorem whir_ok_2626_96  : whirOK4 whir4_2626 epsIBNum4_96  = true := by decide +kernel
theorem whir_ok_2220_120 : whirOK4 whir4_2220 epsIBNum4_120 = true := by decide +kernel
theorem whir_ok_2220_96  : whirOK4 whir4_2220 epsIBNum4_96  = true := by decide +kernel
theorem groups_ok_120    : groupsOK4 epsIBNum4_120 = true := by decide +kernel
theorem groups_ok_96     : groupsOK4 epsIBNum4_96  = true := by decide +kernel

/-- Exact Johnson list bounds for both `VInner4` profiles (`ell0, ell1`). -/
theorem listBounds4_exact :
    listOf4 (whir4_2626.levels.getD 0 (0, 0, 0, 0, [])) = 2778 ∧
    listOf4 (whir4_2626.levels.getD 1 (0, 0, 0, 0, [])) = 3683 ∧
    listOf4 (whir4_2220.levels.getD 0 (0, 0, 0, 0, [])) = 883 ∧
    listOf4 (whir4_2220.levels.getD 1 (0, 0, 0, 0, [])) = 590 := by
  decide +kernel

/-! ## 3. Exact `VInner4` 4-ary chunked-cap schedule, `qS`, `piLen`, `fsLenOK`, and row/cell budgets -/

/-- One 4-ary opened WHIR level (`path4 = (ht - lv) / 2`, `3` sibling digests = `96 B` per internal step). -/
structure Lev4 where
  ht    : ℕ
  lv    : ℕ
  leafB : ℕ
  nOpen : ℕ
  fold  : ℕ
  gFold : ℕ
  gOod  : ℕ
  gQuery : ℕ
deriving Inhabited, DecidableEq, Repr

namespace Lev4
def per (l : Lev4) : ℕ := 128 / l.ht
def draws (l : Lev4) : ℕ := max 1 ((l.nOpen + l.per - 1) / l.per)
def path4 (l : Lev4) : ℕ := (l.ht - l.lv) / 2
end Lev4

/-- Schedule items for 4-ary chunked-cap `VInner4`. -/
inductive Item4
  | E (k : ℕ)
  | K (k : ℕ)
  | cap4 (i : ℕ)
  | G (g : ℕ)
  | D (k : ℕ)
  | B
  | pos (i g : ℕ)
  | open4 (i : ℕ)
deriving Inhabited, DecidableEq, Repr

def rep4 (n : ℕ) (xs : List Item4) : List Item4 := (List.replicate n xs).flatten
def rnd4 (n g : ℕ) : List Item4 := [.E n, .G g]

/-- `VInner4` shape descriptor (`b = 1` node and `b = 0` leaf schedules). -/
structure Shape4 where
  logN      : ℕ
  κ         : ℕ
  κs        : ℕ
  M         : ℕ
  lanes     : ℕ
  phiVars   : ℕ
  levels    : List Lev4
  finalLen  : ℕ
  gBatch    : ℕ
  gLam      : ℕ
  qSNode    : ℕ
  piLenNode : ℕ
  qSLeaf    : ℕ
  piLenLeaf : ℕ

namespace Shape4

def hdrLen (sh : Shape4) : ℕ := 136 + 16 * sh.phiVars

/-- §6.1: `cap4 0` (`4` chunks of `544 B`) + `2`-OOD (`M` packed 32 B draws = `2M` `E2` scalars) + `2` evals. -/
def commitPart (sh : Shape4) : List Item4 := [.cap4 0, .D sh.M, .E 2]

/-- §6.1 (sound 2-OOD): `cap4 0` (`4` chunks of `544 B`) + `2 * M` independent `E2` draws (`z₀, z₀'`) + `2` evals. -/
def commitPart2 (sh : Shape4) : List Item4 := [.cap4 0, .D (2 * sh.M), .E 2]

/-- §6.2: zero-midstate `16:1` packed RMFE tree GKR (`D = 24, S = 1`, `κ = 18`). -/
def treePart (sh : Shape4) : List Item4 :=
  [.K 4, .G 5, .D (sh.logN - 1), .E 8, .G 1, .E 21, .G 3, .D 4] ++
  rep4 24 ([.E 47, .G 6] ++ rep4 (sh.κ - 4) (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 8 (rnd4 2 2) ++ [.E 64]

/-- §6.3: zero-RMFE multi-segment sponge GKR (`D = 3, S = 8`, `κs = 12`) + caller + link. -/
def spongePart (sh : Shape4) : List Item4 :=
  rep4 sh.κs [.G 1] ++ [.E 25] ++
  [.G 4, .D 7, .E 1] ++
  rep4 3 (rep4 (sh.κs + 3) (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 8 (rnd4 2 2) ++ [.E 1] ++ rep4 8 (rnd4 2 2) ++ [.E 64] ++
  rep4 (sh.κs + 5) [.G 1] ++ rep4 sh.κs (rnd4 2 2) ++ [.E 4]

/-- §6.4: typed phases (no relayout, bus-free). -/
def typedPart : List Item4 :=
  rep4 20 [.G 1] ++ rep4 20 (rnd4 2 2) ++ rnd4 3 2 ++ rep4 21 (rnd4 2 2) ++
  [.E 4, .E 4] ++ rep4 2 [.G 1] ++ rnd4 44 6

/-- §6.5: ring-switching + L0 batching (`D 32` for node 2-batch, `D 16` for leaf 1-batch). -/
def ringPart (sh : Shape4) (isNode : Bool) : List Item4 :=
  [.B, .G sh.gBatch, .D (if isNode then 32 else 16)]

/-- §6.6: 2-level 4-ary `lv = 6` WHIR opening (`2`-OOD, `.B` flush before `.cap4 1`, `open-before-lam`). -/
def openPart (sh : Shape4) : List Item4 :=
  let l0 := sh.levels.getD 0 default
  let l1 := sh.levels.getD 1 default
  let nu1 := sh.M - l0.fold
  rep4 l0.fold [.E 4, .G l0.gFold, .D 1] ++
    [.E l0.fold, .B, .cap4 1, .D nu1, .E 2, .pos 0 l0.gQuery, .G sh.gLam, .open4 0] ++
  rep4 l1.fold [.E 4, .G l1.gFold, .D 1] ++
    [.E sh.finalLen, .B, .pos 1 l1.gQuery, .open4 1]

/-- §6.6 (sound 2-OOD + L1 final sumcheck): `2 * nu1` independent L0->L1 OOD draws (`z, z'`), `pos 0 -> G lam -> open4 0`,
and `nu1 - l1.fold` (`9`) terminal sumcheck rounds `rep4 tail (rnd4 2 2)` matching `chkE 2 9` & `finGen4`. -/
def openPart2 (sh : Shape4) : List Item4 :=
  let l0 := sh.levels.getD 0 default
  let l1 := sh.levels.getD 1 default
  let nu1 := sh.M - l0.fold
  let tail := nu1 - l1.fold
  rep4 l0.fold [.E 4, .G l0.gFold, .D 1] ++
    [.E l0.fold, .B, .cap4 1, .D (2 * nu1), .E 2, .pos 0 l0.gQuery, .G sh.gLam, .open4 0] ++
  rep4 l1.fold [.E 4, .G l1.gFold, .D 1] ++
    [.E sh.finalLen, .B, .pos 1 l1.gQuery, .open4 1] ++
  rep4 tail (rnd4 2 2)

/-- Full schedule for node mode (`b = 1`) or leaf mode (`b = 0`). -/
def sched (sh : Shape4) (isNode : Bool) : List Item4 :=
  if isNode then
    sh.commitPart ++ sh.treePart ++ sh.spongePart ++ typedPart ++ sh.ringPart true ++ sh.openPart
  else
    sh.commitPart ++ sh.treePart ++ sh.ringPart false ++ sh.openPart

/-- Proof body bytes of a 4-ary item (`open4` carries `leafB + 3 * 32 * path4` bytes per opening). -/
def bytesI4 (L : List Lev4) : Item4 → ℕ
  | .E k     => 16 * k
  | .K k     => 8 * k
  | .cap4 i  => 32 * 2 ^ (L.getD i default).lv
  | .G _     => 8
  | .D _     => 0
  | .B       => 0
  | .pos _ _ => 8
  | .open4 i =>
    let l := L.getD i default
    l.nOpen * (l.leafB + 3 * 32 * l.path4)

/-- Oracle query count of a 4-ary item (`cap4` asks 4 chunk queries; `open4` asks `nOpen * (1 + path4)`). -/
def queriesI4 (L : List Lev4) : Item4 → ℕ
  | .E _     => 0
  | .K _     => 0
  | .cap4 _  => capChunkCount4
  | .G _     => 1
  | .D k     => k
  | .B       => 1
  | .pos i _ => (L.getD i default).draws
  | .open4 i =>
    let l := L.getD i default
    l.nOpen * (1 + l.path4)

/-- Chain query lengths (excluding Merkle queries), tracking absorb buffer `b`. -/
def chainLensAux4 (L : List Lev4) : List Item4 → ℕ → List ℕ
  | [], _ => []
  | .E k :: r, b => chainLensAux4 L r (b + 16 * k)
  | .K k :: r, b => chainLensAux4 L r (b + 8 * k)
  | .cap4 _ :: r, b => (32 + b + 32 * capChunkRoots4) :: List.replicate (capChunkCount4 - 1) capChunkQueryBytes4 ++ chainLensAux4 L r 0
  | .G _ :: r, b => (32 + b + 8) :: chainLensAux4 L r 0
  | .D 0 :: r, b => chainLensAux4 L r b
  | .D (k + 1) :: r, b => (32 + b) :: List.replicate k 32 ++ chainLensAux4 L r 0
  | .B :: r, b => (32 + b) :: chainLensAux4 L r 0
  | .pos i _ :: r, b => (32 + b + 8) :: List.replicate ((L.getD i default).draws - 1) 32 ++ chainLensAux4 L r 0
  | .open4 _ :: r, b => chainLensAux4 L r b

/-- Verifies that every `.cap4` item starts with empty absorb buffer (`buf = 0`), ensuring every
cap-chunk query has exact length `544 B` and aligns all 16 cap roots to `refOffsets4Ary`. -/
def capBufAlignedAux4 : List Item4 → ℕ → Bool
  | [], _ => true
  | .E k :: r, b => capBufAlignedAux4 r (b + 16 * k)
  | .K k :: r, b => capBufAlignedAux4 r (b + 8 * k)
  | .cap4 _ :: r, b => (b == 0) && capBufAlignedAux4 r 0
  | .G _ :: r, _ => capBufAlignedAux4 r 0
  | .D 0 :: r, b => capBufAlignedAux4 r b
  | .D (_ + 1) :: r, _ => capBufAlignedAux4 r 0
  | .B :: r, _ => capBufAlignedAux4 r 0
  | .pos _ _ :: r, _ => capBufAlignedAux4 r 0
  | .open4 _ :: r, b => capBufAlignedAux4 r b

/-- Merkle query lengths emitted by a schedule (`leafB` and `133 B` 4-ary internal nodes). -/
def merkleLens4 (L : List Lev4) : List Item4 → List ℕ
  | [] => []
  | .open4 i :: r =>
    let l := L.getD i default
    (List.replicate l.nOpen (l.leafB :: List.replicate l.path4 nodePayloadBytes4)).flatten ++ merkleLens4 L r
  | _ :: r => merkleLens4 L r

/-- All oracle query lengths including `q0` (`7 B`) and `seed` (`32 + hdrLen`). -/
def allQueryLens (sh : Shape4) (isNode : Bool) : List ℕ :=
  let s := sh.sched isNode
  7 :: (32 + sh.hdrLen) :: chainLensAux4 sh.levels s 0 ++ merkleLens4 sh.levels s

def qSOf (sh : Shape4) (isNode : Bool) : ℕ :=
  2 + ((sh.sched isNode).map (queriesI4 sh.levels)).sum

def bodyLen (sh : Shape4) (isNode : Bool) : ℕ :=
  ((sh.sched isNode).map (bytesI4 sh.levels)).sum

def piLenOf (sh : Shape4) (isNode : Bool) : ℕ := sh.hdrLen + sh.bodyLen isNode

/-- Exact `traceDigest` byte length hashed by Keccak-256: `1 + Σ (40 + q.len)`. -/
def hashedLen (sh : Shape4) (isNode : Bool) : ℕ :=
  1 + ((sh.allQueryLens isNode).map (· + 40)).sum

/-- Exact Keccak-256 sponge block count of `traceDigest`: `hashedLen / 136 + 1`. -/
def nBlk (sh : Shape4) (isNode : Bool) : ℕ := sh.hashedLen isNode / 136 + 1

/-- Maximum single oracle query length in the schedule. -/
def maxQueryLen (sh : Shape4) (isNode : Bool) : ℕ :=
  (sh.allQueryLens isNode).foldl max 0

/-- 4-ary length separation rule (`fsLenOK4`): every `.cap4` starts with `buf = 0`, no chain query
has length `133` or any leaf width, no leaf width equals `133`, and every query fits `queryCap = 2^20`. -/
def fsLenOK4 (sh : Shape4) (isNode : Bool) : Bool :=
  let s := sh.sched isNode
  let cqs := 7 :: (32 + sh.hdrLen) :: chainLensAux4 sh.levels s 0
  capBufAlignedAux4 s 0 &&
  cqs.all (fun n => n != nodePayloadBytes4 &&
    sh.levels.all (fun l => n != l.leafB) && decide (n ≤ RecursionFast.queryCap)) &&
  sh.levels.all (fun l => l.leafB != nodePayloadBytes4 && decide (l.leafB ≤ RecursionFast.queryCap))

/-- Unsalted inner Merkle Keccak permutations for one proof of `sh`. -/
def innerMerklePerms (sh : Shape4) : ℕ :=
  (sh.levels.map fun l =>
    2 ^ l.ht * keccakPermsUnsalted l.leafB + (2 ^ l.ht - 2 ^ l.lv) / 3).sum

end Shape4

/-- **Row-minimal `PInner4_2626` shape** (`ht = [26, 26]`, `lv = [6, 6]`, `q = [19, 13]`, `L0 = 704 B`, `L1 = 1024 B`). -/
def PInner4_2626 : Shape4 where
  logN      := 17
  κ         := 18
  κs        := 12
  M         := 22
  lanes     := 88
  phiVars   := 43
  levels    := [⟨26, 6, 704, 19, 7, 16, 0, 24⟩, ⟨26, 6, 1024, 13, 6, 16, 0, 20⟩]
  finalLen  := 518
  gBatch    := 18
  gLam      := 17
  qSNode    := 1361
  piLenNode := 130840
  qSLeaf    := 1134
  piLenLeaf := 121432

/-- **Fast-prover `PInner4_2220` shape** (`ht = [22, 20]`, `lv = [6, 6]`, `q = [30, 20]`, `L0 = 896 B`, `L1 = 1024 B`). -/
def PInner4_2220 : Shape4 where
  logN      := 17
  κ         := 18
  κs        := 12
  M         := 22
  lanes     := 112
  phiVars   := 43
  levels    := [⟨22, 6, 896, 30, 7, 16, 0, 24⟩, ⟨20, 6, 1024, 20, 6, 16, 0, 20⟩]
  finalLen  := 518
  gBatch    := 17
  gLam      := 15
  qSNode    := 1440
  piLenNode := 157272
  qSLeaf    := 1213
  piLenLeaf := 147864

/-- Static `Lvm6QSig` Keccak rows per child signature (`399` WOTS + `32` wotsLeaf + `16` sigRoot + `2` stmt). -/
def sigRowsStatic : ℕ := 399 + 32 + 16 + 2

/-- Dual-signature inner node overhead (`σ'` + `σ_leaf`, matching `place17`: `864 + 48 = 912`). -/
def sigRowsInnerDual : ℕ := 864 + 48

/-- Dynamically packed WOTS (`256` steps at `>99.99%` + `32` + `16` + `2 = 306` rows/copy). -/
def sigRowsPackedWots : ℕ := 256 + 32 + 16 + 2

/-- Exact kernel-checked counts, proof size (`<< 1 MiB`), `fsLenOK4`, and `4,096`-row Step-16 budget for `PInner4_2626`. -/
theorem PInner4_2626_counts_ok :
    PInner4_2626.qSOf true = PInner4_2626.qSNode ∧
    PInner4_2626.piLenOf true = PInner4_2626.piLenNode ∧
    PInner4_2626.piLenNode < 2 ^ 20 ∧
    PInner4_2626.hashedLen true = 229384 ∧
    PInner4_2626.nBlk true = 1687 ∧
    PInner4_2626.maxQueryLen true = 8320 ∧
    PInner4_2626.fsLenOK4 true = true ∧
    PInner4_2626.qSOf false = PInner4_2626.qSLeaf ∧
    PInner4_2626.piLenOf false = PInner4_2626.piLenLeaf ∧
    PInner4_2626.piLenLeaf < 2 ^ 20 ∧
    PInner4_2626.hashedLen false = 203632 ∧
    PInner4_2626.nBlk false = 1498 ∧
    PInner4_2626.maxQueryLen false = 8320 ∧
    PInner4_2626.fsLenOK4 false = true := by
  decide +kernel

/-- Exact Step-16 2-child sponge row budgets for `PInner4_2626`:
* Copy 0 (`b = 1` node) + Copy 1 (`b = 0` leaf) with static `Lvm6QSig`: `2,136 + 1,947 = 4,083 <= 4,096` (`κs = 12`!),
* Two identical unified Copy 0 runs with packed WOTS: `2 * (1,687 + 306) = 3,986 <= 4,096`,
* Inner Steps `2..15` self-closure (`σ'` + `σ_leaf`): `1,687 + 912 = 2,599 <= 4,096` (`κs = 12`). -/
theorem PInner4_2626_row_budgets :
    (PInner4_2626.nBlk true + sigRowsStatic) + (PInner4_2626.nBlk false + sigRowsStatic) = 4083 ∧
    (PInner4_2626.nBlk true + sigRowsStatic) + (PInner4_2626.nBlk false + sigRowsStatic) ≤ 4096 ∧
    2 * (PInner4_2626.nBlk true + sigRowsPackedWots) = 3986 ∧
    2 * (PInner4_2626.nBlk true + sigRowsPackedWots) ≤ 4096 ∧
    PInner4_2626.nBlk true + sigRowsInnerDual = 2599 ∧
    PInner4_2626.nBlk true + sigRowsInnerDual ≤ 4096 := by
  decide +kernel

/-- Exact kernel-checked counts, proof size (`<< 1 MiB`), `fsLenOK4`, and fast inner prover perm bound for `PInner4_2220`. -/
theorem PInner4_2220_counts_ok :
    PInner4_2220.qSOf true = PInner4_2220.qSNode ∧
    PInner4_2220.piLenOf true = PInner4_2220.piLenNode ∧
    PInner4_2220.piLenNode < 2 ^ 20 ∧
    PInner4_2220.hashedLen true = 261228 ∧
    PInner4_2220.nBlk true = 1921 ∧
    PInner4_2220.maxQueryLen true = 8320 ∧
    PInner4_2220.fsLenOK4 true = true ∧
    PInner4_2220.qSOf false = PInner4_2220.qSLeaf ∧
    PInner4_2220.piLenOf false = PInner4_2220.piLenLeaf ∧
    PInner4_2220.piLenLeaf < 2 ^ 20 ∧
    PInner4_2220.hashedLen false = 235476 ∧
    PInner4_2220.nBlk false = 1732 ∧
    PInner4_2220.maxQueryLen false = 8320 ∧
    PInner4_2220.fsLenOK4 false = true ∧
    PInner4_2220.nBlk true + sigRowsInnerDual = 2833 ∧
    PInner4_2220.nBlk true + sigRowsInnerDual ≤ 4096 ∧
    (PInner4_2220.nBlk true + sigRowsStatic) + (PInner4_2220.nBlk false + sigRowsStatic) = 4551 ∧
    (PInner4_2220.nBlk true + sigRowsStatic) + (PInner4_2220.nBlk false + sigRowsStatic) ≤ 8192 ∧
    PInner4_2220.innerMerklePerms = 39496320 ∧
    15 * PInner4_2220.innerMerklePerms ≤ 600000000 := by
  decide +kernel

/-- Exact Step-16 `M_32 = 20` `u32` cell budget for `Copy 0 (Pure4) + Copy 1 (Leaf4)` inside a single
`κs = 12` (`4,096`-row) `S = 1, D = 24` sponge + `SPONGE-Y-ALIAS` (`Y = 0`):
* `SP` (`25` `K`-lanes = `50 u32/row * 4,096`) = `204,800 u32`
* `Y` (`SPONGE-Y-ALIAS`) = `0 u32`
* `STREAM` (`2^14 u64` Copy 0 + `2^15 u64` Copy 1 = `49,152 u64` = `98,304 u32`, aligned powers of two,
  covering `939 * 17 = 15,963 <= 16,384` Copy 0 + `1,580 * 17 = 26,860 <= 32,768` Copy 1 + both `σ` signatures!)
* `X` (`17 * 2^10 u64`) = `34,816 u32`
* `W` (`32,768 u32` bit-plane bank, holding `8 <= 32` bit planes across Copy 0 & Copy 1!) = `32,768 u32`
* Leaves `1,032,192 - 370,688 = 661,504 u32` (`330,752 u64` = `5,168` pages of 64 `u64`) for `com0 + com1`! -/
def step16_spU32     : ℕ := 50 * 4096
def step16_yU32      : ℕ := 0
def step16_streamU32 : ℕ := 2 * (2 ^ 14 + 2 ^ 15)
def step16_xU32      : ℕ := 34816
def step16_wU32      : ℕ := 32768
def step16_comBothU32 : ℕ := 640000
def step16_totalU32  : ℕ :=
  step16_spU32 + step16_yU32 + step16_streamU32 + step16_xU32 + step16_wU32 + step16_comBothU32

theorem step16_m20_mask126_fit :
    step16_totalU32 = 1010688 ∧
    step16_totalU32 ≤ 126 * 2 ^ 13 ∧
    126 * 2 ^ 13 - step16_totalU32 = 21504 := by
  decide

/-- **Exact measured `Static-449` Step-16 `u32` cell audit** (from concrete `mkLayI` layouts `layLeaf4` & `layPure4`,
`B = 64`-word `com` pages excluding `0/1` `auxBool` bit-planes packed into `W = 32,768 u32`):
* `com0 (Leaf4_Static449)` = `3,574` pages = `228,736 u64` = `457,472 u32` (`blkW = 213,993 u64`, `4` bit planes in `W`);
* `com1 (Pure4_Static449)` = `2,562` pages = `163,968 u64` = `327,936 u32` (`blkW = 149,225 u64`, `5` bit planes in `W`);
* Combined `com0 + com1` = `6,136` pages = `392,704 u64` = `785,408 u32`, `4 + 5 = 9 <= 32` `W` bit planes;
* Aligned `STREAM` (`2^15 u64` Copy 0 since `970 * 17 = 16,490 > 2^14` + `2^15 u64` Copy 1) = `131,072 u32`;
* Fixed (`SP + Y + STREAM + X + W`) = `403,456 u32` (`370,688 u32` if Copy 0 `STREAM` is packed);
* **Total = `1,188,864 u32`**: exceeds `M_32 = 20` `Mask126` (`1,032,192 u32`) by `+156,672 u32` (`+1,224` pages),
  and fits comfortably in `M_32 = 21, l0Fold = 8` `Mask146` (`1,196,032 u32`) or `Mask158` (`1,294,336 u32`, `632 B` `5p` L0,
  `+105,472 u32` spare) — or requires `-156,672 u32` circuit `com` shrinkage in Milestone B3-3 to reach `Mask126`. -/
def step16_static449_com0U32    : ℕ := 3574 * 128
def step16_static449_com1U32    : ℕ := 2562 * 128
def step16_static449_streamU32  : ℕ := 2 * (2 ^ 15 + 2 ^ 15)
def step16_static449_totalU32   : ℕ :=
  step16_spU32 + step16_yU32 + step16_static449_streamU32 + step16_xU32 + step16_wU32 +
    step16_static449_com0U32 + step16_static449_com1U32

theorem step16_static449_com_audit :
    step16_static449_com0U32 = 457472 ∧
    step16_static449_com1U32 = 327936 ∧
    step16_static449_com0U32 + step16_static449_com1U32 = 785408 ∧
    step16_static449_totalU32 = 1188864 ∧
    step16_static449_totalU32 - 126 * 2 ^ 13 = 156672 ∧
    step16_static449_totalU32 ≤ 146 * 2 ^ 13 ∧
    step16_static449_totalU32 ≤ 158 * 2 ^ 13 ∧
    158 * 2 ^ 13 - step16_static449_totalU32 = 105472 := by
  decide

/-- **Exact measured Milestone B3-4b Commit 1 2-child `Static-449` Step-16 `u32` cell audit** (from concrete
`mkLayI` `comLog = 19` fixpoint layouts `layLeaf4` & 2-child `layPure4`, taking the exact union of all
`rowsKG`-referenced and block-allocated `B = 64`-word `com` pages excluding `0/1` `auxBool` pages packed
into `W = 32,768 u32`):
* `com0 (Leaf4, b = 0, comLog = 19)` = `3,615` non-bool pages = `231,360 u64` = `462,720 u32`
  (`blkW = 214,703 u64`, `3,469` blk pages, `2,295` `auxBool` pages across `4` `W` bit planes `[4,5,6,7]`);
* `com1 (2-child Pure4, b ∈ {1, 2}, comLog = 19)` = `2,888` non-bool pages = `184,832 u64` = `369,664 u32`
  (`blkW = 168,914 u64`, `2,756` blk pages, `2,290` `auxBool` pages across `5` `W` bit planes `[2,3,4,5,6]`);
* Combined `com0 + com1` = `6,503` pages = `416,192 u64` = `832,384 u32`, `4 + 5 = 9 <= 32` `W` bit planes;
* Fixed Step-16 cells (`SP 204,800 + Y 0 + aligned STREAM 131,072 + X 34,816 + W 32,768`) = `403,456 u32`;
* **Grand Total = `1,235,840 u32` (`9,655` active `B = 64` pages)** — fits ZERO-compression inside
  `1SP-M21-[8,5]-Mask160` (`640 B` `5p` salted Keccak L0, tag `645 B`, `160 * 8,192 = 1,310,720 u32`,
  **`+74,880 u32` = `+585` spare pages!**), AND also fits `Mask152` (`608 B` `5p` L0, `+9,344 u32` spare)
  and tightest `Mask151` (`604 B` `5p` L0, `+1,152 u32` spare)! -/
def step16_static449_2child_com0U32  : ℕ := 3615 * 128
def step16_static449_2child_com1U32  : ℕ := 2888 * 128
def step16_static449_2child_fixedU32 : ℕ :=
  step16_spU32 + step16_yU32 + step16_static449_streamU32 + step16_xU32 + step16_wU32
def step16_static449_2child_totalU32 : ℕ :=
  step16_static449_2child_fixedU32 + step16_static449_2child_com0U32 + step16_static449_2child_com1U32

theorem step16_static449_2child_com_audit :
    step16_static449_2child_com0U32 = 462720 ∧
    step16_static449_2child_com1U32 = 369664 ∧
    step16_static449_2child_com0U32 + step16_static449_2child_com1U32 = 832384 ∧
    step16_static449_2child_fixedU32 = 403456 ∧
    step16_static449_2child_totalU32 = 1235840 ∧
    step16_static449_2child_totalU32 ≤ 151 * 2 ^ 13 ∧
    step16_static449_2child_totalU32 ≤ 152 * 2 ^ 13 ∧
    step16_static449_2child_totalU32 ≤ 160 * 2 ^ 13 ∧
    160 * 2 ^ 13 - step16_static449_2child_totalU32 = 74880 ∧
    4 + 5 ≤ 32 := by
  decide

/-- Inner `M = 22` stack fit at REAL `κs = 12` (`4,096` rows):
* `VInner4_2220` (`112` `K`-lanes `896 B` L0, `S = 8, D = 3`): `3,625,984 <= 3,670,016 u64`,
* `VInner4_2422` (`86` `K`-lanes `688 B` L0, `S = 4, D = 6, Y = 0` `SPONGE-Y-ALIAS`): `2,789,696 <= 2,818,048 u64`! -/
theorem inner_m22_stack_fit :
    2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10 + 2 ^ 16 + 25 * 2 ^ 12 + 2 ^ 19 = 3625984 ∧
    3625984 ≤ 112 * 2 ^ 15 ∧
    2 ^ 21 + 100 * 2 ^ 12 + 17 * 2 ^ 10 + 2 ^ 16 + 0 + 200000 = 2789696 ∧
    2789696 ≤ 86 * 2 ^ 15 := by
  decide

/-- **Word-aligned 4-ary internal Merkle node payload**: `4 * 32 = 128 B` (`16` `u64` words, `128 % 8 == 0`,
`1` Keccak permutation unsalted, `2` permutations salted). Eliminates all byte shifting in `Q_link` `STREAM`. -/
def nodePayloadBytes4W : ℕ := 128

theorem nodePayloadBytes4W_ok :
    nodePayloadBytes4W = 128 ∧ nodePayloadBytes4W % 8 = 0 ∧
    keccakPermsUnsalted nodePayloadBytes4W = 1 ∧ keccakPermsSalted nodePayloadBytes4W = 2 := by
  decide

/-- **`PT-15`-safe `VInner4_2422` (`M = 22`, `ht = [24, 22]`, `q = [24, 17]`, `L0 = 688 B` `6p`, `L1 = 1024 B` `8p`,
`S = 4, D = 6, Y = 0`):** `141.2M` unsalted / `148.2M` salted perms/step (`PT-15` 15-step max `8.20 s`, `0/100k`). -/
def whir4_2422 : Whir4Params where
  stackLog    := 22
  residualLog := 9
  leaf0Lanes  := 86
  stackedJ0   := 64
  ringSwNum   := 4
  levels := [
    (15, 9, 7, 745992, [
      (320, 428400, 745453), (320, 428400, 745453), (320, 428400, 745454),
      (320, 428400, 745455), (320, 428400, 745456), (320, 428400, 745457),
      (320, 428400, 745458)]),
    (9, 13, 6, 48327, [
      (800, 608000, 48118), (800, 608000, 48118), (800, 608000, 48119),
      (800, 608000, 48120), (800, 608000, 48121), (800, 608000, 48122)])]
  logCaps    := [6, 6]
  queries    := [24, 17]
  foldGrind  := [16, 16]
  oodGrind   := [0, 0]
  queryGrind := [22, 20]
  batchGrind := 17
  lamGrind   := 16

theorem whir_ok_2422_120 : whirOK4 whir4_2422 epsIBNum4_120 = true := by decide +kernel
theorem whir_ok_2422_96  : whirOK4 whir4_2422 epsIBNum4_96  = true := by decide +kernel

/-- **Rescued unified 4-ary `lv = 6` `Static-449` Leaf (`b = 0`) WHIR parameters (`whir4_leaf_static449`):**
`M = 21`, `fold = [7, 5]`, `κ = [14, 9]`, `residualLog = 9` (`finalLen = 517`), `ht = [22, 20]`,
`lv = [6, 6]`, `path4 = [8, 7]`, `q = [27, 20]`, `gQ = [21, 20]`, `L0 = 96 u64 = 768 B` (`Mask96`), `L1 = 32 E2 = 512 B`.
Eliminates the `[22, 22] gQ = [25, 25]` PoW catastrophe (`37.05M` vs `139.81M` P16a perms -> `0/100k PT-15`)
while keeping static `449` WOTS everywhere (`2 * 2,013 = 4,026 <= 4,096` Step-2 rows, `3,432 <= 4,096` Step-16 rows)! -/
def whir4_leaf_static449 : Whir4Params where
  stackLog    := 21
  residualLog := 9
  leaf0Lanes  := 96
  stackedJ0   := 16
  ringSwNum   := 2
  levels := [
    (14, 8, 7, 264080, [
      (512, 366173, 262699), (512, 364544, 262699), (512, 362973, 262699), (512, 361456, 262700),
      (512, 359988, 262700), (512, 358564, 262700), (512, 357182, 262700)]),
    (9, 11, 5, 24137, [
      (512, 203616, 23503), (512, 201188, 23503), (512, 199055, 23503),
      (512, 197137, 23503), (512, 195383, 23504)])]
  logCaps    := [6, 6]
  queries    := [27, 20]
  foldGrind  := [16, 16]
  oodGrind   := [0, 0]
  queryGrind := [21, 20]
  batchGrind := 16
  lamGrind   := 16

/-- **Rescued unified 4-ary `lv = 6` `Static-449` 2-child Pure-Node (`b ∈ {1, 2}`, `κs = 12`, `S = 3, D = 8`, explicit `Y`) WHIR parameters (`whir4_pure_static449`):**
Shares the exact `M = 21`, `fold = [7, 5]`, `κ = [14, 9]`, `residualLog = 9` (`finalLen = 517`), `ht = [22, 20]`,
`lv = [6, 6]`, `path4 = [8, 7]`, `q = [27, 20]`, `gQ = [21, 20]` ladder with `whir4_leaf_static449`, using
`L0 = 98 u64 = 784 B` (`98 * 2^14 = 1,605,632 u64`, holding disjoint `SP + STREAM_0/1 + Y + com0 (2^19) + com1 (2^19) + X`!) and `L1 = 32 E2 = 512 B`. -/
def whir4_pure_static449 : Whir4Params where
  stackLog    := 21
  residualLog := 9
  leaf0Lanes  := 98
  stackedJ0   := 64
  ringSwNum   := 4
  levels      := whir4_leaf_static449.levels
  logCaps     := [6, 6]
  queries     := [27, 20]
  foldGrind   := [16, 16]
  oodGrind    := [0, 0]
  queryGrind  := [21, 20]
  batchGrind  := 17
  lamGrind    := 16

abbrev whir4_leaf_t8 : Whir4Params := whir4_leaf_static449
abbrev whir4_pure_t7 : Whir4Params := whir4_pure_static449

theorem whir_ok_leaf_static449_120 : whirOK4 whir4_leaf_static449 epsIBNum4_120 = true := by decide +kernel
theorem whir_ok_leaf_static449_96  : whirOK4 whir4_leaf_static449 epsIBNum4_96  = true := by decide +kernel
theorem whir_ok_pure_static449_120 : whirOK4 whir4_pure_static449 epsIBNum4_120 = true := by decide +kernel
theorem whir_ok_pure_static449_96  : whirOK4 whir4_pure_static449 epsIBNum4_96  = true := by decide +kernel

theorem whir_ok_leaf_t8_120 : whirOK4 whir4_leaf_t8 epsIBNum4_120 = true := whir_ok_leaf_static449_120
theorem whir_ok_leaf_t8_96  : whirOK4 whir4_leaf_t8 epsIBNum4_96  = true := whir_ok_leaf_static449_96
theorem whir_ok_pure_t7_120 : whirOK4 whir4_pure_t7 epsIBNum4_120 = true := whir_ok_pure_static449_120
theorem whir_ok_pure_t7_96  : whirOK4 whir4_pure_t7 epsIBNum4_96  = true := whir_ok_pure_static449_96

/-- Word-aligned `128 B` Merkle query lengths emitted by a 4-ary schedule. -/
def Shape4.merkleLens4W (L : List Lev4) : List Item4 → List ℕ
  | [] => []
  | .open4 i :: r =>
    let l := L.getD i default
    (List.replicate l.nOpen (l.leafB :: List.replicate l.path4 nodePayloadBytes4W)).flatten ++ Shape4.merkleLens4W L r
  | _ :: r => Shape4.merkleLens4W L r

/-- Word-aligned `128 B` 4-ary length separation + `0 mod 8` alignment rule (`fsLenOK4W`). -/
def Shape4.fsLenOK4W (L : List Lev4) (hdrB : ℕ) (s : List Item4) : Bool :=
  let cqs := 7 :: (32 + hdrB) :: Shape4.chainLensAux4 L s 0
  let mqs := Shape4.merkleLens4W L s
  Shape4.capBufAlignedAux4 s 0 &&
  cqs.all (fun n => n != nodePayloadBytes4W &&
    L.all (fun l => n != l.leafB) && decide (n ≤ RecursionFast.queryCap)) &&
  L.all (fun l => l.leafB != nodePayloadBytes4W && decide (l.leafB ≤ RecursionFast.queryCap) && l.leafB % 8 == 0) &&
  (cqs.tail ++ mqs).all (fun n => n % 8 == 0)

/-- Word-aligned `Static-449` `Leaf4` (`b = 0`) shape (`M = 21`, `fold = [7, 5]`, `tail = 9`, `ht = [22, 20]`,
`q = [27, 20]`, `gQ = [21, 20]`, `L0 = 768 B` (`Mask96`), `L1 = 512 B`, `finalLen = 517`). -/
def PLeaf4_t8 : Shape4 where
  logN      := 17
  κ         := 18
  κs        := 12
  M         := 21
  lanes     := 96
  phiVars   := 43
  levels    := [⟨22, 6, 768, 27, 7, 16, 0, 21⟩, ⟨20, 6, 512, 20, 5, 16, 0, 20⟩]
  finalLen  := 517
  gBatch    := 16
  gLam      := 16
  qSNode    := 1409
  piLenNode := 136264
  qSLeaf    := 1182
  piLenLeaf := 126856

/-- Word-aligned `Static-449` `Pure4` (`b ∈ {1, 2}`, `κs = 12`, `M = 21`) levels (`fold = [7, 5]`, `tail = 9`,
`ht = [22, 20]`, `q = [27, 20]`, `gQ = [21, 20]`, `L0 = 784 B` (`98 u64` contiguous), `L1 = 512 B`). -/
def levsPure4_t7 : List Lev4 :=
  [⟨22, 6, 784, 27, 7, 16, 0, 21⟩, ⟨20, 6, 512, 20, 5, 16, 0, 20⟩]

/-- Header byte length of 2-child `Pure4` (`phiVars = 44`: 1 selector `s` + 2 `κ` + 20 `r_x` + 21 `r_y` for
`Φ_both(s, κ, r_x, r_y) = (1 + s) Φ_Pure4 + s Φ_Leaf4`): `136 + 16 * 44 = 840 B` (`32 + 840 = 872 ≡ 0 mod 8`). -/
def hdrLenPure4 : ℕ := 136 + 16 * 44

/-- §6.3 (2-child `Pure4`, `S = 3, D = 8`, `κs = 12`, explicit `Y` with ZERO aliasing):
`SP = 75 * 4,096 = 307,200 u64` + explicit `Y = 25 * 4,096 = 102,400 u64` = `409,600 u64` total,
`2` seg bits (`sl` length `7`), `8` layers of `κs + 2 = 14` eq rounds, `7`-round mid/end, and `6`-value 2-half link (`E 6`: `[Y, in, M, X_full, X_lo64, X_60_63]` for exact `split = 1596` char-2 `j < 60` exclusion). -/
def spongePartD8 (κs : ℕ) : List Item4 :=
  rep4 κs [.G 1] ++ [.E 25] ++
  [.G 4, .D 6, .E 1] ++
  rep4 8 (rep4 (κs + 2) (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 7 (rnd4 2 2) ++ [.E 1] ++ rep4 7 (rnd4 2 2) ++ [.E 64] ++
  rep4 (κs + 5) [.G 1] ++ rep4 κs (rnd4 2 2) ++ [.E 6]

/-- §6.4 (2-child `Pure4`, `Phi_two` + 44-var `Φ_both` accumulator): `ZeroQ2` (`21` vars) + `WireQ2` (`22` vars,
`vPure (E 4)`, `vLeaf (E 4)`, `rv (E 4)`) + `QAcc_both` (`s*, κ0, κ1` + degree-44 line `rnd4 45 6`, `44 * 2^5 = 1,408 <= 1,895`). -/
def typedPart2 : List Item4 :=
  rep4 21 [.G 1] ++ rep4 21 (rnd4 2 2) ++ rnd4 3 2 ++ rep4 22 (rnd4 2 2) ++
  [.E 4, .E 4, .E 4] ++ rep4 3 [.G 1] ++ rnd4 45 6

/-- Sound 2-OOD + L1-sumcheck schedule of `Static-449` `Leaf4` (`b = 0`, `M = 21`, `L0 = 768 B` `Tree96` mask). -/
def schedLeaf4_t8 : List Item4 :=
  PLeaf4_t8.commitPart2 ++ PLeaf4_t8.treePart ++ PLeaf4_t8.ringPart false ++ PLeaf4_t8.openPart2

/-- Honest 2-child `Static-449` `Pure4` (`b ∈ {1, 2}`, `κs = 12`, `M = 21`, `L0 = 784 B` `98` lanes) schedule:
`commitPart2 + spongePartD8 12 + typedPart2 + ring + openPart2` (ZERO `treePart`!). -/
def schedPure4_t7 : List Item4 :=
  let sh : Shape4 := { PLeaf4_t8 with κs := 12, M := 21, levels := levsPure4_t7, finalLen := 517, gBatch := 17 }
  sh.commitPart2 ++ spongePartD8 12 ++ typedPart2 ++ sh.ringPart false ++ sh.openPart2

def allQueryLensLeaf4_t8 : List ℕ :=
  7 :: (32 + PLeaf4_t8.hdrLen) :: Shape4.chainLensAux4 PLeaf4_t8.levels schedLeaf4_t8 0 ++
    Shape4.merkleLens4W PLeaf4_t8.levels schedLeaf4_t8

def allQueryLensPure4_t7 : List ℕ :=
  7 :: (32 + hdrLenPure4) :: Shape4.chainLensAux4 levsPure4_t7 schedPure4_t7 0 ++
    Shape4.merkleLens4W levsPure4_t7 schedPure4_t7

def nBlkLeaf4_t8 : ℕ := (1 + (allQueryLensLeaf4_t8.map (· + 40)).sum) / 136 + 1
def nBlkPure4_t7 : ℕ := (1 + (allQueryLensPure4_t7.map (· + 40)).sum) / 136 + 1

/-- **Exact kernel-verified closure of sound 2-OOD + L1-sc9 `Static-449` `M = 21, ht = [22, 20], q = [27, 20], gQ = [21, 20]`
`Leaf4` (`b = 0`, `L0 = 768 B` `Tree96`, `L1 = 512 B`) + honest 2-child `Pure4` (`b ∈ {1, 2}`, `κs = 12`, `S = 3, D = 8`,
explicit `Y` with ZERO aliasing, `L0 = 784 B` `98` contiguous `K`-lanes, `L1 = 512 B`):**
* Word-aligned `128 B` 4-ary nodes (`fsLenOK4W = true`, every query after `q0` is `0 mod 8`!);
* `Leaf4`: `1,226` total queries (`823 <= 1,024` chain -> `aQ = 10`), `nBlk = 1,590` (`+449 = 2,039 <= 2,048` rows);
* 2-child `Pure4`: `886` total queries (`483 <= 512` chain -> `aQ = 9`), `nBlk = 1,163` (`+449 = 1,612 <= 2,048` rows);
* **Steps 3..15 & Step 16 (`κs = 12`):** `1,612 + 2,039 = 3,651 <= 4,096` rows (`+445` spare rows, static WOTS!);
* **Step 2 (`b = 1`: `Leaf4 + Leaf4`, `κs = 12`):** `2,039 + 2,039 = 4,078 <= 4,096` rows (`+18` spare rows!);
* **Exact disjoint `M = 21` `Pure4` stack map (`L0 = 98` lanes = `1,605,632 u64`, `comLog = 19`):**
  `SP [0, 307200) < STREAM_0/1 [327680, 393216) = Y [393216, 495616) < com0 [524288, 1048576) = com1 [1048576, 1572864) = X [1572864, 1590272) <= 98 * 2^14`!
* **Aligned `STREAM` + `σ` fit (`2^15 u64` per child, `σ` at `+28,672`):** `1,163 * 17 = 19,771 <= 28,672` and `1,590 * 17 = 27,030 <= 28,672`! -/
theorem leaf4_pure4_closure :
    allQueryLensLeaf4_t8.length = 1226 ∧
    nBlkLeaf4_t8 = 1590 ∧
    Shape4.fsLenOK4W PLeaf4_t8.levels PLeaf4_t8.hdrLen schedLeaf4_t8 = true ∧
    allQueryLensPure4_t7.length = 886 ∧
    nBlkPure4_t7 = 1163 ∧
    Shape4.fsLenOK4W levsPure4_t7 hdrLenPure4 schedPure4_t7 = true ∧
    (nBlkPure4_t7 + sigRowsStatic) + (nBlkLeaf4_t8 + sigRowsStatic) = 3651 ∧
    (nBlkPure4_t7 + sigRowsStatic) + (nBlkLeaf4_t8 + sigRowsStatic) ≤ 4096 ∧
    2 * (nBlkLeaf4_t8 + sigRowsStatic) = 4078 ∧
    2 * (nBlkLeaf4_t8 + sigRowsStatic) ≤ 4096 ∧
    nBlkPure4_t7 * 17 ≤ 28672 ∧
    nBlkLeaf4_t8 * 17 ≤ 28672 ∧
    (75 * 4096 ≤ 10 * 2 ^ 15 ∧ 12 * 2 ^ 15 = 96 * 4096 ∧ 121 * 4096 ≤ 2 ^ 19) ∧
    (3 * 2 ^ 19 = 1536 * 1024 ∧ 1553 * 1024 ≤ 98 * 2 ^ 14) := by
  decide +kernel

/-! ## 4. 2-child Unified-`Q` `StackCommitIface` instances (`M20-[7,5]`, `residualLog = 8`) & `TwoLevelCert` wiring -/

/-- **2-child Unified-`Q` `1-SP` `StackCommitIface` on `1SP-M20-[7,5]-Mask126`** (`residualLog = 8`,
`504 B` `4p` L0 tag `509 B` + `496 B` `31 E2` `L1Recover` L1 tag `501 B`, D154 `-32 B` `frontBytes = 10,669 B`
(`c_2 = c_1` copy `-16 B` + L0 `slot 127 = 0` zero `-16 B`), `κ = [13, 8]`, `fold = [7, 5]`). -/
noncomputable def iface1SP_M20_Mask126 : StackCommitIface where
  stackLog32  := 20
  activeU32   := step16_totalU32
  l0WordsU64  := 63
  l0Fold      := 7
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10669
  leafProfile := LeafWidthProfile.m20_504_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (StackCommitIface.zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- **2-child Unified-`Q` `1-SP` `StackCommitIface` on `1SP-M20-[7,5]-Mask92`** (`residualLog = 8`,
`368 B` `3p` L0 tag `373 B` + `496 B` `31 E2` `L1Recover` L1 tag `501 B`, D154 `-32 B` `frontBytes = 10,669 B`,
`activeU32 = 753,664 = 92 * 2^13`, target when `com0 + com1 <= 350k`). -/
noncomputable def iface1SP_M20_Mask92 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 753664
  l0WordsU64  := 46
  l0Fold      := 7
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10669
  leafProfile := LeafWidthProfile.m20_368_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (StackCommitIface.zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

theorem iface1SP_M20_Mask126_valid : iface1SP_M20_Mask126.validB = true := by decide
theorem iface1SP_M20_Mask92_valid  : iface1SP_M20_Mask92.validB  = true := by decide

/-- **Milestone B3-3 Zero-Compression 2-child `Static-449` `StackCommitIface` on `1SP-M21-[8,5]-Mask160`**:
* `stackLog32 = 21`, `κ = [13, 8]`, `fold = [8, 5]`, `residualLog = 8`, `stackedJ0 = 7`,
* `activeU32 = 1,228,160` (`step16_static449_2child_totalU32` <= `160 * 2^13 = 1,310,720`, `+82,560 u32` spare!),
* `l0WordsU64 = 80` (`640 B` `5p` salted Keccak L0, tag `645 B`, `qTagLen 645 = 1`),
* `L1 = 496 B` (`31 E2` `L1Recover`, `4p` salted Keccak, tag `501 B`, `qTagLen 501 = 1`),
* `frontBytes = 10,757 B` (`+88 B` over D154 `10,669 B` for the 8th L0 fold round),
* `285.2M` Merkle perms (`11.4 s` `NoPoW @ 30.5M`, `0/100k > 20 s` even at `26.8M` Floor!),
* Projected Step-16 proof size: `~44,749 B` (`2^96`, `-6,318 B` below `#1 Size`) / `~47,717 B` (`2^120`, `-3,350 B`)! -/
noncomputable def iface1SP_M21_Mask160 : StackCommitIface where
  stackLog32  := 21
  activeU32   := step16_static449_2child_totalU32
  l0WordsU64  := 80
  l0Fold      := 8
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10757
  leafProfile := LeafWidthProfile.m21_640_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (StackCommitIface.zeroClaim 13 8))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

theorem iface1SP_M21_Mask160_valid : iface1SP_M21_Mask160.validB = true := by decide

/-- Certified Milestone B3-3 `TwoLevelCert` wiring exact measured 2-child `iface1SP_M21_Mask160` into
`sched_M21_85_2524_Mask160_96` (`ht = [25, 24]`, `q = [18, 14]`, `285.2M` perms, `~44,749 B` @ `2^96`). -/
theorem cert_1SP_M21_85_2524_Mask160_96 :
    Nonempty (TwoLevelCert iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_96 25 24) :=
  mkCert_M21_85 iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_96
    160 80 25 18 3 5 530105 24 14 2 5 69527
    iface1SP_M21_Mask160_valid rfl rfl LeafWidthProfile.isMchgLeaf_m21_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M21_85_2524.1 whir_ok_M21_85_2524.1 tight_controls_M21_85_2524.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified Milestone B3-3 `TwoLevelCert` wiring exact measured 2-child `iface1SP_M21_Mask160` into
`sched_M21_85_2524_Mask160_120` (`ht = [25, 24]`, `q = [18, 14]`, `285.2M` perms, `~47,717 B` @ `2^120`). -/
theorem cert_1SP_M21_85_2524_Mask160_120 :
    Nonempty (TwoLevelCert iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_120 25 24) :=
  mkCert_M21_85 iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_120
    160 80 25 18 3 5 530105 24 14 2 5 69527
    iface1SP_M21_Mask160_valid rfl rfl LeafWidthProfile.isMchgLeaf_m21_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M21_85_2524.2 whir_ok_M21_85_2524.2 tight_controls_M21_85_2524.2 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask126` into D154-tight `sched_M20_75_2624_Mask126_96` (`41,726 B`, `419.4M` perms, `0/100k PT-15`). -/
theorem cert_1SP_M20_75_2624_Mask126_96 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_96 26 24) :=
  mkCert_M20_75 iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_96
    126 63 26 17 4 4 749882 24 14 2 5 69527
    iface1SP_M20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.1 whir_ok_M20_75.2.2.1 tight_controls_M20_75.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask126` into D154-tight `sched_M20_75_2624_Mask126_120` (`44,617 B`, `419.4M` perms, `0/100k PT-15`). -/
theorem cert_1SP_M20_75_2624_Mask126_120 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_120 26 24) :=
  mkCert_M20_75 iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_120
    126 63 26 17 4 4 749882 24 14 2 5 69527
    iface1SP_M20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.1 whir_ok_M20_75.2.2.2.1 tight_controls_M20_75.2.2.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask126` into D154-tight `sched_M20_75_2524_Mask126_96` (`251.7M` perms ultra-safe fallback, `2^96`). -/
theorem cert_1SP_M20_75_2524_Mask126_96 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_96 25 24) :=
  mkCert_M20_75 iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_96
    126 63 25 19 3 5 530075 24 14 2 5 69527
    iface1SP_M20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.2.2.1 whir_ok_M20_75.2.2.2.2.2.2.1 tight_controls_M20_75.2.2.2.2.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask126` into D154-tight `sched_M20_75_2524_Mask126_120` (`251.7M` perms ultra-safe fallback, `2^120`). -/
theorem cert_1SP_M20_75_2524_Mask126_120 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_120 25 24) :=
  mkCert_M20_75 iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_120
    126 63 25 19 3 5 530075 24 14 2 5 69527
    iface1SP_M20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.2.2.2 whir_ok_M20_75.2.2.2.2.2.2.2 tight_controls_M20_75.2.2.2.2.2.2.2 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask92` into D154-tight `sched_M20_75_2624_Mask92_96` (`39,277 B`, `352.3M` perms, `0/100k PT-15`). -/
theorem cert_1SP_M20_75_2624_Mask92_96 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2624_Mask92_96 26 24) :=
  mkCert_M20_75 iface1SP_M20_Mask92 sched_M20_75_2624_Mask92_96
    92 46 26 17 4 4 749882 24 14 2 5 69527
    iface1SP_M20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.1 whir_ok_M20_75.1 tight_controls_M20_75.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask92` into D154-tight `sched_M20_75_2624_Mask92_120` (`42,150 B`, `352.3M` perms, `0/100k PT-15`). -/
theorem cert_1SP_M20_75_2624_Mask92_120 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2624_Mask92_120 26 24) :=
  mkCert_M20_75 iface1SP_M20_Mask92 sched_M20_75_2624_Mask92_120
    92 46 26 17 4 4 749882 24 14 2 5 69527
    iface1SP_M20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.1 whir_ok_M20_75.2.1 tight_controls_M20_75.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask92` into D154-tight `sched_M20_75_2625_Mask92_96` (`38,859 B`, `436.2M` perms, `0/100k PT-15`). -/
theorem cert_1SP_M20_75_2625_Mask92_96 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2625_Mask92_96 26 25) :=
  mkCert_M20_75 iface1SP_M20_Mask92 sched_M20_75_2625_Mask92_96
    92 46 26 17 4 4 749882 25 13 2 5 98356
    iface1SP_M20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.1 whir_ok_M20_75.2.2.2.2.1 tight_controls_M20_75.2.2.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified `TwoLevelCert` wiring `iface1SP_M20_Mask92` into D154-tight `sched_M20_75_2625_Mask92_120` (`41,732 B`, `436.2M` perms, `0/100k PT-15`). -/
theorem cert_1SP_M20_75_2625_Mask92_120 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2625_Mask92_120 26 25) :=
  mkCert_M20_75 iface1SP_M20_Mask92 sched_M20_75_2625_Mask92_120
    92 46 26 17 4 4 749882 25 13 2 5 98356
    iface1SP_M20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.2.1 whir_ok_M20_75.2.2.2.2.2.1 tight_controls_M20_75.2.2.2.2.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Certified D154 `TwoLevelCert` wiring `iface1SP_M20_Mask126` into `sched_M20_75_2524_Mask126_q1814_{96,120}` (`-631 B` vs `q = [19, 14]`). -/
theorem cert_1SP_M20_75_2524_Mask126_q1814_96 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_q1814_96 25 24) :=
  mkCert_M20_75 iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_q1814_96
    126 63 25 18 3 5 530075 24 14 2 5 69527
    iface1SP_M20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75_q1814.2.2.1 whir_ok_M20_75_q1814.2.2.1 tight_controls_M20_75_q1814.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem cert_1SP_M20_75_2524_Mask126_q1814_120 :
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_q1814_120 25 24) :=
  mkCert_M20_75 iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_q1814_120
    126 63 25 18 3 5 530075 24 14 2 5 69527
    iface1SP_M20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75_q1814.2.2.2 whir_ok_M20_75_q1814.2.2.2 tight_controls_M20_75_q1814.2.2.2 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Top-level Milestone B1/B2.1 gate target bundling 4-ary `lv = 6` `FullMerkleLog` ledger (`2^96` & `2^120`),
`whir_ok` for both `VInner4_2626` and `VInner4_2220`, exact `PInner4` counts / `fsLenOK4` / row & cell budgets,
and all 8 Pareto-dominant `1SP-M20-[7,5]` (`residualLog = 8`, `PT-15` `0/100k`-safe) `TwoLevelCert` instances. -/
theorem inner4ary_b1_all_verified :
    (nodePayloadBytes4 = 133 ∧ keccakPermsUnsalted nodePayloadBytes4 = 1 ∧ kRef4Ary ≤ 2 ^ 8) ∧
    (epsIBNum4_120 + fullBadUnits4_120 + 1 ≤ 2048 ∧ epsIBNum4_96 + fullBadUnits4_96 + 1 ≤ 2048) ∧
    (whirOK4 whir4_2626 epsIBNum4_120 = true ∧ whirOK4 whir4_2626 epsIBNum4_96 = true ∧
     whirOK4 whir4_2220 epsIBNum4_120 = true ∧ whirOK4 whir4_2220 epsIBNum4_96 = true ∧
     groupsOK4 epsIBNum4_120 = true ∧ groupsOK4 epsIBNum4_96 = true) ∧
    (PInner4_2626.fsLenOK4 true = true ∧ PInner4_2626.fsLenOK4 false = true ∧
     PInner4_2220.fsLenOK4 true = true ∧ PInner4_2220.fsLenOK4 false = true ∧
     (PInner4_2626.nBlk true + sigRowsStatic) + (PInner4_2626.nBlk false + sigRowsStatic) ≤ 4096 ∧
     step16_totalU32 ≤ 126 * 2 ^ 13) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_96 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_120 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_96 25 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_120 25 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2624_Mask92_96 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2624_Mask92_120 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2625_Mask92_96 26 25) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask92 sched_M20_75_2625_Mask92_120 26 25) :=
  ⟨⟨geom4_ok.1, geom4_ok.2.2.1, kRef4Ary_le_256⟩,
   ⟨fullBad_arith_ok.2.2.2.1, fullBad_arith_ok.2.2.1⟩,
   ⟨whir_ok_2626_120, whir_ok_2626_96, whir_ok_2220_120, whir_ok_2220_96, groups_ok_120, groups_ok_96⟩,
   ⟨PInner4_2626_counts_ok.2.2.2.2.2.2.1, PInner4_2626_counts_ok.2.2.2.2.2.2.2.2.2.2.2.2.2,
    PInner4_2220_counts_ok.2.2.2.2.2.2.1, PInner4_2220_counts_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    PInner4_2626_row_budgets.2.1, step16_m20_mask126_fit.2.1⟩,
   cert_1SP_M20_75_2624_Mask126_96, cert_1SP_M20_75_2624_Mask126_120,
   cert_1SP_M20_75_2524_Mask126_96, cert_1SP_M20_75_2524_Mask126_120,
   cert_1SP_M20_75_2624_Mask92_96, cert_1SP_M20_75_2624_Mask92_120,
   cert_1SP_M20_75_2625_Mask92_96, cert_1SP_M20_75_2625_Mask92_120⟩

end Lvm6.Inner4Ary
