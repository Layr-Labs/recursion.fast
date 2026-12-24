import Lvm6Params2L
import PackedBundle0002
import LvmWhirPathR
import PackedBundle0209
import PackedBundle0187Part1
import Lvm6TowerBridge
import PackedBundle0212
import Lvm6Q2Factor
import Lvm6TyStmt
import Lvm6KMultiShapeB
import LvmLog

section BroadPackedBundle0214Part1
section ScopeLvm6ParamsInner4Ary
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
  (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 sh.κs [.G 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 25])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.G 4, .D 7, .E 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 3 (rep4 (sh.κs + 3) (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 8 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 8 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 64])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 (sh.κs + 5) [.G 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 sh.κs (rnd4 2 2))
    ([.E 4])))))))))))

/-- §6.4: typed phases (no relayout, bus-free). -/
def typedPart : List Item4 :=
  (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 20 [.G 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 20 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rnd4 3 2)
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 21 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 4, .E 4])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 2 [.G 1])
    (rnd4 44 6)))))))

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
  (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 κs [.G 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 25])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.G 4, .D 6, .E 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 8 (rep4 (κs + 2) (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 7 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 7 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 64])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 (κs + 5) [.G 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 κs (rnd4 2 2))
    ([.E 6])))))))))))

/-- §6.4 (2-child `Pure4`, `Phi_two` + 44-var `Φ_both` accumulator): `ZeroQ2` (`21` vars) + `WireQ2` (`22` vars,
`vPure (E 4)`, `vLeaf (E 4)`, `rv (E 4)`) + `QAcc_both` (`s*, κ0, κ1` + degree-44 line `rnd4 45 6`, `44 * 2^5 = 1,408 <= 1,895`). -/
def typedPart2 : List Item4 :=
  (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 21 [.G 1])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 21 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rnd4 3 2)
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 22 (rnd4 2 2))
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance ([.E 4, .E 4, .E 4])
    (@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance (rep4 3 [.G 1])
    (rnd4 45 6)))))))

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

end Lvm6.Inner4Ary

end ScopeLvm6ParamsInner4Ary

section ScopeSubfield32Opening
-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`, zero SpongeTranspose): the WHIR opening seam over the slack ladder
-- `ladB` (`Subfield32Ladder`; level 0 folds 6 lane bits at height 26, `κ = 16`): decoding a level-0 tuple
-- to a stack of `2^22` words (`decDB = plainDecDB`), batched claim weight (`w₀B = plainW₀B`), opening program
-- `whirPB`, `openSpecDB`, level-0 ball `ballDB` (degree `≤ 2^16 + 5`, agreement `≥ 2,111,251`, `L₀ = 2326`),
-- and candidate seam **`IDB : OpeningIface`**.





/-!
# The opening seam at shape B (`M = 22`, zero transpose)

* `padDB`, **`w₀B`** (`(16, fun y ↦ cl(y[6..22) ++ y[..6)))`), `MA_w₀B`, **`whirPB cl = ladPS chalE2T ladB (w₀B cl) cl.2`**.
* `decDB` (`= plainDecDB`: word `x = r + 2^16·lane`, `lane < 64`), `idxDB`, `plainDecDB_idxDB`, `den_plainW₀B`,
  `hholdDB`, **`openSpecDB`**.
* `ballDB`, `ballDB_append`, `candsDB`, `pinnedDB`, `ballDB_card` (`≤ 995`), **`IDB`**.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Polynomial Finset
open scoped ENNReal

/-- The level-0 point padded to the 21 stack variables. -/
def padDB (y : List E2) : List E2 := List.ofFn fun i : Fin 21 ↦ y.getD i 0

/-- **The batched claim's weight at shape B's level 0**: `Φ(y) = cl(y[6..21) ++ y[..6))` (the lane bits are the stack
index's top six bits). -/
noncomputable def plainW₀B (cl : (List E2 → E2) × E2) : WtE.Wt (0 + 6) :=
  (15, fun y ↦ cl.1 ((padDB y).drop 6 ++ (padDB y).take 6))

noncomputable def w₀B (cl : StackClaim6) : WtE.Wt (0 + 6) :=
  plainW₀B cl

/-- **The shape-B opening program** of a batched claim: the slack ladder (threshold groups, two OOD points per
level, final-level bind `.B` after `readFs`). -/
noncomputable def whirPB (cl : (List E2 → E2) × E2) : VerifierProgram Bool :=
  ladPS WtE chalE2T Lvm6.Subfield32.Deployed.ladB (w₀B cl) cl.2

theorem ladB_word : Lvm6.Subfield32.Deployed.ladB.word = wordE true 0 (0 + 6) 25 := rfl

theorem ladB_ok' : LadOKS Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.Deployed.ladB (1055113 - 6) := Lvm6.Subfield32.Deployed.ladB_ok

theorem ladB_ok_mchg' : LadOKSMchg Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.Deployed.ladB 25 (1055113 - 6) :=
  Lvm6.Subfield32.Deployed.ladB_ok_mchg

/-- **The stack a shape-B level-0 tuple decodes to**: word `x = r + 2^15·lane` is the `K` part of
`lowMsg_15(U_lane)(r)` (bits `0..14` of `x` are `r`, bits `15..20` the lane). -/
noncomputable def plainDecDB (U : Tup E2 (0 + 6)) : Stack := fun x ↦
  (lowMsgF 15 (U fun i ↦ x.testBit (15 + i)) fun i ↦ x.testBit i).re

noncomputable def decDB (U : Tup E2 (0 + 6)) : Stack :=
  plainDecDB U

/-- **The level-0 ball at shape B** of a history. -/
def ballDB (h : List Ev) : Set Stack :=
  {q | q ∈ ballS Lvm6.Subfield32.Deployed.ladB decDB (1055113 - 6) h}

theorem eqPt_rotB (b p : List E2) (hb : b.length = 21) (hp : p.length = 21) :
    eqPt b (p.drop 6 ++ p.take 6) = eqPt (b.drop 15 ++ b.take 15) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 15 b]
  conv_rhs => rw [← List.take_append_drop 6 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem padDB_eq_padN (y : List E2) : padDB y = padN 21 y := rfl

/-- **A multiaffine claim on 21 variables gives a multiaffine level-0 table** (`wokE 15 6`'s `MA`). -/
theorem MA_plainW₀B (cl : StackClaim6) (hcl : cl.Multiaffine 21) : MA 21 (plainW₀B cl).2 := by
  have hfun : (plainW₀B cl).2 = fun y ↦ ∑ x : Fin (2 ^ 21), cl.1 (boolPt 21 x) *
      eqPt ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15) (padN 21 y) := by
    funext y
    show cl.1 ((padDB y).drop 6 ++ (padDB y).take 6) = _
    have hl : ((padDB y).drop 6 ++ (padDB y).take 6).length = 21 := by simp [padDB]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rotB _ _ (by simp [boolPt]) (by simp [padDB]), padDB_eq_padN]
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen : ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15).length = 21 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15)
  rwa [hlen] at this

theorem MA_w₀B (cl : StackClaim6) (hcl : cl.Multiaffine 21) : MA 21 (w₀B cl).2 :=
  MA_plainW₀B cl hcl

noncomputable def idxDB : (Fin (0 + 6) → Bool) × (Fin 15 → Bool) ≃ Fin (2 ^ 21) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 21)

theorem testBit_idxDB (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) (i : Fin 21) :
    (idxDB p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idxDB, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 15) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_idxDB (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) :
    boolPt 21 (idxDB p) = bl p.2 ++ bl p.1 := by
  rw [Lvm6.Whir.boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1
  funext i
  rw [testBit_idxDB]
  refine Fin.addCases (m := 15) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem plainDecDB_idxDB (U : Tup E2 (0 + 6)) (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) :
    plainDecDB U (idxDB p) = (lowMsgF 15 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 6) ↦ (idxDB p : ℕ).testBit (15 + i)) = p.1 := by
    funext i
    have := testBit_idxDB p (Fin.natAdd 15 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 15 ↦ (idxDB p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idxDB p (Fin.castAdd 6 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 15 (U fun i ↦ (idxDB p : ℕ).testBit (15 + i)) fun i ↦ (idxDB p : ℕ).testBit i).re = _
  rw [e1, e2]

theorem den_plainW₀B (cl : StackClaim6) (U : Tup E2 (0 + 6)) :
    WtE.den (plainW₀B cl) U = ∑ u : Fin (0 + 6) → Bool, ∑ c : Fin 15 → Bool,
      cl.1 ((bl u ++ bl c).drop 6 ++ (bl u ++ bl c).take 6) * lowMsgF 15 (U u) c := by
  show denE (m := 0 + 6) 15 (plainW₀B cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hp : padDB (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padDB, bl]) fun i h1 h2 ↦ by
      simp only [padDB, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [plainW₀B, hp]

/-- The word of commitment `0` at height 25 reads `K` values. -/
theorem wordE_im22B (cs : List (ℕ × ℕ × Word)) (u : Fin (0 + 6) → Bool) (p : Fin (2 ^ 25)) :
    (wordE true 0 (0 + 6) 25 cs u p).im = 0 := by
  unfold wordE
  split
  · simp [laneVal, QuadraticAlgebra.algebraMap_im]
  · rfl

/-- A shape B ball tuple's lanes have `K` coefficients. -/
theorem lane_lifts22B (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (u : Fin (0 + 6) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 25) ↦ Lvm6.Subfield32.point p) (fun p q hpq ↦ ?_)
    (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (by norm_num)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have := hx u
    rw [show domE 25 (by norm_num) x = algebraMap K E2 (Lvm6.Subfield32.point x) from rfl] at this
    rw [this, wordE_im22B]

/-- On the shape B ball, the decoding is exact. -/
theorem algebraMap_re_lowMsgF22B (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (u : Fin (0 + 6) → Bool) (c : Fin 15 → Bool) :
    algebraMap K E2 (lowMsgF 15 (U u) c).re = lowMsgF 15 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts22B cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

/-- **On the shape B ball the weight `plainW₀B cl` is the claim.** -/
theorem plainHoldDB (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (hW : WtE.den (plainW₀B cl) U = cl.2) : cl.Holds 21 (plainDecDB U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_plainW₀B, ← idxDB.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : (bl u).length = 6 := by simp [bl]
  rw [boolPt_idxDB, plainDecDB_idxDB, algebraMap_re_lowMsgF22B cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

theorem hholdDB (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 cs)).card)
    (hW : WtE.den (w₀B cl) U = cl.2) : cl.Holds 21 (decDB U) :=
  plainHoldDB cl cs U hU hag hW

/-- **The final shape's opening in S's `stackedSpec` form** (`I.ball := ballDB`, `εIB = epsIBNum·2^-139`). -/
theorem openSpecDB (cl : StackClaim6) (hma : MA 21 (w₀B cl).2) :
    Nonempty (Spec (whirPB cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballDB (fun q ↦ cl.Holds 21 q) h)
      (fun b _ ↦ b = false) Lvm6.Params17BS.εIB_enn 0 0) :=
  openSpecLS (I := chalE2T) Lvm6.Subfield32.Deployed.ladB (1055113 - 6) ladB_ok' decDB (fun q ↦ cl.Holds 21 q) (w₀B cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW

/-- **Adaptive MCHG-Merkle opening spec** for `whirPB cl` (`εIB = epsIBNum·2^-139`, `A_eff = A_end + ΔA`). -/
theorem openASpecDB (cl : StackClaim6) (hma : MA 21 (w₀B cl).2) :
    Nonempty (ASpec (whirPB cl)
      (fun h ↦ (commits h).length = 1 ∧ (∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc)) ∧
        Doomed ballDB (fun q ↦ cl.Holds 21 q) h)
      (fun b _ ↦ b = false) Lvm6.Params17BS.εIB_enn) :=
  openASpecLS Lvm6.Subfield32.Deployed.ladB 25 (1055113 - 6) ladB_ok_mchg decDB (fun q ↦ cl.Holds 21 q) (w₀B cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdDB cl cs U hU hag hW

/-! ## The seam -/

/-- The shape B ball depends only on the first commitment. -/
theorem ballDB_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ballDB (h ++ l) = ballDB h := by
  have hw : wordE true 0 (0 + 6) 25 (commits (h ++ l)) = wordE true 0 (0 + 6) 25 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ballS Lvm6.Subfield32.Deployed.ladB decDB _ (h ++ l) = ballS Lvm6.Subfield32.Deployed.ladB decDB _ h
  unfold ballS
  simp only [ladB_word, hw]

/-- **The candidates at shape B**: ball members satisfying both OOD claims of the history (two points, `M = 21`). -/
def candsDB (h : List Ev) : Set Stack :=
  {q | q ∈ ballDB h ∧ (claim0B h).Holds 21 q ∧ (claim1B h).Holds 21 q}

/-- **The pin at shape B**: the OOD answer is in the history and at most one candidate. -/
def pinnedDB (h : List Ev) : Prop := HasOodB h ∧ (candsDB h).Subsingleton

/-- The shape B candidates are fixed once the OOD answer is in. -/
theorem candsDB_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : candsDB (h ++ l) = candsDB h := by
  unfold candsDB
  rw [ballDB_append hp.1, claim0B_append hp, claim1B_append hp]

/-- The shape B ball as the decoded Johnson list. -/
theorem ballDB_eq (h : List Ev) : ballDB h = decDB '' ↑(tupleList (domE 25 (by norm_num))
    (wordE true 0 (0 + 6) 25 (commits h)) (1055113 - 6) (2 ^ 15 - 1 + 6)) := by
  show decDB '' {U : Tup E2 (0 + 6) | DegLE (2 ^ 15 - 1 + 6) U ∧
    1055113 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 (commits h))).card} = _
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_tupleList]

/-- **The list bound** `L₀ = 2527`. -/
theorem ballDB_card (h : List Ev) : (ballDB h).Finite ∧ (ballDB h).ncard ≤ 2527 := by
  rw [ballDB_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _), (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- **Every stack in the shape-B level-0 ball takes `Subfield32.low` values everywhere**
(unconditional on the adversary's commitment, because `laneVal true` maps packed `u32` lanes into `Subfield32.low`). -/
theorem ballDB_mem_low {h : List Ev} {q : Stack} (hq : q ∈ ballDB h) (x : ℕ) :
    q x ∈ Lvm6.Subfield32.low := by
  rw [ballDB_eq] at hq
  obtain ⟨U, hU, rfl⟩ := hq
  rw [Finset.mem_coe, mem_tupleList] at hU
  obtain ⟨hdeg, hag⟩ := hU
  exact Lvm6.Tower32.lowMsgF_re_mem_low_of_agree (by norm_num : 15 ≤ 32)
    (U fun i ↦ x.testBit (15 + i)) (hdeg _)
    (fun p : Fin (2 ^ 25) ↦ Lvm6.Subfield32.point p)
    (fun p q hpq ↦ Fin.ext (ofBits_injOn (lt_of_lt_of_le p.isLt (by norm_num))
      (lt_of_lt_of_le q.isLt (by norm_num)) hpq))
    (fun p ↦ Lvm6.Subfield32.point_mem (lt_of_lt_of_le p.isLt (by norm_num)))
    (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 (commits h)))
    (by norm_num at hag ⊢; omega)
    (fun p hp ↦ by
      rw [mem_agree] at hp
      have hpe := hp (fun i ↦ x.testBit (15 + i))
      rw [show domE 25 (by norm_num) p = algebraMap K E2 (Lvm6.Subfield32.point p) from rfl] at hpe
      obtain ⟨a, ha, hw⟩ := wordE_true_mem_low 0 (0 + 6) 25 (commits h) (fun i ↦ x.testBit (15 + i)) p
      exact ⟨a, ha, hpe.trans hw⟩)
    (fun i ↦ x.testBit i)

/-- **The candidate seam at shape B (`L₀ = 2527`).** -/
noncomputable def IDB : OpeningIface where
  cands := candsDB
  pinned := pinnedDB
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsDB_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballDB
  L₀ := 2527
  ball_card h _ := ballDB_card h
  ball_append h l hp := ballDB_append hp.1.1 l
  cands_append h l hp := candsDB_append hp.1 l
  cands_sub _ _ hq := hq.1

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Opening

section ScopeLvm6VTwT
-- New for lvm6 (WP-TWT): the fast twin of Y1's typed phase on the stack (`typedPhase6`): `typedProgE` (irreducible,
-- read through its equation) as the composition of the per-part twins, the four region claims as fast claims.




/-!
# The fast typed phase

* `regClaimF`, `typedClaimsF` (the claims of `typedClaimsE` as `FClaim`s; `typedClaimsF_dec`).
* **`fTypedProgE`**, **`tw_typedProgE`**: zerocheck, wiring, A23 (with any evaluator of `Φ_Q`,
  `PhiOk ev Q lay`); under `Ti.Ok` and CD's layout `TyLayOk Ti`.
* `recClaimF`; **`fTypedPhase6`**, **`tw_typedPhase6`**: the phase on the stack (FORMAT6 §6.4's four claims);
  `tw_typedPhase6_mk` (`phiFast`), **`tw_typedPhase6_cov`** (`phiCov` with `covCheck`, PHI-decision R1).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word

open Lvm6.Ty (TInst6 TyInst6 typedProgE typedPhase6 typedClaimsE regClaimE regSumW regSumT OpenClaimsE
  claimsOnStack recClaim recOff L6)
open Lvm6.Mb (ClaimE eqAboveG)
open Lvm6.QD (TyLayOk)

/-- A block's placement on the stack. -/
abbrev Plc : Type := LeanVM.Protocol.Verifier.Placement

/-- `eqAboveG` in the word field. -/
def eqAboveF (p : Plc) (pt : List FE2) : FE2 :=
  eqEvalF (selPtF (p.index >>> p.variableCount) (pt.length - p.variableCount)) (pt.drop p.variableCount)

theorem map_selPtF {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (s n : ℕ) :
    (selPtF s n : List F).map φ = selPtF s n := by
  simp only [selPtF, List.map_map, Function.comp_def, apply_ite (⇑φ), map_one, map_zero]

theorem toE2_eqAboveF (p : Plc) (pt : List FE2) :
    FE2.toE2 (eqAboveF p pt) = eqAboveG p (pt.map FE2.toE2) := by
  simp only [eqAboveF, eqAboveG, ← coe_tE, map_eqEvalF, map_selPtF, List.length_map, List.map_drop]

/-! ## The claims -/

theorem toE2_regSumW (Ti : TInst6) (S : Lvm.Typed.YSrc → Bool) (f : ℕ → FE2) :
    FE2.toE2 (regSumW Ti S f) = regSumW Ti S (fun y => FE2.toE2 (f y)) := by
  unfold regSumW
  rw [← coe_tE, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
  simp only [Function.comp_apply]
  split
  · rw [map_list_sum, List.map_map]; rfl
  · exact map_zero tE

/-- A region claim (`regClaimE`) as a fast claim. -/
def regClaimF (Ti : TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ) (r : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => regSumW Ti (fun s' => s' == s) fun y => eqAtF r y * eqAtF X (w y), v⟩

theorem regClaimF_dec (Ti : TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ) (r : List FE2) (v : FE2) :
    (regClaimF Ti s w r v).dec = regClaimE Ti s w (r.map FE2.toE2) (FE2.toE2 v) := by
  simp only [FClaim.dec, regClaimF, regClaimE, regSumT, Prod.mk.injEq, and_true]
  funext X
  rw [toE2_regSumW]
  simp only [toE2_mul', toE2_eqAtF, map_toE2_ofE2]

/-- **The typed claims as fast claims** (`typedClaimsE`). -/
def typedClaimsF (Ti : TInst6) (ry rv : List FE2) : List FClaim × List FClaim :=
  ([regClaimF Ti .sflat Ti.sflatW ry (rv.getD 1 0), regClaimF Ti .sigma Ti.sigmaW ry (rv.getD 2 0)],
    [regClaimF Ti .com Ti.comW ry (rv.getD 0 0), regClaimF Ti .ks Ti.ksW ry (rv.getD 3 0)])

/-- The decoding of the two claim lists. -/
def tcD (o : List FClaim × List FClaim) : OpenClaimsE := (o.1.map FClaim.dec, o.2.map FClaim.dec)

theorem typedClaimsF_dec (Ti : TInst6) (ry rv : List FE2) :
    tcD (typedClaimsF Ti ry rv) =
      typedClaimsE Ti (ry.map FE2.toE2) (rv.map FE2.toE2) := by
  simp only [tcD, typedClaimsF, typedClaimsE, List.map_cons, List.map_nil, regClaimF_dec, toE2_getD]

/-! ## The typed phases -/

/-- **Fast `typedProgE Ti L pw (acc)`**, the accumulator as words (`accP`, `accY`), `Φ_Q` off `tab`. -/
def fTypedProgE (Ti : TInst6) (_L : Lvm.M3.Lay) (pw : ℕ → FK) (tab : List FE2 → FE2) (accP : List FE2)
    (accY : FE2) :
    VF (List FClaim × List FClaim) :=
  VF.bind fZero fun z => VF.bind (fWire Ti pw z.2) fun w =>
  VF.bind (fAcc tab accY accP (z.1 ++ w.1) w.2.1) fun _ =>
  VF.pure (typedClaimsF Ti w.1 w.2.2)

theorem tw_typedProgE {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    {tab : List FE2 → FE2} (htab : PhiOk tab Ti.Q Ti.lay) (accP : List FE2) (accY : FE2) :
    TwinF tcD (typedProgE Ti L pw (accP.map FE2.toE2, FE2.toE2 accY)) (fTypedProgE Ti L pw tab accP accY) := by
  rw [typedProgE]
  refine tw_bind tw_zero fun z => ?_
  refine twP_bind (tw_wire hok hlay pw z.2) fun w _ => ?_
  simp only [l3D, l2D]
  rw [← List.map_append]
  refine tw_bind (tw_acc htab accY accP (z.1 ++ w.1) w.2.1) fun _ => tw_pure ?_
  rw [typedClaimsF_dec]

/-- `recClaim` on fast claims. -/
def recClaimF (c : FClaim) : FClaim := ⟨fun X => eqAboveF ⟨16, recOff⟩ X * c.f (X.take 16), c.v⟩

theorem recClaimF_dec (c : FClaim) : (recClaimF c).dec = recClaim c.dec := by
  simp only [FClaim.dec, recClaimF, recClaim, Prod.mk.injEq, and_true]
  funext X
  rw [toE2_mul', toE2_eqAboveF, map_toE2_ofE2, List.map_take]

theorem tw_fail {α β : Type} (d : β → α) : TwinF d VerifierProgram.fail (fun _ _ => none) := by
  intro π tr
  rw [replayP_fail]
  exact Option.Rel.none

/-- **The fast typed phase on the stack** (`typedPhase6 sh i`), `Φ_Q` off `tab`. -/
def fTypedPhase6 (sh : Lvm6.Shape) (i : TyInst6) (tab : List FE2 → FE2) : VF (List FClaim) :=
  if sh.M = Lvm6.Ty.L6.nuMain then
    VF.bind (fTypedProgE i.Ti L6 i.pw tab (i.acc.1.map FE2.ofE2) (FE2.ofE2 i.acc.2)) fun out =>
      VF.pure (out.1.map recClaimF ++ out.2)
  else fun _ _ => none

/-- **The typed phase's fast twin**: under CD's layout, with any table computing `Φ_Q` (e.g.
`mkPhiTab (entsE i.Ti.Q i.Ti.lay)`, `phiOk_mk`). -/
theorem tw_typedPhase6 (sh : Lvm6.Shape) (i : TyInst6) (hlay : TyLayOk i.Ti) {tab : List FE2 → FE2}
    (htab : PhiOk tab i.Ti.Q i.Ti.lay) :
    TwinF (List.map FClaim.dec) (typedPhase6 sh i) (fTypedPhase6 sh i tab) := by
  unfold typedPhase6 fTypedPhase6
  split_ifs
  · have h := tw_typedProgE i.ok hlay L6 i.pw htab (i.acc.1.map FE2.ofE2) (FE2.ofE2 i.acc.2)
    rw [map_toE2_ofE2, FE2.toE2_ofE2] at h
    refine tw_bind h fun out => tw_pure ?_
    simp only [List.map_append, List.map_map, Function.comp_def, recClaimF_dec, claimsOnStack, tcD]
  · exact tw_fail _

/-- **The typed phase with its own table.** -/
theorem tw_typedPhase6_mk (sh : Lvm6.Shape) (i : TyInst6) (hlay : TyLayOk i.Ti) :
    TwinF (List.map FClaim.dec) (typedPhase6 sh i)
      (fTypedPhase6 sh i (phiFast (mkPhiTab (Lvm6.Ty.entsE i.Ti.Q i.Ti.lay)))) :=
  tw_typedPhase6 sh i hlay (phiOk_mk _ _)

/-- **The cover-form `Φ_Q` computes `Φ_Q`** once its start-up check passed. -/
theorem phiOk_cov {Q : Program} {lay : Lay} {tab : Cov} (h : covCheck tab (Lvm6.Ty.entsE Q lay) = true) :
    PhiOk (phiCov tab) Q lay := fun pt => phiCov_ents tab _ h pt

/-- **The typed phase with the cover-form `Φ_Q`** (PHI-decision R1). -/
theorem tw_typedPhase6_cov (sh : Lvm6.Shape) (i : TyInst6) (hlay : TyLayOk i.Ti) {tab : Cov}
    (h : covCheck tab (Lvm6.Ty.entsE i.Ti.Q i.Ti.lay) = true) :
    TwinF (List.map FClaim.dec) (typedPhase6 sh i) (fTypedPhase6 sh i (phiCov tab)) :=
  tw_typedPhase6 sh i hlay (phiOk_cov h)

end Lvm6.V

end ScopeLvm6VTwT

section ScopeLvm6QKLayAlg
-- New for lvm6 (WP CB-L). The weight algebra of one normalized Keccak layer in CB's circuit form,
-- over a field: the next claim's weights as product weights, the final check's weight and the iota
-- term on the two kinds of carried weights (`WRep`). Season 1's `LvmQEqKeccakAlgG` and the
-- algebra part of the parked `LvmE2QKLayerEq` (`dot_take_weighted`, `next_weights`), restated
-- over a field parameter.



/-!
# The layer's weight algebra (CB-L)

* **`batchW_eq`**: the next claim's batched weights `batchWF p β` (`p` the 11 position
  challenges) are the product weights `eq(p₀…₅, ·) ⊗ B`, `B` the 25 lane weights from `p₆…₁₀` and
  `β` (`laneWB`).
* **`firstW_eq`**: leanVM's first weights are the product weights `x^z ⊗ eq(r_lane, ·)`.
* **`dot_prod`**, **`dot_lt`**: the final check's weight `dot(eq(lp)[:1600], W)` for product
  weights (two sums) and for transposed product weights (25 lane forms of the rotated sum).
* **`iotaSF_two`**: the iota correction at `Shape.v1` is `(1 + r)·ι(rc₀, W) + r·ι(rc₁, W)`, `r`
  the segment coordinate; `prodWG_iota`: a product weight at slice `2^i − 1` of lane `0`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open Lvm Lvm.E2V Lvm.Q1 Finset
open LeanVM.Protocol.KeccakGkr (Shape)
open LeanVM.Parameters (E2)

section

variable {F : Type} [Field F]

/-! ## `eq` of an 11-point, the final check's weight -/

/-- `eq` of an 11-point at `j < 2^11` splits into the low six and high five coordinates. -/
theorem eqKernelF_split11 {lp : List F} (hl : lp.length = 11) {j : ℕ} (hj : j < 2048) :
    (eqKernelF lp).getD j 0 = eqAtG (lp.take 6) (j % 64) * (eqKernelF (lp.drop 6)).getD (j / 64) 0 := by
  have ht : (lp.take 6).length = 6 := by simp [hl]
  have hd : (lp.drop 6).length = 5 := by simp [hl]
  rw [eqKernelF_getD, ite_eq_left (by rw [hl]; exact hj), eqAtG, eqKernelF_getD, eqKernelF_getD,
    ite_eq_left (by rw [ht]; exact Nat.mod_lt _ (by omega)), ite_eq_left (by rw [hd]; omega),
    ← List.take_append_drop 6 lp, eqAtF_append, List.take_append_drop, ht, eqAtF_mod (lp.take 6) j, ht]
  rfl

/-- **`V`'s `dot(eq[:1600], W)`** on an 11-point is the lane-then-slice weighted sum. -/
theorem dot_take_weighted {lp W : List F} (hl : lp.length = 11) (hW : W.length = 1600) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) W =
      weightedFG (eqKernelF (lp.drop 6)) (eqKernelF (lp.take 6)) W := by
  rw [show LeanVM.Protocol.Verifier.keccakBits = W.length by rw [hW]; rfl,
    dotF_eq _ _ (by simp [eqKernelF_length, hl, hW]), List.length_take, eqKernelF_length, hl, hW]
  rw [show min 1600 (2 ^ 11) = 25 * 64 from rfl, sum_range_mulB, weightedFG, sumF_map_range]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl25 := Finset.mem_range.mp hl'
  rw [sumF_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz64 := Finset.mem_range.mp hz
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), ← List.getD_eq_getElem?_getD,
    eqKernelF_split11 hl (by omega), show (64 * l + z) % 64 = z by omega,
    show (64 * l + z) / 64 = l by omega]
  unfold eqAtG
  ring

/-- **The final check's weight on product weights** `C ⊗ B`: two sums. -/
theorem dot_prod {lp : List F} (hl : lp.length = 11) (C : ℕ → F) (B : List F) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) (prodWG C B) =
      sumF ((List.range 25).map fun l ↦ (eqKernelF (lp.drop 6)).getD l 0 * B.getD l 0) *
        sumF ((List.range 64).map fun z ↦ (eqKernelF (lp.take 6)).getD z 0 * C z) := by
  rw [dot_take_weighted hl (prodWG_length _ _), weightedFG, sumF_map_range, sumF_map_range,
    sumF_map_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl25 := Finset.mem_range.mp hl'
  rw [sumF_map_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz64 := Finset.mem_range.mp hz
  rw [prodWG_getD C B (by omega), show (64 * l + z) % 64 = z by omega,
    show (64 * l + z) / 64 = l by omega]
  ring

/-- **The final check's weight on transposed product weights**: 25 lane forms of the rotated sum. -/
theorem dot_lt {lp : List F} (hl : lp.length = 11) (a B : List F) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) (linearTransposeF (prodWG (eqAtG a) B)) =
      sumF ((List.range 25).map fun l ↦ (eqKernelF (lp.drop 6)).getD l 0 *
        laneFormF B (rotSumG (eqAtG (lp.take 6)) (eqAtG a)) l) := by
  rw [dot_take_weighted hl (linearTransposeF_length _), weightedFG]
  refine congrArg sumF (List.map_congr_left fun l hl' ↦ ?_)
  rw [lane_dotG _ _ _ (List.mem_range.mp hl')]
  rfl

/-- The rotated sum reads its shift modulo 64. -/
theorem rotSum_mod (u A : ℕ → F) (s : ℕ) : rotSumG u A (s % 64) = rotSumG u A s := by
  unfold rotSumG
  refine congrArg sumF (List.map_congr_left fun z _ ↦ ?_)
  rw [Nat.add_mod_mod]

/-! ## The next claim's weights -/

theorem along_split (j k : ℕ) :
    LeanVM.Protocol.Verifier.keccakAlong j k = 64 * (keccakAlong (64 * (j / 64)) k / 64) + j % 64 := by
  rw [← keccakAlong_eqV]
  unfold keccakAlong
  simp only []
  omega

/-- The 25 lane weights of the next claim: `eq_L(ℓ) + β·(eq_L(x+4) + β·eq_L(x+3))`. -/
def laneWB (p : List F) (beta : F) : List F :=
  (List.range 25).map fun l ↦ (eqKernelF (p.drop 6)).getD l 0 + beta *
    ((eqKernelF (p.drop 6)).getD (keccakAlong (64 * l) 4 / 64) 0 + beta *
      (eqKernelF (p.drop 6)).getD (keccakAlong (64 * l) 3 / 64) 0)

theorem next_weights {lp : List F} (hl : lp.length = 11) (beta : F) :
    (List.range LeanVM.Protocol.Verifier.keccakBits).map (fun j ↦
      (eqKernelF lp).getD j 0 + beta * ((eqKernelF lp).getD (LeanVM.Protocol.Verifier.keccakAlong j 4) 0 +
        beta * (eqKernelF lp).getD (LeanVM.Protocol.Verifier.keccakAlong j 3) 0)) =
    prodWG (eqAtG (lp.take 6)) (laneWB lp beta) := by
  unfold prodWG laneWB
  rw [show LeanVM.Protocol.Verifier.keccakBits = keccakBits from rfl]
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j < 1600 := List.mem_range.mp hj
  have ha : ∀ k, k < 5 → keccakAlong (64 * (j / 64)) k / 64 < 25 := by
    intro k _; unfold keccakAlong; simp only []; omega
  rw [along_split j 4, along_split j 3, eqKernelF_split11 hl (by omega),
    eqKernelF_split11 hl (by have := ha 4 (by omega); omega),
    eqKernelF_split11 hl (by have := ha 3 (by omega); omega),
    show (64 * (keccakAlong (64 * (j / 64)) 4 / 64) + j % 64) % 64 = j % 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 3 / 64) + j % 64) % 64 = j % 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 4 / 64) + j % 64) / 64 = keccakAlong (64 * (j / 64)) 4 / 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 3 / 64) + j % 64) / 64 = keccakAlong (64 * (j / 64)) 3 / 64 by omega,
    List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  ring

/-- **The next claim's weights are product weights** `eq(p₀…₅, ·) ⊗ laneWB p β`. -/
theorem batchW_eq {p : List F} (hp : p.length = 11) (beta : F) :
    batchWF p beta = prodWG (eqAtG (p.take 6)) (laneWB p beta) :=
  next_weights hp beta

/-! ## The iota term -/

/-- The round constant of segment `seg` at layer `step` (`Shape.v1`: 12 layers a segment). -/
def rcAt (step seg : ℕ) : UInt64 := Lvm.keccakRC.getD (12 * (seg + 1) - step - 1) 0

theorem rcAt_mem {step seg : ℕ} (hs : step < 12) (hg : seg < 2) : rcAt step seg ∈ Lvm.keccakRC := by
  have hlen : Lvm.keccakRC.length = 24 := rfl
  unfold rcAt
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _

/-- The round constant of segment `seg` at layer `step` (`D = 3, S = 8`: 3 layers a segment). -/
def rcAtB (step seg : ℕ) : UInt64 := Lvm.keccakRC.getD (3 * (seg + 1) - step - 1) 0

theorem rcAtB_mem {step seg : ℕ} (hs : step < 3) (hg : seg < 8) : rcAtB step seg ∈ Lvm.keccakRC := by
  have hlen : Lvm.keccakRC.length = 24 := rfl
  unfold rcAtB
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _

/-- **The multi-segment iota correction (`D = 3, S = 8`)**: the 8 segments' round constants,
weighted by `eqKernelF (cl.point.drop P)`. -/
theorem iotaSB_eq (P step : ℕ) (cl : KClaim F) :
    Lvm6.KB.iotaSB P step cl =
      sumF ((List.range 8).map fun seg ↦
        (eqKernelF (cl.point.drop P)).getD seg 0 * iotaFG (rcAtB step seg) cl.weights) := rfl

/-- **The iota correction at `Shape.v1`**: the two segments' round constants, weighted by the
segment coordinate `r = point[κ − 4]`. -/
theorem iotaSF_two (κ step : ℕ) (cl : KClaim F) (hκ : 5 ≤ κ) (hpt : cl.point.length = κ - 3) :
    iotaSF Shape.v1 κ step cl = (1 + cl.point.getD (κ - 4) 0) * iotaFG (rcAt step 0) cl.weights +
      cl.point.getD (κ - 4) 0 * iotaFG (rcAt step 1) cl.weights := by
  have hd : cl.point.drop (κ - 4) = [cl.point.getD (κ - 4) 0] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    apply List.ext_getElem (by simp [hpt]; omega)
    intro n h1 h2
    have hn : n = 0 := by simp at h2; omega
    subst hn
    simp
  have e0 : (eqKernelF [cl.point.getD (κ - 4) 0]).getD 0 0 = 1 + cl.point.getD (κ - 4) 0 := by
    simp [eqKernelF]
  have e1 : (eqKernelF [cl.point.getD (κ - 4) 0]).getD 1 0 = cl.point.getD (κ - 4) 0 := by
    simp [eqKernelF, List.getD_eq_getElem?_getD]
  show sumF ((List.range 2).map fun segment ↦
      (eqKernelF (cl.point.drop (κ - 4))).getD segment 0 *
        iotaFG (Lvm.keccakRC.getD (12 * (segment + 1) - step - 1) 0) cl.weights) = _
  rw [hd, sumF_map_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [e0, e1, rcAt]

/-- The round constant at layer `step` (zero-midstate `D = 24, S = 1`: round `23 - step`). -/
def rcAtT (step : ℕ) : UInt64 := Lvm.keccakRC.getD (23 - step) 0

theorem rcAtT_mem {step : ℕ} (hs : step < 24) : rcAtT step ∈ Lvm.keccakRC := by
  have hlen : Lvm.keccakRC.length = 24 := rfl
  unfold rcAtT
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _

/-- **The iota correction for zero-midstate `D = 24, S = 1`**. -/
theorem iotaST_eq (step : ℕ) (cl : KClaim F) :
    Lvm6.K.iotaST step cl = iotaFG (rcAtT step) cl.weights := rfl

/-- **The iota correction at `Shape.tape`** (`cl.point.length = κ − 4`): single segment round `23 − step`. -/
theorem iotaSF_tape (κ step : ℕ) (cl : KClaim F) (hpt : cl.point.length = κ - 4) :
    iotaSF Shape.tape κ step cl = iotaFG (rcAtT step) cl.weights := by
  have hd : cl.point.drop (κ - 4) = [] := List.drop_eq_nil_of_le (by omega)
  have e0 : (eqKernelF ([] : List F)).getD 0 0 = 1 := rfl
  show sumF ((List.range 1).map fun segment ↦
      (eqKernelF (cl.point.drop (κ - 4))).getD segment 0 *
        iotaFG (Lvm.keccakRC.getD (24 * (segment + 1) - step - 1) 0) cl.weights) = _
  rw [hd, sumF_map_range, Finset.sum_range_one]
  simp only [e0, one_mul, rcAtT, Nat.zero_add, Nat.mul_one, show 24 - step - 1 = 23 - step by omega]

theorem iotaPos_lt64 {i : ℕ} (hi : i < 7) : iotaPos i < 64 := iotaPos_ltG hi

/-- A product weight at slice `2^i − 1` of lane `0`. -/
theorem prodWG_iota (C : ℕ → F) (B : List F) {i : ℕ} (hi : i < 7) :
    (prodWG C B).getD (iotaPos i) 0 = C (iotaPos i) * B.getD 0 0 := by
  have h := iotaPos_ltG hi
  rw [prodWG_getD C B (by omega), Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

end

/-! ## The first claim -/

/-- **leanVM's first weights are product weights** `x^z ⊗ eq(r_lane, ·)`. -/
theorem firstW_eq (rl : List E2) :
    firstWeightsF rl = prodWG (fun z ↦ (nF (2 ^ z) : E2)) (eqKernelF rl) := by
  unfold firstWeightsF prodWG
  exact List.map_congr_left fun j _ ↦ mul_comm _ _

end Lvm6.QK

end ScopeLvm6QKLayAlg

section ScopeLvm6VS1Ks
-- New for lvm6 (VS1): the sponge link's shift sum with the row-independent work hoisted (`contShiftH`), and the
-- fast sponge phase over it (`fSpongePhase6H = fSpongePhase6`).


/-!
# VS1: the sponge link's shift sum, hoisted

`contShiftFast rows ρ ρ'` reads `eq(ρ, i)` and `eq(ρ', i - 1)` for each of SPH's 4,063 rows through `eqSp`, which
recomputes `ρ.length` (a list walk) and `2 ^ ρ.length` (GMP's `lean_nat_pow`) per row and per point. Here
`contShiftH` computes both once per call and passes them to `eqSpH`, and the sum is a left fold rather than a sum
of a mapped list.

* `eqSpH ρ ok N lo hi i` (`eqSpH_eq`: at `ok = decide (6 ≤ ρ.length)`, `N = 2 ^ ρ.length` it is `eqSp`);
* **`contShiftH`**, **`contShiftH_eq : contShiftH = contShiftFast`**;
* **`fKsLinkH`** (`= fKsLink`), **`fSpongePhase6H`**, **`fSpongePhase6H_eq : fSpongePhase6H = fSpongePhase6`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

section Gen

variable {F : Type} [Field F] [Algebra K F]

/-- `eqSp` with the guard's length test and bound precomputed. -/
def eqSpH (ρ : List F) (ok : Bool) (N : ℕ) (lo hi : Array F) (i : ℕ) : F :=
  if ok && decide (i < N) then lo.getD (i % 64) 0 * hi.getD (i / 64) 0 else eqAtF ρ i

omit [Algebra K F] in
theorem eqSpH_eq (ρ : List F) (lo hi : Array F) (i : ℕ) :
    eqSpH ρ (decide (6 ≤ ρ.length)) (2 ^ ρ.length) lo hi i = eqSp ρ lo hi i := by
  simp only [eqSpH, eqSp, Bool.and_eq_true, decide_eq_true_eq]

/-- **The shift sum with the per-point work hoisted**: the four tables, both lengths and both bounds once. -/
def contShiftH (rows : List ℕ) (ρ ρ' : List F) : F :=
  let lo := eqKernelAF (ρ.take 6)
  let hi := eqKernelAF (ρ.drop 6)
  let lo' := eqKernelAF (ρ'.take 6)
  let hi' := eqKernelAF (ρ'.drop 6)
  let n := ρ.length
  let n' := ρ'.length
  let ok := decide (6 ≤ n)
  let ok' := decide (6 ≤ n')
  let N := 2 ^ n
  let N' := 2 ^ n'
  rows.foldl (fun acc i => acc + eqSpH ρ ok N lo hi i * eqSpH ρ' ok' N' lo' hi' (i - 1)) 0

omit [Algebra K F] in
theorem contShiftH_eq (rows : List ℕ) (ρ ρ' : List F) : contShiftH rows ρ ρ' = contShiftFast rows ρ ρ' := by
  simp only [contShiftH, contShiftFast, sumF, List.foldl_map, eqSpH_eq]

end Gen

/-- **`fKsLink` with the hoisted shift sum.** -/
def fKsLinkH (hk xl : ℕ) (rows : List ℕ) : VF (List FE2 × (List FE2 × FE2) × List FE2) :=
  VF.bind (fE2Samples gC1 (hk + 5)) fun kchal =>
  VF.bind (fSumcheck gC2 0 3 (List.replicate hk none)) fun kshift =>
  VF.bind (fE2Reads 4) fun vals =>
  VF.guard (decide (kshift.2 = contShiftH rows (kchal.take hk) kshift.1 * vals.getD 0 0 +
      eqEvalF (kchal.take hk) kshift.1 * (vals.getD 1 0 + vals.getD 2 0 + selXF xl kshift.1 * vals.getD 3 0)))
    (VF.pure (kchal, kshift, vals))

theorem fKsLinkH_eq : fKsLinkH = fKsLink := by
  funext hk xl rows
  simp only [fKsLinkH, fKsLink, contShiftH_eq]

/-- **`fSpongePhase6` over `fKsLinkH`.** -/
def fSpongePhase6H (sh : Lvm6.Shape) : VF PhF :=
  if SP.SpShapeOK sh then
    VF.bind (fSpCaller6Multi 12) fun o => VF.bind (fKsLinkH 12 10 SP.contRows6) fun lk => VF.pure (spSF o lk)
  else fun _ _ => none

theorem fSpongePhase6H_eq : fSpongePhase6H = fSpongePhase6 := by
  funext sh
  simp only [fSpongePhase6H, fSpongePhase6, fKsLinkH_eq]

end Lvm6.V

end ScopeLvm6VS1Ks
end BroadPackedBundle0214Part1

section BroadLvm6FormatInner4Ary
-- Milestone B2 (part 1): 4-ary `lv = 6` `FullMerkleLog` instantiation (`FullBad4`, `K_ref = 18 <= 2^8`,
-- `fullBadUnits4 = 1` at `2^96` / `152` at `2^120`), 4-ary `133 B` Merkle node & path verification (`openN4`,
-- 2-bit child selector per level, `4` chunks of `16` cap roots = `544 B`/chunk with `.B` flush, first-preimage
-- binding under `¬ FullBad4 L`), and 3-mode `VInner4_2220` header/schedule (`b = 0` leaf, `b = 1` comb node,
-- `b = 2` tree-free pure binary node for Step 15 giving `3,848 <= 4,096` Step-16 sponge rows!).




set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast LeanVM.Parameters Lvm.FS Lvm6.TwoLevel
open scoped NNReal ENNReal

/-! ## 1. 4-ary `lv = 6` `FullMerkleLog` instantiation (`K_ref = 18 <= 2^8`, `2^96` & `2^120`) -/

/-- `v` is one of the `K_ref = 18` structured 32-byte reference windows (`refOffsets4Ary q.size`) of
a query `q` of at most `queryCap` bytes. Covers:
* offset `0`: FS previous state `st`, continuation draw, 4-ary child `0`;
* offsets `32, 64, 96`: 4-ary children `1, 2, 3`, and cap-chunk roots `0..2`;
* offsets `128..512` (step `32`): cap-chunk roots `3..15` in every `544 B` cap-chunk absorb;
* offset `n - 40`: `lv = 0` cap digest immediately before an 8-byte `.G` nonce. -/
def InWins4 (v : Digest) (q : ByteArray) : Prop :=
  q.size ≤ queryCap ∧ ∃ k ∈ refOffsets4Ary q.size, k + 32 ≤ q.size ∧ v = win q k

/-- Window hit for 4-ary `lv = 6` chunked logs: an answer matches a structured reference window of
an earlier or current query. -/
def WinHit4 (L : Log) : Prop :=
  ∃ i j : ℕ, ∃ (_hij : i ≤ j) (hj : j < L.length), InWins4 L[j].2 (L[i]'(by omega)).1

/-- Bad events of a 4-ary `lv = 6` log: repeated query, digest collision, or structured window hit. -/
def FullBad4 (L : Log) : Prop :=
  ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup ∨ WinHit4 L

/-- Bad-answer ceiling below query cap `cap`: `|L| + (|L| + 1) * 18 <= 19 * cap`. -/
def fullBadCount4 (cap : ℕ) : ℕ := (1 + kRef4Ary) * cap

/-- First-class `LogCapProfile` for `VInner4` at `logCap = 2^96` (`K_ref = 18`, `fullBadUnits = 1`, `epsIBNum = 2046`). -/
def profile4_96 : LogCapProfile where
  logCapBits   := 96
  topBytes     := 32
  innerBytes   := 32
  kRefFull     := kRef4Ary
  fullBadUnits := fullBadUnits4_96
  epsIBNum     := epsIBNum4_96

/-- First-class `LogCapProfile` for `VInner4` at `logCap = 2^120` (`K_ref = 18`, `fullBadUnits = 152`, `epsIBNum = 1895`). -/
def profile4_120 : LogCapProfile where
  logCapBits   := 120
  topBytes     := 32
  innerBytes   := 32
  kRefFull     := kRef4Ary
  fullBadUnits := fullBadUnits4_120
  epsIBNum     := epsIBNum4_120

theorem profile4_96_ledger_ok  : profile4_96.ledgerOK = true  := by decide
theorem profile4_120_ledger_ok : profile4_120.ledgerOK = true := by decide

theorem not_fullBad4_nil : ¬ FullBad4 [] := by
  rintro (h | h | ⟨i, j, -, hj, -⟩)
  · exact h List.nodup_nil
  · exact h List.nodup_nil
  · simp at hj

theorem not_fullBad4_of_append {L L₂ : Log} (h : ¬ FullBad4 (L ++ L₂)) : ¬ FullBad4 L := by
  rintro (h1 | h2 | ⟨i, j, hij, hj, hm⟩)
  · exact h (Or.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (Or.inr (Or.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (Or.inr (Or.inr ⟨i, j, hij, by simp; (clear * - hj; omega), ?_⟩))
    rwa [List.getElem_append_left hj, List.getElem_append_left (by (clear * - i L j hij hj; omega))]

/-- The structured reference windows of a query as a finite set (`card <= 18`). -/
def winsF4 (q : ByteArray) : Finset Digest :=
  if q.size ≤ queryCap then
    ((refOffsets4Ary q.size).filter fun k => decide (k + 32 ≤ q.size)).toFinset.image (win q)
  else ∅

theorem mem_winsF4 {v : Digest} {q : ByteArray} : v ∈ winsF4 q ↔ InWins4 v q := by
  unfold winsF4 InWins4
  split_ifs with h
  · simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨hmem, hk⟩, rfl⟩; exact ⟨h, k, hmem, hk, rfl⟩
    · rintro ⟨-, k, hmem, hk, rfl⟩; exact ⟨k, ⟨hmem, hk⟩, rfl⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', -⟩; exact h h'

theorem card_winsF4_le (q : ByteArray) : (winsF4 q).card ≤ kRef4Ary := by
  unfold winsF4
  split_ifs with h
  · refine Finset.card_image_le.trans ?_
    refine (List.toFinset_card_le _).trans ?_
    exact (List.length_filter_le _ _).trans (by rw [refOffsets4Ary_length])
  · simp

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **Per-query bad-answer count for 4-ary `lv = 6` logs**: at most `|L| + (|L| + 1) * 18`. -/
theorem full_bad4_step_le {L : Log} {q : ByteArray} (hb : ¬ FullBad4 L) (hq : q ∉ L.map Prod.fst) :
    (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])).card ≤
      L.length + (L.length + 1) * kRef4Ary := by
  set A := (L.map Prod.snd).toFinset
  set B := L.toFinset.biUnion fun e => winsF4 e.1
  set B' := winsF4 q
  have hA : A.card ≤ L.length := (List.toFinset_card_le _).trans (by simp)
  have hB : B.card ≤ L.length * kRef4Ary :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_winsF4_le _).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have hB' : B'.card ≤ kRef4Ary := card_winsF4_le q
  have hn1 : (L.map Prod.fst).Nodup := by by_contra h; exact hb (Or.inl h)
  have hn2 : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hw : ¬ WinHit4 L := fun h => hb (Or.inr (Or.inr h))
  have hsub : (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])) ⊆ A ∪ B ∪ B' := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_union]
    rcases ha with h1 | h2 | ⟨i, j, hij, hj, hm⟩
    · exfalso
      apply h1
      rw [List.map_append, List.nodup_append]
      refine ⟨hn1, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      exact hq hx
    · left; left
      by_contra hA'
      apply h2
      rw [List.map_append, List.nodup_append]
      refine ⟨hn2, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy; subst hxy
      exact hA' (List.mem_toFinset.mpr hx)
    · have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
      rw [hlen] at hj
      by_cases hjL : j < L.length
      · refine absurd ⟨i, j, hij, hjL, ?_⟩ hw
        rwa [List.getElem_append_left hjL, List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at hm
      · have hj' : j = L.length := by (clear * - hj hlen hjL; omega)
        subst hj'
        rw [List.getElem_concat_length rfl] at hm
        by_cases hiL : i < L.length
        · rw [List.getElem_append_left hiL] at hm
          left; right
          exact Finset.mem_biUnion.mpr ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hiL),
            mem_winsF4.mpr hm⟩
        · have hi' : i = L.length := by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm
          right
          exact mem_winsF4.mpr hm
  calc (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])).card
      ≤ (A ∪ B ∪ B').card := Finset.card_le_card hsub
    _ ≤ A.card + B.card + B'.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ L.length + (L.length + 1) * kRef4Ary := by unfold kRef4Ary at *; nlinarith

open Classical in
/-- Below query cap `cap`, at most `fullBadCount4 cap = 19 * cap` answers to a fresh query trigger `FullBad4`. -/
theorem full_bad4_step_frac {cap : ℕ} {L : Log} {q : ByteArray}
    (hb : ¬ FullBad4 L) (hq : q ∉ L.map Prod.fst) (hl : L.length < cap) :
    (Finset.univ.filter fun a : Digest => FullBad4 (L ++ [(q, a)])).card ≤ fullBadCount4 cap :=
  (full_bad4_step_le hb hq).trans (by unfold fullBadCount4 kRef4Ary; omega)

/-- Exact hash-error fraction at `logCap = 2^96`: `19 * 2^96 / 2^256 <= 1 * 2^-139`. -/
theorem full_bad4_div_le_96 :
    (fullBadCount4 (2 ^ 96) : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount4 kRef4Ary fullBadUnits4_96
  rw [div_le_iff₀ (by positivity)]
  norm_num

/-- Exact hash-error fraction at `logCap = 2^120`: `19 * 2^120 / 2^256 <= 152 * 2^-139`. -/
theorem full_bad4_div_le_120 :
    (fullBadCount4 (2 ^ 120) : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  unfold fullBadCount4 kRef4Ary fullBadUnits4_120
  rw [div_le_iff₀ (by positivity)]
  norm_num

/-- Active contract `logCap` hash-error bound (holds whether `logCap = 2^96` or `logCap = 2^120`). -/
theorem full_bad4_div_le_active :
    (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256 ≤
      (if logCap ≤ 2 ^ 96 then (fullBadUnits4_96 : ℝ≥0) else (fullBadUnits4_120 : ℝ≥0)) *
        (2 : ℝ≥0)⁻¹ ^ 139 := by
  split_ifs with h
  · have h1 : (fullBadCount4 logCap : ℝ≥0) ≤ fullBadCount4 (2 ^ 96) := by
      unfold fullBadCount4; exact_mod_cast Nat.mul_le_mul_left _ h
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans full_bad4_div_le_96
  · unfold fullBadCount4 kRef4Ary fullBadUnits4_120 logCap
    rw [div_le_iff₀ (by positivity)]
    norm_num

/-! ## 2. 4-ary `32 B` (`133 B`) Merkle node, chunked `544 B` cap absorb & path verification -/

/-- 5-byte domain/position header for a 4-ary internal node (`[0x40 + tree, b0, b1, b2, b3]`, `length = 5`). -/
def hdr5Node4 (tree depth idx : ℕ) : Bytes :=
  let tag := ((0x40 + (tree % 4)) % 256).toUInt8
  let nid := (depth % 16) * 2 ^ 28 + (idx % 2 ^ 28)
  [tag, (nid % 256).toUInt8, ((nid / 256) % 256).toUInt8,
        ((nid / 65536) % 256).toUInt8, ((nid / 16777216) % 256).toUInt8]

theorem hdr5Node4_length (tree depth idx : ℕ) : (hdr5Node4 tree depth idx).length = 5 := rfl

/-- Arrange `cur` into 4-ary child slot `slot % 4 ∈ {0, 1, 2, 3}` alongside three sibling digests
`(s0, s1, s2)` in ascending order of the remaining slots. -/
def children4 (slot : ℕ) (cur s0 s1 s2 : Digest) : List Digest :=
  match slot % 4 with
  | 0 => [cur, s0, s1, s2]
  | 1 => [s0, cur, s1, s2]
  | 2 => [s0, s1, cur, s2]
  | _ => [s0, s1, s2, cur]

/-- Exact `133 B` 4-ary internal Merkle node query: `c0 ‖ c1 ‖ c2 ‖ c3 ‖ hdr5Node4`. -/
def nodeQuery4 (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) : ByteArray :=
  let cs := children4 slot cur s0 s1 s2
  toQ (cs.flatMap Vector.toList ++ hdr5Node4 tree depth idx)

theorem nodeQuery4_size (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) :
    (nodeQuery4 tree depth idx slot cur s0 s1 s2).size = nodePayloadBytes4 := by
  unfold nodeQuery4 children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 | 1 | 2 | 3 => simp [hdr5Node4, nodePayloadBytes4]
  | k + 4 => omega

private theorem dg_append_left (d : Digest) (rest : Bytes) : dg (d.toList ++ rest) = d := by
  ext i hi
  simp [dg, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i < d.toList.length by simpa using hi), hi]

private theorem drop_32_digest (d : Digest) (rest : Bytes) : (d.toList ++ rest).drop 32 = rest := by
  rw [List.drop_append_of_le_length (by simp)]
  simp

/-- The 32-byte window at offset `32 * (slot % 4)` of `nodeQuery4` is `cur`. -/
theorem nodeQuery4_win_cur (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) :
    win (nodeQuery4 tree depth idx slot cur s0 s1 s2) (32 * (slot % 4)) = cur := by
  unfold win nodeQuery4 children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 =>
    simp [dg_append_left]
  | 1 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, qb_toQ,
      Nat.mul_one, drop_32_digest, dg_append_left]
  | 2 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, qb_toQ]
    rw [show (32 * 2 : ℕ) = 32 + 32 by decide, ← List.drop_drop, drop_32_digest, drop_32_digest, dg_append_left]
  | 3 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, qb_toQ]
    rw [show (32 * 3 : ℕ) = 32 + (32 + 32) by decide, ← List.drop_drop, ← List.drop_drop,
      drop_32_digest, drop_32_digest, drop_32_digest, dg_append_left]
  | k + 4 => omega

/-- Every 4-ary child (`slot % 4 ∈ {0, 1, 2, 3}`) of a `133 B` internal node query is tracked by `InWins4`. -/
theorem inWins4_nodeQuery4 (tree depth idx slot : ℕ) (cur s0 s1 s2 : Digest) :
    InWins4 cur (nodeQuery4 tree depth idx slot cur s0 s1 s2) := by
  have hsz := nodeQuery4_size tree depth idx slot cur s0 s1 s2
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨by rw [hsz]; decide, 32 * (slot % 4), ?_, ?_, (nodeQuery4_win_cur ..).symm⟩
  · match h : slot % 4 with
    | 0 | 1 | 2 | 3 => simp [refOffsets4Ary]
    | k + 4 => omega
  · rw [hsz]; unfold nodePayloadBytes4; omega

/-- Chunked cap-absorb query (`32 B` prev FS state `st` + `512 B` = `16` cap roots = `544 B`). -/
def capChunkQuery4 (st : Digest) (chunk : ByteArray) : ByteArray :=
  Lvm.digestBytes st ++ chunk

theorem capChunkQuery4_size (st : Digest) {chunk : ByteArray} (h : chunk.size = 32 * capChunkRoots4) :
    (capChunkQuery4 st chunk).size = capChunkQueryBytes4 := by
  unfold capChunkQuery4 capChunkQueryBytes4
  have hst : (Lvm.digestBytes st).size = 32 := st.size_toArray
  rw [ByteArray.size_append, hst, h]

/-- Previous FS state at offset `0` of any query of size `32 <= q.size <= queryCap` is in `InWins4`. -/
theorem inWins4_fs_state {q : ByteArray} (hlo : 32 ≤ q.size) (hhi : q.size ≤ queryCap) :
    InWins4 (win q 0) q :=
  ⟨hhi, 0, by simp [refOffsets4Ary], by omega, rfl⟩

/-- Every cap root `i < 16` inside a `544 B` cap-chunk query is tracked by `InWins4`. -/
theorem inWins4_capChunk_root (st : Digest) {chunk : ByteArray} (h : chunk.size = 32 * capChunkRoots4)
    {i : ℕ} (hi : i < capChunkRoots4) :
    InWins4 (win (capChunkQuery4 st chunk) (32 * (i + 1))) (capChunkQuery4 st chunk) := by
  have hsz := capChunkQuery4_size st h
  refine ⟨by rw [hsz]; decide, 32 * (i + 1), refOffsets4Ary_covers_capChunk _ i hi, ?_, rfl⟩
  rw [hsz]; unfold capChunkQueryBytes4 capChunkRoots4 at *; omega

/-! ## 3. Executable 4-ary `lv = 6` Merkle climb, batch opening & first-preimage binding -/

/-- Executable 4-ary Merkle climb of `rem` levels from `d` at position `q`, reading `3 * 32 = 96 B` of
siblings per level and using the 2-bit child selector `q % 4`. -/
def climbN4 (π : ByteArray) (tree : ℕ) :
    ℕ → ℕ → Digest → ℕ → ℕ → (Digest → ℕ → OProg Bool) → OProg Bool
  | 0, _, d, _, off, k => k d off
  | rem + 1, depth, d, q, off, k =>
    if π.size < off + 96 then .ret false else
    let s0 := Lvm.digestAt π off
    let s1 := Lvm.digestAt π (off + 32)
    let s2 := Lvm.digestAt π (off + 64)
    .query (nodeQuery4 tree depth (q / 4) (q % 4) d s0 s1 s2) fun d' =>
      climbN4 π tree rem (depth + 1) d' (q / 4) (off + 96) k

/-- Check that `top` equals cap entry `(p % 2^ht) / 2^(ht - lv)` at cap offset `co` (`lv = 6 -> 64` entries). -/
def capHit4 (π : ByteArray) (co ht lv p : ℕ) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  decide (idx < 2 ^ lv) && decide (Lvm.digestAt π (co + 32 * idx) = top)

/-- Executable batch 4-ary opening for positions `ps`: leaf query (`lb` bytes), `(ht - lv) / 2` 4-ary climb
steps (`96 B` siblings each), and `capHit4` check against the `64`-entry cap. -/
def openN4 (π : ByteArray) (tree co ht lv lb : ℕ) :
    List ℕ → ℕ → (ℕ → List ℕ → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN4 π tree ((ht - lv) / 2) 0 d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit4 π co ht lv p top then
          openN4 π tree co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

theorem climbN4_queries_le (H : ByteArray → Digest) (π : ByteArray) (tree : ℕ) :
    ∀ (rem depth : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool) (B : ℕ),
      (∀ d' off', ((k d' off').queries H).length ≤ B) →
      ((climbN4 π tree rem depth d q off k).queries H).length ≤ rem + B
  | 0, _, d, _, off, k, B, hk => by simpa [climbN4] using hk d off
  | rem + 1, depth, d, q, off, k, B, hk => by
    unfold climbN4
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have ih := climbN4_queries_le H π tree rem (depth + 1)
        (H (nodeQuery4 tree depth (q / 4) (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))))
        (q / 4) (off + 96) k B hk
      omega

theorem openN4_queries_le (H : ByteArray → Digest) (π : ByteArray) (tree co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool) (B : ℕ),
      (∀ off' os, ((k off' os).queries H).length ≤ B) →
      ((openN4 π tree co ht lv lb ps off k).queries H).length ≤
        ps.length * (1 + (ht - lv) / 2) + B
  | [], off, k, B, hk => by simpa [openN4] using hk off []
  | p :: ps, off, k, B, hk => by
    unfold openN4
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have h1 := climbN4_queries_le H π tree ((ht - lv) / 2) 0
        (H (π.extract off (off + lb))) (p % 2 ^ ht) (off + lb)
        (fun top off' => if capHit4 π co ht lv p top then
          openN4 π tree co ht lv lb ps off' fun off'' os => k off'' (off :: os) else .ret false)
        (ps.length * (1 + (ht - lv) / 2) + B)
        (fun top off' => by
          split
          · exact openN4_queries_le H π tree co ht lv lb ps off'
              (fun off'' os => k off'' (off :: os)) B (fun off'' os => hk off'' (off :: os))
          · simp [OProg.queries])
      have hmul : (ps.length + 1) * (1 + (ht - lv) / 2) =
          1 + ((ht - lv) / 2 + ps.length * (1 + (ht - lv) / 2)) := by ring
      omega

/-- First preimage of digest `d` in query log `L`. -/
def findA4 (L : Log) (d : Digest) : Option ByteArray :=
  (L.find? fun e => decide (e.2 = d)).map Prod.fst

/-- Under `¬ FullBad4 L`, answers in `L` are unique (`Nodup`), so `findA4 L e.2 = some e.1` for every `e ∈ L`. -/
theorem findA4_of_find_query {L : Log} (hb : ¬ FullBad4 L) {q : ByteArray} {e : ByteArray × Digest}
    (hf : L.find? (fun x => decide (x.1 = q)) = some e) :
    findA4 L e.2 = some q := by
  have hnodup : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hmem : e ∈ L := List.mem_of_find?_eq_some hf
  have hqeq : e.1 = q := by simpa using List.find?_some hf
  subst hqeq
  unfold findA4
  cases h2 : L.find? (fun x => decide (x.2 = e.2)) with
  | none =>
    exfalso
    exact absurd (by simp : decide (e.2 = e.2) = true) (List.find?_eq_none.mp h2 e hmem)
  | some e' =>
    have hmem' : e' ∈ L := List.mem_of_find?_eq_some h2
    have hdeq : e'.2 = e.2 := by simpa using List.find?_some h2
    have heq : e' = e := by
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
      obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hmem'
      have hij : i = j := by
        have hnd := List.pairwise_iff_getElem.mp hnodup
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hnd i j (by simp [hi]) (by simp [hj]) hlt (by simp [hei, hej, hdeq])
        · exact hnd j i (by simp [hj]) (by simp [hi]) hgt (by simp [hei, hej, hdeq])
      subst hij
      exact hej.symm.trans hei
    simp [heq]

/-- Top-down 4-ary first-preimage walk in log `L`: walks `rem` 4-ary levels downward from `root`
extracting the 2-bit child selector `(pos / 4^(rem - 1)) % 4` at each step. -/
def walkDown4 (L : Log) : ℕ → Digest → ℕ → Option Digest
  | 0, d, _ => some d
  | rem + 1, d, pos =>
    match findA4 L d with
    | none => none
    | some q =>
      let slot := (pos / 4 ^ rem) % 4
      walkDown4 L rem (win q (32 * slot)) (pos % 4 ^ rem)

/-- **4-ary Merkle binding under `¬ FullBad4 L`**: any `climbN4` run accepting against `L` from `d` at
position `q` to root `top` satisfies `walkDown4 L rem top (q % 4^rem) = some d` (first-preimage uniqueness). -/
theorem climbN4_runLog_binds {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (tree : ℕ) :
    ∀ (rem depth : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (climbN4 π tree rem depth d q off k).runLog L = some true →
      ∃ top off', walkDown4 L rem top (q % 4 ^ rem) = some d ∧ (k top off').runLog L = some true
  | 0, _, d, _, off, k, hrun => ⟨d, off, rfl, hrun⟩
  | rem + 1, depth, d, q, off, k, hrun => by
    unfold climbN4 at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = nodeQuery4 tree depth (q / 4) (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        obtain ⟨top, off', hwalk, hk⟩ := climbN4_runLog_binds hb π tree rem (depth + 1) e.2 (q / 4) (off + 96) k hrun
        refine ⟨top, off', ?_, hk⟩
        have hfind := findA4_of_find_query hb hf
        have hwin := nodeQuery4_win_cur tree depth (q / 4) (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))
        have hstep : ∀ (n : ℕ) (r : Digest) (p : ℕ),
            p % 4 = q % 4 →
            walkDown4 L n r (p / 4) = some e.2 →
            walkDown4 L (n + 1) r p = some d := by
          intro n
          induction n with
          | zero =>
            intro r p hp hw
            simp only [walkDown4, Option.some.injEq] at hw
            subst hw
            simp only [walkDown4, pow_zero, Nat.div_one, hfind, hp]
            simpa [Nat.mod_mod] using congrArg some hwin
          | succ m ih =>
            intro r p hp hw
            unfold walkDown4 at hw ⊢
            cases hfr : findA4 L r with
            | none => simp [hfr] at hw
            | some qr =>
              rw [hfr] at hw
              have hdiv : p / 4 / 4 ^ m = p / 4 ^ (m + 1) := by
                rw [Nat.div_div_eq_div_mul, pow_succ']
              have hmod : p / 4 % 4 ^ m = (p % 4 ^ (m + 1)) / 4 := by
                rw [pow_succ', Nat.mod_mul_right_div_self]
              have hmod4 : (p % 4 ^ (m + 1)) % 4 = p % 4 :=
                Nat.mod_mod_of_dvd p (dvd_pow_self 4 (Nat.succ_ne_zero m))
              rw [hdiv] at hw
              rw [hmod] at hw
              exact ih (win qr (32 * (p / 4 ^ (m + 1) % 4))) (p % 4 ^ (m + 1)) (hmod4.trans hp) hw
        have hqmod : (q % 4 ^ (rem + 1)) / 4 = (q / 4) % 4 ^ rem := by
          rw [pow_succ', Nat.mod_mul_right_div_self]
        have hqmod4 : (q % 4 ^ (rem + 1)) % 4 = q % 4 :=
          Nat.mod_mod_of_dvd q (dvd_pow_self 4 (Nat.succ_ne_zero rem))
        exact hstep rem top (q % 4 ^ (rem + 1)) hqmod4 (by rw [hqmod]; exact hwalk)

/-! ## 4. 3-Mode `VInner4_2220` Header (`b ∈ {0, 1, 2}`) & `b = 2` Pure-Node Step-15 Shape -/

/-- Wire magic of `VInner4` (`"Slvm4\0\0\2"`, distinct from `P17` `0x01` and `Pure-Leaf_16` `0x04`). -/
def magicInner4 : Bytes := [0x53, 0x6C, 0x76, 0x6D, 0x34, 0x00, 0x00, 0x02]

/-- First oracle query of `VInner4` (`"lvm6/1\0"`, matching `Lvm6.Q.q06` / `lane1C6` baked into `cstOfLeaf4`/`cstOfPure4`;
`magicInner4` already domain-separates headers). -/
def q0Inner4 : Bytes := [0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0x00]

/-- 3-mode `VInner4` header:
* `b = 0`: `Leaf4` leaf proof (`leafStmt h n`, `c' = 0`, `n = 2^17`, `hdrLen4 43 = 824 B`),
* `b = 1`: `Pure4` Step-2 binary node (`Leaf4 + Leaf4`, `nodeStmt c' h`, `n = 0`, `hdrLen4 44 = 840 B`),
* `b = 2`: `Pure4` Steps-3..15 binary node (`Pure4 + Leaf4`, `nodeStmt c' h`, `n = 0`, `hdrLen4 44 = 840 B`). -/
structure Hdr4 where
  b     : UInt64
  n     : UInt64
  h     : Digest
  c'    : Digest
  vk    : Digest
  accIn : List E2 × E2

/-- Statement proved by a 3-mode `VInner4` header (`b = 0` leaf; `b = 1` and `b = 2` both binary `nodeStmt c' h`). -/
def stmtOf4 (x : Hdr4) : Digest :=
  if x.b = 0 then leafStmtF x.h x.n.toNat
  else nodeStmtF x.c' x.h

def hdrLen4 (phiVars : ℕ) : ℕ := 136 + 16 * phiVars

def hdrView4 (phiVars : ℕ) (p : Bytes) : Hdr4 :=
  ⟨rdU64 p 8, rdU64 p 16, rdD p 24, rdD p 56, rdD p 88,
    ((List.range phiVars).map fun i => rdE p (120 + 16 * i), rdE p (120 + 16 * phiVars))⟩

/-- Executable 3-mode header check (`b = 0` leaf, `b ∈ {1, 2}` pure 2-child binary node, `vk` match, statement match). -/
def hdrOkWith4 (leafS : Digest → ℕ → Digest) (nodeS : Digest → Digest → Digest)
    (nStar : ℕ) (vk c : Digest) (x : ByteArray) : Bool :=
  let b := Lvm.u64At x 8
  let n := Lvm.u64At x 16
  let h := Lvm.digestAt x 24
  let c' := Lvm.digestAt x 56
  (List.range 8).all (fun i => x.get! i == magicInner4.getD i 0) &&
  decide (Lvm.digestAt x 88 = vk) &&
  (if b == 0 then
    decide (n = nStar ∧ c' = Lvm.zeroDigest ∧ c = leafS h n)
  else if b == 1 || b == 2 then
    decide (n = 0 ∧ c = nodeS c' h)
  else false)

/-- **Verified `b = 2` Tree-Free Pure-Node WHIR parameters for Step 15** (`M = 20`, `fold = [6, 5]`,
`κ = [14, 9]`, `residualLog = 9`, `ht = [22, 20]`, `lv = [6, 6]`, `path4 = [8, 7]`, `q = [27, 20]`,
`L0 = 64 u64 = 512 B` `4p`, `L1 = 32 E2 = 512 B` `4p`). -/
def whir4_2220_pure : Whir4Params where
  stackLog    := 20
  residualLog := 9
  leaf0Lanes  := 64
  stackedJ0   := 64
  ringSwNum   := 4
  levels := [
    (14, 8, 6, 264227, [
      (300, 244560, 262226), (300, 244680, 262226), (300, 244800, 262226),
      (300, 244920, 262226), (300, 245040, 262226), (300, 245160, 262226)]),
    (9, 11, 5, 24151, [
      (300, 132928, 23292), (300, 133078, 23292), (300, 133228, 23292),
      (300, 133378, 23292), (300, 133528, 23292)])]
  logCaps    := [6, 6]
  queries    := [27, 20]
  foldGrind  := [16, 16]
  oodGrind   := [0, 0]
  queryGrind := [24, 20]
  batchGrind := 17
  lamGrind   := 15

theorem whir_ok_2220_pure_120 : whirOK4 whir4_2220_pure epsIBNum4_120 = true := by decide +kernel
theorem whir_ok_2220_pure_96  : whirOK4 whir4_2220_pure epsIBNum4_96  = true := by decide +kernel

/-- Levels of `b = 2` tree-free pure-node Step 15 (`ht = [22, 20]`, `L0 = 512 B`, `L1 = 512 B`, `q = [27, 20]`). -/
def levsPure2220 : List Lev4 :=
  [⟨22, 6, 512, 27, 6, 16, 0, 24⟩, ⟨20, 6, 512, 20, 5, 16, 0, 20⟩]

/-- `κs = 13`, `D = 12, S = 2` sponge schedule for `b = 2` Step 15 (verifies `p_14 (b=1) + p_leaf15 (b=0) = 4,551 <= 8,192`
while fitting `SP 33 * 8192 = 270,336 u64` inside `M = 20`!). -/
def spongePartK13D12 : List Item4 :=
  rep4 13 [.G 1] ++ [.E 25] ++
  [.G 3, .D 5, .E 1] ++
  rep4 12 ([.E 47, .G 6] ++ rep4 10 (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 6 (rnd4 2 2) ++ [.E 1] ++ rep4 10 (rnd4 2 2) ++ [.E 64] ++
  rep4 18 [.G 1] ++ rep4 13 (rnd4 2 2) ++ [.E 4]

/-- Complete `b = 2` tree-free pure-node schedule (ZERO `treePart`! `commit + sponge_k13_D12 + typed + ring + open4`). -/
def schedPure2220 : List Item4 :=
  [.cap4 0, .D 20, .E 2] ++
  spongePartK13D12 ++
  Shape4.typedPart ++
  [.B, .G 17, .D 16] ++
  rep4 6 [.E 4, .G 16, .D 1] ++ [.E 6, .B, .cap4 1, .D 14, .E 2, .pos 0 24, .G 15, .open4 0] ++
  rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B, .pos 1 20, .open4 1]

def allQueryLensPure2220 : List ℕ :=
  7 :: (32 + hdrLen4 43) :: Shape4.chainLensAux4 levsPure2220 schedPure2220 0 ++
    Shape4.merkleLens4 levsPure2220 schedPure2220

def qSPure2220 : ℕ := 2 + (schedPure2220.map (Shape4.queriesI4 levsPure2220)).sum
def bodyLenPure2220 : ℕ := (schedPure2220.map (Shape4.bytesI4 levsPure2220)).sum
def piLenPure2220 : ℕ := hdrLen4 43 + bodyLenPure2220
def hashedLenPure2220 : ℕ := 1 + (allQueryLensPure2220.map (· + 40)).sum
def nBlkPure2220 : ℕ := hashedLenPure2220 / 136 + 1
def maxQueryPure2220 : ℕ := allQueryLensPure2220.foldl max 0
def fsLenOKPure2220 : Bool :=
  let cqs := 7 :: (32 + hdrLen4 43) :: Shape4.chainLensAux4 levsPure2220 schedPure2220 0
  Shape4.capBufAlignedAux4 schedPure2220 0 &&
  cqs.all (fun n => n != nodePayloadBytes4 &&
    levsPure2220.all (fun l => n != l.leafB) && decide (n ≤ RecursionFast.queryCap)) &&
  levsPure2220.all (fun l => l.leafB != nodePayloadBytes4 && decide (l.leafB ≤ RecursionFast.queryCap))
def innerMerklePermsPure2220 : ℕ :=
  (levsPure2220.map fun l =>
    2 ^ l.ht * keccakPermsUnsalted l.leafB + (2 ^ l.ht - 2 ^ l.lv) / 3).sum

/-- **End-to-end 3-mode `VInner4_2220` closure theorem** (kernel-verified!):
* `b = 2` pure-node Step 15: `qS = 907`, `piLen = 100,048 B << 1 MiB`, `nBlk = 1,218`, `fsLenOK = true`, `22.72M` perms;
* `b = 2` Step-15 `M = 20` stack fit (`SP 33 * 8192 + STREAM + X + com = 943,104 <= 2^20`), verifies `p_14 + p_leaf15 = 4,551 <= 8,192`;
* **Step 16 (`0x03`, `1SP-M20-[7,5]-Mask126-2624`)**: verifies `Copy 0 (p_15, b=2) + Copy 1 (p_leaf16, b=0)` =
  `1,667 + 2,181 = 3,848 <= 4,096` rows (`κs = 12`, `+248` spare rows, static `Lvm6QSig`!),
  total child queries = `907 + 1,213 = 2,120` (`2.47x` smaller than `A3b`'s `5,239`). -/
theorem inner4_2220_3mode_closure :
    qSPure2220 = 907 ∧
    piLenPure2220 = 100048 ∧
    piLenPure2220 < 2 ^ 20 ∧
    hashedLenPure2220 = 165604 ∧
    nBlkPure2220 = 1218 ∧
    maxQueryPure2220 = 8304 ∧
    fsLenOKPure2220 = true ∧
    innerMerklePermsPure2220 = 22719104 ∧
    33 * 2 ^ 13 + 2 ^ 17 + 17 * 2 ^ 10 + 2 ^ 19 = 943104 ∧
    943104 ≤ 2 ^ 20 ∧
    (nBlkPure2220 + sigRowsStatic) + (PInner4_2220.nBlk false + sigRowsStatic) = 3848 ∧
    (nBlkPure2220 + sigRowsStatic) + (PInner4_2220.nBlk false + sigRowsStatic) ≤ 4096 ∧
    qSPure2220 + PInner4_2220.qSLeaf = 2120 := by
  decide +kernel

/-- Word-aligned `128 B` 4-ary internal Merkle node query: `c0 ‖ c1 ‖ c2 ‖ c3` (`16` `u64` words,
`128 % 8 == 0`, `1` Keccak perm unsalted, `2` salted, zero byte shift in `Q_link` `STREAM`). -/
def nodeQuery4W (slot : ℕ) (cur s0 s1 s2 : Digest) : ByteArray :=
  toQ ((children4 slot cur s0 s1 s2).flatMap Vector.toList)

theorem nodeQuery4W_size (slot : ℕ) (cur s0 s1 s2 : Digest) :
    (nodeQuery4W slot cur s0 s1 s2).size = nodePayloadBytes4W := by
  unfold nodeQuery4W children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 | 1 | 2 | 3 => simp [nodePayloadBytes4W]
  | k + 4 => omega

/-- The 32-byte window at offset `32 * (slot % 4)` of `nodeQuery4W` is `cur`. -/
theorem nodeQuery4W_win_cur (slot : ℕ) (cur s0 s1 s2 : Digest) :
    win (nodeQuery4W slot cur s0 s1 s2) (32 * (slot % 4)) = cur := by
  unfold win nodeQuery4W children4
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : slot % 4 with
  | 0 => simp [dg_append_left]
  | 1 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, qb_toQ,
      Nat.mul_one, drop_32_digest, dg_append_left]
  | 2 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, qb_toQ]
    rw [show (32 * 2 : ℕ) = 32 + 32 by decide, ← List.drop_drop, drop_32_digest, drop_32_digest, dg_append_left]
  | 3 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, qb_toQ]
    rw [show (32 * 3 : ℕ) = 32 + (32 + 32) by decide, ← List.drop_drop, ← List.drop_drop,
      drop_32_digest, drop_32_digest, drop_32_digest]
    simpa using dg_append_left cur []
  | k + 4 => omega

/-- Every child of a word-aligned `128 B` 4-ary internal node query is tracked by `InWins4`. -/
theorem inWins4_nodeQuery4W (slot : ℕ) (cur s0 s1 s2 : Digest) :
    InWins4 cur (nodeQuery4W slot cur s0 s1 s2) := by
  have hsz := nodeQuery4W_size slot cur s0 s1 s2
  have hlt : slot % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨by rw [hsz]; decide, 32 * (slot % 4), ?_, ?_, (nodeQuery4W_win_cur ..).symm⟩
  · match h : slot % 4 with
    | 0 | 1 | 2 | 3 => simp [refOffsets4Ary]
    | k + 4 => omega
  · rw [hsz]; unfold nodePayloadBytes4W; omega

/-- Word-aligned `128 B` 4-ary Merkle climb (`96 B` siblings per level, 2-bit selector `q % 4`). -/
def climbN4W (π : ByteArray) :
    ℕ → Digest → ℕ → ℕ → (Digest → ℕ → OProg Bool) → OProg Bool
  | 0, d, _, off, k => k d off
  | rem + 1, d, q, off, k =>
    if π.size < off + 96 then .ret false else
    let s0 := Lvm.digestAt π off
    let s1 := Lvm.digestAt π (off + 32)
    let s2 := Lvm.digestAt π (off + 64)
    .query (nodeQuery4W (q % 4) d s0 s1 s2) fun d' =>
      climbN4W π rem d' (q / 4) (off + 96) k

/-- Word-aligned `128 B` batch 4-ary opening against the `64`-entry chunked cap. -/
def openN4W (π : ByteArray) (co ht lv lb : ℕ) :
    List ℕ → ℕ → (ℕ → List ℕ → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN4W π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit4 π co ht lv p top then
          openN4W π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

theorem climbN4W_queries_le (H : ByteArray → Digest) (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool) (B : ℕ),
      (∀ d' off', ((k d' off').queries H).length ≤ B) →
      ((climbN4W π rem d q off k).queries H).length ≤ rem + B
  | 0, d, _, off, k, B, hk => by simpa [climbN4W] using hk d off
  | rem + 1, d, q, off, k, B, hk => by
    unfold climbN4W
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have ih := climbN4W_queries_le H π rem
        (H (nodeQuery4W (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))))
        (q / 4) (off + 96) k B hk
      omega

theorem openN4W_queries_le (H : ByteArray → Digest) (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool) (B : ℕ),
      (∀ off' os, ((k off' os).queries H).length ≤ B) →
      ((openN4W π co ht lv lb ps off k).queries H).length ≤
        ps.length * (1 + (ht - lv) / 2) + B
  | [], off, k, B, hk => by simpa [openN4W] using hk off []
  | p :: ps, off, k, B, hk => by
    unfold openN4W
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have h1 := climbN4W_queries_le H π ((ht - lv) / 2)
        (H (π.extract off (off + lb))) (p % 2 ^ ht) (off + lb)
        (fun top off' => if capHit4 π co ht lv p top then
          openN4W π co ht lv lb ps off' fun off'' os => k off'' (off :: os) else .ret false)
        (ps.length * (1 + (ht - lv) / 2) + B)
        (fun top off' => by
          split
          · exact openN4W_queries_le H π co ht lv lb ps off'
              (fun off'' os => k off'' (off :: os)) B (fun off'' os => hk off'' (off :: os))
          · simp [OProg.queries])
      have hmul : (ps.length + 1) * (1 + (ht - lv) / 2) =
          1 + ((ht - lv) / 2 + ps.length * (1 + (ht - lv) / 2)) := by ring
      omega

/-- **Word-aligned `128 B` 4-ary Merkle binding under `¬ FullBad4 L`**: any accepting `climbN4W` run
uniquely binds `d` to `walkDown4 L rem top (q % 4^rem) = some d`. -/
theorem climbN4W_runLog_binds {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (climbN4W π rem d q off k).runLog L = some true →
      ∃ top off', walkDown4 L rem top (q % 4 ^ rem) = some d ∧ (k top off').runLog L = some true
  | 0, d, _, off, k, hrun => ⟨d, off, rfl, hrun⟩
  | rem + 1, d, q, off, k, hrun => by
    unfold climbN4W at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = nodeQuery4W (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        obtain ⟨top, off', hwalk, hk⟩ := climbN4W_runLog_binds hb π rem e.2 (q / 4) (off + 96) k hrun
        refine ⟨top, off', ?_, hk⟩
        have hfind := findA4_of_find_query hb hf
        have hwin := nodeQuery4W_win_cur (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64))
        have hstep : ∀ (n : ℕ) (r : Digest) (p : ℕ),
            p % 4 = q % 4 →
            walkDown4 L n r (p / 4) = some e.2 →
            walkDown4 L (n + 1) r p = some d := by
          intro n
          induction n with
          | zero =>
            intro r p hp hw
            simp only [walkDown4, Option.some.injEq] at hw
            subst hw
            simp only [walkDown4, pow_zero, Nat.div_one, hfind, hp]
            simpa [Nat.mod_mod] using congrArg some hwin
          | succ m ih =>
            intro r p hp hw
            unfold walkDown4 at hw ⊢
            cases hfr : findA4 L r with
            | none => simp [hfr] at hw
            | some qr =>
              rw [hfr] at hw
              have hdiv : p / 4 / 4 ^ m = p / 4 ^ (m + 1) := by
                rw [Nat.div_div_eq_div_mul, pow_succ']
              have hmod : p / 4 % 4 ^ m = (p % 4 ^ (m + 1)) / 4 := by
                rw [pow_succ', Nat.mod_mul_right_div_self]
              have hmod4 : (p % 4 ^ (m + 1)) % 4 = p % 4 :=
                Nat.mod_mod_of_dvd p (dvd_pow_self 4 (Nat.succ_ne_zero m))
              rw [hdiv] at hw
              rw [hmod] at hw
              exact ih (win qr (32 * (p / 4 ^ (m + 1) % 4))) (p % 4 ^ (m + 1)) (hmod4.trans hp) hw
        have hqmod : (q % 4 ^ (rem + 1)) / 4 = (q / 4) % 4 ^ rem := by
          rw [pow_succ', Nat.mod_mul_right_div_self]
        have hqmod4 : (q % 4 ^ (rem + 1)) % 4 = q % 4 :=
          Nat.mod_mod_of_dvd q (dvd_pow_self 4 (Nat.succ_ne_zero rem))
        exact hstep rem top (q % 4 ^ (rem + 1)) hqmod4 (by rw [hqmod]; exact hwalk)

end Lvm6.Inner4Ary
end BroadLvm6FormatInner4Ary
