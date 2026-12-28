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

/-- Cap depth `lv = 6` (`2^6 = 64` cap roots = `2,048 B`), chunked into `4` absorbs of `16` roots (`512 B`). -/
def capLog4 : ℕ := 6
def capRoots4 : ℕ := 2 ^ capLog4
def capChunkRoots4 : ℕ := 16
def capChunkCount4 : ℕ := capRoots4 / capChunkRoots4
def capChunkQueryBytes4 : ℕ := 32 + 32 * capChunkRoots4

/-- Structured 32-byte reference offsets (`K_ref = 18 <= 256 = 2^8`) for a query of length `n`:
* `0`: FS previous state `st`, continuation draw, 4-ary child 0;
* `32, 64, 96`: 4-ary children `1, 2, 3`, and cap-chunk roots `0, 1, 2`;
* `128 .. 512` (step `32`): remaining cap-chunk roots `3 .. 15` in every `544 B` chunk absorb;
* `n - 40`: `lv = 0` cap digest immediately before an 8-byte `.G` nonce. -/
def refOffsets4Ary (n : ℕ) : List ℕ :=
  [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480, 512, n - 40]

/-- Exact reference count `K_ref = 18 <= 2^8`. -/
def kRef4Ary : ℕ := 18

theorem refOffsets4Ary_covers_capChunk (n : ℕ) :
    ∀ i < capChunkRoots4, 32 * (i + 1) ∈ refOffsets4Ary n := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp [refOffsets4Ary]
  | _ + 16 => simp [capChunkRoots4] at hi

def fullBadUnits4_120 : ℕ := 152
def epsIBNum4_120     : ℕ := 1895

/-! ## 2. Exact 2-level `4`-ary `lv = 6` WHIR checker (`2^96` & `2^120`, `2`-OOD, `open-before-lam`) -/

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

/-- §6.1 (sound 2-OOD): `cap4 0` (`4` chunks of `544 B`) + `2 * M` independent `E2` draws (`z₀, z₀'`) + `2` evals. -/
def commitPart2 (sh : Shape4) : List Item4 := [.cap4 0, .D (2 * sh.M), .E 2]

/-- §6.2: zero-midstate `16:1` packed RMFE tree GKR (`D = 24, S = 1`, `κ = 18`). -/
def treePart (sh : Shape4) : List Item4 :=
  [.K 4, .G 5, .D (sh.logN - 1), .E 8, .G 1, .E 21, .G 3, .D 4] ++
  rep4 24 ([.E 47, .G 6] ++ rep4 (sh.κ - 4) (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 8 (rnd4 2 2) ++ [.E 64]

/-- §6.5: ring-switching + L0 batching (`D 32` for node 2-batch, `D 16` for leaf 1-batch). -/
def ringPart (sh : Shape4) (isNode : Bool) : List Item4 :=
  [.B, .G sh.gBatch, .D (if isNode then 32 else 16)]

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

end Shape4

/-- **Word-aligned 4-ary internal Merkle node payload**: `4 * 32 = 128 B` (`16` `u64` words, `128 % 8 == 0`,
`1` Keccak permutation unsalted, `2` permutations salted). Eliminates all byte shifting in `Q_link` `STREAM`. -/
def nodePayloadBytes4W : ℕ := 128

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

/-- The round constant of segment `seg` at layer `step` (`D = 3, S = 8`: 3 layers a segment). -/
def rcAtB (step seg : ℕ) : UInt64 := Lvm.keccakRC.getD (3 * (seg + 1) - step - 1) 0

/-- The round constant at layer `step` (zero-midstate `D = 24, S = 1`: round `23 - step`). -/
def rcAtT (step : ℕ) : UInt64 := Lvm.keccakRC.getD (23 - step) 0

theorem rcAtT_mem {step : ℕ} (hs : step < 24) : rcAtT step ∈ Lvm.keccakRC := by
  have hlen : Lvm.keccakRC.length = 24 := rfl
  unfold rcAtT
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _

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

/-- First-class `LogCapProfile` for `VInner4` at `logCap = 2^120` (`K_ref = 18`, `fullBadUnits = 152`, `epsIBNum = 1895`). -/
def profile4_120 : LogCapProfile where
  logCapBits   := 120
  topBytes     := 32
  innerBytes   := 32
  kRefFull     := kRef4Ary
  fullBadUnits := fullBadUnits4_120
  epsIBNum     := epsIBNum4_120

theorem profile4_120_ledger_ok : profile4_120.ledgerOK = true := by decide

theorem not_fullBad4_of_append {L L₂ : Log} (h : ¬ FullBad4 (L ++ L₂)) : ¬ FullBad4 L := by
  rintro (h1 | h2 | ⟨i, j, hij, hj, hm⟩)
  · exact h (Or.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (Or.inr (Or.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (Or.inr (Or.inr ⟨i, j, hij, by simp; (clear * - hj; omega), ?_⟩))
    rwa [List.getElem_append_left hj, List.getElem_append_left (by (clear * - i L j hij hj; omega))]

/-! ## 2. 4-ary `32 B` (`133 B`) Merkle node, chunked `544 B` cap absorb & path verification -/

/-- Arrange `cur` into 4-ary child slot `slot % 4 ∈ {0, 1, 2, 3}` alongside three sibling digests
`(s0, s1, s2)` in ascending order of the remaining slots. -/
def children4 (slot : ℕ) (cur s0 s1 s2 : Digest) : List Digest :=
  match slot % 4 with
  | 0 => [cur, s0, s1, s2]
  | 1 => [s0, cur, s1, s2]
  | 2 => [s0, s1, cur, s2]
  | _ => [s0, s1, s2, cur]

private theorem dg_append_left (d : Digest) (rest : Bytes) : dg (d.toList ++ rest) = d := by
  ext i hi
  simp [dg, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i < d.toList.length by simpa using hi), hi]

private theorem drop_32_digest (d : Digest) (rest : Bytes) : (d.toList ++ rest).drop 32 = rest := by
  rw [List.drop_append_of_le_length (by simp)]
  simp

/-- Chunked cap-absorb query (`32 B` prev FS state `st` + `512 B` = `16` cap roots = `544 B`). -/
def capChunkQuery4 (st : Digest) (chunk : ByteArray) : ByteArray :=
  Lvm.digestBytes st ++ chunk

/-- Previous FS state at offset `0` of any query of size `32 <= q.size <= queryCap` is in `InWins4`. -/
theorem inWins4_fs_state {q : ByteArray} (hlo : 32 ≤ q.size) (hhi : q.size ≤ queryCap) :
    InWins4 (win q 0) q :=
  ⟨hhi, 0, by simp [refOffsets4Ary], by omega, rfl⟩

/-! ## 3. Executable 4-ary `lv = 6` Merkle climb, batch opening & first-preimage binding -/

/-- Check that `top` equals cap entry `(p % 2^ht) / 2^(ht - lv)` at cap offset `co` (`lv = 6 -> 64` entries). -/
def capHit4 (π : ByteArray) (co ht lv p : ℕ) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  decide (idx < 2 ^ lv) && decide (Lvm.digestAt π (co + 32 * idx) = top)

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

end Lvm6.Inner4Ary
end BroadLvm6FormatInner4Ary
