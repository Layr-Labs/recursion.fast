-- Shared 2-Level WHIR Parameter Ledgers & End-to-End 2L Certification (`Lvm6Params2L`)
-- Calibrated to real-silicon `32 B`-salt EPYC physics (`ht = [27, 26]` excluded as DOA):
--   1. `1SP-M19-[7,4]` (`ht = [26, 25]`, `q = [15, 13]`, `368 B` 3p L0 tag `373 B` + `240/256 B` L1 tag `245/261 B`, `402.7M` perms),
--   2. `1SP-M21-[8,5]` (`ht = [26, 25]`, `q = [17, 13]`, `640 B` 5p `Mask160` L0 tag `645 B` + `496 B` 4p `L1Recover` L1 tag `501 B`, `570.4M` perms),
--   3. `1SP-M21-[8,5]` fast (`ht = [26, 24]`, `q = [17, 14]`, `640 B` 5p L0 tag `645 B` + `496 B` 4p `L1Recover` L1 tag `501 B`, `486.5M` perms).
-- Kernel-checked (`decide +kernel`) under BOTH `logCap = 2^96` (`PTop28`, `εIB = 2046·2^-139`)
-- AND `logCap = 2^120` (`PTop31`, `εIB = 1983·2^-139`), and certified end-to-end against `dummyM19` & `dummyM21`!
import Lvm6TwoLevelIface
import Subfield32Domain
import Subfield32Lanes
import Lvm6WhirNumT
import Lvm6WhirSL
import Lvm6TowerBridge
import CompactBOpen2L

set_option autoImplicit false

namespace Lvm6.TwoLevel

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
  Lvm.Bip Lvm6.Params17BS Lvm6.Subfield32.Deployed Lvm6.Subfield32.Whir
  Lvm6.CompactB Finset
open RecursionFast hiding Word
open Lvm6.Params17B hiding roundN roundD roundA qE jl
open Lvm6.Whir hiding WtE domE tailE2 finE2 wokE lowMsgF hWH_E highF wFolds_fst
open scoped NNReal ENNReal

/-! ## 1. Parameterized 2-level WHIR + MCHG schedule checker (`tree < 2`, `logCap ∈ {2^96, 2^120}`) -/

/-- Complete 2-level WHIR + MCHG schedule (`tree < 2`), parameterized by `LogCapProfile` and `LeafWidthProfile`. -/
structure Schedule2L where
  profile       : LogCapProfile
  leafProfile   : LeafWidthProfile
  stackLog32    : ℕ
  stackedClaims : ℕ
  oodSamples    : ℕ
  /-- Exactly 2 levels `(κ, R, k, Aend, [(m, D, B)])`. -/
  levels        : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))
  queries       : List ℕ
  foldNeed      : List ℕ
  foldT         : List ℕ
  oodT          : List ℕ
  queryT        : List ℕ
  /-- Exactly 1 post-opening `λ` threshold (`open-before-lam`, L0 -> L1 transition). -/
  lamT          : List ℕ
  batchT        : ℕ
  /-- Per-tree (`tree ∈ {0, 1}`), per-depth (`1..H`) MCHG digest byte widths. -/
  mchgBytesList : List (List ℕ)

namespace Schedule2L

/-- `admitsT` at the schedule's `LogCapProfile.epsIBNum` (`2046` at `2^96`, `1983` at `2^120`). -/
def admitsP (s : Schedule2L) (c T : ℕ) : Bool :=
  decide (2048 * c * T ≤ s.profile.epsIBNum * 2 ^ 64)

/-- Two-sample OOD pair check at `s.profile.epsIBNum`. -/
def oodPairOKP (s : Schedule2L) (ℓ μ T : ℕ) : Bool :=
  decide (2048 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T ≤ s.profile.epsIBNum * 2 ^ 192)

/-- `open-before-lam` query message check at `A_eff = A_end + ΔA`. -/
def queryMsgOKP (s : Schedule2L) (κ R Aeff w T : ℕ) : Bool :=
  let n := roundN κ R
  decide (2048 * T * ((Aeff - 1) ^ w * qE) ≤ s.profile.epsIBNum * 2 ^ 64 * n ^ w)

/-- Post-opening `λ` batching check at `s.profile.epsIBNum`. -/
def lamOKP (s : Schedule2L) (w ns ℓ' T : ℕ) : Bool :=
  s.admitsP ((w + ns) * ℓ') T

def lvAt (s : Schedule2L) (i : ℕ) : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  s.levels.getD i (0, 0, 0, 0, [])

def htAt (s : Schedule2L) (i : ℕ) : ℕ :=
  let lv := s.lvAt i; lv.1 + lv.2.1

/-- Positions extracted per `E2` draw for tree `i` (`⌊128 / H_i⌋`: `4` for `H = 26`, `5` for `H ∈ {24, 25}`). -/
def drawC (s : Schedule2L) (i : ℕ) : ℕ := 128 / s.htAt i

/-- Continuation draws after the ground PoW draw (`⌈q_i / drawC i⌉ - 1`). -/
def drawKq (s : Schedule2L) (i : ℕ) : ℕ :=
  let c := s.drawC i; let q := s.queries.getD i 0
  if c = 0 then 0 else (q + c - 1) / c - 1

def mchgBytes (s : Schedule2L) (tree d : ℕ) : ℕ :=
  if d = 0 then 32 else (s.mchgBytesList.getD tree []).getD (d - 1) s.profile.topBytes

def mchgDeltaAt (s : Schedule2L) (tree d : ℕ) : ℕ :=
  let H := s.htAt tree
  if 1 ≤ d ∧ d ≤ H then mchgDeltaU (s.mchgBytes tree d) else 0

def mchgCap (s : Schedule2L) (tree d : ℕ) : ℕ :=
  mchgCapOfBytes (s.mchgBytes tree d)

/-- `PHI-DISJ-E1` supporting-tangent check parameterized by `s.profile`. -/
def mchgDepthOKP (s : Schedule2L) (b C : ℕ) : Bool :=
  (b == s.profile.topBytes && C == 1) ||
    (let den := factNat (2 * C) * 2 ^ (8 * b * C)
     let num := 2 ^ (s.profile.expMul * C)
     let du := mchgDeltaU b
     decide (2 ≤ C) &&
       decide (num * 2 ^ 30 ≤ den) &&
       (List.range C).all (fun r =>
         decide (8 * num * factNat (2 * r) * 2 ^ (8 * b * r) ≤ den * 2 ^ (s.profile.expMul * r))) &&
       decide (C * num * 2 ^ s.profile.driftShift ≤ du * (den - num)))

/-- Ambiguous leaf count `ΔA_i` for tree `i ∈ {0, 1}`. -/
def deltaA2L (s : Schedule2L) (i : ℕ) : ℕ :=
  let H := s.htAt i
  ((List.range H).map fun k => (s.mchgCap i (k + 1) - 1) * 2 ^ (H - (k + 1))).sum

/-- Effective WHIR agreement ceiling `A_eff(i) = A_end(i) + ΔA_i`. -/
def aEff2L (s : Schedule2L) (i : ℕ) : ℕ := (s.lvAt i).2.2.2.1 + s.deltaA2L i

def mchgTruncCount2L (s : Schedule2L) : ℕ :=
  (s.mchgBytesList.map fun row => (row.filter fun b => decide (b < s.profile.topBytes)).length).sum

def mchgPMax2L (s : Schedule2L) (tree : ℕ) : ℕ :=
  33 * 2 ^ (s.profile.logCapBits - 69) * s.queryT.getD tree 0 + mchgTailK

def mchgL0Max2L (s : Schedule2L) (tree d : ℕ) : ℕ :=
  let num := 33 * s.drawC tree * 2 ^ (s.profile.logCapBits - 64) * s.queryT.getD tree 0
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

def mchgL1Max2L (s : Schedule2L) (tree d : ℕ) : ℕ :=
  let num := 33 * s.drawKq tree * s.drawC tree * s.mchgPMax2L tree
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

def mchgLMax2L (s : Schedule2L) (tree d : ℕ) : ℕ :=
  s.mchgL0Max2L tree d + s.mchgL1Max2L tree d

/-- Coupled `(d, d + 1)` retroactive + `PHI-DISJ-E1` per-query drift check (`CANON-RETRO` `R_max = 1`). -/
def mchgRetroDepthOK2L (s : Schedule2L) (tree d : ℕ) : Bool :=
  let b := s.mchgBytes tree d
  let du := s.mchgDeltaAt tree d
  let duNext := s.mchgDeltaAt tree (d + 1)
  if b == s.profile.topBytes then
    decide (s.profile.topStepUnits + duNext ≤ 2047)
  else
    decide (du + duNext ≤ s.profile.epsIBNum) &&
      decide (2 ^ 139 * s.mchgLMax2L tree d ≤ (s.profile.epsIBNum - du - duNext) * 2 ^ (8 * b))

/-- Exact 2-level shape check (`levels.length == 2`, `ht ≤ 26` excluding DOA `[27, 26]`, `residualLog ∈ {8, 9}`). -/
def shapeOK2L (s : Schedule2L) : Bool :=
  match s.levels with
  | [l0, l1] =>
    decide (l0.1 + l0.2.2.1 = s.stackLog32) &&
    decide (l0.1 = l1.1 + l1.2.2.1) &&
    decide (l1.1 = 8 ∨ l1.1 = 9) &&
    decide (l0.2.1 ≤ l1.2.1) &&
    decide (l0.1 + l0.2.1 ≤ 26) &&
    decide (l1.1 + l1.2.1 ≤ 26) &&
    decide (1 ≤ l0.2.2.1 ∧ 1 ≤ l1.2.2.1) &&
    decide (qTagLen s.leafProfile.l0QueryTag = 1) &&
    decide (qTagLen s.leafProfile.l1QueryTag = 1)
  | _ => false

/-- Complete 2-level MCHG schedule check (`tree < 2`). -/
def mchgOK2L (s : Schedule2L) : Bool :=
  s.profile.ledgerOK &&
  s.mchgBytesList.length == 2 &&
  decide (s.mchgTruncCount2L ≤ 64) &&
  (List.range 2).all fun i =>
    let H := s.htAt i
    let row := s.mchgBytesList.getD i []
    let w := s.queries.getD i 0
    row.length == H &&
      (s.mchgBytes i 1 == s.profile.topBytes) &&
      row.all (fun b => s.profile.widthValidB b && decide (b ≤ s.profile.topBytes) &&
        s.mchgDepthOKP b (mchgCapOfBytes b)) &&
      (List.range H).all (fun k => s.mchgRetroDepthOK2L i (k + 1)) &&
      decide ((2 ^ H + s.deltaA2L i) ^ w ≤ 2 * (2 ^ H) ^ w)

def nextList2L (s : Schedule2L) (i : ℕ) : ℕ :=
  if i == 0 then listOf (s.lvAt 1) else 0

/-- Complete 2-level WHIR ledger check (`fold`, `OOD2`, `batch`, `query` at `A_eff` + tightness, `lam`). -/
def whirOK2L (s : Schedule2L) : Bool :=
  s.shapeOK2L && s.levels.length == 2 && s.queries.length == 2 && s.foldNeed.length == 2 &&
    s.foldT.length == 2 && s.oodT.length == 2 && s.queryT.length == 2 && s.lamT.length == 1 &&
    (List.range 2).all fun i =>
      let lv := s.lvAt i
      let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let Aend := lv.2.2.2.1
      let A0 := Aend - k; let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
      let w := s.queries.getD i 0; let Tq := s.queryT.getD i 0
      levelRoundsOKB lv (s.foldNeed.getD i 0) &&
        s.admitsP (s.foldNeed.getD i 0) (s.foldT.getD i 0) &&
        decide (n * d < A0 * A0) &&
        s.oodPairOKP ℓ (κ + k) (s.oodT.getD i 0) &&
        (i != 0 || s.admitsP ((s.stackedClaims + ringSwitchNumerator - 1) * ℓ) s.batchT) &&
        s.queryMsgOKP κ R (s.aEff2L i) w Tq &&
        decide (w ≤ n) &&
        (w == 1 || !s.queryMsgOKP κ R (s.aEff2L i) (w - 1) Tq) &&
        (i != 0 || s.lamOKP w s.oodSamples (s.nextList2L i) (s.lamT.getD 0 0))

/-- Tightness check: every PoW threshold fails at `T + 1` and every `foldNeed` fails at `b - 1`. -/
def tightOK2L (s : Schedule2L) : Bool :=
  !s.admitsP ((s.stackedClaims + ringSwitchNumerator - 1) * listOf (s.lvAt 0)) (s.batchT + 1) &&
  !s.lamOKP (s.queries.getD 0 0) s.oodSamples (listOf (s.lvAt 1)) (s.lamT.getD 0 0 + 1) &&
  (List.range 2).all fun i =>
    let lv := s.lvAt i
    !levelRoundsOKB lv (s.foldNeed.getD i 0 - 1) &&
    !s.admitsP (s.foldNeed.getD i 0) (s.foldT.getD i 0 + 1) &&
    !s.queryMsgOKP lv.1 lv.2.1 (s.aEff2L i) (s.queries.getD i 0) (s.queryT.getD i 0 + 1)

end Schedule2L

/-! ## 2. Frozen real-EPYC 2-level WHIR profiles (`M19-[7,4]` & `M21-[8,5]`, both `2^96` and `2^120`) -/

/-- `1SP-M19-[7,4]` (`ht = [26, 25]`, `κ = [12, 8]`, `R = [14, 17]`, `fold = [7, 4]`, `gFold = 16`). -/
def levels_M19_2625 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (12, 14, 7, 532450, [
    (260, 788771, 525865), (260, 787756, 525865), (260, 786754, 525865), (260, 785765, 525865),
    (260, 784787, 525865), (260, 783821, 525865), (260, 782866, 525865)]),
  (8, 17, 4, 98188, [
    (650, 1537009, 94002), (650, 1532585, 94002), (650, 1528362, 94002), (650, 1524315, 94002)]) ]

/-- `1SP-M20-[7,4]` (`ht = [26, 26]`, `κ = [13, 9]`, `R = [13, 17]`, `fold = [7, 4]`, `gFold = 16`,
`lists = [1915, 2198]`, `q = [17, 14]`, Dual-Speed King from Dossier 145 §2.2). -/
def levels_M20_2626 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (13, 13, 7, 759262, [
    (150, 2146192, 744570), (150, 2146335, 744571), (150, 2146477, 744571),
    (150, 2146620, 744571), (150, 2146762, 744571), (150, 2146905, 744571), (150, 2147047, 744571)]),
  (9, 17, 4, 201758, [
    (220, 3224222, 188672), (220, 3224431, 188672), (220, 3224640, 188672), (220, 3224849, 188672)]) ]

/-- `1SP-M20-[7,4]` (`ht = [26, 25]`, `κ = [13, 9]`, `R = [13, 16]`, `fold = [7, 4]`, `gFold = 16`,
`lists = [1915, 1572]`, `q = [17, 15]`, Dossier 145 §2.2). -/
def levels_M20_2625 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (13, 13, 7, 759262, [
    (150, 2146192, 744570), (150, 2146335, 744571), (150, 2146477, 744571),
    (150, 2146620, 744571), (150, 2146762, 744571), (150, 2146905, 744571), (150, 2147047, 744571)]),
  (9, 16, 4, 142516, [
    (400, 4139470, 133254), (400, 4139850, 133254), (400, 4140230, 133254), (400, 4140610, 133255)]) ]

/-- `1SP-M21-[8,5]` (`ht = [26, 25]`, `κ = [13, 8]`, `R = [13, 17]`, `fold = [8, 5]`, `gFold = 16`). -/
def levels_M21_2625 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (13, 13, 8, 749933, [
    (260, 783978, 743506), (260, 782956, 743506), (260, 781946, 743506), (260, 780950, 743506),
    (260, 779966, 743506), (260, 778993, 743506), (260, 778032, 743506), (260, 777082, 743506)]),
  (8, 17, 5, 98369, [
    (650, 1535101, 94182), (650, 1530757, 94182), (650, 1526603, 94182),
    (650, 1522618, 94182), (650, 1518784, 94182)]) ]

/-- `1SP-M21-[8,5]` fast EPYC (`ht = [26, 24]`, `κ = [13, 8]`, `R = [13, 16]`, `fold = [8, 5]`, `gFold = 16`). -/
def levels_M21_2624 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (13, 13, 8, 749933, [
    (260, 783978, 743506), (260, 782956, 743506), (260, 781946, 743506), (260, 780950, 743506),
    (260, 779966, 743506), (260, 778993, 743506), (260, 778032, 743506), (260, 777082, 743506)]),
  (8, 16, 5, 69525, [
    (1200, 2134374, 66915), (1200, 2134968, 66915), (1200, 2135564, 66916),
    (1200, 2136155, 66916), (1200, 2136747, 66916)]) ]

/-- `1SP-M19-[7,4]` at `logCap = 2^96` (`ht = [26, 25]`, `368 B` L0 + `240 B` `L1Recover` L1, `402.7M` perms). -/
def sched_M19_2625_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m19_368_240
  stackLog32    := 19
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M19_2625
  queries       := [15, 13]
  foldNeed      := [49519, 45603]
  foldT         := [372154721928957, 404112222336251]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [1134734361699, 8754829500084]
  lamT          := [313307202910575]
  batchT        := 533732903012050
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 24, 24, 24, 24, 23, 23, 23, 23, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23] ]

/-- `1SP-M19-[7,4]` at `logCap = 2^120` (`PTop31`, `εIB = 1983·2^-139`, `402.7M` perms). -/
def sched_M19_2625_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m19_368_240
  stackLog32    := 19
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M19_2625
  queries       := [15, 13]
  foldNeed      := [49519, 45603]
  foldT         := [360695412309444, 391668884111821]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [1111299249203, 10807646855291]
  lamT          := [303659913671393]
  batchT        := 517298312156840
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- `1SP-M19-[7,4]` variant with full `256 B` L1 (tag `261 B`, zero `L1Recover`). -/
def sched_M19_2625_256_96 : Schedule2L :=
  { sched_M19_2625_96 with leafProfile := LeafWidthProfile.m19_368_256 }

/-- `1SP-M21-[8,5]` (`ht = [26, 25]`, `640 B` `Mask160` L0 + `496 B` `L1Recover` L1, `570.4M` perms) at `2^96`. -/
def sched_M21_2625_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m21_640_496
  stackLog32    := 21
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M21_2625
  queries       := [17, 13]
  foldNeed      := [51195, 45578]
  foldT         := [359971279914055, 404333882030805]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [60427926790747, 8572527772008]
  lamT          := [280327497341041]
  batchT        := 562949953421312
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23] ]

/-- `1SP-M21-[8,5]` (`ht = [26, 25]`, `570.4M` perms) at `logCap = 2^120` (`PTop31`, `εIB = 1983·2^-139`). -/
def sched_M21_2625_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m21_640_496
  stackLog32    := 21
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M21_2625
  queries       := [17, 13]
  foldNeed      := [51195, 45578]
  foldT         := [348887120268608, 391883718507863]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [56637754577810, 10578420678161]
  lamT          := [271695712232299]
  batchT        := 545615717318896
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- `1SP-M21-[8,5]` fast EPYC (`ht = [26, 24]`, `486.5M` perms) at `logCap = 2^96`. -/
def sched_M21_2624_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m21_640_496
  stackLog32    := 21
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M21_2624
  queries       := [17, 14]
  foldNeed      := [51195, 47574]
  foldT         := [359971279914055, 387369774986338]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [60427926790747, 16351794874576]
  lamT          := [393163008025943]
  batchT        := 562949953421312
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23] ]

/-- `1SP-M21-[8,5]` fast EPYC (`ht = [26, 24]`, `486.5M` perms) at `logCap = 2^120` (`PTop31`). -/
def sched_M21_2624_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m21_640_496
  stackLog32    := 21
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M21_2624
  queries       := [17, 14]
  foldNeed      := [51195, 47574]
  foldT         := [348887120268608, 375441966665644]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [56637754577810, 14025261113344]
  lamT          := [381056815696699]
  batchT        := 545615717318896
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- `1SP-M20-[7,4]` `ht = [26, 26]` `q = [17, 14]` `Mask92` (`368 B` L0 + `240 B` L1) at `logCap = 2^96`. -/
def sched_M20_2626_Mask92_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m19_368_240
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_2626
  queries       := [17, 14]
  foldNeed      := [46019, 34992]
  foldT         := [400459151115844, 526655511979883]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [5557878347246, 37624015957702]
  lamT          := [441279863876252]
  batchT        := 1202919691592693
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 25, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23] ]

/-- `1SP-M20-[7,4]` `ht = [26, 26]` `q = [17, 14]` `Mask92` (`368 B` L0 + `240 B` L1) at `logCap = 2^120` (`{31,30,29}`). -/
def sched_M20_2626_Mask92_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m19_368_240
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_2626
  queries       := [17, 14]
  foldNeed      := [46019, 34992]
  foldT         := [388128297489110, 510438846654989]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [5231958287593, 14949062710387]
  lamT          := [427692067481236]
  batchT        := 1165879642438080
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- `1SP-M20-[7,4]` `ht = [26, 26]` `Mask126` (`504 B` 4p L0 tag `509 B` + `240 B` L1) at `logCap = 2^96` & `2^120`. -/
def sched_M20_2626_Mask126_96 : Schedule2L :=
  { sched_M20_2626_Mask92_96 with leafProfile := LeafWidthProfile.m20_504_240 }
def sched_M20_2626_Mask126_120 : Schedule2L :=
  { sched_M20_2626_Mask92_120 with leafProfile := LeafWidthProfile.m20_504_240 }
/-- Full `256 B` L1 variants of `M20 ht = [26, 26]`. -/
def sched_M20_2626_Mask92_256_96 : Schedule2L :=
  { sched_M20_2626_Mask92_96 with leafProfile := LeafWidthProfile.m19_368_256 }
def sched_M20_2626_Mask126_256_120 : Schedule2L :=
  { sched_M20_2626_Mask92_120 with leafProfile := LeafWidthProfile.m20_504_256 }

/-- `1SP-M20-[7,4]` `ht = [26, 25]` `q = [17, 15]` `Mask92` (`368 B` L0 + `240 B` L1) at `logCap = 2^96`. -/
def sched_M20_2625_Mask92_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m19_368_240
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_2625
  queries       := [17, 15]
  foldNeed      := [46019, 43818]
  foldT         := [400459151115844, 420574414058151]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [5557878347246, 2171763134901]
  lamT          := [617005814758272]
  batchT        := 1202919691592693
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23] ]

/-- `1SP-M20-[7,4]` `ht = [26, 25]` `q = [17, 15]` `Mask92` (`368 B` L0 + `240 B` L1) at `logCap = 2^120` (`{31,30,29}`). -/
def sched_M20_2625_Mask92_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m19_368_240
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_2625
  queries       := [17, 15]
  foldNeed      := [46019, 43818]
  foldT         := [388128297489110, 407624175502108]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [5231958287593, 13684459159622]
  lamT          := [598007101987122]
  batchT        := 1165879642438080
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- `1SP-M20-[7,4]` `ht = [26, 25]` `Mask126` (`504 B` 4p L0 tag `509 B` + `240 B` L1) at `logCap = 2^96` & `2^120`. -/
def sched_M20_2625_Mask126_96 : Schedule2L :=
  { sched_M20_2625_Mask92_96 with leafProfile := LeafWidthProfile.m20_504_240 }
def sched_M20_2625_Mask126_120 : Schedule2L :=
  { sched_M20_2625_Mask92_120 with leafProfile := LeafWidthProfile.m20_504_240 }
/-- Full `256 B` L1 variants of `M20 ht = [26, 25]`. -/
def sched_M20_2625_Mask92_256_96 : Schedule2L :=
  { sched_M20_2625_Mask92_96 with leafProfile := LeafWidthProfile.m19_368_256 }
def sched_M20_2625_Mask126_256_120 : Schedule2L :=
  { sched_M20_2625_Mask92_120 with leafProfile := LeafWidthProfile.m20_504_256 }

/-- Tight `gFold = 16` (`budget <= 51,200`) `1-SP M20-[7,5]` levels (Dossier 154 §3.1, verified verbatim). -/
def level0_M20_ht26_tight : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (13, 13, 7, 749882, [
    (260, 788955, 743745), (260, 787864, 743744), (260, 786790, 743747),
    (260, 785730, 743744), (260, 784684, 743749), (260, 783653, 743756), (260, 782635, 743761)])

def level0_M20_ht25_tight : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (13, 12, 7, 530075, [
    (300, 692506, 526414), (300, 688096, 526416), (300, 684387, 526432),
    (300, 681128, 526438), (300, 678192, 526452), (300, 675500, 526455), (300, 673002, 526457)])

def level1_M20_ht24_tight : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (8, 16, 5, 69527, [
    (1200, 2057114, 66825), (1200, 2043665, 66828), (1200, 2032081, 66832),
    (1200, 2021771, 66839), (1200, 2012403, 66844)])

def level1_M20_ht25_tight : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (8, 17, 5, 98356, [
    (700, 1700822, 94736), (700, 1692492, 94742), (700, 1685113, 94750),
    (700, 1678426, 94754), (700, 1672273, 94754)])

/-- `1SP-M20-[7,5]` (`ht = [26, 24]`, `κ = [13, 8]`, `R = [13, 16]`, `residualLog = 8`, D154 tightened `A_end = [749882, 69527]`). -/
def levels_M20_75_2624 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [level0_M20_ht26_tight, level1_M20_ht24_tight]

/-- `1SP-M20-[7,5]` (`ht = [26, 25]`, `κ = [13, 8]`, `R = [13, 17]`, `residualLog = 8`, D154 tightened `A_end = [749882, 98356]`). -/
def levels_M20_75_2625 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [level0_M20_ht26_tight, level1_M20_ht25_tight]

/-- `1SP-M20-[7,5]` (`ht = [25, 24]`, `251.7M` perms ultra-safe fallback, `gFold = 16`, D154 tightened `A_end = [530075, 69527]`). -/
def levels_M20_75_2524 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [level0_M20_ht25_tight, level1_M20_ht24_tight]

/-- `1SP-M20-[7,5]` `ht = [26, 24]` `Mask92` (`352.3M` perms, `PT-15` Floor King `0/100k`) at `logCap = 2^96`. -/
def sched_M20_75_2624_Mask92_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m20_368_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2624
  queries       := [17, 14]
  foldNeed      := [51108, 44005]
  foldT         := [360584050935275, 418787175893650]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [8203441470611, 5302839159481]
  lamT          := [393482004381340]
  batchT        := 562537535873017
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23] ]

/-- `1SP-M20-[7,5]` `ht = [26, 24]` `Mask92` (`352.3M` perms, `PT-15` Floor King `0/100k`) at `logCap = 2^120`. -/
def sched_M20_75_2624_Mask92_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m20_368_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2624
  queries       := [17, 14]
  foldNeed      := [51108, 44005]
  foldT         := [349481022973925, 405891969597804]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [6277371840983, 7647887302461]
  lamT          := [381365989583674]
  batchT        := 545215998844669
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- `1SP-M20-[7,5]` `ht = [26, 24]` `Mask126` (`419.4M` perms, `41,726 B @ 2^96` / `44,617 B @ 2^120`, `0/100k PT-15`). -/
def sched_M20_75_2624_Mask126_96 : Schedule2L :=
  { sched_M20_75_2624_Mask92_96 with leafProfile := LeafWidthProfile.m20_504_496 }
def sched_M20_75_2624_Mask126_120 : Schedule2L :=
  { sched_M20_75_2624_Mask92_120 with leafProfile := LeafWidthProfile.m20_504_496 }

/-- `1SP-M20-[7,5]` `ht = [26, 25]` `Mask92` (`436.2M` perms, `38,859 B @ 2^96` / `41,732 B @ 2^120`) at `2^96`. -/
def sched_M20_75_2625_Mask92_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m20_368_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2625
  queries       := [17, 13]
  foldNeed      := [51108, 43985]
  foldT         := [360584050935275, 418977598617712]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [8203441470611, 5380112936393]
  lamT          := [279600213548574]
  batchT        := 562537535873017
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23] ]

/-- `1SP-M20-[7,5]` `ht = [26, 25]` `Mask92` (`436.2M` perms) at `logCap = 2^120`. -/
def sched_M20_75_2625_Mask92_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m20_368_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2625
  queries       := [17, 13]
  foldNeed      := [51108, 43985]
  foldT         := [349481022973925, 406076528865553]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [6277371840983, 6979213661380]
  lamT          := [270990822808808]
  batchT        := 545215998844669
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- `1SP-M20-[7,5]` `ht = [25, 24]` `Mask126` `q = [19, 14]` (`251.7M` perms `26.8M` Floor Safe) at `2^96`. -/
def sched_M20_75_2524_Mask126_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m20_504_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2524
  queries       := [19, 14]
  foldNeed      := [22888, 44005]
  foldT         := [805169943865784, 418787175893650]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [11815018992307, 5302839159481]
  lamT          := [356007527773593]
  batchT        := 775358872231574
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23] ]

/-- `1SP-M20-[7,5]` `ht = [25, 24]` `Mask126` `q = [19, 14]` (`251.7M` perms `26.8M` Floor Safe) at `2^120`. -/
def sched_M20_75_2524_Mask126_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m20_504_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2524
  queries       := [19, 14]
  foldNeed      := [22888, 44005]
  foldT         := [780377320960826, 405891969597804]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [3054511331977, 7647887302461]
  lamT          := [345045419147133]
  batchT        := 751484185549957
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- D154 NEW Dual Size+Score King: `1SP-M20-[7,5]` `ht = [25, 24]` `Mask92` `q = [18, 14]` (`218.1M` perms) at `2^96`. -/
def sched_M20_75_2524_Mask92_q1814_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m20_368_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2524
  queries       := [18, 14]
  foldNeed      := [22888, 44005]
  foldT         := [805169943865784, 418787175893650]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [1515793176483, 5302839159481]
  lamT          := [373807904162273]
  batchT        := 775358872231574
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23] ]

/-- D154 NEW Dual Size+Score King: `1SP-M20-[7,5]` `ht = [25, 24]` `Mask92` `q = [18, 14]` (`218.1M` perms) at `2^120`. -/
def sched_M20_75_2524_Mask92_q1814_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m20_368_496
  stackLog32    := 20
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M20_75_2524
  queries       := [18, 14]
  foldNeed      := [22888, 44005]
  foldT         := [780377320960826, 405891969597804]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [1188794822341, 7647887302461]
  lamT          := [362297690104490]
  batchT        := 751484185549957
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- D154 NEW `1SP-M20-[7,5]` `ht = [25, 24]` `Mask126` `q = [18, 14]` (`-631 B` vs `q = [19, 14]`) at `2^96` & `2^120`. -/
def sched_M20_75_2524_Mask126_q1814_96 : Schedule2L :=
  { sched_M20_75_2524_Mask92_q1814_96 with
      leafProfile := LeafWidthProfile.m20_504_496
      queryT := [933895193761, 5302839159481]
      mchgBytesList := [
        [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 25, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23],
        [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23] ] }

def sched_M20_75_2524_Mask126_q1814_120 : Schedule2L :=
  { sched_M20_75_2524_Mask92_q1814_120 with
      leafProfile := LeafWidthProfile.m20_504_496
      queryT := [854227555593, 7647887302461]
      mchgBytesList := [
        [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
        [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29] ] }

/-- Tight `gFold = 16` (`foldNeed = 22,627 <= 51,200`) `1SP-M21-[8,5]` L0 level (`κ = 13, R = 12, k = 8`, `ht = 25`,
`A_end = 530,105`, `listOf = 2,973`). -/
def level0_M21_ht25_tight : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (13, 12, 8, 530105, [
    (320, 655619, 526462), (320, 654712, 526464), (320, 653815, 526472), (320, 652926, 526484),
    (320, 652047, 526476), (320, 651177, 526480), (320, 650315, 526482), (320, 649462, 526484)])

/-- `1SP-M21-[8,5]` (`ht = [25, 24]`, `κ = [13, 8]`, `R = [12, 16]`, `fold = [8, 5]`, `residualLog = 8`,
`A_end = [530105, 69527]`, `285.2M` Merkle perms, `0/100k > 20 s` even at `26.8M` Floor!). -/
def levels_M21_85_2524 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [level0_M21_ht25_tight, level1_M20_ht24_tight]

/-- **Milestone B3-3 `1SP-M21-[8,5]-Mask160` (`640 B` `5p` L0 tag `645 B` + `496 B` `4p` `L1Recover` L1 tag `501 B`,
`ht = [25, 24]`, `q = [18, 14]`, `285.2M` perms, `~44,749 B` projected)** at `logCap = 2^96`. -/
def sched_M21_85_2524_Mask160_96 : Schedule2L where
  profile       := LogCapProfile.p96
  leafProfile   := LeafWidthProfile.m21_640_496
  stackLog32    := 21
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M21_85_2524
  queries       := [18, 14]
  foldNeed      := [22627, 44005]
  foldT         := [814457492164231, 418787175893650]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [1514431316464, 5302839159481]
  lamT          := [373807904162273]
  batchT        := 774837271913894
  mchgBytesList := [
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23],
    [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23] ]

/-- **Milestone B3-3 `1SP-M21-[8,5]-Mask160` (`640 B` `5p` L0 tag `645 B` + `496 B` `4p` `L1Recover` L1 tag `501 B`,
`ht = [25, 24]`, `q = [18, 14]`, `285.2M` perms, `~47,717 B` projected)** at `logCap = 2^120`. -/
def sched_M21_85_2524_Mask160_120 : Schedule2L where
  profile       := LogCapProfile.p120
  leafProfile   := LeafWidthProfile.m21_640_496
  stackLog32    := 21
  stackedClaims := 7
  oodSamples    := 2
  levels        := levels_M21_85_2524
  queries       := [18, 14]
  foldNeed      := [22627, 44005]
  foldT         := [789378889033074, 405891969597804]
  oodT          := [2 ^ 64, 2 ^ 64]
  queryT        := [1187739236647, 7647887302461]
  lamT          := [362297690104490]
  batchT        := 750978646239126
  mchgBytesList := [
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29] ]

/-- All 6 real-EPYC M19/M21 2L schedules pass `mchgOK2L`. -/
theorem mchg_ok_all6 :
    sched_M19_2625_96.mchgOK2L = true ∧ sched_M19_2625_120.mchgOK2L = true ∧
    sched_M19_2625_256_96.mchgOK2L = true ∧
    sched_M21_2625_96.mchgOK2L = true ∧ sched_M21_2625_120.mchgOK2L = true ∧
    sched_M21_2624_96.mchgOK2L = true ∧ sched_M21_2624_120.mchgOK2L = true := by
  decide +kernel

/-- All M20 (`ht = [26, 26]` & `ht = [26, 25]`, `Mask92` & `Mask126`, `2^96` & `2^120`, `240/256 B` L1) schedules pass `mchgOK2L`. -/
theorem mchg_ok_M20 :
    sched_M20_2626_Mask92_96.mchgOK2L = true ∧ sched_M20_2626_Mask92_120.mchgOK2L = true ∧
    sched_M20_2626_Mask126_96.mchgOK2L = true ∧ sched_M20_2626_Mask126_120.mchgOK2L = true ∧
    sched_M20_2626_Mask92_256_96.mchgOK2L = true ∧ sched_M20_2626_Mask126_256_120.mchgOK2L = true ∧
    sched_M20_2625_Mask92_96.mchgOK2L = true ∧ sched_M20_2625_Mask92_120.mchgOK2L = true ∧
    sched_M20_2625_Mask126_96.mchgOK2L = true ∧ sched_M20_2625_Mask126_120.mchgOK2L = true ∧
    sched_M20_2625_Mask92_256_96.mchgOK2L = true ∧ sched_M20_2625_Mask126_256_120.mchgOK2L = true := by
  decide +kernel

/-- All 6 real-EPYC M19/M21 2L schedules pass `whirOK2L`. -/
theorem whir_ok_all6 :
    sched_M19_2625_96.whirOK2L = true ∧ sched_M19_2625_120.whirOK2L = true ∧
    sched_M19_2625_256_96.whirOK2L = true ∧
    sched_M21_2625_96.whirOK2L = true ∧ sched_M21_2625_120.whirOK2L = true ∧
    sched_M21_2624_96.whirOK2L = true ∧ sched_M21_2624_120.whirOK2L = true := by
  decide +kernel

/-- All M20 (`ht = [26, 26]` & `ht = [26, 25]`, `Mask92` & `Mask126`, `2^96` & `2^120`, `240/256 B` L1) schedules pass `whirOK2L`. -/
theorem whir_ok_M20 :
    sched_M20_2626_Mask92_96.whirOK2L = true ∧ sched_M20_2626_Mask92_120.whirOK2L = true ∧
    sched_M20_2626_Mask126_96.whirOK2L = true ∧ sched_M20_2626_Mask126_120.whirOK2L = true ∧
    sched_M20_2626_Mask92_256_96.whirOK2L = true ∧ sched_M20_2626_Mask126_256_120.whirOK2L = true ∧
    sched_M20_2625_Mask92_96.whirOK2L = true ∧ sched_M20_2625_Mask92_120.whirOK2L = true ∧
    sched_M20_2625_Mask126_96.whirOK2L = true ∧ sched_M20_2625_Mask126_120.whirOK2L = true ∧
    sched_M20_2625_Mask92_256_96.whirOK2L = true ∧ sched_M20_2625_Mask126_256_120.whirOK2L = true := by
  decide +kernel

/-- Tightness controls across all 6 M19/M21 schedules. -/
theorem tight_controls_all6 :
    sched_M19_2625_96.tightOK2L = true ∧ sched_M19_2625_120.tightOK2L = true ∧
    sched_M21_2625_96.tightOK2L = true ∧ sched_M21_2625_120.tightOK2L = true ∧
    sched_M21_2624_96.tightOK2L = true ∧ sched_M21_2624_120.tightOK2L = true := by
  decide +kernel

/-- Tightness controls across all 8 M20 schedules (`foldNeed - 1`, `foldT + 1`, `queryT + 1`, `lamT + 1`, `batchT + 1` ALL fail!). -/
theorem tight_controls_M20 :
    sched_M20_2626_Mask92_96.tightOK2L = true ∧ sched_M20_2626_Mask92_120.tightOK2L = true ∧
    sched_M20_2626_Mask126_96.tightOK2L = true ∧ sched_M20_2626_Mask126_120.tightOK2L = true ∧
    sched_M20_2625_Mask92_96.tightOK2L = true ∧ sched_M20_2625_Mask92_120.tightOK2L = true ∧
    sched_M20_2625_Mask126_96.tightOK2L = true ∧ sched_M20_2625_Mask126_120.tightOK2L = true := by
  decide +kernel

/-- All 8 Pareto-dominant `1SP-M20-[7,5]` (`residualLog = 8`) schedules pass `mchgOK2L`. -/
theorem mchg_ok_M20_75 :
    sched_M20_75_2624_Mask92_96.mchgOK2L = true ∧ sched_M20_75_2624_Mask92_120.mchgOK2L = true ∧
    sched_M20_75_2624_Mask126_96.mchgOK2L = true ∧ sched_M20_75_2624_Mask126_120.mchgOK2L = true ∧
    sched_M20_75_2625_Mask92_96.mchgOK2L = true ∧ sched_M20_75_2625_Mask92_120.mchgOK2L = true ∧
    sched_M20_75_2524_Mask126_96.mchgOK2L = true ∧ sched_M20_75_2524_Mask126_120.mchgOK2L = true := by
  decide +kernel

/-- All 8 Pareto-dominant `1SP-M20-[7,5]` (`residualLog = 8`) schedules pass `whirOK2L`. -/
theorem whir_ok_M20_75 :
    sched_M20_75_2624_Mask92_96.whirOK2L = true ∧ sched_M20_75_2624_Mask92_120.whirOK2L = true ∧
    sched_M20_75_2624_Mask126_96.whirOK2L = true ∧ sched_M20_75_2624_Mask126_120.whirOK2L = true ∧
    sched_M20_75_2625_Mask92_96.whirOK2L = true ∧ sched_M20_75_2625_Mask92_120.whirOK2L = true ∧
    sched_M20_75_2524_Mask126_96.whirOK2L = true ∧ sched_M20_75_2524_Mask126_120.whirOK2L = true := by
  decide +kernel

/-- All 12 Pareto-dominant `1SP-M20-[7,5]` (`residualLog = 8`) schedules (including D154 `q = [18, 14]` breakthroughs) pass `mchgOK2L`, `whirOK2L`, and `tightOK2L`. -/
theorem mchg_ok_M20_75_q1814 :
    sched_M20_75_2524_Mask92_q1814_96.mchgOK2L = true ∧ sched_M20_75_2524_Mask92_q1814_120.mchgOK2L = true ∧
    sched_M20_75_2524_Mask126_q1814_96.mchgOK2L = true ∧ sched_M20_75_2524_Mask126_q1814_120.mchgOK2L = true := by
  decide +kernel

theorem whir_ok_M20_75_q1814 :
    sched_M20_75_2524_Mask92_q1814_96.whirOK2L = true ∧ sched_M20_75_2524_Mask92_q1814_120.whirOK2L = true ∧
    sched_M20_75_2524_Mask126_q1814_96.whirOK2L = true ∧ sched_M20_75_2524_Mask126_q1814_120.whirOK2L = true := by
  decide +kernel

theorem tight_controls_M20_75_q1814 :
    sched_M20_75_2524_Mask92_q1814_96.tightOK2L = true ∧ sched_M20_75_2524_Mask92_q1814_120.tightOK2L = true ∧
    sched_M20_75_2524_Mask126_q1814_96.tightOK2L = true ∧ sched_M20_75_2524_Mask126_q1814_120.tightOK2L = true := by
  decide +kernel

/-- Tightness controls across all 8 Pareto-dominant `1SP-M20-[7,5]` schedules. -/
theorem tight_controls_M20_75 :
    sched_M20_75_2624_Mask92_96.tightOK2L = true ∧ sched_M20_75_2624_Mask92_120.tightOK2L = true ∧
    sched_M20_75_2624_Mask126_96.tightOK2L = true ∧ sched_M20_75_2624_Mask126_120.tightOK2L = true ∧
    sched_M20_75_2625_Mask92_96.tightOK2L = true ∧ sched_M20_75_2625_Mask92_120.tightOK2L = true ∧
    sched_M20_75_2524_Mask126_96.tightOK2L = true ∧ sched_M20_75_2524_Mask126_120.tightOK2L = true := by
  decide +kernel

/-- Exact `mchgOK2L`, `whirOK2L`, and `tightOK2L` checks for `1SP-M21-[8,5]-Mask160 [25, 24] q = [18, 14]` (`2^96` & `2^120`). -/
theorem mchg_ok_M21_85_2524 :
    sched_M21_85_2524_Mask160_96.mchgOK2L = true ∧ sched_M21_85_2524_Mask160_120.mchgOK2L = true := by
  decide +kernel

theorem whir_ok_M21_85_2524 :
    sched_M21_85_2524_Mask160_96.whirOK2L = true ∧ sched_M21_85_2524_Mask160_120.whirOK2L = true := by
  decide +kernel

theorem tight_controls_M21_85_2524 :
    sched_M21_85_2524_Mask160_96.tightOK2L = true ∧ sched_M21_85_2524_Mask160_120.tightOK2L = true := by
  decide +kernel

/-! ## 3. Parameterized `epsNum` escape bridges (simultaneous `2^96` & `2^120` soundness) -/

theorem nnreal_le_of_eps {epsNum a p q : ℕ} (h : a * 2 ^ q ≤ epsNum * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ (epsNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

theorem groupT_le_profile {p : LogCapProfile} {c T : ℕ}
    (h : 2048 * c * T ≤ p.epsIBNum * 2 ^ 64) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ p.εIB := by
  refine nnreal_le_of_eps ?_
  calc c * T * 2 ^ 139 = 2048 * c * T * 2 ^ 128 := by ring
    _ ≤ p.epsIBNum * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h
    _ = p.epsIBNum * 2 ^ 192 := by rw [mul_assoc, ← pow_add]

theorem eRoundT_parOfB_le_profile {p : LogCapProfile} {b T : ℕ}
    (h : 2048 * b * T ≤ p.epsIBNum * 2 ^ 64) (pl : PLv) (i s : ℕ) :
    eRoundT E2 T (parOfB b pl i s) ≤ p.εIB_enn := by
  have hn := groupT_le_profile (p := p) h
  have hc : ((((b * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 : ℝ≥0) : ℝ≥0∞) ≤
      ((p.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [p.εIB_coe] at hc
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast] at hc
  refine le_of_eq_of_le ?_ hc
  simp only [eRoundT, parOfB, thrP_eq, card_E2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  calc (T : ℝ≥0∞) * 2⁻¹ ^ 64 * ((b : ℝ≥0∞) * 2 ^ 128) * 2⁻¹ ^ (128 * 2)
      = (b : ℝ≥0∞) * T * ((2 : ℝ≥0∞) ^ 128 * 2⁻¹ ^ 128) * 2⁻¹ ^ 192 := by ring
    _ = (b : ℝ≥0∞) * T * 2⁻¹ ^ 192 := by rw [two_pow_mul_inv_pow, mul_one]

theorem qryT_le_profile {p : LogCapProfile} {n w a B T : ℕ} (hn : 0 < n)
    (h : 2048 * T * (B ^ w * 2 ^ 128 + a * n ^ w) ≤ p.epsIBNum * 2 ^ 64 * n ^ w) :
    thrP T * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≤ p.εIB_enn := by
  have hcast : (2048 : ℝ) * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w) ≤
      (p.epsIBNum : ℝ) * 2 ^ 64 * (n : ℝ) ^ w := by exact_mod_cast h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR0 : (n : ℝ) ≠ 0 := hnR.ne'
  have key : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤
      (p.epsIBNum : ℝ) * (2 : ℝ)⁻¹ ^ 139 := by
    have e : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) =
        (2048 * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w)) * ((2 : ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n : ℝ) ^ w)) := by
      rw [div_pow]; field_simp; ring
    have e' : (p.epsIBNum : ℝ) * 2 ^ 64 * (n : ℝ) ^ w * ((2 : ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n : ℝ) ^ w)) =
        (p.epsIBNum : ℝ) * (2 : ℝ)⁻¹ ^ 139 := by field_simp
    rw [e, ← e']
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : thrP T * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  unfold LogCapProfile.εIB_enn
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [thrP, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact key

theorem eOod2T_le_profile {p : LogCapProfile} {ko ℓ h κ' ℓ' h' kq t c : ℕ}
    {hκ : 0 + ℓ' + κ' = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Lst : ℕ) (hadm : 2048 * (Lst * (Lst - 1) / 2) * (ko + 1) ^ 2 * T ≤ p.epsIBNum * 2 ^ 192) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤ p.εIB_enn := by
  have hn : ((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ p.εIB := by
    refine nnreal_le_of_eps ?_
    have h' : 2048 * Lst.choose 2 * (ko + 1) ^ 2 * T ≤ p.epsIBNum * 2 ^ 192 := by
      rw [Nat.choose_two_right]; exact hadm
    calc Lst.choose 2 * (ko + 1) ^ 2 * T * 2 ^ 139 = 2048 * Lst.choose 2 * (ko + 1) ^ 2 * T * 2 ^ 128 := by ring
      _ ≤ p.epsIBNum * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
      _ = p.epsIBNum * 2 ^ 320 := by rw [mul_assoc, ← pow_add]
  have hc' : ((((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 : ℝ≥0) : ℝ≥0∞) ≤
      ((p.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [p.εIB_coe] at hc'
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ 2 = _
  simp only [card_E2, thrP_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]; ring

theorem ePosT_le_profile {p : LogCapProfile} {ko ℓ h κ' ℓ' h' kq t c : ℕ}
    {hκ : 0 + ℓ' + κ' = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Aeff : ℕ) (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    ePosT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Aeff ≤ p.εIB_enn := by
  have := qryT_le_profile (p := p) (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

theorem eLamT_le_profile {p : LogCapProfile} {ko ℓ h κ' ℓ' h' kq t c : ℕ}
    {hκ : 0 + ℓ' + κ' = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Lst : ℕ) (hadm : 2048 * ((t + 2) * Lst) * T ≤ p.epsIBNum * 2 ^ 64) :
    eLamT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤ p.εIB_enn := by
  have h1 : 2048 * T * (0 ^ 1 * 2 ^ 128 + (t + 2) * Lst * 1 ^ 1) ≤ p.epsIBNum * 2 ^ 64 * 1 ^ 1 := by linarith
  have h2 := qryT_le_profile (p := p) (n := 1) (w := 1) (B := 0) (a := (t + 2) * Lst) (by decide) h1
  unfold eLamT
  simpa only [tailE2, card_E2, Nat.cast_zero, ENNReal.zero_div, zero_pow (by decide : 1 ≠ 0), add_zero] using h2

theorem eFinT_le_profile {p : LogCapProfile} {κ ℓ h kq t c : ℕ}
    {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c}
    (T Aeff : ℕ) (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T Aeff ≤ p.εIB_enn := by
  have := qryT_le_profile (p := p) (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

/-! ## 4. Parameterized 2-level `LadS` (`MidLvS` + `FinLvS`, `tree < 2`) & `LadOKS` + MCHG bounds -/

/-- Pack an `nWords`-`K`-word leaf row into `⌈nWords / 2⌉` `E2` elements (`23 E2` for `368 B`, `32 E2` for `504 B`, `40 E2` for `640 B`). -/
def rowToE2N (nWords : ℕ) (r : List K) : List E2 :=
  (List.range ((nWords + 1) / 2)).map fun j ↦ ⟨r.getD (2 * j) 0, r.getD (2 * j + 1) 0⟩

def rowsToE2N (nWords : ℕ) (rows : List (List K)) : List E2 :=
  rows.flatMap (rowToE2N nWords)

/-- Local two-OOD weight glue (`PT-28` Scalpel #1: avoids importing 3L `Subfield32Ladder`). -/
noncomputable def wGlueE2_2L (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + o.lam * Lvm6.Subfield32.Deployed.eqL o.z y + o.lam ^ 2 * Lvm6.Subfield32.Deployed.eqL o.z' y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) y)

theorem den_wGlueE2_2L (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.den (wGlueE2_2L κ' ℓ' ko t h w o) =
      glued2 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z o.z'
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show Lvm6.Subfield32.Deployed.denE κ' _ U = _
  rw [Lvm6.Subfield32.Deployed.denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = Lvm6.Subfield32.Deployed.denE (m := 0) (ko + 1) Φ (Lvm6.Subfield32.Deployed.phiE κ' ℓ' ko hκ U) +
    o.lam * Lvm6.Subfield32.Deployed.mleEval o.z (Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U) +
    o.lam ^ 2 * Lvm6.Subfield32.Deployed.mleEval o.z' (Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * evx (domE h hh) (o.ps k) (Lvm6.Subfield32.Deployed.phiE κ' ℓ' ko hκ U)
  rw [Lvm6.Subfield32.Deployed.denE_phiE κ' ℓ' ko hκ hko.le,
    Lvm6.Subfield32.Deployed.mleEval_eq_sum, Lvm6.Subfield32.Deployed.mleEval_eq_sum]
  simp only [Lvm6.Subfield32.Deployed.evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE2_2L, add_mul, Finset.sum_mul]
  ring_nf

theorem hglue_E2_2L {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOut2 E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE2_2L κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 :=
    Lvm6.Subfield32.Deployed.MA_wFolds ℓ (ko + 1) rs w hw.2
  exact Lvm6.Subfield32.Deployed.MA_add
    (Lvm6.Subfield32.Deployed.MA_add
      (Lvm6.Subfield32.Deployed.MA_add hΦ (Lvm6.Subfield32.Deployed.MA_mul_const _ (Lvm6.Subfield32.Deployed.MA_eqL o.z)))
      (Lvm6.Subfield32.Deployed.MA_mul_const _ (Lvm6.Subfield32.Deployed.MA_eqL o.z')))
    (Lvm6.Subfield32.Deployed.MA_sum _ _ fun k _ ↦ Lvm6.Subfield32.Deployed.MA_mul_const _ (Lvm6.Subfield32.Deployed.MA_colL _ _))

/-- Level-0 `MidLvS` for a 2-level WHIR ladder with `nLanes` active `u32` lanes (`92`, `126`, or `160`). -/
noncomputable def midE2L (nLanes nWords TF TO TQ TLam b wd' : ℕ) (pl : PLv)
    (ko ℓ h κ' ℓ' h' kq t c A' : ℕ)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf := TF
  TO := TO
  TQ := TQ
  TLam := TLam
  nBind := ((nWords + 1) / 2) * t
  rowBind := rowsToE2N nWords
  ht := h'
  wd := wd'
  i := 0
  t₀ := 1
  par := parOfB b pl 0
  A' := A'
  vals := valsE2L nLanes true h ℓ (ko + 1) hh
  wGlue := wGlueE2_2L κ' ℓ' ko t h
  word := wordE2L nLanes true 0 (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- Level-1 `FinLvS` for a 2-level WHIR ladder (`i = 1`, `tree < 2`, `residualLog = 8`). -/
noncomputable def finE2L (nLanes TF TQ b : ℕ) (pl : PLv) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLvS E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  Tf := TF
  Tq := TQ
  i := 1
  t₀ := 1
  par := parOfB b pl 1
  fv := fvE2L nLanes false h ℓ hh
  chk := chkDirect κ
  word := wordE2L nLanes false 1 (0 + ℓ) h
  WOK := wokE κ ℓ

private theorem levelRounds_okOfB_profile {p : LogCapProfile} (hpL : p.ledgerOK = true)
    {pl : PLv} {i b T : ℕ} (hpl : levelCheckB pl i b = true)
    (hadm : 2048 * b * T ≤ p.epsIBNum * 2 ^ 64) :
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → RoundOK (Fintype.card E2)
      (roundN (lvOf pl i).1 (lvOf pl i).2.1) (roundD (lvOf pl i).1 (lvOf pl i).2.2.1) (parOfB b pl i s)) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRoundT E2 T (parOfB b pl i s) < 1) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRoundT E2 T (parOfB b pl i s) ≤ p.εIB_enn) ∧
    (∀ s, 1 ≤ s → s + 1 < 1 + (lvOf pl i).2.2.1 → (parOfB b pl i s).A ≤ (parOfB b pl i (s + 1)).A - 1) ∧
    (0 < (lvOf pl i).2.2.1 → (lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1 ≤ (parOfB b pl i 1).A - 1) ∧
    aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1) 1 (lvOf pl i).2.2.1 =
      (lvOf pl i).2.2.2.1 := by
  unfold levelCheckB at hpl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl
  obtain ⟨⟨hk1, hkA⟩, hall⟩ := hpl
  have hlt1 := p.εIB_lt_one_of_ledger hpL
  refine ⟨fun s h1 h2 ↦ card_E2 ▸ ?_, fun s _ _ ↦ (eRoundT_parOfB_le_profile hadm pl i s).trans_lt hlt1,
    fun s _ _ ↦ eRoundT_parOfB_le_profile hadm pl i s, fun s _ h2 ↦ ?_, fun _ ↦ ?_, ?_⟩
  · have h' := List.all_eq_true.mp hall (s - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h1] at h'
    exact roundOK_of_foldRoundOK h'
  · simp only [parOfB, LeanVM.Protocol.Whir.AffineCombiner.roundA]; omega
  · simp only [parOfB, LeanVM.Protocol.Whir.AffineCombiner.roundA]; omega
  · rw [aOut_pos _ _ _ _ (by omega)]
    simp only [parOfB, LeanVM.Protocol.Whir.AffineCombiner.roundA]; omega

/-- Generic 2-level `LadOKS` proof for `midE2L` at any `LogCapProfile` (`2^96` or `2^120`). -/
theorem midOKS_2L {p : LogCapProfile} (hpL : p.ledgerOK = true)
    {nLanes nWords TF TO TQ TLam b wd' : ℕ}
    (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) (hTLam : TLam ≤ 2 ^ 64)
    {pl : PLv} (ko ℓ h κ' ℓ' h' kq t c A' : ℕ)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpl : levelCheckB pl 0 b = true)
    (hadm : 2048 * b * TF ≤ p.epsIBNum * 2 ^ 64)
    (hN : roundN (lvOf pl 0).1 (lvOf pl 0).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 0).1 (lvOf pl 0).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ)
    (hk : (lvOf pl 0).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : 2048 * (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') - 1) / 2) *
      (ko + 1) ^ 2 * TO ≤ p.epsIBNum * 2 ^ 192)
    (hp : 2048 * TQ * (((lvOf pl 0).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t)
    (hlam : 2048 * ((t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) * TLam ≤ p.epsIBNum * 2 ^ 64) :
    MidOKS p.εIB_enn (midE2L nLanes nWords TF TO TQ TLam b wd' pl ko ℓ h κ' ℓ' h' kq t c A'
      hκ hko hℓ hℓ' hh hh' hc hch ht) ((lvOf pl 0).2.2.2.1 - ℓ) 1 (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB_profile hpL hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hlt1 := p.εIB_lt_one_of_ledger hpL
  have heO := eOod2T_le_profile (p := p) (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TO (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hood
  have heP := ePosT_le_profile (p := p) (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ (lvOf pl 0).2.2.2.1 hp
  have heL := eLamT_le_profile (p := p) (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TLam (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hlam
  exact {
    hTf := hTF, hTO := hTO, hTQ := hTQ, hTLam := hTLam
    hpar := h1, he := h2, heT := h3, hchain := h4, ha := h5
    hstab := fun cs c hl ↦ wordE2L_append nLanes true 0 (0 + ℓ) h cs c hl
    hread := fun rs h₀ _ ps rows hans hi ↦ hread_valsE2L nLanes true 0 h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap := hgap
    heO := heO.trans_lt hlt1
    heOT := heO
    heP := by dsimp only [midE2L]; rw [h6]; exact heP.trans_lt hlt1
    hePT := by dsimp only [midE2L]; rw [h6]; exact heP
    heL := heL.trans_lt hlt1
    heLT := heL
    hi' := rfl, hdom' := rfl, hd' := rfl
    hWH := fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue := fun w hw rs o ↦ hglue_E2_2L hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE2_2L ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

/-- Generic 2-level `FinOKS` proof for `finE2L` at any `LogCapProfile` (`2^96` or `2^120`). -/
theorem finOKS_2L {p : LogCapProfile} (hpL : p.ledgerOK = true)
    {nLanes TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    {pl : PLv} (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpl : levelCheckB pl 1 b = true)
    (hadm : 2048 * b * TF ≤ p.epsIBNum * 2 ^ 64)
    (hN : roundN (lvOf pl 1).1 (lvOf pl 1).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 1).1 (lvOf pl 1).2.2.1 = 2 ^ κ - 1 + ℓ)
    (hk : (lvOf pl 1).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl 1).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKS p.εIB_enn (finE2L nLanes TF TQ b pl κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) ((lvOf pl 1).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB_profile hpL hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hlt1 := p.εIB_lt_one_of_ledger hpL
  have heF := eFinT_le_profile (p := p) (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ')
    (hh := hh) (hc := hc) (hch := hch) (ht := ht) TQ (lvOf pl 1).2.2.2.1 hq
  exact {
    hTf := hTF, hTq := hTQ
    hpar := h1, he := h2, heT := h3, hchain := h4, ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE2L nLanes false 1 h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_direct (le_of_lt hκ) w hw σ rs s
    heF := by dsimp only [finE2L]; rw [h6]; exact heF.trans_lt hlt1
    heFT := by dsimp only [finE2L]; rw [h6]; exact heF }

/-! ## 5. Generic 2-level stack decoding, `Subfield32.low` ball, and `openSpec2L` -/

/-- Level-0 stack decoding for `(κ₀, l0Fold)` (`M_32 = κ₀ + l0Fold`: `12+7 = 19` or `13+8 = 21`). -/
noncomputable def dec2L (κ₀ l0Fold : ℕ) (U : Tup E2 (0 + l0Fold)) : Stack := fun x ↦
  (lowMsgF κ₀ (U fun i ↦ x.testBit (κ₀ + i)) fun i ↦ x.testBit i).re

/-- Opening program for a 2-level ladder `lad` on a linear claim `(w, σ)`. -/
noncomputable def whirP2L {n l0Fold : ℕ} (lad : LadS E2 WtE n l0Fold)
    (cl : WtE.Wt (0 + l0Fold) × E2) : VerifierProgram Bool :=
  ladPS WtE chalE2T lad cl.1 cl.2

/-- Every stack in a 2-level WHIR level-0 ball unconditionally lies in `Subfield32.low` (`GF(2^32)`). -/
theorem ball2L_mem_low {nLanes κ₀ l0Fold h0 A0 : ℕ} (hκ : κ₀ ≤ 32) (hh : h0 ≤ 32)
    (hd : 2 ^ κ₀ - 1 + l0Fold < A0) {cs : List (ℕ × ℕ × Word)} {U : Tup E2 (0 + l0Fold)}
    (hU : DegLE (2 ^ κ₀ - 1 + l0Fold) U)
    (hag : A0 ≤ (agree (domE h0 (le_trans hh (by omega))) U (wordE2L nLanes true 0 (0 + l0Fold) h0 cs)).card)
    (x : ℕ) : dec2L κ₀ l0Fold U x ∈ Lvm6.Subfield32.low := by
  have hh64 : h0 ≤ 64 := le_trans hh (by omega)
  exact Lvm6.Tower32.lowMsgF_re_mem_low_of_agree hκ (U fun i ↦ x.testBit (κ₀ + i)) (hU _)
    (fun p : Fin (2 ^ h0) ↦ Lvm6.Subfield32.point p)
    (fun p q hpq ↦ Fin.ext (ofBits_injOn (lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by omega) hh64))
      (lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by omega) hh64)) hpq))
    (fun p ↦ Lvm6.Subfield32.point_mem (lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by omega) hh)))
    (agree (domE h0 hh64) U (wordE2L nLanes true 0 (0 + l0Fold) h0 cs))
    (by omega)
    (fun p hp ↦ by
      rw [mem_agree] at hp
      have hpe := hp (fun i ↦ x.testBit (κ₀ + i))
      rw [show domE h0 hh64 p = algebraMap K E2 (Lvm6.Subfield32.point p) from rfl] at hpe
      obtain ⟨a, ha, hw⟩ := wordE2L_true_mem_low nLanes 0 (0 + l0Fold) h0 cs (fun i ↦ x.testBit (κ₀ + i)) p
      exact ⟨a, ha, hpe.trans hw⟩)
    (fun i ↦ x.testBit i)

/-- End-to-end 2-level WHIR + MCHG + `L1Recover` + weave-free `Driver2LFast` certification bundle
against a `StackCommitIface`. -/
structure TwoLevelCert (I : StackCommitIface) (s : Schedule2L) (h0 h1 : ℕ) where
  hI_valid     : I.validB = true
  hMchg        : s.mchgOK2L = true
  hWhir        : s.whirOK2L = true
  hTight       : s.tightOK2L = true
  hTags        : isMchgLeafLen I.leafProfile.l0QueryTag ∧ isMchgLeafLen I.leafProfile.l1QueryTag
  lad          : LadS E2 WtE (2 ^ h0) I.l0Fold
  hLadOK       : LadOKS s.profile.εIB_enn lad ((s.lvAt 0).2.2.2.1 - I.l0Fold)
  /-- Adaptive MCHG-Merkle L0 & L1 query escape at `A_eff = A_end + deltaA2L` (`tree < 2`). -/
  hMchgEscL0   : 2048 * s.queryT.getD 0 0 * ((s.aEff2L 0 - 1) ^ (s.queries.getD 0 0) * 2 ^ 128) ≤
                   s.profile.epsIBNum * 2 ^ 64 * (2 ^ h0) ^ (s.queries.getD 0 0)
  hMchgEscL1   : 2048 * s.queryT.getD 1 0 * ((s.aEff2L 1 - 1) ^ (s.queries.getD 1 0) * 2 ^ 128) ≤
                   s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ (s.queries.getD 1 0)
  /-- Opening soundness (`openSpecLS`) on the `StackCommitIface`'s linear claims (dummy zero claim). -/
  hOpenSpec    : Nonempty (Spec (whirP2L lad (StackCommitIface.zeroClaim I.kappa0 I.l0Fold))
                   (fun h ↦ (commits h).length = lad.i + 1 ∧
                     Doomed (ballS lad (dec2L I.kappa0 I.l0Fold) ((s.lvAt 0).2.2.2.1 - I.l0Fold))
                       (fun _ ↦ True) h)
                   (fun b _ ↦ b = false) s.profile.εIB_enn 0 0)
  /-- Unconditional `LadSpecUS` soundness on acceptance (`OpenSemS` holds except with probability `≤ εIB`). -/
  hUncondSpec  : ∀ w σ N,
                   Nonempty (Spec (ladPS WtE chalE2T lad w σ)
                     (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
                     (fun b h' ↦ b = true →
                       OpenSemS WtE chalE2T lad w σ ((s.lvAt 0).2.2.2.1 - I.l0Fold) (commits h') (h'.drop N))
                     s.profile.εIB_enn 0 0)
  /-- `tree < 2` MCHG internal/leaf `mchgMeta2L` query tagging soundness. -/
  hMetaPath    : ∀ tree d j, tree < 2 → d < s.htAt tree → j < 2 ^ d → ∀ dC sib b,
                   qTag (pathQueryMchg2L s.profile.widthCode s.mchgBytes tree d j dC sib b) = 1
  hMetaLeaf    : ∀ tree p, tree < 2 → p < 2 ^ s.htAt tree → ∀ (row : Bytes),
                   row.length = s.leafProfile.leafBytesAt tree →
                   qTag (leafQueryMchg2L s.profile.widthCode s.htAt s.mchgBytes tree p row) = 1

/-! ## 6. Concrete end-to-end certifications for `dummyM19` and `dummyM21` (`2^96` & `2^120`) -/

private theorem MA_zero (n : ℕ) : MA n (fun _ : List E2 ↦ (0 : E2)) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ _ ↦ by simp, fun _ ↦ ih⟩

private theorem mkCert_M19 (s : Schedule2L)
    (hsL : s.levels = levels_M19_2625)
    (hsLP : s.leafProfile = LeafWidthProfile.m19_368_240)
    (hM : s.mchgOK2L = true) (hW : s.whirOK2L = true) (hT : s.tightOK2L = true)
    (hPL : s.profile.ledgerOK = true)
    (hFT0 : s.foldT.getD 0 0 ≤ 2 ^ 64) (hFT1 : s.foldT.getD 1 0 ≤ 2 ^ 64)
    (hQT0 : s.queryT.getD 0 0 ≤ 2 ^ 64) (hQT1 : s.queryT.getD 1 0 ≤ 2 ^ 64)
    (hLT0 : s.lamT.getD 0 0 ≤ 2 ^ 64)
    (hCheck0 : levelCheckB s.levels 0 (s.foldNeed.getD 0 0) = true)
    (hCheck1 : levelCheckB s.levels 1 (s.foldNeed.getD 1 0) = true)
    (hAdmF0 : 2048 * s.foldNeed.getD 0 0 * s.foldT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hAdmF1 : 2048 * s.foldNeed.getD 1 0 * s.foldT.getD 1 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hOod0 : 2048 * (jl (2 ^ 25) (98188 - 4) (2 ^ 8 - 1 + 4) * (jl (2 ^ 25) (98188 - 4) (2 ^ 8 - 1 + 4) - 1) / 2) *
      (11 + 1) ^ 2 * (2 ^ 64) ≤ s.profile.epsIBNum * 2 ^ 192)
    (hQ0 : 2048 * s.queryT.getD 0 0 * ((532450 - 1) ^ 15 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ 26) ^ 15)
    (hQ1 : 2048 * s.queryT.getD 1 0 * ((98188 - 1) ^ 13 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ 25) ^ 13)
    (hLam0 : 2048 * ((15 + 2) * jl (2 ^ 25) (98188 - 4) (2 ^ 8 - 1 + 4)) * s.lamT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hM0 : 2048 * s.queryT.getD 0 0 * ((s.aEff2L 0 - 1) ^ (s.queries.getD 0 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ 26) ^ (s.queries.getD 0 0))
    (hM1 : 2048 * s.queryT.getD 1 0 * ((s.aEff2L 1 - 1) ^ (s.queries.getD 1 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ 25) ^ (s.queries.getD 1 0)) :
    Nonempty (TwoLevelCert StackCommitIface.dummyM19 s 26 25) := by
  let m0 : MidLvS E2 WtE (2 ^ 26) 7 (2 ^ 25) 4 :=
    midE2L 92 46 (s.foldT.getD 0 0) (2 ^ 64) (s.queryT.getD 0 0) (s.lamT.getD 0 0) (s.foldNeed.getD 0 0) 32
      s.levels 11 7 26 8 4 25 3 15 4 (98188 - 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let f1 : FinLvS E2 WtE (2 ^ 25) 4 :=
    finE2L 92 (s.foldT.getD 1 0) (s.queryT.getD 1 0) (s.foldNeed.getD 1 0)
      s.levels 8 4 25 2 13 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let lad : LadS E2 WtE (2 ^ 26) 7 := .mid m0 (.fin f1)
  have hlv0 : (lvOf s.levels 0).2.2.2.1 = 532450 := by rw [hsL]; rfl
  have hlv1 : (lvOf s.levels 1).2.2.2.1 = 98188 := by rw [hsL]; rfl
  have hm0_ok : MidOKS s.profile.εIB_enn m0 ((lvOf s.levels 0).2.2.2.1 - 7) 1 (domE 25 (by norm_num)) (2 ^ 8 - 1 + 4) (wokE 8 4) :=
    midOKS_2L hPL hFT0 le_rfl hQT0 hLT0 11 7 26 8 4 25 3 15 4 (98188 - 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hCheck0 hAdmF0
      (by rw [hsL]; decide) (by rw [hsL]; decide) (by rw [hsL]; decide) (by decide)
      hOod0 (by rw [hlv0]; exact hQ0) hLam0
  have hf1_ok : FinOKS s.profile.εIB_enn f1 ((lvOf s.levels 1).2.2.2.1 - 4) :=
    finOKS_2L hPL hFT1 hQT1 8 4 25 2 13 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hCheck1 hAdmF1 (by rw [hsL]; decide) (by rw [hsL]; decide) (by rw [hsL]; decide)
      (by rw [hlv1]; exact hQ1)
  have hLad : LadOKS s.profile.εIB_enn lad ((s.lvAt 0).2.2.2.1 - 7) := by
    refine ⟨hm0_ok, ?_⟩
    change FinOKS s.profile.εIB_enn f1 (98188 - 4)
    rw [← hlv1]; exact hf1_ok
  have hOpen := openSpecLS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 7) hLad
    (dec2L 12 7) (fun _ ↦ True) (StackCommitIface.zeroClaim 12 7).1 (StackCommitIface.zeroClaim 12 7).2
    ⟨rfl, MA_zero _⟩ (fun _ _ _ _ _ ↦ trivial)
  refine ⟨{
    hI_valid := StackCommitIface.dummyM19_valid
    hMchg := hM, hWhir := hW, hTight := hT
    hTags := LeafWidthProfile.isMchgLeaf_m19_240
    lad := lad
    hLadOK := hLad
    hMchgEscL0 := hM0, hMchgEscL1 := hM1
    hOpenSpec := hOpen
    hUncondSpec := fun w σ N ↦ ⟨ladSpecUS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 7) hLad w σ N⟩
    hMetaPath := fun tree d j ht hd hj dC sib b ↦ by
      have hH : s.htAt tree ≤ 26 := by
        unfold Schedule2L.htAt Schedule2L.lvAt; rw [hsL]
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl <;> decide
      exact mchgMeta2L_qTag (mchgMeta2L_pathQuery (leafBytesFn := s.leafProfile.leafBytesAt) ht hH hd hj dC sib b)
    hMetaLeaf := fun tree p ht hp row hlen ↦ by
      have hH : s.htAt tree ≤ 26 := by
        unfold Schedule2L.htAt Schedule2L.lvAt; rw [hsL]
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl <;> decide
      have htg : isMchgLeafLen (s.leafProfile.leafBytesAt tree + 5) := by
        rw [hsLP]; rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · exact LeafWidthProfile.isMchgLeaf_m19_240.1
        · exact LeafWidthProfile.isMchgLeaf_m19_240.2
      exact mchgMeta2L_qTag (mchgMeta2L_leafQuery ht hH hp hlen htg)
  }⟩

private theorem mkCert_M21 (s : Schedule2L) (h1 q1 A1 : ℕ)
    (hh1 : h1 ≤ 64) (hh1_26 : h1 ≤ 26)
    (hsL0 : s.levels.getD 0 (0, 0, 0, 0, []) = levels_M21_2625.getD 0 (0, 0, 0, 0, []))
    (hsH1 : s.htAt 1 = h1) (_hsQ1 : s.queries.getD 1 0 = q1) (hsA1 : (lvOf s.levels 1).2.2.2.1 = A1)
    (hsN1 : roundN (lvOf s.levels 1).1 (lvOf s.levels 1).2.1 = 2 ^ h1)
    (hsD1 : roundD (lvOf s.levels 1).1 (lvOf s.levels 1).2.2.1 = 2 ^ 8 - 1 + 5)
    (hsK1 : (lvOf s.levels 1).2.2.1 = 5)
    (hsLP : s.leafProfile = LeafWidthProfile.m21_640_496)
    (hM : s.mchgOK2L = true) (hW : s.whirOK2L = true) (hT : s.tightOK2L = true)
    (hPL : s.profile.ledgerOK = true)
    (hFT0 : s.foldT.getD 0 0 ≤ 2 ^ 64) (hFT1 : s.foldT.getD 1 0 ≤ 2 ^ 64)
    (hQT0 : s.queryT.getD 0 0 ≤ 2 ^ 64) (hQT1 : s.queryT.getD 1 0 ≤ 2 ^ 64)
    (hLT0 : s.lamT.getD 0 0 ≤ 2 ^ 64)
    (hCheck0 : levelCheckB s.levels 0 (s.foldNeed.getD 0 0) = true)
    (hCheck1 : levelCheckB s.levels 1 (s.foldNeed.getD 1 0) = true)
    (hAdmF0 : 2048 * s.foldNeed.getD 0 0 * s.foldT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hAdmF1 : 2048 * s.foldNeed.getD 1 0 * s.foldT.getD 1 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hGap1 : 2 ^ h1 * (2 ^ 8 - 1 + 5) < (A1 - 5) * (A1 - 5))
    (hOod0 : 2048 * (jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5) * (jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5) - 1) / 2) *
      (12 + 1) ^ 2 * (2 ^ 64) ≤ s.profile.epsIBNum * 2 ^ 192)
    (hQ0 : 2048 * s.queryT.getD 0 0 * ((749933 - 1) ^ 17 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ 26) ^ 17)
    (hQ1 : 2048 * s.queryT.getD 1 0 * ((A1 - 1) ^ q1 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ q1)
    (hLam0 : 2048 * ((17 + 2) * jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5)) * s.lamT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hM0 : 2048 * s.queryT.getD 0 0 * ((s.aEff2L 0 - 1) ^ (s.queries.getD 0 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ 26) ^ (s.queries.getD 0 0))
    (hM1 : 2048 * s.queryT.getD 1 0 * ((s.aEff2L 1 - 1) ^ (s.queries.getD 1 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ (s.queries.getD 1 0))
    (hch1 : 5 * h1 ≤ 128) (ht1 : q1 ≤ (2 + 1) * 5) :
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 s 26 h1) := by
  let m0 : MidLvS E2 WtE (2 ^ 26) 8 (2 ^ h1) 5 :=
    midE2L 160 80 (s.foldT.getD 0 0) (2 ^ 64) (s.queryT.getD 0 0) (s.lamT.getD 0 0) (s.foldNeed.getD 0 0) 64
      s.levels 12 8 26 8 5 h1 4 17 4 (A1 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hh1 (by norm_num) (by norm_num) (by norm_num)
  let f1 : FinLvS E2 WtE (2 ^ h1) 5 :=
    finE2L 160 (s.foldT.getD 1 0) (s.queryT.getD 1 0) (s.foldNeed.getD 1 0)
      s.levels 8 5 h1 2 q1 5
      (by norm_num) (by norm_num) (by norm_num) hh1 (by norm_num) hch1 ht1
  let lad : LadS E2 WtE (2 ^ 26) 8 := .mid m0 (.fin f1)
  have hlv0 : (lvOf s.levels 0).2.2.2.1 = 749933 := by
    unfold lvOf; rw [hsL0]; rfl
  have hN0 : roundN (lvOf s.levels 0).1 (lvOf s.levels 0).2.1 = 2 ^ 26 := by
    unfold lvOf; rw [hsL0]; decide
  have hD0 : roundD (lvOf s.levels 0).1 (lvOf s.levels 0).2.2.1 = 2 ^ (12 + 1) - 1 + 8 := by
    unfold lvOf; rw [hsL0]; decide
  have hK0 : (lvOf s.levels 0).2.2.1 = 8 := by
    unfold lvOf; rw [hsL0]; decide
  have hm0_ok : MidOKS s.profile.εIB_enn m0 ((lvOf s.levels 0).2.2.2.1 - 8) 1 (domE h1 hh1) (2 ^ 8 - 1 + 5) (wokE 8 5) :=
    midOKS_2L hPL hFT0 le_rfl hQT0 hLT0 12 8 26 8 5 h1 4 17 4 (A1 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh1
      (by norm_num) (by norm_num) (by norm_num) hCheck0 hAdmF0
      hN0 hD0 hK0 hGap1 hOod0 (by rw [hlv0]; exact hQ0) hLam0
  have hf1_ok : FinOKS s.profile.εIB_enn f1 ((lvOf s.levels 1).2.2.2.1 - 5) :=
    finOKS_2L hPL hFT1 hQT1 8 5 h1 2 q1 5
      (by norm_num) (by norm_num) (by norm_num) hh1 (by norm_num) hch1 ht1
      hCheck1 hAdmF1 hsN1 hsD1 hsK1 (by rw [hsA1]; exact hQ1)
  have hLad : LadOKS s.profile.εIB_enn lad ((s.lvAt 0).2.2.2.1 - 8) := by
    refine ⟨hm0_ok, ?_⟩
    change FinOKS s.profile.εIB_enn f1 (A1 - 5)
    rw [← hsA1]; exact hf1_ok
  have hOpen := openSpecLS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 8) hLad
    (dec2L 13 8) (fun _ ↦ True) (StackCommitIface.zeroClaim 13 8).1 (StackCommitIface.zeroClaim 13 8).2
    ⟨rfl, MA_zero _⟩ (fun _ _ _ _ _ ↦ trivial)
  have hH0 : s.htAt 0 = 26 := by
    unfold Schedule2L.htAt Schedule2L.lvAt; rw [hsL0]; decide
  refine ⟨{
    hI_valid := StackCommitIface.dummyM21_valid
    hMchg := hM, hWhir := hW, hTight := hT
    hTags := LeafWidthProfile.isMchgLeaf_m21_496
    lad := lad
    hLadOK := hLad
    hMchgEscL0 := hM0, hMchgEscL1 := hM1
    hOpenSpec := hOpen
    hUncondSpec := fun w σ N ↦ ⟨ladSpecUS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 8) hLad w σ N⟩
    hMetaPath := fun tree d j ht hd hj dC sib b ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · omega
        · rw [hsH1]; exact hh1_26
      exact mchgMeta2L_qTag (mchgMeta2L_pathQuery (leafBytesFn := s.leafProfile.leafBytesAt) ht hH hd hj dC sib b)
    hMetaLeaf := fun tree p ht hp row hlen ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · omega
        · rw [hsH1]; exact hh1_26
      have htg : isMchgLeafLen (s.leafProfile.leafBytesAt tree + 5) := by
        rw [hsLP]; rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · exact LeafWidthProfile.isMchgLeaf_m21_496.1
        · exact LeafWidthProfile.isMchgLeaf_m21_496.2
      exact mchgMeta2L_qTag (mchgMeta2L_leafQuery ht hH hp hlen htg)
  }⟩

/-- **Certified end-to-end 2L backend (`1SP-M19-[7,4]` `ht = [26, 25]`, `368 B` L0 + `240 B` L1 `L1Recover`) at `logCap = 2^96`**. -/
theorem cert_M19_2625_96 : Nonempty (TwoLevelCert StackCommitIface.dummyM19 sched_M19_2625_96 26 25) :=
  mkCert_M19 sched_M19_2625_96 rfl rfl mchg_ok_all6.1 whir_ok_all6.1 tight_controls_all6.1
    LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified end-to-end 2L backend (`1SP-M19-[7,4]` `ht = [26, 25]`, `368 B` L0 + `240 B` L1 `L1Recover`) at `logCap = 2^120`**. -/
theorem cert_M19_2625_120 : Nonempty (TwoLevelCert StackCommitIface.dummyM19 sched_M19_2625_120 26 25) :=
  mkCert_M19 sched_M19_2625_120 rfl rfl mchg_ok_all6.2.1 whir_ok_all6.2.1 tight_controls_all6.2.1
    LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified end-to-end 2L backend (`1SP-M21-[8,5]` `ht = [26, 25]`, `640 B` L0 + `496 B` L1 `L1Recover`) at `logCap = 2^96`**. -/
theorem cert_M21_2625_96 : Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2625_96 26 25) :=
  mkCert_M21 sched_M21_2625_96 25 13 98369 (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    mchg_ok_all6.2.2.2.1 whir_ok_all6.2.2.2.1 tight_controls_all6.2.2.1
    LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)

/-- **Certified end-to-end 2L backend (`1SP-M21-[8,5]` `ht = [26, 25]`, `640 B` L0 + `496 B` L1 `L1Recover`) at `logCap = 2^120`**. -/
theorem cert_M21_2625_120 : Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2625_120 26 25) :=
  mkCert_M21 sched_M21_2625_120 25 13 98369 (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    mchg_ok_all6.2.2.2.2.1 whir_ok_all6.2.2.2.2.1 tight_controls_all6.2.2.2.1
    LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)

/-- **Certified end-to-end 2L backend (`1SP-M21-[8,5]` fast `ht = [26, 24]`, `486.5M` perms) at `logCap = 2^96`**. -/
theorem cert_M21_2624_96 : Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2624_96 26 24) :=
  mkCert_M21 sched_M21_2624_96 24 14 69525 (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    mchg_ok_all6.2.2.2.2.2.1 whir_ok_all6.2.2.2.2.2.1 tight_controls_all6.2.2.2.2.1
    LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)

/-- **Certified end-to-end 2L backend (`1SP-M21-[8,5]` fast `ht = [26, 24]`, `486.5M` perms) at `logCap = 2^120`**. -/
theorem cert_M21_2624_120 : Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2624_120 26 24) :=
  mkCert_M21 sched_M21_2624_120 24 14 69525 (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    mchg_ok_all6.2.2.2.2.2.2 whir_ok_all6.2.2.2.2.2.2 tight_controls_all6.2.2.2.2.2
    LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)

/-- Generic `TwoLevelCert` constructor for any `M_32 = 20` (`κ = [13, 9]`, `fold = [7, 4]`, `residualLog = 9`)
`StackCommitIface` (`Mask92` or `Mask126`, `ht = [26, 25]` or `ht = [26, 26]`, `2^96` or `2^120`). -/
theorem mkCert_M20 (I : StackCommitIface) (s : Schedule2L) (nLanes nWords h1 q1 kq1 c1 A1 : ℕ)
    (hI_val : I.validB = true) (hI_k0 : I.kappa0 = 13) (hI_f0 : I.l0Fold = 7)
    (hI_tags : isMchgLeafLen I.leafProfile.l0QueryTag ∧ isMchgLeafLen I.leafProfile.l1QueryTag)
    (hLP : s.leafProfile = I.leafProfile)
    (hh1 : h1 ≤ 64) (hh1_26 : h1 ≤ 26) (hc1 : 0 < c1) (hch1 : c1 * h1 ≤ 128) (ht1 : q1 ≤ (kq1 + 1) * c1)
    (hsL0 : s.levels.getD 0 (0, 0, 0, 0, []) = levels_M20_2626.getD 0 (0, 0, 0, 0, []))
    (hsH1 : s.htAt 1 = h1) (hsA1 : (lvOf s.levels 1).2.2.2.1 = A1)
    (hsN1 : roundN (lvOf s.levels 1).1 (lvOf s.levels 1).2.1 = 2 ^ h1)
    (hsD1 : roundD (lvOf s.levels 1).1 (lvOf s.levels 1).2.2.1 = 2 ^ 9 - 1 + 4)
    (hsK1 : (lvOf s.levels 1).2.2.1 = 4)
    (hM : s.mchgOK2L = true) (hW : s.whirOK2L = true) (hT : s.tightOK2L = true)
    (hPL : s.profile.ledgerOK = true)
    (hFT0 : s.foldT.getD 0 0 ≤ 2 ^ 64) (hFT1 : s.foldT.getD 1 0 ≤ 2 ^ 64)
    (hQT0 : s.queryT.getD 0 0 ≤ 2 ^ 64) (hQT1 : s.queryT.getD 1 0 ≤ 2 ^ 64)
    (hLT0 : s.lamT.getD 0 0 ≤ 2 ^ 64)
    (hCheck0 : levelCheckB s.levels 0 (s.foldNeed.getD 0 0) = true)
    (hCheck1 : levelCheckB s.levels 1 (s.foldNeed.getD 1 0) = true)
    (hAdmF0 : 2048 * s.foldNeed.getD 0 0 * s.foldT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hAdmF1 : 2048 * s.foldNeed.getD 1 0 * s.foldT.getD 1 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hGap1 : 2 ^ h1 * (2 ^ 9 - 1 + 4) < (A1 - 4) * (A1 - 4))
    (hOod0 : 2048 * (jl (2 ^ h1) (A1 - 4) (2 ^ 9 - 1 + 4) * (jl (2 ^ h1) (A1 - 4) (2 ^ 9 - 1 + 4) - 1) / 2) *
      (12 + 1) ^ 2 * (2 ^ 64) ≤ s.profile.epsIBNum * 2 ^ 192)
    (hQ0 : 2048 * s.queryT.getD 0 0 * ((759262 - 1) ^ 17 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ 26) ^ 17)
    (hQ1 : 2048 * s.queryT.getD 1 0 * ((A1 - 1) ^ q1 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ q1)
    (hLam0 : 2048 * ((17 + 2) * jl (2 ^ h1) (A1 - 4) (2 ^ 9 - 1 + 4)) * s.lamT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hM0 : 2048 * s.queryT.getD 0 0 * ((s.aEff2L 0 - 1) ^ (s.queries.getD 0 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ 26) ^ (s.queries.getD 0 0))
    (hM1 : 2048 * s.queryT.getD 1 0 * ((s.aEff2L 1 - 1) ^ (s.queries.getD 1 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ (s.queries.getD 1 0)) :
    Nonempty (TwoLevelCert I s 26 h1) := by
  let m0 : MidLvS E2 WtE (2 ^ 26) 7 (2 ^ h1) 4 :=
    midE2L nLanes nWords (s.foldT.getD 0 0) (2 ^ 64) (s.queryT.getD 0 0) (s.lamT.getD 0 0) (s.foldNeed.getD 0 0) 32
      s.levels 12 7 26 9 4 h1 4 17 4 (A1 - 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hh1 (by norm_num) (by norm_num) (by norm_num)
  let f1 : FinLvS E2 WtE (2 ^ h1) 4 :=
    finE2L nLanes (s.foldT.getD 1 0) (s.queryT.getD 1 0) (s.foldNeed.getD 1 0)
      s.levels 9 4 h1 kq1 q1 c1
      (by norm_num) (by norm_num) (by norm_num) hh1 hc1 hch1 ht1
  let lad : LadS E2 WtE (2 ^ 26) 7 := .mid m0 (.fin f1)
  have hlv0 : (lvOf s.levels 0).2.2.2.1 = 759262 := by unfold lvOf; rw [hsL0]; rfl
  have hN0 : roundN (lvOf s.levels 0).1 (lvOf s.levels 0).2.1 = 2 ^ 26 := by unfold lvOf; rw [hsL0]; decide
  have hD0 : roundD (lvOf s.levels 0).1 (lvOf s.levels 0).2.2.1 = 2 ^ (12 + 1) - 1 + 7 := by unfold lvOf; rw [hsL0]; decide
  have hK0 : (lvOf s.levels 0).2.2.1 = 7 := by unfold lvOf; rw [hsL0]; decide
  have hm0_ok : MidOKS s.profile.εIB_enn m0 ((lvOf s.levels 0).2.2.2.1 - 7) 1 (domE h1 hh1) (2 ^ 9 - 1 + 4) (wokE 9 4) :=
    midOKS_2L hPL hFT0 le_rfl hQT0 hLT0 12 7 26 9 4 h1 4 17 4 (A1 - 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh1
      (by norm_num) (by norm_num) (by norm_num) hCheck0 hAdmF0
      hN0 hD0 hK0 hGap1 hOod0 (by rw [hlv0]; exact hQ0) hLam0
  have hf1_ok : FinOKS s.profile.εIB_enn f1 ((lvOf s.levels 1).2.2.2.1 - 4) :=
    finOKS_2L hPL hFT1 hQT1 9 4 h1 kq1 q1 c1
      (by norm_num) (by norm_num) (by norm_num) hh1 hc1 hch1 ht1
      hCheck1 hAdmF1 hsN1 hsD1 hsK1 (by rw [hsA1]; exact hQ1)
  have hLad : LadOKS s.profile.εIB_enn lad ((s.lvAt 0).2.2.2.1 - 7) := by
    refine ⟨hm0_ok, ?_⟩
    change FinOKS s.profile.εIB_enn f1 (A1 - 4)
    rw [← hsA1]; exact hf1_ok
  have hOpen := openSpecLS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 7) hLad
    (dec2L 13 7) (fun _ ↦ True) (StackCommitIface.zeroClaim 13 7).1 (StackCommitIface.zeroClaim 13 7).2
    ⟨rfl, MA_zero _⟩ (fun _ _ _ _ _ ↦ trivial)
  have hH0 : s.htAt 0 = 26 := by unfold Schedule2L.htAt Schedule2L.lvAt; rw [hsL0]; decide
  rcases I with ⟨s32, a32, w64, f0, f1', rlog, j0, fb, lp, fp, ff⟩
  dsimp only [StackCommitIface.kappa0] at hI_f0 hI_k0 hI_val hI_tags hLP ⊢
  subst hI_f0
  have hOpenI : Nonempty (Spec (whirP2L lad (StackCommitIface.zeroClaim (rlog + f1') 7))
      (fun h ↦ (commits h).length = lad.i + 1 ∧
        Doomed (ballS lad (dec2L (rlog + f1') 7) ((s.lvAt 0).2.2.2.1 - 7))
          (fun _ ↦ True) h)
      (fun b _ ↦ b = false) s.profile.εIB_enn 0 0) := by
    rw [hI_k0]; exact hOpen
  refine ⟨{
    hI_valid := hI_val
    hMchg := hM, hWhir := hW, hTight := hT
    hTags := hI_tags
    lad := lad
    hLadOK := hLad
    hMchgEscL0 := hM0, hMchgEscL1 := hM1
    hOpenSpec := hOpenI
    hUncondSpec := fun w σ N ↦ ⟨ladSpecUS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 7) hLad w σ N⟩
    hMetaPath := fun tree d j ht hd hj dC sib b ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · omega
        · rw [hsH1]; exact hh1_26
      exact mchgMeta2L_qTag (mchgMeta2L_pathQuery (leafBytesFn := s.leafProfile.leafBytesAt) ht hH hd hj dC sib b)
    hMetaLeaf := fun tree p ht hp row hlen ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · omega
        · rw [hsH1]; exact hh1_26
      have htg : isMchgLeafLen (s.leafProfile.leafBytesAt tree + 5) := by
        rw [hLP]; rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · exact hI_tags.1
        · exact hI_tags.2
      exact mchgMeta2L_qTag (mchgMeta2L_leafQuery ht hH hp hlen htg)
  }⟩

/-- **Certified `M_32 = 20` `ht = [26, 26]` `q = [17, 14]` `Mask92` (`368 B` L0 + `240 B` L1)** at `logCap = 2^96`. -/
theorem cert_M20_2626_Mask92_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2626_Mask92_96 26 26) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask92 sched_M20_2626_Mask92_96 92 46 26 14 3 4 201758
    StackCommitIface.dummyM20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m19_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.1 whir_ok_M20.1 tight_controls_M20.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `M_32 = 20` `ht = [26, 26]` `q = [17, 14]` `Mask92` (`368 B` L0 + `240 B` L1)** at `logCap = 2^120`. -/
theorem cert_M20_2626_Mask92_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2626_Mask92_120 26 26) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask92 sched_M20_2626_Mask92_120 92 46 26 14 3 4 201758
    StackCommitIface.dummyM20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m19_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.2.1 whir_ok_M20.2.1 tight_controls_M20.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `M_32 = 20` `ht = [26, 26]` `q = [17, 14]` `Mask126` (`504 B` L0 + `240 B` L1)** at `logCap = 2^96`. -/
theorem cert_M20_2626_Mask126_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2626_Mask126_96 26 26) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask126 sched_M20_2626_Mask126_96 126 63 26 14 3 4 201758
    StackCommitIface.dummyM20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.2.2.1 whir_ok_M20.2.2.1 tight_controls_M20.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `M_32 = 20` `ht = [26, 26]` `q = [17, 14]` `Mask126` (`504 B` L0 + `240 B` L1)** at `logCap = 2^120`. -/
theorem cert_M20_2626_Mask126_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2626_Mask126_120 26 26) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask126 sched_M20_2626_Mask126_120 126 63 26 14 3 4 201758
    StackCommitIface.dummyM20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.2.2.2.1 whir_ok_M20.2.2.2.1 tight_controls_M20.2.2.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `M_32 = 20` `ht = [26, 25]` `q = [17, 15]` `Mask92` (`368 B` L0 + `240 B` L1)** at `logCap = 2^96`. -/
theorem cert_M20_2625_Mask92_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2625_Mask92_96 26 25) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask92 sched_M20_2625_Mask92_96 92 46 25 15 2 5 142516
    StackCommitIface.dummyM20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m19_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.2.2.2.2.2.2.1 whir_ok_M20.2.2.2.2.2.2.1 tight_controls_M20.2.2.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `M_32 = 20` `ht = [26, 25]` `q = [17, 15]` `Mask92` (`368 B` L0 + `240 B` L1)** at `logCap = 2^120`. -/
theorem cert_M20_2625_Mask92_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2625_Mask92_120 26 25) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask92 sched_M20_2625_Mask92_120 92 46 25 15 2 5 142516
    StackCommitIface.dummyM20_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m19_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.2.2.2.2.2.2.2.1 whir_ok_M20.2.2.2.2.2.2.2.1 tight_controls_M20.2.2.2.2.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `M_32 = 20` `ht = [26, 25]` `q = [17, 15]` `Mask126` (`504 B` L0 + `240 B` L1)** at `logCap = 2^96`. -/
theorem cert_M20_2625_Mask126_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2625_Mask126_96 26 25) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask126 sched_M20_2625_Mask126_96 126 63 25 15 2 5 142516
    StackCommitIface.dummyM20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.2.2.2.2.2.2.2.2.1 whir_ok_M20.2.2.2.2.2.2.2.2.1 tight_controls_M20.2.2.2.2.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `M_32 = 20` `ht = [26, 25]` `q = [17, 15]` `Mask126` (`504 B` L0 + `240 B` L1)** at `logCap = 2^120`. -/
theorem cert_M20_2625_Mask126_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2625_Mask126_120 26 25) :=
  mkCert_M20 StackCommitIface.dummyM20_Mask126 sched_M20_2625_Mask126_120 126 63 25 15 2 5 142516
    StackCommitIface.dummyM20_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_240 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20.2.2.2.2.2.2.2.2.2.1 whir_ok_M20.2.2.2.2.2.2.2.2.2.1 tight_controls_M20.2.2.2.2.2.2.2 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Generic `TwoLevelCert` constructor for any `1SP-M20-[7,5]` (`κ = [13, 8]`, `fold = [7, 5]`,
`residualLog = 8`) `StackCommitIface` (`Mask92` or `Mask126`, `ht ∈ {[26,24], [26,25], [25,24]}`, `2^96` or `2^120`). -/
theorem mkCert_M20_75 (I : StackCommitIface) (s : Schedule2L)
    (nLanes nWords h0 q0 kq0 c0 A0 h1 q1 kq1 c1 A1 : ℕ)
    (hI_val : I.validB = true) (hI_k0 : I.kappa0 = 13) (hI_f0 : I.l0Fold = 7)
    (hI_tags : isMchgLeafLen I.leafProfile.l0QueryTag ∧ isMchgLeafLen I.leafProfile.l1QueryTag)
    (hLP : s.leafProfile = I.leafProfile)
    (hh0 : h0 ≤ 64) (hh0_26 : h0 ≤ 26) (hc0 : 0 < c0) (hch0 : c0 * h0 ≤ 128) (ht0 : q0 ≤ (kq0 + 1) * c0)
    (hh1 : h1 ≤ 64) (hh1_26 : h1 ≤ 26) (hc1 : 0 < c1) (hch1 : c1 * h1 ≤ 128) (ht1 : q1 ≤ (kq1 + 1) * c1)
    (hsH0 : s.htAt 0 = h0) (hsA0 : (lvOf s.levels 0).2.2.2.1 = A0)
    (hsN0 : roundN (lvOf s.levels 0).1 (lvOf s.levels 0).2.1 = 2 ^ h0)
    (hsD0 : roundD (lvOf s.levels 0).1 (lvOf s.levels 0).2.2.1 = 2 ^ (12 + 1) - 1 + 7)
    (hsK0 : (lvOf s.levels 0).2.2.1 = 7)
    (hsH1 : s.htAt 1 = h1) (hsA1 : (lvOf s.levels 1).2.2.2.1 = A1)
    (hsN1 : roundN (lvOf s.levels 1).1 (lvOf s.levels 1).2.1 = 2 ^ h1)
    (hsD1 : roundD (lvOf s.levels 1).1 (lvOf s.levels 1).2.2.1 = 2 ^ 8 - 1 + 5)
    (hsK1 : (lvOf s.levels 1).2.2.1 = 5)
    (hM : s.mchgOK2L = true) (hW : s.whirOK2L = true) (hT : s.tightOK2L = true)
    (hPL : s.profile.ledgerOK = true)
    (hFT0 : s.foldT.getD 0 0 ≤ 2 ^ 64) (hFT1 : s.foldT.getD 1 0 ≤ 2 ^ 64)
    (hQT0 : s.queryT.getD 0 0 ≤ 2 ^ 64) (hQT1 : s.queryT.getD 1 0 ≤ 2 ^ 64)
    (hLT0 : s.lamT.getD 0 0 ≤ 2 ^ 64)
    (hCheck0 : levelCheckB s.levels 0 (s.foldNeed.getD 0 0) = true)
    (hCheck1 : levelCheckB s.levels 1 (s.foldNeed.getD 1 0) = true)
    (hAdmF0 : 2048 * s.foldNeed.getD 0 0 * s.foldT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hAdmF1 : 2048 * s.foldNeed.getD 1 0 * s.foldT.getD 1 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hGap1 : 2 ^ h1 * (2 ^ 8 - 1 + 5) < (A1 - 5) * (A1 - 5))
    (hOod0 : 2048 * (jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5) * (jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5) - 1) / 2) *
      (12 + 1) ^ 2 * (2 ^ 64) ≤ s.profile.epsIBNum * 2 ^ 192)
    (hQ0 : 2048 * s.queryT.getD 0 0 * ((A0 - 1) ^ q0 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ h0) ^ q0)
    (hQ1 : 2048 * s.queryT.getD 1 0 * ((A1 - 1) ^ q1 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ q1)
    (hLam0 : 2048 * ((q0 + 2) * jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5)) * s.lamT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hM0 : 2048 * s.queryT.getD 0 0 * ((s.aEff2L 0 - 1) ^ (s.queries.getD 0 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ h0) ^ (s.queries.getD 0 0))
    (hM1 : 2048 * s.queryT.getD 1 0 * ((s.aEff2L 1 - 1) ^ (s.queries.getD 1 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ (s.queries.getD 1 0)) :
    Nonempty (TwoLevelCert I s h0 h1) := by
  let m0 : MidLvS E2 WtE (2 ^ h0) 7 (2 ^ h1) 5 :=
    midE2L nLanes nWords (s.foldT.getD 0 0) (2 ^ 64) (s.queryT.getD 0 0) (s.lamT.getD 0 0) (s.foldNeed.getD 0 0) 64
      s.levels 12 7 h0 8 5 h1 kq0 q0 c0 (A1 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh0 hh1 hc0 hch0 ht0
  let f1 : FinLvS E2 WtE (2 ^ h1) 5 :=
    finE2L nLanes (s.foldT.getD 1 0) (s.queryT.getD 1 0) (s.foldNeed.getD 1 0)
      s.levels 8 5 h1 kq1 q1 c1
      (by norm_num) (by norm_num) (by norm_num) hh1 hc1 hch1 ht1
  let lad : LadS E2 WtE (2 ^ h0) 7 := .mid m0 (.fin f1)
  have hm0_ok : MidOKS s.profile.εIB_enn m0 ((lvOf s.levels 0).2.2.2.1 - 7) 1 (domE h1 hh1) (2 ^ 8 - 1 + 5) (wokE 8 5) :=
    midOKS_2L hPL hFT0 le_rfl hQT0 hLT0 12 7 h0 8 5 h1 kq0 q0 c0 (A1 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh0 hh1 hc0 hch0 ht0
      hCheck0 hAdmF0 hsN0 hsD0 hsK0 hGap1 hOod0 (by rw [hsA0]; exact hQ0) hLam0
  have hf1_ok : FinOKS s.profile.εIB_enn f1 ((lvOf s.levels 1).2.2.2.1 - 5) :=
    finOKS_2L hPL hFT1 hQT1 8 5 h1 kq1 q1 c1
      (by norm_num) (by norm_num) (by norm_num) hh1 hc1 hch1 ht1
      hCheck1 hAdmF1 hsN1 hsD1 hsK1 (by rw [hsA1]; exact hQ1)
  have hLad : LadOKS s.profile.εIB_enn lad ((s.lvAt 0).2.2.2.1 - 7) := by
    refine ⟨hm0_ok, ?_⟩
    change FinOKS s.profile.εIB_enn f1 (A1 - 5)
    rw [← hsA1]; exact hf1_ok
  have hOpen := openSpecLS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 7) hLad
    (dec2L 13 7) (fun _ ↦ True) (StackCommitIface.zeroClaim 13 7).1 (StackCommitIface.zeroClaim 13 7).2
    ⟨rfl, MA_zero _⟩ (fun _ _ _ _ _ ↦ trivial)
  rcases I with ⟨s32, a32, w64, f0, f1', rlog, j0, fb, lp, fp, ff⟩
  dsimp only [StackCommitIface.kappa0] at hI_f0 hI_k0 hI_val hI_tags hLP ⊢
  subst hI_f0
  have hOpenI : Nonempty (Spec (whirP2L lad (StackCommitIface.zeroClaim (rlog + f1') 7))
      (fun h ↦ (commits h).length = lad.i + 1 ∧
        Doomed (ballS lad (dec2L (rlog + f1') 7) ((s.lvAt 0).2.2.2.1 - 7))
          (fun _ ↦ True) h)
      (fun b _ ↦ b = false) s.profile.εIB_enn 0 0) := by
    rw [hI_k0]; exact hOpen
  refine ⟨{
    hI_valid := hI_val
    hMchg := hM, hWhir := hW, hTight := hT
    hTags := hI_tags
    lad := lad
    hLadOK := hLad
    hMchgEscL0 := hM0, hMchgEscL1 := hM1
    hOpenSpec := hOpenI
    hUncondSpec := fun w σ N ↦ ⟨ladSpecUS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 7) hLad w σ N⟩
    hMetaPath := fun tree d j ht hd hj dC sib b ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · rw [hsH0]; exact hh0_26
        · rw [hsH1]; exact hh1_26
      exact mchgMeta2L_qTag (mchgMeta2L_pathQuery (leafBytesFn := s.leafProfile.leafBytesAt) ht hH hd hj dC sib b)
    hMetaLeaf := fun tree p ht hp row hlen ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · rw [hsH0]; exact hh0_26
        · rw [hsH1]; exact hh1_26
      have htg : isMchgLeafLen (s.leafProfile.leafBytesAt tree + 5) := by
        rw [hLP]; rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · exact hI_tags.1
        · exact hI_tags.2
      exact mchgMeta2L_qTag (mchgMeta2L_leafQuery ht hH hp hlen htg)
  }⟩

/-- **Certified `1SP-M20-[7,5]` `ht = [26, 24]` `Mask92` (`352.3M` perms, `PT-15` KING)** at `2^96`. -/
theorem cert_M20_75_2624_Mask92_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2624_Mask92_96 26 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2624_Mask92_96
    92 46 26 17 4 4 749882 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.1 whir_ok_M20_75.1 tight_controls_M20_75.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `1SP-M20-[7,5]` `ht = [26, 24]` `Mask92` (`352.3M` perms, `PT-15` KING)** at `2^120`. -/
theorem cert_M20_75_2624_Mask92_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2624_Mask92_120 26 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2624_Mask92_120
    92 46 26 17 4 4 749882 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.1 whir_ok_M20_75.2.1 tight_controls_M20_75.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `1SP-M20-[7,5]` `ht = [26, 24]` `Mask126` (`419.4M` perms, `41,726 B` / `44,617 B`)** at `2^96`. -/
theorem cert_M20_75_2624_Mask126_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2624_Mask126_96 26 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2624_Mask126_96
    126 63 26 17 4 4 749882 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.1 whir_ok_M20_75.2.2.1 tight_controls_M20_75.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `1SP-M20-[7,5]` `ht = [26, 24]` `Mask126` (`419.4M` perms, `41,726 B` / `44,617 B`)** at `2^120`. -/
theorem cert_M20_75_2624_Mask126_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2624_Mask126_120 26 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2624_Mask126_120
    126 63 26 17 4 4 749882 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.1 whir_ok_M20_75.2.2.2.1 tight_controls_M20_75.2.2.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `1SP-M20-[7,5]` `ht = [26, 25]` `Mask92` (`436.2M` perms)** at `2^96`. -/
theorem cert_M20_75_2625_Mask92_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2625_Mask92_96 26 25) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2625_Mask92_96
    92 46 26 17 4 4 749882 25 13 2 5 98356
    StackCommitIface.dummyM20_75_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.1 whir_ok_M20_75.2.2.2.2.1 tight_controls_M20_75.2.2.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `1SP-M20-[7,5]` `ht = [26, 25]` `Mask92` (`436.2M` perms)** at `2^120`. -/
theorem cert_M20_75_2625_Mask92_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2625_Mask92_120 26 25) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2625_Mask92_120
    92 46 26 17 4 4 749882 25 13 2 5 98356
    StackCommitIface.dummyM20_75_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.2.1 whir_ok_M20_75.2.2.2.2.2.1 tight_controls_M20_75.2.2.2.2.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `1SP-M20-[7,5]` `ht = [25, 24]` `Mask126` (`251.7M` perms ultra-safe fallback)** at `2^96`. -/
theorem cert_M20_75_2524_Mask126_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_96 25 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_96
    126 63 25 19 3 5 530075 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.2.2.1 whir_ok_M20_75.2.2.2.2.2.2.1 tight_controls_M20_75.2.2.2.2.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified `1SP-M20-[7,5]` `ht = [25, 24]` `Mask126` (`251.7M` perms ultra-safe fallback)** at `2^120`. -/
theorem cert_M20_75_2524_Mask126_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_120 25 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_120
    126 63 25 19 3 5 530075 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75.2.2.2.2.2.2.2 whir_ok_M20_75.2.2.2.2.2.2.2 tight_controls_M20_75.2.2.2.2.2.2.2 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified D154 Dual Size+Score King `1SP-M20-[7,5]` `ht = [25, 24]` `Mask92` `q = [18, 14]`** at `2^96` & `2^120`. -/
theorem cert_M20_75_2524_Mask92_q1814_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2524_Mask92_q1814_96 25 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2524_Mask92_q1814_96
    92 46 25 18 3 5 530075 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75_q1814.1 whir_ok_M20_75_q1814.1 tight_controls_M20_75_q1814.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem cert_M20_75_2524_Mask92_q1814_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2524_Mask92_q1814_120 25 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2524_Mask92_q1814_120
    92 46 25 18 3 5 530075 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask92_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_368_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75_q1814.2.1 whir_ok_M20_75_q1814.2.1 tight_controls_M20_75_q1814.2.1 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified D154 `1SP-M20-[7,5]` `ht = [25, 24]` `Mask126` `q = [18, 14]`** at `2^96` & `2^120`. -/
theorem cert_M20_75_2524_Mask126_q1814_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_q1814_96 25 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_q1814_96
    126 63 25 18 3 5 530075 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75_q1814.2.2.1 whir_ok_M20_75_q1814.2.2.1 tight_controls_M20_75_q1814.2.2.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem cert_M20_75_2524_Mask126_q1814_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_q1814_120 25 24) :=
  mkCert_M20_75 StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_q1814_120
    126 63 25 18 3 5 530075 24 14 2 5 69527
    StackCommitIface.dummyM20_75_Mask126_valid rfl rfl LeafWidthProfile.isMchgLeaf_m20_504_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M20_75_q1814.2.2.2 whir_ok_M20_75_q1814.2.2.2 tight_controls_M20_75_q1814.2.2.2 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Generic `TwoLevelCert` constructor for any `1SP-M21-[8,5]` (`κ = [13, 8]`, `fold = [8, 5]`,
`residualLog = 8`) `StackCommitIface` (`ht = [25, 24]` or `[26, 24]`/`[26, 25]`, `2^96` or `2^120`). -/
theorem mkCert_M21_85 (I : StackCommitIface) (s : Schedule2L)
    (nLanes nWords h0 q0 kq0 c0 A0 h1 q1 kq1 c1 A1 : ℕ)
    (hI_val : I.validB = true) (hI_k0 : I.kappa0 = 13) (hI_f0 : I.l0Fold = 8)
    (hI_tags : isMchgLeafLen I.leafProfile.l0QueryTag ∧ isMchgLeafLen I.leafProfile.l1QueryTag)
    (hLP : s.leafProfile = I.leafProfile)
    (hh0 : h0 ≤ 64) (hh0_26 : h0 ≤ 26) (hc0 : 0 < c0) (hch0 : c0 * h0 ≤ 128) (ht0 : q0 ≤ (kq0 + 1) * c0)
    (hh1 : h1 ≤ 64) (hh1_26 : h1 ≤ 26) (hc1 : 0 < c1) (hch1 : c1 * h1 ≤ 128) (ht1 : q1 ≤ (kq1 + 1) * c1)
    (hsH0 : s.htAt 0 = h0) (hsA0 : (lvOf s.levels 0).2.2.2.1 = A0)
    (hsN0 : roundN (lvOf s.levels 0).1 (lvOf s.levels 0).2.1 = 2 ^ h0)
    (hsD0 : roundD (lvOf s.levels 0).1 (lvOf s.levels 0).2.2.1 = 2 ^ (12 + 1) - 1 + 8)
    (hsK0 : (lvOf s.levels 0).2.2.1 = 8)
    (hsH1 : s.htAt 1 = h1) (hsA1 : (lvOf s.levels 1).2.2.2.1 = A1)
    (hsN1 : roundN (lvOf s.levels 1).1 (lvOf s.levels 1).2.1 = 2 ^ h1)
    (hsD1 : roundD (lvOf s.levels 1).1 (lvOf s.levels 1).2.2.1 = 2 ^ 8 - 1 + 5)
    (hsK1 : (lvOf s.levels 1).2.2.1 = 5)
    (hM : s.mchgOK2L = true) (hW : s.whirOK2L = true) (hT : s.tightOK2L = true)
    (hPL : s.profile.ledgerOK = true)
    (hFT0 : s.foldT.getD 0 0 ≤ 2 ^ 64) (hFT1 : s.foldT.getD 1 0 ≤ 2 ^ 64)
    (hQT0 : s.queryT.getD 0 0 ≤ 2 ^ 64) (hQT1 : s.queryT.getD 1 0 ≤ 2 ^ 64)
    (hLT0 : s.lamT.getD 0 0 ≤ 2 ^ 64)
    (hCheck0 : levelCheckB s.levels 0 (s.foldNeed.getD 0 0) = true)
    (hCheck1 : levelCheckB s.levels 1 (s.foldNeed.getD 1 0) = true)
    (hAdmF0 : 2048 * s.foldNeed.getD 0 0 * s.foldT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hAdmF1 : 2048 * s.foldNeed.getD 1 0 * s.foldT.getD 1 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hGap1 : 2 ^ h1 * (2 ^ 8 - 1 + 5) < (A1 - 5) * (A1 - 5))
    (hOod0 : 2048 * (jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5) * (jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5) - 1) / 2) *
      (12 + 1) ^ 2 * (2 ^ 64) ≤ s.profile.epsIBNum * 2 ^ 192)
    (hQ0 : 2048 * s.queryT.getD 0 0 * ((A0 - 1) ^ q0 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ h0) ^ q0)
    (hQ1 : 2048 * s.queryT.getD 1 0 * ((A1 - 1) ^ q1 * 2 ^ 128) ≤ s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ q1)
    (hLam0 : 2048 * ((q0 + 2) * jl (2 ^ h1) (A1 - 5) (2 ^ 8 - 1 + 5)) * s.lamT.getD 0 0 ≤ s.profile.epsIBNum * 2 ^ 64)
    (hM0 : 2048 * s.queryT.getD 0 0 * ((s.aEff2L 0 - 1) ^ (s.queries.getD 0 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ h0) ^ (s.queries.getD 0 0))
    (hM1 : 2048 * s.queryT.getD 1 0 * ((s.aEff2L 1 - 1) ^ (s.queries.getD 1 0) * 2 ^ 128) ≤
      s.profile.epsIBNum * 2 ^ 64 * (2 ^ h1) ^ (s.queries.getD 1 0)) :
    Nonempty (TwoLevelCert I s h0 h1) := by
  let m0 : MidLvS E2 WtE (2 ^ h0) 8 (2 ^ h1) 5 :=
    midE2L nLanes nWords (s.foldT.getD 0 0) (2 ^ 64) (s.queryT.getD 0 0) (s.lamT.getD 0 0) (s.foldNeed.getD 0 0) 64
      s.levels 12 8 h0 8 5 h1 kq0 q0 c0 (A1 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh0 hh1 hc0 hch0 ht0
  let f1 : FinLvS E2 WtE (2 ^ h1) 5 :=
    finE2L nLanes (s.foldT.getD 1 0) (s.queryT.getD 1 0) (s.foldNeed.getD 1 0)
      s.levels 8 5 h1 kq1 q1 c1
      (by norm_num) (by norm_num) (by norm_num) hh1 hc1 hch1 ht1
  let lad : LadS E2 WtE (2 ^ h0) 8 := .mid m0 (.fin f1)
  have hm0_ok : MidOKS s.profile.εIB_enn m0 ((lvOf s.levels 0).2.2.2.1 - 8) 1 (domE h1 hh1) (2 ^ 8 - 1 + 5) (wokE 8 5) :=
    midOKS_2L hPL hFT0 le_rfl hQT0 hLT0 12 8 h0 8 5 h1 kq0 q0 c0 (A1 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh0 hh1 hc0 hch0 ht0
      hCheck0 hAdmF0 hsN0 hsD0 hsK0 hGap1 hOod0 (by rw [hsA0]; exact hQ0) hLam0
  have hf1_ok : FinOKS s.profile.εIB_enn f1 ((lvOf s.levels 1).2.2.2.1 - 5) :=
    finOKS_2L hPL hFT1 hQT1 8 5 h1 kq1 q1 c1
      (by norm_num) (by norm_num) (by norm_num) hh1 hc1 hch1 ht1
      hCheck1 hAdmF1 hsN1 hsD1 hsK1 (by rw [hsA1]; exact hQ1)
  have hLad : LadOKS s.profile.εIB_enn lad ((s.lvAt 0).2.2.2.1 - 8) := by
    refine ⟨hm0_ok, ?_⟩
    change FinOKS s.profile.εIB_enn f1 (A1 - 5)
    rw [← hsA1]; exact hf1_ok
  have hOpen := openSpecLS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 8) hLad
    (dec2L 13 8) (fun _ ↦ True) (StackCommitIface.zeroClaim 13 8).1 (StackCommitIface.zeroClaim 13 8).2
    ⟨rfl, MA_zero _⟩ (fun _ _ _ _ _ ↦ trivial)
  rcases I with ⟨s32, a32, w64, f0, f1', rlog, j0, fb, lp, fp, ff⟩
  dsimp only [StackCommitIface.kappa0] at hI_f0 hI_k0 hI_val hI_tags hLP ⊢
  subst hI_f0
  have hOpenI : Nonempty (Spec (whirP2L lad (StackCommitIface.zeroClaim (rlog + f1') 8))
      (fun h ↦ (commits h).length = lad.i + 1 ∧
        Doomed (ballS lad (dec2L (rlog + f1') 8) ((s.lvAt 0).2.2.2.1 - 8))
          (fun _ ↦ True) h)
      (fun b _ ↦ b = false) s.profile.εIB_enn 0 0) := by
    rw [hI_k0]; exact hOpen
  refine ⟨{
    hI_valid := hI_val
    hMchg := hM, hWhir := hW, hTight := hT
    hTags := hI_tags
    lad := lad
    hLadOK := hLad
    hMchgEscL0 := hM0, hMchgEscL1 := hM1
    hOpenSpec := hOpenI
    hUncondSpec := fun w σ N ↦ ⟨ladSpecUS (I := chalE2T) lad ((s.lvAt 0).2.2.2.1 - 8) hLad w σ N⟩
    hMetaPath := fun tree d j ht hd hj dC sib b ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · rw [hsH0]; exact hh0_26
        · rw [hsH1]; exact hh1_26
      exact mchgMeta2L_qTag (mchgMeta2L_pathQuery (leafBytesFn := s.leafProfile.leafBytesAt) ht hH hd hj dC sib b)
    hMetaLeaf := fun tree p ht hp row hlen ↦ by
      have hH : s.htAt tree ≤ 26 := by
        rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · rw [hsH0]; exact hh0_26
        · rw [hsH1]; exact hh1_26
      have htg : isMchgLeafLen (s.leafProfile.leafBytesAt tree + 5) := by
        rw [hLP]; rcases (show tree = 0 ∨ tree = 1 by omega) with rfl | rfl
        · exact hI_tags.1
        · exact hI_tags.2
      exact mchgMeta2L_qTag (mchgMeta2L_leafQuery ht hH hp hlen htg)
  }⟩

/-- **Certified Milestone B3-3 `1SP-M21-[8,5]-Mask160` `ht = [25, 24]` `q = [18, 14]` (`285.2M` perms)** at `2^96`. -/
theorem cert_M21_85_2524_Mask160_96 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_85_2524_Mask160_96 25 24) :=
  mkCert_M21_85 StackCommitIface.dummyM21 sched_M21_85_2524_Mask160_96
    160 80 25 18 3 5 530105 24 14 2 5 69527
    StackCommitIface.dummyM21_valid rfl rfl LeafWidthProfile.isMchgLeaf_m21_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M21_85_2524.1 whir_ok_M21_85_2524.1 tight_controls_M21_85_2524.1 LogCapProfile.p96_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Certified Milestone B3-3 `1SP-M21-[8,5]-Mask160` `ht = [25, 24]` `q = [18, 14]` (`285.2M` perms)** at `2^120`. -/
theorem cert_M21_85_2524_Mask160_120 :
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_85_2524_Mask160_120 25 24) :=
  mkCert_M21_85 StackCommitIface.dummyM21 sched_M21_85_2524_Mask160_120
    160 80 25 18 3 5 530105 24 14 2 5 69527
    StackCommitIface.dummyM21_valid rfl rfl LeafWidthProfile.isMchgLeaf_m21_496 rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    mchg_ok_M21_85_2524.2 whir_ok_M21_85_2524.2 tight_controls_M21_85_2524.2 LogCapProfile.p120_ledger_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Unified export exercising `L1Recover` (`fold4` `240 -> 256 B`, `fold5` `496 -> 512 B`)
and weave-free `Driver2LFast` query budgeting alongside all 22 certified 2-level WHIR + MCHG instances
(`M19`, `M20-[7,5]` `PT-15`-safe Pareto dominators, legacy `M20-[7,4]`, and `M21`, both `2^96` & `2^120`). -/
theorem backend2L_all_verified :
    (∀ (c0 c1 c2 c3 target : UInt64 × UInt64) (lane : Nat → UInt64 × UInt64),
      let base := L1Recover.fold4 c0 c1 c2 c3 (fun i => if i = 15 then (0, 0) else lane i)
      L1Recover.fold4 c0 c1 c2 c3 (fun i => if i = 15 then (target.1 ^^^ base.1, target.2 ^^^ base.2) else lane i) = target) ∧
    (∀ (c0 c1 c2 c3 c4 target : UInt64 × UInt64) (lane : Nat → UInt64 × UInt64),
      let base := L1Recover.fold5 c0 c1 c2 c3 c4 (fun i => if i = 31 then (0, 0) else lane i)
      L1Recover.fold5 c0 c1 c2 c3 c4 (fun i => if i = 31 then (target.1 ^^^ base.1, target.2 ^^^ base.2) else lane i) = target) ∧
    (∀ lay front levs sched H s k B,
      (∀ s', ((k s').queries H).length ≤ B) →
      (((prims2LFast lay front levs).walk levs sched s k).queries H).length ≤ qSchedC levs sched + B) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM19 sched_M19_2625_96 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM19 sched_M19_2625_120 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2624_Mask92_96 26 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2624_Mask92_120 26 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2624_Mask126_96 26 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2624_Mask126_120 26 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2625_Mask92_96 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask92 sched_M20_75_2625_Mask92_120 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_96 25 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_75_Mask126 sched_M20_75_2524_Mask126_120 25 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2626_Mask92_96 26 26) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2626_Mask92_120 26 26) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2626_Mask126_96 26 26) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2626_Mask126_120 26 26) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2625_Mask92_96 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask92 sched_M20_2625_Mask92_120 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2625_Mask126_96 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM20_Mask126 sched_M20_2625_Mask126_120 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2625_96 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2625_120 26 25) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2624_96 26 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_2624_120 26 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_85_2524_Mask160_96 25 24) ∧
    Nonempty (TwoLevelCert StackCommitIface.dummyM21 sched_M21_85_2524_Mask160_120 25 24) :=
  ⟨L1Recover.fold4_recover_last, L1Recover.fold5_recover_last, walk_queries_2LFast_le,
   cert_M19_2625_96, cert_M19_2625_120,
   cert_M20_75_2624_Mask92_96, cert_M20_75_2624_Mask92_120,
   cert_M20_75_2624_Mask126_96, cert_M20_75_2624_Mask126_120,
   cert_M20_75_2625_Mask92_96, cert_M20_75_2625_Mask92_120,
   cert_M20_75_2524_Mask126_96, cert_M20_75_2524_Mask126_120,
   cert_M20_2626_Mask92_96, cert_M20_2626_Mask92_120,
   cert_M20_2626_Mask126_96, cert_M20_2626_Mask126_120,
   cert_M20_2625_Mask92_96, cert_M20_2625_Mask92_120,
   cert_M20_2625_Mask126_96, cert_M20_2625_Mask126_120,
   cert_M21_2625_96, cert_M21_2625_120,
   cert_M21_2624_96, cert_M21_2624_120,
   cert_M21_85_2524_Mask160_96, cert_M21_85_2524_Mask160_120⟩

end Lvm6.TwoLevel
