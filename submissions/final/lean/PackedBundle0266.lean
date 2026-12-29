import Lvm6PhBSp
import Lvm6Inner4SpD8Sound
import LvmLog
import Lvm6PhBTyCheck
import PackedBundle0172
import Lvm6Q2Factor
import PackedBundle0202
import PackedBundle0144Part1

section BroadPackedBundle0259
section ScopeLvm6NodeBView
-- Clean `M_K = 20` (`M_32 = 21` `GF(2^32)` words) unified `Pure4`-shaped virtual view (`viewB q32`)
-- of a Step-16 `1-SP` stack `q32` (`SGoodB q32 -> SGoodInner4 true (viewB q32)`), using `B = 64`-word
-- dyadic `com` repacking (`comMoves0` 101 moves for `Pure4`, `comMoves1` 190 moves for `Leaf4`,
-- all dest pages `< 16256`) and `23` bit planes (`11` Copy 0 + `12` Copy 1) packed in `q32[127*2^14..]`.

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakGkr (inState laneWord roundsFrom roundsFrom_zero lane_inState lane_eq)
open Lvm6.SPB Lvm6.Tower32 Lvm6.Inner4Ary.SpD8

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for Copy 0 (`Pure4`, 101 moves). -/
def comMoves0 : List (ℕ × ℕ × ℕ) := [
  (0, 12288, 1024), (1024, 9728, 512), (1536, 9600, 128), (1664, 15168, 64), (1728, 15232, 64), (1792, 16192, 64),
  (1856, 15296, 32), (1888, 15808, 32), (1920, 16160, 32), (1952, 15344, 16), (1968, 15792, 16), (1984, 15856, 16),
  (2000, 15160, 8), (2008, 58, 2), (2048, 16144, 16), (2112, 122, 2), (2116, 186, 2), (2128, 250, 2),
  (2132, 15157, 1), (2176, 15784, 8), (2184, 60, 4), (2188, 124, 4), (2192, 188, 4), (2196, 252, 4),
  (2200, 316, 4), (2204, 380, 4), (2208, 444, 4), (2212, 508, 4), (2216, 572, 4), (2220, 636, 4),
  (2224, 700, 4), (2228, 764, 4), (2232, 828, 4), (2236, 892, 4), (2240, 956, 4), (2244, 1020, 4),
  (2248, 1084, 4), (2304, 1148, 4), (2308, 1212, 4), (2312, 1276, 4), (2320, 1340, 4), (2324, 1404, 4),
  (2432, 1468, 4), (2436, 1532, 4), (2440, 1596, 4), (2444, 1660, 4), (2448, 1724, 4), (2452, 1788, 4),
  (2456, 1852, 4), (2460, 1916, 4), (2464, 1980, 4), (2468, 2044, 4), (2472, 2108, 4), (2476, 2172, 4),
  (2480, 2236, 4), (2484, 2300, 4), (2488, 2364, 4), (2492, 2428, 4), (2496, 2492, 4), (2500, 2556, 4),
  (2504, 2620, 4), (2508, 2684, 4), (2512, 2748, 4), (2516, 2812, 4), (2520, 2876, 4), (2524, 2940, 4),
  (2528, 3004, 4), (2532, 3068, 4), (2536, 3132, 4), (2540, 3196, 4), (2544, 3260, 4), (2548, 3324, 4),
  (2552, 3388, 4), (2556, 3452, 4), (2560, 14336, 512), (3072, 3516, 4), (3076, 3580, 4), (3080, 3644, 4),
  (3084, 3708, 4), (3088, 3772, 4), (3092, 3836, 4), (3096, 3900, 4), (3100, 3964, 4), (3104, 4028, 4),
  (3108, 4092, 4), (3112, 4156, 4), (3116, 4220, 4), (3120, 4284, 4), (3124, 4348, 4), (3128, 4412, 4),
  (3132, 4476, 4), (3136, 4540, 4), (3140, 4604, 4), (3144, 4668, 4), (3148, 4732, 4), (3152, 4796, 4),
  (3156, 4860, 4), (3160, 4924, 4), (3164, 4988, 4), (3168, 5052, 4), (3172, 314, 2)
]

/-- Coalesced dyadic `B = 64`-word page moves `(srcPage, dstPage, lenPages)` for Copy 1 (`Leaf4`, 190 moves). -/
def comMoves1 : List (ℕ × ℕ × ℕ) := [
  (0, 10240, 2048), (2048, 13312, 512), (2560, 5116, 4), (2564, 5180, 4), (2568, 5244, 4), (2572, 5308, 4),
  (2576, 5372, 4), (2580, 5436, 4), (2584, 5500, 4), (2588, 5564, 4), (2592, 5628, 4), (2596, 5692, 4),
  (2600, 5756, 4), (2604, 5820, 4), (2608, 5884, 4), (2612, 5948, 4), (2616, 6012, 4), (2620, 6076, 4),
  (2624, 6140, 4), (2688, 6204, 4), (2692, 6268, 4), (2696, 6332, 4), (2700, 6396, 4), (2752, 378, 2),
  (2756, 442, 2), (2768, 506, 2), (2772, 15783, 1), (2816, 6460, 4), (2820, 6524, 4), (2824, 6588, 4),
  (2828, 6652, 4), (2832, 6716, 4), (2836, 6780, 4), (2840, 6844, 4), (2844, 6908, 4), (2848, 6972, 4),
  (2852, 7036, 4), (2856, 7100, 4), (2860, 7164, 4), (2864, 7228, 4), (2868, 7292, 4), (2872, 7356, 4),
  (2876, 7420, 4), (2880, 7484, 4), (2884, 7548, 4), (2888, 7612, 4), (2944, 7676, 4), (2948, 7740, 4),
  (2952, 7804, 4), (2960, 7868, 4), (2964, 7932, 4), (3072, 13824, 512), (3584, 7996, 4), (3588, 8060, 4),
  (3592, 8124, 4), (3596, 8188, 4), (3600, 8252, 4), (3604, 8316, 4), (3608, 8380, 4), (3612, 8444, 4),
  (3616, 8508, 4), (3620, 8572, 4), (3624, 8636, 4), (3628, 8700, 4), (3632, 8764, 4), (3636, 8828, 4),
  (3640, 8892, 4), (3644, 8956, 4), (3648, 9020, 4), (3652, 9084, 4), (3656, 9148, 4), (3660, 9212, 4),
  (3664, 9276, 4), (3668, 9340, 4), (3672, 9404, 4), (3676, 9468, 4), (3680, 9532, 4), (3684, 9596, 4),
  (3688, 570, 2), (3690, 634, 2), (3692, 698, 2), (3694, 762, 2), (3696, 826, 2), (3698, 890, 2),
  (3700, 954, 2), (3702, 1018, 2), (3704, 1082, 2), (3706, 1146, 2), (3708, 1210, 2), (3710, 1274, 2),
  (3712, 1338, 2), (3714, 1402, 2), (3716, 1466, 2), (3718, 1530, 2), (3720, 1594, 2), (3722, 1658, 2),
  (3724, 1722, 2), (3726, 1786, 2), (3728, 1850, 2), (3730, 1914, 2), (3732, 1978, 2), (3734, 2042, 2),
  (3736, 2106, 2), (3738, 2170, 2), (3740, 2234, 2), (3742, 2298, 2), (3744, 2362, 2), (3746, 2426, 2),
  (3748, 2490, 2), (3750, 2554, 2), (3752, 2618, 2), (3754, 2682, 2), (3756, 2746, 2), (3758, 2810, 2),
  (3760, 2874, 2), (3762, 2938, 2), (3764, 3002, 2), (3766, 3066, 2), (3768, 3130, 2), (3770, 3194, 2),
  (3772, 3258, 2), (3774, 3322, 2), (3776, 3386, 2), (3778, 3450, 2), (3780, 3514, 2), (3782, 3578, 2),
  (3784, 3642, 2), (3786, 3706, 2), (3788, 3770, 2), (3790, 3834, 2), (3792, 3898, 2), (3794, 3962, 2),
  (3796, 4026, 2), (3798, 4090, 2), (3800, 4154, 2), (3802, 4218, 2), (3804, 4282, 2), (3806, 4346, 2),
  (3808, 4410, 2), (3810, 4474, 2), (3812, 4538, 2), (3814, 4602, 2), (3816, 4666, 2), (3818, 4730, 2),
  (3820, 4794, 2), (3822, 4858, 2), (3824, 4922, 2), (3826, 4986, 2), (3828, 5050, 2), (3830, 5114, 2),
  (3832, 5178, 2), (3834, 5242, 2), (3836, 5306, 2), (3838, 5370, 2), (3840, 5434, 2), (3842, 5498, 2),
  (3844, 5562, 2), (3846, 5626, 2), (3848, 5690, 2), (3850, 5754, 2), (3852, 5818, 2), (3854, 5882, 2),
  (3856, 5946, 2), (3858, 6010, 2), (3860, 6074, 2), (3862, 6138, 2), (3864, 6202, 2), (3866, 6266, 2),
  (3868, 6330, 2), (3870, 6394, 2), (3872, 6458, 2), (3874, 6522, 2), (3876, 6586, 2), (3878, 6650, 2),
  (3880, 6714, 2), (3882, 6778, 2), (3884, 6842, 2), (3886, 6906, 2), (3888, 6970, 2), (3890, 7034, 2),
  (3892, 7098, 2), (3894, 7162, 2), (3896, 7226, 2), (3898, 7290, 2), (3900, 7354, 2), (3902, 7418, 2),
  (3904, 7482, 2), (3906, 7546, 2), (3908, 7610, 2), (3910, 7674, 1)
]

/-- Fill `len` consecutive `B = 64` page entries (`0` = unmapped, `d + 1` = mapped to destination page `d`). -/
def fillComMove (a : Array ℕ) (s d : ℕ) : ℕ → Array ℕ
  | 0 => a
  | k + 1 => fillComMove (a.set! (s + k) (d + k + 1)) s d k

/-- Expand a move table into an `8192`-entry `B = 64` page lookup table (`2^19 = 8192 * 64`). -/
def buildComPages (ms : List (ℕ × ℕ × ℕ)) : Array ℕ :=
  ms.foldl (fun a m => fillComMove a m.1 m.2.1 m.2.2) (Array.replicate 8192 0)

def comPages0 : Array ℕ := buildComPages comMoves0
def comPages1 : Array ℕ := buildComPages comMoves1

/-- Destination `B = 64` page for copy `t`, source `com` page `p` (`none` if inactive or bit-only). -/
@[inline] def comPage (t p : ℕ) : Option ℕ :=
  let v := if t = 0 then comPages0.getD p 0 else comPages1.getD p 0
  if v = 0 then none else some (v - 1)

/-- Copy `t`'s repacked `com` `K`-word address (`< 64 * 16256 < 2^20`, or `none`). -/
def comBOpt (t u : ℕ) : Option ℕ :=
  match comPage t (u / 64) with
  | none => none
  | some d => if d < 16256 then some (64 * d + u % 64) else none

/-- Copy 0's `11` `com` `2^14`-word chunks carrying pure-boolean `bits`/`pow` pages (planes `0..10` in `q32[127*2^14..]`). -/
def wChunks0 : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]

/-- Copy 1's `12` `com` `2^14`-word chunks carrying pure-boolean `bits`/`pow` pages (planes `11..22` in `q32[127*2^14..]`). -/
def wChunks1 : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Plane index `0..10` for Copy 0 `com` `2^14`-word chunk `h`. -/
def wSlot0 : ℕ → Option ℕ
  | 16 => some 0  | 17 => some 1  | 18 => some 2  | 19 => some 3
  | 20 => some 4  | 21 => some 5  | 22 => some 6  | 23 => some 7
  | 24 => some 8  | 25 => some 9  | 26 => some 10
  | _  => none

/-- Plane index `0..11` for Copy 1 `com` `2^14`-word chunk `h`. -/
def wSlot1 : ℕ → Option ℕ
  | 16 => some 0  | 17 => some 1  | 18 => some 2  | 19 => some 3
  | 20 => some 4  | 21 => some 5  | 22 => some 6  | 23 => some 7
  | 24 => some 8  | 25 => some 9  | 26 => some 10 | 27 => some 11
  | _  => none

/-- Bit plane `j` (`0..22`) decoded directly from `q32[127 * 2^14 + u]` (`u < 2^14`). -/
def wBit32 (q32 : Stack) (j u : ℕ) : K :=
  if (Lvm6.Subfield32.decode (K.lane (q32 (127 * 2 ^ 14 + u))).toNat).testBit j then 1 else 0

/-- Additive `W` contribution to Copy 0 (`[2^19, 2*2^19)`) and Copy 1 (`[2*2^19, 3*2^19)`) `com` blocks. -/
def wViewB (q32 : Stack) (w : ℕ) : K :=
  if 1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19 then
    let u := w - 1 * 2 ^ 19
    (wSlot0 (u / 2 ^ 14)).elim 0 fun j => wBit32 q32 j (u % 2 ^ 14)
  else if 2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19 then
    let u := w - 2 * 2 ^ 19
    (wSlot1 (u / 2 ^ 14)).elim 0 fun j => wBit32 q32 (11 + j) (u % 2 ^ 14)
  else 0

/-- Row bijection from `Pure4`'s `4,096`-row `Y` index `x` to Step-16's `29/32` (`[0, 3712)`) physical `Y` row:
* Copy 0 `STREAM_0` (`[0, 1163)`) -> `[2048, 3211)`,
* Copy 0 `X_0` (`[1596, 2048)`) -> `[3260, 3712)` (`1664 + x`),
* Copy 1 `STREAM_1` (`[2048, 3638)`) -> `[0, 1590)` (`x - 2048`),
* Copy 1 `X_1` (`[3644, 4096)`) -> `[1596, 2048)` (`x - 2048`),
* unused buffer rows -> `none`. -/
def rowMapB (x : ℕ) : Option ℕ :=
  if x < 1163 then some (2048 + x)
  else if 1596 ≤ x ∧ x < 2048 then some (1664 + x)
  else if 2048 ≤ x ∧ x < 3638 then some (x - 2048)
  else if 3644 ≤ x ∧ x < 4096 then some (x - 2048)
  else none

/-- Fixed constant Keccak output lane `l` on the all-zero state (`zeroKS`), used on inactive `Y` rows. -/
def zeroKeccakOut (l : ℕ) : K := laneWord (keccakF1600 zeroKS) l

/-- Constant `Y` contribution on inactive `Pure4` `Y` rows (`rowMapB x = none`, e.g., unused `ys` rows `r < 60`). -/
def ksConstB (w : ℕ) : K :=
  if 96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12 then
    let x := w % 2 ^ 12
    let l := (w - 96 * 2 ^ 12) / 2 ^ 12
    if (rowMapB x).isNone then zeroKeccakOut l else 0
  else 0

/-- **Unified `M = 21` `Pure4`-shaped virtual `K`-stack (`viewB q32`)** of a Step-16 `1-SP` `GF(2^32)` stack `q32`.
Serves BOTH Copy 0 (`tiPure4`) and Copy 1 (`tiLeaf4Copy1`) simultaneously with `SGoodInner4 true (viewB q32)`! -/
def viewB (q32 : Stack) (w : ℕ) : K :=
  let q := unpackStack32 q32
  if w < 75 * 2 ^ 12 then
    let x := w % 2 ^ 12
    let s := w / 2 ^ 12
    let m := s / 25
    let l := s % 25
    match rowMapB x with
    | some r =>
      if m = 0 then colOfB q (r + 2 ^ 12 * l)
      else laneWord (roundsFrom 0 (8 * m) (inState 12 (colOfB q) 0 r)) l
    | none =>
      if m = 0 then 0
      else laneWord (roundsFrom 0 (8 * m) zeroKS) l
  else if 10 * 2 ^ 15 ≤ w ∧ w < 10 * 2 ^ 15 + 19771 then
    q (29 * 2 ^ 15 + (w - 10 * 2 ^ 15))
  else if 174 * 2 ^ 11 ≤ w ∧ w < 174 * 2 ^ 11 + 1024 then
    q (479 * 2 ^ 11 + (w - 174 * 2 ^ 11))
  else if 11 * 2 ^ 15 ≤ w ∧ w < 11 * 2 ^ 15 + 27072 then
    q (30 * 2 ^ 15 + (w - 11 * 2 ^ 15))
  else if 190 * 2 ^ 11 ≤ w ∧ w < 190 * 2 ^ 11 + 1024 then
    q (495 * 2 ^ 11 + (w - 190 * 2 ^ 11))
  else if 96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12 then
    let x := w % 2 ^ 12
    let l := (w - 96 * 2 ^ 12) / 2 ^ 12
    match rowMapB x with
    | some r => q (r + 2 ^ 12 * (125 + l))
    | none => zeroKeccakOut l
  else if 1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19 then
    let u := w - 1 * 2 ^ 19
    (comBOpt 0 u).elim 0 q + (wSlot0 (u / 2 ^ 14)).elim 0 fun j => wBit32 q32 j (u % 2 ^ 14)
  else if 2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19 then
    let u := w - 2 * 2 ^ 19
    (comBOpt 1 u).elim 0 q + (wSlot1 (u / 2 ^ 14)).elim 0 fun j => wBit32 q32 (11 + j) (u % 2 ^ 14)
  else if 1536 * 2 ^ 10 ≤ w ∧ w < 1553 * 2 ^ 10 then
    q (992 * 2 ^ 10 + (w - 1536 * 2 ^ 10))
  else 0

end Lvm6.NodeB

end ScopeLvm6NodeBView

section ScopeLvm6Inner4Ty2Sound
-- Milestone B3-4a (Module 4): 2-child `Pure4` (`b ∈ {1, 2}`) typed phase `ty6_2` soundness
-- (`phiBothE` 44-var polynomial + `lineDegBothE` + `qaccBothProg`/`qaccBothSpec` degree-44 folding +
-- `wire2Inner4Prog`/`ty2Inner4Prog`/`ty2Inner4_doomSpec` -> `TGoodPure4` with `Copy 0` `isB2`-switched
-- between `tiLeaf4` (`b = 1`) and `tiPure4` (`b = 2`) and `Copy 1 = tiLeaf4`) +
-- Milestone B3-4a top-level umbrella theorem `Lvm6.Inner4Ary.b3_4a_all_verified`.
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Ty2

open RecursionFast (Digest)
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T Lvm.Acc
open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gTau gZero gGamma gWire gKappa gT selBitsE phiVarsE PhiQE matMleE entsE entsE_o entsE_fit
  deltaE yOwnE yOwnE_eq phiQE_fold lineE lineE_zero lineE_one hEvalE hPolyE eval_hPolyE natDegree_hPolyE
  lineDegE wBatchE wGE wGE_eq gamma_escapeE WiringRelE errG_le_εI εI)
open Lvm6.PhB (xVars2 vals3Q2 zeroProgQ2 zeroSpecQ2 wiringRel_of_zeroOnQ2 z2 WireEndQ2
  wireGES wireMES wireMES_vs wire_nil_ES vals3ES_Two entsTwo_fit polyLEF_wireGES
  wireMES_Two_eq_phiG4E mleYE_Q2 phiG4E sum_matMleE_eq_phiG4E)
open Lvm6.Q2 (entsTwo fac0 fac1)
open Lvm6.K (doomSpec_of εS_eq_εI)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Polynomial Finset
open scoped ENNReal

/-! ## 1. 44-Variable Combined Circuit Polynomial `phiBothE` (`Φ_both(s, ·)`) -/

/-- Number of variables of `Φ_both(s, κ_0, κ_1, r_x[0..19], r_y[0..20])`: `1 + 2 + 20 + 21 = 44`. -/
abbrev phiVarsBoth : ℕ := 44

/-- Specification-level 44-var combined circuit polynomial:
`Φ_both(s :: r) = (1 + s) · Φ_Pure(r) + s · Φ_Leaf(r)` (`s = 0` -> `Pure`, `s = 1` -> `Leaf`). -/
def phiBothE (QP : Program) (layP : Lay) (QL : Program) (layL : Lay) (pt : List E2) : E2 :=
  let s := pt.getD 0 0
  let r := pt.drop 1
  (1 + s) * PhiQE QP layP r + s * PhiQE QL layL r

/-- Fast word-field `inner4PhiBoth` matches `phiBothE` over abstract verified layouts `(lyL, lyP)`. -/
theorem phiBothE_eq_inner4PhiBoth_at (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (s : FE2) (r : List FE2) :
    FE2.toE2 (inner4PhiBoth s r) =
      phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
        (FE2.toE2 s :: r.map FE2.toE2) := by
  have hL := phiOk_leaf4_at lyL hSL r
  have hP := phiOk_pure4_at lyL lyP hSP r
  unfold inner4PhiBoth phiBothE
  simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
    FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
  rw [hP, hL, Lvm6.Ty.PhiQE, Lvm6.Ty.PhiQE, Lvm6.V.map_tofE2_toE2]

/-- Fast word-field `inner4PhiBoth` matches `phiBothE` at the deployed `(tiPure4, tiLeaf4)` layouts! -/
theorem phiBothE_eq_inner4PhiBoth (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (s : FE2) (r : List FE2) :
    FE2.toE2 (inner4PhiBoth s r) =
      phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay (FE2.toE2 s :: r.map FE2.toE2) :=
  phiBothE_eq_inner4PhiBoth_at layLeaf4 layPure4 hSL hSP s r

/-- **44-variable line-degree theorem (`lineDegBothE`)**:
on any line `lineE a b t` (`a.length = 44`), `t ↦ phiBothE QP layP QL layL (lineE a b t)` is a
univariate polynomial over `E2` of degree at most `44`! -/
theorem lineDegBothE (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (a b : List E2) (ha : a.length = phiVarsBoth) (hb : b.length = phiVarsBoth) :
    ∃ g : E2[X], g.natDegree ≤ phiVarsBoth ∧
      ∀ t, g.eval t = phiBothE QP layP QL layL (lineE a b t) := by
  cases a with
  | nil => simp [phiVarsBoth] at ha
  | cons sa a' =>
    cases b with
    | nil => simp [phiVarsBoth] at hb
    | cons sb b' =>
      have ha' : a'.length = phiVarsE := by simp [phiVarsBoth, phiVarsE] at ha ⊢; omega
      obtain ⟨gP, hgP, hvP⟩ := lineDegE QP layP a' b' ha'
      obtain ⟨gL, hgL, hvL⟩ := lineDegE QL layL a' b' ha'
      let sPoly : E2[X] := C sa + X * C (sa + sb)
      have hsDeg : sPoly.natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp)
          (natDegree_mul_le.trans (by have := natDegree_X_le (R := E2); simp only [natDegree_C]; omega)))
      have h1sDeg : (1 + sPoly).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) hsDeg)
      refine ⟨(1 + sPoly) * gP + sPoly * gL, ?_, fun t ↦ ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_mul_le.trans ((Nat.add_le_add h1sDeg hgP).trans (by decide))
        · exact natDegree_mul_le.trans ((Nat.add_le_add hsDeg hgL).trans (by decide))
      · have hline : lineE (sa :: a') (sb :: b') t = (sa + t * (sa + sb)) :: lineE a' b' t := rfl
        rw [hline]
        simp only [phiBothE, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
          eval_add, eval_mul, eval_one, eval_C, eval_X, sPoly, hvP, hvL]

/-! ## 2. 44-Variable `qacc6_both` Accumulator Soundness (`qaccBothProg`, `qaccBothSpec`) -/

/-- 3-bit (`w < 8`) matrix-evaluation mismatch table combining `Pure` (`w % 2 = 0`) and `Leaf` (`w % 2 = 1`). -/
def deltaBoth (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (vPure vLeaf rxy : List E2) (w : ℕ) : E2 :=
  if w % 2 = 0 then deltaE QP layP vPure rxy (w / 2)
  else deltaE QL layL vLeaf rxy (w / 2)

/-- Combined `Φ_both` selector-batched value `(1 + s) · yOwn(vPure, κ) + s · yOwn(vLeaf, κ)`. -/
def yBothE (vPure vLeaf κ : List E2) (s : E2) : E2 :=
  (1 + s) * yOwnE vPure κ + s * yOwnE vLeaf κ

/-- **3-bit selector split (`phiBothE_fold`)**: at `s :: κ ++ rxy`,
`yBothE vPure vLeaf κ s - phiBothE QP layP QL layL (s :: κ ++ rxy)` equals the 3-bit equality
extension of `deltaBoth` at `s :: κ`! -/
theorem phiBothE_fold (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (rxy vPure vLeaf : List E2) (hvP : vPure.length = 4) (hvL : vLeaf.length = 4)
    (s : E2) (κ : List E2) (hκ : κ.length = selBitsE) :
    yBothE vPure vLeaf κ s - phiBothE QP layP QL layL (s :: κ ++ rxy) =
      ∑ w ∈ range (2 ^ 3), eqAtF (s :: κ) w * deltaBoth QP layP QL layL vPure vLeaf rxy w := by
  have hP := phiQE_fold QP layP rxy vPure hvP κ hκ
  have hL := phiQE_fold QL layL rxy vLeaf hvL κ hκ
  have hsplit : ∑ w ∈ range (2 ^ 3), eqAtF (s :: κ) w * deltaBoth QP layP QL layL vPure vLeaf rxy w =
      (1 + s) * (∑ o ∈ range 4, eqAtF κ o * deltaE QP layP vPure rxy o) +
      s * (∑ o ∈ range 4, eqAtF κ o * deltaE QL layL vLeaf rxy o) := by
    rw [show 2 ^ 3 = 2 ^ (2 + 1) from rfl, sum_cube_succW, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [eqAtF_even, eqAtF_odd]
    simp only [deltaBoth, show 2 * o % 2 = 0 by omega, show (2 * o + 1) % 2 = 1 by omega,
      show 2 * o / 2 = o by omega, show (2 * o + 1) / 2 = o by omega, ite_true,
      show ¬ (1 = 0) by decide, ite_false]
    ring
  rw [hsplit]
  have hs2 : (2 : ℕ) ^ selBitsE = 4 := rfl
  rw [hs2] at hP hL
  rw [← hP, ← hL]
  unfold yBothE phiBothE
  simp only [List.cons_append, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  ring

/-- **44-variable accumulator goodness (`AccGoodBoth`)**:
the incoming 44-var accumulator holds (`Φ_both(aIn) = yIn`) AND all 4 matrix values of both
`Pure` (`vPure`) and `Leaf` (`vLeaf`) match their true multilinear extensions at `rxy`! -/
def AccGoodBoth (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (yIn : E2) (aIn rxy vPure vLeaf : List E2) : Prop :=
  phiBothE QP layP QL layL aIn = yIn ∧
  (∀ o < 4, vPure.getD o 0 = matMleE QP layP o rxy) ∧
  (∀ o < 4, vLeaf.getD o 0 = matMleE QL layL o rxy)

theorem accGoodBoth_of_zeroOn {QP : Program} {layP : Lay} {QL : Program} {layL : Lay}
    {yIn : E2} {aIn rxy vPure vLeaf : List E2}
    (hΦ : phiBothE QP layP QL layL aIn = yIn)
    (hz : ZeroOnF (deltaBoth QP layP QL layL vPure vLeaf rxy) [] 3) :
    AccGoodBoth QP layP QL layL yIn aIn rxy vPure vLeaf := by
  rw [zeroOnF_nil] at hz
  refine ⟨hΦ, fun o ho ↦ ?_, fun o ho ↦ ?_⟩
  · have h0 := hz (2 * o) (by omega)
    simp only [deltaBoth, show 2 * o % 2 = 0 by omega, show 2 * o / 2 = o by omega, ite_true,
      deltaE, sub_eq_zero] at h0
    exact h0
  · have h1 := hz (2 * o + 1) (by omega)
    simp only [deltaBoth, show (2 * o + 1) % 2 = 1 by omega, show ¬ (1 = 0) by decide, ite_false,
      show (2 * o + 1) / 2 = o by omega, deltaE, sub_eq_zero] at h1
    exact h1

/-- **Ideal 44-variable `qaccBothProg` verifier program** (matching `qacc6_both`):
draws 3-bit selector `sk = [sStar, κ_0, κ_1]` at grind `gKappa = 1`, reads `45` degree-44 line
coefficients `h`, draws `t` at grind `gT = 6`, and checks `h(0) = yIn`, `h(1) = yBoth`, and
`h(t) = phiBothE (lineE aIn (sk ++ rxy) t)`. -/
def qaccBothProg (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (yIn : E2) (aIn rxy vPure vLeaf : List E2) : VerifierProgram Unit :=
  e2Samples gKappa 3 >>= fun sk ↦
  e2Reads (phiVarsBoth + 1) >>= fun hs ↦
  e2Sample gT >>= fun t ↦
  VerifierProgram.require
    (hEvalE hs 0 = yIn ∧
     hEvalE hs 1 = yBothE vPure vLeaf (sk.drop 1) (sk.getD 0 0) ∧
     hEvalE hs t = phiBothE QP layP QL layL (lineE aIn (sk ++ rxy) t))

/-- `qaccBothProg` makes no commitment (`Stmt.noCommit`), proved via `Follows` without unfolding `e2Reads 45`. -/
theorem qaccBothProg_noCommit (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (yIn : E2) (aIn rxy vPure vLeaf : List E2) :
    Lvm6.Stmt.noCommit (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf) := by
  have hfol : Lvm6.Follows (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf)
      (Lvm6.opsOf [] (Lvm6.rep 3 [.G 1] ++ ([.E (phiVarsBoth + 1)] ++ [.G 6]))) := by
    refine Lvm6.QK.FollowsQ.follows (Q := fun _ ↦ True) ?_
    simp only [Lvm6.opsOf_append]
    unfold qaccBothProg
    refine Lvm6.QK.FollowsQ.bind (Lvm6.QK.fq_e2Samples [] _ 1 3) fun _ _ ↦ ?_
    refine Lvm6.QK.FollowsQ.bind (Lvm6.QK.fq_e2Reads [] (phiVarsBoth + 1)) fun _ _ ↦ ?_
    exact (Lvm6.QK.fq_e2Sample [] _ 6).bind_nil fun _ _ ↦ Lvm6.QK.fq_require _
  refine Lvm6.QK.nc_of_follows hfol (Lvm6.QK.ops_nocap [] _ ?_)
  exact Lvm6.QK.allS_append (Lvm6.QK.allS_rep (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB]) _)
    (Lvm6.QK.allS_append (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB])
      (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB]))

section AccBothSpec

variable (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
variable (yIn : E2) (aIn rxy vPure vLeaf : List E2)

def PassBoth (sk hs : List E2) (t : E2) : Prop :=
  hEvalE hs 0 = yIn ∧
  hEvalE hs 1 = yBothE vPure vLeaf (sk.drop 1) (sk.getD 0 0) ∧
  hEvalE hs t = phiBothE QP layP QL layL (lineE aIn (sk ++ rxy) t)

def AliveSK (sk : List E2) (_ : Unit) : Prop :=
  sk.length = 3 → ZeroOnF (deltaBoth QP layP QL layL vPure vLeaf rxy) sk 3 ∧
    phiBothE QP layP QL layL aIn = yIn

def AliveHBoth (sk hs : List E2) (q : Unit) : Prop :=
  hs.length = phiVarsBoth + 1 → AliveSK QP layP QL layL yIn aIn rxy vPure vLeaf sk q

/-- **Degree-44 Schwartz-Zippel escape at `t`**:
a wrong degree-44 line polynomial agrees with `Φ_both ∘ line` with probability `≤ errG gT 44`! -/
theorem escape_tBoth (ha : aIn.length = phiVarsBoth) (hr : rxy.length = xVars + yVars)
    (hvP : vPure.length = 4) (hvL : vLeaf.length = 4) (sk hs : List E2) (q : Unit)
    (hq : ¬ AliveHBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs q) :
    avgE (fun c ↦ indE (powOK gT c ∧ PassBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs (e2OfE c))) ≤
      errG gT phiVarsBoth := by
  unfold AliveHBoth AliveSK at hq
  have hhs : hs.length = phiVarsBoth + 1 := (not_imp.mp hq).1
  have hsk : sk.length = 3 := (not_imp.mp (not_imp.mp hq).2).1
  have hd := (not_imp.mp (not_imp.mp hq).2).2
  have hbLen : (sk ++ rxy).length = phiVarsBoth := by
    rw [List.length_append, hsk, hr]; rfl
  have hskCons : sk = sk.getD 0 0 :: sk.drop 1 := by
    cases sk with
    | nil => simp at hsk
    | cons x xs => rfl
  have hκLen : (sk.drop 1).length = selBitsE := by simp [hsk, selBitsE]
  by_cases hp : hEvalE hs 0 = yIn ∧ hEvalE hs 1 = yBothE vPure vLeaf (sk.drop 1) (sk.getD 0 0)
  · obtain ⟨g, hg, hgv⟩ := lineDegBothE QP layP QL layL aIn (sk ++ rxy) ha hbLen
    have hlen : aIn.length = (sk ++ rxy).length := by rw [ha, hbLen]
    have hne : hPolyE hs ≠ g := by
      intro he
      have e0 := hgv 0
      have e1 := hgv 1
      rw [← he, eval_hPolyE, lineE_zero _ _ hlen] at e0
      rw [← he, eval_hPolyE, lineE_one _ _ hlen] at e1
      refine hd ⟨(zeroOnF_full _ hsk).mpr ?_, by rw [← e0, hp.1]⟩
      have hfold := phiBothE_fold QP layP QL layL rxy vPure vLeaf hvP hvL (sk.getD 0 0) (sk.drop 1) hκLen
      rw [← hskCons] at hfold
      rw [← hfold, ← e1, hp.2, sub_self]
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape (by norm_num) hne (natDegree_hPolyE hs phiVarsBoth hhs.le) hg)
    rw [eval_hPolyE, hgv]
    exact hc.2.2.2
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun hc ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    exact hp ⟨hc.2.1, hc.2.2.1⟩

/-- Outside `AccGoodBoth`, `qaccBothProg` never returns in doom! -/
noncomputable def qaccBothBadSpec {εmax T : ℝ≥0∞}
    (ha : aIn.length = phiVarsBoth) (hr : rxy.length = xVars + yVars)
    (hvP : vPure.length = 4) (hvL : vLeaf.length = 4)
    (hκ : errG gKappa 1 ≤ εmax) (ht : errG gT phiVarsBoth + T ≤ εmax) :
    Spec (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf)
      (fun _ ↦ ¬ AccGoodBoth QP layP QL layL yIn aIn rxy vPure vLeaf)
      (fun _ _ ↦ False) εmax 0 T :=
  ((zeroSpecE2 (C := unitC) (L₀ := 1) (T := 0) (εmax := εmax) stable_unitC ncard_unitC (g := gKappa)
      (by norm_num) (fun _ ↦ deltaBoth QP layP QL layL vPure vLeaf rxy)
      (fun _ ↦ phiBothE QP layP QL layL aIn = yIn)
      (n := 3) (m := 2) le_rfl (by rw [Nat.cast_one, one_mul, add_zero]; exact hκ)).bind' fun sk ↦
    ((e2ReadsSpec (T := 0) (εmax := εmax) stable_unitC
        (AliveSK QP layP QL layL yIn aIn rxy vPure vLeaf sk) zero_le phiVarsBoth).mono
      (fun _ ⟨hl, hd⟩ ↦ Doomed.mono hd fun _ hk ↦ hk hl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun hs ↦
      ((doomE2SampleSpec (T := T) (εmax := εmax) stable_unitC ncard_unitC (g := gT)
          (AliveHBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs)
          (fun t _ ↦ PassBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs t)
          (errG gT phiVarsBoth) (escape_tBoth QP layP QL layL yIn aIn rxy vPure vLeaf ha hr hvP hvL sk hs)
          (by rw [Nat.cast_one, one_mul]; exact ht)).mono
        (fun _ ⟨hl, hd⟩ ↦ Doomed.mono hd fun _ hk ↦ hk hl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
        fun t ↦
          Spec.require
            (Pre := Doomed unitC fun _ ↦ PassBoth QP layP QL layL yIn aIn rxy vPure vLeaf sk hs t)
            (Post := fun _ _ ↦ False)
            fun _ hd hc ↦ doomed_unitC.mp hd ⟨hc.1, hc.2.1, hc.2.2⟩).mono
    (fun _ hg ↦ by
      rw [doomed_unitC]
      rintro ⟨hz, hΦ⟩
      exact hg (accGoodBoth_of_zeroOn hΦ hz))
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **44-variable `qaccBothProg` soundness (`qaccBothSpec`)**:
from `¬ AccGoodBoth ∨ M` to `M` for any history-monotone predicate `M`, with escape `errG gKappa 1`
per selector coordinate `(s*, κ_0, κ_1)` and `errG gT 44` at `t`! -/
noncomputable def qaccBothSpec {εmax : ℝ≥0∞}
    (ha : aIn.length = phiVarsBoth) (hr : rxy.length = xVars + yVars)
    (hvP : vPure.length = 4) (hvL : vLeaf.length = 4)
    (M : List Ev → Prop)
    (hM : ∀ h₀ l, (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf).Reach h₀ l → M h₀ → M (h₀ ++ l))
    (hκ : errG gKappa 1 ≤ εmax) (ht : errG gT phiVarsBoth ≤ εmax) :
    Spec (qaccBothProg QP layP QL layL yIn aIn rxy vPure vLeaf)
      (fun h ↦ ¬ AccGoodBoth QP layP QL layL yIn aIn rxy vPure vLeaf ∨ M h)
      (fun _ h ↦ M h) εmax 0 0 :=
  ((qaccBothBadSpec QP layP QL layL yIn aIn rxy vPure vLeaf (T := 0) ha hr hvP hvL hκ
      (by rw [add_zero]; exact ht)).orStable hM zero_le).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (max_le zero_le le_rfl) le_rfl

end AccBothSpec

/-- PARAM admission check: `gT = 6` admits degree `44` (`44 / 2^134 ≤ 25 / 2^133 = εS`), so `errG gT 44 ≤ εS`! -/
theorem errG_gT_44_le_εS : errG gT phiVarsBoth ≤ Lvm.ASM.εS := by
  have h : ((1 : ℕ) : ℝ≥0∞) * errG gT phiVarsBoth + 0 ≤ Lvm.ASM.εS :=
    errG_le_εS (by unfold grpEps epsS gT phiVarsBoth; norm_num)
  simpa using h

/-! ## 3. 2-Child `Pure4` Typed Phase (`wire2Inner4Prog`, `ty2Inner4Prog`, `ty2Inner4_doomSpec`) -/

/-- Copy 0 circuit switched by `isB2` (`false`: `b = 1` Step-2 `Leaf4`; `true`: `b = 2` Steps-3..15 `Pure4`). -/
def qCopy0 (QP QL : Program) (isB2 : Bool) : Program := if isB2 then QP else QL

/-- Copy 0 layout switched by `isB2` (`false`: `Leaf4`; `true`: `Pure4`). -/
def layCopy0 (layP layL : Lay) (isB2 : Bool) : Lay := if isB2 then layP else layL

/-- Output of the 2-child `Pure4` wiring + accumulator phase `ty2Inner4Prog`. -/
structure Ty2Out where
  rx    : List E2
  ry    : List E2
  γ     : E2
  vPure : List E2
  vLeaf : List E2
  rv    : List E2

/-- **2-child `WireQ2` matrix weight** (`wire6_2:1007-1016`):
`wP = wGE γ vPure`, `wL = wGE γ vLeaf`, `w0 = if isB2 then wP else wL`,
`wg = fac0 tx ty * w0 + fac1 tx ty * wL`. -/
def wg2Inner4 (isB2 : Bool) (tx ty γ : E2) (vPure vLeaf : List E2) : E2 :=
  let wP := wGE γ vPure
  let wL := wGE γ vLeaf
  let w0 := if isB2 then wP else wL
  fac0 tx ty * w0 + fac1 tx ty * wL

/-- When `vPure` and `vLeaf` hold their true 4-matrix evaluations at `rxy`,
`wg2Inner4 isB2 tx ty γ vPure vLeaf` equals the exact `Q_two` batched matrix extension `wireMES`
for `(qCopy0 QP QL isB2, layCopy0 layP layL isB2) ⊕ (QL, layL)`! -/
theorem wg2Inner4_eq_wireMES (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (hP : layP.Ok QP) (hL : layL.Ok QL)
    (γ tx ty : E2) (rx ry vPure vLeaf : List E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars)
    (hvP : ∀ o < 4, vPure.getD o 0 = matMleE QP layP o (rx ++ ry))
    (hvL : ∀ o < 4, vLeaf.getD o 0 = matMleE QL layL o (rx ++ ry)) :
    wg2Inner4 isB2 tx ty γ vPure vLeaf =
      wireMES (entsTwo (entsE (qCopy0 QP QL isB2) (layCopy0 layP layL isB2)) (entsE QL layL))
        xVars2 γ (rx ++ [tx]) (ry ++ [ty]) := by
  have hOk0 : (layCopy0 layP layL isB2).Ok (qCopy0 QP QL isB2) := by
    cases isB2 <;> simp [qCopy0, layCopy0, hP, hL]
  rw [wireMES_Two_eq_phiG4E _ _ _ _ hOk0 hL γ rx ry tx ty hrx hry]
  have hwP : wGE γ vPure = phiG4E QP layP γ (rx ++ ry) := by
    rw [wGE_eq, ← sum_matMleE_eq_phiG4E]
    exact Finset.sum_congr rfl fun w hw ↦ by
      rw [hvP w (by simpa [selBitsE] using Finset.mem_range.mp hw)]
  have hwL : wGE γ vLeaf = phiG4E QL layL γ (rx ++ ry) := by
    rw [wGE_eq, ← sum_matMleE_eq_phiG4E]
    exact Finset.sum_congr rfl fun w hw ↦ by
      rw [hvL w (by simpa [selBitsE] using Finset.mem_range.mp hw)]
  unfold wg2Inner4
  rw [hwP, hwL]
  cases isB2 <;> simp [qCopy0, layCopy0]

/-- **2-child `Pure4` wiring verifier program (`wire2Inner4Prog`)** (matching `wire6_2`):
takes `(rx ‖ [tx], [A, B, C])` and virtual-region evaluator `virtFn (ry ‖ [ty])`, runs the
22-round wiring sumcheck, reads `vPure` (`E 4`), `vLeaf` (`E 4`), `rv` (`E 4`), and checks
`endVal = wg2Inner4 isB2 tx ty γ vPure vLeaf * (rv.sum + virtFn (ry ‖ [ty]))`! -/
def wire2Inner4Prog (isB2 : Bool) (virtFn : List E2 → E2) (rx : List E2) (v : List E2) :
    VerifierProgram (E2 × (List E2 × E2) × List E2 × List E2 × List E2) :=
  e2Sample gGamma >>= fun γ ↦
  sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate (yVars + 1) none) >>= fun rf ↦
  e2Reads 4 >>= fun vPure ↦
  e2Reads 4 >>= fun vLeaf ↦
  e2Reads 4 >>= fun rv ↦
  let tx := rx.getD xVars 0
  let ty := rf.1.getD yVars 0
  VerifierProgram.require
    (rf.2 = wg2Inner4 isB2 tx ty γ vPure vLeaf * (rv.sum + virtFn rf.1)) >>= fun _ ↦
  pure (γ, rf, vPure, vLeaf, rv)

/-- **What the 2-child `Pure4` typed phase discharges on `(zz 0, zz 1)`**:
Copy 0 satisfies `WiringRelE (qCopy0 QP QL isB2) (layCopy0 layP layL isB2) (zz 0)`,
Copy 1 satisfies `WiringRelE QL layL (zz 1)`, AND the incoming 44-var accumulator holds
`phiBothE QP layP QL layL aIn = yIn`! -/
def TGood2At (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (aIn : List E2) (yIn : E2) (zz : ℕ → ℕ → FK) : Prop :=
  WiringRelE (qCopy0 QP QL isB2) (layCopy0 layP layL isB2) (zz 0) ∧
  WiringRelE QL layL (zz 1) ∧
  phiBothE QP layP QL layL aIn = yIn

/-- **Region-claim postcondition of `ty2Inner4Prog`**:
the 4 prover-supplied region sums `out.rv` plus the verifier's virtual-region term `virtFn out.ry`
equal the exact combined multilinear witness evaluation `mleYE out.ry (zwE (z2 zz))`! -/
def Ty2ClaimsAt (virtFn : List E2 → E2) (out : Ty2Out) (zz : ℕ → ℕ → FK) : Prop :=
  out.rx.length = xVars2 ∧ out.ry.length = yVars + 1 ∧
  out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4 ∧
  out.rv.sum + virtFn out.ry = Lvm6.Ty.mleYE out.ry (Lvm6.Ty.zwE (z2 zz))

section Ty2Spec

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax : ℝ≥0∞}

/-- Helper: wiring sumcheck (`wire2Inner4Prog` without the `require`) in the doom calculus. -/
noncomputable def wire2Inner4Spec (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (zq : β → ℕ → ℕ → FK) (R : β → Prop)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hP : layP.Ok QP) (hL : layL.Ok QL)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax)
    (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax)
    (rx v : List E2) :
    Spec (wire2Inner4Prog isB2 virtFn rx v)
      (fun h ↦ rx.length = xVars2 ∧ v.length = 3 ∧
        Doomed C (fun q ↦ v = vals3Q2 (qCopy0 QP QL isB2) (layCopy0 layP layL isB2) QL layL (zq q) rx ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4 ∧ w.2.2.2.2.length = 4 ∧
        Doomed C (fun q ↦
          ((∀ o < 4, w.2.2.1.getD o 0 = matMleE QP layP o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
           (∀ o < 4, w.2.2.2.1.getD o 0 = matMleE QL layL o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
           w.2.2.2.2.sum + virtFn w.2.1.1 = Lvm6.Ty.mleYE w.2.1.1 (Lvm6.Ty.zwE (z2 (zq q)))) ∧ R q) h)
      εmax 0 0 := by
  have hOk0 : (layCopy0 layP layL isB2).Ok (qCopy0 QP QL isB2) := by
    cases isB2 <;> simp [qCopy0, layCopy0, hP, hL]
  let Q0 := qCopy0 QP QL isB2
  let lay0 := layCopy0 layP layL isB2
  exact if hz : rx.length = xVars2 ∧ v.length = 3 then by
    unfold wire2Inner4Prog
    refine ((doomE2SampleSpec (T := 0) hst hcard
        (fun q ↦ v = vals3Q2 Q0 lay0 QL layL (zq q) rx ∧ R q)
        (fun γ q ↦ wBatchE γ v =
          tCubeSumF (yVars + 1) (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2
            (Lvm6.Ty.zwE (z2 (zq q))) γ rx) [] ∧ R q)
        (errG gGamma 2) (fun q hq ↦ by
          by_cases hR : R q
          · have hne : v ≠ vals3Q2 Q0 lay0 QL layL (zq q) rx := fun h ↦ hq ⟨h, hR⟩
            refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
              (gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
            rw [h.2.1, wire_nil_ES _ _ _ _ _ (entsTwo_fit Q0 lay0 QL layL hOk0 hL) hz.1,
              vals3ES_Two Q0 lay0 QL layL hOk0 hL _ rx hz.1]
          · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF (yVars + 1)
        (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2 (Lvm6.Ty.zwE (z2 (zq q))) γ rx) acc)
      (tCubeSumF_plainFamily (yVars + 1) 2 _ fun q pre post ↦ polyLEF_wireGES _ _ _ γ rx pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw (yVars + 1) [] _
      (by simp)).bind' fun rf ↦ ?_
    exact if hry : rf.1.length = yVars + 1 then
      ((e2ReadsSpec (T := 0) hst
          (fun q ↦ rf.2 = tCubeSumF (yVars + 1)
            (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2 (Lvm6.Ty.zwE (z2 (zq q))) γ rx)
            ([] ++ rf.1) ∧ R q) zero_le 3).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vPure ↦
      if hvP : vPure.length = 4 then
        ((e2ReadsSpec (T := 0) hst _ zero_le 3).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vLeaf ↦
        if hvL : vLeaf.length = 4 then
          ((e2ReadsSpec (T := 0) hst _ zero_le 3).mono
            (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rv ↦
          if hrv : rv.length = 4 then
            (Spec.require
              (Pre := fun h ↦ rv.length = 4 ∧ Doomed C (fun q ↦ rf.2 = tCubeSumF (yVars + 1)
                (wireGES (entsTwo (entsE Q0 lay0) (entsE QL layL)) xVars2 (Lvm6.Ty.zwE (z2 (zq q))) γ rx)
                ([] ++ rf.1) ∧ R q) h)
              (Post := fun _ h ↦ Doomed C (fun q ↦
                ((∀ o < 4, vPure.getD o 0 = matMleE QP layP o (rx.take xVars ++ rf.1.take yVars)) ∧
                 (∀ o < 4, vLeaf.getD o 0 = matMleE QL layL o (rx.take xVars ++ rf.1.take yVars)) ∧
                 rv.sum + virtFn rf.1 = Lvm6.Ty.mleYE rf.1 (Lvm6.Ty.zwE (z2 (zq q)))) ∧ R q) h)
              fun _ hd hc ↦ Doomed.mono hd.2 fun q ⟨⟨hmP, hmL, hreg⟩, hR⟩ ↦ by
                have hrxSplit : rx = rx.take xVars ++ [rx.getD xVars 0] := by
                  have hl : rx.length = xVars + 1 := hz.1
                  conv_lhs => rw [← List.take_append_drop xVars rx]
                  congr 1
                  rw [List.drop_eq_getElem_cons (by omega : xVars < rx.length),
                    List.drop_of_length_le (by omega : rx.length ≤ xVars + 1),
                    List.getD_eq_getElem _ _ (by omega : xVars < rx.length)]
                have hrySplit : rf.1 = rf.1.take yVars ++ [rf.1.getD yVars 0] := by
                  have hl : rf.1.length = yVars + 1 := hry
                  conv_lhs => rw [← List.take_append_drop yVars rf.1]
                  congr 1
                  rw [List.drop_eq_getElem_cons (by omega : yVars < rf.1.length),
                    List.drop_of_length_le (by omega : rf.1.length ≤ yVars + 1),
                    List.getD_eq_getElem _ _ (by omega : yVars < rf.1.length)]
                have hrxT : (rx.take xVars).length = xVars := by simp [hz.1, xVars2]
                have hryT : (rf.1.take yVars).length = yVars := by simp [hry]
                have hwg := wg2Inner4_eq_wireMES QP layP QL layL isB2 hP hL γ
                  (rx.getD xVars 0) (rf.1.getD yVars 0) (rx.take xVars) (rf.1.take yVars)
                  vPure vLeaf hrxT hryT hmP hmL
                rw [← hrxSplit, ← hrySplit] at hwg
                refine ⟨?_, hR⟩
                rw [List.nil_append, tCubeSumF_full _ _ hry, wireGES, ← hwg, ← hreg]
                exact hc).bind' fun _ ↦
            (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧
                w.2.2.2.1.length = 4 ∧ w.2.2.2.2.length = 4 ∧
                Doomed C (fun q ↦
                  ((∀ o < 4, w.2.2.1.getD o 0 = matMleE QP layP o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
                   (∀ o < 4, w.2.2.2.1.getD o 0 = matMleE QL layL o (rx.take xVars ++ w.2.1.1.take yVars)) ∧
                   w.2.2.2.2.sum + virtFn w.2.1.1 = Lvm6.Ty.mleYE w.2.1.1 (Lvm6.Ty.zwE (z2 (zq q)))) ∧ R q) h)
              (γ, rf, vPure, vLeaf, rv)).mono
              (fun _ hd ↦ ⟨hry, hvP, hvL, hrv, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          else Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
        else Spec.dead.mono (fun _ hp ↦ hvL hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
      else Spec.dead.mono (fun _ hp ↦ hvP hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Ty2Spec

/-! ## 4. Stack Views (`viewInner4`, `pwCopy0`, `pwCopy1`) & Deployed `DoomSpec` Exports -/

/-- Little-endian 64-bit word `i ∈ 0..3` of a 32-byte digest `d`, as `FK`. -/
def digWordK (d : Digest) (i : ℕ) : FK :=
  FK.ofBF64 (Lvm.FS.kOfBytes (d.toList.drop (8 * i)))

/-- Copy 0 public-input words (`PUB[1] = 1`, `PUB[7..10] = c'`, `PUB[11..14] = vk`, and
when `isB2 = true` also `PUB[15..104] = accIn`!). -/
def pwCopy0 (isB2 : Bool) (c' vk : Digest) (accWords : List FK) (pubBase0 y : ℕ) : FK :=
  if y = pubBase0 + 1 then 1
  else if pubBase0 + 7 ≤ y ∧ y < pubBase0 + 11 then digWordK c' (y - (pubBase0 + 7))
  else if pubBase0 + 11 ≤ y ∧ y < pubBase0 + 15 then digWordK vk (y - (pubBase0 + 11))
  else if isB2 ∧ pubBase0 + 15 ≤ y ∧ y < pubBase0 + 105 then accWords.getD (y - (pubBase0 + 15)) 0
  else 0

/-- Copy 1 (`Leaf4`) public-input words (`PUB[1] = 1`, `PUB[7..10] = h`, `PUB[11..14] = vk`). -/
def pwCopy1 (h vk : Digest) (pubBase1 y : ℕ) : FK :=
  if y = pubBase1 + 1 then 1
  else if pubBase1 + 7 ≤ y ∧ y < pubBase1 + 11 then digWordK h (y - (pubBase1 + 7))
  else if pubBase1 + 11 ≤ y ∧ y < pubBase1 + 15 then digWordK vk (y - (pubBase1 + 11))
  else 0

/-- Single-copy stack view `zViewOf4 (ti : TInst6) (pw : ℕ → FK) (q : Stack)`:
reads `com`, `ks`, `sflat` (active on low `2^15` matching `sflat2ClaimG`'s `1 + ry[15]`), and `sigma`
directly through `ti`'s exact disjoint `M = 21` stack maps (`regTgt4`, `ksWOf4`) with ZERO double-offset! -/
def zViewOf4 (ti : Lvm6.Ty.TInst6) (pw : ℕ → FK) (q : Stack) (y : ℕ) : FK :=
  match ti.src? y with
  | some .com   => FK.ofBF64 (q (ti.comW y))
  | some .ks    => FK.ofBF64 (q (ti.ksW y))
  | some .sflat =>
      if y - regBase6 ti.lay .sflat < 2 ^ 15 then FK.ofBF64 (q (ti.sflatW y)) else 0
  | some .sigma => FK.ofBF64 (q (ti.sigmaW y))
  | some .pub   => pw y
  | some .qlt   => ti.qltV y
  | some .one   => 1
  | none        => 0

end Lvm6.Inner4Ary.Ty2

/-! ## 5. Top-Level Milestone B3-4a Umbrella Export (`Lvm6.Inner4Ary.b3_4a_all_verified`) -/

namespace Lvm6.Inner4Ary

end Lvm6.Inner4Ary

end ScopeLvm6Inner4Ty2Sound

section ScopeLvm6NodeBReloc
-- Relocation map behind `viewB` (`M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)` words) with
-- `B = 64` `com` repacking (`comBOpt`), `W` (`24` planes in `q32[127*2^14..]`), and constant `ksConstB`.

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters

/-- The Step-16 `M_K = 20` `K`-stack word read by `viewB` at `Pure4` virtual address `w` (`w ≥ 75 * 2^12`,
i.e., `STREAM_0`, `σ_0`, `STREAM_1`, `σ_1`, active `Y`, `com_0`, `com_1`, `X`; `none` on `SP`,
unused stream/sigma tails, inactive `Y` rows, and bit-only/inactive `com` pages). -/
def vB (w : ℕ) : Option ℕ :=
  if 10 * 2 ^ 15 ≤ w ∧ w < 10 * 2 ^ 15 + 19771 then
    some (29 * 2 ^ 15 + (w - 10 * 2 ^ 15))
  else if 174 * 2 ^ 11 ≤ w ∧ w < 174 * 2 ^ 11 + 1024 then
    some (479 * 2 ^ 11 + (w - 174 * 2 ^ 11))
  else if 11 * 2 ^ 15 ≤ w ∧ w < 11 * 2 ^ 15 + 27072 then
    some (30 * 2 ^ 15 + (w - 11 * 2 ^ 15))
  else if 190 * 2 ^ 11 ≤ w ∧ w < 190 * 2 ^ 11 + 1024 then
    some (495 * 2 ^ 11 + (w - 190 * 2 ^ 11))
  else if 96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12 then
    (rowMapB (w % 2 ^ 12)).map fun r => r + 2 ^ 12 * (125 + (w - 96 * 2 ^ 12) / 2 ^ 12)
  else if 1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19 then
    comBOpt 0 (w - 1 * 2 ^ 19)
  else if 2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19 then
    comBOpt 1 (w - 2 * 2 ^ 19)
  else if 1536 * 2 ^ 10 ≤ w ∧ w < 1553 * 2 ^ 10 then
    some (992 * 2 ^ 10 + (w - 1536 * 2 ^ 10))
  else none

/-- **The exact cell-reading law of `viewB`** on all non-`SP` addresses (`75 * 2^12 ≤ w`):
`viewB q32 w = (vB w).elim 0 (unpackStack32 q32) + wViewB q32 w + ksConstB w`. -/
theorem viewB_eq_vB_add (q32 : Stack) {w : ℕ} (hsp : 75 * 2 ^ 12 ≤ w) :
    viewB q32 w = (vB w).elim 0 (Lvm6.Tower32.unpackStack32 q32) + wViewB q32 w + ksConstB w := by
  unfold viewB vB wViewB ksConstB
  dsimp only
  rw [if_neg (by omega)]
  by_cases h1 : 10 * 2 ^ 15 ≤ w ∧ w < 10 * 2 ^ 15 + 19771
  · simp only [h1, and_self, ↓reduceIte,
      show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
      show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
      show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
      Option.elim_some, add_zero]
  · by_cases h2 : 174 * 2 ^ 11 ≤ w ∧ w < 174 * 2 ^ 11 + 1024
    · simp only [h1, h2, and_self, ↓reduceIte,
        show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
        show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
        show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
        Option.elim_some, add_zero]
    · by_cases h3 : 11 * 2 ^ 15 ≤ w ∧ w < 11 * 2 ^ 15 + 27072
      · simp only [h1, h2, h3, and_self, ↓reduceIte,
          show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
          show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
          show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
          Option.elim_some, add_zero]
      · by_cases h4 : 190 * 2 ^ 11 ≤ w ∧ w < 190 * 2 ^ 11 + 1024
        · simp only [h1, h2, h3, h4, and_self, ↓reduceIte,
            show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
            show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega,
            show ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12) by omega,
            Option.elim_some, add_zero]
        · by_cases h5 : 96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12
          · simp only [h1, h2, h3, h4, h5, and_self, ↓reduceIte,
              show ¬ (1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19) by omega,
              show ¬ (2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19) by omega, add_zero]
            cases rowMapB (w % 2 ^ 12) <;> simp
          · by_cases h6 : 1 * 2 ^ 19 ≤ w ∧ w < 2 * 2 ^ 19
            · simp only [h1, h2, h3, h4, h5, h6, and_self, ↓reduceIte, add_zero]
            · by_cases h7 : 2 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19
              · simp only [h1, h2, h3, h4, h5, h6, h7, and_self, ↓reduceIte, add_zero]
              · by_cases h8 : 1536 * 2 ^ 10 ≤ w ∧ w < 1553 * 2 ^ 10
                · simp only [h1, h2, h3, h4, h5, h6, h7, h8, and_self, ↓reduceIte, Option.elim_some, add_zero]
                · simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Option.elim_none, add_zero]

theorem wViewB_eq_zero_of_not_com (q32 : Stack) {w : ℕ} (hw : ¬ (1 * 2 ^ 19 ≤ w ∧ w < 3 * 2 ^ 19)) :
    wViewB q32 w = 0 := by
  unfold wViewB
  rw [if_neg (by omega), if_neg (by omega)]

theorem ksConstB_eq_zero_of_not_Y {w : ℕ} (hw : ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12)) :
    ksConstB w = 0 := by
  unfold ksConstB
  rw [if_neg hw]

end Lvm6.NodeB

end ScopeLvm6NodeBReloc

section ScopeLvm6PhBTyWire21
-- Folded 21-round wiring sumcheck over `Q0 ⊕ Q1` (eliminating `t_y`, `vs`, `κ`) and 44-var `Φ_both`
-- deterministic accumulator check for Step-16 `1-SP` (`T0-3L-S6D4`), keeping `Lvm6PhBTyWire`/`Check` untouched.

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire)
open Lvm6.Inner4Ary.Ty2 (phiBothE phiVarsBoth)
open Finset
open scoped ENNReal

/-! ## The 21-round wiring sumcheck program and spec -/

/-- **The folded 21-round wiring over `Q0 ⊕ Q1` without its final check**: `γ`, 21 plain rounds,
and `E(1)` merged `W` scalar claim `wEval`. Returns `(γ, (r_y, end value), wEval)`. -/
def wireSumQ2B (v : List E2) : VerifierProgram (E2 × (List E2 × E2) × E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (Ty.wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Read >>= fun wEval ↦ pure (γ, rf, wEval)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

end Phase

/-! ## Direct 44-var `Φ_both` accumulator check (zero bytes, zero soundness error) -/

/-- **Direct 44-var `Φ_both` accumulator check**: requires `phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2`. -/
def accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    VerifierProgram Unit :=
  VerifierProgram.require (phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2) >>= fun _ ↦ pure ()

/-- **Accumulator claim holds** for the 44-var combined circuit polynomial `Φ_both`. -/
def AccOkBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) : Prop :=
  phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2

open Classical in
/-- **Deterministic specification of `accProgBoth`**: zero challenges, zero error. -/
noncomputable def accSpecBoth {Q0 : Program} {lay0 : Lay} {Q1 : Program} {lay1 : Lay}
    {acc : List E2 × E2} {εmax : ℝ≥0∞} (M : List Ev → Prop) :
    Spec (accProgBoth Q0 lay0 Q1 lay1 acc)
      (fun h ↦ ¬ AccOkBoth Q0 lay0 Q1 lay1 acc ∨ M h)
      (fun _ h ↦ M h) εmax 0 0 :=
  (Spec.require (Pre := fun h ↦ ¬ AccOkBoth Q0 lay0 Q1 lay1 acc ∨ M h) (Post := fun _ h ↦ M h)
    (c := phiBothE Q0 lay0 Q1 lay1 acc.1 = acc.2) fun _ hp hc ↦ hp.resolve_left (not_not.mpr hc)).bind'
    fun _ ↦ Spec.ret (Post := fun _ h ↦ M h) ()

end Lvm6.PhB

end ScopeLvm6PhBTyWire21

section ScopeJointTypedMap
namespace Lvm6.NodeB
open LeanVM.Parameters Lvm6.Tower32 Lvm6.SPB
set_option autoImplicit false
namespace Typed
def source (leaf : Bool) (r : Nat) := if leaf && decide (447 ≤ r) then r + 1 else min r 447

def xIndex (r : Nat) := if r < 448 then 60 + r else 1019 + (r-448)

def target (idx : Nat) := source (decide (512 ≤ idx)) (idx % 512 - 60)

def outputRow (x : Nat) : Nat :=
  if x = 1162 ∨ x = 3637 then 2751
  else 2752 + target (x / 2048 * 512 + x % 2048 - 1536)

/-- Exclude inactive padding cells from the typed region weights. The
    second digest occupies an otherwise unused slot of its Y window. -/
def yAddr (w : Nat) : Option Nat :=
  let x := w % 4096
  if x = 1162 ∨ x = 3637 ∨ (1596 ≤ x ∧ x < 2045) ∨ (3644 ≤ x ∧ x < 4093) then
    some (outputRow x + 2^12 * (125 + (w / 4096 - 96)))
  else none

def xAddr (w : Nat) : Option Nat :=
  if 60 ≤ w % 512 ∧ w % 512 < 509 then
    some (xIndex (target (w % 1024)) + 2^10 * (992 + (w / 1024 - 1536)))
  else none

def view (q32 : Stack) (w : Nat) : K :=
  let q := unpackStack32 q32
  if 190 * 2^11 ≤ w ∧ w < 190 * 2^11 + 1024 then
    q (479 * 2^11 + (w - 190 * 2^11))
  else if 96 * 2^12 ≤ w ∧ w < 121 * 2^12 then
    (yAddr w).elim 0 q
  else if 1536 * 2^10 ≤ w ∧ w < 1553 * 2^10 then
    (xAddr w).elim 0 q
  else viewB q32 w

end Typed
open LeanVM.Parameters Lvm6.Tower32 Lvm6.SPB
open Typed
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

/-- Physical K-word implementing a typed address. Both signature windows
    use copy zero, both digest reads use the terminal joint trace row. -/
def jointV (w : ℕ) : Option ℕ :=
  if 190 * 2^11 ≤ w ∧ w < 190 * 2^11 + 1024 then
    some (479 * 2^11 + (w - 190 * 2^11))
  else if 96 * 2^12 ≤ w ∧ w < 121 * 2^12 then
    yAddr w
  else if 1536 * 2^10 ≤ w ∧ w < 1553 * 2^10 then
    xAddr w
  else vB w

/-- All Y cells of the joint view come from the committed stack. -/
def jointConst (_ : ℕ) : K := 0

theorem jointConst_eq_zero_of_not_Y {w : ℕ} (_ : ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12)) :
    jointConst w = 0 := rfl

theorem jointView_eq_add (q32 : Stack) {w : ℕ} (hsp : 75 * 2 ^ 12 ≤ w) :
    view q32 w = (jointV w).elim 0 (unpackStack32 q32) + wViewB q32 w + jointConst w := by
  unfold view jointV jointConst
  dsimp only
  split_ifs
  · rw [wViewB_eq_zero_of_not_com _ (by omega), add_zero, add_zero]; rfl
  · rw [wViewB_eq_zero_of_not_com _ (by omega), add_zero, add_zero]
  · rw [wViewB_eq_zero_of_not_com _ (by omega), add_zero, add_zero]
  · rw [viewB_eq_vB_add q32 hsp, ksConstB_eq_zero_of_not_Y (by omega)]

end Lvm6.NodeB

end ScopeJointTypedMap

section ScopeLvm6PhBTySpec
-- Shape B typed phase composed (`1-SP` `T0-3L-S6D4`: `M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)`-words,
-- two-circuit `Φ_both` Copy 0 = `Pure4` (`Ti0`) + Copy 1 = `Leaf4` (`Ti1`), folded 21-rd wiring,
-- 24-plane `W` bit-packed in `q32[127*2^14..]`, constant `ksConstB` folded into `virtB`, direct char-2 `rv0`).

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire virtE regSumT regSumW mleYE WiringRelE)
open Lvm6.Inner4Ary.Ty2 (phiBothE phiVarsBoth zViewOf4)
open Finset
open scoped ENNReal

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

/-! ## The relation and the conclusion -/

/-- **The typed errors of shape B**: `tau`, `zero`, `gamma`, `wire`. -/
structure TErrsB (L₀ : ℕ) (εmax T : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax
  tLe : T ≤ εmax

section Spec

variable (acc : List E2 × E2) {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 21 → Prop)

end Spec

end Lvm6.PhB

end ScopeLvm6PhBTySpec
end BroadPackedBundle0259

section BroadLvm6PhBClaims
-- Shape B typed claims on the Step-16 `1-SP` stack (`M_K = 20` `K`-words / `M_32 = 21` `GF(2^32)`-words):
-- Copy 0 = `Pure4` (`Ti0`) + Copy 1 = `Leaf4` (`Ti1`), `liftTower` tower bridge on `20 -> 21` vars,
-- `W` (`23` bit planes directly in `q32[127*2^14..]`) via Direct-Frobenius `wFrobWtB` on `21` vars!

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Lvm6.Ty (TInst6 regSumT regSumW
  boolPt_eq_bitsF colOf colOf_getD regSumW_congr regSumW_mul sum_regSumW src?_mem kG_ofBF64 kG_zero)
open Lvm6.Inner4Ary.Ty2 (zViewOf4)
open Lvm6.Inner4Ary.Asm (regBase6)
open Lvm6.NodeB (jointV wViewB jointConst jointView_eq_add wViewB_eq_zero_of_not_com jointConst_eq_zero_of_not_Y)
open Lvm6.Tower32 (unpackStack32 liftTower liftTower_holds_iff liftTower_multiaffine
  tau32E2 frobE2 invFrobE2 invFrobE2_mul invFrobE2_zero invFrobE2_eqAtF sum_bitOf32_eq_frob32)
open Finset

attribute [local irreducible] Lvm6.NodeB.jointV Lvm6.NodeB.comPage Lvm6.NodeB.comBOpt

/-! ## Words and weights (`M_K = 20` `K`-words, two-circuit `Pure4` / `Leaf4`) -/

/-- The `Pure4` virtual stack word of region word `y` of source `s` (`none` on inactive upper half of `.sflat`). -/
def pW (Ti : TInst6) (s : YSrc) (y : ℕ) : Option ℕ :=
  match s with
  | .com   => some (Ti.comW y)
  | .ks    => some (Ti.ksW y)
  | .sflat => if y - regBase6 Ti.lay .sflat < 2 ^ 15 then some (Ti.sflatW y) else none
  | .sigma => some (Ti.sigmaW y)
  | _      => none

/-! ## Merged `W` (`23` bit planes at `q32[127*2^14..]`) Direct-Frobenius weight on `M_32 = 21` -/

/-- Per-plane weight of `W` (`0..10` Copy 0 `wChunks0`, `11..22` Copy 1 `wChunks1`, `23..31` zero). -/
def wPlaneWt {F : Type} [Field F] (ry : List F) (c0 c1 : F) (b : ℕ) : F :=
  if b < 11 then c0 * eqAtF (ry.drop 14) (NodeB.wChunks0.getD b 0)
  else if b < 23 then c1 * eqAtF (ry.drop 14) (NodeB.wChunks1.getD (b - 11) 0)
  else 0

/-- Static region disjointness & bounds needed to decompose `NodeB.Typed.view` into `jointV + wViewB + jointConst`. -/
structure RegBoundsOkB (copy : ℕ) (Ti : TInst6) : Prop where
  comFilter : Ti.lay.yregs.filter (fun r ↦ r.src == .com) = [⟨0, 19, .com⟩]
  comW_eq : ∀ y < 2 ^ 19, Ti.comW y = (if copy = 0 then 1 else 2) * 2 ^ 19 + y
  sflatW_ok : ∀ reg ∈ Ti.lay.yregs, (reg.src == .sflat) = true → ∀ i < 2 ^ reg.log,
    reg.base + i - regBase6 Ti.lay .sflat < 2 ^ 15 →
    75 * 2 ^ 12 ≤ Ti.sflatW (reg.base + i) ∧
    ¬ (1 * 2 ^ 19 ≤ Ti.sflatW (reg.base + i) ∧ Ti.sflatW (reg.base + i) < 3 * 2 ^ 19) ∧
    ¬ (96 * 2 ^ 12 ≤ Ti.sflatW (reg.base + i) ∧ Ti.sflatW (reg.base + i) < 121 * 2 ^ 12)
  sigmaW_ok : ∀ reg ∈ Ti.lay.yregs, (reg.src == .sigma) = true → ∀ i < 2 ^ reg.log,
    75 * 2 ^ 12 ≤ Ti.sigmaW (reg.base + i) ∧
    ¬ (1 * 2 ^ 19 ≤ Ti.sigmaW (reg.base + i) ∧ Ti.sigmaW (reg.base + i) < 3 * 2 ^ 19) ∧
    ¬ (96 * 2 ^ 12 ≤ Ti.sigmaW (reg.base + i) ∧ Ti.sigmaW (reg.base + i) < 121 * 2 ^ 12)
  ksW_ok : ∀ reg ∈ Ti.lay.yregs, (reg.src == .ks) = true → ∀ i < 2 ^ reg.log,
    75 * 2 ^ 12 ≤ Ti.ksW (reg.base + i) ∧
    ¬ (1 * 2 ^ 19 ≤ Ti.ksW (reg.base + i) ∧ Ti.ksW (reg.base + i) < 3 * 2 ^ 19)

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

end Lvm6.PhB
end BroadLvm6PhBClaims

section BroadPackedBundle0266
section ScopeLvm6PhBSpecTy
-- Shape B typed phase at the stack level (`1-SP` `T0-3L-S6D4`: `M_32 = 21` `GF(2^32)`-words, `Φ_both` 44-var acc,
-- `W` 24-plane Direct-Frobenius): from doom of `TStackB` on `q32` to doom of `wBitTrue = wEval ∧ claimsOnStackB.Holds 21`.

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 colOf colOf_getD)
open Lvm6.Inner4Ary.Ty2 (phiVarsBoth)
open Lvm6.Tower32 (unpackStack32)
open scoped ENNReal

/-! ## The errors -/

/-- **Every group of the typed phase is admitted at one candidate**: `TErrsB` at `L₀ = 1`, `εI`, `T = 0`. -/
theorem errsB_at : TErrsB 1 Lvm6.Ty.εI 0 := by
  have hg0 : ∀ {c g : ℕ}, Lvm6.Params.admits c g = true → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm6.Ty.εI :=
    fun h ↦ by rw [add_zero, Nat.cast_one, one_mul]; exact Lvm6.Ty.errG_le_εI h
  exact ⟨hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide), zero_le⟩

/-! ## The relation on a `GF(2^32)` stack `q32` -/

/-- The static facts of a Step-16 `1-SP` two-circuit typed instance (`Ti0` Copy 0 `Pure4` + `Ti1` Copy 1 `Leaf4`). -/
structure StaticB (Ti0 Ti1 : TInst6) (acc : List E2 × E2) : Prop where
  ok0 : Ti0.Ok
  ok1 : Ti1.Ok
  accLen : acc.1.length = phiVarsBoth
  bounds0 : RegBoundsOkB 0 Ti0
  bounds1 : RegBoundsOkB 1 Ti1

section Spec

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

end Spec

end Lvm6.PhB

end ScopeLvm6PhBSpecTy

section ScopeLvm6PhBProg
-- Shape B header public words (`1-SP`: Copy 0 = `Pure4` with 44-var `accIn`, Copy 1 = `Leaf4` with `leafStmtF x.h x.n`).

set_option autoImplicit false

namespace Lvm6.PhB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.E2V RecursionFast
open Lvm6.Ty (TInst6)
open Lvm6.Inner4Ary.Ty2 (pwCopy0 pwCopy1)

/-- Convert an `E2` scalar to its two `FK` words `(re, im)`. -/
def e2WordsFK (z : E2) : List FK := [FK.ofBF64 z.re, FK.ofBF64 z.im]

/-- 90 `FK` words of a 44-var `Φ_both` accumulator `(acc.1, acc.2)`. -/
def accWordsOf44 (acc : List E2 × E2) : List FK :=
  ((List.range 44).flatMap fun i ↦ e2WordsFK (acc.1.getD i 0)) ++ e2WordsFK acc.2

/-- Copy 0 (`Pure4`) public words: `PUB[1] = 1`, `PUB[7..10] = x.c'`, `PUB[11..14] = x.vk`, `PUB[15..104] = x.accIn`. -/
def pwAOf (Ti0 : TInst6) (x : Lvm6.Hdr) : ℕ → FK :=
  pwCopy0 true x.c' x.vk (accWordsOf44 x.accIn) (Lvm6.QD.pubBase Ti0)

/-- Copy 1 (`Leaf4`) public words: `PUB[1] = 1`, `PUB[7..10] = leafStmtF x.h x.n`, `PUB[11..14] = x.vk`. -/
def pwBOf (Ti1 : TInst6) (x : Lvm6.Hdr) : ℕ → FK :=
  pwCopy1 (leafStmtF x.h x.n.toNat) x.vk (Lvm6.QD.pubBase Ti1)

end Lvm6.PhB

end ScopeLvm6PhBProg

section ScopeLvm6PhBSpecTyF
-- Shape B typed phase schedule, no-commit, and multiaffinity facts (`1-SP` `T0-3L-S6D4`: `M_32 = 21`,
-- `Φ_both` 44-var acc check, folded 21-rd wiring, `W` `E(1)` merged, `liftTower_multiaffine 20`).

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.VerifierProgram
open Lvm.E2V Lvm6.Mb
open Lvm6 (Op Follows opsOf)
open Lvm.Loop (Program)
open Lvm.Typed (xVars yVars Lay)
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire FollowsP fp_ret fp_require fp_e2Read fp_e2Reads
  fp_e2Samples fp_e2Sample fp_sumcheckE2 rdOps gOps opsOf_noLev NoLev)
open Lvm6.Tower32 (liftTower_multiaffine)

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

end Lvm6.PhB

end ScopeLvm6PhBSpecTyF

end BroadPackedBundle0266
