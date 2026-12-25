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

theorem rowMapB_eq_some_iff {x r : ℕ} :
    rowMapB x = some r ↔
      (x < 1163 ∧ r = 2048 + x) ∨
      (1596 ≤ x ∧ x < 2048 ∧ r = 1664 + x) ∨
      (2048 ≤ x ∧ x < 3638 ∧ r = x - 2048) ∨
      (3644 ≤ x ∧ x < 4096 ∧ r = x - 2048) := by
  by_cases h1 : x < 1163
  · have hrm : rowMapB x = some (2048 + x) := by unfold rowMapB; rw [if_pos h1]
    rw [hrm, Option.some.injEq]
    exact ⟨fun h => Or.inl ⟨h1, h.symm⟩, by rintro (⟨_, h⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega⟩
  · by_cases h2 : 1596 ≤ x ∧ x < 2048
    · have hrm : rowMapB x = some (1664 + x) := by unfold rowMapB; rw [if_neg h1, if_pos h2]
      rw [hrm, Option.some.injEq]
      exact ⟨fun h => Or.inr (Or.inl ⟨h2.1, h2.2, h.symm⟩),
        by rintro (⟨_, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega⟩
    · by_cases h3 : 2048 ≤ x ∧ x < 3638
      · have hrm : rowMapB x = some (x - 2048) := by unfold rowMapB; rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hrm, Option.some.injEq]
        exact ⟨fun h => Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, h.symm⟩)),
          by rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _⟩) <;> omega⟩
      · by_cases h4 : 3644 ≤ x ∧ x < 4096
        · have hrm : rowMapB x = some (x - 2048) := by
            unfold rowMapB; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          rw [hrm, Option.some.injEq]
          exact ⟨fun h => Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2, h.symm⟩)),
            by rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, h⟩) <;> omega⟩
        · have hrm : rowMapB x = none := by
            unfold rowMapB; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          rw [hrm]
          constructor
          · intro h; cases h
          · rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega

theorem rowMapB_eq_none_iff {x : ℕ} :
    rowMapB x = none ↔
      ¬ (x < 1163) ∧ ¬ (1596 ≤ x ∧ x < 2048) ∧ ¬ (2048 ≤ x ∧ x < 3638) ∧ ¬ (3644 ≤ x ∧ x < 4096) := by
  unfold rowMapB
  by_cases h1 : x < 1163
  · simp [h1]
  · simp only [h1, ↓reduceIte, not_false_eq_true, true_and]
    by_cases h2 : 1596 ≤ x ∧ x < 2048
    · simp [h2]
    · simp only [h2, ↓reduceIte, not_false_eq_true, true_and]
      by_cases h3 : 2048 ≤ x ∧ x < 3638
      · simp [h3]
      · simp only [h3, ↓reduceIte, not_false_eq_true, true_and]
        by_cases h4 : 3644 ≤ x ∧ x < 4096 <;> simp [h4]

theorem rowMapB_lt {x r : ℕ} (hr : rowMapB x = some r) : r < 3712 := by
  rcases rowMapB_eq_some_iff.mp hr with h | h | h | h <;> omega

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

theorem phiBothE_zero (QP : Program) (layP : Lay) (QL : Program) (layL : Lay) (r : List E2) :
    phiBothE QP layP QL layL (0 :: r) = PhiQE QP layP r := by
  simp [phiBothE]

theorem phiBothE_one (QP : Program) (layP : Lay) (QL : Program) (layL : Lay) (r : List E2) :
    phiBothE QP layP QL layL (1 :: r) = PhiQE QL layL r := by
  have h2 : (1 : E2) + 1 = 0 := by decide
  simp [phiBothE, h2]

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

/-- **Complete 2-child `Pure4` typed verifier program (`ty2Inner4Prog`)** (matching `ty6_2`):
`zeroProgQ2` (21 vars) + `wire2Inner4Prog` (22 vars, `Copy 0` `isB2`-switched, `Copy 1 = Leaf4`) +
`qaccBothProg` (44-var `Φ_both` accumulator)! -/
def ty2Inner4Prog (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) : VerifierProgram Ty2Out :=
  zeroProgQ2 >>= fun z ↦
  wire2Inner4Prog isB2 virtFn z.1 z.2 >>= fun w ↦
  qaccBothProg QP layP QL layL yIn aIn (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1 >>= fun _ ↦
  pure ⟨z.1, w.2.1.1, w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩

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

/-- **Full 2-child `Pure4` typed phase soundness (`ty2Inner4Spec`)**:
composes `zeroSpecQ2` + `wire2Inner4Spec` + `qaccBothSpec`!
From doom of `TGood2At` (`Copy 0` `isB2`-switched `WiringRelE`, `Copy 1` `Leaf4` `WiringRelE`,
and incoming 44-var `Φ_both` accumulator) to doom of `Ty2ClaimsAt` (`rv.sum + virt = mleYE`)! -/
noncomputable def ty2Inner4Spec (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2)
    (zq : β → ℕ → ℕ → FK) (R : β → Prop)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (hP : layP.Ok QP) (hL : layL.Ok QL) (ha : aIn.length = phiVarsBoth)
    (hτ : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax)
    (hz : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax)
    (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax)
    (hκ : errG gKappa 1 ≤ εmax)
    (ht : errG gT phiVarsBoth ≤ εmax) :
    Spec (ty2Inner4Prog QP layP QL layL isB2 virtFn aIn yIn)
      (Doomed C (fun q ↦ TGood2At QP layP QL layL isB2 aIn yIn (zq q) ∧ R q))
      (fun out h ↦ Doomed C (fun q ↦ Ty2ClaimsAt virtFn out (zq q) ∧ R q) h)
      εmax 0 0 := by
  have hOk0 : (layCopy0 layP layL isB2).Ok (qCopy0 QP QL isB2) := by
    cases isB2 <;> simp [qCopy0, layCopy0, hP, hL]
  let Q0 := qCopy0 QP QL isB2
  let lay0 := layCopy0 layP layL isB2
  unfold ty2Inner4Prog
  refine ((zeroSpecQ2 (C := C) (T := 0) Q0 lay0 QL layL zq
      (fun q ↦ phiBothE QP layP QL layL aIn = yIn ∧ R q) hst hcard hτ hz zero_le).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h0, hΦ, hR⟩ ↦ by
      obtain ⟨hW0, hW1⟩ := wiringRel_of_zeroOnQ2 Q0 lay0 QL layL hOk0 hL (zq q) h0
      exact ⟨⟨hW0, hW1, hΦ⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  refine (wire2Inner4Spec QP layP QL layL isB2 virtFn zq
      (fun q ↦ phiBothE QP layP QL layL aIn = yIn ∧ R q) hst hcard hP hL hγ hw z.1 z.2).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4 ∧ w.2.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  have hrxy : (z.1.take xVars ++ w.2.1.1.take yVars).length = xVars + yVars := by
    rw [List.length_append, List.length_take, List.length_take, hz'.1, hw'.1]
    simp [xVars2]
  refine ((qaccBothSpec QP layP QL layL yIn aIn (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1
      ha hrxy hw'.2.1 hw'.2.2.1
      (Doomed C (fun q ↦ w.2.2.2.2.sum + virtFn w.2.1.1 = Lvm6.Ty.mleYE w.2.1.1 (Lvm6.Ty.zwE (z2 (zq q))) ∧ R q))
      (fun h₀ l hreach hd q hq ↦ by
        have hnc := qaccBothProg_noCommit QP layP QL layL yIn aIn
          (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1 h₀ l hreach
        rw [hst h₀ l hnc] at hq
        exact hd q hq) hκ ht).mono
    (fun _ hp ↦ by
      by_cases hg : AccGoodBoth QP layP QL layL yIn aIn (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 w.2.2.2.1
      · exact .inr (Doomed.mono hp.2.2.2.2 fun q ⟨hreg, hR⟩ ↦ ⟨⟨hg.2.1, hg.2.2, hreg⟩, hg.1, hR⟩)
      · exact .inl hg)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  exact (Spec.ret (⟨z.1, w.2.1.1, w.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩ : Ty2Out)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨⟨_, _, _, _, _, hreg⟩, hR⟩ ↦ ⟨hreg, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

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

/-- **2-child `Pure4` stack view (`viewInner4At`)**:
* `Copy 0`: `ti0 = if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL`, reading `sflat` at `10 * 2^15`,
  `sigma` at `174 * 2^11`, `com` at `1 * 2^19`, `ks` via `ksPInner4 0 isB2` (`mdRow = 1162/1589`), `PUB = pwCopy0`;
* `Copy 1`: `ti1 = tiLeaf4At 1 lyL`, reading `sflat` at `11 * 2^15`, `sigma` at `190 * 2^11`,
  `com` at `2 * 2^19`, `ks` via `ksPInner4 1 false` (`mdRow = 3637`), `PUB = pwCopy1`! -/
def viewInner4At (lyL lyP : Lay) (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (q : Stack) (copy y : ℕ) : FK :=
  if copy = 0 then
    let ti0 := if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL
    zViewOf4 ti0 (pwCopy0 isB2 c' vk accWords (Lvm6.QD.pubBase ti0)) q y
  else
    let ti1 := tiLeaf4At 1 lyL
    zViewOf4 ti1 (pwCopy1 h vk (Lvm6.QD.pubBase ti1)) q y

/-- **Deployed 2-child `Pure4` typed goodness (`TGoodPure4At` / `TGoodPure4`)**:
Copy 0 (`isB2 = false` -> `Leaf4`, `isB2 = true` -> `Pure4`) AND Copy 1 (`Leaf4`) BOTH satisfy
their exact typed wiring relations `WiringRelE` on `viewInner4At`, AND the incoming 44-var
`Φ_both` accumulator holds! -/
def TGoodPure4At (lyL lyP : Lay) (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) : Prop :=
  TGood2At (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
    isB2 aIn yIn (viewInner4At lyL lyP isB2 c' h vk accWords q)

abbrev TGoodPure4 (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) : Prop :=
  TGoodPure4At layLeaf4 layPure4 isB2 c' h vk accWords aIn yIn q

/-- **Leaf4 (`b = 0`) single-copy typed goodness (`TGoodLeaf4At` / `TGoodLeaf4`)**. -/
def TGoodLeaf4At (lyL : Lay) (pw : ℕ → FK) (q : Stack) : Prop :=
  WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (zViewOf4 (tiLeaf4At 0 lyL) pw q)

abbrev TGoodLeaf4 (pw : ℕ → FK) (q : Stack) : Prop := TGoodLeaf4At layLeaf4 pw q

/-- **S-level `DoomSpec` of `ty2Inner4Prog` parameterized over abstract `(lyL, lyP)`** (avoids hex unfolding!):
directly discharges `TGoodPure4At` at single-candidate error `εI = εS`! -/
theorem ty2Inner4_doomSpec_at (lyL lyP : Lay) (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) (ha : aIn.length = phiVarsBoth) :
    Lvm6.DoomSpec (ty2Inner4Prog (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay
        (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay isB2 virtFn aIn yIn)
      (TGoodPure4At lyL lyP isB2 c' h vk accWords aIn yIn)
      (fun out q ↦ Ty2ClaimsAt virtFn out (viewInner4At lyL lyP isB2 c' h vk accWords q)) := by
  have hg : ∀ (c g : ℕ), grpEps 1 c g ≤ epsS → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm.ASM.εS :=
    fun _ _ hadm ↦ errG_le_εS hadm
  refine doomSpec_of fun C hst hcard stk R ↦ ?_
  exact ⟨ty2Inner4Spec (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay
    (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay isB2 virtFn aIn yIn
    (fun q ↦ viewInner4At lyL lyP isB2 c' h vk accWords (stk q)) R
    hst hcard hSP.lay hSL.lay ha
    (hg 1 gTau (by unfold grpEps epsS gTau; norm_num))
    (hg 2 gZero (by unfold grpEps epsS gZero; norm_num))
    (hg 2 gGamma (by unfold grpEps epsS gGamma; norm_num))
    (hg 2 gWire (by unfold grpEps epsS gWire; norm_num))
    (by simpa using hg 1 gKappa (by unfold grpEps epsS gKappa; norm_num))
    errG_gT_44_le_εS⟩

/-- **Deployed S-level `DoomSpec` of `ty2Inner4Prog`** for BOTH `b = 1` (`isB2 = false`, Step-2
`Leaf4 + Leaf4`) and `b = 2` (`isB2 = true`, Steps-3..15 `Pure4 + Leaf4`)! -/
theorem ty2Inner4_doomSpec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (isB2 : Bool) (c' h vk : Digest) (accWords : List FK)
    (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) (ha : aIn.length = phiVarsBoth) :
    Lvm6.DoomSpec (ty2Inner4Prog tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 virtFn aIn yIn)
      (TGoodPure4 isB2 c' h vk accWords aIn yIn)
      (fun out q ↦ Ty2ClaimsAt virtFn out (viewInner4At layLeaf4 layPure4 isB2 c' h vk accWords q)) :=
  ty2Inner4_doomSpec_at layLeaf4 layPure4 hSL hSP isB2 c' h vk accWords virtFn aIn yIn ha

/-- **Mode dispatch summary (`ty2_mode_dispatch`)**:
* `b = 1` (`isB2 = false`): `TGoodPure4` gives `WiringRelE tiLeaf4` on Copy 0 AND `WiringRelE tiLeaf4` on Copy 1;
* `b = 2` (`isB2 = true`): `TGoodPure4` gives `WiringRelE tiPure4` on Copy 0, `WiringRelE tiLeaf4` on Copy 1,
  AND `phiBothE tiPure4 tiLeaf4 aIn = yIn`! -/
theorem ty2_mode_dispatch_at (lyL lyP : Lay) (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) :
    (TGoodPure4At lyL lyP false c' h vk accWords aIn yIn q →
      WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (viewInner4At lyL lyP false c' h vk accWords q 0) ∧
      WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (viewInner4At lyL lyP false c' h vk accWords q 1)) ∧
    (TGoodPure4At lyL lyP true c' h vk accWords aIn yIn q →
      WiringRelE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (viewInner4At lyL lyP true c' h vk accWords q 0) ∧
      WiringRelE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (viewInner4At lyL lyP true c' h vk accWords q 1) ∧
      phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay aIn = yIn) := by
  refine ⟨fun h1 ↦ ⟨h1.1, h1.2.1⟩, fun h2 ↦ ⟨h2.1, h2.2.1, h2.2.2⟩⟩

theorem ty2_mode_dispatch (c' h vk : Digest) (accWords : List FK)
    (aIn : List E2) (yIn : E2) (q : Stack) :
    (TGoodPure4 false c' h vk accWords aIn yIn q →
      WiringRelE tiLeaf4.Q tiLeaf4.lay (viewInner4At layLeaf4 layPure4 false c' h vk accWords q 0) ∧
      WiringRelE tiLeaf4.Q tiLeaf4.lay (viewInner4At layLeaf4 layPure4 false c' h vk accWords q 1)) ∧
    (TGoodPure4 true c' h vk accWords aIn yIn q →
      WiringRelE tiPure4.Q tiPure4.lay (viewInner4At layLeaf4 layPure4 true c' h vk accWords q 0) ∧
      WiringRelE tiLeaf4.Q tiLeaf4.lay (viewInner4At layLeaf4 layPure4 true c' h vk accWords q 1) ∧
      phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay aIn = yIn) :=
  ty2_mode_dispatch_at layLeaf4 layPure4 c' h vk accWords aIn yIn q

end Lvm6.Inner4Ary.Ty2

/-! ## 5. Top-Level Milestone B3-4a Umbrella Export (`Lvm6.Inner4Ary.b3_4a_all_verified`) -/

namespace Lvm6.Inner4Ary

/-- **Top-level Milestone B3-4a kernel-verified umbrella theorem** bundling all 4 `VInner4`
soundness modules (`Lvm6Inner4Phases`, `Lvm6Inner4Link4Sound`, `Lvm6Inner4SpD8Sound`,
`Lvm6Inner4Ty2Sound`), with ZERO `sorry`, ZERO `axiom`, standard axioms ONLY, and ZERO
legacy 3-level imports (`PT-28` Scalpels #1 & #2)! -/
theorem b3_4a_all_verified :
    -- Module 1 (`Lvm6Inner4Phases`): 3-mode `FInner4` refinement to ideal `progInner4`
    (∀ (Φ : Phases.Inner4Phases) (fLeaf : Hdr4 → Phases.VF4 Bool) (fPure : Bool → Hdr4 → Phases.VF4 Bool),
      (∀ x, Phases.Twin4 Eq (Phases.progInner4 Φ 0 x) (fLeaf x)) →
      (∀ x, Phases.Twin4 Eq (Phases.progInner4 Φ 1 x) (fPure false x)) →
      (∀ x, Phases.Twin4 Eq (Phases.progInner4 Φ 2 x) (fPure true x)) →
      ∀ (L : RecursionFast.Log) (vk c : RecursionFast.Digest) (π : RecursionFast.Proof),
        ¬ FullBad4 L →
        (VInner4Fast (guardGate4 (Phases.FInner4 fLeaf fPure)) vk c π).runLog L = some true →
        Asm.StaticOkLeaf4 ∧ Asm.StaticOkPure4 ∧
        Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true ∧
        hdrOkWith4 RecursionFast.leafStmt RecursionFast.nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
        (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
        ∃ nsFin, Phases.Acc4Bound L π nsFin ∧ π.size ≤ nsFin.off ∧
          Lvm6.V.replay (Phases.progInner4 Φ (Lvm.u64At π 8) (Phases.hdr4OfProof π))
            (Phases.valsOfNV4 π nsFin.acc) = true) ∧
    -- Module 2 (`Lvm6Inner4Link4Sound`): 4-ary `128 B` node reconstruction + `plans4_hdr_entries` + `ChildOk4` -> `accWith`
    (2 ≤ planLeaf4_t8.length ∧ planLeaf4_t8.getD 0 default = ⟨.q0, 7⟩ ∧
      planLeaf4_t8.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 43⟩ ∧
      2 ≤ planPure4_t7.length ∧ planPure4_t7.getD 0 default = ⟨.q0, 7⟩ ∧
      planPure4_t7.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩) ∧
    (∀ (F : ByteArray → List NV4 → Bool) (P : List Lvm6.Q.PE6) (isPure : Bool)
        (vk c : RecursionFast.Digest) (tr : RecursionFast.Trace) (σ : RecursionFast.Sig),
      Link4.ChildOk4 F P isPure vk c tr σ →
      Lvm.T.accWith vk ⟨Link4.reassemble4 P tr, tr, σ⟩
        (fun _ => VInner4Fast F vk c (Link4.reassemble4 P tr)) = true) ∧
    -- Module 3 (`Lvm6Inner4SpD8Sound`): `S = 3, D = 8` + 2-half `ksLinkG6_2` `SGoodInner4` doom soundness + noCommit
    (∀ isB2 : Bool,
      Lvm6.DoomSpec (SpD8.spongePhaseInner4 isB2) (SpD8.SGoodInner4 isB2)
        (fun out q ↦ SpD8.SpongeClaimsD8 12 25 (SpD8.spOf4 q) (SpD8.yOf4 q) out.1 ∧
          SpD8.KsClaimsInner4 (SpD8.spOf4 q) (fun i l ↦ SpD8.yOf4 q l i) (SpD8.mOf4 q) (SpD8.xOf4 q)
            (out.2.kchal.drop 12) out.2.shift out.2.vals)) ∧
    (∀ isB2 : Bool, Lvm6.Stmt.noCommit (SpD8.spongePhaseInner4 isB2)) ∧
    -- Module 4 (`Lvm6Inner4Ty2Sound`): 2-child `ty6_2` + 44-var `Φ_both` accumulator doom soundness
    (Asm.StaticOkLeaf4 → Asm.StaticOkPure4 →
      ∀ (isB2 : Bool) (c' h vk : RecursionFast.Digest) (accWords : List Lvm.FK)
        (virtFn : List LeanVM.Parameters.E2 → LeanVM.Parameters.E2)
        (aIn : List LeanVM.Parameters.E2) (yIn : LeanVM.Parameters.E2),
      aIn.length = Ty2.phiVarsBoth →
      Lvm6.DoomSpec
        (Ty2.ty2Inner4Prog Asm.tiPure4.Q Asm.tiPure4.lay Asm.tiLeaf4.Q Asm.tiLeaf4.lay isB2 virtFn aIn yIn)
        (Ty2.TGoodPure4 isB2 c' h vk accWords aIn yIn)
        (fun out q ↦ Ty2.Ty2ClaimsAt virtFn out (Ty2.viewInner4At Asm.layLeaf4 Asm.layPure4 isB2 c' h vk accWords q))) :=
  ⟨fun _ _ _ hL hS2 hR _ _ _ _ hb hacc ↦ Phases.VInner4Fast_refines hL hS2 hR hb hacc,
   Link4.plans4_hdr_entries,
   fun _ _ _ _ _ _ _ h ↦ Link4.accWith_VInner4Fast_of_childOk4 h,
   fun isB2 ↦ SpD8.spongePhaseInner4_doomSpec isB2,
   fun isB2 ↦ SpD8.spongePhaseInner4_noCommit isB2,
   fun hSL hSP isB2 c' h vk accWords virtFn aIn yIn ha ↦
     Ty2.ty2Inner4_doomSpec hSL hSP isB2 c' h vk accWords virtFn aIn yIn ha⟩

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

theorem comBOpt_lt {t u i : ℕ} (h : comBOpt t u = some i) : i < 2 ^ 20 := by
  unfold comBOpt at h
  cases hcp : comPage t (u / 64) with
  | none => simp [hcp] at h
  | some d =>
    simp only [hcp] at h
    split_ifs at h with hd
    have hi := Option.some.inj h; omega

theorem vB_lt {w i : ℕ} (h : vB w = some i) : i < 2 ^ 20 := by
  unfold vB at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  · have hi := Option.some.inj h; omega
  · have hi := Option.some.inj h; omega
  · have hi := Option.some.inj h; omega
  · have hi := Option.some.inj h; omega
  · cases hr : rowMapB (w % 2 ^ 12) with
    | none => rw [hr] at h; cases h
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      have hrLt : r < 3712 := rowMapB_lt hr
      omega
  · exact comBOpt_lt h
  · exact comBOpt_lt h
  · have hi := Option.some.inj h; omega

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

/-! ## Folded 21-round wiring over `Q0 ⊕ Q1` -/

/-- **Folded 21-variable wiring summand**:
`eq([t_x], 0) · wireGES(Q0, rx, pt) + eq([t_x], 1) · wireGES(Q1, rx, pt)` on `pt ∈ E2^21`. -/
def wireGTwo21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 pt : List E2) : E2 :=
  eqAtF [rx2.getD xVars 0] 0 * wireGES (Ty.entsE Q0 lay0) xVars (Ty.zwE (zz 0)) γ (rx2.take xVars) pt +
  eqAtF [rx2.getD xVars 0] 1 * wireGES (Ty.entsE Q1 lay1) xVars (Ty.zwE (zz 1)) γ (rx2.take xVars) pt

theorem polyLEF_wireGTwo21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2 (pre ++ x :: post) :=
  PolyLEF.add
    (PolyLEF.const_mul (polyLEF_wireGES _ _ _ _ _ pre post) _)
    (PolyLEF.const_mul (polyLEF_wireGES _ _ _ _ _ pre post) _)

theorem valsES_split21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx2 : List E2) (hrx : rx2.length = xVars2) :
    Ty.mleXE rx2 (colQ2 Q0 lay0 Q1 lay1 zz k) =
      eqAtF [rx2.getD xVars 0] 0 * valsES (Ty.entsE Q0 lay0) (Ty.zwE (zz 0)) (rx2.take xVars) k +
      eqAtF [rx2.getD xVars 0] 1 * valsES (Ty.entsE Q1 lay1) (Ty.zwE (zz 1)) (rx2.take xVars) k := by
  have hfit0 := Ty.entsE_fit Q0 lay0 h0
  have hfit1 := Ty.entsE_fit Q1 lay1 h1
  have hpx : 0 < 2 ^ xVars := Nat.two_pow_pos _
  have htl : (rx2.take xVars).length = xVars := by simp [hrx, xVars2]
  have hsp : rx2 = rx2.take xVars ++ [rx2.getD xVars 0] := by
    rw [List.getD_eq_getElem _ _ (by rw [hrx, xVars2]; omega)]
    conv_lhs => rw [← List.take_append_drop xVars rx2]
    congr 1
    rw [List.drop_eq_getElem_cons (by rw [hrx, xVars2]; omega), List.drop_eq_nil_of_le (by rw [hrx, xVars2])]
  have heq0 : ∀ x < 2 ^ xVars, eqAtF rx2 x = eqAtF (rx2.take xVars) x * eqAtF [rx2.getD xVars 0] 0 := fun x hx ↦ by
    conv_lhs => rw [hsp]
    rw [eqAtF_append, eqAtF_mod (rx2.take xVars), htl, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
  have heq1 : ∀ x < 2 ^ xVars, eqAtF rx2 (x + 2 ^ xVars) = eqAtF (rx2.take xVars) x * eqAtF [rx2.getD xVars 0] 1 :=
    fun x hx ↦ by
      conv_lhs => rw [hsp]
      rw [eqAtF_append, eqAtF_mod (rx2.take xVars), htl, Nat.add_mod_right, Nat.mod_eq_of_lt hx,
        Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx, zero_add]
  have hR : Ty.mleXE rx2 (colQ2 Q0 lay0 Q1 lay1 zz k) =
      eqAtF [rx2.getD xVars 0] 0 * (∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q0 lay0 (zz 0) k x) +
      eqAtF [rx2.getD xVars 0] 1 * (∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q1 lay1 (zz 1) k x) := by
    rw [Ty.mleXE, hrx, xVars2, pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx', heq0 x hx']
      simp only [qAt, layAt, ↓reduceIte]; ring
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, add_comm (2 ^ xVars) x, Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx', zero_add,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx', heq1 x hx']
      simp only [qAt, layAt, one_ne_zero, ↓reduceIte]; ring
  have hcol0 : ∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q0 lay0 (zz 0) k x =
      valsES (Ty.entsE Q0 lay0) (Ty.zwE (zz 0)) (rx2.take xVars) k := by
    rw [valsES, ← Ty.sum_slot_collapseE (Ty.entsE Q0 lay0) (2 ^ xVars) (fun e he ↦ (hfit0 e he).2.1)
      (fun e ↦ Ty.inOE k e.o) (fun x ↦ eqAtF (rx2.take xVars) x)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Ty.colE_sum Q0 lay0 (zz 0) hk x]; rfl
  have hcol1 : ∑ x ∈ range (2 ^ xVars), eqAtF (rx2.take xVars) x * Ty.colE Q1 lay1 (zz 1) k x =
      valsES (Ty.entsE Q1 lay1) (Ty.zwE (zz 1)) (rx2.take xVars) k := by
    rw [valsES, ← Ty.sum_slot_collapseE (Ty.entsE Q1 lay1) (2 ^ xVars) (fun e he ↦ (hfit1 e he).2.1)
      (fun e ↦ Ty.inOE k e.o) (fun x ↦ eqAtF (rx2.take xVars) x)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Ty.colE_sum Q1 lay1 (zz 1) hk x]; rfl
  rw [hR, hcol0, hcol1]

/-- **Start identity of the 21-round folded wiring sumcheck**: the `2^21` cube sum equals `wBatchE γ (vals3Q2 ...)`. -/
theorem wire_nil_Two21 (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (γ : E2)
    {rx2 : List E2} (hrx : rx2.length = xVars2) :
    tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2) [] =
      Ty.wBatchE γ (vals3Q2 Q0 lay0 Q1 lay1 zz rx2) := by
  have htl : (rx2.take xVars).length = xVars := by simp [hrx, xVars2]
  rw [tCubeSumF_nil]
  simp only [wireGTwo21, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← tCubeSumF_nil yVars (wireGES (Ty.entsE Q0 lay0) xVars (Ty.zwE (zz 0)) γ (rx2.take xVars)),
      ← tCubeSumF_nil yVars (wireGES (Ty.entsE Q1 lay1) xVars (Ty.zwE (zz 1)) γ (rx2.take xVars)),
      wire_nil_ES _ _ _ _ _ (Ty.entsE_fit Q0 lay0 h0) htl,
      wire_nil_ES _ _ _ _ _ (Ty.entsE_fit Q1 lay1 h1) htl]
  simp only [Ty.wBatchE_eq, vals3Q2, vals3ES, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 0 < 3) rx2 hrx,
      valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 1 < 3) rx2 hrx,
      valsES_split21 Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 2 < 3) rx2 hrx]
  simp only [List.getD_eq_getElem?_getD]
  ring

/-- **Single-circuit `wireMES` equals `phiG4E`** directly at `(rx, ry)`. -/
theorem wireMES_single_eq_phiG4E (Q : Program) (lay : Lay) (γ : E2) (rx ry : List E2) :
    wireMES (Ty.entsE Q lay) xVars γ rx ry = phiG4E Q lay γ (rx ++ ry) := by
  have hvs := wireMES_vs (Ty.entsE Q lay) xVars (Ty.entsE_o Q lay) γ rx ry
    ((List.range 4).map fun o ↦ matMleES (Ty.entsE Q lay) xVars o (rx ++ ry))
    (fun o ho ↦ by simp [List.getD_eq_getElem?_getD, ho])
  rw [hvs, Ty.wGE_eq, ← sum_matMleE_eq_phiG4E Q lay γ (rx ++ ry)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' : w < 4 := by simpa [Ty.selBitsE] using Finset.mem_range.mp hw
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw',
    Option.map_some, Option.getD_some, matMleES, Ty.matMleE, cE]

/-- **Folded 21-round deferred wiring check algebra** (no `t_y`, no `vs`/`κ`, no `d⁻¹`). -/
theorem wireCheckTwo21_phiG4E (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (zz : ℕ → ℕ → FK) (γ : E2) (rx2 ry : List E2) :
    wireGTwo21 Q0 lay0 Q1 lay1 zz γ rx2 ry =
      (eqAtF [rx2.getD xVars 0] 0 * phiG4E Q0 lay0 γ (rx2.take xVars ++ ry)) * Ty.mleYE ry (Ty.zwE (zz 0)) +
      (eqAtF [rx2.getD xVars 0] 1 * phiG4E Q1 lay1 γ (rx2.take xVars ++ ry)) * Ty.mleYE ry (Ty.zwE (zz 1)) := by
  unfold wireGTwo21 wireGES
  rw [wireMES_single_eq_phiG4E Q0 lay0, wireMES_single_eq_phiG4E Q1 lay1]
  ring

/-! ## The 21-round wiring sumcheck program and spec -/

/-- **The folded 21-round wiring over `Q0 ⊕ Q1` without its final check**: `γ`, 21 plain rounds,
and `E(1)` merged `W` scalar claim `wEval`. Returns `(γ, (r_y, end value), wEval)`. -/
def wireSumQ2B (v : List E2) : VerifierProgram (E2 × (List E2 × E2) × E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (Ty.wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Read >>= fun wEval ↦ pure (γ, rf, wEval)

section Phase

variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)

/-- The end claim of the 21-round folded wiring sumcheck over `Q0 ⊕ Q1` for a candidate. -/
def WireEndQ2B (γ : E2) (rx2 ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2 ry

/-- **The 21-round folded wiring sumcheck over `Q0 ⊕ Q1`**: from doom of "the three values are true at `r_x ‖ t_x`"
to doom of "the end value is the folded summand at `(r_x ‖ t_x, r_y)`"; lead `0`. -/
noncomputable def wireSumSpecQ2B (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1)
    (hγ : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax) (hw : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax) (hT : T ≤ εmax)
    (rx2 v : List E2) :
    Spec (wireSumQ2B v)
      (fun h ↦ rx2.length = xVars2 ∧ v.length = 3 ∧ Doomed C (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 ∧ R q) h)
      (fun w h ↦ w.2.1.1.length = yVars ∧
        Doomed C (fun q ↦ WireEndQ2B Q0 lay0 Q1 lay1 zq w.1 rx2 w.2.1.1 w.2.1.2 q ∧ R q) h) εmax 0 T := by
  exact if hz : rx2.length = xVars2 ∧ v.length = 3 then by
    unfold wireSumQ2B
    refine ((doomE2SampleSpec (T := 0) hst hcard (fun q ↦ v = vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 ∧ R q)
      (fun γ q ↦ Ty.wBatchE γ v =
        tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2) [] ∧ R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR : R q
        · have hne : v ≠ vals3Q2 Q0 lay0 Q1 lay1 (zq q) rx2 := fun h ↦ hq ⟨h, hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, ?_⟩).trans
            (Ty.gamma_escapeE (by norm_num) hz.2 (by simp [vals3Q2]) hne)
          rw [h.2.1, wire_nil_Two21 Q0 lay0 Q1 lay1 h0 h1 _ _ hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T := 0) hst hcard R
      (Fm := fun q acc ↦ tCubeSumF yVars (wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2) acc)
      (tCubeSumF_plainFamily yVars 2 _ fun q pre post ↦ polyLEF_wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2 pre post)
      (count := 3) (by norm_num) (by norm_num) (g := gWire) (by norm_num) hw yVars [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry : rf.1.length = yVars then
      ((e2ReadSpec hst (fun q ↦ rf.2 = tCubeSumF yVars
          (wireGTwo21 Q0 lay0 Q1 lay1 (zq q) γ rx2) ([] ++ rf.1) ∧ R q)
          hT).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun wEval ↦
      (Spec.ret (Post := fun w h ↦ w.2.1.1.length = yVars ∧
          Doomed C (fun q ↦ WireEndQ2B Q0 lay0 Q1 lay1 zq w.1 rx2 w.2.1.1 w.2.1.2 q ∧ R q) h) (γ, rf, wEval)).mono
        (fun _ hp ↦ ⟨hry, Doomed.mono hp fun q ⟨hE, hR⟩ ↦
          ⟨by rw [List.nil_append, tCubeSumF_full _ _ hry]; exact hE, hR⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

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

theorem jointV_lt {w i : ℕ} (h : jointV w = some i) : i < 2 ^ 20 := by
  have ht (idx : ℕ) : target idx ≤ 452 := by
    unfold target source
    split <;> omega
  have hy (x : ℕ) : outputRow x < 3328 := by
    have := ht (x / 2048 * 512 + x % 2048 - 1536)
    unfold outputRow
    split <;> omega
  have hx (x : ℕ) : xIndex (target x) < 1024 := by
    have := ht x
    unfold xIndex
    split <;> omega
  unfold jointV at h
  split_ifs at h
  · have := Option.some.inj h; omega
  · unfold yAddr at h
    dsimp only at h
    split at h <;> try contradiction
    have := Option.some.inj h; have := hy (w % 4096); omega
  · unfold xAddr at h
    split at h <;> try contradiction
    have := Option.some.inj h; have := hx (w % 1024); omega
  · exact vB_lt h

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

/-- Candidate `M_32 = 21` `GF(2^32)` stack extracted from `Column 21`. -/
def qOfCol (q : Column 21) : Lvm6.Stack := fun n ↦ q.values.getD n 0

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

/-- Copy `t`'s typed words on a `Column 21` candidate through the unified `Pure4`-shaped `viewB`. -/
def zzB (q : Column 21) (t : ℕ) : ℕ → FK :=
  if t = 0 then zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q))
  else zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q))

/-- Constant `.ks` contribution on inactive `Y` rows (`rowMapB = none`, `zeroKeccakOut`). -/
def ksConstSumE (Ti : TInst6) (ry : List E2) : E2 :=
  regSumT Ti (· == .ks) (fun y ↦ algebraMap K E2 (NodeB.jointConst (Ti.ksW y))) ry

/-- Total stack-independent virtual contribution weighted by `(c0, c1)` (public + `one` + `ksConstB`). -/
def virtB (ry : List E2) (c0 c1 : E2) : E2 :=
  c0 * (virtE Ti0 pwA ry + ksConstSumE Ti0 ry) +
  c1 * (virtE Ti1 pwB ry + ksConstSumE Ti1 ry)

/-- What the typed phase of shape B hands on: `r_y` (21), folded copy weights `(c0, c1)`,
the algebraically recovered non-`W`/non-const region total (`[rv0]`), and the merged `W` scalar `wEval` (`E(1)`). -/
structure OutB where
  /-- The 21-coordinate wiring point `r_y`. -/
  ry : List E2
  /-- Copy-0 (`Pure4`) folded wiring weight `eq([t_x], 0) · phiG4E(Q0, γ, r_x ++ r_y)`. -/
  c0 : E2
  /-- Copy-1 (`Leaf4`) folded wiring weight `eq([t_x], 1) · phiG4E(Q1, γ, r_x ++ r_y)`. -/
  c1 : E2
  /-- The algebraically recovered sum of the four `vB`-relocated regions (`com`, `sflat`, `sigma`, `ks`). -/
  rv : List E2
  /-- The merged `W` (24-plane) contribution claim at `(r_y, c0, c1)` (`E(1)`). -/
  wEval : E2

/-- **The Step-16 `1-SP` typed phase** (folded 21-rd `Pure4 ⊕ Leaf4`, `W` `E(1)` merged, 44-var `Φ_both` acc check). -/
noncomputable def typedProgB (acc : List E2 × E2) : VerifierProgram OutB :=
  zeroProgQ2 >>= fun z ↦
    wireSumQ2B z.2 >>= fun w ↦
      accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc >>= fun _ ↦
        let rx := z.1.take xVars
        let tx := z.1.getD xVars 0
        let ry := w.2.1.1
        let c0 := eqAtF [tx] 0 * phiG4E Ti0.Q Ti0.lay w.1 (rx ++ ry)
        let c1 := eqAtF [tx] 1 * phiG4E Ti1.Q Ti1.lay w.1 (rx ++ ry)
        let virt := virtB Ti0 Ti1 pwA pwB ry c0 c1
        let wEval := w.2.2
        let rv0 := w.2.1.2 + virt + wEval
        pure ⟨ry, c0, c1, [rv0], wEval⟩

/-! ## The relation and the conclusion -/

/-- **Shape B's typed relation**: Copy 0 (`Pure4`) wiring AND Copy 1 (`Leaf4`) wiring on `viewB`. -/
def TGoodB (q : Column 21) : Prop :=
  WiringRelE Ti0.Q Ti0.lay (zzB Ti0 Ti1 pwA pwB q 0) ∧
    WiringRelE Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB q 1)

/-- The region sum of source `s`, weighted by folded copy weights `(c0, c1)` (`Ti0` + `Ti1`). -/
def regB (s : YSrc) (ry : List E2) (c0 c1 : E2) (q : Column 21) : E2 :=
  c0 * regSumT Ti0 (· == s) (Ty.zwE (zzB Ti0 Ti1 pwA pwB q 0)) ry +
    c1 * regSumT Ti1 (· == s) (Ty.zwE (zzB Ti0 Ti1 pwA pwB q 1)) ry

/-- The folded 21-round wiring equation uses this exact sum of committed sources (non-`W` + `W` + `ksConstB`). -/
def RegsB (ry : List E2) (c0 c1 : E2) (rv : List E2) (wEval : E2) (q : Column 21) : Prop :=
  sumF rv + wEval + (c0 * ksConstSumE Ti0 ry + c1 * ksConstSumE Ti1 ry) =
    regB Ti0 Ti1 pwA pwB .com ry c0 c1 q + regB Ti0 Ti1 pwA pwB .sflat ry c0 c1 q +
    regB Ti0 Ti1 pwA pwB .sigma ry c0 c1 q + regB Ti0 Ti1 pwA pwB .ks ry c0 c1 q

/-- The committed region total + `W` scalar contribution holds. -/
def OutTrueB (out : OutB) (q : Column 21) : Prop :=
  RegsB Ti0 Ti1 pwA pwB out.ry out.c0 out.c1 out.rv out.wEval q

/-- **The typed errors of shape B**: `tau`, `zero`, `gamma`, `wire`. -/
structure TErrsB (L₀ : ℕ) (εmax T : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax
  tLe : T ≤ εmax

/-! ## Algebra: `mleYE` of `zViewOf4` and deferred end check -/

/-- Exact region partition of `mleYE ry (zwE (zViewOf4 Ti pw q))` for any `Ti.Ok`. -/
theorem mleYE_zViewOf4 (Ti : TInst6) (pw : ℕ → FK) (hTi : Ti.Ok) (q : Lvm6.Stack)
    {ry : List E2} (hry : ry.length = yVars) :
    mleYE ry (Ty.zwE (zViewOf4 Ti pw q)) =
      regSumT Ti (· == .com) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      regSumT Ti (· == .sflat) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      regSumT Ti (· == .sigma) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      regSumT Ti (· == .ks) (Ty.zwE (zViewOf4 Ti pw q)) ry +
      virtE Ti pw ry := by
  obtain ⟨hP, hfit⟩ := Ty.yregs_pairwise Ti hTi
  rw [mleYE, hry,
    Ty.sum_regionsW (2 ^ yVars) _ hP hfit (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y)
      (fun y hy ↦ by simp only [Ty.zwE, zViewOf4, Ty.src?_eq, ysrcL_none hy, Ty.kG_zero, mul_zero]),
    ← Ty.regSumW_sources Ti (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y)]
  have hc : ∀ (s : YSrc) (f : ℕ → E2),
      (∀ y, Ti.src? y = some s → f y = eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) →
      regSumW Ti (· == s) f = regSumW Ti (· == s) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) :=
    fun s f hf ↦ Ty.regSumW_congr Ti (· == s) fun reg hreg hS i hi ↦ by
      rw [hf _ (by rw [Ty.src?_mem Ti hTi hreg hi]; simpa using hS)]
  have hv : virtE Ti pw ry =
      regSumW Ti (· == .pub) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) +
      regSumW Ti (· == .qlt) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) +
      regSumW Ti (· == .one) (fun y ↦ eqAtF ry y * Ty.zwE (zViewOf4 Ti pw q) y) := by
    unfold virtE regSumT
    have hp := hc .pub (fun y ↦ eqAtF ry y * Lvm6.Mb.kG (pw y)) fun y hy ↦ by simp [Ty.zwE, zViewOf4, hy]
    have hqlt := hc .qlt (fun y ↦ eqAtF ry y * Lvm6.Mb.kG (Ti.qltV y)) fun y hy ↦ by simp [Ty.zwE, zViewOf4, hy]
    have ho := hc .one (fun y ↦ eqAtF ry y * 1) fun y hy ↦ by
      have hz1 : Ty.zwE (zViewOf4 Ti pw q) y = 1 := by unfold Ty.zwE zViewOf4; rw [hy]; exact Ty.kG_one
      rw [hz1]
    rw [hp, hqlt, ho]
  unfold regSumT
  rw [hv]

/-- **The folded 21-round deferred check's value is the end claim's** when `RegsB` holds. -/
theorem endValue_B (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (γ : E2) (rx2 ry : List E2) (rv : List E2) (wEval : E2)
    (hry : ry.length = yVars) (q : Column 21)
    (hR : RegsB Ti0 Ti1 pwA pwB ry
      (eqAtF [rx2.getD xVars 0] 0 * phiG4E Ti0.Q Ti0.lay γ (rx2.take xVars ++ ry))
      (eqAtF [rx2.getD xVars 0] 1 * phiG4E Ti1.Q Ti1.lay γ (rx2.take xVars ++ ry))
      rv wEval q) :
    wireGTwo21 Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB q) γ rx2 ry =
      sumF rv + wEval +
        virtB Ti0 Ti1 pwA pwB ry
          (eqAtF [rx2.getD xVars 0] 0 * phiG4E Ti0.Q Ti0.lay γ (rx2.take xVars ++ ry))
          (eqAtF [rx2.getD xVars 0] 1 * phiG4E Ti1.Q Ti1.lay γ (rx2.take xVars ++ ry)) := by
  rw [wireCheckTwo21_phiG4E Ti0.Q Ti0.lay Ti1.Q Ti1.lay _ γ rx2 ry]
  have z0 : zzB Ti0 Ti1 pwA pwB q 0 = zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)) := rfl
  have z1 : zzB Ti0 Ti1 pwA pwB q 1 = zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)) := rfl
  have e0 := mleYE_zViewOf4 Ti0 pwA hTi0 (NodeB.Typed.view (qOfCol q)) hry
  have e1 := mleYE_zViewOf4 Ti1 pwB hTi1 (NodeB.Typed.view (qOfCol q)) hry
  unfold RegsB regB at hR
  rw [z0, z1, e0, e1]
  rw [z0, z1] at hR
  unfold virtB
  have hchar : ∀ a : E2, a + a = 0 := CharTwo.add_self_eq_zero
  set c0 := eqAtF [rx2.getD xVars 0] 0 * phiG4E Ti0.Q Ti0.lay γ (rx2.take xVars ++ ry)
  set c1 := eqAtF [rx2.getD xVars 0] 1 * phiG4E Ti1.Q Ti1.lay γ (rx2.take xVars ++ ry)
  have h1 :
      c0 * (regSumT Ti0 (· == .com) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
            regSumT Ti0 (· == .sflat) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
            regSumT Ti0 (· == .sigma) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
            regSumT Ti0 (· == .ks) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
            virtE Ti0 pwA ry) +
      c1 * (regSumT Ti1 (· == .com) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry +
            regSumT Ti1 (· == .sflat) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry +
            regSumT Ti1 (· == .sigma) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry +
            regSumT Ti1 (· == .ks) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry +
            virtE Ti1 pwB ry) =
      (c0 * regSumT Ti0 (· == .com) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
       c1 * regSumT Ti1 (· == .com) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry +
       (c0 * regSumT Ti0 (· == .sflat) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .sflat) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry) +
       (c0 * regSumT Ti0 (· == .sigma) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .sigma) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry) +
       (c0 * regSumT Ti0 (· == .ks) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.Typed.view (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .ks) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.Typed.view (qOfCol q)))) ry)) +
      (c0 * virtE Ti0 pwA ry + c1 * virtE Ti1 pwB ry) := by ring
  rw [h1, ← hR]
  ring

/-! ## The composed spec -/

section Spec

variable (acc : List E2 × E2) {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 21 → Prop)

open Classical in
/-- **The Step-16 `1-SP` typed phase on a fixed candidate set (`Φ_both`, 21-rd wiring, `W` `E(1)` merged).** -/
noncomputable def typedSpecInB (S : Set (Column 21)) (hS : S.ncard ≤ L₀)
    (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (_hacc : acc.1.length = phiVarsBoth)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TGoodB Ti0 Ti1 pwA pwB q ∧ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
      εmax 0 0 := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  have hcard : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).ncard ≤ L₀ := fun _ ↦ hS
  unfold typedProgB
  refine ((zeroSpecQ2 (C := fun _ ↦ S) (T := 0) Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB)
      (fun q ↦ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) hst hcard herr.tau herr.zero zero_le).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦
      ⟨wiringRel_of_zeroOnQ2 Ti0.Q Ti0.lay Ti1.Q Ti1.lay hTi0.1 hTi1.1 _ hq.1, hq.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  refine ((wireSumSpecQ2B (C := fun _ ↦ S) (T := 0) Ti0.Q Ti0.lay Ti1.Q Ti1.lay (zzB Ti0 Ti1 pwA pwB)
      (fun q ↦ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) hst hcard hTi0.1 hTi1.1 herr.gamma herr.wire zero_le z.1 z.2).mono
    (fun _ hp ↦ ⟨hz'.1, hz'.2, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' hp.1) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  set ry := w.2.1.1 with hry_def
  set rx := z.1.take xVars with hrx_def
  set tx := z.1.getD xVars 0 with htx_def
  let c0 := eqAtF [tx] 0 * phiG4E Ti0.Q Ti0.lay w.1 (rx ++ ry)
  let c1 := eqAtF [tx] 1 * phiG4E Ti1.Q Ti1.lay w.1 (rx ++ ry)
  let virt := virtB Ti0 Ti1 pwA pwB ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  let M : List Ev → Prop := fun h ↦
    Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB ⟨ry, c0, c1, [rv0], wEval⟩ q ∧ R q) h
  refine ((accSpecBoth (Q0 := Ti0.Q) (lay0 := Ti0.lay) (Q1 := Ti1.Q) (lay1 := Ti1.lay) (acc := acc) M).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  · by_cases hg : AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc
    · refine .inr (Doomed.mono hp.2 fun q ⟨hR, hRq⟩ ↦ ⟨?_, hRq, hg⟩)
      unfold WireEndQ2B
      have hrv : sumF [rv0] + wEval + virt = w.2.1.2 := by
        simp only [sumF, List.foldl_cons, List.foldl_nil, zero_add, rv0]
        rw [add_assoc (w.2.1.2 + virt), CharTwo.add_self_eq_zero, add_zero, add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
      rw [← hrv]
      exact (endValue_B Ti0 Ti1 pwA pwB hTi0 hTi1 w.1 z.1 ry [rv0] wEval hw' q hR).symm
    · exact .inl hg
  exact (Spec.ret (Post := fun out h ↦ out.ry.length = yVars ∧
      Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
    (⟨ry, c0, c1, [rv0], wEval⟩ : OutB)).mono
    (fun _ hp ↦ ⟨hw', hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The Step-16 `1-SP` typed phase, generic in the candidate sets.** -/
noncomputable def typedSpecGB (C : List Ev → Set (Column 21)) (G : List Ev → Prop)
    (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok) (hacc : acc.1.length = phiVarsBoth)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hc : ∀ h, (C h).ncard ≤ L₀)
    (herr : TErrsB L₀ εmax T) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ G h ∧ (∃ W, firstWord h = some W) ∧
        Doomed C (fun q ↦ TGoodB Ti0 Ti1 pwA pwB q ∧ R q ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed C (fun q ↦ OutTrueB Ti0 Ti1 pwA pwB out q ∧ R q) h)
      εmax 0 0 :=
  (Lvm.M3.Spec.glue (ι := {S : Set (Column 21) // S.ncard ≤ L₀})
      (fun h ↦ ⟨C h, hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInB Ti0 Ti1 pwA pwB acc R S.1 S.2 hTi0 hTi1 hacc herr).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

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

/-- `M_K = 20` `K`-stack weight of optional `Pure4` virtual word `o` via `jointV` relocation. -/
def wtB (o : Option ℕ) (X : List E2) : E2 := (o.bind jointV).elim 0 fun i ↦ eqAtF X i

/-- **A region claim of shape B (`20` `K`-vars)**: Copy 0 (`Ti0`) + Copy 1 (`Ti1`), weighted by `(c0, c1)`. -/
def regClaimB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦
    c0 * regSumT Ti0 (· == s) (fun y ↦ wtB (pW Ti0 s y) X) ry +
    c1 * regSumT Ti1 (· == s) (fun y ↦ wtB (pW Ti1 s y) X) ry, v)

/-- The single combined committed non-`W`/non-const region claim on `20` `K`-vars (`com + sflat + sigma + ks`). -/
def regionTotalB (Ti0 Ti1 : TInst6) (ry : List E2) (c0 c1 v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ (regClaimB Ti0 Ti1 .com ry c0 c1 0).1 X + (regClaimB Ti0 Ti1 .sflat ry c0 c1 0).1 X +
    (regClaimB Ti0 Ti1 .sigma ry c0 c1 0).1 X + (regClaimB Ti0 Ti1 .ks ry c0 c1 0).1 X, v)

/-- **The shape-B typed stack claim on `M_32 = 21` `GF(2^32)`-vars**: `liftTower` of `regionTotalB`. -/
noncomputable def claimsOnStackB (Ti0 Ti1 : TInst6) (out : OutB) : List Lvm6.StackClaim6 :=
  [liftTower (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv))]

/-! ## Merged `W` (`23` bit planes at `q32[127*2^14..]`) Direct-Frobenius weight on `M_32 = 21` -/

/-- Per-plane weight of `W` (`0..10` Copy 0 `wChunks0`, `11..22` Copy 1 `wChunks1`, `23..31` zero). -/
def wPlaneWt {F : Type} [Field F] (ry : List F) (c0 c1 : F) (b : ℕ) : F :=
  if b < 11 then c0 * eqAtF (ry.drop 14) (NodeB.wChunks0.getD b 0)
  else if b < 23 then c1 * eqAtF (ry.drop 14) (NodeB.wChunks1.getD (b - 11) 0)
  else 0

/-- True merged `W` contribution directly on `q32` (`127 * 2^14 + u`, `u < 2^14`) at `(ry, c0, c1)`. -/
def wBitTrue (q32 : Lvm6.Stack) (ry : List E2) (c0 c1 : E2) : E2 :=
  c0 * (∑ idx ∈ range 11, eqAtF (ry.drop 14) (NodeB.wChunks0.getD idx 0) *
    ∑ u ∈ range (2 ^ 14), eqAtF (ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u)) +
  c1 * (∑ idx ∈ range 12, eqAtF (ry.drop 14) (NodeB.wChunks1.getD idx 0) *
    ∑ u ∈ range (2 ^ 14), eqAtF (ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u))

/-- Direct-Frobenius conjugate `k : Fin 32` stack weight of merged `W` (`21` vars, `127 * 2^14 + u`). -/
noncomputable def wFrobWtB (out : OutB) (k : Fin 32) (X : List E2) : E2 :=
  (∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (wPlaneWt out.ry out.c0 out.c1 b.1)) *
    Lvm6.eqPt (List.ofFn (fun i : Fin 14 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 127 7) X

theorem isMA_wFrobWtB (out : OutB) (k : Fin 32) : IsMA 21 (wFrobWtB out k) :=
  (isMA_eqPt _ 21).smul _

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

/-! ## Direct `W` soundness on `Subfield32.low`-valued `q32` (`21` vars) -/

private theorem sum_range_mul (a b : ℕ) (g : ℕ → E2) :
    ∑ y ∈ range (a * b), g y = ∑ h ∈ range a, ∑ u ∈ range b, g (h * b + u) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem list_sum_map_range (n : ℕ) (f : ℕ → E2) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ]

/-- Direct identity: `algebraMap K E2 (wBit32 q32 j u) = bitOf32 (q32 (127 * 2^14 + u)) ⟨j, hj⟩`. -/
theorem wBit32_eq_bitOf32 (q32 : Lvm6.Stack) {j u : ℕ} (hj : j < 32) :
    algebraMap K E2 (NodeB.wBit32 q32 j u) =
      Lvm6.Ring32.bitOf32 (q32 (127 * 2 ^ 14 + u)) ⟨j, hj⟩ := by
  unfold NodeB.wBit32 Lvm6.Ring32.bitOf32
  have hlane : (K.lane (q32 (127 * 2 ^ 14 + u))).toNat = (q32 (127 * 2 ^ 14 + u)).toBitVec.toNat := rfl
  rw [hlane]
  split_ifs <;> simp

/-- **Exact Direct-Frobenius soundness of merged `W`** (`24` bit planes) on any `Subfield32.low`-valued `q32`:
the Frobenius trace of the 32 conjugate `wFrobWtB` evaluations equals `wBitTrue`. -/
theorem wFrobWtB_sum (out : OutB) (hry : 14 ≤ out.ry.length) (q32 : Lvm6.Stack)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), wFrobWtB out k (Lvm6.boolPt 21 idx) * Lvm6.Ring.ofK2 (q32 idx)) =
    wBitTrue q32 out.ry out.c0 out.c1 := by
  let pt0 : List E2 := out.ry.take 14 ++ bitsF 127 7
  have hpt14 : List.ofFn (fun i : Fin 14 ↦ out.ry.getD i.1 0) = out.ry.take 14 := by
    apply List.ext_getElem (by simp [hry])
    intro i hi _
    simp only [List.getElem_ofFn, List.getElem_take]
    exact List.getD_eq_getElem _ _ (by simp at hi; omega)
  have hptLen : pt0.length = 21 := by simp [pt0, hry]
  let W : Fin 32 → ℕ → E2 := fun b idx ↦ wPlaneWt out.ry out.c0 out.c1 b.1 * Lvm6.eqPt pt0 (Lvm6.boolPt 21 idx)
  have heqK : ∀ (k : Fin 32) (idx : ℕ),
      Lvm6.eqPt (List.ofFn (fun i : Fin 14 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 127 7)
          (Lvm6.boolPt 21 idx) =
        invFrobE2 k.1 (Lvm6.eqPt pt0 (Lvm6.boolPt 21 idx)) := by
    intro k idx
    have hptK : List.ofFn (fun i : Fin 14 ↦ invFrobE2 k.1 (out.ry.getD i.1 0)) ++ bitsF 127 7 =
        pt0.map (invFrobE2 k.1) := by
      simp only [pt0, List.map_append, ← hpt14, List.map_ofFn]
      congr 1
      have hbf : ∀ n m, (bitsF n m : List E2).map (invFrobE2 k.1) = bitsF n m := by
        intro n m
        induction m generalizing n with
        | zero => rfl
        | succ m ih =>
          simp only [bitsF, List.map_cons, ih]
          congr 1
          split_ifs <;> simp [Lvm6.Tower32.invFrobE2_one, invFrobE2_zero]
      exact (hbf 127 7).symm
    have hptKLen : (pt0.map (invFrobE2 k.1)).length = 21 := by simp [hptLen]
    rw [hptK, show (21 : ℕ) = (pt0.map (invFrobE2 k.1)).length from hptKLen.symm, Lvm6.K.eqPt_boolPt,
      show (pt0.map (invFrobE2 k.1)).length = pt0.length by simp, Lvm6.K.eqPt_boolPt, invFrobE2_eqAtF]
  have hwt : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      wFrobWtB out k (Lvm6.boolPt 21 idx) = ∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (W b idx.1) := by
    intro k idx
    unfold wFrobWtB
    rw [heqK k idx.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [W]
    rw [invFrobE2_mul]; ring
  have hL : ∑ k : Fin 32, frobE2 k.1
        (∑ idx : Fin (2 ^ 21), wFrobWtB out k (Lvm6.boolPt 21 idx) * Lvm6.Ring.ofK2 (q32 idx)) =
      ∑ idx : Fin (2 ^ 21), ∑ b : Fin 32, W b idx.1 * Lvm6.Ring32.bitOf32 (q32 idx.1) b := by
    rw [sum_bitOf32_eq_frob32 21 q32 (fun x ↦ hlow x.1 x.2) W]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1) (Finset.sum_congr rfl fun idx _ ↦ ?_)
    rw [hwt k idx]
  rw [hL, Finset.sum_comm]
  have hplane : ∀ b : Fin 32,
      ∑ idx : Fin (2 ^ 21), Lvm6.eqPt pt0 (Lvm6.boolPt 21 idx) * Lvm6.Ring32.bitOf32 (q32 idx) b =
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 b.1 u) := by
    intro b
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ Lvm6.eqPt pt0 (Lvm6.boolPt 21 x) * Lvm6.Ring32.bitOf32 (q32 x) b),
      show (2 : ℕ) ^ 21 = 128 * 2 ^ 14 by norm_num, sum_range_mul 128 (2 ^ 14)]
    rw [Finset.sum_eq_single 127]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
      have heq : Lvm6.eqPt pt0 (Lvm6.boolPt 21 (127 * 2 ^ 14 + u)) = eqAtF (out.ry.take 14) u := by
        rw [show (21 : ℕ) = pt0.length from hptLen.symm, Lvm6.K.eqPt_boolPt]
        dsimp only [pt0]
        rw [eqAtF_append, eqAtF_mod (out.ry.take 14), List.length_take, Nat.min_eq_left hry,
          show (127 * 2 ^ 14 + u) % 2 ^ 14 = u by omega,
          show (127 * 2 ^ 14 + u) / 2 ^ 14 = 127 by omega,
          eqAtF_bitsF_lt (by norm_num : 127 < 2 ^ 7) (by norm_num : 127 < 2 ^ 7)]
        simp
      rw [heq, wBit32_eq_bitOf32 q32 b.2]
    · intro h hh hne
      have hh' : h < 128 := Finset.mem_range.mp hh
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
      have heq : Lvm6.eqPt pt0 (Lvm6.boolPt 21 (h * 2 ^ 14 + u)) = 0 := by
        rw [show (21 : ℕ) = pt0.length from hptLen.symm, Lvm6.K.eqPt_boolPt]
        dsimp only [pt0]
        rw [eqAtF_append, List.length_take, Nat.min_eq_left hry,
          show (h * 2 ^ 14 + u) / 2 ^ 14 = h by omega,
          eqAtF_bitsF_lt (by norm_num : 127 < 2 ^ 7) (by omega : h < 2 ^ 7),
          ite_eq_right hne, mul_zero]
      rw [heq, zero_mul]
    · intro h127; exact absurd (Finset.mem_range.mpr (by norm_num : 127 < 128)) h127
  have hsumB : ∑ b : Fin 32, ∑ idx : Fin (2 ^ 21), W b idx.1 * Lvm6.Ring32.bitOf32 (q32 idx.1) b =
      ∑ b ∈ range 32, wPlaneWt out.ry out.c0 out.c1 b *
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 b u) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [W]
    simp_rw [mul_assoc, ← Finset.mul_sum, hplane b]
  rw [hsumB, show (32 : ℕ) = (11 + 12) + 9 from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have hz9 : ∑ j ∈ range 9, wPlaneWt out.ry out.c0 out.c1 (11 + 12 + j) *
      ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u *
        algebraMap K E2 (NodeB.wBit32 q32 (11 + 12 + j) u) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [wPlaneWt, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [hz9, add_zero]
  unfold wBitTrue
  rw [Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (Finset.sum_congr rfl fun j hj ↦ ?_)
  · have hj' := Finset.mem_range.mp hj
    rw [wPlaneWt, ite_eq_left hj']; ring
  · have hj' := Finset.mem_range.mp hj
    rw [wPlaneWt, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]; ring

/-! ## The cube sum of `wtB` on the `M_K = 20` unpacked `K`-stack -/

/-- **The cube sum of one weight**: `wtB o` against the `M_K = 20` `K`-stack reads `(o.bind jointV).elim 0 q`. -/
theorem sum_wtB_vB {μ : ℕ} (hμ : 20 ≤ μ) (o : Option ℕ) (q : Lvm6.Stack) :
    ∑ x ∈ range (2 ^ μ), wtB o (bitsF x μ) * algebraMap K E2 (q x) =
      algebraMap K E2 ((o.bind jointV).elim 0 q) := by
  unfold wtB
  cases ho : o with
  | none => simp
  | some n =>
    simp only [Option.bind_some]
    cases hv : jointV n with
    | none => simp
    | some i =>
      have hi : i < 2 ^ μ := lt_of_lt_of_le (NodeB.jointV_lt hv) (Nat.pow_le_pow_right (by norm_num) hμ)
      simp only [Option.elim]
      rw [Finset.sum_eq_single i]
      · rw [eqAtF_bitsF_lt hi hi, ite_eq_left rfl, one_mul]
      · intro x hx hne
        rw [eqAtF_bitsF_lt (Finset.mem_range.mp hx) hi, ite_eq_right (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-! ## Region claims on `20` `K`-vars -/

theorem holds_regClaimB_vB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 20 (regClaimB Ti0 Ti1 s ry c0 c1 v) q ↔
      c0 * regSumT Ti0 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti0 s y).bind jointV).elim 0 q)) ry +
      c1 * regSumT Ti1 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti1 s y).bind jointV).elim 0 q)) ry = v := by
  unfold Lvm6.StackClaim6.Holds regClaimB
  refine Eq.congr_left ?_
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun x ↦
    (c0 * regSumT Ti0 (· == s) (fun y ↦ wtB (pW Ti0 s y) (Lvm6.boolPt 20 x)) ry +
     c1 * regSumT Ti1 (· == s) (fun y ↦ wtB (pW Ti1 s y) (Lvm6.boolPt 20 x)) ry) *
    algebraMap K E2 (q x)) (2 ^ 20)]
  simp only [boolPt_eq_bitsF, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (c0 * ·) ?_
    simp only [regSumT, regSumW_mul]
    rw [sum_regSumW]
    refine regSumW_congr Ti0 _ fun reg _ _ i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_wtB_vB le_rfl]
  · refine congrArg (c1 * ·) ?_
    simp only [regSumT, regSumW_mul]
    rw [sum_regSumW]
    refine regSumW_congr Ti1 _ fun reg _ _ i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_wtB_vB le_rfl]

private theorem regSumW_filter_eq {α : Type} [AddCommMonoid α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) :
    regSumW Ti S f = ((Ti.lay.yregs.filter fun r ↦ S r.src).map fun r ↦
      ((List.range (2 ^ r.log)).map fun i ↦ f (r.base + i)).sum).sum := by
  unfold regSumW
  induction Ti.lay.yregs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases S r.src <;> simp [ih]

private theorem regSumW_add (Ti : TInst6) (S : YSrc → Bool) (f g : ℕ → E2) :
    regSumW Ti S (fun y ↦ f y + g y) = regSumW Ti S f + regSumW Ti S g := by
  have hmap : ∀ {α : Type} (l : List α) (a b : α → E2),
      (l.map fun x ↦ a x + b x).sum = (l.map a).sum + (l.map b).sum := by
    intro α l a b
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  unfold regSumW
  rw [← hmap]
  refine congrArg List.sum (List.map_congr_left fun reg _ ↦ ?_)
  split_ifs
  · exact hmap _ _ _
  · simp

/-- Copy 0's `W` contribution (`wChunks0`, 11 planes `0..10`) in terms of `NodeB.wBit32`. -/
private theorem regSumT_com_wViewB_0 (Ti0 : TInst6) (hB0 : RegBoundsOkB 0 Ti0) (out : OutB)
    (hry : out.ry.length = yVars) (q32 : Lvm6.Stack) :
    regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (wViewB q32 (Ti0.comW y))) out.ry =
      ∑ idx ∈ range 11, eqAtF (out.ry.drop 14) (NodeB.wChunks0.getD idx 0) *
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u) := by
  have hry14 : 14 ≤ out.ry.length := by rw [hry]; simp [yVars]
  have hr_split : ∀ c < 32, ∀ u < 2 ^ 14,
      eqAtF out.ry (c * 2 ^ 14 + u) = eqAtF (out.ry.take 14) u * eqAtF (out.ry.drop 14) c := fun c _ u hu ↦ by
    conv_lhs => rw [← List.take_append_drop 14 out.ry]
    rw [eqAtF_append, eqAtF_mod (out.ry.take 14), List.length_take, Nat.min_eq_left hry14,
      show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega, show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega]
  unfold regSumT
  rw [regSumW_filter_eq, hB0.comFilter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
  rw [list_sum_map_range, show 2 ^ 19 = 32 * 2 ^ 14 by norm_num, sum_range_mul 32 (2 ^ 14)]
  have hslot : ∀ c ∈ range 32,
      ∑ u ∈ range (2 ^ 14), eqAtF out.ry (c * 2 ^ 14 + u) *
          algebraMap K E2 (wViewB q32 (Ti0.comW (c * 2 ^ 14 + u))) =
        (NodeB.wSlot0 c).elim 0 fun idx ↦ eqAtF (out.ry.drop 14) c *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u) :=
    fun c hc ↦ by
      have hc' : c < 32 := Finset.mem_range.mp hc
      have hinner : ∀ u ∈ range (2 ^ 14),
          eqAtF out.ry (c * 2 ^ 14 + u) * algebraMap K E2 (wViewB q32 (Ti0.comW (c * 2 ^ 14 + u))) =
          (NodeB.wSlot0 c).elim 0 fun idx ↦
            eqAtF (out.ry.drop 14) c *
              (eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u)) := by
        intro u hu
        have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
        have hy : c * 2 ^ 14 + u < 2 ^ 19 := by omega
        rw [hB0.comW_eq _ hy, hr_split c hc' u hu']
        simp only [↓reduceIte]
        unfold wViewB
        have hbd : 1 * 2 ^ 19 ≤ 1 * 2 ^ 19 + (c * 2 ^ 14 + u) ∧
            1 * 2 ^ 19 + (c * 2 ^ 14 + u) < 2 * 2 ^ 19 := by omega
        simp only [hbd, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
          show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega, show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega]
        cases hs : NodeB.wSlot0 c with
        | none => simp
        | some idx => simp only [Option.elim_some]; ring
      rw [Finset.sum_congr rfl hinner]
      cases hs : NodeB.wSlot0 c with
      | none => simp
      | some idx => simp only [Option.elim_some, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hslot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, NodeB.wSlot0, NodeB.wChunks0,
    Option.elim_none, Option.elim_some, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- Copy 1's `W` contribution (`wChunks1`, 12 planes `11..22`) in terms of `NodeB.wBit32`. -/
private theorem regSumT_com_wViewB_1 (Ti1 : TInst6) (hB1 : RegBoundsOkB 1 Ti1) (out : OutB)
    (hry : out.ry.length = yVars) (q32 : Lvm6.Stack) :
    regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (wViewB q32 (Ti1.comW y))) out.ry =
      ∑ idx ∈ range 12, eqAtF (out.ry.drop 14) (NodeB.wChunks1.getD idx 0) *
        ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u) := by
  have hry14 : 14 ≤ out.ry.length := by rw [hry]; simp [yVars]
  have hr_split : ∀ c < 32, ∀ u < 2 ^ 14,
      eqAtF out.ry (c * 2 ^ 14 + u) = eqAtF (out.ry.take 14) u * eqAtF (out.ry.drop 14) c := fun c _ u hu ↦ by
    conv_lhs => rw [← List.take_append_drop 14 out.ry]
    rw [eqAtF_append, eqAtF_mod (out.ry.take 14), List.length_take, Nat.min_eq_left hry14,
      show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega, show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega]
  unfold regSumT
  rw [regSumW_filter_eq, hB1.comFilter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
  rw [list_sum_map_range, show 2 ^ 19 = 32 * 2 ^ 14 by norm_num, sum_range_mul 32 (2 ^ 14)]
  have hslot : ∀ c ∈ range 32,
      ∑ u ∈ range (2 ^ 14), eqAtF out.ry (c * 2 ^ 14 + u) *
          algebraMap K E2 (wViewB q32 (Ti1.comW (c * 2 ^ 14 + u))) =
        (NodeB.wSlot1 c).elim 0 fun idx ↦ eqAtF (out.ry.drop 14) c *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u) :=
    fun c hc ↦ by
      have hc' : c < 32 := Finset.mem_range.mp hc
      have hinner : ∀ u ∈ range (2 ^ 14),
          eqAtF out.ry (c * 2 ^ 14 + u) * algebraMap K E2 (wViewB q32 (Ti1.comW (c * 2 ^ 14 + u))) =
          (NodeB.wSlot1 c).elim 0 fun idx ↦
            eqAtF (out.ry.drop 14) c *
              (eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u)) := by
        intro u hu
        have hu' : u < 2 ^ 14 := Finset.mem_range.mp hu
        have hy : c * 2 ^ 14 + u < 2 ^ 19 := by omega
        rw [hB1.comW_eq _ hy, hr_split c hc' u hu']
        simp only [Nat.one_ne_zero, ↓reduceIte]
        unfold wViewB
        have hnb0 : ¬ (1 * 2 ^ 19 ≤ 2 * 2 ^ 19 + (c * 2 ^ 14 + u) ∧
            2 * 2 ^ 19 + (c * 2 ^ 14 + u) < 2 * 2 ^ 19) := by omega
        have hbd1 : 2 * 2 ^ 19 ≤ 2 * 2 ^ 19 + (c * 2 ^ 14 + u) ∧
            2 * 2 ^ 19 + (c * 2 ^ 14 + u) < 3 * 2 ^ 19 := by omega
        simp only [hnb0, hbd1, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
          show (c * 2 ^ 14 + u) / 2 ^ 14 = c by omega, show (c * 2 ^ 14 + u) % 2 ^ 14 = u by omega]
        cases hs : NodeB.wSlot1 c with
        | none => simp
        | some idx => simp only [Option.elim_some]; ring
      rw [Finset.sum_congr rfl hinner]
      cases hs : NodeB.wSlot1 c with
      | none => simp
      | some idx => simp only [Option.elim_some, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hslot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, NodeB.wSlot1, NodeB.wChunks1,
    Option.elim_none, Option.elim_some, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-! ## `NodeB.Typed.view` agreement on `colOf 21 q32` -/

theorem qOfCol_colOf_lt (q32 : Lvm6.Stack) {x : ℕ} (hx : x < 2 ^ 21) :
    qOfCol (colOf 21 q32) x = q32 x :=
  colOf_getD q32 hx

private theorem unpackStack32_congr {s₁ s₂ : Lvm6.Stack} (h : ∀ i < 2 ^ 21, s₁ i = s₂ i)
    {w : ℕ} (hw : w < 2 ^ 20) : unpackStack32 s₁ w = unpackStack32 s₂ w := by
  unfold unpackStack32
  rw [h (2 * w) (by omega), h (2 * w + 1) (by omega)]

private theorem elim_congr {o : Option ℕ} {f g : ℕ → K} (h : ∀ i, o = some i → f i = g i) :
    o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact h i rfl

theorem viewB_qOfCol_nonSP (q32 : Lvm6.Stack) {w : ℕ} (hsp : 75 * 2 ^ 12 ≤ w) :
    NodeB.Typed.view (qOfCol (colOf 21 q32)) w = NodeB.Typed.view q32 w := by
  rw [jointView_eq_add _ hsp, jointView_eq_add _ hsp]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · exact elim_congr fun i hv ↦ unpackStack32_congr (fun j hj ↦ qOfCol_colOf_lt q32 hj) (NodeB.jointV_lt hv)
  · unfold wViewB
    split_ifs with h1 h2
    · refine elim_congr fun idx _ ↦ ?_
      unfold NodeB.wBit32
      have hlt : 127 * 2 ^ 14 + (w - 1 * 2 ^ 19) % 2 ^ 14 < 2 ^ 21 := by
        have := Nat.mod_lt (w - 1 * 2 ^ 19) (show 0 < 2 ^ 14 by norm_num); omega
      rw [qOfCol_colOf_lt q32 hlt]
    · refine elim_congr fun idx _ ↦ ?_
      unfold NodeB.wBit32
      have hlt : 127 * 2 ^ 14 + (w - 2 * 2 ^ 19) % 2 ^ 14 < 2 ^ 21 := by
        have := Nat.mod_lt (w - 2 * 2 ^ 19) (show 0 < 2 ^ 14 by norm_num); omega
      rw [qOfCol_colOf_lt q32 hlt]
    · rfl

/-! ## All the typed claims (`M_32 = 21` via `liftTower`) -/

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK)

/-- Copy `t`'s `zwE` at a region word of source `s ∈ {com, ks, sflat, sigma}` equals `NodeB.Typed.view` at `pW`. -/
theorem zwE_viewB_eq (q32 : Lvm6.Stack) (Ti : TInst6) (pw : ℕ → FK) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) {y : ℕ} (hy : Ti.src? y = some s) :
    Ty.zwE (zViewOf4 Ti pw (NodeB.Typed.view (qOfCol (colOf 21 q32)))) y =
      (pW Ti s y).elim 0 fun w ↦ algebraMap K E2 (NodeB.Typed.view (qOfCol (colOf 21 q32)) w) := by
  unfold Ty.zwE zViewOf4 pW
  rcases hs with rfl | rfl | rfl | rfl <;> simp only [hy]
  · exact kG_ofBF64 _
  · exact kG_ofBF64 _
  · split_ifs
    · exact kG_ofBF64 _
    · exact kG_zero
  · exact kG_ofBF64 _

/-- **Non-`W` lifted region claim + merged `W` scalar equality imply `RegsB`** on `q32`. -/
theorem holds_regionTotalB_and_wBit (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok)
    (hB0 : RegBoundsOkB 0 Ti0) (hB1 : RegBoundsOkB 1 Ti1)
    (out : OutB) (hry : out.ry.length = yVars) (q32 : Lvm6.Stack)
    (hreg : Lvm6.StackClaim6.Holds 21 (liftTower (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv))) q32)
    (hw : wBitTrue q32 out.ry out.c0 out.c1 = out.wEval) :
    RegsB Ti0 Ti1 pwA pwB out.ry out.c0 out.c1 out.rv out.wEval (colOf 21 q32) := by
  set q := unpackStack32 q32
  have hreg20 : Lvm6.StackClaim6.Holds 20 (regionTotalB Ti0 Ti1 out.ry out.c0 out.c1 (sumF out.rv)) q :=
    (liftTower_holds_iff 20 _ q32).mp hreg
  have part_vB (s : YSrc) :
      ∑ x : Fin (2 ^ 20), (regClaimB Ti0 Ti1 s out.ry out.c0 out.c1 0).1 (Lvm6.boolPt 20 x) * algebraMap K E2 (q x) =
        out.c0 * regSumT Ti0 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti0 s y).bind jointV).elim 0 q)) out.ry +
        out.c1 * regSumT Ti1 (· == s) (fun y ↦ algebraMap K E2 (((pW Ti1 s y).bind jointV).elim 0 q)) out.ry :=
    (holds_regClaimB_vB Ti0 Ti1 s out.ry out.c0 out.c1 _ q).mpr rfl
  have hreg_copy : ∀ (Ti : TInst6) (pw : ℕ → FK) (hTi : Ti.Ok) (s : YSrc)
      (_ : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma),
      regSumT Ti (· == s) (Ty.zwE (zViewOf4 Ti pw (NodeB.Typed.view (qOfCol (colOf 21 q32))))) out.ry =
        regSumT Ti (· == s) (fun y ↦ (pW Ti s y).elim 0 fun w ↦ algebraMap K E2 (NodeB.Typed.view (qOfCol (colOf 21 q32)) w)) out.ry :=
    fun Ti pw hTi s hs ↦ by
      unfold regSumT
      refine regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_
      have hS' : reg.src = s := by simpa using hS
      exact congrArg (eqAtF out.ry (reg.base + i) * ·)
        (zwE_viewB_eq q32 Ti pw s hs (by rw [src?_mem Ti hTi hreg hi, hS']))
  have hsflat : regB Ti0 Ti1 pwA pwB .sflat out.ry out.c0 out.c1 (colOf 21 q32) =
      out.c0 * regSumT Ti0 (· == .sflat) (fun y ↦ algebraMap K E2 (((pW Ti0 .sflat y).bind jointV).elim 0 q)) out.ry +
      out.c1 * regSumT Ti1 (· == .sflat) (fun y ↦ algebraMap K E2 (((pW Ti1 .sflat y).bind jointV).elim 0 q)) out.ry := by
    unfold regB zzB
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .sflat (by simp), hreg_copy Ti1 pwB hTi1 .sflat (by simp)]
    refine congrArg₂ (· + ·) (congrArg (out.c0 * ·) ?_) (congrArg (out.c1 * ·) ?_)
    · unfold regSumT
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      dsimp only [pW]
      split_ifs with hlt
      · obtain ⟨hsp, hnc, hny⟩ := hB0.sflatW_ok reg hr hS i hi hlt
        simp only [Option.elim_some, Option.bind_some]
        rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp,
          wViewB_eq_zero_of_not_com q32 hnc, jointConst_eq_zero_of_not_Y hny, add_zero, add_zero]
      · simp
    · unfold regSumT
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      dsimp only [pW]
      split_ifs with hlt
      · obtain ⟨hsp, hnc, hny⟩ := hB1.sflatW_ok reg hr hS i hi hlt
        simp only [Option.elim_some, Option.bind_some]
        rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp,
          wViewB_eq_zero_of_not_com q32 hnc, jointConst_eq_zero_of_not_Y hny, add_zero, add_zero]
      · simp
  have hsigma : regB Ti0 Ti1 pwA pwB .sigma out.ry out.c0 out.c1 (colOf 21 q32) =
      out.c0 * regSumT Ti0 (· == .sigma) (fun y ↦ algebraMap K E2 (((pW Ti0 .sigma y).bind jointV).elim 0 q)) out.ry +
      out.c1 * regSumT Ti1 (· == .sigma) (fun y ↦ algebraMap K E2 (((pW Ti1 .sigma y).bind jointV).elim 0 q)) out.ry := by
    unfold regB zzB
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .sigma (by simp), hreg_copy Ti1 pwB hTi1 .sigma (by simp)]
    refine congrArg₂ (· + ·) (congrArg (out.c0 * ·) ?_) (congrArg (out.c1 * ·) ?_)
    · unfold regSumT
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc, hny⟩ := hB0.sigmaW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp,
        wViewB_eq_zero_of_not_com q32 hnc, jointConst_eq_zero_of_not_Y hny, add_zero, add_zero]
    · unfold regSumT
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc, hny⟩ := hB1.sigmaW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp,
        wViewB_eq_zero_of_not_com q32 hnc, jointConst_eq_zero_of_not_Y hny, add_zero, add_zero]
  have hks : regB Ti0 Ti1 pwA pwB .ks out.ry out.c0 out.c1 (colOf 21 q32) =
      (out.c0 * regSumT Ti0 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti0 .ks y).bind jointV).elim 0 q)) out.ry +
       out.c1 * regSumT Ti1 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti1 .ks y).bind jointV).elim 0 q)) out.ry) +
      (out.c0 * ksConstSumE Ti0 out.ry + out.c1 * ksConstSumE Ti1 out.ry) := by
    unfold regB zzB ksConstSumE
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .ks (by simp), hreg_copy Ti1 pwB hTi1 .ks (by simp)]
    have h0 : regSumT Ti0 (· == .ks) (fun y ↦ (pW Ti0 .ks y).elim 0 fun w ↦ algebraMap K E2 (NodeB.Typed.view (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti0 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti0 .ks y).bind jointV).elim 0 q)) out.ry +
        regSumT Ti0 (· == .ks) (fun y ↦ algebraMap K E2 (jointConst (Ti0.ksW y))) out.ry := by
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc⟩ := hB0.ksW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp, wViewB_eq_zero_of_not_com q32 hnc, add_zero,
        map_add, mul_add]
    have h1 : regSumT Ti1 (· == .ks) (fun y ↦ (pW Ti1 .ks y).elim 0 fun w ↦ algebraMap K E2 (NodeB.Typed.view (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti1 (· == .ks) (fun y ↦ algebraMap K E2 (((pW Ti1 .ks y).bind jointV).elim 0 q)) out.ry +
        regSumT Ti1 (· == .ks) (fun y ↦ algebraMap K E2 (jointConst (Ti1.ksW y))) out.ry := by
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hnc⟩ := hB1.ksW_ok reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp, wViewB_eq_zero_of_not_com q32 hnc, add_zero,
        map_add, mul_add]
    rw [h0, h1]; ring
  have hcomBounds : ∀ (copy : ℕ) (Ti : TInst6) (hB : RegBoundsOkB copy Ti) (reg : YReg),
      reg ∈ Ti.lay.yregs → (reg.src == .com) = true → ∀ i < 2 ^ reg.log,
      75 * 2 ^ 12 ≤ Ti.comW (reg.base + i) ∧
      ¬ (96 * 2 ^ 12 ≤ Ti.comW (reg.base + i) ∧ Ti.comW (reg.base + i) < 121 * 2 ^ 12) := by
    intro copy Ti hB reg hreg hS i hi
    have hmem : reg ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .com) := List.mem_filter.mpr ⟨hreg, hS⟩
    rw [hB.comFilter, List.mem_singleton] at hmem
    subst hmem
    dsimp only at hi ⊢
    rw [hB.comW_eq _ (by omega)]
    split_ifs <;> omega
  have hcom : regB Ti0 Ti1 pwA pwB .com out.ry out.c0 out.c1 (colOf 21 q32) =
      (out.c0 * regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti0 .com y).bind jointV).elim 0 q)) out.ry +
       out.c1 * regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti1 .com y).bind jointV).elim 0 q)) out.ry) +
      out.wEval := by
    unfold regB zzB
    simp only [↓reduceIte, Nat.one_ne_zero]
    rw [hreg_copy Ti0 pwA hTi0 .com (by simp), hreg_copy Ti1 pwB hTi1 .com (by simp), ← hw]
    unfold wBitTrue
    have h0 : regSumT Ti0 (· == .com) (fun y ↦ (pW Ti0 .com y).elim 0 fun w ↦ algebraMap K E2 (NodeB.Typed.view (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti0 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti0 .com y).bind jointV).elim 0 q)) out.ry +
        ∑ idx ∈ range 11, eqAtF (out.ry.drop 14) (NodeB.wChunks0.getD idx 0) *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 idx u) := by
      rw [← regSumT_com_wViewB_0 Ti0 hB0 out hry q32]
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti0 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hny⟩ := hcomBounds 0 Ti0 hB0 reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp, jointConst_eq_zero_of_not_Y hny, add_zero,
        map_add, mul_add]
    have h1 : regSumT Ti1 (· == .com) (fun y ↦ (pW Ti1 .com y).elim 0 fun w ↦ algebraMap K E2 (NodeB.Typed.view (qOfCol (colOf 21 q32)) w)) out.ry =
        regSumT Ti1 (· == .com) (fun y ↦ algebraMap K E2 (((pW Ti1 .com y).bind jointV).elim 0 q)) out.ry +
        ∑ idx ∈ range 12, eqAtF (out.ry.drop 14) (NodeB.wChunks1.getD idx 0) *
          ∑ u ∈ range (2 ^ 14), eqAtF (out.ry.take 14) u * algebraMap K E2 (NodeB.wBit32 q32 (11 + idx) u) := by
      rw [← regSumT_com_wViewB_1 Ti1 hB1 out hry q32]
      unfold regSumT; rw [← regSumW_add]
      refine regSumW_congr Ti1 _ fun reg hr hS i hi ↦ ?_
      obtain ⟨hsp, hny⟩ := hcomBounds 1 Ti1 hB1 reg hr hS i hi
      simp only [pW, Option.elim_some, Option.bind_some]
      rw [viewB_qOfCol_nonSP q32 hsp, jointView_eq_add q32 hsp, jointConst_eq_zero_of_not_Y hny, add_zero,
        map_add, mul_add]
    rw [h0, h1]; ring
  simp only [Lvm6.StackClaim6.Holds, regionTotalB, add_mul, Finset.sum_add_distrib] at hreg20
  rw [part_vB .com, part_vB .sflat, part_vB .sigma, part_vB .ks] at hreg20
  unfold RegsB
  rw [hsflat, hsigma, hks, hcom, ← hreg20]
  ring

/-! ## Multiaffinity -/

theorem isMA_wtB (ν : ℕ) (o : Option ℕ) : IsMA ν (wtB o) := by
  unfold wtB
  cases o.bind jointV with
  | none => exact isMA_const 0 ν
  | some i => exact isMA_eqAtF ν i

theorem isMA_regSumB (Ti : TInst6) (s : YSrc) (r : List E2) (ν : ℕ) :
    IsMA ν (fun X ↦ regSumT Ti (· == s) (fun y ↦ wtB (pW Ti s y) X) r) := by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s) = true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * wtB (pW Ti s (reg.base + i)) X).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regSumT, regSumW]
  by_cases hS : (reg.src == s) = true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * wtB (pW Ti s (reg.base + i)) X)
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_wtB ν _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]

theorem isMA_regClaimB (Ti0 Ti1 : TInst6) (s : YSrc) (ry : List E2) (c0 c1 v : E2) (ν : ℕ) :
    IsMA ν (regClaimB Ti0 Ti1 s ry c0 c1 v).1 :=
  IsMA.add (IsMA.smul c0 (isMA_regSumB Ti0 s ry ν))
    (IsMA.smul c1 (isMA_regSumB Ti1 s ry ν))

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

/-! ## Candidate column of a `GF(2^32)` stack `q32` (`M_32 = 21`) -/

/-- Candidate `Column 21` of a `GF(2^32)` stack `q32`. -/
def toColBS (q32 : Lvm6.Stack) : Column 21 := colOf 21 q32

theorem outTrue_of_claimsB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (hTi0 : Ti0.Ok) (hTi1 : Ti1.Ok)
    (hB0 : RegBoundsOkB 0 Ti0) (hB1 : RegBoundsOkB 1 Ti1) (out : OutB) (hry : out.ry.length = yVars)
    (q32 : Lvm6.Stack)
    (hw : wBitTrue q32 out.ry out.c0 out.c1 = out.wEval)
    (h : ∀ c ∈ claimsOnStackB Ti0 Ti1 out, Lvm6.StackClaim6.Holds 21 c q32) :
    OutTrueB Ti0 Ti1 pwA pwB out (toColBS q32) :=
  holds_regionTotalB_and_wBit Ti0 Ti1 pwA pwB hTi0 hTi1 hB0 hB1 out hry q32 (h _ List.mem_cons_self) hw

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

/-- **The typed relation of shape B on a `GF(2^32)` stack `q32`**: both copies' wiring relations and `Φ_both` acc true. -/
def TStackB (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2) (q32 : Lvm6.Stack) : Prop :=
  TGoodB Ti0 Ti1 pwA pwB (toColBS q32) ∧ AccOkBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc

section Spec

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

open Classical in
/-- The typed phase on one subsingleton candidate set of `GF(2^32)` stacks. -/
noncomputable def typedSpecOneB (hs : StaticB Ti0 Ti1 acc) (R : Lvm6.Stack → Prop)
    (S : Set Lvm6.Stack) (hS : S.Subsingleton) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ Doomed (fun _ ↦ S) (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ OutTrueB Ti0 Ti1 pwA pwB out (toColBS q32) ∧ R q32) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 21) := toColBS '' S
  let R' : Column 21 → Prop := fun p ↦ ∃ q32 ∈ S, toColBS q32 = p ∧ R q32
  have hfin : S'.Finite := (hS.image toColBS).finite
  have hcard : S'.ncard ≤ 1 := by
    have := hfin.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton).mpr (hS.image toColBS)
  refine (typedSpecInB Ti0 Ti1 pwA pwB acc R' S' hcard hs.ok0 hs.ok1 hs.accLen errsB_at).mono
    (fun h hp ↦ ⟨hp.1, fun p hp' hA ↦ ?_⟩)
    (fun out h hD ↦ ⟨hD.1, fun q32 hqS hq ↦ hD.2 (toColBS q32) ⟨q32, hqS, rfl⟩ ⟨hq.1, q32, hqS, rfl, hq.2⟩⟩)
    le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp.2 q' hq'S ⟨⟨by rw [hq'p]; exact hA.1, hA.2.2⟩, hRq'⟩

open Classical in
/-- **The typed phase of shape B at the `GF(2^32)` stack level**: on candidate sets fixed and subsingleton along `G`,
doom of `TStackB ∧ R` becomes doom of "`wBitTrue = out.wEval` ∧ `claimsOnStackB` hold ∧ R" with `out.ry.length = yVars`. -/
noncomputable def typedDoomB (hs : StaticB Ti0 Ti1 acc)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop)
    (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hsub : ∀ h, G h → (C h).Subsingleton)
    (hW : ∀ h, G h → ∃ W, firstWord h = some W) :
    Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ G h ∧ Doomed C (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧ Doomed C (fun q32 ↦ wBitTrue q32 out.ry out.c0 out.c1 = out.wEval ∧
        (∀ c ∈ claimsOnStackB Ti0 Ti1 out, Lvm6.StackClaim6.Holds 21 c q32) ∧ R q32) h)
      Lvm6.εI 0 0 := by
  let F : ∀ S : Set Lvm6.Stack, Spec (typedProgB Ti0 Ti1 pwA pwB acc)
      (fun h ↦ S.Subsingleton ∧ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ TStackB Ti0 Ti1 pwA pwB acc q32 ∧ R q32) h)
      (fun out h ↦ out.ry.length = yVars ∧
        Doomed (fun _ ↦ S) (fun q32 ↦ OutTrueB Ti0 Ti1 pwA pwB out (toColBS q32) ∧ R q32) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS : S.Subsingleton then (typedSpecOneB Ti0 Ti1 pwA pwB acc hs R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hS hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hW h hp.1, hp.2⟩)
    (fun out h hp ↦ ⟨hp.1, fun q32 hq hA ↦ hp.2 q32 hq
      ⟨outTrue_of_claimsB Ti0 Ti1 pwA pwB hs.ok0 hs.ok1 hs.bounds0 hs.bounds1 out hp.1 q32
        hA.1 hA.2.1, hA.2.2⟩⟩)
    le_rfl le_rfl le_rfl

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

/-! ## The operations -/

/-- The doubled zerocheck's operations. -/
def zeroOpsQ2 : List Op :=
  (List.replicate xVars2 gOps).flatten ++ ((List.replicate xVars2 (rdOps 3)).flatten ++ List.replicate 2 .rd)

/-- The folded 21-round wiring over `Q0 ⊕ Q1`'s operations: `G(2)` (`γ`), 21 plain rounds, `E(1)` (`wEval`). -/
def wireOpsQ2B : List Op :=
  gOps ++ ((List.replicate yVars (rdOps 3)).flatten ++ [.rd])

/-- The direct `Φ_both` accumulator check's operations: empty (pure deterministic check). -/
def accOpsBoth : List Op := []

/-- **The Step-16 `1-SP` typed phases' operations** (`subTB.typed`). -/
def typedOpsB : List Op :=
  zeroOpsQ2 ++ (wireOpsQ2B ++ accOpsBoth)

theorem typedOpsB_eq0 : typedOpsB = opsOf [] subTB.typed := by decide +kernel

theorem subTB_noLev : ∀ it ∈ subTB.typed, NoLev it = true := by decide +kernel

/-- **They are `subTB.typed`'s.** -/
theorem typedOpsB_eq (levs : List Lvm6.V.Lev) : typedOpsB = opsOf levs subTB.typed :=
  typedOpsB_eq0.trans (opsOf_noLev [] levs _ subTB_noLev)

/-! ## The phases -/

theorem fp_zeroProgQ2 : FollowsP (fun _ ↦ True) zeroProgQ2 zeroOpsQ2 := by
  unfold zeroProgQ2 zeroOpsQ2
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Samples gTau xVars2) (fun τ hτ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gZero 3 (by norm_num) (τ.map some) 0
  rw [List.length_map, hτ] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq (fp_e2Reads 2) (fun v _ ↦ FollowsP.bind_eq (fp_require _)
    (fun _ _ ↦ fp_ret (P := fun _ ↦ True) (rf.1, abc3 rf.2 v) trivial) rfl) (List.append_nil _)) rfl

theorem fp_wireSumQ2B (v : List E2) : FollowsP (fun _ ↦ True) (wireSumQ2B v) wireOpsQ2B := by
  unfold wireSumQ2B wireOpsQ2B
  refine FollowsP.bind_eq (Q := fun _ ↦ True) (fp_e2Sample gGamma) (fun γ _ ↦ ?_) rfl
  have hs := fp_sumcheckE2 gWire 3 (by norm_num) (List.replicate yVars none) (Lvm6.Ty.wBatchE γ v)
  rw [List.length_replicate] at hs
  exact FollowsP.bind_eq hs (fun rf _ ↦ FollowsP.bind_eq fp_e2Read
    (fun wEval _ ↦ fp_ret (P := fun _ ↦ True) (γ, rf, wEval) trivial) (List.append_nil _)) rfl

theorem follows_accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    Follows (accProgBoth Q0 lay0 Q1 lay1 acc) accOpsBoth := by
  unfold accProgBoth accOpsBoth
  exact (FollowsP.bind_eq (fp_require _) (fun _ _ ↦ fp_ret (P := fun _ ↦ True) () trivial) rfl).follows

theorem nc_accProgBoth (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (acc : List E2 × E2) :
    (accProgBoth Q0 lay0 Q1 lay1 acc).NoCommit := by
  unfold accProgBoth
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

variable (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (acc : List E2 × E2)

/-- **`typedProgB` follows `subTB.typed`.** -/
theorem typedProgB_fp :
    FollowsP (fun _ : OutB ↦ True) (typedProgB Ti0 Ti1 pwA pwB acc) typedOpsB := by
  unfold typedProgB typedOpsB
  refine FollowsP.bind_eq fp_zeroProgQ2 (fun z _ ↦ ?_) rfl
  refine FollowsP.bind_eq (fp_wireSumQ2B z.2) (fun w _ ↦ ?_) rfl
  have hacc := FollowsP.ofFollows (follows_accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc)
  generalize accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc = p at hacc ⊢
  refine FollowsP.bind_eq hacc (fun _ _ ↦ ?_) (List.append_nil _)
  exact fp_ret (P := fun _ : OutB ↦ True) _ trivial

theorem typedProgB_follows (levs : List Lvm6.V.Lev) :
    Follows (typedProgB Ti0 Ti1 pwA pwB acc) (opsOf levs subTB.typed) := by
  rw [← typedOpsB_eq levs]
  exact (typedProgB_fp Ti0 Ti1 pwA pwB acc).follows

theorem nc_zeroProgQ2 : zeroProgQ2.NoCommit := by
  unfold zeroProgQ2
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Samples _ _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Reads _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_require _) fun _ ↦ trivial

theorem nc_wireSumQ2B (v : List E2) : (wireSumQ2B v).NoCommit := by
  unfold wireSumQ2B
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_sumcheckE2 _ _ _ _) fun _ ↦
    Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦ trivial

theorem nc_typedProgB : (typedProgB Ti0 Ti1 pwA pwB acc).NoCommit := by
  unfold typedProgB
  refine Lvm6.Ty.nc_bind nc_zeroProgQ2 fun z ↦ Lvm6.Ty.nc_bind (nc_wireSumQ2B z.2) fun w ↦ ?_
  have hacc := nc_accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc
  generalize accProgBoth Ti0.Q Ti0.lay Ti1.Q Ti1.lay acc = p at hacc ⊢
  exact Lvm6.Ty.nc_bind hacc fun _ ↦ trivial

/-- **`typedProgB` commits nothing.** -/
theorem typedProgB_nc : Lvm6.Stmt.noCommit (typedProgB Ti0 Ti1 pwA pwB acc) :=
  fun _ _ hl ↦ (nc_typedProgB Ti0 Ti1 pwA pwB acc).reach_commits hl

/-! ## Multiaffinity (`M_32 = 21 = 20 + 1` via `liftTower_multiaffine 20`) -/

/-- **The typed stack claim of shape B is multiaffine on `M_32 = 21` vars.** -/
theorem typedProgB_ma :
    RetAll (fun o : OutB ↦ ∀ c ∈ claimsOnStackB Ti0 Ti1 o, c.Multiaffine 21) (typedProgB Ti0 Ti1 pwA pwB acc) := by
  unfold typedProgB
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  intro c hc
  simp only [claimsOnStackB, List.mem_singleton] at hc
  subst hc
  exact liftTower_multiaffine 20 _
    ((((isMA_regClaimB Ti0 Ti1 .com _ _ _ 0 20).add (isMA_regClaimB Ti0 Ti1 .sflat _ _ _ 0 20)).add
      (isMA_regClaimB Ti0 Ti1 .sigma _ _ _ 0 20) |>.add (isMA_regClaimB Ti0 Ti1 .ks _ _ _ 0 20)).multiaffine)

end Lvm6.PhB

end ScopeLvm6PhBSpecTyF

section ScopeLvm6NodeBGood
-- Shape B node relation `Good_B` (`1-SP` `T0-3L-S6D4`: `M_32 = 21` `GF(2^32)`-stack `q32`,
-- Copy 0 = `Pure4` (`tiPure4`) + Copy 1 = `Leaf4` (`tiLeaf4Copy1`), 44-var `Φ_both` acc check).




set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast LeanVM.Parameters LeanVM.Protocol Lvm Lvm.M3 Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)

/-- **The node relation of a Step-16 `1-SP` `GF(2^32)` stack `q32`** at parent header `x`:
`SGoodB q32` (`29/32` `SP-NO-SEG0` sponge), `TGoodB` (`Pure4 ⊕ Leaf4` wiring on `viewB`), and `AccOkBoth` (`Φ_both`). -/
def Good_B (x : Lvm6.Hdr) (q32 : Stack) : Prop :=
  SPB.SGoodB q32 ∧
    PhB.TGoodB tiPure4 tiLeaf4Copy1
      (PhB.pwAOf tiPure4 x) (PhB.pwBOf tiLeaf4Copy1 x) (PhB.toColBS q32) ∧
    PhB.AccOkBoth tiPure4.Q tiPure4.lay tiLeaf4Copy1.Q tiLeaf4Copy1.lay x.accIn

end Lvm6.NodeB

end ScopeLvm6NodeBGood
end BroadPackedBundle0266
