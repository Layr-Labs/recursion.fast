-- Clean `M_K = 20` (`M_32 = 21` `GF(2^32)` words) unified `Pure4`-shaped virtual view (`viewB q32`)
-- of a Step-16 `1-SP` stack `q32` (`SGoodB q32 -> SGoodInner4 true (viewB q32)`), using `B = 64`-word
-- dyadic `com` repacking (`comMoves0` 101 moves for `Pure4`, `comMoves1` 190 moves for `Leaf4`,
-- all dest pages `< 16256`) and `23` bit planes (`11` Copy 0 + `12` Copy 1) packed in `q32[127*2^14..]`.
import Lvm6PhBSp
import Lvm6Inner4SpD8Sound
import Subfield32Inverse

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

/-! ## `SGoodB q32 -> SGoodInner4 true (viewB q32)` -/

theorem spOf4_viewB_seg (q32 : Stack) {m x l : ℕ} (hm : m < 3) (hx : x < 2 ^ 12) (hl : l < 25) :
    spOf4 (viewB q32) (x + 2 ^ 12 * (25 * m + l)) =
      match rowMapB x with
      | some r =>
        if m = 0 then colOfB (unpackStack32 q32) (r + 2 ^ 12 * l)
        else laneWord (roundsFrom 0 (8 * m) (inState 12 (colOfB (unpackStack32 q32)) 0 r)) l
      | none =>
        if m = 0 then 0
        else laneWord (roundsFrom 0 (8 * m) zeroKS) l := by
  unfold spOf4 viewB
  rw [if_pos (by omega)]
  have hmod : (x + 2 ^ 12 * (25 * m + l)) % 2 ^ 12 = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hdiv : (x + 2 ^ 12 * (25 * m + l)) / 2 ^ 12 = 25 * m + l := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 12), Nat.div_eq_of_lt hx, zero_add]
  dsimp only
  rw [hmod, hdiv, show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]

theorem inState_viewB_zero (q32 : Stack) {x : ℕ} (hx : x < 2 ^ 12) :
    inState 12 (spOf4 (viewB q32)) 0 x =
      match rowMapB x with
      | some r => inState 12 (colOfB (unpackStack32 q32)) 0 r
      | none => zeroKS := by
  have hsp : ∀ l < 25, spOf4 (viewB q32) (x + 2 ^ 12 * l) =
      match rowMapB x with
      | some r => colOfB (unpackStack32 q32) (r + 2 ^ 12 * l)
      | none => 0 := fun l hl ↦ by
    have h0 := spOf4_viewB_seg q32 (m := 0) (by norm_num) hx hl
    simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte] at h0
    exact h0
  cases hr : rowMapB x with
  | some r =>
    refine Vector.ext fun l hl ↦ ?_
    rw [← lane_eq _ hl, ← lane_eq _ hl, lane_inState _ _ _ _ hl, lane_inState _ _ _ _ hl,
      Nat.mul_zero, Nat.zero_add, hsp l hl, hr]
  | none =>
    refine Vector.ext fun l hl ↦ ?_
    rw [← lane_eq _ hl, lane_inState _ _ _ _ hl, Nat.mul_zero, Nat.zero_add, hsp l hl, hr]
    simp [zeroKS]
    rfl

theorem inState_viewB_seg (q32 : Stack) {m x : ℕ} (hm : m < 3) (hx : x < 2 ^ 12) :
    inState 12 (spOf4 (viewB q32)) m x = roundsFrom 0 (8 * m) (inState 12 (spOf4 (viewB q32)) 0 x) := by
  cases m with
  | zero => rw [Nat.mul_zero, roundsFrom_zero]
  | succ m' =>
    rw [inState_viewB_zero q32 hx]
    refine Vector.ext fun l hl ↦ ?_
    rw [← lane_eq _ hl, ← lane_eq _ hl, lane_inState _ _ _ _ hl,
      spOf4_viewB_seg q32 hm hx hl]
    cases rowMapB x <;> simp [laneWord, Lvm.KG.lane_ofLane']

theorem yOf4_viewB (q32 : Stack) {l x : ℕ} (hl : l < 25) (hx : x < 2 ^ 12) :
    yOf4 (viewB q32) l x =
      match rowMapB x with
      | some r => yOfB (unpackStack32 q32) l r
      | none => zeroKeccakOut l := by
  unfold yOf4 viewB yOfB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, by omega⟩]
  have hmod : (x + 2 ^ 12 * (96 + l)) % 2 ^ 12 = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hdiv : (x + 2 ^ 12 * (96 + l) - 96 * 2 ^ 12) / 2 ^ 12 = l := by
    rw [show x + 2 ^ 12 * (96 + l) - 96 * 2 ^ 12 = x + 2 ^ 12 * l by omega,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 12), Nat.div_eq_of_lt hx, zero_add]
  dsimp only
  rw [hmod, hdiv]

theorem mOf4_viewB_0 (q32 : Stack) {x l : ℕ} (hx : x < 1590) (hl : l < 17) :
    mOf4 (viewB q32) 0 x l = if x < 1163 then mOfB (unpackStack32 q32) 0 x l else 0 := by
  unfold mOf4 viewB mOfB streamSlotB
  by_cases h : x < 1163
  · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos h]
    simp only [↓reduceIte]
    exact congrArg (unpackStack32 q32) (by omega)
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h]

theorem mOf4_viewB_1 (q32 : Stack) {x l : ℕ} (hx : x < 1590) (hl : l < 17) :
    mOf4 (viewB q32) 1 x l = mOfB (unpackStack32 q32) 1 x l := by
  unfold mOf4 viewB mOfB streamSlotB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  exact congrArg (unpackStack32 q32) (by omega)

theorem xOf4_viewB (q32 : Stack) {j l : ℕ} (hj : j < 1024) (hl : l < 17) :
    xOf4 (viewB q32) j l = xOfB (unpackStack32 q32) j l := by
  unfold xOf4 viewB xOfB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  exact congrArg (unpackStack32 q32) (by omega)

/-- **Step-16 `SGoodB` directly implies `SGoodInner4 true (viewB q32)`!** -/
theorem sGoodInner4_viewB {q32 : Stack} (h : SGoodB q32) : SGoodInner4 true (viewB q32) := by
  set q := unpackStack32 q32
  obtain ⟨_, ho⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `RegionValidD8 12 (spOf4 (viewB q32))`
    intro m hm x hx
    rw [inState_viewB_seg q32 (m := m + 1) (by omega) hx, inState_viewB_seg q32 (m := m) (by omega) hx,
      show 8 * (m + 1) = 8 * m + 8 by omega, ← KBB.roundsFrom_add 0 (8 * m) 8 (by omega), Nat.zero_add]
  · -- 2. `OutRel 12 25 (spOf4 (viewB q32)) (yOf4 (viewB q32))`
    intro l hl x hx
    rw [yOf4_viewB q32 hl hx, inState_viewB_zero q32 hx]
    cases hr : rowMapB x with
    | some r => exact ho l hl r (rowMapB_lt hr)
    | none => rfl
  · -- 3. `SpongeLink 12 (contRowsInner4 true) (spOf4 (viewB q32)) (fun i l => yOf4 (viewB q32) l i) ...`
    intro i hi l hl
    have hsp : spOf4 (viewB q32) (i + 2 ^ 12 * l) =
        match rowMapB i with
        | some r => colOfB q (r + 2 ^ 12 * l)
        | none => 0 := by
      have h0 := spOf4_viewB_seg q32 (m := 0) (by norm_num) hi hl
      simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte] at h0
      exact h0
    rw [hsp]
    have hcontIff : ∀ r, rowMapB i = some r →
        (i ∈ contRowsInner4 true ↔ r ∈ contRowsB) ∧ (i ∈ contRowsInner4 true → rowMapB (i - 1) = some (r - 1)) := by
      intro r hr
      have hcases := rowMapB_eq_some_iff.mp hr
      constructor
      · simp only [contRowsInner4, contRowsB, B0Of, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
        rcases hcases with ⟨h1, hrEq⟩ | ⟨h1, h2, hrEq⟩ | ⟨h1, h2, hrEq⟩ | ⟨h1, h2, hrEq⟩ <;>
        · constructor
          · rintro (((⟨a, ha, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩)
            all_goals first | (left; left; left; exact ⟨a, by omega, by omega⟩)
                            | (left; left; right; exact ⟨a, by omega, by omega⟩)
                            | (left; right; exact ⟨a, by omega, by omega⟩)
                            | (right; exact ⟨a, by omega, by omega⟩)
                            | omega
          · rintro (((⟨a, ha, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩)
            all_goals first | (left; left; left; exact ⟨a, by omega, by omega⟩)
                            | (left; left; right; exact ⟨a, by omega, by omega⟩)
                            | (left; right; exact ⟨a, by omega, by omega⟩)
                            | (right; exact ⟨a, by omega, by omega⟩)
                            | omega
      · intro hmem
        simp only [contRowsInner4, B0Of, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range] at hmem
        rw [rowMapB_eq_some_iff]
        rcases hcases with ⟨h1, hrEq⟩ | ⟨h1, h2, hrEq⟩ | ⟨h1, h2, hrEq⟩ | ⟨h1, h2, hrEq⟩ <;>
        · rcases hmem with ((⟨a, ha, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩ <;>
          first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; omega) | omega
    cases hr : rowMapB i with
    | some r =>
      have hrLt : r < 3712 := rowMapB_lt hr
      have hdiv : (r + 2 ^ 12 * l) / 2 ^ 12 = l := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 12), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (r + 2 ^ 12 * l) % 2 ^ 12 = r := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [colOfB, hdiv, hmod, hl, ↓reduceIte]
      obtain ⟨hiff, hprev⟩ := hcontIff r hr
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases hc : i ∈ contRowsInner4 true
        · have hrc : r ∈ contRowsB := hiff.mp hc
          rw [if_pos hrc, if_pos hc, yOf4_viewB q32 hl (by omega), hprev hc]
        · rw [if_neg (fun h' ↦ hc (hiff.mpr h')), if_neg hc]
      · by_cases h17 : l < 17
        · rw [if_pos h17, if_pos h17]
          rcases rowMapB_eq_some_iff.mp hr with ⟨h1, hrEq⟩ | ⟨h1, h2, hrEq⟩ | ⟨h1, h2, hrEq⟩ | ⟨h1, h2, hrEq⟩
          · -- `i < 1163` -> `r = 2048 + i`
            rw [hrEq]
            simp only [msgB29, msgInner4, show ¬ (2048 + i < 1590) by omega, show ¬ (2048 + i < 2048) by omega,
              show 2048 ≤ 2048 + i ∧ 2048 + i < 3211 by omega, and_false, ↓reduceIte,
              show 2048 + i - 2048 = i by omega, show i % 2048 = i by omega, show i / 2048 = 0 by omega,
              show i < 1590 by omega, mOf4_viewB_0 q32 (show i < 1590 by omega) h17, show i < 1163 by omega]
            rfl
          · -- `1596 ≤ i < 2048` -> `r = 1664 + i`
            rw [hrEq]
            simp only [msgB29, msgInner4, show ¬ (1664 + i < 1590) by omega, show ¬ (1664 + i < 2048) by omega,
              show ¬ (1664 + i < 3211) by omega, show 3260 ≤ 1664 + i ∧ 1664 + i < 3712 by omega, and_false,
              ↓reduceIte, show 1664 + i - 3200 = i - 1536 by omega, show i % 2048 = i by omega,
              show i / 2048 = 0 by omega, show ¬ (i < 1590) by omega, show ¬ (i < 1596) by omega,
              Nat.mul_zero, Nat.add_zero, xOf4_viewB q32 (show i - 1536 < 1024 by omega) h17]
            rfl
          · -- `2048 ≤ i < 3638` -> `r = i - 2048`
            rw [hrEq]
            simp only [msgB29, msgInner4, show i - 2048 < 1590 by omega, ↓reduceIte,
              show i % 2048 = i - 2048 by omega, show i / 2048 = 1 by omega,
              mOf4_viewB_1 q32 (show i - 2048 < 1590 by omega) h17]
            rfl
          · -- `3644 ≤ i < 4096` -> `r = i - 2048`
            rw [hrEq]
            simp only [msgB29, msgInner4, show ¬ (i - 2048 < 1590) by omega,
              show 1596 ≤ i - 2048 ∧ i - 2048 < 2048 by omega, ↓reduceIte,
              show i % 2048 = i - 2048 by omega, show i / 2048 = 1 by omega,
              show ¬ (i - 2048 < 1596) by omega,
              show 512 + (i - 2048 - 1536) = i - 2048 - 1536 + 512 * 1 by omega,
              xOf4_viewB q32 (show i - 2048 - 1536 + 512 * 1 < 1024 by omega) h17]
            rfl
        · rw [if_neg h17, if_neg h17]
    | none =>
      have hnone := rowMapB_eq_none_iff.mp hr
      have hnc : i ∉ contRowsInner4 true := by
        simp only [contRowsInner4, B0Of, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
        rintro (((⟨a, ha, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩) <;> omega
      rw [if_neg hnc, zero_add]
      by_cases h17 : l < 17
      · rw [if_pos h17]
        unfold msgInner4
        by_cases hlt : i < 2048
        · simp only [show i % 2048 = i by omega, show i / 2048 = 0 by omega]
          split_ifs with h1 h2
          · rw [mOf4_viewB_0 q32 h1 h17, if_neg (by omega)]
          · rfl
          · omega
        · simp only [show i % 2048 = i - 2048 by omega, show i / 2048 = 1 by omega]
          split_ifs with h1 h2
          · omega
          · rfl
          · omega
      · rw [if_neg h17]

end Lvm6.NodeB
