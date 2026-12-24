import Lvm6PhBSp
import Lvm6Inner4SpD8Sound
import PackedBundle0078
import Lvm6PhBTyCheck
import PackedBundle0172
import PackedBundle0200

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
  if t = 0 then zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q))
  else zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q))

/-- Constant `.ks` contribution on inactive `Y` rows (`rowMapB = none`, `zeroKeccakOut`). -/
def ksConstSumE (Ti : TInst6) (ry : List E2) : E2 :=
  regSumT Ti (· == .ks) (fun y ↦ algebraMap K E2 (NodeB.ksConstB (Ti.ksW y))) ry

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
  have z0 : zzB Ti0 Ti1 pwA pwB q 0 = zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)) := rfl
  have z1 : zzB Ti0 Ti1 pwA pwB q 1 = zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)) := rfl
  have e0 := mleYE_zViewOf4 Ti0 pwA hTi0 (NodeB.viewB (qOfCol q)) hry
  have e1 := mleYE_zViewOf4 Ti1 pwB hTi1 (NodeB.viewB (qOfCol q)) hry
  unfold RegsB regB at hR
  rw [z0, z1, e0, e1]
  rw [z0, z1] at hR
  unfold virtB
  have hchar : ∀ a : E2, a + a = 0 := CharTwo.add_self_eq_zero
  set c0 := eqAtF [rx2.getD xVars 0] 0 * phiG4E Ti0.Q Ti0.lay γ (rx2.take xVars ++ ry)
  set c1 := eqAtF [rx2.getD xVars 0] 1 * phiG4E Ti1.Q Ti1.lay γ (rx2.take xVars ++ ry)
  have h1 :
      c0 * (regSumT Ti0 (· == .com) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti0 (· == .sflat) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti0 (· == .sigma) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti0 (· == .ks) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
            virtE Ti0 pwA ry) +
      c1 * (regSumT Ti1 (· == .com) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti1 (· == .sflat) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti1 (· == .sigma) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            regSumT Ti1 (· == .ks) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
            virtE Ti1 pwB ry) =
      (c0 * regSumT Ti0 (· == .com) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
       c1 * regSumT Ti1 (· == .com) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry +
       (c0 * regSumT Ti0 (· == .sflat) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .sflat) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry) +
       (c0 * regSumT Ti0 (· == .sigma) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .sigma) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry) +
       (c0 * regSumT Ti0 (· == .ks) (Ty.zwE (zViewOf4 Ti0 pwA (NodeB.viewB (qOfCol q)))) ry +
        c1 * regSumT Ti1 (· == .ks) (Ty.zwE (zViewOf4 Ti1 pwB (NodeB.viewB (qOfCol q)))) ry)) +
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
