-- New for H6 (shape B): the per-copy view of a shape-B stack as a P17-shaped stack (`viewB t q`), and the sponge
-- relation of each view from shape B's (`sGood6_view`): half `t` of the κ_s = 14 batch is P17's κ_s = 13 sponge on
-- child `t`'s stream.
import Lvm6PhBSp

/-!
# The view of copy `t` (`viewB`)

`viewB t q` places shape B's blocks of copy `t` at `place17`'s offsets (`placeB` tight spare-slot packing):
`STREAM` (slot 33: words `n < 2^17` ← slot `streamSlotB t` = 15 or 16, the signature words `2^17 ≤ n < 2^17 + 2^11`
← block 30 of lane 34's half `t` (`4382·2^10`), `stB`; the rest reads `0`), `SP` (slots 34–35 ← active SP rows
`+ 8192·t`: seg 0 sub-slots `0..24`, seg 1 ← seg 4 sub-slots `100..124` = 12 rounds), `com` (slots 36–39 ← `comB t`:
w44: half-block `k` of copy `t` on lane `laneB k` for the whole pieces (w43: twelve); the placed 1024-word blocks of
half-blocks 0 and 7 at `relTab`'s blocks, (w43) the placed 64-word blocks of half-block 1 at `relTab1`'s; every
other word of half-blocks 0, 1, 7 and 15 reads `0`, `comPlaced`),
`Y` (slot 40 ← Y rows `+ 8192·t` at sub-slots `200..224`), counts (slot 41 ← `225·2^14 + 8192·t`), `X` (slot 42 ←
X rows `+ 1024·t` at sub-blocks `1824..1840`); zero elsewhere.

* `spOf_view_in`, `yOf_view`, `mOf_view`, `xOf_view`: the P17 sponge placements of the view are shape B's of half `t`.
* `inState_congr`, `view_sp_eq0`, `view_sp_eq1`: P17 segments 0 and 1 match Shape B segments 0 and 4 (round 12).
* **`sGood6_view`**: `SGoodB q → t < 2 → SP.SGood6 (viewB t q)`.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (RegionValid inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH

/-- Copies use trace slots 15 and 16. w44: the signature prefixes use blocks 30–31 (`2^11` words) of lane 34's
half `t`, unreferenced words of result piece 2, at `4382·2^10 = 34·2^17 + 30·2^10`. -/
def stB (t n : ℕ) : ℕ := if n < 2 ^ 17 then n + 2 ^ 18 * streamSlotB t else 4382 * 2 ^ 10 + 2 ^ 16 * t + (n - 2 ^ 17)

/-- w43: the lane of whole result piece `k`: pieces 2–6 on lanes 34–38, 8–11 on 39–42, 12 on 33 (piece 1's lane in
w44), 13 on 29, 14 on 31 (pieces 0, 1, 7 and 15 have no lane). -/
def laneB (k : ℕ) : ℕ :=
  if k = 13 then 29 else if k = 14 then 31 else if k = 12 then 33 else if k ≤ 6 then 32 + k else 31 + k

/-- w44: result piece 0's 1024-word blocks: entry `b` is copy 0's target block `lane·128 + block` (in units of
`2^10` stack words), or `0` when block `b` is unreferenced and has no place. The targets are unreferenced blocks of
pieces 2, 3, 14 and 12 (lanes 34, 35, 31, 43). -/
def relTab0 : List ℕ :=
  [4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4387, 4391, 4394, 4395, 4405, 4406, 4407, 4483,
   4491, 4494, 4495, 4513, 4520, 4521, 4522, 4523, 4524, 4525, 0, 0, 0, 0, 0, 0,
   4526, 4527, 3990, 4020, 4021, 4022, 4023, 4024, 4025, 4026, 0, 0, 0, 0, 0, 0,
   4027, 4028, 4029, 4030, 4031, 4261, 4262, 4263, 0, 0, 0, 0, 0, 0, 0, 0]

/-- w44: result piece 7's 1024-word blocks (as `relTab0`): blocks 0–4 go to unreferenced blocks of piece 12
(w43: lane 33). -/
def relTab7 : List ℕ :=
  [4269, 4270, 4271, 4278, 4279] ++ List.replicate 59 0

/-- w43: result piece 1's 64-word blocks: entry `b` is copy 0's target block `lane·2048 + block` (in units of `2^6`
stack words), or `0` when block `b` is unreferenced and has no place. The 649 targets are unreferenced 64-word
blocks of pieces 2–6 and 12 (lanes 34–38 and 33), outside the 1024-word blocks that `relTab0`/`relTab7` use and the
signature blocks. An array: the verifier reads it once per piece. -/
def relTab1 : Array ℕ :=
  #[69634, 69635, 69638, 69639, 69642, 0, 0, 0, 69643, 69646, 69647, 69650, 69651, 0, 0, 0,
    69654, 69655, 69658, 69659, 69662, 0, 0, 0, 69663, 69666, 69667, 69670, 69671, 0, 0, 0,
    69674, 69675, 69678, 69679, 69682, 0, 0, 0, 69683, 69686, 69687, 69690, 69691, 0, 0, 0,
    69694, 69695, 69753, 69754, 69755, 0, 0, 0, 69756, 69757, 69758, 69759, 69891, 0, 0, 0,
    69895, 69899, 69903, 69907, 69911, 0, 0, 0, 69915, 69919, 69923, 69927, 69931, 0, 0, 0,
    69935, 69939, 69943, 69947, 69951, 0, 0, 0, 69955, 69959, 69963, 69967, 69971, 0, 0, 0,
    69975, 69979, 69983, 69987, 69991, 0, 0, 0, 69995, 69999, 70003, 70007, 70011, 0, 0, 0,
    70015, 70019, 70023, 70027, 70031, 0, 0, 0, 70035, 70039, 70043, 70047, 70051, 0, 0, 0,
    70055, 70059, 70063, 70067, 70071, 0, 0, 0, 70075, 70079, 70083, 70087, 70091, 0, 0, 0,
    70095, 70099, 70103, 70107, 70111, 0, 0, 0, 70184, 70185, 70186, 70187, 70188, 0, 0, 0,
    70189, 70190, 70191, 70210, 70211, 0, 0, 0, 70214, 70215, 70218, 70219, 70222, 0, 0, 0,
    70223, 70226, 70227, 70230, 70231, 0, 0, 0, 70234, 70235, 70238, 70239, 70242, 0, 0, 0,
    70243, 70246, 70247, 70248, 70249, 0, 0, 0, 70250, 70251, 70252, 70253, 70254, 0, 0, 0,
    70255, 70302, 70303, 70394, 70395, 0, 0, 0, 70396, 70397, 70398, 70399, 70434, 0, 0, 0,
    70435, 70438, 70439, 70442, 70443, 0, 0, 0, 70446, 70447, 70450, 70451, 70454, 0, 0, 0,
    70455, 70458, 70459, 70462, 70463, 0, 0, 0, 70479, 70586, 70587, 70588, 70589, 0, 0, 0,
    70590, 70591, 70602, 70603, 70616, 0, 0, 0, 70617, 70618, 70619, 70620, 70621, 0, 0, 0,
    70622, 70623, 70648, 70649, 70650, 0, 0, 0, 70651, 70652, 70653, 70654, 70655, 0, 0, 0,
    71682, 71683, 71686, 71687, 71690, 0, 0, 0, 71691, 71694, 71695, 71698, 71699, 0, 0, 0,
    71702, 71703, 71704, 71705, 71706, 0, 0, 0, 71707, 71708, 71709, 71710, 71711, 0, 0, 0,
    71727, 71803, 71804, 71805, 71806, 0, 0, 0, 71807, 71837, 71838, 71839, 71849, 0, 0, 0,
    71850, 71851, 71852, 71853, 71854, 0, 0, 0, 71855, 71875, 71879, 71883, 71887, 0, 0, 0,
    71891, 71895, 71899, 71903, 72195, 0, 0, 0, 72196, 72197, 72198, 72199, 72200, 0, 0, 0,
    72201, 72202, 72203, 72204, 72205, 0, 0, 0, 72206, 72207, 72227, 72231, 72235, 0, 0, 0,
    72239, 72243, 72247, 72251, 72255, 0, 0, 0, 72259, 72263, 72267, 72271, 72273, 0, 0, 0,
    72274, 72275, 72276, 72277, 72278, 0, 0, 0, 72279, 72280, 72281, 72282, 72283, 0, 0, 0,
    72284, 72285, 72286, 72287, 72291, 0, 0, 0, 72295, 72299, 72303, 72307, 72311, 0, 0, 0,
    72315, 72319, 73731, 73735, 73739, 0, 0, 0, 73743, 73747, 73751, 73755, 73759, 0, 0, 0,
    73763, 73767, 73771, 73775, 73779, 0, 0, 0, 73783, 73787, 73791, 73795, 73799, 0, 0, 0,
    73803, 73807, 73811, 73815, 73819, 0, 0, 0, 73823, 73827, 73831, 74187, 74193, 0, 0, 0,
    74194, 74195, 74196, 74197, 74198, 0, 0, 0, 74199, 74200, 74201, 74202, 74203, 0, 0, 0,
    74204, 74205, 74206, 74207, 74208, 0, 0, 0, 74209, 74210, 74211, 74212, 74213, 0, 0, 0,
    74214, 74215, 74216, 74217, 74218, 0, 0, 0, 74219, 74220, 74221, 74222, 74223, 0, 0, 0,
    74224, 74225, 74226, 74227, 74228, 0, 0, 0, 74229, 74230, 74231, 74232, 74233, 0, 0, 0,
    74234, 74235, 74236, 74237, 74238, 0, 0, 0, 74239, 74477, 74478, 74479, 74480, 0, 0, 0,
    74481, 74482, 74483, 74484, 74485, 0, 0, 0, 74486, 74487, 74488, 74489, 74490, 0, 0, 0,
    74491, 74492, 74493, 74494, 74495, 0, 0, 0, 74611, 74612, 74613, 74614, 74615, 0, 0, 0,
    74616, 74617, 74618, 74619, 74620, 0, 0, 0, 74621, 74622, 74623, 74655, 74685, 0, 0, 0,
    74686, 74687, 74688, 74689, 74690, 0, 0, 0, 74691, 74692, 74693, 74694, 74695, 0, 0, 0,
    74696, 74697, 74698, 74699, 74700, 0, 0, 0, 74701, 74702, 74703, 74704, 74705, 0, 0, 0,
    74706, 74707, 74708, 74709, 74710, 0, 0, 0, 74711, 74712, 74713, 74714, 74715, 0, 0, 0,
    74716, 74717, 74718, 74719, 74720, 0, 0, 0, 74721, 74722, 74723, 74724, 74725, 0, 0, 0,
    74726, 74727, 74728, 74729, 74730, 0, 0, 0, 74731, 74732, 74733, 74734, 74735, 0, 0, 0,
    74736, 74737, 74738, 74739, 74740, 0, 0, 0, 74741, 74742, 74743, 74744, 74745, 0, 0, 0,
    74746, 74747, 74748, 74749, 74750, 0, 0, 0, 74751, 75779, 75780, 75781, 75782, 0, 0, 0,
    75783, 75784, 75785, 75825, 75826, 0, 0, 0, 75827, 75828, 75829, 75830, 75831, 0, 0, 0,
    75832, 75833, 75834, 75835, 75836, 0, 0, 0, 75837, 75838, 75839, 75901, 75902, 0, 0, 0,
    75903, 75965, 75966, 75967, 76029, 0, 0, 0, 76030, 76031, 76093, 76094, 76095, 0, 0, 0,
    76157, 76158, 76159, 76221, 76222, 0, 0, 0, 76223, 76285, 76286, 76287, 76349, 0, 0, 0,
    76350, 76351, 76413, 76414, 76415, 0, 0, 0, 76477, 76478, 76479, 76541, 76542, 0, 0, 0,
    76543, 76718, 76719, 76720, 76721, 0, 0, 0, 76722, 76723, 76724, 76725, 76726, 0, 0, 0,
    76727, 76728, 76729, 76730, 76731, 0, 0, 0, 76732, 76733, 76734, 76735, 76736, 0, 0, 0,
    76737, 76738, 76739, 76740, 76741, 0, 0, 0, 76742, 76743, 76744, 76745, 76746, 0, 0, 0,
    76747, 76748, 76749, 76750, 76751, 0, 0, 0, 76752, 76753, 76754, 76755, 76756, 0, 0, 0,
    76757, 76758, 76759, 76760, 76761, 0, 0, 0, 76762, 76763, 76764, 76765, 76766, 0, 0, 0,
    76767, 76768, 76769, 76770, 76771, 0, 0, 0, 76772, 76773, 76774, 76775, 76776, 0, 0, 0,
    76777, 76778, 76779, 76780, 76781, 0, 0, 0, 76782, 76783, 76784, 76785, 76786, 0, 0, 0,
    76787, 76788, 76789, 76790, 76791, 0, 0, 0, 76792, 76793, 76794, 76795, 76796, 0, 0, 0,
    76797, 76798, 76799, 77827, 77828, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    77829, 77830, 77831, 77832, 77833, 77872, 77873, 77874, 77875, 77876, 77877, 77878, 77879, 77880, 77881, 77882,
    77883, 77884, 77885, 77886, 77887, 77949, 77950, 77951, 78013, 78014, 78015, 78077, 78078, 78079, 78141, 78142,
    78143, 78205, 78206, 78207, 78269, 78270, 78271, 78333, 78334, 78335, 78397, 78398, 78399, 78461, 78462, 78463,
    78525, 78526, 78527, 78589, 78590, 78591, 68049, 68050, 68051, 68052, 68053, 68054, 68055, 68056, 68057, 68058]

/-- w44: the target block of 1024-word block `b` of piece `k ∈ {0, 7}` (`0`: no place). -/
def relBlk (k b : ℕ) : ℕ := (if k = 0 then relTab0 else relTab7).getD b 0

/-- w43: the target block of 64-word block `b` of piece 1 (`0`: no place). -/
def relBlk1 (b : ℕ) : ℕ := relTab1.getD b 0

/-- w44: copy `t`'s B word of its `com` word `w'` (`w' < 2^20`): a shift onto lane `laneB k` for a whole piece `k`,
else (pieces 0 and 7) block by block through `relBlk`, (w43) piece 1 by 64-word blocks through `relBlk1`, the copy
bit at stack bit 16. -/
def comB (t w' : ℕ) : ℕ :=
  let k := w' / 2 ^ 16
  if k = 0 ∨ k = 7 then 2 ^ 10 * (relBlk k (w' % 2 ^ 16 / 2 ^ 10) + 64 * t) + w' % 2 ^ 10
  else if k = 1 then 2 ^ 6 * (relBlk1 (w' % 2 ^ 16 / 2 ^ 6) + 1024 * t) + w' % 2 ^ 6
  else w' % 2 ^ 16 + 2 ^ 16 * t + 2 ^ 17 * laneB k

/-- w44: whether `com` word `w'` has a place: not in piece 15, and in pieces 0 and 7 (w43: and 1) only on a moved
block. -/
def comPlaced (w' : ℕ) : Bool :=
  let k := w' / 2 ^ 16
  if k = 15 then false else if k = 0 ∨ k = 7 then relBlk k (w' % 2 ^ 16 / 2 ^ 10) != 0
  else if k = 1 then relBlk1 (w' % 2 ^ 16 / 2 ^ 6) != 0 else true

/-- **Copy `t`'s view** at `place17`'s offsets. -/
def viewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 33 * 2 ^ 18 ≤ w ∧ w < 34 * 2 ^ 18 then
    (if w - 33 * 2 ^ 18 < 2 ^ 17 + 2 ^ 11 then q (stB t (w - 33 * 2 ^ 18)) else 0)
  else if 17 * 2 ^ 19 ≤ w ∧ w < 18 * 2 ^ 19 then
    let s := (w - 17 * 2 ^ 19) / 2 ^ 13
    q ((w - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (if s < 25 then s else 75 + s))
  else if 9 * 2 ^ 20 ≤ w ∧ w < 10 * 2 ^ 20 then
    (if comPlaced (w - 9 * 2 ^ 20) then q (comB t (w - 9 * 2 ^ 20)) else 0)
  else if 40 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 then
    q ((w - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (200 + (w - 40 * 2 ^ 18) / 2 ^ 13))
  else if 41 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 + 8192 then q (w - 41 * 2 ^ 18 + (225 * 2 ^ 14 + 8192 * t))
  else if 42 * 2 ^ 18 ≤ w ∧ w < 43 * 2 ^ 18 then
    q ((w - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (1824 + (w - 42 * 2 ^ 18) / 2 ^ 10))
  else 0

theorem spOf_view_in (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 25 * 2 ^ 13) :
    spOf (viewB t q) w = ksHalf 13 t (spOfB q) w := by
  unfold spOf viewB ksHalf spOfB
  have e : w + 2 ^ 19 * 17 - 17 * 2 ^ 19 = w := by omega
  have hs : w / 2 ^ 13 < 25 := by omega
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [e, if_pos hs, show (2 : ℕ) ^ (13 + 1) = 2 ^ 14 from rfl]

theorem yOf_view (t : ℕ) (q : Stack) (l : ℕ) (hl : l < 25) {x : ℕ} (hx : x < 2 ^ 13) :
    yOf (viewB t q) l x = yOfB q l (x + 2 ^ 13 * t) := by
  unfold yOf viewB yOfB
  have e : x + 2 ^ 13 * (40 * 32 + l) - 40 * 2 ^ 18 = x + 2 ^ 13 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx,
    zero_add]

theorem mOf_view (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 7168) (hl : l < 17) :
    mOf (viewB t q) x l = mOfB q t x l := by
  unfold mOf viewB mOfB stB
  have e : 17 * x + l + 2 ^ 18 * 33 - 33 * 2 ^ 18 = 17 * x + l := by omega
  rw [if_pos (by omega), e, if_pos (by omega), if_pos (by omega)]

theorem xOf_view (t : ℕ) (q : Stack) {i l : ℕ} (hi : i < 2 ^ 10) (hl : l < 17) :
    xOf (viewB t q) i l = xOfB q (i + 2 ^ 10 * t) l := by
  unfold xOf viewB xOfB
  have e : i + 2 ^ 10 * (42 * 2 ^ 8 + l) - 42 * 2 ^ 18 = i + 2 ^ 10 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hi, zero_add]

/-! ## The sponge predicates read only their domain -/

theorem inState_congr {h : ℕ} {col col' : ℕ → K} (m x : ℕ)
    (hc : ∀ l < 25, col (x + 2 ^ h * (25 * m + l)) = col' (x + 2 ^ h * (25 * m + l))) :
    inState h col m x = inState h col' m x := by
  unfold inState
  congr 1
  funext l
  rw [hc l l.2]

/-- `ksHalf` of the batch's permutation inputs at any segment. -/
theorem inState_halfM (hh t : ℕ) (col : ℕ → K) (m : ℕ) {x : ℕ} (hx : x < 2 ^ hh) :
    inState hh (ksHalf hh t col) m x = inState (hh + 1) col m (x + 2 ^ hh * t) := by
  unfold inState
  congr 1
  funext l
  unfold ksHalf
  have hp : 0 < 2 ^ hh := Nat.two_pow_pos hh
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]

/-! ## The view's sponge relation -/

theorem view_sp_eq0 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf (viewB t q)) 0 x = inState 13 (ksHalf 13 t (spOfB q)) 0 x :=
  inState_congr 0 x fun l hl ↦ spOf_view_in t q (w := x + 2 ^ 13 * (25 * 0 + l)) (by omega)

theorem view_sp_eq1 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf (viewB t q)) 1 x = inState 14 (spOfB q) 4 (x + 2 ^ 13 * t) := by
  unfold inState
  refine congrArg Vector.ofFn (funext fun l ↦ ?_)
  have hl : l.1 < 25 := l.2
  unfold spOf viewB spOfB
  have e : x + 2 ^ 13 * (25 * 1 + l.1) + 2 ^ 19 * 17 - 17 * 2 ^ 19 = x + 2 ^ 13 * (25 + l.1) := by omega
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2 ^ 13), Nat.div_eq_of_lt hx, zero_add,
    if_neg (by omega), show 75 + (25 + l.1) = 25 * 4 + l.1 by omega]

/-- **The sponge relation of each copy's view.** -/
theorem sGood6_view {q : Stack} (H : SGoodB q) {t : ℕ} (ht : t < 2) : SGood6 (viewB t q) := by
  obtain ⟨hrv, hout, hlink⟩ := H
  have hout' := outRel_half 13 25 (spOfB q) (yOfB q) hout t ht
  have hlink' := spongeLink_half 13 10 (by norm_num) contRows6 contRows6_bounds (spOfB q)
    (fun i l ↦ yOfB q l i) (mOfB q) (xOfB q) hlink t ht
  refine ⟨fun x hx ↦ ?_, fun l hl x hx ↦ ?_, fun i hi l hl ↦ ?_⟩
  · rw [view_sp_eq1 t q x hx, view_sp_eq0 t q x hx, inState_halfM 13 t (spOfB q) 0 hx]
    exact KB.RegionValidB_half hrv (by rw [pow_succ]; interval_cases t <;> omega)
  · rw [yOf_view t q l hl hx, view_sp_eq0 t q x hx]
    exact hout' l hl x hx
  · have e := hlink' i hi l hl
    have hks : spOf (viewB t q) (i + 2 ^ 13 * l) = ksHalf 13 t (spOfB q) (i + 2 ^ 13 * l) :=
      spOf_view_in t q (by omega)
    rw [hks, e]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hm : i ∈ contRows6
      · have h1 := (contRows6_bounds i hm).1
        rw [if_pos hm, if_pos hm, yHalf]
        show yOfB q l (i - 1 + 2 ^ 13 * t) = yOf (viewB t q) l (i - 1)
        rw [yOf_view t q l hl (by omega)]
      · rw [if_neg hm, if_neg hm]
    · split_ifs with h17
      · unfold Lvm.KG.ksMsg
        rw [ksSplit_eq]
        split_ifs with hi'
        · rw [mOf_view t q hi' h17]
        · rw [xHalf, xOf_view t q (by omega) h17]
      · rfl

end Lvm6.NodeB
