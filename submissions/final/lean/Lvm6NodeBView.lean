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
w44: half-block `k` of copy `t` on lane `laneB k` for the thirteen whole pieces; the placed 1024-word blocks of
half-blocks 0 and 7 at `relTab`'s blocks; every other word of half-blocks 0, 7 and 15 reads `0`, `comPlaced`),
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

/-- w44: the lane of whole result piece `k`: pieces 1–6 on lanes 33–38, 8–12 on 39–43, 13 on 29, 14 on 31
(pieces 0, 7 and 15 have no lane). -/
def laneB (k : ℕ) : ℕ := if k = 13 then 29 else if k = 14 then 31 else if k ≤ 6 then 32 + k else 31 + k

/-- w44: result piece 0's 1024-word blocks: entry `b` is copy 0's target block `lane·128 + block` (in units of
`2^10` stack words), or `0` when block `b` is unreferenced and has no place. The targets are unreferenced blocks of
pieces 2, 3, 14 and 12 (lanes 34, 35, 31, 43). -/
def relTab0 : List ℕ :=
  [4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4387, 4391, 4394, 4395, 4405, 4406, 4407, 4483,
   4491, 4494, 4495, 4513, 4520, 4521, 4522, 4523, 4524, 4525, 0, 0, 0, 0, 0, 0,
   4526, 4527, 3990, 4020, 4021, 4022, 4023, 4024, 4025, 4026, 0, 0, 0, 0, 0, 0,
   4027, 4028, 4029, 4030, 4031, 5541, 5542, 5543, 0, 0, 0, 0, 0, 0, 0, 0]

/-- w44: result piece 7's 1024-word blocks (as `relTab0`): blocks 0–4 go to unreferenced blocks of piece 12
(lane 43). -/
def relTab7 : List ℕ :=
  [5549, 5550, 5551, 5558, 5559] ++ List.replicate 59 0

/-- w44: the target block of 1024-word block `b` of piece `k ∈ {0, 7}` (`0`: no place). -/
def relBlk (k b : ℕ) : ℕ := (if k = 0 then relTab0 else relTab7).getD b 0

/-- w44: copy `t`'s B word of its `com` word `w'` (`w' < 2^20`): a shift onto lane `laneB k` for a whole piece `k`,
else (pieces 0 and 7) block by block through `relBlk`, the copy bit at stack bit 16. -/
def comB (t w' : ℕ) : ℕ :=
  let k := w' / 2 ^ 16
  if k = 0 ∨ k = 7 then 2 ^ 10 * (relBlk k (w' % 2 ^ 16 / 2 ^ 10) + 64 * t) + w' % 2 ^ 10
  else w' % 2 ^ 16 + 2 ^ 16 * t + 2 ^ 17 * laneB k

/-- w44: whether `com` word `w'` has a place: not in piece 15, and in pieces 0 and 7 only on a moved block. -/
def comPlaced (w' : ℕ) : Bool :=
  let k := w' / 2 ^ 16
  if k = 15 then false else if k = 0 ∨ k = 7 then relBlk k (w' % 2 ^ 16 / 2 ^ 10) != 0 else true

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
