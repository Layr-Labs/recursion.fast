-- New for H6 (shape B): the per-copy view of a shape-B stack as a P17-shaped stack (`viewB t q`), and the sponge
-- relation of each view from shape B's (`sGood6_view`): half `t` of the κ_s = 14 batch is P17's κ_s = 13 sponge on
-- child `t`'s stream; P17's two 12-round segments are shape B's segments 0 and 2 (4 segments of 6 rounds).
import Lvm6PhBSp

/-!
# The view of copy `t` (`viewB`)

`viewB t q` places shape B's blocks of copy `t` at `place17`'s offsets (SPEC-B′ §6 against P17-freeze §3.3):
`STREAM` (slot 33 ← slot `14 + t`), `SP` (P17 sp-slots `s < 50` of slots 34–35 ← SP rows `+ 8192·t`, sp-slot
`spSlotB s`), `com` (slots 36–39 ← `com_t`), `Y` (slot 40 ← Y rows `+ 8192·t`), the counts (slot 41 ← counts `t` at
`cnt0B + 8192·t`), `X` (slot 42 ← X rows `+ 1024·t` at `xBaseB`); zero elsewhere.

* `spSlotB`: P17's sp-slot `s < 25` (segment 0's input) is B's `s`; `25 ≤ s < 50` (P17's segment 1, the state
  after 12 rounds) is B's `s + 25` (segment 2's input, also after 12 rounds).
* `spOf_view`, `spOf_view0`, `yOf_view`, `mOf_view`, `xOf_view`: the P17 sponge placements of the view are shape B's
  of half `t`; `view_inState`: P17's segment `m < 2` of the view is B's segment `2m` of half `t`.
* `inState_eq`: two permutation inputs agree when their 25 lanes do; `view_sp_eq0`: P17's segment 0 of the view is
  `ksHalf` of B's segment 0.
* **`sGood6_view`**: `SGoodB q → t < 2 → SP.SGood6 (viewB t q)`.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (RegionValid inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH

/-- **The sp-slot map**: P17's sp-slot `s < 50` (segment `s / 25`, lane `s % 25`) is shape B's sp-slot
`s + 25·(s / 25)` (segment `2·(s / 25)`, the same lane): `s` below 25, `s + 25` from 25. -/
def spSlotB (s : ℕ) : ℕ := s + 25 * (s / 25)

/-- The map's ends: segment 0's lanes stay, P17's segment 1 (sp-slots 25–49) lands on B's segment 2 (50–74). -/
theorem spSlotB_ends : spSlotB 0 = 0 ∧ spSlotB 24 = 24 ∧ spSlotB 25 = 50 ∧ spSlotB 49 = 74 := by decide

/-- **Copy `t`'s view** at `place17`'s offsets. -/
def viewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 33 * 2 ^ 18 ≤ w ∧ w < 34 * 2 ^ 18 then q (w - 33 * 2 ^ 18 + 2 ^ 18 * (14 + t))
  else if 17 * 2 ^ 19 ≤ w ∧ w < 17 * 2 ^ 19 + 50 * 2 ^ 13 then
    q ((w - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * spSlotB ((w - 17 * 2 ^ 19) / 2 ^ 13) + 2 ^ 21 * 2)
  else if 9 * 2 ^ 20 ≤ w ∧ w < 10 * 2 ^ 20 then q (w - 9 * 2 ^ 20 + 2 ^ 20 * t)
  else if 40 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 then
    q ((w - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (192 + (w - 40 * 2 ^ 18) / 2 ^ 13))
  else if 41 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 + 8192 then q (w - 41 * 2 ^ 18 + (2 ^ 21 + 2 ^ 16 + 8192 * t))
  else if 42 * 2 ^ 18 ≤ w ∧ w < 43 * 2 ^ 18 then
    q ((w - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (2 ^ 10 + (w - 42 * 2 ^ 18) / 2 ^ 10))
  else 0

theorem spOf_view (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 50 * 2 ^ 13) :
    spOf (viewB t q) w = spOfB q (w % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * spSlotB (w / 2 ^ 13)) := by
  unfold spOf viewB spOfB
  have e : w + 2 ^ 19 * 17 - 17 * 2 ^ 19 = w := by omega
  rw [if_neg (by omega), if_pos (by omega), e]

/-- On segment 0's sp-slots the view is `ksHalf` of shape B's `SP`. -/
theorem spOf_view0 (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 25 * 2 ^ 13) :
    spOf (viewB t q) w = ksHalf 13 t (spOfB q) w := by
  rw [spOf_view t q (by omega)]
  unfold ksHalf spSlotB
  rw [show (2 : ℕ) ^ (13 + 1) = 2 ^ 14 from rfl]
  congr 1
  omega

theorem yOf_view (t : ℕ) (q : Stack) (l : ℕ) (hl : l < 25) {x : ℕ} (hx : x < 2 ^ 13) :
    yOf (viewB t q) l x = yOfB q l (x + 2 ^ 13 * t) := by
  unfold yOf viewB yOfB
  have e : x + 2 ^ 13 * (40 * 32 + l) - 40 * 2 ^ 18 = x + 2 ^ 13 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx,
    zero_add]

theorem mOf_view (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 7168) (hl : l < 17) :
    mOf (viewB t q) x l = mOfB q t x l := by
  unfold mOf viewB mOfB
  have e : 17 * x + l + 2 ^ 18 * 33 - 33 * 2 ^ 18 + 2 ^ 18 * (14 + t) = 17 * x + l + 2 ^ 18 * (14 + t) := by omega
  rw [if_pos (by omega), e]

theorem xOf_view (t : ℕ) (q : Stack) {i l : ℕ} (hi : i < 2 ^ 10) (hl : l < 17) :
    xOf (viewB t q) i l = xOfB q (i + 2 ^ 10 * t) l := by
  unfold xOf viewB xOfB
  have e : i + 2 ^ 10 * (42 * 2 ^ 8 + l) - 42 * 2 ^ 18 = i + 2 ^ 10 * l := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hi, zero_add]

/-! ## The view's sponge relation -/

/-- Two permutation inputs agree when their 25 lanes do. -/
theorem inState_eq {h h' : ℕ} {col col' : ℕ → K} {m x m' x' : ℕ}
    (hc : ∀ l < 25, col (x + 2 ^ h * (25 * m + l)) = col' (x' + 2 ^ h' * (25 * m' + l))) :
    inState h col m x = inState h' col' m' x' := by
  unfold inState
  congr 1
  funext l
  rw [hc l l.2]

/-- **P17's segment `m < 2` of copy `t`'s view is shape B's segment `2m` of half `t`.** -/
theorem view_inState (t : ℕ) (q : Stack) (m x : ℕ) (hm : m < 2) (hx : x < 2 ^ 13) :
    inState 13 (spOf (viewB t q)) m x = inState 14 (spOfB q) (2 * m) (x + 2 ^ 13 * t) := by
  refine inState_eq fun l hl ↦ ?_
  have hw : x + 2 ^ 13 * (25 * m + l) < 50 * 2 ^ 13 := by
    have : 25 * m + l ≤ 49 := by omega
    have : 2 ^ 13 * (25 * m + l) ≤ 2 ^ 13 * 49 := Nat.mul_le_mul_left _ this
    omega
  rw [spOf_view t q hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by norm_num),
    Nat.div_eq_of_lt hx, zero_add]
  unfold spSlotB
  congr 2
  omega

theorem view_sp_eq0 (t : ℕ) (q : Stack) (x : ℕ) (hx : x < 2 ^ 13) :
    inState 13 (spOf (viewB t q)) 0 x = inState 13 (ksHalf 13 t (spOfB q)) 0 x :=
  inState_eq fun l hl ↦ spOf_view0 t q (w := x + 2 ^ 13 * (25 * 0 + l)) (by omega)

/-- **The sponge relation of each copy's view.** -/
theorem sGood6_view {q : Stack} (H : SGoodB q) {t : ℕ} (ht : t < 2) : SGood6 (viewB t q) := by
  obtain ⟨hrv, hout, hlink⟩ := H
  have hout' := outRel_half 13 25 (spOfB q) (yOfB q) hout t ht
  have hlink' := spongeLink_half 13 10 (by norm_num) contRows6 contRows6_bounds (spOfB q)
    (fun i l ↦ yOfB q l i) (mOfB q) (xOfB q) hlink t ht
  refine ⟨fun x hx ↦ ?_, fun l hl x hx ↦ ?_, fun i hi l hl ↦ ?_⟩
  · have hx' : x + 2 ^ 13 * t < 2 ^ 14 := by interval_cases t <;> omega
    rw [view_inState t q 1 x (by norm_num) hx, view_inState t q 0 x (by norm_num) hx]
    exact KG.inState_of_regionValidK gB 14 (spOfB q) hrv (m := 2) (by decide) _ hx'
  · rw [yOf_view t q l hl hx, view_sp_eq0 t q x hx]
    exact hout' l hl x hx
  · have e := hlink' i hi l hl
    have hks : spOf (viewB t q) (i + 2 ^ 13 * l) = ksHalf 13 t (spOfB q) (i + 2 ^ 13 * l) :=
      spOf_view0 t q (by omega)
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
