-- New for H6 (shape B): the index map behind `viewB` (P17 word → B word) and the cell-reading law, for relocating
-- P17 facts on copy `t`'s view to the B stack (plan item A, LOG-L1 round 8).
import Lvm6NodeBView

/-!
# Relocation: `viewB t q w = q (wB t w)` on the six mapped regions

* `vB t w : Option ℕ`: the B word that `viewB t` reads at P17 word `w` (`none` outside the six regions: stream/C_rec
  window, SP, com, Y, counts, X, and (l34) on the unreferenced pieces without a place: `com` half-block 15, the
  stream words from `2^17 + 2^16`, and (C36) the stream words from `69,632` to `2^17` and the `com` pages that the
  page map sends to lanes 41–45, `comDead`).
* **`viewB_eq_vB`**: `viewB t q w = (vB t w).elim 0 q`; **`viewB_of_vB`**: `vB t w = some i → viewB t q w = q i`.
* `vB_com`: the com word `w` of `[9·2^20, 10·2^20)` below half-block 15 on a placed page (`comDead` false) →
  `comB t (w − 9·2^20)`; `vB_com15`: half-block
  15 → `none`; `vB_rec`: the C_rec window word `33·2^18 + n` (`n < 69,632` or `2^17 ≤ n < 2^17 + 2^16`) → `stB t n`;
  `vB_rec_lo` (`n < 69,632`, the copy's own slot); `vB_rec_hi` (`69,632 ≤ n < 2^17` or `2^17 + 2^16 ≤ n < 2^18`) → `none`.
* `comB_add`, `stB_add`: both maps are shifts inside an aligned piece (`2^5` `com` words, `2^16` stream words);
  `comB_add6`, `comB_dvd6`: on a block of `hotBlocksB`, `comB` is a shift on, and keeps the alignment of, `2^6` words.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters

/-- The B word read by `viewB t` at P17 word `w` (`none`: read as `0`). -/
def vB (t w : ℕ) : Option ℕ :=
  if 33 * 2 ^ 18 ≤ w ∧ w < 34 * 2 ^ 18 then
    (if w - 33 * 2 ^ 18 < 69632 ∨ (2 ^ 17 ≤ w - 33 * 2 ^ 18 ∧ w - 33 * 2 ^ 18 < 2 ^ 17 + 2 ^ 16) then
      some (stB t (w - 33 * 2 ^ 18)) else none)
  else if 17 * 2 ^ 19 ≤ w ∧ w < 18 * 2 ^ 19 then
    let s := (w - 17 * 2 ^ 19) / 2 ^ 13
    some ((w - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (if s < 25 then s else 75 + s))
  else if 9 * 2 ^ 20 ≤ w ∧ w < 10 * 2 ^ 20 then
    (if (w - 9 * 2 ^ 20) / 2 ^ 16 = 15 then none else if comDead t (w - 9 * 2 ^ 20) = true then none
      else some (comB t (w - 9 * 2 ^ 20)))
  else if 40 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 then
    some ((w - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (200 + (w - 40 * 2 ^ 18) / 2 ^ 13))
  else if 41 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 + 8192 then some (w - 41 * 2 ^ 18 + (225 * 2 ^ 14 + 8192 * t))
  else if 42 * 2 ^ 18 ≤ w ∧ w < 43 * 2 ^ 18 then
    some ((w - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (1824 + (w - 42 * 2 ^ 18) / 2 ^ 10))
  else none

/-- **The cell-reading law of the view.** -/
theorem viewB_eq_vB (t : ℕ) (q : Stack) (w : ℕ) : viewB t q w = (vB t w).elim 0 q := by
  unfold viewB vB
  split_ifs <;> rfl

theorem viewB_of_vB {t : ℕ} (q : Stack) {w i : ℕ} (h : vB t w = some i) : viewB t q w = q i := by
  rw [viewB_eq_vB, h]; rfl

theorem vB_com (t : ℕ) {w : ℕ} (h1 : 9 * 2 ^ 20 ≤ w) (h2 : w < 10 * 2 ^ 20) (h3 : (w - 9 * 2 ^ 20) / 2 ^ 16 ≠ 15)
    (h4 : comDead t (w - 9 * 2 ^ 20) = false) :
    vB t w = some (comB t (w - 9 * 2 ^ 20)) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩, if_neg h3, if_neg (by rw [h4]; exact Bool.false_ne_true)]

theorem vB_com15 (t : ℕ) {w : ℕ} (h1 : 9 * 2 ^ 20 ≤ w) (h2 : w < 10 * 2 ^ 20) (h3 : (w - 9 * 2 ^ 20) / 2 ^ 16 = 15) :
    vB t w = none := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩, if_pos h3]

theorem vB_rec (t : ℕ) {n : ℕ} (hn : n < 69632 ∨ (2 ^ 17 ≤ n ∧ n < 2 ^ 17 + 2 ^ 16)) :
    vB t (33 * 2 ^ 18 + n) = some (stB t n) := by
  unfold vB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, if_pos hn]

/-- C36: the stream words `69,632 ≤ n < 2^17` (and those from `2^17 + 2^16`) have no place. -/
theorem vB_rec_hi (t : ℕ) {n : ℕ} (h1 : (69632 ≤ n ∧ n < 2 ^ 17) ∨ 2 ^ 17 + 2 ^ 16 ≤ n) (h2 : n < 2 ^ 18) :
    vB t (33 * 2 ^ 18 + n) = none := by
  unfold vB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, if_neg (by omega)]

theorem stB_lo (t : ℕ) {n : ℕ} (hn : n < 2 ^ 17) : stB t n = n + 2 ^ 18 * SPB.streamSlotB t := by
  unfold stB; rw [if_pos hn]

theorem vB_rec_lo (t : ℕ) {n : ℕ} (hn : n < 69632) :
    vB t (33 * 2 ^ 18 + n) = some (n + 2 ^ 18 * SPB.streamSlotB t) := by
  rw [vB_rec t (Or.inl hn), stB_lo t (by omega)]

/-- `stB` is a shift inside an aligned piece of `2^16` stream words. -/
theorem stB_add (t : ℕ) {n x : ℕ} (hx : n % 2 ^ 16 + x < 2 ^ 16) : stB t (n + x) = stB t n + x := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

/-- `comB` is a shift inside an aligned piece of `2^5` `com` words. -/
theorem comB_add (t : ℕ) {w x : ℕ} (hx : w % 2 ^ 5 + x < 2 ^ 5) : comB t (w + x) = comB t w + x := by
  unfold comB
  rw [show (w + x) / 2 ^ 6 = w / 2 ^ 6 by omega, show (w + x) / 2 ^ 5 = w / 2 ^ 5 by omega]
  split_ifs <;> omega

/-- C29: `comB` is a shift inside an aligned `2^6`-word block of `hotBlocksB`. -/
theorem comB_add6 (t : ℕ) {w x : ℕ} (hh : w / 2 ^ 6 ∈ hotBlocksB) (hx : w % 2 ^ 6 + x < 2 ^ 6) :
    comB t (w + x) = comB t w + x := by
  have e : (w + x) / 2 ^ 6 = w / 2 ^ 6 := by omega
  unfold comB
  rw [e, if_pos hh, if_pos hh]
  omega

/-- C29: an aligned `2^6`-word block of `hotBlocksB` lands on an aligned block. -/
theorem comB_dvd6 (t : ℕ) {w : ℕ} (hh : w / 2 ^ 6 ∈ hotBlocksB) (hw : 2 ^ 6 ∣ w) : 2 ^ 6 ∣ comB t w := by
  unfold comB
  rw [if_pos hh]
  omega

theorem stB_lt {t n : ℕ} (ht : t < 2) (hn : n < 2 ^ 18) : stB t n < 2 ^ 23 := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

theorem comB_lt {t w : ℕ} (ht : t < 2) (hw : w < 2 ^ 20) : comB t w < 2 ^ 23 := by
  unfold comB
  split_ifs <;> omega

/-- C29: every place of `comB` leaves room for a block of `2^6` words below `2^23`. -/
theorem comB_le (t w : ℕ) : comB t w + 2 ^ 6 ≤ 2 ^ 23 := by
  unfold comB
  split_ifs <;> omega

/-- A piece of `2^16` stream words lands on an aligned piece. -/
theorem stB_mod (t k : ℕ) (hk : k < 3) : stB t (2 ^ 16 * k) % 2 ^ 15 = 0 := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

theorem comB_mod (t k : ℕ) : comB t (2 ^ 5 * k) % 2 ^ 5 = 0 := by
  unfold comB
  split_ifs <;> omega

end Lvm6.NodeB
