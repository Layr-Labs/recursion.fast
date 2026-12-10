-- New for H6 (shape B): the index map behind `viewB` (P17 word → B word) and the cell-reading law, for relocating
-- P17 facts on copy `t`'s view to the B stack (plan item A, LOG-L1 round 8).
import Lvm6NodeBView

/-!
# Relocation: `viewB t q w = q (wB t w)` on the six mapped regions

* `vB t w : Option ℕ`: the B word that `viewB t` reads at P17 word `w` (`none` outside the six regions: stream/C_rec
  window, SP's sp-slots below 50, com, Y, counts, X).
* **`viewB_eq_vB`**: `viewB t q w = (vB t w).elim 0 q`; **`viewB_of_vB`**: `vB t w = some i → viewB t q w = q i`.
* `vB_com`, `vB_rec`: the com region `[9·2^20, 10·2^20)` → `w − 9·2^20 + 2^20 t`; the C_rec window `33·2^18 + n`
  (`n < 2^18`) → `n + 2^18 (14 + t)` (STREAM t).
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters

/-- The B word read by `viewB t` at P17 word `w` (`none`: read as `0`). -/
def vB (t w : ℕ) : Option ℕ :=
  if 33 * 2 ^ 18 ≤ w ∧ w < 34 * 2 ^ 18 then some (w - 33 * 2 ^ 18 + 2 ^ 18 * (14 + t))
  else if 17 * 2 ^ 19 ≤ w ∧ w < 17 * 2 ^ 19 + 50 * 2 ^ 13 then
    some ((w - 17 * 2 ^ 19) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * spSlotB ((w - 17 * 2 ^ 19) / 2 ^ 13) + 2 ^ 21 * 2)
  else if 9 * 2 ^ 20 ≤ w ∧ w < 10 * 2 ^ 20 then some (w - 9 * 2 ^ 20 + 2 ^ 20 * t)
  else if 40 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 then
    some ((w - 40 * 2 ^ 18) % 2 ^ 13 + 2 ^ 13 * t + 2 ^ 14 * (192 + (w - 40 * 2 ^ 18) / 2 ^ 13))
  else if 41 * 2 ^ 18 ≤ w ∧ w < 41 * 2 ^ 18 + 8192 then some (w - 41 * 2 ^ 18 + (2 ^ 21 + 2 ^ 16 + 8192 * t))
  else if 42 * 2 ^ 18 ≤ w ∧ w < 43 * 2 ^ 18 then
    some ((w - 42 * 2 ^ 18) % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (2 ^ 10 + (w - 42 * 2 ^ 18) / 2 ^ 10))
  else none

/-- **The cell-reading law of the view.** -/
theorem viewB_eq_vB (t : ℕ) (q : Stack) (w : ℕ) : viewB t q w = (vB t w).elim 0 q := by
  unfold viewB vB
  split_ifs <;> rfl

theorem viewB_of_vB {t : ℕ} (q : Stack) {w i : ℕ} (h : vB t w = some i) : viewB t q w = q i := by
  rw [viewB_eq_vB, h]; rfl

theorem vB_com (t : ℕ) {w : ℕ} (h1 : 9 * 2 ^ 20 ≤ w) (h2 : w < 10 * 2 ^ 20) :
    vB t w = some (w - 9 * 2 ^ 20 + 2 ^ 20 * t) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem vB_rec (t : ℕ) {n : ℕ} (hn : n < 2 ^ 18) :
    vB t (33 * 2 ^ 18 + n) = some (n + 2 ^ 18 * (14 + t)) := by
  unfold vB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

end Lvm6.NodeB
