-- Relocation map behind `viewB` (`M = 22`, `placeB` -> `place17`) with `B = 64` `com` repacking (`comBOpt`) and `W = h42` bit-plane superposition.
import Lvm6NodeBView

/-!
# Relocation: `viewB t q w = (vB t w).elim 0 q + wViewB t q w` (`M = 22`)

* `vB t w : Option ℕ`: the B word that `viewB t` reads directly at P17 word `w` (`SP`, `X`, `STREAM`, `Y`, repacked non-bit `com`).
* **`viewB_eq_vB_add_wViewB`**, **`viewB_eq_vB_of_lt`**, **`viewB_of_vB_rec`**, **`comBOpt_lt`**, **`vB_lt`** (`i < 2^22`), **`vB_rec`**.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open LeanVM.Parameters

/-- The B word read by `viewB t` at P17 word `w` (`none`: read as `0`). -/
def vB (t w : ℕ) : Option ℕ :=
  if 2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 then
    let u := w - 2 ^ 21
    some (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (u / 2 ^ 12))
  else if 2 ^ 21 + 200 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10 then
    let u := w - (2 ^ 21 + 200 * 2 ^ 12)
    some (u % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (928 + u / 2 ^ 10))
  else if 45 * 2 ^ 16 ≤ w ∧ w < 46 * 2 ^ 16 then
    some (stB t (w - 45 * 2 ^ 16))
  else if 2 ^ 21 + 224 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 224 * 2 ^ 12 + 25 * 2 ^ 12 then
    let u := w - (2 ^ 21 + 224 * 2 ^ 12)
    some (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (200 + u / 2 ^ 12))
  else if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 14 * 2 ^ 16 then
    comBOpt t (w - 3 * 2 ^ 20)
  else none

/-- **The cell-reading law of the view** (additive `W = h42` superposition on `com`). -/
theorem viewB_eq_vB_add_wViewB (t : ℕ) (q : Stack) (w : ℕ) :
    viewB t q w = (vB t w).elim 0 q + wViewB t q w := by
  unfold viewB vB wViewB
  by_cases hw : 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 14 * 2 ^ 16
  · have h1 : ¬(2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12) := by omega
    have h2 : ¬(2 ^ 21 + 200 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10) := by omega
    have h3 : ¬(45 * 2 ^ 16 ≤ w ∧ w < 46 * 2 ^ 16) := by omega
    have h4 : ¬(2 ^ 21 + 224 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 224 * 2 ^ 12 + 25 * 2 ^ 12) := by omega
    simp only [h1, h2, h3, h4, hw, and_self, ↓reduceIte]
  · simp only [hw, ↓reduceIte, add_zero]
    split_ifs <;> rfl

theorem wViewB_eq_zero_of_lt (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 3 * 2 ^ 20) : wViewB t q w = 0 := by
  unfold wViewB
  rw [if_neg (by omega)]

theorem viewB_eq_vB_of_lt (t : ℕ) (q : Stack) {w : ℕ} (hw : w < 3 * 2 ^ 20) :
    viewB t q w = (vB t w).elim 0 q := by
  rw [viewB_eq_vB_add_wViewB, wViewB_eq_zero_of_lt t q hw, add_zero]

theorem viewB_rec (t : ℕ) (q : Stack) {n : ℕ} (hn : n < 2 ^ 16) :
    viewB t q (45 * 2 ^ 16 + n) = q (stB t n) := by
  rw [viewB_eq_vB_of_lt t q (by omega)]
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  rfl

theorem comBOpt_lt {t u i : ℕ} (h : comBOpt t u = some i) : i < 2 ^ 22 := by
  unfold comBOpt at h
  cases hcp : comPage t (u / 64) with
  | none => simp [hcp] at h
  | some d =>
    simp only [hcp] at h
    split_ifs at h with hd
    cases h; omega

theorem vB_lt {t w i : ℕ} (ht : t < 2) (h : vB t w = some i) : i < 2 ^ 22 := by
  unfold vB at h
  dsimp only at h
  split_ifs at h
  · cases h; omega
  · cases h; omega
  · cases h; unfold stB SPB.streamSlotB; split_ifs <;> omega
  · cases h; omega
  · exact comBOpt_lt h

theorem vB_rec (t : ℕ) {n : ℕ} (hn : n < 2 ^ 16) :
    vB t (45 * 2 ^ 16 + n) = some (stB t n) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem stB_lt {t n : ℕ} (ht : t < 2) (hn : n < 2 ^ 16) : stB t n < 2 ^ 22 := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

theorem stB_add (t n x : ℕ) : stB t (n + x) = stB t n + x := by
  unfold stB; omega

end Lvm6.NodeB
