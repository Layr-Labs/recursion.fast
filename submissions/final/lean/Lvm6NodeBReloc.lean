-- Relocation map behind `viewB` (`M = 22`, `placeB` -> `place17`): zero `comRuns`, zero `comDead`, zero counts.
import Lvm6NodeBView

/-!
# Relocation: `viewB t q w = q (vB t w)` on the five mapped regions (`M = 22`)

* `vB t w : Option ℕ`: the B word that `viewB t` reads at P17 word `w` (`SP`, `X`, `STREAM`, `Y`, `com` < `13·2^16`).
* **`viewB_eq_vB`**, **`viewB_of_vB`**, **`vB_lt`** (`i < 2^22`), **`vB_rec`**, **`vB_com`**.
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
  else if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 13 * 2 ^ 16 then
    some (comB t (w - 3 * 2 ^ 20))
  else none

/-- **The cell-reading law of the view.** -/
theorem viewB_eq_vB (t : ℕ) (q : Stack) (w : ℕ) : viewB t q w = (vB t w).elim 0 q := by
  unfold viewB vB
  split_ifs <;> rfl

theorem viewB_of_vB {t : ℕ} (q : Stack) {w i : ℕ} (h : vB t w = some i) : viewB t q w = q i := by
  rw [viewB_eq_vB, h]; rfl

theorem vB_lt {t w i : ℕ} (ht : t < 2) (h : vB t w = some i) : i < 2 ^ 22 := by
  unfold vB at h
  dsimp only at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    (try simp only [stB, SPB.streamSlotB]) <;> (try split_ifs) <;>
    first | omega | exact lt_trans (comB_bound ht (by omega)) (by norm_num)

theorem vB_rec (t : ℕ) {n : ℕ} (hn : n < 2 ^ 16) :
    vB t (45 * 2 ^ 16 + n) = some (stB t n) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem vB_com (t : ℕ) {u : ℕ} (hu : u < 13 * 2 ^ 16) :
    vB t (3 * 2 ^ 20 + u) = some (comB t u) := by
  unfold vB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem stB_lt {t n : ℕ} (ht : t < 2) (hn : n < 2 ^ 16) : stB t n < 2 ^ 22 := by
  unfold stB SPB.streamSlotB
  split_ifs <;> omega

theorem comB_lt {t u : ℕ} (ht : t < 2) (hu : u < 13 * 2 ^ 16) : comB t u < 2 ^ 22 := by
  exact lt_trans (comB_bound ht hu) (by norm_num)

theorem stB_add (t n x : ℕ) : stB t (n + x) = stB t n + x := by
  unfold stB; omega

theorem comB_add (t : ℕ) {u x : ℕ} (hx : u % 512 + x < 512) : comB t (u + x) = comB t u + x := by
  unfold comB
  rw [show (u + x) / 512 = u / 512 by omega, show (u + x) % 512 = u % 512 + x by omega]
  omega

end Lvm6.NodeB
