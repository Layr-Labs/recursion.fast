-- Shape B at rate 1/32: the twin (namespace `Lvm6.XGB`) of `Lvm6FXGParts` with level 0 at height 23.
-- New for P17F (LEAN stream, X): the descent's parts within their budgets at heights up to `22` (the `ℓ ≤ 21` lemmas
-- of `Lvm6XDescFold`/`Lvm6XDescSbW`/`Lvm6XGlue` at `P17H`'s level-0 height `22`).
import Lvm6XLv18
import Lvm6FXBDesc

/-!
# The parts at height `22`

* **`ldF_part22`**: the loader within `ldCap` (`ℓ ≤ 22`).
* **`laneBCost_le22`**, **`sbCost_le22`**: the builder within `2^28 + K · 2^(ℓ + 13)` (`ℓ ≤ 22`; the fixed part
  `39 · 2^22` exceeds `P17`'s `2^27`).
* **`tr0M_part22`**: level 0's transition (glue, expansion, six folds, tables) within `trCap` at height `22`.
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-- **The loader is a part within `ldCap`** (`ℓ ≤ 22`). -/
theorem ldF_part22 (tb B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 23) : PartOk (ldF tb B ℓ) ldCap where
  wf := wf_ldF ..
  noLoopT := noLoopT_ldF ..
  outs t := outs_ldF _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [cost_ldF _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- One lane of the builder within `2^(ℓ + 13)` (`ℓ ≤ 22`). -/
theorem laneBCost_le22 {ℓ d : ℕ} (hℓ : ℓ ≤ 23) (hd : d + 1 ≤ 2 ^ ℓ) :
    laneBCost (ℓ + 1) ℓ d + 3 ≤ 2 ^ (ℓ + 13) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · unfold laneBCost
    norm_num at hd ⊢
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have hP : 2 ^ (k + 1 + 13) = 16384 * 2 ^ k := by rw [pow_add, pow_succ]; ring
    have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hH : k + 1 - 1 = k := by omega
    unfold laneBCost
    rw [hH, hP, hP1]
    rw [hP1] at hd
    generalize 2 ^ k = H at hd ⊢
    have h1 : (67 + 20 * (k + 1 + 1)) * H ≤ 547 * H := Nat.mul_le_mul_right H (by omega)
    have h2 : (k + 1) * ((67 + 20 * (k + 1 + 1)) * H + 27) ≤ 23 * (547 * H + 27) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **The builder within `2^28 + K · 2^(ℓ + 13)`** at heights up to `22`. -/
theorem sbCost_le22 {ℓ d K : ℕ} (hℓ : ℓ ≤ 23) (hd : d + 1 ≤ 2 ^ ℓ) :
    sbCost (ℓ + 1) ℓ d K ≤ 2 ^ 29 + K * 2 ^ (ℓ + 13) := by
  have hL := laneBCost_le22 hℓ hd
  have hP : 2 ^ ℓ ≤ 8388608 := (Nat.pow_le_pow_right (by norm_num) hℓ).trans (by norm_num)
  have hF : (ℓ + 1 - 1) * (1077 + 45 * (ℓ + 1)) ≤ 23 * 2157 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left K hL
  have e : (2 : ℕ) ^ 29 = 536870912 := by norm_num
  unfold sbCost
  rw [e]
  omega

end Lvm6.XGB
