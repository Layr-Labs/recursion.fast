-- Shape B (B1, 3-level rate-jump WHIR): the descent's parts within their budgets at heights up to `25`.
import Lvm6XLv18
import Lvm6FXBDesc

/-!
# The parts at height `25` (`Lvm6.XGB`)

* **`ldF_part24`**: the loader within `ldCap = 2^29` (`ℓ ≤ 25`).
* **`laneBCost_le24`**, **`sbCost_le24`**: the builder within `2^31 + K · 2^(ℓ + 13)` (`ℓ ≤ 25`).
* **`trM_part28`**: a mid-level transition within `trCap = 2^39` (`h + ℓ ≤ 28`, covering B1 level 1 at `h = 23, ℓ = 5`).
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-- **The loader is a part within `ldCap = 2^29`** (`ℓ ≤ 25`). -/
theorem ldF_part24 (tb B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 25) : PartOk (ldF tb B ℓ) ldCap where
  wf := wf_ldF ..
  noLoopT := noLoopT_ldF ..
  outs t := outs_ldF _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [cost_ldF _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- One lane of the builder within `3300 * 2^ℓ` (`ℓ ≤ 25`). -/
theorem laneBCost_le24 {ℓ d : ℕ} (hℓ : ℓ ≤ 25) (hd : d + 1 ≤ 2 ^ ℓ) :
    laneBCost (ℓ + 1) ℓ d + 3 ≤ 3300 * 2 ^ ℓ := by
  by_cases h5 : ℓ < 5
  · interval_cases ℓ <;> (unfold laneBCost pairFee; norm_num at hd ⊢; omega)
  · have hP1 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
      ring
    have hP : 3300 * 2 ^ ℓ = 6600 * 2 ^ (ℓ - 1) := by rw [hP1]; ring
    have hH16 : 16 ≤ 2 ^ (ℓ - 1) := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold laneBCost
    rw [hP, hP1]
    rw [hP1] at hd
    generalize 2 ^ (ℓ - 1) = H at hd hH16 ⊢
    have h1 : (pairFee (ℓ + 1) ℓ) * H ≤ 243 * H := Nat.mul_le_mul_right H (by unfold pairFee; split <;> omega)
    have h2 : ℓ * ((pairFee (ℓ + 1) ℓ) * H + 27) ≤ 25 * (243 * H + 27) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **The builder within `2^31 + K · (3300 · 2^ℓ)`** at heights up to `25`. -/
theorem sbCost_le24 {ℓ d K : ℕ} (hℓ : ℓ ≤ 25) (hd : d + 1 ≤ 2 ^ ℓ) :
    sbCost (ℓ + 1) ℓ d K ≤ 2 ^ 31 + K * (3300 * 2 ^ ℓ) := by
  have hL := laneBCost_le24 hℓ hd
  have hP : 2 ^ ℓ ≤ 33554432 := (Nat.pow_le_pow_right (by norm_num) hℓ).trans (by norm_num)
  have hF : (ℓ + 1 - 1) * (1077 + 45 * (ℓ + 1)) ≤ 25 * 2247 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left K hL
  have e : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  unfold sbCost
  rw [e]
  omega

/-- **A mid-level transition within `trCap = 2^39`** for `h + ℓ ≤ 28` (covers B1 level 1: `h = 23, ℓ = 5`). -/
theorem trM_part28 (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) (hℓ : ℓ ≤ 6) (hc : h + ℓ ≤ 28) : PartOk (trM κ' ℓ' ℓ colB' str' hA colB str h bf ch tb tS) trCap := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' ℓ colB' str' hA colB str (by omega) (by omega)
  have tw := part_tabsIR ℓ 0 tb tS bf 0 ℓ
  refine ⟨⟨hg.wf, wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [trM, trIR, outs, hg.outs, outs_foldsIR, (part_tabsIR ℓ 0 tb tS bf t ℓ).2.2.1, Nat.add_zero]
  · have c1 := cost_foldsIR_le h t 0 ℓ bf ch (by omega)
    have c2 := (part_tabsIR ℓ 0 tb tS bf t ℓ).2.2.2
    have cg := hg.cost t
    have hp : 2 ^ (h + (0 + ℓ)) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := Nat.mul_le_mul hℓ (show 43 + 152 * 2 ^ (h + (0 + ℓ)) ≤ 43 + 152 * 2 ^ 28 by omega)
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [trM, trIR, cost, trCap]
    norm_num at h1 h2 c1 cg ⊢
    omega

end Lvm6.XGB
