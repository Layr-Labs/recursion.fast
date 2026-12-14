-- Shape B (B1, 3-level rate-jump WHIR): the descent's parts within their budgets at heights up to `26`.
import Lvm6XLv18
import Lvm6FXBDesc

/-!
# The parts at height `26` (`Lvm6.XGB`)

* **`ldF_part24`**: the loader within `ldCap = 2^29` (`ℓ ≤ 26`).
* **`laneBCost_le24`**, **`sbCost_le24`**: the builder within `2^32 + K · 2^(ℓ + 13)` (`ℓ ≤ 26`).
* **`trM_part28`**: a mid-level transition within `trCap = 2^39` (`h + ℓ ≤ 29`, covering B1 level 1 at `h = 23, ℓ = 5`).
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-- **The loader is a part within `ldCap = 2^29`** (`ℓ ≤ 26`). -/
theorem ldF_part24 (tb B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 26) : PartOk (ldF tb B ℓ) ldCap where
  wf := wf_ldF ..
  noLoopT := noLoopT_ldF ..
  outs t := outs_ldF _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [cost_ldF _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- One lane of the builder within `1500 * 2^ℓ` (`ℓ ≤ 26`). -/
theorem laneBCost_le24 {ℓ d : ℕ} (hℓ : ℓ ≤ 26) (hmin : 24 ≤ ℓ) (hd : d + 1 ≤ 2 ^ ℓ) :
    laneBCost (ℓ + 1) ℓ d + 3 ≤ 1500 * 2 ^ ℓ := by
  have hp : 2 ^ ℓ = 64 * 2 ^ (ℓ - 6) := by
    calc
      _ = (2 : ℕ) ^ (6 + (ℓ - 6)) := by rw [show 6 + (ℓ - 6) = ℓ by omega]
      _ = _ := by rw [pow_add]; rfl
  have hq : 262144 ≤ 2 ^ (ℓ - 6) := (show 262144 ≤ 2 ^ 18 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ := Nat.mul_le_mul_right (2 ^ (ℓ - 6)) (show 2926 + 14 * (ℓ + 1) ≤ 3304 by omega)
  have h₂ := Nat.mul_le_mul hℓ (Nat.add_le_add_right h₁ 27)
  unfold laneBCost scanFee
  rw [if_pos (by constructor <;> omega)]
  omega

/-- **The builder within `2^32 + K · (1500 · 2^ℓ)`** at heights up to `26`. -/
theorem sbCost_le24 {ℓ d K : ℕ} (hℓ : ℓ ≤ 26) (hmin : 24 ≤ ℓ) (hd : d + 1 ≤ 2 ^ ℓ) :
    sbCost (ℓ + 1) ℓ d K ≤ 2 ^ 32 + K * (1500 * 2 ^ ℓ) := by
  have hL := laneBCost_le24 hℓ hmin hd
  have hP : 2 ^ ℓ ≤ 67108864 := (Nat.pow_le_pow_right (by norm_num) hℓ).trans (by norm_num)
  have hF : (ℓ + 1 - 1) * (1077 + 45 * (ℓ + 1)) ≤ 26 * 2292 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left K hL
  have e : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  unfold sbCost
  rw [e]
  omega

/-- **A mid-level transition within `trCap = 2^39`** for `h + ℓ ≤ 29` (covers B1 level 1: `h = 23, ℓ = 5`). -/
theorem trM_part28 (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) (hℓ : ℓ ≤ 6) (hc : h + ℓ ≤ 29) : PartOk (trM κ' ℓ' ℓ colB' str' hA colB str h bf ch tb tS) trCap := by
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
    have hp : 2 ^ (h + (0 + ℓ)) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := Nat.mul_le_mul hℓ (show 43 + 152 * 2 ^ (h + (0 + ℓ)) ≤ 43 + 152 * 2 ^ 29 by omega)
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [trM, trIR, cost, trCap]
    norm_num at h1 h2 c1 cg ⊢
    omega

end Lvm6.XGB
