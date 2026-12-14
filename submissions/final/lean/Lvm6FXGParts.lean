-- New for P17F (LEAN stream, X): the descent's parts within their budgets at heights up to `22` (the `ℓ ≤ 21` lemmas
-- of `Lvm6XDescFold`/`Lvm6XDescSbW`/`Lvm6XGlue` at `P17H`'s level-0 height `22`).
import Lvm6XLv18

/-!
# The parts at height `22`

* **`ldF_part22`**: the loader within `ldCap` (`ℓ ≤ 22`).
* **`laneBCost_le22`**, **`sbCost_le22`**: the builder within `2^28 + K · 2^(ℓ + 13)` (`ℓ ≤ 22`; the fixed part
  `39 · 2^22` exceeds `P17`'s `2^27`).
* **`tr0M_part22`**: level 0's transition (glue, expansion, six folds, tables) within `trCap` at height `22`.
-/

set_option autoImplicit false

namespace Lvm6.XG

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-- **The loader is a part within `ldCap`** (`ℓ ≤ 22`). -/
theorem ldF_part22 (tb B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 22) : PartOk (ldF tb B ℓ) ldCap where
  wf := wf_ldF ..
  noLoopT := noLoopT_ldF ..
  outs t := outs_ldF _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [cost_ldF _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- One lane of the builder within `2^(ℓ + 13)` (`ℓ ≤ 22`). -/
theorem laneBCost_le22 {ℓ d : ℕ} (hℓ : ℓ ≤ 22) (hd : d + 1 ≤ 2 ^ ℓ) :
    laneBCost (ℓ + 1) ℓ d + 3 ≤ 2 ^ (ℓ + 13) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · unfold laneBCost scanFee
    rw [if_neg (by omega)]
    unfold pairFee
    norm_num at hd ⊢
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have hP : 2 ^ (k + 1 + 13) = 16384 * 2 ^ k := by rw [pow_add, pow_succ]; ring
    have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hH : k + 1 - 1 = k := by omega
    unfold laneBCost scanFee
    rw [if_neg (by omega)]
    rw [hH, hP, hP1]
    rw [hP1] at hd
    generalize 2 ^ k = H at hd ⊢
    have h1 : (pairFee (k + 1 + 1) (k + 1)) * H ≤ 527 * H := Nat.mul_le_mul_right H (by unfold pairFee; split <;> omega)
    have h2 : (k + 1) * ((pairFee (k + 1 + 1) (k + 1)) * H + 27) ≤ 22 * (527 * H + 27) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **The builder within `2^28 + K · 2^(ℓ + 13)`** at heights up to `22`. -/
theorem sbCost_le22 {ℓ d K : ℕ} (hℓ : ℓ ≤ 22) (hd : d + 1 ≤ 2 ^ ℓ) :
    sbCost (ℓ + 1) ℓ d K ≤ 2 ^ 28 + K * 2 ^ (ℓ + 13) := by
  have hL := laneBCost_le22 hℓ hd
  have hP : 2 ^ ℓ ≤ 4194304 := (Nat.pow_le_pow_right (by norm_num) hℓ).trans (by norm_num)
  have hF : (ℓ + 1 - 1) * (1077 + 45 * (ℓ + 1)) ≤ 22 * 2112 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left K hL
  have e : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  unfold sbCost
  rw [e]
  omega

/-- **Level 0's transition at height `22` within `trCap`**: the glue, the expansion (`1955 · 2^22`), six folds
(`≤ 6 · (43 + 152 · 2^28)`) and the tables. -/
theorem tr0M_part22 (κ' ℓ' colB' str' hA colB str base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) : PartOk (tr0M κ' ℓ' colB' str' hA colB str 22 base bf ch tb tS) trCap := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' 6 colB' str' hA colB str (by omega) (by norm_num)
  have tw := part_tabsIR 6 0 tb tS bf 0 6
  refine ⟨⟨hg.wf, wf_expIR .., wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_expIR .., noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [tr0M, tr0IR, trIR, outs, hg.outs, outs_expIR, outs_foldsIR, (part_tabsIR 6 0 tb tS bf t 6).2.2.1,
      Nat.add_zero]
  · have e1 := cost_expIR 22 base (bf 0) t (by norm_num)
    have c1 := cost_foldsIR_le 22 t 0 6 bf ch (by norm_num)
    have c2 := (part_tabsIR 6 0 tb tS bf t 6).2.2.2
    have cg := hg.cost t
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [tr0M, tr0IR, trIR, cost, trCap]
    norm_num at this c1 e1 cg ⊢
    omega

end Lvm6.XG
