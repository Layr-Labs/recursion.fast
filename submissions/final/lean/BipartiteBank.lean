import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean charging for Merkle queries

Adapted from sean-regents' bank lemmas as used by GumbiiDigital in
Layr-Labs/recursion.fast commit 3ef0ed40184f4bd8c9d14b552a85f5512e3e7107.

The bank reserves the excess draw risk for every remaining oracle query.
A hit can increase that risk. The two lemmas below bound the expected
increase, first for a single term and then summed over the answer space.
Includes the 2-level drift generalization (`bank_step_drift_le`,
`bank_step_drift_sum_le`) for smooth linear-ramp capped birthday potentials.
-/

set_option autoImplicit false

namespace Lvm.Bank

open scoped NNReal

/-- **Bank step** (one bank term). With hit chance `p`, a multiplier `W ≥ 1` that a hit raises to at most
`W·(1 + φ)`, `t < N` and `p·(N − t − 1)·φ ≤ β ≤ 1`, the expected bank `ε·(N − |L|)·(W − 1)` after the step is at most
the bank before plus `ε·β`. -/
theorem bank_step_le {ε W φ p β : ℝ≥0} {N t : ℕ} (ht : t < N) (hW : 1 ≤ W) (hp : p ≤ 1)
    (hβ : p * ((N - t - 1 : ℕ) : ℝ≥0) * φ ≤ β) (hβ1 : β ≤ 1) :
    (1 - p) * (ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W - 1)) +
        p * (ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + φ) - 1)) ≤
      ε * ((N - t : ℕ) : ℝ≥0) * (W - 1) + ε * β := by
  have hWφ : 1 ≤ W * (1 + φ) := hW.trans (le_mul_of_one_le_right (by positivity) le_self_add)
  rw [show N - t = (N - t - 1) + 1 by omega]
  generalize N - t - 1 = m0 at hβ ⊢
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub hp, NNReal.coe_sub hW, NNReal.coe_sub hWφ]
  set m : ℝ := (m0 : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hε : (0 : ℝ) ≤ ε := NNReal.coe_nonneg _
  have hφ : (0 : ℝ) ≤ φ := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := NNReal.coe_nonneg _
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hβ' : (p : ℝ) * m * φ ≤ β := by exact_mod_cast hβ
  have hβ1' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have h1 : (ε : ℝ) * W * (p * m * φ) ≤ ε * W * β :=
    mul_le_mul_of_nonneg_left hβ' (mul_nonneg hε (by linarith))
  have h2 : (ε : ℝ) * (W - 1) * β ≤ ε * (W - 1) * 1 :=
    mul_le_mul_of_nonneg_left hβ1' (mul_nonneg hε (by linarith))
  nlinarith [h1, h2]

/-- **Bank step, sum form.** Over the `M` answers, if at most `c` of them are hits (the bank becomes at most
`ε·(N − t − 1)·(W·(1 + φ) − 1)`) and every other answer leaves the bank at most `ε·(N − t − 1)·(W − 1)`, with
`c/M·(N − t − 1)·φ ≤ β ≤ 1`, then the summed bank is at most `(ε·(N − t)·(W − 1) + ε·β)·M`. -/
theorem bank_step_sum_le {A : Type} [Fintype A] {M : ℕ} (hM : Fintype.card A = M) (hM0 : 0 < M)
    {ε W φ β : ℝ≥0} {N t : ℕ} (ht : t < N) (hW : 1 ≤ W) (B : A → ℝ≥0)
    (hit : A → Prop) [DecidablePred hit] (c : ℕ) (hc : (Finset.univ.filter hit).card ≤ c) (hcM : c ≤ M)
    (hB0 : ∀ a, ¬ hit a → B a ≤ ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W - 1))
    (hB1 : ∀ a, hit a → B a ≤ ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + φ) - 1))
    (hβ : (c : ℝ≥0) / M * ((N - t - 1 : ℕ) : ℝ≥0) * φ ≤ β) (hβ1 : β ≤ 1) :
    ∑ a, B a ≤ (ε * ((N - t : ℕ) : ℝ≥0) * (W - 1) + ε * β) * M := by
  classical
  set lo := ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W - 1)
  set hi := ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + φ) - 1)
  have hWφ : 1 ≤ W * (1 + φ) := hW.trans (le_mul_of_one_le_right (by positivity) le_self_add)
  have hlohi : lo ≤ hi := by
    refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
    exact le_mul_of_one_le_right (by positivity) le_self_add
  set k := (Finset.univ.filter hit).card
  have hsum : ∑ a, B a ≤ (k : ℝ≥0) * hi + ((M - k : ℕ) : ℝ≥0) * lo := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ hit]
    refine add_le_add ?_ ?_
    · calc ∑ a ∈ Finset.univ.filter hit, B a ≤ ∑ _a ∈ Finset.univ.filter hit, hi :=
            Finset.sum_le_sum fun a ha => hB1 a (Finset.mem_filter.mp ha).2
        _ = (k : ℝ≥0) * hi := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ a ∈ Finset.univ.filter (fun a => ¬ hit a), B a
            ≤ ∑ _a ∈ Finset.univ.filter (fun a => ¬ hit a), lo :=
            Finset.sum_le_sum fun a ha => hB0 a (Finset.mem_filter.mp ha).2
        _ = ((M - k : ℕ) : ℝ≥0) * lo := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_not, Finset.card_sdiff_of_subset
              (Finset.filter_subset _ _), Finset.card_univ, hM]
  -- replace `k` by `c` (more hits only raise the bound, since `lo ≤ hi`)
  have hkc : k ≤ c := hc
  have hmono : (k : ℝ≥0) * hi + ((M - k : ℕ) : ℝ≥0) * lo ≤ (c : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo := by
    have hsplit : ((M - k : ℕ) : ℝ≥0) = ((M - c : ℕ) : ℝ≥0) + ((c - k : ℕ) : ℝ≥0) := by
      rw [← Nat.cast_add]; congr 1; omega
    have hc' : (c : ℝ≥0) = (k : ℝ≥0) + ((c - k : ℕ) : ℝ≥0) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hsplit, hc']
    calc (k : ℝ≥0) * hi + (((M - c : ℕ) : ℝ≥0) + ((c - k : ℕ) : ℝ≥0)) * lo
        = (k : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo + ((c - k : ℕ) : ℝ≥0) * lo := by ring
      _ ≤ (k : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo + ((c - k : ℕ) : ℝ≥0) * hi := by gcongr
      _ = ((k : ℝ≥0) + ((c - k : ℕ) : ℝ≥0)) * hi + ((M - c : ℕ) : ℝ≥0) * lo := by ring
  refine hsum.trans (hmono.trans ?_)
  -- the averaged step is `bank_step_le` at `p = c/M`
  have hMpos : (0 : ℝ≥0) < M := by exact_mod_cast hM0
  have hp1 : (c : ℝ≥0) / M ≤ 1 := by
    rw [div_le_one hMpos]; exact_mod_cast hcM
  have hstep := bank_step_le (ε := ε) (W := W) (φ := φ) (p := (c : ℝ≥0) / M) (β := β) ht hW hp1 hβ hβ1
  have hMc : ((M - c : ℕ) : ℝ≥0) = (1 - (c : ℝ≥0) / M) * M := by
    rw [tsub_mul, one_mul, div_mul_cancel₀ _ hMpos.ne']
    simp
  have hc2 : (c : ℝ≥0) = (c : ℝ≥0) / M * M := by rw [div_mul_cancel₀ _ hMpos.ne']
  calc (c : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo
      = ((1 - (c : ℝ≥0) / M) * lo + (c : ℝ≥0) / M * hi) * M := by
        rw [hMc]; nth_rewrite 1 [hc2]; ring
    _ ≤ (ε * ((N - t : ℕ) : ℝ≥0) * (W - 1) + ε * β) * M := by
        gcongr

/-- **Two-level bank step** (base deterministic drift `φ₀` plus additional hit jump `Δ`).
When `(N - t - 1) * (φ₀ + p * Δ) ≤ β ≤ 1` and `W ≥ 1`, the expected bank after one step
is at most the bank before plus `ε · β`. -/
theorem bank_step_drift_le {ε W φ₀ Δ p β : ℝ≥0} {N t : ℕ} (ht : t < N) (hW : 1 ≤ W) (hp : p ≤ 1)
    (hβ : ((N - t - 1 : ℕ) : ℝ≥0) * (φ₀ + p * Δ) ≤ β) (hβ1 : β ≤ 1) :
    (1 - p) * (ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + φ₀) - 1)) +
        p * (ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + (φ₀ + Δ)) - 1)) ≤
      ε * ((N - t : ℕ) : ℝ≥0) * (W - 1) + ε * β := by
  have hW0 : 1 ≤ W * (1 + φ₀) := hW.trans (le_mul_of_one_le_right (by positivity) le_self_add)
  have hW1 : 1 ≤ W * (1 + (φ₀ + Δ)) := hW.trans (le_mul_of_one_le_right (by positivity) le_self_add)
  rw [show N - t = (N - t - 1) + 1 by omega]
  generalize N - t - 1 = m0 at hβ ⊢
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub hp, NNReal.coe_sub hW, NNReal.coe_sub hW0, NNReal.coe_sub hW1]
  set m : ℝ := (m0 : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hε : (0 : ℝ) ≤ ε := NNReal.coe_nonneg _
  have hφ₀ : (0 : ℝ) ≤ φ₀ := NNReal.coe_nonneg _
  have hΔ : (0 : ℝ) ≤ Δ := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := NNReal.coe_nonneg _
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hβ' : m * ((φ₀ : ℝ) + (p : ℝ) * (Δ : ℝ)) ≤ β := by exact_mod_cast hβ
  have hβ1' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have h1 : (ε : ℝ) * W * (m * ((φ₀ : ℝ) + (p : ℝ) * (Δ : ℝ))) ≤ ε * W * β :=
    mul_le_mul_of_nonneg_left hβ' (mul_nonneg hε (by linarith))
  have h2 : (ε : ℝ) * (W - 1) * β ≤ ε * (W - 1) * 1 :=
    mul_le_mul_of_nonneg_left hβ1' (mul_nonneg hε (by linarith))
  nlinarith [h1, h2]

/-- **Two-level bank step, sum form.** Over the `M` answers, if at most `c` answers are hits
(bank `≤ ε·(N-t-1)·(W·(1+(φ₀+Δ))-1)`) and all other answers satisfy `bank ≤ ε·(N-t-1)·(W·(1+φ₀)-1)`
with `(N-t-1)·(φ₀ + (c/M)·Δ) ≤ β ≤ 1`, then the summed bank is at most
`(ε·(N-t)·(W-1) + ε·β)·M`. -/
theorem bank_step_drift_sum_le {A : Type} [Fintype A] {M : ℕ} (hM : Fintype.card A = M) (hM0 : 0 < M)
    {ε W φ₀ Δ β : ℝ≥0} {N t : ℕ} (ht : t < N) (hW : 1 ≤ W) (B : A → ℝ≥0)
    (hit : A → Prop) [DecidablePred hit] (c : ℕ) (hc : (Finset.univ.filter hit).card ≤ c) (hcM : c ≤ M)
    (hB0 : ∀ a, ¬ hit a → B a ≤ ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + φ₀) - 1))
    (hB1 : ∀ a, hit a → B a ≤ ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + (φ₀ + Δ)) - 1))
    (hβ : ((N - t - 1 : ℕ) : ℝ≥0) * (φ₀ + (c : ℝ≥0) / M * Δ) ≤ β) (hβ1 : β ≤ 1) :
    ∑ a, B a ≤ (ε * ((N - t : ℕ) : ℝ≥0) * (W - 1) + ε * β) * M := by
  classical
  set lo := ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + φ₀) - 1)
  set hi := ε * ((N - t - 1 : ℕ) : ℝ≥0) * (W * (1 + (φ₀ + Δ)) - 1)
  have hlohi : lo ≤ hi := by
    refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
    gcongr
    exact le_self_add
  set k := (Finset.univ.filter hit).card
  have hsum : ∑ a, B a ≤ (k : ℝ≥0) * hi + ((M - k : ℕ) : ℝ≥0) * lo := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ hit]
    refine add_le_add ?_ ?_
    · calc ∑ a ∈ Finset.univ.filter hit, B a ≤ ∑ _a ∈ Finset.univ.filter hit, hi :=
            Finset.sum_le_sum fun a ha => hB1 a (Finset.mem_filter.mp ha).2
        _ = (k : ℝ≥0) * hi := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ a ∈ Finset.univ.filter (fun a => ¬ hit a), B a
            ≤ ∑ _a ∈ Finset.univ.filter (fun a => ¬ hit a), lo :=
            Finset.sum_le_sum fun a ha => hB0 a (Finset.mem_filter.mp ha).2
        _ = ((M - k : ℕ) : ℝ≥0) * lo := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_not, Finset.card_sdiff_of_subset
              (Finset.filter_subset _ _), Finset.card_univ, hM]
  have hkc : k ≤ c := hc
  have hmono : (k : ℝ≥0) * hi + ((M - k : ℕ) : ℝ≥0) * lo ≤ (c : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo := by
    have hsplit : ((M - k : ℕ) : ℝ≥0) = ((M - c : ℕ) : ℝ≥0) + ((c - k : ℕ) : ℝ≥0) := by
      rw [← Nat.cast_add]; congr 1; omega
    have hc' : (c : ℝ≥0) = (k : ℝ≥0) + ((c - k : ℕ) : ℝ≥0) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hsplit, hc']
    calc (k : ℝ≥0) * hi + (((M - c : ℕ) : ℝ≥0) + ((c - k : ℕ) : ℝ≥0)) * lo
        = (k : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo + ((c - k : ℕ) : ℝ≥0) * lo := by ring
      _ ≤ (k : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo + ((c - k : ℕ) : ℝ≥0) * hi := by gcongr
      _ = ((k : ℝ≥0) + ((c - k : ℕ) : ℝ≥0)) * hi + ((M - c : ℕ) : ℝ≥0) * lo := by ring
  refine hsum.trans (hmono.trans ?_)
  have hMpos : (0 : ℝ≥0) < M := by exact_mod_cast hM0
  have hp1 : (c : ℝ≥0) / M ≤ 1 := by
    rw [div_le_one hMpos]; exact_mod_cast hcM
  have hstep := bank_step_drift_le (ε := ε) (W := W) (φ₀ := φ₀) (Δ := Δ) (p := (c : ℝ≥0) / M) (β := β) ht hW hp1 hβ hβ1
  have hMc : ((M - c : ℕ) : ℝ≥0) = (1 - (c : ℝ≥0) / M) * M := by
    rw [tsub_mul, one_mul, div_mul_cancel₀ _ hMpos.ne']
    simp
  have hc2 : (c : ℝ≥0) = (c : ℝ≥0) / M * M := by rw [div_mul_cancel₀ _ hMpos.ne']
  calc (c : ℝ≥0) * hi + ((M - c : ℕ) : ℝ≥0) * lo
      = ((1 - (c : ℝ≥0) / M) * lo + (c : ℝ≥0) / M * hi) * M := by
        rw [hMc]; nth_rewrite 1 [hc2]; ring
    _ ≤ (ε * ((N - t : ℕ) : ℝ≥0) * (W - 1) + ε * β) * M := by
        gcongr

end Lvm.Bank
