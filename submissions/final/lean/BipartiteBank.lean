import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bank of MCHG mean charging: abstract step inequalities

Standalone real-number lemmas behind the cap form of mean charging. They are stated over an arbitrary finite answer
type `A` with `|A| = M`; `muMchg_step` instantiates them at `Digest` with `M = 2^256`.

* `bank_step_le`, `bank_step_sum_le`: a truncated node query raises the bank `ε·(N − |L|)·(W − 1)` by at most `ε·β`
  in expectation, provided the hit chance `p` and hit factor `1 + φ` satisfy `p·(N − t − 1)·φ ≤ β ≤ 1`.
* `open_rise_sum_le`: open per-root terms that a targeted answer raises by at most `ρ` grow in expectation by at
  most the factor `1 + c/M·(ρ − 1)`.
* `bank_release_le`: a Fiat-Shamir step releases exactly one bank unit, which pays the excess of a new group's start.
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

/-- **Open-term rise.** Finitely many open terms `g r`, one per root `r ∈ s`. An answer is targeted at root `r` for at
most `c` of the `M` answers; a targeted term rises by at most the factor `ρ ≥ 1`, an untargeted one does not rise.
Then the summed open terms are at most `(Σ_r g r)·(1 + c/M·(ρ − 1))·M`. -/
theorem open_rise_sum_le {A : Type} [Fintype A] {M : ℕ} (hM : Fintype.card A = M) (hM0 : 0 < M)
    {ι : Type} (s : Finset ι) (g : ι → ℝ≥0) (g' : A → ι → ℝ≥0) (ρ : ℝ≥0) (hρ : 1 ≤ ρ)
    (tgt : ι → A → Prop) [∀ r, DecidablePred (tgt r)] (c : ℕ)
    (hc : ∀ r ∈ s, (Finset.univ.filter (tgt r)).card ≤ c)
    (h0 : ∀ a, ∀ r ∈ s, ¬ tgt r a → g' a r ≤ g r) (h1 : ∀ a, ∀ r ∈ s, tgt r a → g' a r ≤ ρ * g r) :
    ∑ a, ∑ r ∈ s, g' a r ≤ (∑ r ∈ s, g r) * (1 + (c : ℝ≥0) / M * (ρ - 1)) * M := by
  have hMpos : (0 : ℝ≥0) < M := by exact_mod_cast hM0
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  -- per root: `g' a r ≤ g r + [tgt r a]·(ρ − 1)·g r`
  have hpt : ∀ a, g' a r ≤ g r + (if tgt r a then (ρ - 1) * g r else 0) := by
    intro a
    split_ifs with h
    · calc g' a r ≤ ρ * g r := h1 a r hr h
        _ = g r + (ρ - 1) * g r := by
            rw [tsub_mul, one_mul]
            exact (add_tsub_cancel_of_le (le_mul_of_one_le_left (by positivity) hρ)).symm
    · rw [add_zero]; exact h0 a r hr h
  calc ∑ a, g' a r ≤ ∑ a, (g r + (if tgt r a then (ρ - 1) * g r else 0)) := Finset.sum_le_sum fun a _ => hpt a
    _ = (M : ℝ≥0) * g r + ((Finset.univ.filter (tgt r)).card : ℝ≥0) * ((ρ - 1) * g r) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hM, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ≥0) * g r + (c : ℝ≥0) * ((ρ - 1) * g r) := by
        gcongr; exact_mod_cast hc r hr
    _ = g r * (1 + (c : ℝ≥0) / M * (ρ - 1)) * M := by
        rw [mul_add, add_mul, mul_one]
        congr 1
        · ring
        · field_simp

/-- **Fiat-Shamir release.** At a log of length `t < N` the bank `(N − t)·X` falls to `(N − t − 1)·X`, releasing `X`.
If the new group starts at most at `εM + X'` with `X' ≤ X`, the net change is at most `εM`. -/
theorem bank_release_le {X X' εM V : ℝ≥0} {N t : ℕ} (ht : t < N) (hV : V ≤ εM + X') (hX : X' ≤ X) :
    V + ((N - t - 1 : ℕ) : ℝ≥0) * X ≤ ((N - t : ℕ) : ℝ≥0) * X + εM := by
  have hNt : ((N - t : ℕ) : ℝ≥0) = ((N - t - 1 : ℕ) : ℝ≥0) + 1 := by
    rw [show N - t = (N - t - 1) + 1 by omega]; push_cast; ring
  rw [hNt]
  calc V + ((N - t - 1 : ℕ) : ℝ≥0) * X ≤ εM + X + ((N - t - 1 : ℕ) : ℝ≥0) * X := by
        gcongr; exact hV.trans (by gcongr)
    _ = (((N - t - 1 : ℕ) : ℝ≥0) + 1) * X + εM := by ring

/-- Proof helper for the truncated-node case: with open terms summing to `Sopen ≤ 1`, the rise part
`Sopen·κ·(ρ − 1)` is at most `κ·(ρ − 1)` (`κ = c/M`, a rate), so the decided row
`fb + ε₁β₁ + ε₂β₂ + retro + κ(ρ − 1) ≤ 2046·2^-139` still holds with the rise part weighted by `Sopen`. -/
theorem node_drift_abstract {Sopen fb ε1 ε2 β1 β2 retro κ ρ : ℝ≥0} (hS : Sopen ≤ 1)
    (hrow : fb + ε1 * β1 + ε2 * β2 + retro + κ * (ρ - 1) ≤ 2046 * (2 : ℝ≥0)⁻¹ ^ 139) :
    fb + ε1 * β1 + ε2 * β2 + retro + Sopen * (κ * (ρ - 1)) ≤ 2046 * (2 : ℝ≥0)⁻¹ ^ 139 :=
  le_trans (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hS)) hrow

end Lvm.Bank
