import S2Plans
import S2SpeedDispatch
import UnifiedSecurity

/-! ## S2Unified: Complete 2-layer Fiat-Shamir combined security law (`combine2L`,
`terminal_separate2L`, `price2L`, `unifiedLaw2L`, `plans_outside2L`, `choose2L`, `secure2L`).
Parameterized over any `terminal : XIR` so it compiles before `S2TerminalXIR`. -/
namespace Packed674.S2.JointDomain2L
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.CombinedCert Lvm.Nb
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset
open Packed674.S2 Packed674.S2.JointBinding2L Packed674.S2.JointLedger2L
open Packed674.S2.Verifier2L
open Packed674.Machine (Future Chain merkle_plan clean withDomain load_budget)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keys maskLimit risk2L Plans.value bindingCost

open FiatShamir in
theorem combine2L {f : Log → ℝ≥0} (law : MaskLaw2L f) (sep : TerminalSeparate f) :
    MaskLaw2L (combined f) where
  empty := by rw [combined, law.empty, jointPotential_empty, zero_add]
  step := by
    intro L q hl hf small fresh
    have left : f L < 1 := lt_of_le_of_lt le_self_add small
    have right : jointPotential L < 1 := lt_of_le_of_lt le_add_self small
    have eq (M : Log) : clean (combined f) M = clean f M + clean jointPotential M := by
      unfold clean combined; split <;> simp
    simp_rw [eq]
    rw [Finset.sum_add_distrib, combined]
    by_cases quiet : Quiet L q
    · refine (add_le_add (law.step L q hl hf left fresh) (no_charge hf fresh quiet)).trans ?_
      rw [← add_mul, add_right_comm]
    · have old := (exclusive hf q).resolve_right quiet
      have step := jointPotential_step L q hl (not_fullBad4_of_not_fullBad hf) right fresh
      have price : ∑ a : Digest, clean jointPotential (L ++ [(q, a)]) ≤
          (jointPotential L + maskRate L) * 2^256 := by
        refine le_trans (Finset.sum_le_sum fun a _ => ?_) (step.trans
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le))
        unfold clean; split
        · exact zero_le
        · exact le_rfl
      rw [ite_eq_left old, add_assoc, add_mul]
      exact add_le_add (sep L q hl hf left fresh quiet) price

variable (e : Events2L) {L : Log} {q : ByteArray}

theorem unchained_plans2L (ne : L ≠ []) (h : ¬ Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (plans2L e) (L ++ [(q, d)]) = Plans.value (plans2L e) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans2L e) u (L ++ [(q, d)]) =
      Plans.funds (plans2L e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip2L (issue2L e u i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div, sum_comm]
  simp only [step, ← sum_mul, mul_div_right_comm]

theorem terminal_separate2L (e : Events2L) {retro : Log → Prop} (hr : RetroLaw retro) :
    FiatShamir.TerminalSeparate (potential2L (Plans.value (plans2L e)) (bindingCost retro)) := by
  intro L q hl hb hs hf active
  have ne : L ≠ [] := by rintro rfl; exact active (FiatShamir.quiet_first q)
  have long : 32 ≤ q.size := le_of_not_gt (fun h => active (FiatShamir.quiet_short L q h))
  have noChain : ¬ Chain L q := fun h => active (FiatShamir.quiet_terminal hb h)
  have none : classify q = none := by
    by_contra h
    exact active (FiatShamir.quiet_odd L q (merkle_size2L h).odd)
  have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
  have mean : ∑ d : Digest, risk2L (L ++ [(q, d)]) = risk2L L * 2^256 := by
    rw [← step L q hf, mul_comm _ ((2 : ℝ≥0)^256), mul_inv_cancel_left₀ (by positivity)]
  have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
    rw [sum_const, card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  apply le_trans (b := ∑ d : Digest, (Plans.value (plans2L e) (L ++ [(q, d)]) +
    risk2L (L ++ [(q, d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q, d)])))
  · apply sum_le_sum
    intro d _
    unfold clean
    split
    · exact zero_le
    · simp [potential2L, withDomain]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, mean, flat]
  rw [unchained_plans2L e ne noChain long]
  have cost := binding_step hr hl hb hc hf
  rw [jointUnits_none L none, Nat.cast_zero, zero_mul, add_zero] at cost
  rw [potential2L, withDomain, ite_eq_right ne, ite_eq_right ne, add_mul, add_mul, add_mul]
  exact add_le_add le_rfl cost

def price2L (e : Events2L) := potential2L (Plans.value (plans2L e)) (bindingCost privateRetro2L)

theorem unifiedLaw2L : MaskLaw2L (FiatShamir.combined (price2L e)) :=
  combine2L (priced2L e) (terminal_separate2L e privateRetro2L_law)

def Good2L (u : Assignment keys) := projected [] u ∉ excluded

def lossOf2L (bad : Finset (Assignment keys)) : ℝ≥0 :=
  (bad.card : ℝ≥0) / Fintype.card (Assignment keys)

theorem loss_sum2L (bad : Finset (Assignment keys)) :
    lossOf2L bad = (∑ u : Assignment keys, if u ∈ bad then (1 : ℝ≥0) else 0) /
      Fintype.card (Assignment keys) := by
  rw [lossOf2L, ← sum_filter]
  simp

theorem plans_outside2L (p : Plans) (L : Log) (bad : Finset (Assignment keys))
    (h : Plans.value p L + risk2L L + lossOf2L bad < 1) :
    ∃ u : Assignment keys, u ∉ bad ∧ (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      Good2L (Table.complete L u) := by
  rw [loss_sum2L] at h
  unfold Plans.value risk2L at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib, div_lt_iff₀ pos, one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1 : ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  by_cases mem : u ∈ bad
  · rw [ite_eq_left mem]
    exact le_add_self
  rw [ite_eq_right mem, add_zero]
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u, mem, Plans.funds_live p _ _ hf, hu⟩

theorem choose2L {e : Events2L} {L : Log} (ne : L ≠ [])
    (budget : potential2L (Plans.value (plans2L e)) (bindingCost privateRetro2L) L < 1)
    (bad : Finset (Assignment keys)) (loss : lossOf2L bad ≤ 3 / 2^528) :
    bindingCost privateRetro2L L < 1 ∧
    ∃ u : Assignment keys, u ∉ bad ∧
      (∀ i, (Future.book (plans2L e (Table.complete L u) i) L).failed = false) ∧
      Good2L (Table.complete L u) := by
  rw [potential2L, withDomain, ite_eq_right ne, ite_eq_right ne] at budget
  refine ⟨lt_of_le_of_lt le_add_self budget, plans_outside2L _ _ _ ?_⟩
  exact lt_of_le_of_lt (add_le_add le_rfl loss) (lt_of_le_of_lt le_self_add budget)

theorem queries2L (vk : Digest) (H : ByteArray → Digest) (c : Digest) (π : Proof) :
    ((verify2L vk c π).queries H).length ≤ qVlvm :=
  verify2L_queries vk c π H

theorem secure2L (terminal : Lvm.X.XIR) (vk : Digest) (R : Digest → Wit → Prop)
    (outside : Digest → Proof → Log → Option Wit)
    (recover : ∀ L c π, L.length ≤ logCap → ¬ (BadOff L ∨ Packed674.S2.JointLate2L.Bad L) →
      ¬ FullBad L → price2L e L < 1 → FiatShamir.jointPotential L < 1 →
      μI_inner4 L < 1 → (Vwith dispatch2L vk c π).runLog L = some true →
      ∃ w, Packed674.Unified.Machine.E terminal outside c π L = some w ∧ R c w) :
    KS R (Vwith dispatch2L vk) (Packed674.Unified.Machine.E terminal outside) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks2L (load_budget small2L) (unifiedLaw2L e)
    (fun H c π => query_bound2L vk H c π) ?_
  intro L c π hl hno hj hacc
  obtain ⟨hf, hcomb, hi⟩ := Packed674.Machine.joint_small hj
  unfold FiatShamir.combined at hcomb
  exact recover L c π hl hno hf (lt_of_le_of_lt le_self_add hcomb)
    (lt_of_le_of_lt le_add_self hcomb) hi hacc

end
end Packed674.S2.JointDomain2L
