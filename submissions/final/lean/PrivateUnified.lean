import PrivatePlans
import PrivateTerminal
import PrivateDispatch
import UnifiedSecurity
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.CombinedCert Lvm.Nb
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset JointBinding JointLedger
open Machine (Future Chain merkle_plan unchained_skip clean withDomain load_budget)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk14 Plans.value bindingCost

open FiatShamir in
theorem combine {f : Log → ℝ≥0} (law : MaskLaw f) (sep : TerminalSeparate f) :
    MaskLaw (combined f) where
  empty := by rw [combined,law.empty,jointPotential_empty,zero_add]
  step := by
    intro L q hl hf small fresh
    have left : f L < 1 := lt_of_le_of_lt le_self_add small
    have right : jointPotential L < 1 := lt_of_le_of_lt le_add_self small
    have eq (M : Log) : clean (combined f) M = clean f M + clean jointPotential M := by
      unfold clean combined; split <;> simp
    simp_rw [eq]
    rw [Finset.sum_add_distrib,combined]
    by_cases quiet : Quiet L q
    · refine (add_le_add (law.step L q hl hf left fresh) (no_charge hf fresh quiet)).trans ?_
      rw [← add_mul,add_right_comm]
    · have old := (exclusive hf q).resolve_right quiet
      have step := jointPotential_step L q hl (not_fullBad4_of_not_fullBad hf) right fresh
      have price : ∑ a : Digest, clean jointPotential (L ++ [(q,a)]) ≤
          (jointPotential L + maskRate L) * 2^256 := by
        refine le_trans (Finset.sum_le_sum fun a _ => ?_) (step.trans
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le))
        unfold clean; split
        · exact zero_le
        · exact le_rfl
      rw [ite_eq_left old,add_assoc,add_mul]
      exact add_le_add (sep L q hl hf left fresh quiet) price

variable (e : Events) {L : Log} {q : ByteArray}
theorem unchained_plans (ne : L ≠ []) (h : ¬ Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip (issue e u i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

theorem terminal_separate (e : Events) {retro : Log → Prop} (hr : RetroLaw retro) :
    FiatShamir.TerminalSeparate (potential (Plans.value (plans e)) (bindingCost retro)) := by
    intro L q hl hb hs hf active
    have ne : L ≠ [] := by rintro rfl; exact active (FiatShamir.quiet_first q)
    have long : 32 ≤ q.size := le_of_not_gt (fun h => active (FiatShamir.quiet_short L q h))
    have noChain : ¬ Chain L q := fun h => active (FiatShamir.quiet_terminal hb h)
    have none : classify q = none := by
      by_contra h
      exact active (FiatShamir.quiet_odd L q (merkle_size h).odd)
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L * 2^256 := by
      rw [← step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (plans e) (L ++ [(q,d)]) +
      risk14 (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential,withDomain]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    rw [unchained_plans e ne noChain long]
    have cost := binding_step hr hl hb hc hf
    rw [jointUnits_none L none,Nat.cast_zero,zero_mul,add_zero] at cost
    rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne,add_mul,add_mul,add_mul]
    exact add_le_add le_rfl cost


def price (e : Events) := potential (Plans.value (plans e)) (bindingCost privateRetro)

theorem unifiedLaw : MaskLaw (FiatShamir.combined (price e)) :=
  combine (priced e) (terminal_separate e privateRetro_law)

def Good (u : Assignment keys) := projected [] u ∉ excluded
def lossOf (bad : Finset (Assignment keys)) : ℝ≥0 :=
  (bad.card : ℝ≥0) / Fintype.card (Assignment keys)

theorem loss_sum (bad : Finset (Assignment keys)) :
    lossOf bad = (∑ u : Assignment keys, if u ∈ bad then (1:ℝ≥0) else 0) /
      Fintype.card (Assignment keys) := by
  rw [lossOf,← sum_filter]
  simp

theorem plans_outside (p : Plans) (L : Log) (bad : Finset (Assignment keys))
    (h : Plans.value p L + risk14 L + lossOf bad < 1) :
    ∃ u : Assignment keys, u ∉ bad ∧ (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  rw [loss_sum] at h
  unfold Plans.value risk14 at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  by_cases mem : u ∈ bad
  · rw [ite_eq_left mem]
    exact le_add_self
  rw [ite_eq_right mem,add_zero]
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,mem,Plans.funds_live p _ _ hf,hu⟩

theorem choose {e : Events} {L : Log} (ne : L ≠ [])
    (budget : potential (Plans.value (plans e)) (bindingCost privateRetro) L < 1)
    (bad : Finset (Assignment keys)) (loss : lossOf bad ≤ 3 / 2^528) :
    bindingCost privateRetro L < 1 ∧
    ∃ u : Assignment keys, u ∉ bad ∧
      (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne] at budget
  refine ⟨lt_of_le_of_lt le_add_self budget,plans_outside _ _ _ ?_⟩
  exact lt_of_le_of_lt (add_le_add le_rfl loss) (lt_of_le_of_lt le_self_add budget)


theorem queries (vk : Digest) (H : ByteArray → Digest) (c : Digest) (π : Proof) :
    ((Internal.verify vk c π).queries H).length ≤ qVlvm := by
  exact Internal.verify_queries vk c π H

def extractor (outside : Digest → Proof → Log → Option Wit) :=
  Unified.Machine.E Tagged.trial_terminal outside

theorem secure (vk : Digest) (R : Digest → Wit → Prop)
    (outside : Digest → Proof → Log → Option Wit)
    (recover : ∀ L c π, L.length ≤ logCap → ¬ (BadOff L ∨ JointLate.Bad L) →
      ¬ FullBad L → price e L < 1 → FiatShamir.jointPotential L < 1 →
      μI_inner4 L < 1 → (Internal.verify vk c π).runLog L = some true →
      ∃ w, extractor outside c π L = some w ∧ R c w) :
    KS R (Internal.verify vk) (extractor outside) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks (load_budget small) (unifiedLaw e) (queries vk) ?_
  intro L c π hl ho hs ok
  obtain ⟨clean,both,inner⟩ := Machine.joint_small hs
  unfold FiatShamir.combined at both
  exact recover L c π hl ho clean (lt_of_le_of_lt le_self_add both)
    (lt_of_le_of_lt le_add_self both) inner ok
end
end Packed674.Columns14.JointDomain
