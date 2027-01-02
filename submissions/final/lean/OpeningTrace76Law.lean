import OpeningTrace76Risk
namespace Packed674.Opening76Domain
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open CombinedCert Lvm.Nb Finset
open Machine (clean Quiet withDomain quiet_first joint_small variable_bound LoadBudget joint_arithmetic joint_release_arithmetic)
open Opening76Bank Opening76Ledger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
local notation "N" => ((2 : ℝ≥0)^256)
attribute [local irreducible] risk14 maskRate
def potential (p : Log → ℝ≥0) (additional : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  withDomain risk14 (p) L +
    (if L = [] then 0 else 3 / 2^528) + additional L
theorem debit (price : ListPrice) (L : Log) (q : ByteArray) :
    planDebit L q + risk14 L + 3 / 2^528 + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤
      (if L = [] then 0 else risk14 L) + (if L = [] then 0 else 3 / 2^528) +
      (if Quiet L q then maskRate L else 0) := by
  have cap := jointUnits_le L q
  by_cases ne : L = []
  · subst L
    rw [ite_eq_left rfl] at cap
    simp only [planDebit,ite_true,quiet_first,zero_add]
    apply le_trans _ (mask_min [])
    apply le_trans (add_le_add (add_le_add (initial price) le_rfl)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le))
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]
  rw [ite_eq_right ne] at cap
  simp only [planDebit,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq,jointUnits_none L (q := q) eq,Nat.cast_zero,zero_mul,add_zero]
    exact le_of_eq (by ac_rfl)
  · rw [ite_eq_right eq,zero_add,ite_eq_left (merkle_quiet (q := q) L eq)]
    refine add_le_add le_rfl (le_trans ?_ (mask_min L))
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le)
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]
theorem jointLaw (price : ListPrice) (p : Log → ℝ≥0) (budget : Budget p) (retro : Log → Prop) (hr : RetroLaw retro) :
    MaskLaw (potential p (bindingCost retro)) where
  empty := by
    rw [potential,withDomain,budget.empty,bindingCost]
    simp [ragNot_badTop28_nil,hr.empty,bankMchg_nil]
  step := by
    intro L q hl hb hs hf
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L * 2^256 := by
      rw [← step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (p (L ++ [(q,d)]) +
      risk14 (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential,withDomain]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    have hp := budget.step hb hf
    by_cases hne : L = []
    · have hdm : planDebitMc L q = planDebit L q := by simp [planDebitMc, planDebit, hne]
      rw [hdm] at hp
      apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
        (binding_step hr hl hb hc hf))
      exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit price L q)
    · by_cases heq : classify q = none
      · have hrel := binding_step_release hr hl hb hc hf heq
        have hdeb : planDebitMc L q ≤ (if Quiet L q then maskRate L else 0) + logExcess L := by
          simp only [planDebitMc, ite_eq_right hne, ite_eq_left heq]
          split_ifs <;> [exact le_rfl; exact zero_le]
        have hp' : ∑ d : Digest, p (L ++ [(q,d)]) ≤
            (p L + (if Quiet L q then maskRate L else 0) + logExcess L) * 2^256 := by
          refine hp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
          rw [add_assoc]; exact add_le_add le_rfl hdeb
        have hj := joint_release_arithmetic
          (∑ d : Digest, p (L ++ [(q,d)]))
          (p L)
          (if Quiet L q then maskRate L else 0)
          (logExcess L)
          (risk14 L)
          (3 / 2^528 : ℝ≥0)
          ((2 : ℝ≥0) ^ 256)
          (∑ d : Digest, bindingCost retro (L ++ [(q,d)]))
          (bindingCost retro L)
          hp' hrel
        simpa only [potential, withDomain, ite_eq_right hne] using hj
      · have hdm : planDebitMc L q = planDebit L q := by simp [planDebitMc, planDebit, hne, heq]
        rw [hdm] at hp
        apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
          (binding_step hr hl hb hc hf))
        exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit price L q)
theorem small (G : OProg (Digest × Proof)) (n : Nat) (bound : ∀ H, (G.queries H).length ≤ n)
    (_ : n ≤ logCap) :
    prob (fun _ L => _root_.Trial.Entry.Opening.Trace.Late.Bad L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141 := by
  by_cases zero : n = 0
  · subst n
    cases G with
    | ret x => simp [prob,_root_.Trial.Entry.Opening.Trace.Late.not_bad_nil]
    | query q f => simpa [OProg.queries] using bound (fun _ => default)
  refine (_root_.Trial.Entry.Opening.Trace.Late.prob_bad_le G).trans ?_
  have one : (1 : ℝ≥0) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  calc
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 141 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    _ ≤ _ := le_mul_of_one_le_left (by positivity) one
def total (e : Events) := potential (Plans.value (plans e))
  (bindingCost (retro _root_.Trial.Entry.Opening.Trace.Route.roots))
theorem priced (price : ListPrice) (e : Events) : MaskLaw (total e) :=
  jointLaw price _ (budget e) _ (retro_law _)
end
end Packed674.Opening76Domain
