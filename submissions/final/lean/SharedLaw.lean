import SharedMask
import PackedBundle0362
namespace Packed674.Columns14.JointDomain
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open CombinedCert Lvm.Nb Finset
open Machine (clean Quiet withDomain quiet_first joint_small variable_bound LoadBudget joint_arithmetic joint_release_arithmetic)
open JointBinding JointLedger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
local notation "N" => ((2 : ℝ≥0)^256)
def jointRate (L : Log) : ℝ≥0 := maskRate L + (fullBadCount : ℝ≥0) / 2^256

theorem joint_average (L : Log) (q : ByteArray) (h : q ∉ L.map Prod.fst) :
    N⁻¹ * ∑ a : Digest, jointRate (L ++ [(q,a)]) = jointRate L := by
  unfold jointRate
  rw [Finset.sum_add_distrib,mul_add,mask_martingale L q h,avg_const]

structure MaskLaw (f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  step : ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q,a)]) ≤
      (f L + if Quiet L q then maskRate L else 0) * 2^256

open Multiproof.TruncatedMerkle (satisfying)
theorem mask_step {f : Log → ℝ≥0} (law : MaskLaw f) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : Machine.joint f L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, Machine.joint f (L ++ [(q,a)]) ≤
      (Machine.joint f L + jointRate L) * 2^256 := by
  obtain ⟨hf,ht,_⟩ := joint_small h
  have hb : (∑ a : Digest, if FullBad (L ++ [(q,a)]) then (1 : ℝ≥0) else 0) ≤
      (fullBadCount : ℝ≥0) := by
    rw [Finset.sum_boole]
    exact_mod_cast full_bad_step_frac hf hq hl
  have hi : ∑ a : Digest, clean sumT4Opt (L ++ [(q,a)]) ≤
      (sumT4Opt L + if Quiet L q then 0 else maskRate L) * 2^256 := by
    split
    · next hu =>
      rw [add_zero]
      calc
        _ ≤ ∑ _ : Digest, sumT4Opt L := by
          refine Finset.sum_le_sum fun a _ => ?_
          unfold clean
          split
          · exact zero_le
          next ha => exact sumT4Opt_le_of_no_new hf ha hq (hu a)
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
            Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    · exact (sumT4Opt_step L q hf hq).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le)
  have eq : ∀ M, Machine.joint f M = (if FullBad M then 1 else 0) + clean f M + clean sumT4Opt M := by
    intro M; unfold Machine.joint clean; split <;> simp
  simp_rw [eq (L ++ _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hb (law.step L q hl hf ht hq)) hi).trans ?_
  simp only [jointRate,Machine.joint,ite_eq_right hf,add_mul,div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  split <;> exact le_of_eq (by ring)

theorem packed_rate : (2 : ℝ≥0)⁻¹ ^ 140 + jointRate [] ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold jointRate
  apply (add_le_add le_rfl (add_le_add mask_initial le_rfl)).trans
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [fullBadCount, logCap]

theorem variable_ks {off : Log → Prop} (load : LoadBudget off) {f : Log → ℝ≥0} (law : MaskLaw f)
    {R : Digest → Wit → Prop} {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ off L → Machine.joint f L < 1 →
      (V' c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R V' E' ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n := Q + qV
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    (V' x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => off L) G [] +
      prob (fun x L => ¬ off L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : off L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 140 :=
    load G n hG hQ
  have h2 := variable_bound (Machine.joint f) jointRate (fun x L => ¬ off L ∧ Win x L)
    (mask_step law) joint_average
    (fun x L ⟨hno,hacc,hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
    G n [] (fun H _ => hG H) (by simpa using hQ)
  rw [show Machine.joint f [] = 0 by simp [Machine.joint,not_fullBad_nil,law.empty,sumT4Opt_nil],zero_add] at h2
  apply (hsplit.trans (add_le_add h1 h2)).trans
  rw [← mul_add]
  simpa only [n,Nat.cast_add] using mul_le_mul_of_nonneg_left packed_rate (zero_le : (0:ℝ≥0) ≤ n)

theorem merkle_size {q : ByteArray} (h : classify q ≠ none) : IsMerkleSize q.size := by
  obtain ⟨⟨b,t,d,j,w⟩,eq⟩ := Option.ne_none_iff_exists'.mp h
  exact (classify_bounds eq).2.2.2.2

theorem merkle_quiet {q : ByteArray} (L : Log) (h : classify q ≠ none) : Quiet L q := by
  intro _ _
  apply not_isNode4_of_qTag1
  rcases merkle_size h with e|e|e <;> rw [qTag,e] <;> decide

def planDebit (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L else 0) else 0

def planDebitMc (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L + logExcess L else 0) else 0


structure Budget (p : Log → ℝ≥0) : Prop where
  empty : p [] = 0
  step : ∀ {L : Log} {q : ByteArray}, ¬FullBad L → q ∉ L.map Prod.fst →
    ∑ d : Digest, p (L ++ [(q,d)]) ≤ (p L + planDebitMc L q) * 2^256

attribute [local irreducible] risk14 maskRate
def potential (p : Log → ℝ≥0) (additional : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  withDomain risk14 (p) L +
    (if L = [] then 0 else 3 / 2^528) + additional L

theorem debit (L : Log) (q : ByteArray) :
    planDebit L q + risk14 L + 3 / 2^528 + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤
      (if L = [] then 0 else risk14 L) + (if L = [] then 0 else 3 / 2^528) +
      (if Quiet L q then maskRate L else 0) := by
  have cap := jointUnits_le L q
  by_cases ne : L = []
  · subst L
    rw [ite_eq_left rfl] at cap
    simp only [planDebit,ite_true,quiet_first,zero_add]
    apply le_trans _ (mask_min [])
    apply le_trans (add_le_add (add_le_add initial le_rfl)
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

theorem jointLaw (p : Log → ℝ≥0) (budget : Budget p) (retro : Log → Prop) (hr : RetroLaw retro) :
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
      exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit L q)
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
        exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit L q)

theorem small (G : OProg (Digest × Proof)) (n : Nat) (bound : ∀ H, (G.queries H).length ≤ n)
    (_ : n ≤ logCap) :
    prob (fun _ L => Packed674.JointLate.Bad L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141 := by
  by_cases zero : n = 0
  · subst n
    cases G with
    | ret x => simp [prob,Packed674.JointLate.not_bad_nil]
    | query q f => simpa [OProg.queries] using bound (fun _ => default)
  refine (Packed674.JointLate.prob_bad_le G).trans ?_
  have one : (1 : ℝ≥0) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  calc
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 141 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    _ ≤ _ := le_mul_of_one_le_left (by positivity) one


theorem law {p : Log → ℝ≥0} (b : Budget p) :
    MaskLaw (potential p (bindingCost retro)) := jointLaw p b retro retro_law
end
end Packed674.Columns14.JointDomain
