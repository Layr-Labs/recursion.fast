import S2Mask
import S2JointBinding
import S2SharedLate
import PackedBundle0362

/-! ## S2Law: 2-layer Fiat-Shamir mask law (`MaskLaw2L`, `variable_ks2L`, `Budget2L`,
`potential2L`, `jointLaw2L`, `small2L`). Exact 2-layer port of `SharedLaw.lean` using
`S2SharedDomain.risk2L`, `S2Mask.maskRate`, `S2JointBinding.JointLedger2L`, and
`S2SharedLate.JointLate2L`. -/
namespace Packed674.S2.JointDomain2L
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open CombinedCert Lvm.Nb Finset
open Packed674.Machine (clean Quiet withDomain quiet_first joint_small variable_bound LoadBudget
  joint_arithmetic joint_release_arithmetic)
open Packed674.S2.JointBinding2L Packed674.S2.JointLedger2L Packed674.S2.Layer2L
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

local notation "N" => ((2 : ℝ≥0)^256)

def jointRate2L (L : Log) : ℝ≥0 := maskRate L + (fullBadCount : ℝ≥0) / 2^256

theorem joint_average2L (L : Log) (q : ByteArray) (h : q ∉ L.map Prod.fst) :
    N⁻¹ * ∑ a : Digest, jointRate2L (L ++ [(q, a)]) = jointRate2L L := by
  unfold jointRate2L
  rw [Finset.sum_add_distrib, mul_add, mask_martingale L q h, avg_const]

structure MaskLaw2L (f : Log → ℝ≥0) : Prop where
  empty : f [] = 0
  step : ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, clean f (L ++ [(q, a)]) ≤
      (f L + if Quiet L q then maskRate L else 0) * 2^256

theorem mask_step2L {f : Log → ℝ≥0} (law : MaskLaw2L f) (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (h : Packed674.Machine.joint f L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, Packed674.Machine.joint f (L ++ [(q, a)]) ≤
      (Packed674.Machine.joint f L + jointRate2L L) * 2^256 := by
  obtain ⟨hf, ht, _⟩ := joint_small h
  have hb : (∑ a : Digest, if FullBad (L ++ [(q, a)]) then (1 : ℝ≥0) else 0) ≤
      (fullBadCount : ℝ≥0) := by
    rw [Finset.sum_boole]
    exact_mod_cast full_bad_step_frac hf hq hl
  have hi : ∑ a : Digest, clean sumT4Opt (L ++ [(q, a)]) ≤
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
          rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    · exact (sumT4Opt_step L q hf hq).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le)
  have eq : ∀ M, Packed674.Machine.joint f M = (if FullBad M then 1 else 0) + clean f M + clean sumT4Opt M := by
    intro M; unfold Packed674.Machine.joint clean; split <;> simp
  simp_rw [eq (L ++ _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add hb (law.step L q hl hf ht hq)) hi).trans ?_
  simp only [jointRate2L, Packed674.Machine.joint, ite_eq_right hf, add_mul,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0)^256 ≠ 0)]
  split <;> exact le_of_eq (by ring)

theorem packed_rate2L : (2 : ℝ≥0)⁻¹ ^ 140 + jointRate2L [] ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold jointRate2L
  apply (add_le_add le_rfl (add_le_add mask_initial le_rfl)).trans
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [fullBadCount, logCap]

theorem variable_ks2L {off : Log → Prop} (load : LoadBudget off) {f : Log → ℝ≥0} (law : MaskLaw2L f)
    {R : Digest → Wit → Prop} {V' : Digest → Proof → OProg Bool}
    {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ off L → Packed674.Machine.joint f L < 1 →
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
  have h2 := variable_bound (Packed674.Machine.joint f) jointRate2L (fun x L => ¬ off L ∧ Win x L)
    (mask_step2L law) joint_average2L
    (fun x L ⟨hno, hacc, hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
    G n [] (fun H _ => hG H) (by simpa using hQ)
  rw [show Packed674.Machine.joint f [] = 0 by
    simp [Packed674.Machine.joint, not_fullBad_nil, law.empty, sumT4Opt_nil], zero_add] at h2
  apply (hsplit.trans (add_le_add h1 h2)).trans
  rw [← mul_add]
  simpa only [n, Nat.cast_add] using mul_le_mul_of_nonneg_left packed_rate2L (zero_le : (0 : ℝ≥0) ≤ n)

theorem merkle_size2L {q : ByteArray} (h : classify q ≠ none) : Layer2L.IsMerkleSize q.size := by
  obtain ⟨⟨b, t, d, j, w⟩, eq⟩ := Option.ne_none_iff_exists'.mp h
  exact (classify_bounds eq).2.2.2.2

theorem merkle_quiet2L {q : ByteArray} (L : Log) (h : classify q ≠ none) : Quiet L q := by
  intro a I4 h4
  obtain ⟨q', _, hq', _, heven⟩ := isNode4_query_even h4
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hq'
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hq'
  have hqe : q' = q := hq'.1.symm
  subst hqe
  have hodd := (merkle_size2L h).odd
  omega

def planDebit2L (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L else 0) else 0

def planDebitMc2L (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L + logExcess L else 0) else 0

structure Budget2L (p : Log → ℝ≥0) : Prop where
  empty : p [] = 0
  step : ∀ {L : Log} {q : ByteArray}, ¬ FullBad L → q ∉ L.map Prod.fst →
    ∑ d : Digest, p (L ++ [(q, d)]) ≤ (p L + planDebitMc2L L q) * 2^256

attribute [local irreducible] risk2L maskRate

def potential2L (p : Log → ℝ≥0) (additional : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  withDomain risk2L p L + (if L = [] then 0 else 3 / 2^528) + additional L

theorem debit2L (L : Log) (q : ByteArray) :
    planDebit2L L q + risk2L L + 3 / 2^528 + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤
      (if L = [] then 0 else risk2L L) + (if L = [] then 0 else 3 / 2^528) +
      (if Quiet L q then maskRate L else 0) := by
  have cap := jointUnits_le L q
  by_cases ne : L = []
  · subst L
    rw [ite_eq_left rfl] at cap
    simp only [planDebit2L, ite_true, quiet_first, zero_add]
    apply le_trans _ (mask_min [])
    apply le_trans (add_le_add (add_le_add initial le_rfl)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le))
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]
  rw [ite_eq_right ne] at cap
  simp only [planDebit2L, ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq, jointUnits_none L (q := q) eq, Nat.cast_zero, zero_mul, add_zero]
    exact le_of_eq (by ac_rfl)
  · rw [ite_eq_right eq, zero_add, ite_eq_left (merkle_quiet2L (q := q) L eq)]
    refine add_le_add le_rfl (le_trans ?_ (mask_min L))
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le)
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]

theorem jointLaw2L (p : Log → ℝ≥0) (budget : Budget2L p) (retro : Log → Prop) (hr : RetroLaw retro) :
    MaskLaw2L (potential2L p (bindingCost retro)) where
  empty := by
    rw [potential2L, withDomain, budget.empty, bindingCost]
    simp [ragNot_badTop28_nil, hr.empty, bankMchg_nil]
  step := by
    intro L q hl hb hs hf
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk2L (L ++ [(q, d)]) = risk2L L * 2^256 := by
      rw [← step L q hf, mul_comm _ ((2 : ℝ≥0)^256), mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const, card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    apply le_trans (b := ∑ d : Digest, (p (L ++ [(q, d)]) +
      risk2L (L ++ [(q, d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q, d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential2L, withDomain]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, mean, flat]
    have hp := budget.step hb hf
    by_cases hne : L = []
    · have hdm : planDebitMc2L L q = planDebit2L L q := by simp [planDebitMc2L, planDebit2L, hne]
      rw [hdm] at hp
      apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
        (binding_step hr hl hb hc hf))
      exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit2L L q)
    · by_cases heq : classify q = none
      · have hrel := binding_step_release hr hl hb hc hf heq
        have hdeb : planDebitMc2L L q ≤ (if Quiet L q then maskRate L else 0) + logExcess L := by
          simp only [planDebitMc2L, ite_eq_right hne, ite_eq_left heq]
          split_ifs <;> [exact le_rfl; exact zero_le]
        have hp' : ∑ d : Digest, p (L ++ [(q, d)]) ≤
            (p L + (if Quiet L q then maskRate L else 0) + logExcess L) * 2^256 := by
          refine hp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
          rw [add_assoc]; exact add_le_add le_rfl hdeb
        have hj := joint_release_arithmetic
          (∑ d : Digest, p (L ++ [(q, d)]))
          (p L)
          (if Quiet L q then maskRate L else 0)
          (logExcess L)
          (risk2L L)
          (3 / 2^528 : ℝ≥0)
          ((2 : ℝ≥0) ^ 256)
          (∑ d : Digest, bindingCost retro (L ++ [(q, d)]))
          (bindingCost retro L)
          hp' hrel
        simpa only [potential2L, withDomain, ite_eq_right hne] using hj
      · have hdm : planDebitMc2L L q = planDebit2L L q := by simp [planDebitMc2L, planDebit2L, hne, heq]
        rw [hdm] at hp
        apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
          (binding_step hr hl hb hc hf))
        exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (debit2L L q)

theorem small2L (G : OProg (Digest × Proof)) (n : Nat) (bound : ∀ H, (G.queries H).length ≤ n)
    (_ : n ≤ logCap) :
    prob (fun _ L => Packed674.S2.JointLate2L.Bad L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141 := by
  by_cases zero : n = 0
  · subst n
    cases G with
    | ret x => simp [prob, Packed674.S2.JointLate2L.not_bad_nil]
    | query q f => simpa [OProg.queries] using bound (fun _ => default)
  refine (Packed674.S2.JointLate2L.prob_bad_le G).trans ?_
  have one : (1 : ℝ≥0) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  calc
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 141 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    _ ≤ _ := le_mul_of_one_le_left (by positivity) one

end
end Packed674.S2.JointDomain2L
