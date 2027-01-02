import OpeningTrace76Average
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Balanced Table Finset Opening76Bank
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open Machine (Future Quiet Test Dispatch schedule selectTest chooseTest)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit
abbrev Events := ∀ u : Assignment keys, Fin (maskLimit u) → Log → ByteArray → Log → Ordinary
variable (e : Events) (u : Assignment keys) (i : Fin (maskLimit u)) (L : Log) (q : ByteArray)
def base : Dispatch := fun pre q t =>
  if classify q = none then (e u i pre q t).val else Test.skip
def issue : Dispatch :=
  if i = primary u then Route.overlay (points u) (polynomials (points u)) (base e u i)
  else base e u i
def plans : Plans := fun u i => schedule (Route.dispatch (issue e u i))
theorem primary_plan :
    plans e u (primary u) = plan (points u) (polynomials (points u)) (base e u (primary u)) := by
  rw [plans,issue,ite_eq_left rfl]
  rfl
theorem selected (f : Dispatch) :
    selectTest (Route.dispatch f) L q = Test.skip ∨
      ∃ t, selectTest (Route.dispatch f) L q = f L q t := by
  unfold selectTest chooseTest
  split_ifs with h ex
  · have eq := ex.choose_spec
    change ex.choose = if Route.Chain L q then f L q (Route.history L q) else Test.skip at eq
    rw [eq]
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
theorem base_clean (t : Log) :
    (base e u i L q t).excess = 0 ∧ ∀ a, Away ((base e u i L q t).run a) := by
  rw [base]
  split
  · exact (e u i L q t).property
  · exact ⟨rfl,fun _ => True.intro⟩
theorem overlay_or_base (t : Log) :
    issue e u i L q t = base e u i L q t ∨
      i = primary u ∧ q.size ≤ 40 ∧
        ∃ l, issue e u i L q t = Route.drawTest (points u) (polynomials (points u)) l L t := by
  unfold issue
  split
  · simp only [Route.overlay]
    split
    · split
      · exact .inr ⟨by assumption,by assumption,.first,rfl⟩
      split
      · exact .inr ⟨by assumption,by assumption,.middle,rfl⟩
      split
      · exact .inr ⟨by assumption,by assumption,.last,rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl
theorem plans_separate : Separate (plans e u i) := by
  apply separate_of_away
  · intro pre r a
    change Away ((selectTest (Route.dispatch (issue e u i)) pre r).run a)
    rcases selected pre r (issue e u i) with eq|⟨t,eq⟩
    · rw [eq]; exact True.intro
    rw [eq]
    rcases overlay_or_base e u i pre r t with same|⟨_,_,_,same⟩
    · rw [same]; exact (base_clean e u i pre r t).2 a
    · rw [same]; exact draw_away ..
  intro pre r a key
  have short : ¬ (Quiet pre r ∧ 32 ≤ r.size) := by rw [key_length key]; omega
  simp only [plans,Machine.schedule,selectTest,ite_eq_right short,Test.skip]
theorem excess_le : ∑ j, (plans e u j).excess L q ≤ logExcess L := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (primary u))]
  have other : ∀ j ∈ (Finset.univ : Finset (Fin (maskLimit u))).erase (primary u),
      (plans e u j).excess L q = 0 := by
    intro j hj
    change (selectTest (Route.dispatch (issue e u j)) L q).excess = 0
    rcases selected L q (issue e u j) with eq|⟨t,eq⟩
    · rw [eq]; rfl
    rw [eq,issue,ite_eq_right (Finset.ne_of_mem_erase hj)]
    exact (base_clean e u j L q t).1
  rw [Finset.sum_eq_zero other,add_zero]
  let k := primary u
  change (selectTest (Route.dispatch (issue e u k)) L q).excess ≤ _
  rcases selected L q (issue e u k) with eq|⟨t,eq⟩
  · rw [eq]; exact zero_le
  rw [eq]
  rcases overlay_or_base e u k L q t with same|⟨_,_,_,same⟩
  · rw [same,(base_clean e u k L q t).1]; exact zero_le
  · rw [same]; exact Auth.test_excess ..
theorem merkle_size {q : ByteArray} (h : classify q ≠ none) : Opening76Bank.IsMerkleSize q.size := by
  obtain ⟨⟨b,t,d,j,w⟩,eq⟩ := Option.ne_none_iff_exists'.mp h
  exact (classify_bounds eq).2.2.2.2
theorem merkle_skip (h : classify q ≠ none) (a : Digest) :
    (plans e u i).issue L q a = .done false := by
  change (selectTest (Route.dispatch (issue e u i)) L q).run a = _
  rcases selected L q (issue e u i) with eq|⟨t,eq⟩
  · rw [eq]; rfl
  rw [eq]
  rcases overlay_or_base e u i L q t with same|⟨_,sm,_⟩
  · rw [same,base,ite_eq_right h]; rfl
  · exact (Nat.not_lt_of_ge sm (merkle_size h).gt_request).elim
end
end Packed674.Opening76Domain
end
section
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
open Machine (merkle_plan)
open Lvm6.Balanced.Table
attribute [local irreducible] keys maskLimit
theorem merkle_quiet {q : ByteArray} (L : Log) (h : classify q ≠ none) : Quiet L q := by
  intro _ _ node
  obtain ⟨r,_,read,_,even⟩ := isNode4_query_even node
  rw [List.getElem?_append_right le_rfl,Nat.sub_self] at read
  simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at read
  rw [← read.1] at even
  rcases merkle_size h with e|e|e <;> rw [e] at even <;> omega
def planDebit (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L else 0) else 0
def planDebitMc (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L + logExcess L else 0) else 0
structure Budget (p : Log → ℝ≥0) : Prop where
  empty : p [] = 0
  step : ∀ {L : Log} {q : ByteArray}, ¬FullBad L → q ∉ L.map Prod.fst →
    ∑ d : Digest, p (L ++ [(q,d)]) ≤ (p L + planDebitMc L q) * 2^256
variable (e : Events) {L : Log} {q : ByteArray}
theorem merkle_plans (ne : L ≠ []) (h : classify q ≠ none) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := by
    intro hk
    have := key_length hk
    have := (merkle_size h).gt_request
    omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (merkle_skip e u i L q h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]
theorem plans_step_mc
    (hb : ¬FullBad L) (hf : q ∉ L.map Prod.fst) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) ≤
      (Plans.value (plans e) L + planDebitMc L q) * 2^256 := by
  by_cases ne : L = []
  · subst L
    simp only [List.nil_append,Plans.zero _ [(q,_)] (by simp),sum_const_zero]
    exact zero_le
  rw [planDebitMc,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq]
    by_cases hq : q ∈ keys
    · have sep : ∀ u i, Separate (plans e u i) :=
        plans_separate e
      exact (Plans.reveal _ sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact Plans.outside_with _ (fun u => excess_le e u L q) ne hb hq
  · rw [ite_eq_right eq,add_zero,merkle_plans e ne eq]
theorem budget : Budget (Plans.value (plans e)) where
  empty := Plans.zero _ _ (by simp)
  step hb hf := plans_step_mc e hb hf
end
end Packed674.Opening76Domain
end
section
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
end
end Packed674.Opening76Domain
end
