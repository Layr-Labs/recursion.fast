import ProjectedBid
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Quad.Pending Quad.Tasks.Pay Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def live (L:Log):Prop := ∀ P,P <+: L → ¬Bad P ∧ ¬Wide P∧potential P < 1
def guard (L:Log):ℝ≥0:=if live L then (potential L).toNNReal else 1
theorem guard_clean {L:Log} (h:guard L < 1):live L:=by
  by_contra hn
  simp [guard,hn] at h
theorem guard_empty:guard []=0:=by
  have he:live []:=by
    intro P hP
    have h:P=[]:=List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hP.length_le)
    subst P
    exact ⟨clean_nil,by simp [Wide,hit,scan],by simp [empty]⟩
  simp [guard,he,empty]
theorem live_snoc {L:Log} {q:ByteArray} {d:Digest} (hl:live L)
    (hb : ¬Bad (L ++ [(q,d)])) (hw : ¬Wide (L ++ [(q,d)]))
    (hc:potential (L ++ [(q,d)]) < 1):live (L ++ [(q,d)]):=by
  intro P hP
  rcases hP with ⟨T,e⟩
  induction T using List.reverseRec with
  | nil => rw [List.append_nil] at e; exact e.symm ▸ And.intro hb ⟨hw,hc⟩
  | append_singleton T a _ =>
    rw [← List.append_assoc] at e
    exact hl _ ⟨T,(List.append_inj_left e (by simpa [←Nat.add_assoc] using congrArg List.length e))⟩
theorem nonneg (L:Log):0≤potential L :=
  div_nonneg (le_max_left _ _) (mul_nonneg (by unfold scale; positivity) (g_pos _).le)
theorem guard_real {L:Log} (hl:live L):(guard L:ℝ)=potential L:=by
  rw [guard,ite_eq_left hl,Real.coe_toNNReal _ (nonneg _)]
theorem guard_le (L:Log):guard L≤1:=by
  by_cases h:live L
  · rw [←NNReal.coe_le_coe,guard_real h,NNReal.coe_one]
    exact (h L (List.prefix_refl L)).2.2.le
  · simp [guard,h]
theorem guarded {L:Log} (hl:live L) (q:ByteArray) (B:Finset Digest)
    (h:badAnswers L q∪wideBad L q ⊆ B) (d:Digest) :
    (guard (L ++ [(q,d)]):ℝ)≤potential (L ++ [(q,d)]) + if d∈B then 1 else 0:=by
  have hu:=NNReal.coe_le_coe.mpr (guard_le (L ++ [(q,d)]))
  rw [NNReal.coe_one] at hu
  split
  · exact hu.trans (le_add_of_nonneg_left (nonneg _))
  · rename_i hd
    rw [add_zero]
    by_cases ht:potential (L ++ [(q,d)]) < 1
    · have h':live (L ++ [(q,d)]):=live_snoc hl
        (fun e => hd (h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))))
        (fun e => hd (h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)))) ht
      exact (guard_real h').le
    · exact hu.trans (le_of_not_gt ht)
theorem drift_of_mean {L:Log} {q:ByteArray} (hl:live L) (B:Finset Digest)
    (h:badAnswers L q∪wideBad L q ⊆ B) (ε:ℝ≥0)
    (he:mean (fun d => potential (L ++ [(q,d)])) + (mass B:ℝ) ≤
      potential L + (ε:ℝ)):Drift guard L q ε:=by
  rw [Drift,←NNReal.coe_le_coe]
  unfold Q
  push_cast
  rw [guard_real hl]
  refine (sum_le_sum fun d _ => guarded hl q B h d).trans ?_
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter]
  unfold mean mass ProjectedSampling.total at he
  rw [fintype_card_digest] at he
  push_cast at he
  rw [←add_div] at he
  rw [div_le_iff₀ (by positivity)] at he
  norm_num at he ⊢
  exact he
theorem drift_of_mass {L:Log} {q:ByteArray} (hl:live L)
    (hq : ∀ l,parse q=some l → ¬ l.small) (B:Finset Digest)
    (h:badAnswers L q∪wideBad L q ⊆ B)
    {ε:ℝ≥0} (he:mass B≤ε):Drift guard L q ε:=by
  apply drift_of_mean hl B h
  refine add_le_add ?_ (NNReal.coe_le_coe.mpr he)
  have hpos:0 < ProjectedSampling.total:=by unfold ProjectedSampling.total; exact_mod_cast Fintype.card_pos (α:=Digest)
  rw [mean,div_le_iff₀ hpos]
  refine (sum_le_sum fun d _ => inactive L q d hq).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rfl
theorem except_wide {L:Log} {q:ByteArray} (hl:live L)
    (hq : ∀ l,parse q=some l→l.b≠252):badAnswers L q∪wideBad L q ⊆ badAnswers L q:=by
  intro d hd
  rcases mem_union.mp hd with h|h
  · exact h
  obtain ⟨l,he,hb,_⟩:=neighbors (hl L (List.prefix_refl _)).2.1 h
  exact (hq l he hb).elim
def guardFee (q:ByteArray):ℝ≥0 :=
  if select q = .leaf∨select q = .node then 1024 / (2048 * 2^128)
  else (24 + 8 * fee q) / (2048 * 2^128)
theorem base_le (q:ByteArray):(24 + 8 * fee q) / (2048 * 2^128)≤guardFee q:=by
  unfold guardFee
  split
  · have hfee:fee q≤32:=by unfold fee; split_ifs <;> decide
    apply div_le_div_of_nonneg_right _ zero_le
    have h:(fee q:ℝ≥0)≤32:=by exact_mod_cast hfee
    exact (add_le_add_right (mul_le_mul_of_nonneg_left h zero_le) _).trans (by norm_num)
  · exact le_rfl
theorem guard_step {L:Log} {q:ByteArray} (hl:L.length < logCap)
    (hg:guard L < 1) (hf:q∉L.map Prod.fst) :
    Drift guard L q (guardFee q):=by
  have ht:=guard_clean hg
  obtain ⟨hc,hw,_⟩:=ht L (List.prefix_refl _)
  by_cases h : ∃ l,parse q=some l∧l.small
  · obtain ⟨l,hq,hs⟩:=h
    have hw' (j:Loc) (hj:parse q=some j):j.b≠252:=by
      have he:=Option.some.inj (hq.symm.trans hj)
      subst j
      exact hs.2.ne
    apply drift_of_mean ht _ (except_wide ht hw')
    apply (small_step hs hq hc hf hl).trans
    rw [guardFee,ite_eq_left ((parse_iff _ _).mp hq).2.1]
    exact add_le_add_right (by simp [charge,rho,ProjectedLedger.previous,logCap]; norm_num) _
  · have hn : ∀ l,parse q=some l → ¬ l.small:=fun l hq hs => h ⟨l,hq,hs⟩
    by_cases hh : ∃ l,parse q=some l∧l.b=252
    · obtain ⟨l,hq,hb⟩:=hh
      apply drift_of_mass ht hn (badAnswers L q∪wideBad L q) (Subset.refl _)
      apply (wide_step hw hq hb hc hf hl).trans
      rw [guardFee,ite_eq_left ((parse_iff _ _).mp hq).2.1]
      apply Real.toNNReal_le_iff_le_coe.mpr
      simp [charge,ProjectedLedger.previous,logCap]
      norm_num
    · have hw' : ∀ l,parse q=some l→l.b≠252:=fun l hq he => hh ⟨l,hq,he⟩
      exact drift_of_mass ht hn _ (except_wide ht hw') ((budget hc hf hl).trans (base_le _))
theorem guardFee_other {q:ByteArray} (h : ¬(select q = .leaf∨select q = .node)) :
    guardFee q=(24 + 8 * fee q) / (2048 * 2^128):=by rw [guardFee,ite_eq_right h]
theorem guardFee_nonce {q:ByteArray} (h:select q = .coin .nonce) :
    guardFee q=24 / (2048 * 2^128):=by
  have hs:q.size=41:=by
    by_contra hq
    simp only [select,hq,false_and,ite_false] at h
    split_ifs at h
  have he:fee q=0:=fee_plain (suffixed_class (by rw [hs])) (by simp [projRoot,hs])
  simp [guardFee,h,he]
theorem guard_max (q:ByteArray):guardFee q≤1024/(2048*2^128):=by
  rw [guardFee]
  split
  · exact le_rfl
  · have hfee:fee q≤32:=by unfold fee; split_ifs <;> decide
    apply div_le_div_of_nonneg_right _ zero_le
    have h:(fee q:ℝ≥0)≤32:=by exact_mod_cast hfee
    exact (add_le_add_right (mul_le_mul_of_nonneg_left h zero_le) _).trans (by norm_num)
end
end Lvm6.ProjectedShort
