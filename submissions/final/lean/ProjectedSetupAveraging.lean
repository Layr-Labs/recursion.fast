import QuadTaskLocationScalar
import RecursionFast.Library.Prob
namespace Lvm6.ProjectedSetup
open RecursionFast Finset Quad.Pending Quad.Tasks.Joint
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 500000
variable {I:Type} (key:I ↪ ByteArray)
abbrev Tape (I:Type):=I→Digest
def agrees (L:Log) (t:Tape I) :=
  ∀ i d,lookup L (key i)=some (key i,d)→t i=d
theorem agrees_fill (L:Log) (t:Tape I):agrees key L (fill key L t):=by
  intro i d hd
  simp [fill,hd]
theorem fresh {q:ByteArray} {L:Log} (h:q∉L.map Prod.fst) :
    lookup L q=none:=by
  rw [lookup,List.find?_eq_none]
  exact fun a ha he => h (List.mem_map.mpr ⟨a,ha,of_decide_eq_true he⟩)
def answer (t:Tape I) (q:ByteArray) (d:Digest):Digest :=
  if h : ∃ i,q=key i then t h.choose else d
@[simp] theorem answer_key (t:Tape I) (i:I) (d:Digest) :
    answer key t (key i) d=t i:=by
  let h : ∃ j,key i=key j:=⟨i,rfl⟩
  rw [answer,dite_eq_left h]
  exact congrArg t (key.injective h.choose_spec).symm
theorem answer_other (t:Tape I) (q:ByteArray) (d:Digest)
    (h : ¬ ∃ i,q=key i):answer key t q d=d:=dite_eq_right h
variable [Fintype I] [DecidableEq I]
theorem expose (L:Log) (q:ByteArray) (hq:q∉L.map Prod.fst)
    (f:Tape I→Digest→ℝ≥0) :
    (∑ d:Digest,∑ t:Tape I,f (fill key (L ++ [(q,d)]) t) d) =
      ∑ t:Tape I,∑ d:Digest,
        f (fill key L t) (answer key (fill key L t) q d):=by
  rw [sum_comm (s:=(univ:Finset (Tape I)))]
  by_cases h : ∃ i,q=key i
  · obtain ⟨i,rfl⟩:=h
    have hf (t:Tape I):fill key L t i=t i:=by simp [fill,fresh hq]
    simp only [fill_hit,answer_key,hf]
    have he:=Equiv.sum_comp (exchange i) (fun p => f (fill key L p.2) (p.2 i))
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
    simpa only [exchange,Equiv.coe_fn_mk,Function.update_self] using he
  · simp only [fun t d => fill_miss key L t q d h,fun t d => answer_other key t q d h]
def average (L:Log) (f:Tape I→ℝ≥0):ℝ≥0 :=
  (∑ t:Tape I,f (fill key L t)) / Fintype.card (Tape I)
theorem count_pos:(0:ℝ≥0) < Fintype.card (Tape I):=by
  exact_mod_cast Fintype.card_pos (α:=Tape I)
theorem avg_const (L:Log) (x:ℝ≥0) :
    average key L (fun _ => x)=x:=by
  rw [average,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ count_pos.ne']
theorem avg_mono (L:Log) {f g:Tape I→ℝ≥0}
    (h : ∀ t,agrees key L t→f t≤g t) :
    average key L f≤average key L g :=
  div_le_div_of_nonneg_right (sum_le_sum fun t _ => h _ (agrees_fill key L t)) bot_le
theorem avg_add (L:Log) (f g:Tape I→ℝ≥0) :
    average key L (fun t => f t + g t)=average key L f + average key L g:=by
  rw [average,average,average,sum_add_distrib,add_div]
theorem avg_mul (L:Log) (f:Tape I→ℝ≥0) (x:ℝ≥0) :
    average key L (fun t => f t * x)=average key L f * x:=by
  rw [average,average,←sum_mul,div_mul_eq_mul_div]
theorem mean_step (L:Log) (q:ByteArray) (hq:q∉L.map Prod.fst)
    (f:Tape I→Log→ℝ≥0) :
    (∑ d:Digest,average key (L ++ [(q,d)]) (fun t => f t (L ++ [(q,d)]))) =
    average key L (fun t => ∑ d:Digest,f t (L ++ [(q,answer key t q d)])):=by
  unfold average
  rw [←sum_div,expose key L q hq (fun t d => f t (L ++ [(q,d)]))]
theorem witness {L:Log} {f:Tape I→ℝ≥0} (h:average key L f < 1) :
    ∃ t,agrees key L t∧f t < 1:=by
  by_contra! hn
  exact h.not_ge ((avg_const key L 1).symm.trans_le (avg_mono key L hn))
variable (good:Tape I→Prop) (f:Tape I→Log→ℝ≥0)
def capped (t:Tape I) (L:Log):ℝ≥0 :=
  if good t then min 1 (f t L) else 1
omit [Fintype I] [DecidableEq I] in
theorem capped_le (t:Tape I) (L:Log):capped good f t L≤1:=by
  unfold capped
  split
  · exact min_le_left _ _
  · exact le_rfl
def paid (L:Log):=average key L (fun t => capped good f t L)
def meter (L:Log):=if L=[] then (0:ℝ≥0) else paid key good f L
theorem paid_step {L:Log} {q:ByteArray} (hq:q∉L.map Prod.fst)
    (risk:Tape I→ℝ≥0) {ε δ:ℝ≥0} (hr:average key L risk≤δ)
    (h : ∀ t,agrees key L t→good t→f t L < 1→ risk t < 1 →
     (∑ d:Digest,f t (L ++ [(q,answer key t q d)]))≤(f t L + ε)*Q) :
    Quad.Tasks.Pay.Drift (paid key good f) L q (ε+δ):=by
  unfold Quad.Tasks.Pay.Drift paid
  rw [mean_step key L q hq (capped good f)]
  have ha:average key L (fun t => (capped good f t L + ε + risk t) * Q) ≤
      (average key L (fun t => capped good f t L) + (ε+δ)) * Q:=by
    rw [avg_mul,avg_add,avg_add,avg_const,add_assoc]
    exact mul_le_mul_left (add_le_add_right (add_le_add_right hr _) _) _
  refine le_trans (avg_mono key L ?_) ha
  intro t ht
  by_cases hb:1≤capped good f t L + ε + risk t
  · calc
      _ ≤ ∑ _d:Digest,(1:ℝ≥0):=sum_le_sum fun _ _ => capped_le good f _ _
      _≤_:=by rw [const_sum]; exact mul_le_mul_left hb _
  have hc:capped good f t L < 1:=lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_of_not_ge hb)
  have hx:risk t < 1:=lt_of_le_of_lt le_add_self (lt_of_not_ge hb)
  have hg:good t:=by
    by_contra hn
    simp [capped,hn] at hc
  have hf:f t L < 1:=by
    by_contra! hn
    simp [capped,hg,min_eq_left hn] at hc
  refine (sum_le_sum (s:=(univ:Finset Digest)) (fun d _ =>
    show capped good f t (L ++ [(q,answer key t q d)])≤f t (L ++ [(q,answer key t q d)]) from
    by rw [capped,ite_eq_left hg]; exact min_le_right _ _)).trans ?_
  rw [capped,ite_eq_left hg,min_eq_right hf.le]
  exact (h t ht hg hf hx).trans (mul_le_mul_left le_self_add _)
theorem meter_step {L:Log} {q:ByteArray} {ε δ:ℝ≥0} (h0:paid key good f []≤δ)
    (h:Quad.Tasks.Pay.Drift (paid key good f) L q ε) :
    Quad.Tasks.Pay.Drift (meter key good f) L q (ε + if L=[] then δ else 0):=by
  unfold Quad.Tasks.Pay.Drift at *
  simp only [meter,List.append_eq_nil_iff,List.cons_ne_nil,and_false,ite_false]
  refine h.trans (mul_le_mul_left ?_ _)
  by_cases he:L=[]
  · subst L
    rw [ite_eq_left rfl,ite_eq_left rfl,zero_add,add_comm ε]
    exact add_le_add_left h0 _
  · simp only [ite_eq_right he,add_zero,le_refl]
theorem meter_sound {L:Log} (h0:paid key good f [] < 1)
    (h:meter key good f L < 1) : ∃ t,agrees key L t∧good t∧f t L < 1:=by
  have hp:paid key good f L < 1:=by
    by_cases he:L=[]
    · exact he.symm ▸ h0
    · rwa [meter,ite_eq_right he] at h
  obtain ⟨t,ht,hs⟩:=witness key hp
  refine ⟨t,ht,?_⟩
  unfold capped at hs
  split at hs
  · rename_i hgood
    exact ⟨hgood,(min_lt_iff.mp hs).resolve_left (lt_irrefl _)⟩
  · exact (lt_irrefl _ hs).elim
end
end Lvm6.ProjectedSetup
