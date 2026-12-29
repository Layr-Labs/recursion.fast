import ProjectedSetupKeys
import ProjectedStages
import ProjectedSetupTags
import RecursionFast.Library.PaperTheorem

-- ProjectedSetupMass.lean
section
namespace Lvm6.ProjectedSetup
open Finset RecursionFast Quad.Pending Quad.Tasks.Joint
open ProjectedCode.Transport
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] Fintype.card Finset.univ
abbrev outer (t:Both):ProjectedCode.Outer.Raw:=fun i => t (.inl i)
abbrev middle (t:Both):MiddleSetup:=fun i => t (.inr i)
def good (t:Both):=outerGood (outer t)∧middleGood (middle t)
def setupCharge:ℝ≥0:=1 / 2^168 + 1 / 2^180
theorem setupCharge_lt:setupCharge < 1:=by norm_num [setupCharge]
private def splitTape (I J:Type):Tape (I ⊕ J) ≃ Tape I × Tape J where
  toFun t:=(fun i => t (.inl i),fun j => t (.inr j))
  invFun p:=Sum.elim p.1 p.2
  left_inv t:=funext fun i => by cases i <;> rfl
  right_inv p:=rfl
private theorem by_count {X:Type} [Fintype X] [DecidableEq X] {h:ℕ}
    (E:Finset X) (he:E.card * 2^h≤Fintype.card X) :
    (∑ v,if v∈E then (1:ℝ≥0) else 0)≤(1/2^h) * Fintype.card X:=by
  rw [sum_boole,filter_mem_eq_inter,univ_inter,div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)]
  exact_mod_cast he
private theorem mass {I J:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (key:(I ⊕ J) ↪ ByteArray) (A:Tape I→Prop) (B:Tape J→Prop)
    (F:Tape (I ⊕ J)→Log→ℝ≥0)
    (h : ∃ (E:Finset (Tape I)) (T:Finset (Tape J)),
      E.card * 2^168≤Fintype.card (Tape I) ∧
      T.card * 2^180≤Fintype.card (Tape J) ∧
      (∀ ω∉E,A ω)∧(∀ τ∉T,B τ))
    (hf : ∀ t,A (fun i => t (.inl i))∧B (fun i => t (.inr i))→F t []=0) :
    paid key (fun t => A (fun i => t (.inl i))∧B (fun i => t (.inr i))) F []≤setupCharge:=by
  obtain ⟨E,T,hE,hT,a,b⟩:=h
  let e:=splitTape I J
  let G:=fun t:Tape (I ⊕ J) => A (fun i => t (.inl i))∧B (fun i => t (.inr i))
  let x:=fun t:Tape I => if t∈E then (1:ℝ≥0) else 0
  let y:=fun t:Tape J => if t∈T then (1:ℝ≥0) else 0
  have hi (t:Tape (I ⊕ J)):capped G F t []≤x (e t).1 + y (e t).2:=by
    by_cases he:(e t).1∈E
    · refine (capped_le G F t []).trans ?_
      rw [show x (e t).1=1 from ite_eq_left he]
      exact le_self_add
    by_cases ht:(e t).2∈T
    · refine (capped_le G F t []).trans ?_
      rw [show y (e t).2=1 from ite_eq_left ht]
      exact le_add_self
    have gh:G t:=⟨a _ he,b _ ht⟩
    rw [capped,ite_eq_left gh,hf _ gh,min_eq_right zero_le]
    exact bot_le
  change (∑ t,capped G F t []) / Fintype.card (Tape (I ⊕ J))≤_
  rw [div_le_iff₀ count_pos,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  refine (sum_le_sum fun t _ => hi t).trans ?_
  rw [Equiv.sum_comp e (fun p => x p.1 + y p.2),Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  have ha:(∑ t,x t)≤_:=by_count E hE
  have hb:(∑ t,y t)≤_:=by_count T hT
  apply (add_le_add (mul_le_mul_right ha _) (mul_le_mul_right hb _)).trans_eq
  unfold setupCharge
  ring
theorem initial (F:Both→Log→ℝ≥0) (hf : ∀ t,good t→F t []=0) :
    paid address good F []≤setupCharge :=
  mass address outerGood middleGood F setupStages hf
end
end Lvm6.ProjectedSetup
end

-- ProjectedSetupCharge.lean
section
namespace Lvm6.ProjectedSetup
open Finset RecursionFast Quad.Pending Quad.Tasks.Pay ProjectedParser ProjectedLedger
open Lvm.FS (Bytes)
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
attribute [local irreducible] Fintype.card Finset.univ
def orderly (t:Both) (L:Log) :=
  (L.map Prod.fst).Nodup ∧
  ∀ (P S:Log) (q:ByteArray) (d:Digest),L=P ++ [(q,d)] ++ S → ¬early P q t
theorem orderly_nil (t:Both):orderly t []:=by
  refine ⟨List.nodup_nil,?_⟩
  intro P S q d he
  simp at he
theorem orderly_step {L:Log} {t:Both} {q:ByteArray}
    (h:orderly t L) (hq:q∉L.map Prod.fst) (he:risk L q t < 1)
    (d:Digest):orderly t (L ++ [(q,d)]):=by
  constructor
  · rw [List.map_append,List.nodup_append]
    refine ⟨h.1,by simp,?_⟩
    intro a ha b hb hab
    have e:b=q:=List.mem_singleton.mp hb
    exact hq ((hab.trans e) ▸ ha)
  intro P S u v hu
  induction S using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hu
    have hh:=congrArg List.length hu
    simp only [List.length_append,List.length_singleton] at hh
    obtain ⟨rfl,eq⟩:=List.append_inj hu (by omega)
    have eq':=Prod.mk.inj (List.singleton_inj.mp eq)
    rw [←eq'.1]
    exact fun hg => by simp [risk,hg] at he
  | append_singleton s e _ =>
    rw [←List.append_assoc] at hu
    have hh:=congrArg List.length hu
    simp only [List.length_append,List.length_singleton] at hh
    exact h.2 P s u v (List.append_inj_left hu (by simp only [List.length_append,List.length_singleton];omega))
structure Ready (t:Both) (L:Log):Prop where
  fixed:agrees address L t
  codes:good t
  ordered:orderly t L
theorem Ready.before {L:Log} {t:Both} (h:Ready t L) {P S:Log} (s:Site)
    {v:OpenRow} (hi:v.index=row s) (hv:LeafLog L (stage s) v)
    {d:Digest} (he:L=P ++ [(leafKey (stage s) v.index v.setup v.body,d)] ++ S) :
    ∀ i∈blocks s,lookup P (address i)≠none:=by
  have htag:=leaf_values h.ordered.1 h.fixed s hi hv
  intro i hi' hm
  apply h.ordered.2 P S _ d he
  exact ⟨s,v.body,by rw [hi,htag],i,hi',hm⟩
theorem Ready.prefix {L P S:Log} {t:Both} (h:Ready t L) (he:L=P ++ S) :
    Ready t P:=by
  subst L
  refine ⟨?_,h.codes,?_,?_⟩
  · intro i d hi
    apply h.fixed i d
    unfold lookup at *
    rw [List.find?_append,hi]
    rfl
  · have hm:=h.ordered.1
    rw [List.map_append,List.nodup_append] at hm
    exact hm.1
  · intro R T q d hp
    exact h.ordered.2 R (T++S) _ _ (by rw [hp,List.append_assoc])
theorem Ready.logged {L:Log} {t:Both} (h:Ready t L) {P S:Log} (s:Site)
    {v:OpenRow} (hi:v.index=row s) (hv:LeafLog L (stage s) v)
    {d:Digest} (he:L=P ++ [(leafKey (stage s) v.index v.setup v.body,d)] ++ S)
    (i:Index) (hi':i∈blocks s):(address i,t i)∈P:=by
  have hp:=h.prefix (P:=P) (S:=[(leafKey (stage s) v.index v.setup v.body,d)] ++ S)
    (by rw [he,List.append_assoc])
  have hn:=h.before s hi hv he i hi'
  cases hx:lookup P (address i) with
  | none => exact (hn hx).elim
  | some p =>
    have hmem:=List.mem_of_find?_eq_some hx
    have hkey:p.1=address i:=by simpa using List.find?_some hx
    have heq:p=(address i,p.2):=Prod.ext hkey rfl
    rw [hp.fixed i p.2 (hx.trans (congrArg some heq)),←heq]
    exact hmem
def tagCharge:ℝ≥0:=1 / 2^192
variable (F:Both→Log→ℝ≥0)
def stopped (t:Both) (L:Log):=if orderly t L then F t L else 1
def expected:=paid address good (stopped F)
def state:=meter address good (stopped F)
theorem expected_empty (hf : ∀ t,good t→F t []=0) :
    expected F []≤setupCharge:=by
  apply initial
  exact fun t ht => by rw [stopped,ite_eq_left (orderly_nil _),hf _ ht]
theorem state_zero:state F []=0:=rfl
theorem state_sound (hf : ∀ t,good t→F t []=0) {L:Log} (h:state F L < 1) :
    ∃ t,Ready t L∧F t L < 1:=by
  obtain ⟨t,ht,hg,hf⟩:=meter_sound address good (stopped F)
    ((expected_empty F hf).trans_lt setupCharge_lt) h
  unfold stopped at hf
  split at hf
  · rename_i ho
    exact ⟨t,⟨ht,hg,ho⟩,hf⟩
  · exact (lt_irrefl _ hf).elim
def FixedStep (L:Log) (q:ByteArray) (ε:ℝ≥0) :=
  ∀ t,Ready t L→F t L < 1→ risk L q t < 1 →
    (∑ d:Digest,F t (L ++ [(q,answer address t q d)]))≤(F t L + ε) * Q
theorem expected_step {L:Log} {q:ByteArray} {ε:ℝ≥0}
    (hq:q∉L.map Prod.fst) (h:FixedStep F L q ε) :
    Drift (expected F) L q (ε+tagCharge):=by
  apply paid_step address good (stopped F) hq (risk L q) (early_mass L q)
  intro t ht hg hf hr
  have ho:orderly t L:=by
    by_contra hn
    simp [stopped,hn] at hf
  rw [stopped,ite_eq_left ho] at hf
  have hv:=h t ⟨ht,hg,ho⟩ hf hr
  rw [stopped,ite_eq_left ho]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hv
  intro d _
  exact ite_eq_left (orderly_step ho hq hr _)
theorem state_step (hf : ∀ t,good t→F t []=0)
    {L:Log} {q:ByteArray} {ε:ℝ≥0}
    (hq:q∉L.map Prod.fst) (h:FixedStep F L q ε) :
    Drift (state F) L q (ε+tagCharge + if L=[] then setupCharge else 0) :=
  meter_step address good (stopped F) (expected_empty F hf) (expected_step F hq h)
end
end Lvm6.ProjectedSetup
end
