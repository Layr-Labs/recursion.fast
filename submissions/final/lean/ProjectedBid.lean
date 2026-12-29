import ProjectedLateWire
import RecursionFast.Library.Prob
import QuadTaskProjectedFold

-- ProjectedDelayed.lean
section
/-! A fresh nonce reserves independent expansion answers. The contract
    samples them lazily, interspersed with ordinary requests. We couple
    these executions with a uniform tuple of reserved answers and an
    adaptive sequence of the remaining answers. -/
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
abbrev Tape (n:ℕ):=Fin n→Digest
def trial {m n:ℕ} (E:Tape m→Log→Prop) (z:Tape m→Plan n) :
    Finset (Tape m × Tape n) :=
  univ.filter fun p => E p.1 (answer (z p.1) p.2)
theorem mem_trial {m n:ℕ} (E:Tape m→Log→Prop) (z:Tape m→Plan n)
    (v:Tape m) (t:Tape n) :
    (v,t)∈trial E z↔E v (answer (z v) t):=by simp only [trial,mem_filter,mem_univ,true_and]
def waiting:(n:ℕ)→Plan n
  | 0 => .done
  | n+1 => .ask ByteArray.empty (fun _ => waiting n)
def remaining (m n:ℕ):Tape m × Tape (n+1) ≃ Digest × Tape m × Tape n where
  toFun p:=(p.2 0,p.1,Fin.tail p.2)
  invFun p:=(p.2.1,Fin.cons p.1 p.2.2)
  left_inv:=by rintro ⟨v,t⟩; simp [Fin.cons_self_tail]
  right_inv:=by rintro ⟨r,v,t⟩; simp
def exchange {m:ℕ} (i:Fin m) (n:ℕ):Tape m × Tape (n+1) ≃ Digest × Tape m × Tape n where
  toFun p:=(p.1 i,Function.update p.1 i (p.2 0),Fin.tail p.2)
  invFun p:=(Function.update p.2.1 i p.1,Fin.cons (p.2.1 i) p.2.2)
  left_inv:=by rintro ⟨v,t⟩; simp [Fin.cons_self_tail]
  right_inv:=by rintro ⟨r,v,t⟩; simp
theorem avg_lift {β γ:Type} [Fintype β] [Fintype γ]
    (e:β ≃ Digest × γ) (s:Finset β) (f:Digest→Finset γ)
    {p:Digest→ℝ≥0} (hp : ∀ r,p r≤mass (f r))
    (hi : ∀ r y,y∈f r→e.symm (r,y)∈s) :
    (2^256)⁻¹ * ∑ r,p r≤mass s:=by
  let u:=fun r => univ.filter (fun y => e.symm (r,y)∈s)
  rw [mass_split e s u (by intros; simp [u]),fintype_card_digest,Nat.cast_pow,
    Nat.cast_ofNat,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => (hp r).trans (mass_mono ?_)) bot_le
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,hi r y hy⟩
theorem consume {m n:ℕ} (q:ByteArray) (E:Tape m→Log→Prop)
    (z:Digest→Tape m→Plan n) {p:Digest→ℝ≥0}
    (hp : ∀ r,p r≤mass (trial (fun v T => E v ((q,r)::T)) (z r))) :
    (2^256)⁻¹ * ∑ r,p r ≤
      mass (trial E (fun v => .ask q (fun r => z r v))):=by
  apply avg_lift (remaining m n) _ _ hp
  rintro r ⟨v,t⟩ h
  simpa only [remaining,Equiv.coe_fn_symm_mk,mem_trial,answer,Fin.cons_zero,Fin.tail_cons] using h
theorem consumeReserved {m n:ℕ} (i:Fin m) (q:ByteArray) (E:Tape m→Log→Prop)
    (z:Digest→Tape m→Plan n) {p:Digest→ℝ≥0}
    (hp : ∀ r,p r≤mass (trial (fun v T =>
      ∀ u,E (Function.update v i r) ((q,u)::T)) (z r))) :
    (2^256)⁻¹ * ∑ r,p r≤mass (trial E
      (fun v => .ask q (fun u => z (v i) (Function.update v i u)))):=by
  apply avg_lift (exchange i n) _ _ hp
  rintro r ⟨v,t⟩ h
  rw [mem_trial] at h
  simpa [exchange,mem_trial,answer] using h (v i)
def Respects {m:ℕ} (K:Fin m→ByteArray) (v:Tape m) (T:Log):Prop :=
  ∀ i d,(K i,d)∈T→d=v i
def Predicts {α:Type} {m:ℕ} (K:Fin m→ByteArray) (B:α→Log→Prop)
    (L:Log) (n:ℕ) (E:Tape m→Log→Prop):Prop :=
  ∀ x T,B x (L ++ T)→T.length≤n∧((L ++ T).map Prod.fst).Nodup ∧
    ∀ v,Respects K v T → ∀ U,Includes T U→E v U
theorem impossible {α:Type} (B:α→Log→Prop) (p:OProg α) {L:Log}
    (hb : ∀ x T,¬B x (L ++ T)):prob B p L=0:=by
  have h:prob B p L≤prob (fun _ _ => False) p L:=by
    apply prob_mono_of_inv (fun L' => L <+: L')
    · exact fun _ _ _ h _ => h.trans (List.prefix_append _ _)
    · rintro x _ ⟨T,rfl⟩ hx
      exact hb x T hx
    · exact List.prefix_refl _
  rw [prob_eq_zero (B:=fun (_:α) (_:Log) => False) (by simp)] at h
  exact le_antisymm h bot_le
theorem predicts_step {α:Type} {m n:ℕ} {K:Fin m→ByteArray}
    {B:α→Log→Prop} {L:Log} {E:Tape m→Log→Prop}
    (hb:Predicts K B L (n+1) E) (q:ByteArray) (r:Digest)
    (hq : ∀ i,q≠K i) :
    Predicts K B (L ++ [(q,r)]) n (fun v T => E v ((q,r)::T)):=by
  intro x T hx
  rw [List.append_assoc,List.singleton_append] at hx ⊢
  obtain ⟨hl,hc,ht⟩:=hb x _ hx
  refine ⟨Nat.le_of_succ_le_succ hl,hc,?_⟩
  intro v hv U hi
  apply ht v _ ((q,r)::U)
  · intro e he hh
    rcases List.mem_cons.mp he with he|he
    · exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons.mpr (.inr (hi e he hh))
  · intro i d hd
    rcases List.mem_cons.mp hd with hd|hd
    · exact (hq i (congrArg Prod.fst hd).symm).elim
    · exact hv i d hd
theorem predicts_reserved {α:Type} {m n:ℕ} {K:Fin m→ByteArray}
    {B:α→Log→Prop} {L:Log} {E:Tape m→Log→Prop}
    (hb:Predicts K B L (n+1) E) (i:Fin m) (r:Digest)
    (hk:Function.Injective K)
    (ha : ∀ i,¬(select (K i) = .leaf∨select (K i) = .node)) :
    Predicts K B (L ++ [(K i,r)]) n
      (fun v T => ∀ u,E (Function.update v i r) ((K i,u)::T)):=by
  intro x T hx
  rw [List.append_assoc,List.singleton_append] at hx ⊢
  obtain ⟨hl,hc,ht⟩:=hb x _ hx
  refine ⟨Nat.le_of_succ_le_succ hl,hc,?_⟩
  have hn:K i∉T.map Prod.fst:=by
    have h:((L ++ (K i,r)::T).map Prod.fst).Nodup:=hc
    rw [List.map_append] at h
    exact (List.nodup_cons.mp h.of_append_right).1
  intro v hv U hi u
  apply ht (Function.update v i r) _ ((K i,u)::U)
  · intro e he hh
    rcases List.mem_cons.mp he with he|he
    · subst e; exact (ha i hh).elim
    · exact List.mem_cons.mpr (.inr (hi e he hh))
  · intro j d hd
    rcases List.mem_cons.mp hd with hd|hd
    · have hji:=hk (congrArg Prod.fst hd)
      rw [hji,Function.update_self]
      exact congrArg Prod.snd hd
    · have hji:j≠i:=by
        intro he; subst j
        exact hn (List.mem_map_of_mem hd)
      rw [Function.update_of_ne hji]
      exact hv j d hd
theorem delayed {α:Type} {m:ℕ} {K:Fin m→ByteArray}
    (hk:Function.Injective K)
    (ha : ∀ i,¬(select (K i) = .leaf∨select (K i) = .node))
    (B:α→Log→Prop) (p:OProg α) {L:Log} {n:ℕ} {E:Tape m→Log→Prop}
    (hb:Predicts K B L n E) :
    ∃ z:Tape m→Plan n,prob B p L≤mass (trial E z):=by
  induction p generalizing L n E with
  | ret x =>
    refine ⟨fun _ => waiting n,?_⟩
    rw [prob_ret]
    by_cases hx:B x L
    · rw [ind_of hx]
      have he:trial E (fun _ => waiting n)=univ:=by
        ext ⟨v,t⟩
        rw [mem_trial,iff_true_intro (mem_univ _),iff_true]
        exact (hb x [] (by simpa using hx)).2.2 v (by simp [Respects]) _ (by simp [Includes])
      rw [he,mass_univ]
    · rw [ind_of_not hx]
      exact bot_le
  | query q k ih =>
    rw [prob]
    split
    · rename_i e _
      exact ih e.2 hb
    cases n with
    | zero =>
      refine ⟨fun _ => waiting 0,?_⟩
      have h : ∀ r,prob B (k r) (L ++ [(q,r)])=0:=by
        intro r
        apply impossible
        intro x T hx
        rw [List.append_assoc,List.singleton_append] at hx
        exact Nat.not_succ_le_zero _ (hb x _ hx).1
      simp only [h,sum_const_zero,mul_zero]
      exact bot_le
    | succ n =>
      by_cases hq : ∃ i,q=K i
      · obtain ⟨i,rfl⟩:=hq
        choose z hz using fun r => ih r (predicts_reserved hb i r hk ha)
        exact ⟨_,consumeReserved i (K i) E z hz⟩
      · push Not at hq
        choose z hz using fun r => ih r (predicts_step hb q r hq)
        exact ⟨_,consume q E z hz⟩
end
end Lvm6.ProjectedShort
end

-- ProjectedQueryBound.lean
section
/- A local Fiat–Shamir bound for an actual projected query opening. The
   support set, root and nonce request are fixed by the prefix, while
   every later request can be chosen adaptively. -/
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
def Attested (P T:Log) (a:Stage) (root r:Digest) (S:Finset (Site a)):Prop :=
  ¬Bad (P ++ T) ∧ ¬Wide (P ++ T)∧BoundRoot P root ∧
  ∃ pub prev rd o,OpenLog (P ++ T) pub a root prev rd o∧o.challenge.draw=r ∧
    ∀ row∈o.rows,∀ u:Site a,u.val=row.index →
      ∀ d,named P a root (height a) row.index
        (leafKey a row.index row.setup row.body,d)→u∈S
def sampled (P:Log) (a:Stage) (root r:Digest) (S:Finset (Site a))
    (v:Stream a) (U:Log):Prop :=
  r∈accepted a ∧ ∀ i,pos a v i∈S∨changed P U a root (pos a v i)
theorem attested_sample {P T:Log} {a:Stage} {root r d:Digest} {ctr:ℕ}
    {S:Finset (Site a)} (hj:ctr < 2^32) (ha:Attested P ((coinKey d ctr,r)::T) a root r S)
    {v:Stream a} (hv:Respects (address a r) v T) {U:Log} (hu:Includes T U) :
    sampled P a root r S v U:=by
  obtain ⟨hc,hw,hr,pub,prev,rd,o,ho,hx,hs⟩:=ha
  obtain ⟨hg,v',_,hm,ht⟩:=log_open ho hc hw hr S (fun row => row∈o.rows)
    (fun _ h => h) (fun u row hu h => hs row h u hu)
  rw [hx] at hg hm
  have ht':r∉badAnswers P (coinKey d ctr):=by
    rw [badAnswers,mem_filter]
    intro h
    exact clean_prefix (tail:=T) (by simpa only [List.append_assoc,List.singleton_append] using hc) h.2
  have he:v'=v:=by
    funext i
    have h:=hm i
    rw [List.mem_append,List.mem_cons] at h
    rcases h with h|h|h
    · exact (address_free ht' i (List.mem_map_of_mem h)).elim
    · have hx':=congrArg (fun p:Entry => select p.1) h
      simp only [address_kind,select_nonce d hj] at hx'
      nomatch hx'
    · exact hv i _ h
  subst v'
  have inc:Includes ((coinKey d ctr,r)::T) U:=by
    intro e h he
    rcases List.mem_cons.mp h with h|h
    · subst e; simp [select_nonce d hj] at he
    · exact hu _ h he
  exact ⟨hg,fun i => (ht i).imp_right (change_suffix inc)⟩
theorem reserve_compatible {α:Type} (B:α→Log→Prop) {P:Log} {a:Stage}
    {root d:Digest} {ctr n:ℕ} {S:Finset (Site a)} (hj:ctr < 2^32) (r:Digest)
    (hb : ∀ T x,B x (P ++ (coinKey d ctr,r)::T) →
      T.length≤n∧Attested P ((coinKey d ctr,r)::T) a root r S) :
    Predicts (address a r) B (P ++ [(coinKey d ctr,r)]) n (sampled P a root r S):=by
  intro x T hx
  rw [List.append_assoc,List.singleton_append] at hx ⊢
  obtain ⟨hl,ha⟩:=hb _ _ hx
  exact ⟨hl,Classical.byContradiction fun h => ha.1 (.inl h),fun _ hv _ hu => attested_sample hj ha hv hu⟩
theorem query_bound {α:Type} {a:Stage} {n:ℕ} {P:Log} {d:Digest} {ctr:ℕ}
    (hp : ¬Bad P) (hq:coinKey d ctr∉P.map Prod.fst) (hl:P.length < logCap)
    (hj:ctr < 2^32) (hn:n≤logCap) (root:Digest) (S:Finset (Site a))
    (hs:S.card < a.threshold) (hc:potential P < 1)
    (B:α→Log→Prop) (p:Digest→OProg α)
    (hb : ∀ r,r∉badAnswers P (coinKey d ctr) → ∀ T x,B x (P ++ (coinKey d ctr,r)::T) →
      T.length≤n∧Attested P ((coinKey d ctr,r)::T) a root r S) :
    prob B (.query (coinKey d ctr) p) P ≤
      nn (charge (.projected (ticket a))) + 1/2^153:=by
  let q:=coinKey d ctr
  let table:=badAnswers P q
  let E (r:Digest) (v:Stream a) (U:Log):=r∈table∨sampled P a root r S v U
  have step : ∀ r,∃ z:Stream a→Plan n,
      prob B (p r) (P ++ [(q,r)])≤mass (trial (E r) z):=by
    intro r
    by_cases h:r∈table
    · refine ⟨fun _ => waiting n,?_⟩
      have he:trial (E r) (fun _ => waiting n)=univ:=by
        ext ⟨v,t⟩
        simp only [mem_trial,mem_univ,iff_true]
        exact .inl h
      rw [he,mass_univ]
      exact prob_le_one _ _ _
    · have h₁:Function.Injective (address a r):=fun _ _ he => (address_inj he).2
      have h₂ : ∀ i:Fin (rows a),¬(select (address a r i) = .leaf ∨
          select (address a r i) = .node):=by simp [address_kind]
      apply delayed h₁ h₂
      intro x T hx
      obtain ⟨ht,hc',hr⟩:=reserve_compatible B hj r (hb r h) x T hx
      exact ⟨ht,hc',fun v hv U hu => .inr (hr v hv U hu)⟩
  have hf:P.find? (fun e => e.1=coinKey d ctr)=none:=by
    rw [List.find?_eq_none]
    intro e he
    simp only [decide_eq_true_eq]
    intro h; exact hq (List.mem_map.mpr ⟨e,he,h⟩)
  choose z hz using step
  rw [prob,hf]
  refine le_trans ?_ (forged_bound hp hq hl hn root S z hs hc)
  apply avg_lift (Equiv.prodAssoc Digest (Stream a) (Tape n)) _ _ hz
  rintro r ⟨v,t⟩ h
  rw [mem_trial] at h
  simp only [forged,mem_union,mem_product,mem_filter,mem_univ,true_and,and_true]
  exact h
end
end Lvm6.ProjectedShort
end

-- ProjectedReserve.lean
section
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
local instance:Nonempty (OProg Unit):=⟨.ret ()⟩
theorem separate {J:Type} [Nonempty J] (f:Digest→J→ℝ≥0)
    (s:Finset Digest) (b:ℝ≥0) (h : ∀ p:Digest→J,∑ r∈s,f r (p r)≤b) :
    ∑ r∈s,(⨆ j,f r j)≤b:=by
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert r s hr ih =>
    have hj (j:J) (p:Digest→J):f r j + ∑ d∈s,f d (p d)≤b:=by
      have ht:=h (Function.update p r j)
      rw [sum_insert hr,Function.update_self] at ht
      have he : ∑ d∈s,f d (Function.update p r j d) = ∑ d∈s,f d (p d) :=
        sum_congr rfl fun d hd => by rw [Function.update_of_ne (show d≠r by
          rintro rfl; exact hr hd)]
      rwa [he] at ht
    obtain ⟨j⟩ := ‹Nonempty J›
    have hj' (u:J):f r u + ∑ d∈s,(⨆ v,f d v)≤b:=by
      have hm:f r u≤b:=le_self_add.trans (hj u (fun _ => u))
      exact (le_tsub_iff_left hm).mp (ih _ fun p => (le_tsub_iff_left hm).mpr (hj u p))
    rw [sum_insert hr]
    have hm : ∑ d∈s,(⨆ v,f d v)≤b:=le_add_self.trans (hj' j)
    exact (le_tsub_iff_right hm).mp (ciSup_le fun u => (le_tsub_iff_right hm).mpr (hj' u))
def reserve (B:Log→Prop) (T:Log) :=
  ⨆ p:OProg Unit,prob (fun _ => B) p T
theorem reserve_ge (B:Log→Prop) (T:Log) (p:OProg Unit) :
    prob (fun _ => B) p T≤reserve B T :=
  le_ciSup (f:=fun x:OProg Unit => prob (fun _ => B) x T) ⟨1,by rintro _ ⟨r,rfl⟩; exact prob_le_one _ _ _⟩ p
theorem reserve_realized {B:Log→Prop} {T:Log} (h:B T) :
    1≤reserve B T:=by
  refine le_trans ?_ (reserve_ge B T (.ret ()))
  rw [prob_ret,ind_of (B:=fun _ => B) h]
theorem reserve_spend {B:Log→Prop}
    (hn : ∀ T,B T→(T.map Prod.fst).Nodup) (T:Log) (q:ByteArray) :
    (∑ r:Digest,reserve B (T ++ [(q,r)]))≤reserve B T * 2^256:=by
  apply separate (fun r p => prob (fun _ => B) p (T ++ [(q,r)]))
  intro p
  by_cases h:q∈T.map Prod.fst
  · have he (r:Digest):prob (fun _ => B) (p r) (T ++ [(q,r)])=0:=by
      apply impossible
      intro _ L he
      have hdu:=hn _ he
      rw [List.map_append,List.map_append] at hdu
      exact (List.nodup_append.mp hdu.of_append_left).2.2 _ h q (by simp) rfl
    rw [sum_eq_zero (fun r _ => he r)]
    exact bot_le
  · have hf:T.find? (fun e => e.1=q)=none:=by
      apply List.find?_eq_none.mpr
      exact fun e he hh => h (List.mem_map.mpr ⟨e,he,of_decide_eq_true hh⟩)
    have hu:=reserve_ge B T (.query q p)
    rw [prob,hf] at hu
    exact (div_le_iff₀ N_pos).mp (by rwa [div_eq_inv_mul])
structure Bid where
  stage:Stage
  root:Digest
  support:Finset (Site stage)
  small:support.card < stage.threshold
namespace Bid
variable (b:Bid) (P:Log) (r:Digest)
def relevant (q:ByteArray):Prop :=
  (select q = .leaf∨select q = .node) ∨ ∃ i,q=address b.stage r i
def success (T:Log):Prop :=
  T.length≤logCap∧(T.map Prod.fst).Nodup ∧
    ∃ v:Stream b.stage,(∀ i,(address b.stage r i,v i)∈T) ∧
      sampled P b.stage b.root r b.support v T
def observe (T:Log):Log :=
  (T.drop (P.length+1)).filter fun e => decide (b.relevant r e.1)
def risk (T:Log):=reserve (b.success P r) (b.observe P r T)
theorem skip (T:Log) (q:ByteArray) (d:Digest)
    (h : ¬b.relevant r q):b.risk P r (T ++ [(q,d)])=b.risk P r T:=by
  by_cases ht:P.length + 1≤T.length
  · simp [risk,observe,List.drop_append_of_le_length ht,h]
  · have h₁:T.length≤P.length + 1:=by omega
    have h₂:(T ++ [(q,d)]).length≤P.length + 1:=by simp; omega
    simp only [risk,observe,List.drop_eq_nil_of_le h₁,List.drop_eq_nil_of_le h₂]
theorem risk_step (T:Log) (q:ByteArray) :
    (∑ d:Digest,b.risk P r (T ++ [(q,d)]))≤b.risk P r T * 2^256:=by
  by_cases h:P.length + 1≤T.length∧b.relevant r q
  · have he (d:Digest):b.observe P r (T ++ [(q,d)])=b.observe P r T ++ [(q,d)]:=by
      simp [observe,List.drop_append_of_le_length h.1,h.2]
    simp only [risk,he]
    exact reserve_spend (fun _ h => h.2.1) _ _
  · have he (d:Digest):b.risk P r (T ++ [(q,d)])=b.risk P r T:=by
      by_cases hn:b.relevant r q
      · have hx : ¬ P.length+1≤T.length:=fun ht => h ⟨ht,hn⟩
        have h₁:T.length≤P.length + 1:=by omega
        have h₂:(T ++ [(q,d)]).length≤P.length + 1:=by simp; omega
        simp only [risk,observe,List.drop_eq_nil_of_le h₁,List.drop_eq_nil_of_le h₂]
      · exact b.skip P r T q d hn
    simp only [he,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_comm _ _).le
theorem history (T:Log) (q:ByteArray) :
    b.observe P r (P ++ (q,r)::T) =
      T.filter (fun e => decide (b.relevant r e.1)):=by
  simp [observe,← List.drop_drop]
theorem sufficient :
    Predicts (address b.stage r) (α:=Unit) (fun _ => b.success P r) [] logCap
      (sampled P b.stage b.root r b.support):=by
  intro _ T ht
  simp only [List.nil_append] at ht ⊢
  obtain ⟨hl,hn,v,hv,h⟩:=ht
  refine ⟨hl,hn,?_⟩
  intro w hw U hu
  have hh:v=w:=funext fun i => hw i _ (hv i)
  subst w
  exact ⟨h.1,fun i => (h.2 i).imp_right (change_suffix hu)⟩
def price:ℝ≥0 :=
  (if r∈accepted b.stage then mass (confined b.stage (b.support∪prior b.stage P))
    else 0) + 1/2^153
theorem initial (q:ByteArray) (hp : ¬Bad P) (hl:P.length≤logCap) (hc:potential P < 1) :
    b.risk P r (P ++ [(q,r)])≤b.price P r:=by
  unfold risk
  rw [b.history P r [] q]
  apply ciSup_le
  intro p
  obtain ⟨z,hz⟩:=delayed
    (K:=address b.stage r) (fun _ _ h => (address_inj h).2)
    (by simp [address_kind]) _ p (b.sufficient P r)
  refine hz.trans ?_
  let D:=b.support∪prior b.stage P
  let M:=fun v => liftFuture hp b.stage b.root (z v)
  let S:=if r∈accepted b.stage then confined b.stage D else ∅
  have hs:D.card≤b.stage.late :=
    prior_coverage b.stage _ hl _ hc _ _ b.small (coverage b.stage P)
  have he:trial (sampled P b.stage b.root r b.support) z ⊆
      S ×ˢ univ∪futureBad D (block b.stage) M:=by
    rintro ⟨v,t⟩ h
    rw [mem_trial] at h
    simp only [mem_union,mem_product,mem_univ,and_true]
    by_cases hv:v∈confined b.stage D
    · exact .inl (by simpa only [S,ite_eq_left h.1] using hv)
    · exact .inr (escape hp z b.support v t h.2 hv)
  refine ((mass_mono he).trans (mass_union _ _)).trans ?_
  rw [mass_prod,mass_univ,mul_one]
  apply add_le_add _ (future_mass le_rfl D _ M hs (block_bound b.stage))
  unfold S D
  split
  · exact le_rfl
  · simp [mass]
theorem realized {T:Log} {q:ByteArray} (h:Attested P ((q,r)::T) b.stage b.root r b.support)
    (hq:select q = .coin .nonce) (hl:(P ++ (q,r)::T).length≤logCap) :
    1≤b.risk P r (P ++ (q,r)::T):=by
  obtain ⟨hc,hw,hr,pub,prev,rd,o,ho,hx,hs⟩:=h
  obtain ⟨hg,v,_,hm,ht⟩:=log_open ho hc hw hr b.support (fun row => row∈o.rows)
    (fun _ h => h) (fun u row hu h => hs row h u hu)
  rw [hx] at hg hm
  have hn:((P ++ (q,r)::T).map Prod.fst).Nodup :=
    Classical.byContradiction fun hn => hc (.inl hn)
  rw [List.map_append,List.map_cons] at hn
  have hf:r∉badAnswers P q:=by
    rw [badAnswers,mem_filter]
    intro h
    exact clean_prefix (tail:=T) (by simpa only [List.append_assoc,List.singleton_append] using hc) h.2
  unfold risk
  rw [b.history]
  apply reserve_realized
  refine ⟨(List.length_filter_le _ _).trans (by simp at hl; omega),?_,v,?_,hg,?_⟩
  · exact (List.filter_sublist.map Prod.fst).nodup (List.nodup_cons.mp hn.of_append_right).2
  · intro i
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (.inr ⟨i,rfl⟩)⟩
    have h:=hm i
    rw [List.mem_append,List.mem_cons] at h
    rcases h with h|h|h
    · exact (address_free hf i (List.mem_map_of_mem h)).elim
    · have hx':=congrArg (fun p:Entry => select p.1) h
      simp only [address_kind,hq] at hx'
      nomatch hx'
    · exact h
  · intro i
    refine (ht i).imp_right (change_suffix ?_)
    intro e he he'
    rcases List.mem_cons.mp he with he|he
    · subst e; simp [hq] at he'
    · exact List.mem_filter.mpr ⟨he,decide_eq_true (.inl he')⟩
end Bid
end
end Lvm6.ProjectedShort
end

-- ProjectedBid.lean
section
namespace Lvm6.ProjectedShort.Bid
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open Quad.Pending Quad.Tasks.Pay Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable (b:Bid) (P:Log) (q:ByteArray) (r:Digest)
def issue:Extra.Bet :=
  if P.length < logCap∧potential P < 1 ∧ ¬Bad (P ++ [(q,r)]) then
     ⟨b.risk P r,fun T k _ => b.risk_step P r T k⟩
  else Extra.Bet.none
theorem insensitive (T:Log) (k:ByteArray) (d:Digest)
    (ha : ¬(select k = .leaf∨select k = .node))
    (he : ∀ i,k≠address b.stage r i) :
    (b.issue P q r).value (T ++ [(k,d)])=(b.issue P q r).value T:=by
  unfold issue
  split
  · exact b.skip P r T k d (fun h => h.elim ha (fun ⟨i,hi⟩ => he i hi))
  · rfl
theorem setup (T:Log) (k:ByteArray) (d:Digest) (hk:select k = .setup) :
    (b.issue P q r).value (T ++ [(k,d)])=(b.issue P q r).value T:=by
  apply b.insensitive P q r T k d (by simp [hk])
  intro i hi
  rw [hi,address_kind] at hk
  nomatch hk
theorem older (T:Log) (k:ByteArray) (d:Digest)
    (ha:select k = .coin .field∨select k = .coin .index)
    (he:Lvm.FS.win k 0∈P.map Prod.snd) :
    (b.issue P q r).value (T ++ [(k,d)])=(b.issue P q r).value T:=by
  by_cases hb:Bad (P ++ [(q,r)])
  · simp [issue,hb,Extra.Bet.none]
  apply b.insensitive P q r T k d (by rcases ha with h|h <;> simp [h])
  intro i hi
  rw [hi,address_eq,coin_parent] at he
  exact earlier_seed (L:=P) (q:=q) (d:=r) (by simp [badAnswers,hb]) he rfl
theorem detect {T:Log} (hq:select q = .coin .nonce) (hl:(P ++ (q,r)::T).length≤logCap)
    (hc:potential P < 1)
    (billed:(b.issue P q r).value (P ++ (q,r)::T) < 1)
    (h:Attested P ((q,r)::T) b.stage b.root r b.support):False:=by
  have hs:P.length < logCap:=by simp at hl; omega
  have hh : ¬Bad (P ++ [(q,r)]):=clean_prefix (tail:=T)
    (by simpa only [List.append_assoc,List.singleton_append] using h.1)
  simp only [issue,hs,hc,hh,not_false_eq_true,and_self,ite_true] at billed
  exact (b.realized P r h hq hl).not_gt billed
theorem price_bound (hl:P.length≤logCap) (hc:potential P < 1) :
    (∑ a:Digest,b.price P a)≤(allowance + 1/2^153) * Q:=by
  let S:=b.support∪prior b.stage P
  have hs:S.card≤b.stage.late :=
    prior_coverage b.stage _ hl _ hc _ _ b.small (coverage b.stage P)
  have h₁:mass (confined b.stage S)≤nn (raw (ticket b.stage)):=by
    rw [sample_nn]
    exact (mass_confined _ _).trans (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) zero_le) _)
  have h₂:mass (accepted b.stage) * mass (confined b.stage S)≤allowance:=by
    rw [mass_accepted]
    exact (mul_le_mul_of_nonneg_left h₁ zero_le).trans
      (le_self_add.trans (nonce_bound (ticket b.stage)))
  simp only [price,sum_add_distrib,const_sum,add_mul]
  apply add_le_add_left
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  unfold mass at h₂
  rw [fintype_card_digest,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div] at h₂
  exact (div_le_iff₀ N_pos).mp h₂
theorem charged :
    (∑ a:Digest,(b.issue P q a).value (P ++ [(q,a)])) ≤
      (allowance + 1/2^153) * Q:=by
  by_cases h:P.length < logCap∧potential P < 1
  · refine (sum_le_sum ?_).trans (b.price_bound P h.1.le h.2)
    intro a _
    rw [issue]
    split
    · rename_i ht
      exact b.initial P a q (clean_prefix ht.2.2) h.1.le h.2
    · exact bot_le
  · have he (a:Digest) : ¬(P.length < logCap∧potential P < 1 ∧ ¬Bad (P ++ [(q,a)])) :=
      fun h' => h ⟨h'.1,h'.2.1⟩
    simp [issue,he,Extra.Bet.none]
end
end Lvm6.ProjectedShort.Bid
end
