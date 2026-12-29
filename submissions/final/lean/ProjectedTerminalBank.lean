import ProjectedAncestors
import ProjectedTerminalReceipt
import ProjectedOrigin
import ProjectedRetroRatio
import ProjectedRetroRise

-- ProjectedPastCost.lean
section
namespace Lvm6.ProjectedPending
open ProjectedTranscript RecursionFast Finset
open Quad.Pending Quad.Tasks
open scoped Classical NNReal
noncomputable section
variable {P:Log}
def mean (z:Past P→Log→ℝ≥0) (L:Log) :=
  ProjectedSetup.average (earlierKeys P) L (fun v => z v L)
def distinctFromPast (P:Log) (q:ByteArray):Prop :=
  ¬∃ i,q=earlierKeys P i
theorem distinct_of_role {q:ByteArray}
    (h : ¬(select q = .coin .field∨select q = .coin .index)) :
    distinctFromPast P q:=by
  rintro ⟨i,rfl⟩
  exact h (prior_spec i.property).2
theorem mean_identity (z:Digest→Past P→Log→ℝ≥0) {q:ByteArray}
    (hq:distinctFromPast P q) (L:Log) :
    (∑ d:Digest,mean (z d) (L ++ [(q,d)])) =
      ProjectedSetup.average (earlierKeys P) L
        (fun v => ∑ d:Digest,z d v (L ++ [(q,d)])):=by
  simp only [mean,ProjectedSetup.average,← sum_div,
    fun t d => Joint.fill_miss (earlierKeys P) L t q d hq]
  rw [sum_comm]
theorem mean_initial (z:Digest→Past P→Log→ℝ≥0) {q:ByteArray}
    (hq:distinctFromPast P q) {a:ℝ≥0}
    (h : ∀ v,ProjectedSetup.agrees (earlierKeys P) P v →
      (∑ d:Digest,z d v (P ++ [(q,d)]))≤a) :
    (∑ d:Digest,mean (z d) (P ++ [(q,d)]))≤a:=by
  rw [mean_identity z hq]
  exact (ProjectedSetup.avg_mono (earlierKeys P) P (g:=fun _ => a) h).trans_eq
    (ProjectedSetup.avg_const _ _ _)
theorem mean_step (z:Past P→Log→ℝ≥0) {q:ByteArray}
    (hq:distinctFromPast P q) (L:Log)
    (h : ∀ v,ProjectedSetup.agrees (earlierKeys P) L v →
      (∑ d:Digest,z v (L ++ [(q,d)]))≤z v L * Q) :
    (∑ d:Digest,mean z (L ++ [(q,d)]))≤mean z L * Q:=by
  rw [mean_identity (fun _ => z) hq,mean,← ProjectedSetup.avg_mul]
  exact ProjectedSetup.avg_mono (earlierKeys P) L h
theorem mean_raise (z:Past P→Log→ℝ≥0) {q:ByteArray}
    (hq:distinctFromPast P q) (L:Log) (d:Digest) (a:ℝ≥0)
    (h : ∀ v,ProjectedSetup.agrees (earlierKeys P) L v →
      z v (L ++ [(q,d)])≤z v L * a) :
    mean z (L ++ [(q,d)])≤mean z L * a:=by
  rw [mean,mean,← ProjectedSetup.avg_mul]
  have hfill (t:Past P):=Joint.fill_miss (earlierKeys P) L t q d hq
  simp only [ProjectedSetup.average,hfill]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun t _ => h _ (ProjectedSetup.agrees_fill _ _ t)) zero_le
theorem mean_inert (z:Past P→Log→ℝ≥0) {q:ByteArray} (L:Log)
    (h : ∀ v d,z v (L ++ [(q,d)])=z v L) :
    (∑ d:Digest,mean z (L ++ [(q,d)]))=mean z L * Q:=by
  simp only [mean,ProjectedSetup.average,h,← sum_div,div_mul_eq_mul_div]
  exact congrArg (fun x:ℝ≥0 => x / Fintype.card (Past P))
    (Joint.draw_sum (earlierKeys P) L q (fun v => z v L))
theorem mean_skip (z:Past P→Log→ℝ≥0) {q:ByteArray}
    (hq:distinctFromPast P q) (L:Log) (d:Digest)
    (h : ∀ v,z v (L ++ [(q,d)])=z v L) :
    mean z (L ++ [(q,d)])=mean z L:=by
  simp only [mean,ProjectedSetup.average,h,fun t => Joint.fill_miss (earlierKeys P) L t q d hq]
theorem exists_small {z:Past P→Log→ℝ≥0} {L:Log} (h:mean z L < 1) :
    ∃ v,ProjectedSetup.agrees (earlierKeys P) L v∧z v L < 1 :=
  ProjectedSetup.witness _ h
end
end Lvm6.ProjectedPending
end

-- ProjectedTerminalIssue.lean
section
namespace Lvm6.ProjectedTerminalIssue
open RecursionFast Lvm.Bip ProjectedTranscript ProjectedOrigin
open Lvm.FS (Scheme FullBad not_fullBad_of_append)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap
open ProjectedTerminalReceipt ProjectedPending ProjectedLedger
open Quad.Pending Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
variable {S:Scheme} {P L:Log} {q:ByteArray}
def valid (L:Log):Prop := ¬ FullBad L ∧ ¬ BadTop L ∧ ¬ BadOff L
theorem valid.earlier {T:Log} (h:valid (L ++ T)):valid L :=
  ⟨not_fullBad_of_append h.1,not_badTop_of_append h.2.1,
    fun h' => h.2.2 (badOff_mono h')⟩
theorem no_meta (h:select q ≠ .terminal):mchgMeta q=none:=by
  cases hm:mchgMeta q with
  | none => rfl
  | some x => exact False.elim (h ((class_auth q).2.mp (mchgMeta_qTag hm)))
structure Receipt (S:Scheme) (P:Log) where
  label:Label S P
  choose:Past P→Option Group
namespace Receipt
variable (R:Receipt S P)
def term (d:Digest) (v:Past P) (L:Log) :=
  match R.choose v with
  | none => (0:ℝ≥0)
  | some G => G.cost R.label d L
def bare (d:Digest) (L:Log):=mean (R.term d) L
def cost (d:Digest) (L:Log):=if valid L then R.bare d L else 0
theorem bare_birth (hs:LastLayout S) (hb : ¬Bad P) (hq:select q = .chain) :
    ∑ d:Digest,R.bare d (P ++ [(q,d)])≤(εIB + (mchgX (ambOfLog P)).toNNReal) * Q:=by
  refine mean_initial R.term (distinct_of_role (by simp [hq])) ?_
  intro v _
  unfold term
  cases hx:R.choose v with
  | none => simp
  | some G =>
    rw [mul_comm]
    exact G.cost_birth R.label hs hb hq
theorem birth (hs:LastLayout S) (hb : ¬Bad P) (hq:select q = .chain) :
    ∑ d:Digest,R.cost d (P ++ [(q,d)])≤(εIB + (mchgX (ambOfLog P)).toNNReal) * Q:=by
  apply (sum_le_sum _).trans (R.bare_birth hs hb hq)
  intro d _
  unfold cost
  split <;> simp
variable (d:Digest)
theorem ordinary (hs:LastLayout S) (hP:P <+: L) (hl:P.length < L.length)
    (hq:select q ≠ .terminal) :
    ∑ a:Digest,R.cost d (L ++ [(q,a)])≤R.cost d L * Q:=by
  by_cases hv:valid L
  · rw [show R.cost d L=R.bare d L by rw [cost,ite_eq_left hv]]
    have hb : ∑ a:Digest,R.bare d (L ++ [(q,a)])≤R.bare d L * Q:=by
      by_cases hc:select q = .chain
      · refine mean_step _ (distinct_of_role (by simp [hc])) _ ?_
        intro v _
        unfold term
        cases hx:R.choose v with
        | none => simp
        | some G =>
          rw [mul_comm]
          exact G.cost_chain R.label d hs hP hl hc
      · apply le_of_eq
        refine mean_inert _ _ ?_
        intro v a
        unfold term
        cases hx:R.choose v with
        | none => rfl
        | some G => exact G.cost_inert R.label d hs hP hl hc (no_meta hq) a
    refine (sum_le_sum ?_).trans hb
    intro a _
    unfold cost
    split <;> simp
  · have hn (a:Digest) : ¬valid (L ++ [(q,a)]):=fun h => hv h.earlier
    simp [cost,hn]
theorem inert (hs:LastLayout S) (hP:P <+: L) (hl:P.length < L.length)
    (hq:select q = .setup) (a:Digest):R.cost d (L ++ [(q,a)])≤R.cost d L:=by
  by_cases hv:valid (L ++ [(q,a)])
  · rw [cost,cost,ite_eq_left hv,ite_eq_left hv.earlier]
    apply le_of_eq
    refine mean_skip _ (distinct_of_role (by simp [hq])) _ _ ?_
    intro v
    unfold term
    cases hx:R.choose v with
    | none => rfl
    | some G => exact G.cost_inert R.label d hs hP hl (by simp [hq]) (no_meta (by simp [hq])) a
  · rw [cost,ite_eq_right hv]
    exact zero_le
theorem up (hs:LastLayout S) (hP:P <+: L) (hl:P.length < L.length)
    (hq:select q = .terminal) (a:Digest) :
    R.cost d (L ++ [(q,a)])≤R.cost d L *
      ProjectedRetro.ratio S L (L ++ [(q,a)]) (caps R.label.root) (cuts R.label.j):=by
  by_cases hv:valid (L ++ [(q,a)])
  · rw [cost,cost,ite_eq_left hv,ite_eq_left hv.earlier]
    refine mean_raise _ (distinct_of_role (by simp [hq])) _ _ _ ?_
    intro v _
    unfold term
    cases hx:R.choose v with
    | none => simp
    | some G => exact G.cost_raise R.label d hs hP hl (by simp [hq]) a
  · rw [cost,ite_eq_right hv]
    exact zero_le
theorem live (h:R.cost d L≠0):valid L∧R.label.ok L:=by
  by_cases hv:valid L
  · refine ⟨hv,?_⟩
    by_contra hn
    apply h
    have he (v:Past P):R.term d v L=0:=by
      unfold term
      cases R.choose v <;> simp [Group.cost,hn]
    simp [cost,hv,bare,mean,ProjectedSetup.average,he]
  · simp [cost,hv] at h
theorem root_safe (hP:P <+: L) (hq:q∉L.map Prod.fst) (a:Digest)
    (h:R.cost d (L ++ [(q,a)])≠0) (hx:IsRootQ q)
    (i:ℕ) (c:Lvm.FS.CapI) (root:Digest)
    (hi:(caps R.label.root)[i]? = some c) (he:c.cap[0]? = some root):a≠root:=by
  have hi':=(List.getElem?_eq_some_iff.mp hi).1
  change i < 3 at hi'
  have hz:root=R.label.root:=by
    interval_cases i <;> simp only [caps,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq] at hi <;> subst c <;> simp [ci] at he
    exact he.symm
  subst root
  intro ha
  have hm:=(R.live d h).2 (q,a) (by simp) ha hx
  rw [List.take_append_of_le_length (R.label.hj.trans hP.length_le)] at hm
  exact hq (List.mem_map.mpr ⟨_,List.mem_of_mem_take hm,rfl⟩)
end Receipt
end
end Lvm6.ProjectedTerminalIssue
end

-- ProjectedTerminalBank.lean
section
namespace Lvm6.ProjectedTerminalBank
open RecursionFast Lvm.Bip ProjectedTranscript ProjectedOrigin
open Lvm.FS (Scheme FullBad not_fullBad_of_append)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap
open ProjectedTerminalReceipt ProjectedTerminalIssue ProjectedPending ProjectedLedger
open Quad.Pending Quad.Tasks.Pay Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
variable {S:Scheme} {P L:Log} {q:ByteArray}
theorem rise (R:Receipt S P) (d:Digest) (hs:LastLayout S)
    (hP:P <+: L) (hl:P.length < L.length)
    (hq:select q = .terminal) (hf:q∉L.map Prod.fst) (hn:L.length < logCap) :
    ∑ a:Digest,R.cost d (L ++ [(q,a)]) ≤
      R.cost d L * Q + R.cost d L * ProjectedRetro.Δ q * Q:=by
  by_cases hk:R.cost d L=0
  · have hz (a:Digest):R.cost d (L ++ [(q,a)])=0 :=
      le_antisymm (by simpa only [hk,zero_mul] using R.up d hs hP hl hq a) zero_le
    simp [hz]
  obtain ⟨hv,ha⟩:=R.live d hk
  refine ProjectedRetro.termRise hn _ _ hv (R.label.caps_at hs hP ha)
    (R.up d hs hP hl hq) ?_ (R.root_safe d hP hf)
  intro a he
  obtain ⟨hv',ha'⟩:=R.live d he
  exact ⟨hv'.1,hv'.2.1,hv'.2.2,R.label.caps_at hs
    (hP.trans (List.prefix_append _ _)) ha'⟩
def allowed (P:Log) (q:ByteArray):Prop :=
  32 < q.size ∧ ∃ t n,(t = .middleB3∨t = .middleCarry)∧terminal P q t n
theorem allowed.chain (h:allowed P q):select q = .chain:=by
  obtain ⟨_,_,_,_,hq,_⟩:=h
  exact hq
theorem allowed.noFront (h:allowed P q) (hb : ¬Bad P) (n:ℕ) :
    ¬gate P q n:=by
  obtain ⟨_,_,_,_,ht⟩:=h
  intro hg
  exact disjoint hb hg ht
theorem empty_payload (P:Log) (d:Digest) : ¬allowed P (rustKey d []):=by
  intro h
  have:=h.1
  simp at this
abbrev Plan (S:Scheme) := ∀ P:Log,ByteArray→Option (Receipt S P)
structure Cell (S:Scheme) where
  prior:Log
  advice:Option (Receipt S prior)
  answer:Digest
def Cell.value (c:Cell S) (L:Log) :=
  match c.advice with
  | none => 0
  | some R => R.cost c.answer L
def issue (f:Plan S) (P:Log) (q:ByteArray) (a:Digest):Cell S :=
  ⟨P,if allowed P q then f P q else none,a⟩
def newFee (P:Log) (q:ByteArray) :=
  if allowed P q then εIB + (mchgX (ambOfLog P)).toNNReal else 0
theorem birth (f:Plan S) (hs:LastLayout S) (hb : ¬Bad P) (q:ByteArray) :
    ∑ a:Digest,(issue f P q a).value (P ++ [(q,a)])≤newFee P q * Q:=by
  unfold newFee
  by_cases h:allowed P q
  · cases he:f P q with
    | none => simp [Cell.value,issue,h,he]
    | some R =>
      simp only [Cell.value,issue,ite_eq_left h,he]
      exact R.birth hs hb h.chain
  · simp [issue,Cell.value,h]
def history (f:Plan S):Log→List (Cell S)
  | [] => []
  | (q,d)::R => issue f R.reverse q d :: history f R
def pool (f:Plan S) (L:Log):=history f L.reverse
def total (L:Log) (ls:List (Cell S)):=(ls.map fun c => c.value L).sum
def bank (f:Plan S) (L:Log):=total L (pool f L)
theorem pool_append (f:Plan S) (L:Log) (q:ByteArray) (d:Digest) :
    pool f (L ++ [(q,d)])=issue f L q d :: pool f L:=by simp [pool,history]
theorem pool_old (f:Plan S) (L:Log) :
    ∀ c∈pool f L,c.prior <+: L∧c.prior.length < L.length:=by
  induction L using List.reverseRecOn with
  | nil => simp [pool,history]
  | append_singleton L e ih =>
    obtain ⟨q,d⟩:=e
    rw [pool_append,List.forall_mem_cons]
    refine ⟨⟨List.prefix_append _ _,by simp [issue]⟩,?_⟩
    intro c hc
    obtain ⟨ha,hl⟩:=ih _ hc
    exact ⟨ha.trans (List.prefix_append _ _),by simp; omega⟩
theorem cell_step (hs:LastLayout S) (c:Cell S)
    (hp:c.prior <+: L) (hl:c.prior.length < L.length)
    (hf:q∉L.map Prod.fst) (hn:L.length < logCap) :
    ∑ a:Digest,c.value (L ++ [(q,a)]) ≤
      c.value L * Q + c.value L * ProjectedRetro.Δ q * Q:=by
  unfold Cell.value
  cases he:c.advice with
  | none => simp
  | some R =>
    by_cases hq:select q = .terminal
    · exact rise R c.answer hs hp hl hq hf hn
    · exact (R.ordinary c.answer hs hp hl hq).trans le_self_add
theorem old (hs:LastLayout S) (cs:List (Cell S))
    (hp : ∀ c∈cs,c.prior <+: L∧c.prior.length < L.length)
    (hf:q∉L.map Prod.fst) (hn:L.length < logCap) :
    ∑ a:Digest,total (L ++ [(q,a)]) cs ≤
      total L cs * Q + total L cs * ProjectedRetro.Δ q * Q:=by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    rw [List.forall_mem_cons] at hp
    simp only [total,List.map_cons,List.sum_cons,sum_add_distrib]
    apply (add_le_add (cell_step hs c hp.1.1 hp.1.2 hf hn) (ih hp.2)).trans_eq
    unfold total
    rw [add_mul,add_mul,add_mul]
    ac_rfl
theorem bank_scalar {x y z:ℝ≥0} (h:x < 1) :
    y * Q + (x*Q + x*z*Q)≤(x + (y+z))*Q:=by
  have hx:x*z*Q≤z*Q:=by
    apply mul_le_mul_of_nonneg_right _ zero_le
    simpa using mul_le_mul_of_nonneg_right h.le (show 0≤z from zero_le)
  rw [add_mul,add_mul]
  exact (add_le_add_right (add_le_add_right hx _) _).trans_eq (add_left_comm _ _ _)
theorem drift (f:Plan S) (hs:LastLayout S) (hb : ¬Bad L) (hf:q∉L.map Prod.fst)
    (hn:L.length < logCap) (hv:bank f L < 1) :
    Drift (bank f) L q (newFee L q + ProjectedRetro.Δ q):=by
  have h:=add_le_add (birth f hs hb q) (old hs (pool f L) (pool_old f L) hf hn)
  simp only [Drift,bank,pool_append,total,List.map_cons,List.sum_cons,sum_add_distrib]
  exact h.trans (bank_scalar hv)
theorem inert_old (hs:LastLayout S) (cs:List (Cell S))
    (hp : ∀ c∈cs,c.prior <+: L∧c.prior.length < L.length)
    (hq:select q = .setup) (d:Digest) :
    total (L ++ [(q,d)]) cs≤total L cs:=by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    rw [List.forall_mem_cons] at hp
    simp only [total,List.map_cons,List.sum_cons]
    have hh:=ih hp.2
    unfold total at hh
    refine add_le_add ?_ hh
    unfold Cell.value
    cases hx:c.advice with
    | none => exact le_rfl
    | some R => exact R.inert c.answer hs hp.1.1 hp.1.2 hq d
theorem inert (f:Plan S) (hs:LastLayout S) (hq:select q = .setup) (d:Digest) :
    bank f (L ++ [(q,d)])≤bank f L:=by
  have hno : ¬allowed L q:=fun h => by have:=h.chain; rw [hq] at this; contradiction
  have he:=inert_old hs _ (pool_old f L) hq d
  have hi:(issue f L q d).value (L ++ [(q,d)])=0:=by
    simp only [issue,Cell.value,ite_eq_right hno]
  unfold total at he
  simp only [bank,pool_append,total,List.map_cons,List.sum_cons,hi,zero_add]
  exact he
theorem included (f:Plan S) (P T:Log) (q:ByteArray) (d:Digest) :
    issue f P q d∈pool f (P ++ (q,d)::T):=by
  induction T using List.reverseRecOn with
  | nil => rw [pool_append]; exact List.mem_cons_self ..
  | append_singleton T e ih =>
    obtain ⟨k,a⟩:=e
    rw [← List.cons_append,← List.append_assoc,pool_append]
    exact List.mem_cons_of_mem _ ih
theorem each {f:Plan S} {T:Log} {d:Digest} (ha:allowed P q)
    {R:Receipt S P} (he:f P q=some R)
    (h:bank f (P ++ (q,d)::T) < 1) :
    R.cost d (P ++ (q,d)::T) < 1:=by
  apply lt_of_le_of_lt _ h
  unfold bank total
  apply List.le_sum_of_mem
  refine List.mem_map.mpr ⟨_,included ..,?_⟩
  simp only [issue,Cell.value,ite_eq_left ha,he]
theorem witness {f:Plan S} {T:Log} {d:Digest} (ha:allowed P q)
    {R:Receipt S P} (he:f P q=some R)
    (h:bank f (P ++ (q,d)::T) < 1) (hv:valid (P ++ (q,d)::T)) :
    ∃ v,ProjectedSetup.agrees (earlierKeys P) (P ++ (q,d)::T) v ∧
      R.term d v (P ++ (q,d)::T) < 1:=by
  have he':=each ha he h
  rw [Receipt.cost,ite_eq_left hv] at he'
  exact exists_small he'
end
end Lvm6.ProjectedTerminalBank
end
