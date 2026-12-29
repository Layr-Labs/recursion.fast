import RecursionFast.Contract
import RecursionFast.Library.Security
import Mathlib.Algebra.BigOperators.Fin
import LvmVerifier

-- ProjectedOracle.lean
section
namespace ProjectedOracle
open RecursionFast
def guardQ:Nat→OProg Bool→OProg Bool
  | _,.ret b => .ret b
  | 0,.query _ _ => .ret false
  | n+1,.query q k =>
    if q.size≤queryCap then .query q (fun a => guardQ n (k a)) else .ret false
theorem query_limit (v:OProg Bool) (n:Nat) (H:ByteArray→Digest) :
    ((guardQ n v).queries H).length≤n ∧
      ∀ q∈((guardQ n v).queries H),q.size≤queryCap:=by
  induction n generalizing v with
  | zero => cases v <;> simp [guardQ,OProg.queries]
  | succ n ih =>
    cases v with
    | ret b => simp [guardQ,OProg.queries]
    | query q k =>
      by_cases h:q.size≤queryCap
      · obtain ⟨hc,hw⟩:=ih (k (H q))
        simpa [guardQ,h,OProg.queries,hc] using hw
      · simp [guardQ,h,OProg.queries]
theorem guarded_log (v:OProg Bool) (n:Nat) (L:Log)
    (h:(guardQ n v).runLog L=some true):v.runLog L=some true:=by
  induction n generalizing v with
  | zero =>
    cases v with
    | ret b => exact h
    | query q k => simp [guardQ,OProg.runLog] at h
  | succ n ih =>
    cases v with
    | ret b => exact h
    | query q k =>
      by_cases hq:q.size≤queryCap
      · cases he:L.find? (fun e => decide (e.1=q)) with
        | none => simp [guardQ,hq,OProg.runLog,he] at h
        | some entry =>
          simp [guardQ,hq,OProg.runLog,he] at h
          simpa [OProg.runLog,he] using ih _ h
      · simp [guardQ,hq,OProg.runLog] at h
theorem guarded_sequence (v:OProg Bool) (n:Nat) (tr:Trace)
    (hn:tr.length≤n) (hw : ∀ e∈tr,e.1.size≤queryCap) :
    ((guardQ n v).runSeq tr=some true)↔(v.runSeq tr=some true):=by
  induction tr generalizing v n with
  | nil =>
    cases v with
    | ret b => cases n <;> simp [guardQ,OProg.runSeq]
    | query q k =>
      by_cases hq:q.size≤queryCap <;> cases n <;> simp [guardQ,OProg.runSeq,hq]
  | cons entry tr ih =>
    obtain ⟨q',d⟩:=entry
    cases n with
    | zero => simp at hn
    | succ n =>
      simp at hn
      rw [List.forall_mem_cons] at hw
      cases v with
      | ret b => simp [guardQ,OProg.runSeq]
      | query q k =>
        by_cases e:q'=q
        · subst q'
          simpa [guardQ,OProg.runSeq,hw.1] using ih (k d) n hn hw.2
        · by_cases hq:q.size≤queryCap <;> simp [guardQ,hq,OProg.runSeq,e]
def guarded (S:Submission):Submission :=
  { S with V:=fun vk c π => guardQ S.qV (S.V vk c π) }
theorem queries_bounded (S:Submission) (vk:Digest) :
    ∀ H c π,(((guarded S).V vk c π).queries H).length≤S.qV :=
  fun H c π => (query_limit (S.V vk c π) S.qV H).1
theorem same_signed_acceptance (S:Submission) (vk c:Digest) (p:Signed) :
    (guarded S).acc vk c p=S.acc vk c p:=by
  by_cases hn:p.tr.length≤S.qV
  · by_cases hw : ∀ e∈p.tr,e.1.size≤queryCap
    · simp [Submission.acc,guarded,hn,guarded_sequence _ _ _ hn hw]
    · unfold Submission.acc
      rw [decide_eq_false hw]
      simp
  · simp [Submission.acc,guarded,hn]
end ProjectedOracle
end

-- ProjectedLate.lean
section
namespace ProjectedLate
def extend (alphabet:List Nat) (tails:List (List Nat)) :=
  alphabet.flatMap fun a => tails.map (List.cons a)
def draws (alphabet:List Nat):Nat→List (List Nat)
  | 0 => [[]]
  | n+1 => extend alphabet (draws alphabet n)
theorem extend_count (a:List Nat) (t:List (List Nat)) :
    (extend a t).length=a.length * t.length:=by
  induction a with
  | nil => simp [extend]
  | cons x xs ih =>
    unfold extend at *
    simp [ih,Nat.succ_mul,Nat.add_comm]
theorem draw_count (a:List Nat) (n:Nat) :
    (draws a n).length=a.length ^ n:=by
  induction n with
  | zero => simp [draws]
  | succ n ih => rw [draws,extend_count,ih,Nat.pow_succ,Nat.mul_comm]
end ProjectedLate
end

-- QuadQuery.lean
section
section SourceQuadSampling
namespace Quad.Sampling
set_option maxRecDepth 4096
def hit (n:Nat) (p:Nat→Bool):Nat→Nat→Bool
  | 0,_ => true
  | t+1,x => p (x % n) && hit n p t (x / n)
def count (m:Nat) (p:Nat→Bool):Nat:=((List.range m).filter p).length
theorem countBlock (n:Nat) (hn:0 < n) (p r:Nat→Bool) (m:Nat) :
    count (n*m) (fun x => p (x%n) && r (x/n))=count n p * count m r:=by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    have he:((List.range n).map (fun x => n*m+x)).filter
        (fun y => p (y%n) && r (y/n)) =
        ((List.range n).filter (fun x => p x && r m)).map (fun x => n*m+x):=by
      rw [List.filter_map]
      apply congrArg (List.map _)
      apply List.filter_congr
      intro x hx
      have h:=List.mem_range.mp hx
      simp [Nat.mul_add_div hn,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    unfold count at *
    rw [Nat.mul_succ,List.range_add,List.filter_append,List.length_append,he,
      List.length_map,ih,List.range_succ,List.filter_append,List.length_append]
    cases hr:r m <;> simp [hr,Nat.mul_add]
theorem countDigits (n:Nat) (hn:0 < n) (p:Nat→Bool) (t m:Nat) :
    count (n^t*m) (hit n p t)=count n p ^ t * m:=by
  induction t with
  | zero => simp [hit,count]
  | succ t ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    change count (n*(n^t*m)) (fun x => p (x%n) && hit n p t (x/n))=_
    rw [countBlock n hn,ih,Nat.pow_succ',Nat.mul_assoc]
def choices (n:Nat) (p:Nat→Bool):List Nat→Nat
  | [] => 1
  | r :: rs => count (2^256) (hit n p r) * choices n p rs
def maxChoices (n u:Nat):List Nat→Nat
  | [] => 1
  | r :: rs => (u^r * (2^256/n^r)) * maxChoices n u rs
theorem bound (n u:Nat) (hn:0 < n) (p:Nat→Bool) (hp:count n p≤u)
    (rs:List Nat) (hr : ∀ r∈rs,n^r∣2^256) :
    choices n p rs≤maxChoices n u rs:=by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have he:count (2^256) (hit n p r)=(count n p)^r * (2^256/n^r):=by
      have hm:=countDigits n hn p r (2^256/n^r)
      rw [Nat.mul_div_cancel' (hr r (by simp))] at hm
      exact hm
    rw [choices,maxChoices,he]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp r))
      (ih (fun t ht => hr t (by simp [ht])))
theorem nonceCount (T:Nat) (ht:T≤2^64) :
    count (2^256) (fun x => decide (x % 2^64 < T))=T * 2^192:=by
  let p:=fun x:Nat => decide (x < T)
  have hc:count (2^64) p=T:=by
    unfold count
    rw [show (2:Nat)^64=T + (2^64-T) by omega,List.range_add,
      List.filter_append,List.filter_map]
    have h₁:(List.range T).filter p=List.range T:=by
      exact List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
    have h₂:(List.range (2^64-T)).filter (p ∘ fun x => T+x)=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro i _
      simp [p]
    rw [h₁,h₂]
    simp
  have h:=countBlock (2^64) (by decide) p (fun _ => true) (2^192)
  rw [hc] at h
  have hc':count (2^192) (fun _ => true)=2^192:=by simp [count]
  rw [hc',← pow_add,show 64+192=256 by decide] at h
  simpa only [p,Bool.and_true] using h
def cost (n T:Nat) (rs:List Nat) (p:Nat→Bool) (previous:Nat):Nat :=
  count (2^256) (fun x => decide (x % 2^64 < T)) * choices n p rs +
    previous * (2^256)^rs.length
def allowed (rs:List Nat):Nat:=1856 * (2^256)^(rs.length + 1)
theorem charge (n u T:Nat) (rs:List Nat) (p:Nat→Bool) (previous:Nat)
    (hn:0 < n) (ht:T≤2^64) (hr : ∀ r∈rs,n^r∣2^256)
    (hp:count n p≤u) (hprev:previous≤RecursionFast.logCap)
    (check:(T * 2^192 * maxChoices n u rs +
        2^120 * (2^256)^rs.length) * (2048 * 2^128)≤allowed rs) :
    cost n T rs p previous * (2048 * 2^128)≤allowed rs:=by
  unfold cost
  rw [nonceCount T ht]
  exact le_trans (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.mul_le_mul_left _ (bound n u hn p hp rs hr))
      (Nat.mul_le_mul_right _ hprev))) check
def outer:List Nat:=[5,5,5,5,5,2]
def middle:List Nat:=[5,5,5]
def last:List Nat:=[5,5,1]
theorem v15 (p:Nat→Bool) (previous:Nat) (h:previous≤RecursionFast.logCap) :
    (count (2^21) p≤138312 →
      cost (2^21) 3701343870624 outer p previous * (2048 * 2^128)≤allowed outer) ∧
    (count (2^21) p≤14332 →
      cost (2^21) 14703299034024 middle p previous * (2048 * 2^128)≤allowed middle) ∧
    (count (2^20) p≤1177 →
      cost (2^20) 13665518140482 last p previous * (2048 * 2^128)≤allowed last):=by
  refine ⟨fun hp => charge _ _ _ _ _ _ (by decide) (by decide) ?_ hp h ?_,
    fun hp => charge _ _ _ _ _ _ (by decide) (by decide) ?_ hp h ?_,
    fun hp => charge _ _ _ _ _ _ (by decide) (by decide) ?_ hp h ?_⟩
  all_goals first
    | (intro r hr; simp only [outer,middle,last,List.mem_cons,List.not_mem_nil,
        or_false] at hr; repeat' first | (rcases hr with rfl | hr) | decide +kernel)
    | decide +kernel
end Quad.Sampling
end SourceQuadSampling
section SourceQuadTrials
namespace Quad.Sampling
open ProjectedLate
def passes (p:Nat→Bool) (r:List Nat→Bool):List Nat→Bool
  | [] => false
  | x::xs => p x && r xs
theorem passesCount (p:Nat→Bool) (r:List Nat→Bool)
    (a:List Nat) (t:List (List Nat)) :
    ((extend a t).filter (passes p r)).length =
    (a.filter p).length * (t.filter r).length:=by
  induction a with
  | nil => simp [extend]
  | cons x xs ih =>
    have he:((t.map (List.cons x)).filter (passes p r)).length =
        if p x then (t.filter r).length else 0:=by
      rw [List.filter_map,List.length_map]
      cases hx:p x <;> simp [Function.comp_def,passes,hx]
    unfold extend at *
    rw [List.flatMap_cons,List.filter_append,List.length_append,he,ih]
    cases hx:p x <;> simp [hx,Nat.succ_mul,Nat.add_comm]
def hits (n:Nat) (p:Nat→Bool):List Nat→List Nat→Bool
  | [] => fun _ => true
  | t :: ts => passes (hit n p t) (hits n p ts)
def tuples (m:Nat):=draws (List.range (2^256)) m
theorem hitsCount (n:Nat) (p:Nat→Bool) (rs:List Nat) :
    ((tuples rs.length).filter (hits n p rs)).length=choices n p rs:=by
  induction rs with
  | nil => simp [tuples,draws,hits,choices]
  | cons t ts ih =>
    change ((extend (List.range (2^256)) (tuples ts.length)).filter
      (passes (hit n p t) (hits n p ts))).length=_
    rw [passesCount,ih]
    rfl
theorem orCount {α:Type} (p r:α→Bool) (a:List α) :
    (a.filter (fun x => p x || r x)).length ≤
      (a.filter p).length + (a.filter r).length:=by
  induction a with
  | nil => simp
  | cons x xs ih =>
    cases h:p x <;> cases k:r x <;> simp [h,k] <;> omega
def event (n T:Nat) (rs:List Nat) (p seen:Nat→Bool) (xs:List Nat):Bool :=
  passes (fun x => decide (x % 2^64 < T)) (hits n p rs) xs ||
    passes seen (fun _ => true) xs
theorem eventCount (n T:Nat) (rs:List Nat) (p seen:Nat→Bool) :
    ((tuples (rs.length+1)).filter (event n T rs p seen)).length ≤
      cost n T rs p (count (2^256) seen):=by
  let a:=List.range (2^256)
  let t:=tuples rs.length
  have ht:(t.filter (fun _ => true)).length=(2^256)^rs.length:=by
    simp [t,tuples,draw_count]
  refine (orCount (passes (fun x => decide (x % 2^64 < T)) (hits n p rs))
    (passes seen (fun _ => true)) (extend a t)).trans ?_
  rw [passesCount,passesCount,ht,hitsCount]
  exact le_rfl
def atMost (n T:Nat) (rs:List Nat) (p seen:Nat→Bool):Prop :=
  ((tuples (rs.length+1)).filter (event n T rs p seen)).length *
    (2048 * 2^128)≤1856 * (tuples (rs.length+1)).length
theorem trial (n T:Nat) (rs:List Nat) (p seen:Nat→Bool)
    (h:cost n T rs p (count (2^256) seen) * (2048 * 2^128)≤allowed rs) :
    atMost n T rs p seen:=by
  unfold atMost
  have ht:(tuples (rs.length+1)).length=(2^256)^(rs.length+1):=by
    simp [tuples,draw_count]
  rw [ht]
  exact le_trans (Nat.mul_le_mul_right _ (eventCount n T rs p seen)) h
theorem trialV15 (p seen:Nat→Bool) (h:count (2^256) seen≤RecursionFast.logCap) :
    (count (2^21) p≤138312→atMost (2^21) 3701343870624 outer p seen) ∧
    (count (2^21) p≤14332→atMost (2^21) 14703299034024 middle p seen) ∧
    (count (2^20) p≤1177→atMost (2^20) 13665518140482 last p seen):=by
  obtain ⟨h₀,h₁,h₂⟩:=v15 p _ h
  exact ⟨fun hp => trial _ _ _ _ _ (h₀ hp),fun hp => trial _ _ _ _ _ (h₁ hp),
    fun hp => trial _ _ _ _ _ (h₂ hp)⟩
end Quad.Sampling
end SourceQuadTrials
section SourceQuadPending
namespace Quad.Pending
open RecursionFast
open scoped NNReal
noncomputable section
abbrev Q:ℝ≥0:=2^256
theorem qpos:(0:ℝ≥0) < Q:=by unfold Q; positivity
structure Test where
  key:ByteArray
  pass:Digest→Bool
def bit (p:Bool):ℝ≥0:=if p then 1 else 0
def fraction (e:Test):ℝ≥0:=(∑ a:Digest,bit (e.pass a)) / Q
def lookup (L:Log) (k:ByteArray) :=
  L.find? fun z => decide (z.1=k)
def value (L:Log) (e:Test):ℝ≥0 :=
  match lookup L e.key with
  | none => fraction e
  | some (_,a) => bit (e.pass a)
theorem irrelevant (L:Log) (q:ByteArray) (a:Digest) (e:Test)
    (h:q≠e.key):value (L ++ [(q,a)]) e=value L e:=by
  simp [value,lookup,List.find?_append,h]
theorem const_sum (b:ℝ≥0):(∑ _:Digest,b)=b * Q:=by
  rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,mul_comm]
theorem update (L:Log) (q:ByteArray) (e:Test) :
    (∑ a:Digest,value (L ++ [(q,a)]) e)=value L e * Q:=by
  by_cases h:q=e.key
  · subst q
    cases he:L.find? (fun z => decide (z.1=e.key)) with
    | none =>
      have heq : ∀ a:Digest,lookup (L ++ [(e.key,a)]) e.key=some (e.key,a):=by
        intro a
        simp [lookup,List.find?_append,he]
      have hem:lookup L e.key=none:=he
      simp only [value,heq,hem,fraction]
      rw [div_mul_cancel₀ _ qpos.ne']
    | some b =>
      obtain ⟨k,d⟩:=b
      simp only [value,lookup,List.find?_append,he,Option.or]
      exact const_sum _
  · simp only [fun a => irrelevant L q a e h]
    exact const_sum _
def joint (L:Log):List Test→ℝ≥0
  | [] => 1
  | e :: es => value L e * joint L es
theorem unchanged (L:Log) (q:ByteArray) (a:Digest) (es:List Test)
    (h:q∉es.map Test.key):joint (L ++ [(q,a)]) es=joint L es:=by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [joint,irrelevant _ _ _ e h.1,ih h.2,joint]
theorem joint_sum (L:Log) (q:ByteArray) (es:List Test)
    (h:(es.map Test.key).Nodup) :
    (∑ a:Digest,joint (L ++ [(q,a)]) es)=joint L es * Q:=by
  induction es with
  | nil => exact const_sum _
  | cons e es ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    by_cases he:q=e.key
    · subst q
      simp only [joint,fun a => unchanged L e.key a es h.1]
      rw [← Finset.sum_mul,update,mul_right_comm]
    · simp only [joint,fun a => irrelevant L q a e he]
      rw [← Finset.mul_sum,ih h.2,mul_assoc]
structure Ticket where
  active:Bool
  tests:List Test
  distinct:(tests.map Test.key).Nodup
def risk (L:Log) (t:Ticket):ℝ≥0:=bit t.active * joint L t.tests
theorem fair (L:Log) (q:ByteArray) (t:Ticket) :
    (∑ a:Digest,risk (L ++ [(q,a)]) t)=risk L t * Q:=by
  unfold risk
  rw [← Finset.mul_sum,joint_sum L q t.tests t.distinct,mul_assoc]
def realized (L:Log) (t:Ticket):Prop :=
  t.active=true ∧ ∀ e∈t.tests,∃ a,lookup L e.key=some (e.key,a)∧e.pass a=true
theorem realized_one (L:Log) (t:Ticket) (h:realized L t):risk L t=1:=by
  obtain ⟨ha,hb⟩:=h
  suffices ∀ es:List Test,(∀ e∈es,value L e=1)→joint L es=1 by
    rw [risk,ha,this t.tests]
    · simp [bit]
    intro e he
    obtain ⟨a,ha,hp⟩:=hb e he
    simp [value,ha,hp,bit]
  intro es
  induction es with
  | nil => simp [joint]
  | cons e tail ih =>
    intro hall
    rw [joint,hall e (by simp),one_mul]
    exact ih (fun d hd => hall d (by simp [hd]))
abbrev Issue:=Log→ByteArray→Digest→Ticket
def tickets (issue:Issue) (prefixL:Log):Log→List Ticket
  | [] => []
  | (q,a) :: tail => issue prefixL q a :: tickets issue (prefixL ++ [(q,a)]) tail
theorem tickets_append (f:Issue) (P L:Log) (q:ByteArray) (a:Digest) :
    tickets f P (L ++ [(q,a)])=tickets f P L ++ [f (P ++ L) q a]:=by
  induction L generalizing P with
  | nil => simp [tickets]
  | cons z zs ih =>
    obtain ⟨k,b⟩:=z
    simp [tickets,ih,List.append_assoc]
def total (L:Log):List Ticket→ℝ≥0
  | [] => 0
  | t :: ts => risk L t + total L ts
theorem old_sum (L:Log) (q:ByteArray) (ts:List Ticket) :
    (∑ a:Digest,total (L ++ [(q,a)]) ts)=total L ts * Q:=by
  induction ts with
  | nil => exact const_sum _
  | cons t ts ih =>
    simp only [total]
    rw [Finset.sum_add_distrib,fair,ih,add_mul]
theorem total_append (L:Log) (ts:List Ticket) (t:Ticket) :
    total L (ts ++ [t])=total L ts + risk L t:=by
  induction ts <;> simp_all [total,add_assoc]
def potential (f:Issue) (L:Log):ℝ≥0:=total L (tickets f [] L)
theorem potential_step (f:Issue) (L:Log) (q:ByteArray) (ε:ℝ≥0)
    (h:(∑ a:Digest,risk (L ++ [(q,a)]) (f L q a))≤ε * Q) :
    (∑ a:Digest,potential f (L ++ [(q,a)]))≤(potential f L + ε) * Q:=by
  simp only [potential,tickets_append,List.nil_append,total_append]
  rw [Finset.sum_add_distrib,old_sum,add_mul]
  exact add_le_add_right h _
theorem no_realized (f:Issue) (L:Log) (h:potential f L < 1)
    (t:Ticket) (ht:t∈tickets f [] L) : ¬ realized L t:=by
  intro hr
  have ht' : ∀ ts,t∈ts→ risk L t≤total L ts:=by
    intro ts
    induction ts with
    | nil => simp
    | cons e es ih =>
      intro hmem
      rw [total]
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact le_self_add
      · exact (ih hm).trans le_add_self
  exact h.not_ge ((realized_one L t hr) ▸ ht' _ ht:1≤total L (tickets f [] L))
end
end Quad.Pending
end SourceQuadPending
section SourceQuadAdaptive
namespace Quad.Pending
open RecursionFast Sampling
open scoped NNReal
noncomputable section
def word:Digest ≃ Fin (2^256) :=
  digestEquiv.trans (finFunctionFinEquiv.trans (finCongr (by decide:256^32=2^256)))
theorem bytes (a:Digest) :
    (word a).val = ∑ i:Fin 32,(digestEquiv a i).val * 256 ^ i.val:=by
  rfl
theorem exact_count (p:Nat→Bool) :
    (∑ d:Digest,bit (p (word d).val))=(count (2^256) p:ℝ≥0):=by
  have h:(∑ d:Digest,bit (p (word d).val)) =
      ∑ i:Fin (2^256),bit (p i.val):=word.sum_comp (fun i => bit (p i.val))
  rw [h,Fin.sum_univ_eq_sum_range (fun x => bit (p x))]
  unfold count bit
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter p),List.toFinset_filter,
    List.toFinset_range,Finset.sum_boole]
structure Addresses where
  key:Digest→Nat→ByteArray
  read:ByteArray→Option Digest
  seed : ∀ a i,i < 6→ read (key a i)=some a
  unique : ∀ a i j,i < 6→j < 6→key a i=key a j→i=j
def seen (b:Addresses) (L:Log):Finset Digest :=
  (L.filterMap fun v => b.read v.1).toFinset
theorem seen_le (b:Addresses) (L:Log):(seen b L).card≤L.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
def checks (b:Addresses) (a:Digest) (n:Nat) (p:Nat→Bool) :
    Nat→List Nat→List Test
  | _,[] => []
  | i,t :: ts => ⟨b.key a i,fun d => hit n p t (word d).val⟩ :: checks b a n p (i+1) ts
theorem unique_checks (b:Addresses) (a:Digest) (n:Nat) (p:Nat→Bool)
    (i:Nat) (rs:List Nat) (hs:i + rs.length≤6):((checks b a n p i rs).map Test.key).Nodup ∧
    ∀ j,j < i→b.key a j∉(checks b a n p i rs).map Test.key:=by
  induction rs generalizing i with
  | nil => simp [checks]
  | cons t ts ih =>
    simp only [List.length_cons] at hs
    obtain ⟨hd,hh⟩:=ih (i+1) (by omega)
    simp only [checks,List.map_cons,List.nodup_cons,List.mem_cons,not_or]
    refine ⟨⟨hh i (by omega),hd⟩,?_⟩
    intro j hj
    exact ⟨fun he => (Nat.ne_of_lt hj) (b.unique a j i (by omega) (by omega) he),hh j (by omega)⟩
theorem unseen (b:Addresses) (L:Log) (q:ByteArray) (hq:b.read q=none)
    (a:Digest) (ha:a∉seen b L) (i:Nat) (hi:i < 6) :
    lookup (L ++ [(q,a)]) (b.key a i)=none:=by
  apply List.find?_eq_none.mpr
  intro z hz he
  have heq:=of_decide_eq_true he
  have hs:b.read z.1=some a:=heq.symm ▸ b.seed a i hi
  rcases List.mem_append.mp hz with hm | hm
  · exact ha (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z,hm,hs⟩))
  · obtain rfl:=List.mem_singleton.mp hm
    change b.read q=some a at hs
    simp [hq] at hs
theorem checks_mass (b:Addresses) (L:Log) (q:ByteArray) (hq:b.read q=none)
    (a:Digest) (ha:a∉seen b L) (n:Nat) (p:Nat→Bool) (i:Nat) (rs:List Nat) (hs:i + rs.length≤6) :
    joint (L ++ [(q,a)]) (checks b a n p i rs) =
    (choices n p rs:ℝ≥0) / Q^rs.length:=by
  induction rs generalizing i with
  | nil => simp [joint,checks,choices]
  | cons t ts ih =>
    simp only [List.length_cons] at hs
    rw [checks,joint,ih (i+1) (by omega),choices,List.length_cons,Nat.cast_mul,pow_succ' Q ts.length]
    simp only [value,unseen b L q hq a ha i (by omega),fraction]
    rw [exact_count (hit n p t),div_mul_div_comm]
def launch (b:Addresses) (L:Log) (a:Digest) (n T:Nat)
    (p:Nat→Bool) (rs:List Nat) (hs:rs.length≤6):Ticket :=
  if a∈seen b L then ⟨true,[],List.nodup_nil⟩ else
  ⟨decide ((word a).val % 2^64 < T),checks b a n p 0 rs,(unique_checks b a n p 0 rs (by omega)).1⟩
theorem launch_cost (b:Addresses) (L:Log) (q:ByteArray) (hq:b.read q=none)
    (n T:Nat) (p:Nat→Bool) (rs:List Nat) (hr:rs.length≤6) :
    (∑ a:Digest,risk (L ++ [(q,a)]) (launch b L a n T p rs hr)) ≤
    (cost n T rs p (seen b L).card:ℝ≥0) / Q^rs.length:=by
  let valid:=fun x:Nat => decide (x % 2^64 < T)
  calc
    _ ≤ ∑ a:Digest,(bit (valid (word a).val) * ((choices n p rs:ℝ≥0) / Q^rs.length)
        + if a∈seen b L then 1 else 0):=by
      apply Finset.sum_le_sum
      intro a _
      by_cases hs:a∈seen b L
      · simp [launch,hs,risk,bit,joint]
      · simp [launch,hs,risk,checks_mass b L q hq a hs n p 0 rs (by omega),valid]
    _=_:=by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,exact_count valid,Finset.sum_boole]
      have h:Finset.univ.filter (fun a:Digest => a∈seen b L)=seen b L:=by ext; simp
      rw [h]
      unfold cost
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        add_div,mul_div_cancel_right₀ _ (pow_ne_zero rs.length qpos.ne'),mul_div_assoc]
end
end Quad.Pending
end SourceQuadAdaptive
section SourceQuadCertificate
namespace Quad
open RecursionFast Lvm.T
open RecursionFast.WitnessSending (encodeF decode)
open scoped NNReal
structure Core where
  verify:SProg
  extract:Digest→Proof→Log→Option Wit
  machine:XProg
def compact (c:Core):SProg :=
  fun vk x π => ProjectedOracle.guardQ qVlvm (c.verify vk x π)
def extract (c:Core) (x:Digest) (π:Proof) (L:Log):Option Wit :=
  if isS π then c.extract x π L else decode π
def candidate (c:Core):Submission where
  V:=Vwith (compact c)
  P:=fun _ _ w => .ret (encodeF w)
  E:=extract c
  ext:=c.machine
  ε:=((1 / 2 ^ 128:ℚ≥0):ℝ≥0)
  δ:=((0:ℚ≥0):ℝ≥0)
  qV:=qVlvm
  fuel:=extractorBudget
noncomputable def target:Declared where
  ε:=((1:ℝ≥0) / 340282366920938463463374607431768211456)
  δ:=((0:ℝ≥0) / 1)
  qV:=16384
  fuel t:=281474976710656 + 65536 * t
theorem knowledgeRate (c:Core):(candidate c).ε=errorCap:=by
  simp only [candidate,errorCap]
  push_cast
  rw [one_div,inv_pow]
theorem noCompletenessLoss (c:Core):(candidate c).δ=0:=by
  simp [candidate]
theorem completeForAllKeys (c:Core) (vk:Digest) :
    CompleteWithError (Rel ((candidate c).acc vk)) ((candidate c).P vk)
      ((candidate c).V vk) 0 :=
  complete (compact c) (candidate c) rfl rfl rfl vk
theorem queryBound (c:Core) (vk:Digest) (H:ByteArray→Digest)
    (x:Digest) (π:Proof) :
    (((candidate c).V vk x π).queries H).length≤qVlvm :=
  V_queries_le (compact c) H
    (fun vk' x' π' _ => (ProjectedOracle.query_limit (c.verify vk' x' π') qVlvm H).1)
    vk x π
theorem extractWitness (c:Core) (vk x:Digest) (π:Proof) (L:Log)
    (hw:isS π=false) (ha:((candidate c).V vk x π).runLog L=some true) :
    ∃ w,extract c x π L=some w∧Rel ((candidate c).acc vk) x w:=by
  rw [acc_eq (compact c) (candidate c) rfl rfl]
  simp only [extract,hw,Bool.false_eq_true,ite_false]
  exact V_W_runLog (compact c) vk x π hw ha
structure CompactBound (c:Core) (vk:Digest) where
  μ:Log→ℝ≥0
  empty:μ []=0
  fresh : ∀ L q,L.length < logCap→μ L < 1→q∉L.map Prod.fst →
    ∑ a:Digest,μ (L ++ [(q,a)])≤(μ L + errorCap) * 2^256
  recover : ∀ L x π,L.length≤logCap→μ L < 1→isS π=true →
    (c.verify vk x π).runLog L=some true →
    ∃ w,c.extract x π L=some w∧Rel ((candidate c).acc vk) x w
def fullBound (c:Core) (vk:Digest) (h:CompactBound c vk) :
    KState (Rel ((candidate c).acc vk)) ((candidate c).V vk) (extract c) errorCap where
  μ:=h.μ
  empty:=h.empty
  step:=h.fresh
  final:=by
    intro L x π hL hμ ha
    cases hs:isS π with
    | false => exact extractWitness c vk x π L hs ha
    | true =>
      change (Vwith (compact c) vk x π).runLog L=some true at ha
      rw [V_S _ _ _ _ hs] at ha
      simp only [extract,hs,ite_true]
      exact h.recover L x π hL hμ hs
        (ProjectedOracle.guarded_log (c.verify vk x π) qVlvm L ha)
theorem certificateOf (c:Core) (hs : ∀ vk,CompactBound c vk)
    (he:Computes c.machine (extract c) extractorBudget)
    (hp:c.machine.body.size≤progCap) :
    CertificateR target (candidate c):=by
  refine ⟨⟨?_,?_,he,?_⟩,?_⟩
  · intro vk
    rw [knowledgeRate]
    exact (fullBound c vk (hs vk)).ks (queryBound c vk)
  · intro vk
    rw [noCompletenessLoss]
    exact completeForAllKeys c vk
  · rw [knowledgeRate,noCompletenessLoss]
    exact ⟨le_rfl,bot_le,by change qVlvm≤2 ^ 16; decide,fun _ => le_rfl,hp⟩
  · rw [knowledgeRate,noCompletenessLoss]
    refine ⟨?_,bot_le,le_rfl,fun _ => ⟨le_rfl,le_rfl⟩⟩
    simp only [errorCap,target]
    rw [one_div,inv_pow]
    norm_num
end Quad
end SourceQuadCertificate
section SourceQuadLateBound
namespace Quad.Pending
open RecursionFast Sampling
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
def allowance:ℝ≥0:=1856 / (2048 * 2^128)
theorem allowance_le:allowance≤errorCap:=by
  unfold allowance errorCap
  rw [inv_pow,← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by norm_num)
theorem adaptive_charge (b:Addresses) (L:Log) (q:ByteArray) (hq:b.read q=none)
    (n T:Nat) (p:Nat→Bool) (rs:List Nat) (hr:rs.length≤6)
    (h:cost n T rs p (seen b L).card * (2048 * 2^128)≤allowed rs) :
    (∑ a:Digest,risk (L ++ [(q,a)]) (launch b L a n T p rs hr))≤allowance * Q:=by
  refine (launch_cost b L q hq n T p rs hr).trans ?_
  unfold allowance
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (pow_pos qpos _) (by positivity)).mpr
  have hc:((cost n T rs p (seen b L).card * (2048 * 2^128):Nat):ℝ≥0) ≤
      (allowed rs:ℝ≥0):=Nat.cast_le.mpr h
  unfold allowed at hc
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  rw [pow_succ' Q rs.length,← mul_assoc (1856:ℝ≥0)] at hc
  exact hc
inductive Choice where
  | skip
  | stage0 (p:Nat→Bool) (hp:count (2^21) p≤138312)
  | stage1 (p:Nat→Bool) (hp:count (2^21) p≤14332)
  | stage2 (p:Nat→Bool) (hp:count (2^20) p≤1177)
def inactive:Ticket:=⟨false,[],List.nodup_nil⟩
def assign (b:Addresses) (L:Log) (a:Digest):Choice→Ticket
  | .skip => inactive
  | .stage0 p _ => launch b L a (2^21) 3701343870624 p outer (by decide)
  | .stage1 p _ => launch b L a (2^21) 14703299034024 p middle (by decide)
  | .stage2 p _ => launch b L a (2^20) 13665518140482 p last (by decide)
abbrev Select:=Log→ByteArray→Choice
def schedule (b:Addresses) (s:Select):Issue :=
  fun L q a => if b.read q=none then assign b L a (s L q) else inactive
theorem adaptive_step (b:Addresses) (s:Select) (L:Log) (q:ByteArray)
    (hL:L.length < logCap) :
    (∑ a:Digest,potential (schedule b s) (L ++ [(q,a)])) ≤
      (potential (schedule b s) L + allowance) * 2^256:=by
  apply potential_step
  by_cases hq:b.read q=none
  · have h:(seen b L).card≤logCap:=(seen_le b L).trans hL.le
    simp only [schedule,hq,↓reduceIte]
    cases s L q with
    | skip => simp [assign,risk,inactive,bit]
    | stage0 p hp => exact adaptive_charge b L q hq _ _ p outer (by decide) ((v15 p _ h).1 hp)
    | stage1 p hp => exact adaptive_charge b L q hq _ _ p middle (by decide) ((v15 p _ h).2.1 hp)
    | stage2 p hp => exact adaptive_charge b L q hq _ _ p last (by decide) ((v15 p _ h).2.2 hp)
  · simp [schedule,hq,risk,inactive,bit]
def reserve (b:Addresses) (s:Select) (L:Log) (q:ByteArray):ℝ≥0 :=
  if b.read q=none then
    match s L q with
    | .skip => 0
    | _ => allowance
  else 0
theorem step_reserved (b:Addresses) (s:Select) (L:Log) (q:ByteArray)
    (hL:L.length < logCap) :
    (∑ a:Digest,potential (schedule b s) (L ++ [(q,a)])) ≤
      (potential (schedule b s) L + reserve b s L q) * 2^256:=by
  by_cases he:reserve b s L q=allowance
  · rw [he]
    exact adaptive_step b s L q hL
  apply potential_step
  have hn : ∀ a,schedule b s L q a=inactive:=by
    intro a
    by_cases hq:b.read q=none
    · cases hc:s L q <;> simp_all [schedule,assign,reserve]
    · simp [schedule,hq]
  simp [hn,risk,inactive,bit]
structure Remaining (c:Core) (vk:Digest) (b:Addresses) (s:Select) where
  rest:Log→ℝ≥0
  empty:rest []=0
  fresh : ∀ L q,L.length < logCap→ rest L < 1→q∉L.map Prod.fst →
    (∑ a:Digest,rest (L ++ [(q,a)])) + reserve b s L q * Q ≤
      (rest L + errorCap) * Q
  recover : ∀ L x π,L.length≤logCap→ rest L < 1 →
    (∀ t∈tickets (schedule b s) [] L,¬ realized L t)→Lvm.T.isS π=true →
    (c.verify vk x π).runLog L=some true →
    ∃ w,c.extract x π L=some w∧Rel ((candidate c).acc vk) x w
def withLate {c:Core} {vk:Digest} {b:Addresses} {s:Select}
    (h:Remaining c vk b s):CompactBound c vk where
  μ:=fun L => h.rest L + potential (schedule b s) L
  empty:=by rw [h.empty]; simp [potential,tickets,total]
  fresh:=by
    intro L q hL hμ hq
    have h₁:=h.fresh L q hL (lt_of_le_of_lt le_self_add hμ) hq
    have h₂:=step_reserved b s L q hL
    rw [Finset.sum_add_distrib]
    apply (add_le_add_right h₂ _).trans
    rw [add_mul,add_comm (_ * _) (reserve _ _ _ _ * _),← add_assoc]
    apply (add_le_add_left h₁ _).trans
    rw [← add_mul,add_right_comm]
  recover:=by
    intro L x π hL hμ
    exact h.recover L x π hL (lt_of_le_of_lt le_self_add hμ)
      (no_realized _ L (lt_of_le_of_lt le_add_self hμ))
end
end Quad.Pending
end SourceQuadLateBound
section SourceQuadQuery
namespace Quad.Query
open RecursionFast Pending
open scoped NNReal
def request (a:Digest) (tailBytes:List UInt8):ByteArray :=
  ⟨(a.toList ++ tailBytes).toArray⟩
def expand (a:Digest) (i:Nat):ByteArray :=
  request a [i.toUInt8,0,0,0,0,0,0,128,65]
def nonce (a:Digest) (b c d e:UInt8):ByteArray :=
  request a [b,c,d,e,0,0,0,0,65]
def parse (q:ByteArray):Option Digest :=
  let xs:=q.data.toList
  if (xs.drop 32).drop 7=[128,65] then
    if h:(xs.take 32).length=32 then some ⟨(xs.take 32).toArray,by simpa using h⟩
    else none
  else none
theorem take_seed (a:Digest) (tailBytes:List UInt8) :
    (request a tailBytes).data.toList.take 32=a.toList:=by
  have h:=List.take_left (l₁:=a.toList) (l₂:=tailBytes)
  simp [request]
theorem drop_seed (a:Digest) (tailBytes:List UInt8) :
    (request a tailBytes).data.toList.drop 32=tailBytes:=by
  have h:=List.drop_left (l₁:=a.toList) (l₂:=tailBytes)
  simp [request]
theorem parse_expand (a:Digest) (i:Nat):parse (expand a i)=some a:=by
  simp [parse,expand,drop_seed,take_seed,Vector.toArray_toList]
theorem parse_nonce (a:Digest) (b c d e:UInt8):parse (nonce a b c d e)=none:=by
  simp [parse,nonce,drop_seed]
theorem unique (a:Digest) (i j:Nat) (hi:i < 6) (hj:j < 6)
    (h:expand a i=expand a j):i=j:=by
  have hh:=congrArg (fun q => q.data.toList.drop 32) h
  simp only [expand,drop_seed,List.cons.injEq] at hh
  have ht:=congrArg UInt8.toNat hh.1
  change i % 256=j % 256 at ht
  omega
def addresses:Addresses where
  key:=expand
  read:=parse
  seed a i _:=parse_expand a i
  unique:=unique
theorem distinct (a z:Digest) (b c d e:UInt8) (i:Nat) :
    nonce a b c d e≠expand z i:=by
  intro h
  have he:=congrArg parse h
  simp [parse_nonce,parse_expand] at he
theorem step (s:Select) (L:Log) (q:ByteArray) (h:L.length < logCap) :
    (∑ a:Digest,potential (schedule addresses s) (L ++ [(q,a)])) ≤
    (potential (schedule addresses s) L + reserve addresses s L q) * 2^256 :=
  step_reserved addresses s L q h
def covered (L:Log) (a:Digest) (n:Nat) (p:Nat→Bool):Nat→List Nat→Prop
  | _,[] => True
  | i,t :: ts =>
    (∃ d,lookup L (expand a i)=some (expand a i,d) ∧
      Sampling.hit n p t (word d).val=true)∧covered L a n p (i+1) ts
theorem covered_checks (L:Log) (a:Digest) (n:Nat) (p:Nat→Bool)
    (i:Nat) (rs:List Nat) (hc:covered L a n p i rs) :
    ∀ e∈checks addresses a n p i rs,∃ d,
      lookup L e.key=some (e.key,d)∧e.pass d=true:=by
  induction rs generalizing i with
  | nil => simp [checks]
  | cons t ts ih =>
    intro e he
    rw [covered] at hc
    rw [checks,List.mem_cons] at he
    rcases he with rfl | ht
    · exact hc.1
    · exact ih (i+1) hc.2 e ht
theorem no_all_hits (s:Select) (L P:Log) (a:Digest) (n T:Nat)
    (p:Nat→Bool) (rs:List Nat) (hr:rs.length≤6)
    (hl:potential (schedule addresses s) L < 1)
    (hm:launch addresses P a n T p rs hr∈tickets (schedule addresses s) [] L)
    (ht:(word a).val % 2^64 < T) : ¬ covered L a n p 0 rs:=by
  intro hc
  apply no_realized _ L hl _ hm
  by_cases hu:a∈seen addresses P
  · simp [launch,hu,realized]
  · simp only [launch,hu,↓reduceIte]
    exact ⟨decide_eq_true ht,covered_checks L a n p 0 rs hc⟩
end Quad.Query
end SourceQuadQuery
end
