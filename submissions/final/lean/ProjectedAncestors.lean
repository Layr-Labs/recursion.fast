import ProjectedPending
import ProjectedBid
import ProjectedSetupCharge
import ProjectedSetupAveraging
namespace Lvm6.ProjectedPending
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedCoins
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open ProjectedScalar (fraction)
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
def prior (L:Log):Finset ByteArray :=
  (L.map Prod.snd).toFinset.biUnion fun d =>
    (range 154).image (fun i => coinKey d (2^62+i)) ∪
    (range 5).image (fun i => coinKey d (2^63+i))
theorem prior_spec {L:Log} {a:ByteArray} (h:a∈prior L) :
    Lvm.FS.win a 0∈L.map Prod.snd ∧
    (select a = .coin .field∨select a = .coin .index):=by
  obtain ⟨d,hd,ha⟩:=mem_biUnion.mp h
  rcases mem_union.mp ha with hi|hi
  · obtain ⟨i,hh,rfl⟩:=mem_image.mp hi
    rw [mem_range] at hh
    exact ⟨by rw [coin_parent]; exact List.mem_toFinset.mp hd,Or.inl (select_field d (i:=i) (hh.trans_le (by decide:154≤2^32)))⟩
  · obtain ⟨i,hh,rfl⟩:=mem_image.mp hi
    rw [mem_range] at hh
    exact ⟨by rw [coin_parent]; exact List.mem_toFinset.mp hd,Or.inr (select_index d (i:=i) (hh.trans_le (by decide:5≤2^32)))⟩
abbrev Past (L:Log):={k // k∈prior L}→Digest
def earlierKeys (L:Log):{k // k∈prior L} ↪ ByteArray:=Function.Embedding.subtype _
theorem earlier_ne {L:Log} {q:ByteArray} (hq:select q = .coin .nonce) :
    ¬∃ i,q=earlierKeys L i:=by
  rintro ⟨i,rfl⟩
  change select i.val=_ at hq
  rcases (prior_spec i.property).2 with h|h <;> rw [hq] at h <;> contradiction
inductive Move where
  | skip
  | math (p:Plan)
  | sample (b:ProjectedShort.Bid)
def limit:ℝ≥0:=allowance + 1/2^153
def chosen (L:Log) (q:ByteArray) (d:Digest):Move→Extra.Bet
  | .skip => Extra.Bet.none
  | .math p => p.issue L q d
  | .sample b => b.issue L q d
theorem chosen_fee (L:Log) (q:ByteArray) (p:Move) :
    (∑ a:Digest,(chosen L q a p).value (L ++ [(q,a)]))≤limit * Q:=by
  cases p with
  | math p => exact (p.charged L q).trans (mul_le_mul_left le_self_add _)
  | sample b => exact b.charged L q
  | skip => simp [chosen,Extra.Bet.none]
theorem prior_insensitive (L:Log) (q:ByteArray) (d:Digest) (p:Move)
    (T:Log) (a:{k // k∈prior L}) (r:Digest) :
    (chosen L q d p).value (T ++ [(earlierKeys L a,r)])=(chosen L q d p).value T:=by
  cases p with
  | skip => rfl
  | sample b => exact b.older L q d T _ r (prior_spec a.property).2 (prior_spec a.property).1
  | math p =>
    rw [chosen,Plan.issue]
    split
    · rfl
    · rename_i hc
      have hu : ¬∃ i,earlierKeys L a=p.g.keys d i:=by
        rintro ⟨i,hi⟩
        obtain ⟨c,hc'⟩:=p.parent d i
        have ha:=(prior_spec (L:=L) (a:=earlierKeys L a) a.property).1
        rw [hi,hc',coin_parent] at ha
        apply hc
        exact Or.inr (Or.inl (by
          simp only [List.map_append,List.map_singleton,List.nodup_append]
          exact fun h => h.2.2 d ha d (by simp) rfl))
      simp only [Group.test,Group.mass,Joint.fill_miss _ _ _ _ _ hu]
def pending (L:Log) (q:ByteArray) (d:Digest) (f:Past L→Move):Extra.Bet where
  value T:=ProjectedSetup.average (earlierKeys L) T (fun v => (chosen L q d (f v)).value T)
  step T k ht:=by
    unfold ProjectedSetup.average
    rw [← sum_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ zero_le
    by_cases h : ∃ i,k=earlierKeys L i
    · obtain ⟨i,rfl⟩:=h
      simp only [prior_insensitive]
      exact le_of_eq (Joint.draw_sum (earlierKeys L) T (earlierKeys L i)
        (fun v => (chosen L q d (f v)).value T))
    · simp only [fun t d => Joint.fill_miss (earlierKeys L) T t k d h]
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun t _ => (chosen L q d _).step T k ht
abbrev Strategy := ∀ L:Log,ByteArray→Past L→Move
def post (f:Strategy):Extra.Issue:=fun L q d =>
  if select q = .coin .nonce then pending L q d (f L q) else Extra.Bet.none
theorem post_cost (f:Strategy) (L:Log) (q:ByteArray) (hq:select q = .coin .nonce) :
    (∑ d:Digest,(post f L q d).value (L ++ [(q,d)]))≤limit * Q:=by
  simp only [post,ite_eq_left hq,pending,ProjectedSetup.average,
    fun t d => Joint.fill_miss (earlierKeys L) L t q d (earlier_ne hq)]
  rw [← sum_div,sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum fun t _ => chosen_fee L q _) zero_le)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ ProjectedSetup.count_pos.ne']
theorem bank_step (f:Strategy) (L:Log) (q:ByteArray) (hl:L.length < logCap) :
    Drift (Extra.bank (post f)) L q (if select q = .coin .nonce then limit else 0):=by
  apply Extra.bank_average _ _ _ hl
  split
  · exact post_cost f L q ‹_›
  · rename_i h
    simp [post,h,Extra.Bet.none]
theorem bank_witness {P S:Log} {q:ByteArray} {d:Digest} {f:Strategy}
    (hq:select q = .coin .nonce)
    (hb:Extra.bank (post f) (P ++ (q,d)::S) < 1) :
    ∃ v:Past P,ProjectedSetup.agrees (earlierKeys P) (P ++ (q,d)::S) v ∧
      (chosen P q d (f P q v)).value (P ++ (q,d)::S) < 1:=by
  have h:=Extra.protected_bet (P:=P) (S:=S) hb
  rw [post,ite_eq_left hq] at h
  exact ProjectedSetup.witness _ h
theorem no_setup (d:Digest) (c:ℕ):select (coinKey d c) ≠ .setup:=by
  have ht:(Lvm.FS.qb (coinKey d c)).getLast? = some 0x41:=by simp [coinKey]
  simp [select,ht]
theorem chosen_setup (L:Log) (q:ByteArray) (d:Digest) (p:Move)
    (T:Log) (k:ByteArray) (r:Digest) (hk:select k = .setup) :
    (chosen L q d p).value (T ++ [(k,r)])=(chosen L q d p).value T:=by
  cases p with
  | skip => rfl
  | sample b => exact b.setup L q d T _ r hk
  | math p =>
    rw [chosen,Plan.issue]
    split
    · rfl
    · have hu : ¬∃ i,k=p.g.keys d i:=by
        rintro ⟨i,hi⟩
        obtain ⟨c,hc'⟩:=p.parent d i
        rw [hi,hc'] at hk
        exact no_setup d c hk
      simp only [Group.test,Group.mass,Joint.fill_miss _ _ _ _ _ hu]
theorem post_setup (f:Strategy) (L:Log) (q:ByteArray) (d:Digest)
    (T:Log) (k:ByteArray) (r:Digest) (hk:select k = .setup) :
    (post f L q d).value (T ++ [(k,r)])=(post f L q d).value T:=by
  have he : ¬∃ i,k=earlierKeys L i:=by
    rintro ⟨i,rfl⟩
    change select i.val=_ at hk
    rcases (prior_spec i.property).2 with h|h <;> rw [hk] at h <;> contradiction
  rw [post]
  split
  · simp only [pending,ProjectedSetup.average,
      fun v => Joint.fill_miss (earlierKeys L) T v k r he,
      fun v => chosen_setup L q d v T k r hk]
  · rfl
theorem total_setup (f:Strategy) (L T:Log)
    (k:ByteArray) (r:Digest) (hk:select k = .setup) :
    Extra.total (T ++ [(k,r)]) (Extra.pool (post f) L)=Extra.total T (Extra.pool (post f) L):=by
  induction L using List.reverseRec with
  | nil => rfl
  | append_singleton L e ih =>
    obtain ⟨q,d⟩:=e
    rw [Extra.pool_append]
    simp only [Extra.total,List.map_cons,List.sum_cons,post_setup f L q d T k r hk]
    exact congrArg (_ + ·) ih
theorem fixed (f:ProjectedSetup.Both→Strategy)
    (L:Log) (q:ByteArray) (hl:L.length < logCap) :
    ProjectedSetup.FixedStep (fun t => Extra.bank (post (f t))) L q
      (if select q = .coin .nonce then limit else 0):=by
  intro t _ _ _
  by_cases hq:select q = .setup
  · have eq (d:Digest):Extra.bank (post (f t)) (L ++ [(q,d)])=Extra.bank (post (f t)) L:=by
      rw [Extra.bank,Extra.pool_append]
      change (post (f t) L q d).value (L ++ [(q,d)]) +
        Extra.total (L ++ [(q,d)]) (Extra.pool (post (f t)) L)=_
      rw [total_setup _ _ _ _ _ hq]
      simp [post,hq,Extra.Bet.none,Extra.bank]
    simp only [eq,const_sum,hq,reduceCtorEq,ite_false,add_zero,le_refl]
  · simp only [fun a => ProjectedSetup.other t q a hq]
    exact bank_step (f t) L q hl
theorem empty (f:Strategy):Extra.bank (post f) []=0:=rfl
end
end Lvm6.ProjectedPending
