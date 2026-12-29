import QuadTaskMarkHistory

-- QuadTaskMiddleTable.lean
section
section SourceQuadTaskLastDefs
namespace Quad.Tasks.Inner
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n:Nat}
def candidates (r:Row Digest K k) (w:Fin n→Digest) (V:Submodule K (Fin k→K))
    (A:Finset (Fin n)) (y:Fin n→K) (t:Nat) :=
  (univ:Finset (Fin k→K)).filter fun x =>
    x∈V∧t≤(A.filter fun i => r (w i) x=y i).card
def shortened (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n)) :
    Submodule K (Fin k→K) := ⨅ i∈S,LinearMap.ker (r (w i))
omit [Fintype K] [DecidableEq K] in
theorem mem_shortened {r:Row Digest K k} {w:Fin n→Digest} {S:Finset (Fin n)}
    {x:Fin k→K}:x∈shortened r w S ↔ ∀ i∈S,r (w i) x=0:=by
  simp only [shortened,Submodule.mem_iInf,LinearMap.mem_ker]
end
end Quad.Tasks.Inner
end SourceQuadTaskLastDefs
section SourceQuadTaskMiddleCode
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {n m k a b D:Nat}
abbrev Plan (n m:Nat):=Fin n→Fin (m+1) × Fin (m+1)
def sites (p:Plan n m):=univ.filter fun i => (p i).1 < (p i).2
def past (p:Plan n m) (j:Fin (m+1)):=(sites p).filter fun i => (p i).2 < j
def degree (p:Plan n m) (j:Fin (m+1)) :=
  ((sites p).filter fun i => (p i).1=j∨(p i).2=j).card
private def index {α:Type} (A:Finset α) (x:α):Nat :=
  if h:x∈A then (Fintype.equivFin ↥A ⟨x,h⟩).val else 0
private theorem index_lt {α:Type} {A:Finset α} {x:α} (h:x∈A) :
    index A x < A.card:=by
  rw [index,dite_eq_left h,← Fintype.card_coe]
  exact Fin.isLt _
private theorem index_unique {α:Type} {A B:Finset α} {x y:α} (he:A=B)
    (hx:x∈A) (hy:y∈B) (h:index A x=index B y):x=y:=by
  subst B
  rw [index,index,dite_eq_left hx,dite_eq_left hy] at h
  exact congrArg Subtype.val ((Fintype.equivFin ↥A).injective (Fin.ext h))
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
  {r:Row Digest K k} {S:Finset (Fin n)} {p:Plan n m}
  {w v:Fin n→Digest} {x z:Fin (m+1)→Fin k→K}
def Rate (r:Row Digest K k) (a b:Nat) :=
  ∀ x,x≠0→(univ.filter fun d => r d x=0).card * b≤a * Fintype.card Digest
def next (r:Row Digest K k) (S:Finset (Fin n)) (p:Plan n m) (D:Nat)
    (w:Fin n→Digest) (x:Fin (m+1)→Fin k→K) (j:Fin (m+1)) :=
  if j=0 then ({0}:Finset (Fin k→K)) else
    candidates r w (shortened r w S) (past p j)
      (fun i => r (w i) (x (p i).1)) (D - degree p j)
def answers (r:Row Digest K k) (p:Plan n m) (x:Fin (m+1)→Fin k→K)
    (i:Fin n) :=
  if i∈sites p then univ.filter (fun d => r d (x (p i).1 - x (p i).2)=0) else univ
structure Supports (r:Row Digest K k) (S:Finset (Fin n)) (p:Plan n m) (D:Nat)
    (c:Fin (m+1)→Nat) (w:Fin n→Digest) (x:Fin (m+1)→Fin k→K):Prop where
  distinct:Function.Injective x
  member : ∀ j,x j∈next r S p D w x j
  size : ∀ j,(next r S p D w x j).card≤c j
  answer : ∀ i,w i∈answers r p x i
private def encode (r:Row Digest K k) (S:Finset (Fin n)) (p:Plan n m) (D:Nat)
    (w:Fin n→Digest) (x:Fin (m+1)→Fin k→K) :=
  ((fun j => index (next r S p D w x j) (x j)),fun i => index (answers r p x i) (w i))
variable {c:Fin (m+1)→Nat}
private theorem same_answer (hw:Supports r S p D c w x) (hv:Supports r S p D c v z)
    (he:encode r S p D w x=encode r S p D v z) (i:Fin n)
    (hi:i∈sites p→x (p i).1=z (p i).1∧x (p i).2=z (p i).2) :
    w i=v i:=by
  refine index_unique ?_ (hw.answer i) (hv.answer i) (congrFun (congrArg Prod.snd he) i)
  by_cases ht:i∈sites p
  · rw [answers,answers,(hi ht).1,(hi ht).2]
  simp only [answers,ht,ite_false]
private theorem same_next (hw:Supports r S p D c w x) (hv:Supports r S p D c v z)
    (hp:Disjoint S (sites p)) (he:encode r S p D w x=encode r S p D v z)
    (j:Fin (m+1)) (ih : ∀ l < j,x l=z l) :
    next r S p D w x j=next r S p D v z j:=by
  have hs:shortened r w S=shortened r v S:=by
    ext u
    rw [mem_shortened,mem_shortened]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [same_answer hw hv he i (fun ht => (disjoint_left.mp hp hi ht).elim)]
  unfold next
  by_cases hj:j=0
  · simp only [hj,ite_true]
  simp only [hj,ite_false,hs,candidates]
  apply filter_congr
  intro u _
  have ha:((past p j).filter fun i => r (w i) u=r (w i) (x (p i).1)) =
      ((past p j).filter fun i => r (v i) u=r (v i) (z (p i).1)):=by
    apply filter_congr
    intro i hi
    obtain ⟨ht,hb⟩:=mem_filter.mp hi
    have hl:=ih (p i).1 (lt_trans (mem_filter.mp ht).2 hb)
    rw [same_answer hw hv he i (fun _ => ⟨hl,ih _ hb⟩),hl]
  rw [ha]
private theorem unique_tape (hw:Supports r S p D c w x) (hv:Supports r S p D c v z)
    (hp:Disjoint S (sites p)) (he:encode r S p D w x=encode r S p D v z) :
    w=v:=by
  have hx : ∀ j,x j=z j:=by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      exact index_unique (same_next hw hv hp he j ih) (hw.member j) (hv.member j)
        (congrFun (congrArg Prod.fst he) j)
  funext i
  exact same_answer hw hv he i (fun _ => ⟨hx _,hx _⟩)
def tapes (r:Row Digest K k) (S:Finset (Fin n)) (p:Plan n m) (D:Nat)
    (c:Fin (m+1)→Nat) :=
  univ.filter fun w:Fin n→Digest => ∃ x,Supports r S p D c w x
private def codes (p:Plan n m) (c:Fin (m+1)→Nat) (a b:Nat) :=
  (Fintype.piFinset fun j => range (c j)) ×ˢ
    (Fintype.piFinset fun i =>
      range (if i∈sites p then a * Fintype.card Digest / b else Fintype.card Digest))
private theorem member_code (hr:Rate r a b) (hb:0 < b)
    (hw:Supports r S p D c w x):encode r S p D w x∈codes p c a b:=by
  refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
    mem_range.mpr ((index_lt (hw.member j)).trans_le (hw.size j)),?_⟩
  refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ((index_lt (hw.answer i)).trans_le ?_)
  by_cases hi:i∈sites p
  · rw [answers,ite_eq_left hi,ite_eq_left hi]
    exact (Nat.le_div_iff_mul_le hb).mpr
      (hr _ (sub_ne_zero.mpr (hw.distinct.ne (mem_filter.mp hi).2.ne)))
  simp [answers,hi]
private theorem card_codes (p:Plan n m) (c:Fin (m+1)→Nat) (a b:Nat) :
    (codes p c a b).card * b^(sites p).card ≤
      (∏ j,c j) * a^(sites p).card * Fintype.card (Fin n→Digest):=by
  have pow_sites : ∀ u:Nat,(∏ i:Fin n,if i∈sites p then u else 1) =
      u^(sites p).card:=fun u => by rw [prod_ite_mem,univ_inter,prod_const]
  simp only [codes,card_product,Fintype.card_piFinset,card_range]
  rw [mul_assoc,mul_assoc,← pow_sites,← pow_sites,Fintype.card_pi,← prod_mul_distrib,
    ← prod_mul_distrib]
  apply Nat.mul_le_mul_left
  apply prod_le_prod
  intro i _
  by_cases hi:i∈sites p
  · simp only [hi,ite_true]
    exact Nat.div_mul_le_self _ _
  simp [hi]
theorem count (hr:Rate r a b) (hb:0 < b) (hp:Disjoint S (sites p))
    (D:Nat) (c:Fin (m+1)→Nat) :
    (tapes r S p D c).card * b^(sites p).card ≤
      (∏ j,c j) * a^(sites p).card * Fintype.card (Fin n→Digest):=by
  have h : ∀ w,∃ x,w∈tapes r S p D c→Supports r S p D c w x:=by
    intro w
    by_cases hw:w∈tapes r S p D c
    · obtain ⟨x,hx⟩:=(mem_filter.mp hw).2
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (hw h').elim⟩
  choose f hf using h
  refine (Nat.mul_le_mul_right _ (card_le_card_of_injOn (t:=codes p c a b)
    (fun w => encode r S p D w (f w)) ?_ ?_)).trans (card_codes p c a b)
  · exact fun w hw => member_code hr hb (hf w hw)
  exact fun w hw v hv he => unique_tape (hf w hw) (hf v hv) hp he
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddleCode
section SourceQuadTaskMiddleDefs
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n m:Nat}
  {r:Row Digest K k} {w:Fin n→Digest} {S:Finset (Fin n)}
  {y:Fin n→K} {C:Finset (Fin k→K)} {D U:Nat}
def mass (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n))
    (y:Fin n→K) (C:Finset (Fin k→K)) :=
  ∑ i∈univ \ S,((hits r w y C i).card - 1)
def Safe (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n)) (m U:Nat) :=
  ∀ y (C:Finset (Fin k→K)),C.card=m→(∀ x∈C,x∈shortened r w S) →
    mass r w S y C≤U
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddleDefs
section SourceQuadTaskMiddleWitness
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n m:Nat}
  {r:Row Digest K k} {w:Fin n→Digest} {S:Finset (Fin n)}
  {y:Fin n→K} {C:Finset (Fin k→K)} {D U:Nat}
def active (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n))
    (y:Fin n→K) (C:Finset (Fin k→K)) :=
  (univ \ S).filter fun i => 2≤(hits r w y C i).card
def touches (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n))
    (y:Fin n→K) (C:Finset (Fin k→K)) (x:Fin k→K) :=
  (active r w S y C).filter fun i => r (w i) x=y i
omit [Fintype K] in
theorem deletion {x:Fin k→K} (hx:x∈C) :
    mass r w S y (C.erase x) + (touches r w S y C x).card=mass r w S y C:=by
  rw [mass,touches,active,filter_filter,card_filter,← sum_add_distrib,mass]
  apply sum_congr rfl
  intro i _
  have he:hits r w y (C.erase x) i=(hits r w y C i).erase x :=
    filter_erase _ _ _
  rw [he]
  by_cases hm:r (w i) x=y i
  · have hz:x∈hits r w y C i:=mem_filter.mpr ⟨hx,hm⟩
    rw [card_erase_of_mem hz]
    simp only [hm,and_true]
    split <;> lia
  have hz:x∉hits r w y C i:=fun h => hm (mem_filter.mp h).2
  rw [erase_eq_of_notMem hz]
  simp [hm]
omit [Fintype K] in
theorem total_touches :
    ∑ x∈C,(touches r w S y C x).card =
      mass r w S y C + (active r w S y C).card:=by
  simp only [touches,active,filter_filter,card_filter,mass]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi:2≤(hits r w y C i).card
  · simp only [hi,true_and,ite_true,← card_filter]
    unfold hits at hi ⊢
    lia
  simp only [hi,false_and,ite_false,sum_const_zero]
  lia
omit [Fintype K] in
theorem forced (hc:C.card=m + 1) (hs : ∀ x∈C,x∈shortened r w S)
    (hp:Safe r w S m U) (hv:U + D≤mass r w S y C) :
    (∀ x∈C,D≤(touches r w S y C x).card) ∧
    m * D≤U + (active r w S y C).card:=by
  have hd : ∀ x∈C,mass r w S y C≤U + (touches r w S y C x).card:=by
    intro x hx
    have hi:=hp y (C.erase x) (by rw [card_erase_of_mem hx,hc,Nat.add_sub_cancel])
      (fun z hz => hs z (mem_erase.mp hz).2)
    exact (deletion hx).symm.le.trans (Nat.add_le_add_right hi _)
  refine ⟨fun x hx => Nat.le_of_add_le_add_left (hv.trans (hd x hx)),?_⟩
  have h:=sum_le_sum hd
  rw [sum_add_distrib,total_touches,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    hc,Nat.succ_mul,Nat.succ_mul] at h
  have he:=Nat.mul_le_mul_left m hv
  rw [mul_add] at he
  lia
private theorem least_pair {A:Finset (Fin (m+1))} (h:2≤A.card) :
    ∃ a b:Fin (m+1),a < b∧a∈A∧b∈A ∧
      ∀ j∈A,a=j∨b=j∨b < j:=by
  have hn:A.Nonempty:=card_pos.mp (by lia)
  let a:=A.min' hn
  have ha:a∈A:=min'_mem _ _
  have he:(A.erase a).Nonempty:=card_pos.mp (by rw [card_erase_of_mem ha]; lia)
  let b:=(A.erase a).min' he
  have hb:b∈A.erase a:=min'_mem _ _
  obtain ⟨hne,hb'⟩:=mem_erase.mp hb
  refine ⟨a,b,lt_of_le_of_ne (min'_le _ b hb') hne.symm,ha,hb',?_⟩
  intro j hj
  by_cases heq:a=j
  · exact .inl heq
  exact .inr (eq_or_lt_of_le (min'_le _ _ (mem_erase.mpr ⟨Ne.symm heq,hj⟩)))
def PairSafe (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n))
    (limit:Nat) (cap:Nat→Nat) :=
  ∀ C:Finset (Fin k→K),C.card≤limit→(∀ x∈C,x∈shortened r w S) →
    ((univ \ S).filter fun i =>
      ∃ x∈C,∃ z∈C,x≠z∧r (w i) x=r (w i) z).card≤cap C.card
def Restricted (p:Plan n m) (cap:Nat→Nat) :=
  ∀ I:Finset (Fin (m+1)),
    ((sites p).filter fun i => (p i).1∈I∧(p i).2∈I).card≤cap I.card
structure Chosen (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n))
    (y:Fin n→K) (C:Finset (Fin k→K)) (p:Plan n m)
    (f:Fin (m+1)→Fin k→K):Prop where
  inj:Function.Injective f
  image : ∀ j,f j∈C
  used:sites p=active r w S y C
  unused : ∀ i∉sites p,p i=(0,0)
  first : ∀ i∈sites p,r (w i) (f (p i).1)=y i
  second : ∀ i∈sites p,r (w i) (f (p i).2)=y i
  order : ∀ i∈sites p,∀ j,r (w i) (f j)=y i →
    (p i).1=j∨(p i).2=j∨(p i).2 < j
omit [Fintype K] in
theorem choose_plan (hc:C.card=m + 1) :
    ∃ (p:Plan n m) (f:Fin (m+1)→Fin k→K),Chosen r w S y C p f:=by
  let e:Fin (m+1) ≃ ↥C:=(Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hc)).symm
  let f:=fun j => (e j).val
  have hf:Function.Injective f:=Subtype.val_injective.comp e.injective
  have hC:univ.image f=C:=by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩:=mem_image.mp hx
      exact (e j).property
    intro hx
    exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,by simp [f]⟩
  let A:=fun i => univ.filter fun j => r (w i) (f j)=y i
  have hA (i:Fin n):(hits r w y C i).card=(A i).card:=by
    rw [hits,← hC,filter_image,card_image_of_injective _ hf]
  have h : ∀ i,∃ q:Fin (m+1) × Fin (m+1),
      (i∈active r w S y C →
        q.1 < q.2∧q.1∈A i∧q.2∈A i ∧ ∀ j∈A i,q.1=j∨q.2=j∨q.2 < j) ∧
      (i∉active r w S y C→q=(0,0)):=by
    intro i
    by_cases hi:i∈active r w S y C
    · obtain ⟨a,b,hab⟩:=least_pair ((mem_filter.mp hi).2.trans_eq (hA i))
      exact ⟨(a,b),fun _ => hab,fun hn => (hn hi).elim⟩
    exact ⟨(0,0),fun hh => (hi hh).elim,fun _ => rfl⟩
  choose p hp using h
  have ht:sites p=active r w S y C:=by
    ext i
    constructor
    · intro hi
      by_contra hn
      have hl:=(mem_filter.mp hi).2
      rw [(hp i).2 hn] at hl
      exact lt_irrefl _ hl
    exact fun hi => mem_filter.mpr ⟨mem_univ _,((hp i).1 hi).1⟩
  refine ⟨p,f,hf,fun j => (e j).property,ht,?_,?_,?_,?_⟩
  · rw [ht]
    exact fun i => (hp i).2
  · rw [ht]
    exact fun i hi => (mem_filter.mp ((hp i).1 hi).2.1).2
  · rw [ht]
    exact fun i hi => (mem_filter.mp ((hp i).1 hi).2.2.1).2
  rw [ht]
  exact fun i hi j hj => ((hp i).1 hi).2.2.2 j (mem_filter.mpr ⟨mem_univ _,hj⟩)
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddleWitness
section SourceQuadTaskMiddleStep
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
structure Line where
  s:Nat
  m:Nat
  U:Nat
  D:Nat
  cap:Nat→Nat
  bound:Nat→Nat→Nat
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n m:Nat}
  {r:Row Digest K k} {w:Fin n→Digest} {S:Finset (Fin n)}
  {y:Fin n→K} {C:Finset (Fin k→K)} {D U:Nat}
  {p:Plan n m} {f:Fin (m+1)→Fin k→K} {L:Line}
omit [Fintype K] in
theorem Chosen.disjoint (h:Chosen r w S y C p f):Disjoint S (sites p):=by
  rw [h.used,disjoint_left]
  exact fun _ hi ht => (mem_sdiff.mp (mem_filter.mp ht).1).2 hi
omit [Fintype K] in
theorem Chosen.restricted (h:Chosen r w S y C p f) {cap:Nat→Nat}
    (hs : ∀ x∈C,x∈shortened r w S) (hc:PairSafe r w S (m+1) cap) :
    Restricted p cap:=by
  intro I
  have he:(I.image f).card=I.card:=card_image_of_injective _ h.inj
  have hh:=hc (I.image f) (by rw [he]; simpa using card_le_univ I) (by
    intro x hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hx
    exact hs _ (h.image j))
  rw [he] at hh
  refine le_trans (card_le_card ?_) hh
  intro i hi
  obtain ⟨ht,ha,hb⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hn => disjoint_left.mp h.disjoint hn ht⟩,
    _,mem_image_of_mem f ha,_,mem_image_of_mem f hb,h.inj.ne (mem_filter.mp ht).2.ne,
    (h.first i ht).trans (h.second i ht).symm⟩
theorem Restricted.upper {cap:Nat→Nat} (h:Restricted p cap) :
    (sites p).card≤cap (m+1):=by
  simpa using h univ
omit [Fintype K] in
theorem Chosen.appearances (h:Chosen r w S y C p f) (j:Fin (m+1)) :
    (touches r w S y C (f j)).card≤degree p j +
      ((past p j).filter fun i => r (w i) (f j)=y i).card:=by
  unfold degree
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨ht,hm⟩:=mem_filter.mp hi
  rw [← h.used] at ht
  rcases h.order i ht j hm with ha | hb | hl
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,.inl ha⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,.inr hb⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hl⟩,hm⟩)
def plans (L:Line) (S:Finset (Fin n)) :=
  univ.filter fun p:Plan n L.m =>
    Disjoint S (sites p)∧(∀ i∉sites p,p i=(0,0)) ∧
    Restricted p L.cap∧L.m * L.D≤L.U + (sites p).card∧L.D≤degree p 0
def size (L:Line) (p:Plan n L.m) (j:Fin (L.m+1)) :=
  if j=0 then 1 else L.bound (sites p).card (degree p j)
def Small (L:Line) (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n)) :=
  ∀ J e:Nat,L.m * L.D≤L.U + J→J≤L.cap (L.m+1)→e≤J →
    ∀ A:Finset (Fin n),Disjoint S A→A.card≤J → ∀ y,
      (candidates r w (shortened r w S) A y (L.D-e)).card≤L.bound J e
theorem support {p:Plan n L.m} {f:Fin (L.m+1)→Fin k→K}
    (h:Chosen r w S y C p f) (hs : ∀ x∈C,x∈shortened r w S)
    (hp:p∈plans L S) (hc:Small L r w S)
    (hd : ∀ x∈C,L.D≤(touches r w S y C x).card) :
    Supports r S p L.D (size L p) w (fun j => f j - f 0):=by
  refine ⟨fun _ _ he => h.inj (sub_left_inj.mp he),?_,?_,?_⟩
  · intro j
    by_cases hj:j=0
    · simp [next,hj]
    rw [next,ite_eq_right hj]
    refine mem_filter.mpr ⟨mem_univ _,(shortened r w S).sub_mem (hs _ (h.image j))
      (hs _ (h.image 0)),?_⟩
    have hl:=(hd _ (h.image j)).trans (h.appearances j)
    refine (Nat.sub_le_iff_le_add'.mpr hl).trans (card_le_card ?_)
    intro i hi
    obtain ⟨ht,hi⟩:=mem_filter.mp hi
    refine mem_filter.mpr ⟨ht,?_⟩
    dsimp only
    rw [map_sub,map_sub,hi,h.first i (mem_filter.mp ht).1]
  · intro j
    by_cases hj:j=0
    · simp [next,size,hj]
    rw [next,size,ite_eq_right hj,ite_eq_right hj]
    obtain ⟨_,_,hr,hl,_⟩:=(mem_filter.mp hp).2
    exact hc _ _ hl hr.upper (card_le_card (filter_subset _ _)) _
      (h.disjoint.mono_right (filter_subset _ _)) (card_le_card (filter_subset _ _)) _
  intro i
  by_cases hi:i∈sites p
  · rw [answers,ite_eq_left hi]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_sub,map_sub,map_sub,h.first i hi,h.second i hi,sub_self]
  simp [answers,hi]
def badAt (L:Line) (r:Row Digest K k) (S:Finset (Fin n)) :=
  (plans L S).biUnion fun p => tapes r S p L.D (size L p)
/-- Every excess violation, even with an adaptively chosen center, produces
    a tape counted by one of the admissible first-pair plans. -/
theorem step (hd:0 < L.D) (hp:Safe r w S L.m L.U)
    (hc:PairSafe r w S (L.m+1) L.cap) (hs:Small L r w S)
    (hw:w∉badAt L r S):Safe r w S (L.m+1) (L.U + L.D - 1):=by
  intro y C hC hS
  by_contra! hv
  obtain ⟨ht,hj⟩:=forced (y:=y) (D:=L.D) hC hS hp (by lia)
  obtain ⟨p,f,h⟩:=choose_plan (r:=r) (w:=w) (S:=S) (y:=y) hC
  have h0:=(ht _ (h.image 0)).trans (h.appearances 0)
  have he:past p 0 = ∅ := by
    ext i
    simp [past]
  rw [he,filter_empty,card_empty,add_zero] at h0
  have hpl:p∈plans L S:=mem_filter.mpr ⟨mem_univ _,h.disjoint,h.unused,
    h.restricted hS hc,by rw [h.used]; exact hj,h0⟩
  exact hw (mem_biUnion.mpr ⟨p,hpl,mem_filter.mpr ⟨mem_univ _,_,support h hS hpl hs ht⟩⟩)
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddleStep
section SourceQuadTaskLastRank
namespace Quad.Tasks.Inner
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n:Nat}
variable (r:Row Digest K k) (w:Fin n→Digest)
def zeroMessages (S:Finset (Fin n)) :=
  (univ:Finset (Fin k→K)).filter fun x => x∈shortened r w S
def FreeRows (S:Finset (Fin n)):Prop :=
  S.card≤k∧(zeroMessages r w S).card=(Fintype.card K)^(k-S.card)
def closureRows (S:Finset (Fin n)) :=
  univ.filter fun i => ∀ x∈shortened r w S,r (w i) x=0
variable {r w} {S:Finset (Fin n)} {i:Fin n}
omit [DecidableEq K] in
theorem mem_zeroMessages {x:Fin k→K} :
    x∈zeroMessages r w S ↔ ∀ j∈S,r (w j) x=0 :=
  (mem_filter.trans (and_iff_right (mem_univ _))).trans mem_shortened
omit [DecidableEq K] in
theorem free_empty (r:Row Digest K k) (w:Fin n→Digest):FreeRows r w ∅ := by
  refine ⟨by simp,?_⟩
  have he:zeroMessages r w ∅ = univ:=by ext; simp only [mem_zeroMessages]; simp
  rw [he,card_univ,Fintype.card_fun,Fintype.card_fin,card_empty,Nat.sub_zero]
theorem subset_closureRows (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n)) :
    S ⊆ closureRows r w S :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,fun _ hx => mem_shortened.mp hx _ hi⟩
omit [DecidableEq K] in
theorem shortened_nonzero (r:Row Digest K k) (w:Fin n→Digest) (hS:S.card < k) :
    ∃ x∈shortened r w S,x≠0:=by
  let f:=fun x:Fin k→K => fun j:S => r (w j) x
  have hc:(univ:Finset (S→K)).card < (univ:Finset (Fin k→K)).card:=by
    rw [card_univ,card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hS
  obtain ⟨x,_,y,_,hne,he⟩:=exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=f) (fun _ _ => mem_univ _)
  refine ⟨x-y,mem_shortened.mpr ?_,sub_ne_zero.mpr hne⟩
  intro j hj
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun he ⟨j,hj⟩)
theorem free_insert (hS:FreeRows r w S) (hk:S.card < k)
    (hi:i∉closureRows r w S):FreeRows r w (insert i S):=by
  have hif:i∉S:=fun h => hi (subset_closureRows r w S h)
  obtain ⟨v,hv,hn⟩ : ∃ v∈shortened r w S,r (w i) v≠0:=by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc:(zeroMessages r w (insert i S) ×ˢ (univ:Finset K)).card =
      (zeroMessages r w S).card:=by
    apply card_bij (fun z _ => z.1 + z.2 • v)
    · intro z hz
      have hz':=mem_zeroMessages.mp (mem_product.mp hz).1
      apply mem_zeroMessages.mpr
      intro j hj
      rw [map_add,hz' _ (mem_insert_of_mem hj),map_smul,mem_shortened.mp hv _ hj,smul_zero,add_zero]
    · intro a ha b hb he
      have he':=congrArg (r (w i)) he
      rw [map_add,mem_zeroMessages.mp (mem_product.mp ha).1 _ (mem_insert_self _ _),
        map_add,mem_zeroMessages.mp (mem_product.mp hb).1 _ (mem_insert_self _ _),
        map_smul,map_smul,smul_eq_mul,smul_eq_mul,zero_add,zero_add] at he'
      have hab:=mul_right_cancel₀ hn he'
      rw [hab] at he
      exact Prod.ext (add_right_cancel he) hab
    · intro x hx
      let a:=r (w i) x / r (w i) v
      refine ⟨(x - a • v,a),mem_product.mpr ⟨mem_zeroMessages.mpr ?_,mem_univ _⟩,
        sub_add_cancel _ _⟩
      intro j hj
      rw [map_sub,map_smul,smul_eq_mul]
      rcases mem_insert.mp hj with rfl | hj
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
      rw [mem_zeroMessages.mp hx _ hj,mem_shortened.mp hv _ hj,mul_zero,sub_zero]
  rw [card_product,card_univ,hS.2] at hc
  refine ⟨by rw [card_insert_of_notMem hif]; lia,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=K))
  rw [hc,← pow_succ,card_insert_of_notMem hif,show k - (S.card+1) + 1=k-S.card by lia]
theorem closureRows_le_of_distance {δ:Nat} (hk:S.card < k) (hn:k + δ≤n)
    (h : ∀ x:Fin k→K,x≠0→(univ.filter fun i => r (w i) x=0).card < k + δ) :
    (closureRows r w S).card≤S.card + δ:=by
  let F:=closureRows r w S
  let d:=min (k-1-S.card) Fᶜ.card
  obtain ⟨T,_,hT,hc⟩:=exists_subsuperset_card_eq (empty_subset Fᶜ)
    (Nat.zero_le d) (min_le_right _ _)
  have hk':(S∪T).card < k:=by
    have:=card_union_le S T
    dsimp [d] at hc
    lia
  obtain ⟨x,hx,hne⟩:=shortened_nonzero r w hk'
  have hF:F∪T ⊆ univ.filter fun i => r (w i) x=0:=by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hj with hj|hj
    · exact (mem_filter.mp hj).2 x
        (mem_shortened.mpr fun i hi => mem_shortened.mp hx i (mem_union_left _ hi))
    exact mem_shortened.mp hx _ (mem_union_right _ hj)
  have hFT:Disjoint F T:=disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hT hj)) hi
  have hlt:=lt_of_le_of_lt (card_le_card hF) (h x hne)
  rw [card_union_of_disjoint hFT,hc] at hlt
  unfold d at hlt
  rw [card_compl,Fintype.card_fin] at hlt
  change F.card≤_
  lia
end
end Quad.Tasks.Inner
end SourceQuadTaskLastRank
section SourceQuadTaskMiddleTable
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n m U units a b:Nat}
  {r:Row Digest K k} {w:Fin n→Digest} {S:Finset (Fin n)} {L:Line}
def Line.total (L:Line):=L.U + L.D - 1
def Line.charge (L:Line):=if L.m * L.D≤L.U + L.cap (L.m+1) then 1 else 0
def weight (L:Line) (a b:Nat) (p:Plan n L.m) :=
  (∏ j,size L p j) * a^(sites p).card * b^(n-(sites p).card)
def Budget (L:Line) (n a b:Nat) :=
  ∀ S:Finset (Fin n),S.card=L.s →
    n.choose L.s * (∑ p∈plans L S,weight L a b p) * 2^197≤L.charge * b^n
def bad (L:Line) (r:Row Digest K k) (n:Nat) :=
  ((univ:Finset (Fin n)).powersetCard L.s).biUnion (badAt L r)
private theorem single_count (hr:Rate r a b) (hb:0 < b) (L:Line)
    (S:Finset (Fin n)) :
    (badAt L r S).card * b^n ≤
      (∑ p∈plans L S,weight L a b p) * Fintype.card (Fin n→Digest):=by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro p hp
  have h:=count hr hb (mem_filter.mp hp).2.1 L.D (size L p)
  have hn:(sites p).card≤n:=by simpa using card_le_univ (sites p)
  have hh:=Nat.mul_le_mul_right (b^(n-(sites p).card)) h
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hn,mul_right_comm _ (Fintype.card _)] at hh
  exact hh
theorem bad_count (hr:Rate r a b) (hb:0 < b) (hc:Budget L n a b) :
    (bad L r n).card * 2^197≤L.charge * Fintype.card (Fin n→Digest):=by
  let N:=Fintype.card (Fin n→Digest)
  let A:=(univ:Finset (Fin n)).powersetCard L.s
  by_cases ha:A.card=0
  · have he:=card_eq_zero.mp ha
    change (A.biUnion _).card * _≤_
    simp [he]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ha)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb n)
  have h:=Setup.sum_bound A (badAt L r) (b^n * A.card * 2^197) (L.charge * N * b^n) (by
    intro S hS
    have h₀:A.card=n.choose L.s:=by simp [A]
    have h₁:=single_count hr hb L S
    have h₂:=hc S (mem_powersetCard.mp hS).2
    calc
      _=(badAt L r S).card * b^n * A.card * 2^197:=by ac_rfl
      _≤((∑ p∈plans L S,weight L a b p) * N) * A.card * 2^197 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
      _=(n.choose L.s * (∑ p∈plans L S,weight L a b p) * 2^197) * N:=by
        rw [h₀]; ac_rfl
      _≤_:=(Nat.mul_le_mul_right N h₂).trans_eq (by ac_rfl))
  change A.card * ((A.biUnion _).card * 2^197) * b^n≤_
  exact (le_of_eq (by ac_rfl:A.card * ((A.biUnion (badAt L r)).card * 2^197) * b^n =
    (A.biUnion (badAt L r)).card * (b^n * A.card * 2^197))).trans (h.trans_eq (by dsimp [N]; ac_rfl))
def Prices {t:Nat} (line:Fin t→Line) (defect:Nat→Nat) (k:Nat)
    (i:Fin t) :=
  let L:=line i
  ∀ J e,L.m * L.D≤L.U + J→J≤L.cap (L.m+1)→e≤J →
    ∃ R ℓ:Nat,ℓ≤R∧L.s + ℓ≤k ∧
      (∀ u < ℓ,defect (L.s + u) + R≤L.D-e) ∧
      (J.choose ℓ * (2^64)^(k-L.s-ℓ) / R.choose ℓ≤L.bound J e ∨
      ∃ j < i,(line j).s=L.s+ℓ ∧
        J-ℓ+(line j).total < ((line j).m+1) * (L.D-e-ℓ) ∧
        J.choose ℓ * (line j).m / R.choose ℓ≤L.bound J e)
structure Table (n k m U units a b:Nat) where
  len:Nat
  line:Fin len→Line
  defect:Nat→Nat
  base:Nat
  positive : ∀ i,0 < (line i).D
  previous : ∀ i,(line i).m=1 ∨
    ∃ j < i,(line j).s=(line i).s∧(line j).m + 1=(line i).m ∧
      (line j).total≤(line i).U
  final : ∃ i,(line i).s=0∧(line i).m + 1=m∧(line i).total≤U
  prices : ∀ i,Prices line defect k i
  budget : ∀ i,Budget (line i) n a b
  cost:base + ∑ i,(line i).charge≤units
def Basis (r:Row Digest K k) (T:Table n k m U units a b) :=
  ∃ E:Finset (Fin n→Digest),E.card * 2^197≤T.base * Fintype.card (Fin n→Digest) ∧
    ∀ w∉E,
      (∀ A:Finset (Fin n),A.card < k→FreeRows r w A →
        (closureRows r w A).card≤A.card + T.defect A.card) ∧
      (∀ i (S:Finset (Fin n)),S.card=(T.line i).s→FreeRows r w S →
        PairSafe r w S ((T.line i).m+1) (T.line i).cap)
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddleTable
end

-- QuadTaskLastArithmetic.lean
section
section SourceQuadTaskLastSupport
namespace Quad.Tasks.Inner
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n:Nat}
variable {r:Row Digest K k} {w:Fin n→Digest} {A S:Finset (Fin n)}
  {y:Fin n→K} {t R ℓ:Nat}
theorem count_incidence {α β:Type} {X:Finset α} {Y:Finset β}
    (p:α→β→Prop) [∀ a b,Decidable (p a b)] {a b:Nat}
    (low : ∀ x∈X,a≤(Y.filter (p x)).card)
    (high : ∀ y∈Y,(X.filter fun x => p x y).card≤b) :
    X.card * a≤Y.card * b:=by
  have h:=sum_le_sum low
  have g:=sum_le_sum high
  simp only [card_filter,sum_const,smul_eq_mul] at h g
  rw [sum_comm] at h
  exact h.trans g
def extensions (r:Row Digest K k) (w:Fin n→Digest) (S A:Finset (Fin n))
    (ℓ:Nat):=(A.powersetCard ℓ).filter fun T => FreeRows r w (S∪T)
theorem extensions_lower (hS:FreeRows r w S) (hd:Disjoint S A) (hk:S.card + ℓ≤k)
    (hc : ∀ T ⊆ A,T.card < ℓ→FreeRows r w (S∪T) →
      R - T.card≤(A \ closureRows r w (S∪T)).card) :
    R.choose ℓ≤(extensions r w S A ℓ).card:=by
  induction ℓ with
  | zero =>
    rw [Nat.choose_zero_right]
    apply card_pos.mpr
    refine ⟨∅,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨empty_subset _,rfl⟩,?_⟩⟩
    rwa [union_empty]
  | succ j ih =>
    have hj:=ih (by lia) (fun T hT ht => hc T hT (by lia))
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [Nat.choose_succ_right_eq]
    refine (Nat.mul_le_mul_right _ hj).trans
      (count_incidence (fun T U => T ⊆ U) ?_ ?_)
    · intro T hT
      obtain ⟨hTA,hTc⟩:=mem_powersetCard.mp (mem_filter.mp hT).1
      have hF:=(mem_filter.mp hT).2
      refine (show R-j≤(A \ closureRows r w (S∪T)).card from
        hTc ▸ hc T hTA (by lia) hF).trans ?_
      have hf : ∀ i∈A \ closureRows r w (S∪T),i∉T:=fun i hi h =>
        (mem_sdiff.mp hi).2 (subset_closureRows _ _ _ (mem_union_right _ h))
      refine card_le_card_of_injOn (fun i => insert i T) ?_
        (fun i hi _ _ he => (insert_inj (hf i hi)).mp he)
      intro i hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset (mem_sdiff.mp hi).1 hTA,by rw [card_insert_of_notMem (hf _ hi),hTc]⟩,?_⟩,
        subset_insert _ _⟩
      rw [union_insert]
      apply free_insert hF _ (mem_sdiff.mp hi).2
      rw [card_union_of_disjoint (Disjoint.mono_right hTA hd)]
      lia
    · intro U hU
      have hcU:=(mem_powersetCard.mp (mem_filter.mp hU).1).2
      refine (card_le_card (t:=U.powersetCard j) ?_).trans_eq ?_
      · intro T hT
        refine mem_powersetCard.mpr ⟨(mem_filter.mp hT).2,?_⟩
        exact (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hT).1).1).2
      rw [card_powersetCard,hcU,Nat.choose_succ_self_right]
def SpanBudget (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n))
    (t R ℓ:Nat):Prop :=
  ∀ T:Finset (Fin n),Disjoint S T→T.card < ℓ→FreeRows r w (S∪T) →
    (closureRows r w (S∪T)).card + R≤S.card + T.card + t
theorem supports_lower (hS:FreeRows r w S) (hd:Disjoint S A)
    (hk:S.card + ℓ≤k) (hc:SpanBudget r w S t R ℓ)
    {x:Fin k→K} (hx:x∈candidates r w (shortened r w S) A y t) :
    R.choose ℓ≤((extensions r w S A ℓ).filter
      fun T => ∀ i∈T,r (w i) x=y i).card:=by
  let B:=A.filter fun i => r (w i) x=y i
  have hBA:B ⊆ A:=filter_subset _ _
  have hSB:=Disjoint.mono_right hBA hd
  refine le_trans (b:=(extensions r w S B ℓ).card)
    (extensions_lower hS hSB hk ?_) (card_le_card ?_)
  · intro T hT ht hF
    have hh:=hc T (Disjoint.mono_right hT hSB) ht hF
    let F:=closureRows r w (S∪T)
    have hs:S∪(B∩F) ⊆ F :=
      union_subset (subset_trans subset_union_left (subset_closureRows _ _ _)) inter_subset_right
    have hi:=card_le_card hs
    rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_left hSB)] at hi
    have hb:t≤B.card:=(mem_filter.mp hx).2.2
    have hi':=card_sdiff_add_card_inter B F
    change F.card + _≤_ at hh
    change _≤(B \ F).card
    lia
  · intro T hT
    obtain ⟨hTB,hTc⟩:=mem_powersetCard.mp (mem_filter.mp hT).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hTB.trans hBA,hTc⟩,
      (mem_filter.mp hT).2⟩,fun i hi => (mem_filter.mp (hTB hi)).2⟩
theorem spanBudget_of_distance {δ:Nat} (hk:S.card + ℓ≤k) (hn:k+δ≤n)
    (hw : ∀ x:Fin k→K,x≠0→(univ.filter fun i => r (w i) x=0).card < k+δ)
    (ht:R+δ≤t):SpanBudget r w S t R ℓ:=by
  intro T hd hT _
  have hs:=card_union_of_disjoint hd
  have h:=closureRows_le_of_distance (S:=S∪T) (by lia) hn hw
  lia
end
end Quad.Tasks.Inner
end SourceQuadTaskLastSupport
section SourceQuadTaskLastCount
namespace Quad.Tasks.Inner
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n:Nat}
open Exposure
variable {r:Row Digest K k} {w:Fin n→Digest} {A S T:Finset (Fin n)}
  {y:Fin n→K} {t R ℓ m U J:Nat}
theorem candidates_mul_le (hS:FreeRows r w S) (hd:Disjoint S A)
    (hk:S.card + ℓ≤k) (hc:SpanBudget r w S t R ℓ) (hJ:A.card≤J)
    {b:Nat} (hb : ∀ T∈extensions r w S A ℓ,
      ((candidates r w (shortened r w S) A y t).filter
        fun x => ∀ i∈T,r (w i) x=y i).card≤b) :
    (candidates r w (shortened r w S) A y t).card * R.choose ℓ≤J.choose ℓ * b:=by
  refine (count_incidence (fun x T => ∀ i∈T,r (w i) x=y i)
    (fun _ hx => supports_lower hS hd hk hc hx) hb).trans ?_
  apply Nat.mul_le_mul_right
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ hJ
def common (r:Row Digest K k) (w:Fin n→Digest) (S A T:Finset (Fin n))
    (y:Fin n→K) (t:Nat) :=
  (candidates r w (shortened r w S) A y t).filter fun x => ∀ i∈T,r (w i) x=y i
theorem common_sub {x z:Fin k→K} (hx:x∈common r w S A T y t)
    (hz:z∈common r w S A T y t):x-z∈shortened r w (S∪T):=by
  refine mem_shortened.mpr ?_
  intro i hi
  rw [map_sub]
  rcases mem_union.mp hi with hi | hi
  · rw [mem_shortened.mp (mem_filter.mp (mem_filter.mp hx).1).2.1 _ hi,
      mem_shortened.mp (mem_filter.mp (mem_filter.mp hz).1).2.1 _ hi,sub_zero]
  rw [(mem_filter.mp hx).2 _ hi,(mem_filter.mp hz).2 _ hi,sub_self]
theorem candidates_by_rank (hS:FreeRows r w S) (hd:Disjoint S A)
    (hk:S.card + ℓ≤k) (hc:SpanBudget r w S t R ℓ) (hJ:A.card≤J) :
    (candidates r w (shortened r w S) A y t).card * R.choose ℓ ≤
      J.choose ℓ * (Fintype.card K)^(k-S.card-ℓ):=by
  refine candidates_mul_le hS hd hk hc hJ ?_
  intro T hT
  obtain ⟨hTA,hTc⟩:=mem_powersetCard.mp (mem_filter.mp hT).1
  have hF:=(mem_filter.mp hT).2
  have he:=hF.2
  rw [card_union_of_disjoint (Disjoint.mono_right hTA hd),hTc,← Nat.sub_sub] at he
  rw [← he]
  change (common r w S A T y t).card≤_
  by_cases h:(common r w S A T y t).Nonempty
  · obtain ⟨z,hz⟩:=h
    exact card_le_card_of_injOn (· - z)
      (fun _ hx => mem_filter.mpr ⟨mem_univ _,common_sub hx hz⟩)
      (fun _ _ _ _ h' => sub_left_inj.mp h')
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _
omit [Fintype K] in
theorem count_hits_subset {C:Finset (Fin k→K)} (hd:Disjoint S A)
    (hs:Safe r w S m U) (hc:C.card=m) (hC : ∀ x∈C,x∈shortened r w S) :
    ∑ x∈C,(A.filter fun i => r (w i) x=y i).card≤A.card + U:=by
  simp only [card_filter]
  rw [sum_comm]
  have ht:A ⊆ univ \ S:=fun _ hi =>
    mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd.symm hi⟩
  have he:A.card = ∑ _∈A,(1:Nat):=by simp
  have h₁ : ∑ i∈A,((hits r w y C i).card - 1)≤U :=
    (sum_le_sum_of_subset ht).trans (hs y C hc hC)
  refine le_trans ?_ (Nat.add_le_add_left h₁ _)
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← card_filter]
  unfold hits
  lia
theorem common_lt_of_safe (hd:Disjoint S A) (hTA:T ⊆ A)
    (hs:Safe r w (S∪T) m U) (ht:A.card - T.card + U < m * (t-T.card)) :
    (common r w S A T y t).card < m:=by
  by_contra! h
  obtain ⟨C,_,hC,hc⟩:=exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le m) h
  have hm:0 < m:=Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt ht)
  obtain ⟨z,hz⟩:=card_pos.mp (hc.symm ▸ hm:0 < C.card)
  let D:=C.image (· - z)
  let Y:=fun i => y i - r (w i) z
  have hD:D.card=m:=(card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)).trans hc
  have hsD : ∀ x∈D,x∈shortened r w (S∪T):=by
    intro x hx
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hx
    exact common_sub (hC hv) (hC hz)
  have hlow : ∀ x∈D,t-T.card≤((A \ T).filter fun i => r (w i) x=Y i).card:=by
    intro x hx
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hx
    let B:=A.filter fun i => r (w i) v=y i
    have hb:t≤B.card:=(mem_filter.mp (mem_filter.mp (hC hv)).1).2.2
    have hu:t-T.card≤(B \ T).card:=by
      rw [card_sdiff]
      have hi:(T∩B).card≤T.card:=card_le_card inter_subset_left
      lia
    refine hu.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hib,hit⟩:=mem_sdiff.mp hi
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hib).1,hit⟩,?_⟩
    rw [map_sub,(mem_filter.mp hib).2]
  have hrest:Disjoint (S∪T) (A \ T) :=
    disjoint_union_left.mpr ⟨Disjoint.mono_right sdiff_subset hd,disjoint_sdiff⟩
  have hh:=(sum_le_sum hlow).trans (count_hits_subset hrest hs hD hsD)
  rw [sum_const,smul_eq_mul,hD,card_sdiff_of_subset hTA] at hh
  exact ht.not_ge hh
theorem candidates_by_shortening (hS:FreeRows r w S) (hd:Disjoint S A)
    (hk:S.card + ℓ≤k) (hc:SpanBudget r w S t R ℓ) (hJ:A.card≤J)
    (hs : ∀ T ⊆ A,T.card=ℓ→FreeRows r w (S∪T)→Safe r w (S∪T) m U)
    (ht:J-ℓ+U < m*(t-ℓ)) :
    (candidates r w (shortened r w S) A y t).card * R.choose ℓ ≤
      J.choose ℓ * (m-1):=by
  refine candidates_mul_le hS hd hk hc hJ ?_
  intro T hT
  obtain ⟨hTA,hTc⟩:=mem_powersetCard.mp (mem_filter.mp hT).1
  have hh:=common_lt_of_safe (y:=y) (t:=t) hd hTA
    (hs T hTA hTc (mem_filter.mp hT).2) (by rw [hTc]; lia)
  change (common r w S A T y t).card≤_
  lia
end
end Quad.Tasks.Inner
end SourceQuadTaskLastCount
section SourceQuadTaskMiddle
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n m U units a b:Nat}
  {r:Row Digest K k} {w:Fin n→Digest} {S:Finset (Fin n)} {L:Line}
  {T:Table n k m U units a b}
def Holds (r:Row Digest K k) (w:Fin n→Digest) (L:Line) :=
  ∀ S:Finset (Fin n),S.card=L.s→FreeRows r w S →
    Safe r w S (L.m+1) L.total
theorem small_of_prices (hq:Fintype.card K=2^64) (i:Fin T.len)
    (hs:S.card=(T.line i).s) (hS:FreeRows r w S)
    (hd : ∀ A:Finset (Fin n),A.card < k→FreeRows r w A →
      (closureRows r w A).card≤A.card + T.defect A.card)
    (ih : ∀ j < i,Holds r w (T.line j)):Small (T.line i) r w S:=by
  intro J e hl hu he A hA hJ y
  obtain ⟨R,ℓ,hℓ,hk,hspan,hp⟩:=T.prices i J e hl hu he
  rw [← hs] at hk
  have hc:SpanBudget r w S ((T.line i).D-e) R ℓ:=by
    intro B hB hb hf
    have hh:=hd (S∪B) (by rw [card_union_of_disjoint hB]; lia) hf
    rw [card_union_of_disjoint hB] at hh
    have hd':=hspan B.card hb
    rw [← hs] at hd'
    lia
  have hR:=Nat.choose_pos hℓ
  rcases hp with hp | ⟨j,hj,hsize,ht,hp⟩
  · refine le_trans ((Nat.le_div_iff_mul_le hR).mpr ?_) hp
    rw [← hs,← hq]
    exact candidates_by_rank hS hA hk hc hJ
  refine le_trans ((Nat.le_div_iff_mul_le hR).mpr ?_) hp
  have hh:=candidates_by_shortening (y:=y) hS hA hk hc hJ (by
    intro B hb hb' hf
    apply ih j hj _ _ hf
    rw [card_union_of_disjoint (hA.mono_right hb),hs,hb',hsize]) ht
  rw [Nat.add_sub_cancel] at hh
  exact hh
omit [Fintype K] in
theorem safe_one:Safe r w S 1 U:=by
  intro y C hc _
  have he:mass r w S y C=0:=by
    apply sum_eq_zero
    intro i _
    exact Nat.sub_eq_zero_of_le ((card_le_card (filter_subset _ _)).trans_eq hc)
  rw [he]
  exact Nat.zero_le _
theorem induction_step (hq:Fintype.card K=2^64) (i:Fin T.len)
    (hd : ∀ A:Finset (Fin n),A.card < k→FreeRows r w A →
      (closureRows r w A).card≤A.card + T.defect A.card)
    (hc : ∀ S:Finset (Fin n),S.card=(T.line i).s→FreeRows r w S →
        PairSafe r w S ((T.line i).m+1) (T.line i).cap)
    (hw:w∉bad (T.line i) r n) (ih : ∀ j < i,Holds r w (T.line j)) :
    Holds r w (T.line i):=by
  intro S hs hS
  refine step (T.positive i) ?_ (hc S hs hS) (small_of_prices hq i hs hS hd ih) ?_
  · rcases T.previous i with h | ⟨j,hj,hsize,hm,hU⟩
    · rw [h]
      exact safe_one
    rw [← hm]
    exact fun y C hC hX => (ih j hj S (hs.trans hsize.symm) hS y C hC hX).trans hU
  exact fun h => hw (mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,h⟩)
theorem estimate (hq:Fintype.card K=2^64) (hr:Rate r a b) (hb:0 < b)
    (T:Table n k m U units a b) (hbase:Basis r T):ScalarEstimate r n m U units:=by
  obtain ⟨E,hE,hbase⟩:=hbase
  let F:=fun i => bad (T.line i) r n
  refine ⟨E∪univ.biUnion F,?_,?_⟩
  · have h:(univ.biUnion F).card * 2^197 ≤
        (∑ i,(T.line i).charge) * Fintype.card (Fin n→Digest):=by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul,sum_mul]
      exact sum_le_sum fun i _ => bad_count hr hb (T.budget i)
    refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    rw [add_mul]
    refine (Nat.add_le_add hE h).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ T.cost
  intro w hw y C hC
  obtain ⟨hwE,hwF⟩:=not_or.mp (mt mem_union.mpr hw)
  obtain ⟨hd,hc⟩:=hbase w hwE
  have hi : ∀ i,Holds r w (T.line i):=by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      exact induction_step hq i hd (hc i)
        (fun h => hwF (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)) ih
  obtain ⟨i,hs,hm,hu⟩:=T.final
  have hf:=hi i ∅ hs.symm (free_empty r w) y C (hC.trans hm.symm)
    (fun x _ => mem_shortened.mpr (by simp))
  simpa only [mass,sdiff_empty,excess] using hf.trans hu
def numerator (k addr d:Nat):=(k-1)^8 * 2^64 + (2^addr)^8 * d
def denominator (addr:Nat):=2^64 * (2^addr)^8
abbrev MiddleTable :=
  Table (2^21) 4096 3368 41366763 101084 (numerator 4096 20 8) (denominator 20)
abbrev LastTable :=
  Table (2^20) 256 6160 5431661 94462 (numerator 256 16 3) (denominator 16)
theorem sampler_rate {addr d u:Nat} (val:Fin (2^64) ≃ K)
    (P:Parent K (2^addr) k) (t:Taps u d) {z:Nat}
    (e:Digest ≃ Block K (2^addr) u z) :
    Rate (row P t e) (numerator k addr d) (denominator addr):=by
  intro x hx
  have h:=zero_count P t e hx
  rw [card_field val,mul_assoc] at h
  exact h
theorem middle (P:Parameters K) (T:MiddleTable)
    (hb:Basis (middleRow P.middle P.val) T):MiddleEstimate P:=by
  exact estimate (card_field P.val) (sampler_rate P.val P.middle middleTaps (middleBlock P.val))
    (by decide) T hb
theorem last (P:Parameters K) (T:LastTable)
    (hb:Basis (lastRow P.last P.val) T):LastEstimate P:=by
  exact estimate (card_field P.val) (sampler_rate P.val P.last lastTaps (lastBlock P.val))
    (by decide) T hb
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddle
section SourceQuadTaskLastEvents
namespace Quad.Tasks.Inner
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n:Nat}
variable {S T:Finset (Fin n)} {r:Row Digest K k} {j u p:Nat}
def fixedEvent (S T:Finset (Fin n)) (z:S→Digest) (E:Finset Digest) :=
  Fintype.piFinset fun i => if h:i∈S then {z ⟨i,h⟩} else if i∈T then E else univ
theorem fixed_event_count {a b:Nat} (hd:Disjoint S T) (z:S→Digest)
    {E:Finset Digest} (hE:E.card * b≤a * Fintype.card Digest) :
    (fixedEvent S T z E).card * b^T.card * (Fintype.card Digest)^S.card ≤
      a^T.card * Fintype.card (Fin n→Digest):=by
  have he : ∀ (A:Finset (Fin n)) (c:Nat),(∏ i:Fin n,if i∈A then c else 1) =
      c^A.card:=fun A c => by rw [prod_ite_mem,univ_inter,prod_const]
  rw [fixedEvent,Fintype.card_piFinset,← he,← he,← he,Fintype.card_pi,← prod_mul_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  by_cases hi:i∈S
  · simp [hi,disjoint_left.mp hd hi]
  by_cases hj:i∈T
  · simpa [hi,hj] using hE
  simp [hi,hj]
def spanAt (r:Row Digest K k) (S T:Finset (Fin n)) :=
  univ.filter fun w:Fin n→Digest => T ⊆ closureRows r w S
theorem spanAt_count (hp:ZeroRate r p) (hk:S.card < k) (hd:Disjoint S T) :
    (spanAt r S T).card * (2^64)^T.card≤p^T.card * Fintype.card (Fin n→Digest):=by
  let fill:=fun (z:S→Digest) (i:Fin n) => if h:i∈S then z ⟨i,h⟩ else default
  choose x hx hn using fun z => shortened_nonzero r (fill z) hk
  let E:=fun z => univ.filter fun d => r d (x z)=0
  let F:=fun z => fixedEvent S T z (E z)
  have hs:spanAt r S T ⊆ univ.biUnion F:=by
    intro w hw
    let z:S→Digest:=fun i => w i
    have he:x z∈shortened r w S:=by
      refine mem_shortened.mpr fun i hi => ?_
      simpa only [fill,hi,dite_true,z] using mem_shortened.mp (hx z) i hi
    refine mem_biUnion.mpr ⟨z,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    by_cases hi:i∈S
    · simp [hi,z]
    by_cases hj:i∈T
    · simp only [hi,dite_false,hj,ite_true]
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((mem_filter.mp hw).2 hj)).2 _ he⟩
    simp [hi,hj]
  refine (Nat.mul_le_mul_right _ (card_le_card hs)).trans ?_
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α:=Digest)) S.card)
  rw [mul_assoc]
  refine (Setup.sum_bound _ _ _ (p^T.card * Fintype.card (Fin n→Digest)) (fun z _ => ?_)).trans_eq ?_
  · rw [← mul_assoc]
    exact fixed_event_count hd z (hp (x z) (hn z))
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,mul_comm]
def spanCost (n p j u:Nat) :=
  n.choose j * (n-j).choose u * p^u * 2^197≤(2^64)^u
def spanBad (r:Row Digest K k) (n j u:Nat) :=
  ((univ:Finset (Fin n)).powersetCard j).biUnion fun S =>
    (Sᶜ.powersetCard u).biUnion (spanAt r S)
theorem spanBad_count (hp:ZeroRate r p) (hj:j < k) (hc:spanCost n p j u) :
    (spanBad r n j u).card * 2^197≤Fintype.card (Fin n→Digest):=by
  have hs : ∀ S∈(univ:Finset (Fin n)).powersetCard j,
      ((Sᶜ.powersetCard u).biUnion (spanAt r S)).card * (2^64)^u ≤
        (n-j).choose u * (p^u * Fintype.card (Fin n→Digest)):=by
    intro S hS
    have hjS:=(mem_powersetCard.mp hS).2
    refine (Setup.sum_bound _ _ _ (p^u * Fintype.card (Fin n→Digest)) (fun T hT => ?_)).trans_eq ?_
    · obtain ⟨hTS,hTc⟩:=mem_powersetCard.mp hT
      rw [← hTc]
      exact spanAt_count hp (hjS.trans_lt hj)
        (disjoint_left.mpr fun _ hi ht => mem_compl.mp (hTS ht) hi)
    rw [card_powersetCard,card_compl,Fintype.card_fin,hjS]
  have h:=Setup.sum_bound _ _ _ _ hs
  rw [card_powersetCard,card_univ,Fintype.card_fin] at h
  apply Nat.le_of_mul_le_mul_right _ (by positivity:0 < (2^64)^u)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  calc
    _=n.choose j * (n-j).choose u * p^u * 2^197 * Fintype.card (Fin n→Digest):=by ac_rfl
    _≤_:=by rw [mul_comm (Fintype.card _)]; exact Nat.mul_le_mul_right _ hc
theorem span_good {w:Fin n→Digest} (hw:w∉spanBad r n S.card (u+1)) :
    (closureRows r w S).card≤S.card + u:=by
  by_contra! he
  have ht:u+1≤(closureRows r w S \ S).card:=by
    rw [card_sdiff_of_subset (subset_closureRows _ _ _)]
    lia
  obtain ⟨T,_,hT,hc⟩:=exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le _) ht
  apply hw
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
  refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨?_,hc⟩,
    mem_filter.mpr ⟨mem_univ _,hT.trans sdiff_subset⟩⟩
  exact fun _ hi => mem_compl.mpr (mem_sdiff.mp (hT hi)).2
theorem span_exception (hp:ZeroRate r p) (f:Nat→Nat)
    (hc : ∀ j < k,spanCost n p j (f j + 1)) :
    ∃ E:Finset (Fin n→Digest),E.card * 2^197≤k * Fintype.card (Fin n→Digest) ∧
      ∀ w∉E,∀ S:Finset (Fin n),S.card < k →
        (closureRows r w S).card≤S.card + f S.card:=by
  refine ⟨(range k).biUnion fun j => spanBad r n j (f j + 1),?_,?_⟩
  · refine (Setup.sum_bound _ _ _ _ (fun j hj =>
      spanBad_count hp (mem_range.mp hj) (hc j (mem_range.mp hj)))).trans_eq ?_
    rw [card_range]
  intro w hw S hS
  exact span_good fun h => hw (mem_biUnion.mpr ⟨S.card,mem_range.mpr hS,h⟩)
end
end Quad.Tasks.Inner
end SourceQuadTaskLastEvents
section SourceQuadTaskMiddlePairs
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n m a b:Nat}
  {r:Row Digest K k} {w:Fin n→Digest} {S T:Finset (Fin n)}
def colliders (r:Row Digest K k) (C:Finset (Fin k→K)) :=
  univ.filter fun d => ∃ x∈C,∃ y∈C,x≠y∧r d x=r d y
omit [Fintype K] in
theorem collider_count (hr:Rate r a b) (C:Finset (Fin k→K)) :
    (colliders r C).card * b≤C.card.choose 2 * (a * Fintype.card Digest):=by
  induction C using Finset.induction_on with
  | empty => simp [colliders]
  | @insert x C hx ih =>
    let E:=fun y => univ.filter fun d => r d (x-y)=0
    have hE:=Setup.sum_bound C E b (a * Fintype.card Digest) fun y hy =>
      hr _ (sub_ne_zero.mpr (fun h => hx (h.symm ▸ hy)))
    have hs:colliders r (insert x C) ⊆ C.biUnion E∪colliders r C:=by
      intro d hd
      obtain ⟨u,hu,v,hv,hne,he⟩:=(mem_filter.mp hd).2
      rcases mem_insert.mp hu with rfl | huC
      · have hv':=(mem_insert.mp hv).resolve_left hne.symm
        exact mem_union_left _ (mem_biUnion.mpr ⟨v,hv',
          mem_filter.mpr ⟨mem_univ _,by rw [map_sub,he,sub_self]⟩⟩)
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_left _ (mem_biUnion.mpr ⟨u,huC,
          mem_filter.mpr ⟨mem_univ _,by rw [map_sub,he,sub_self]⟩⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u,huC,v,hv,hne,he⟩)
    refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le _ _))).trans ?_
    rw [card_insert_of_notMem hx,Nat.choose_succ_succ' _ 1,Nat.choose_one_right,add_mul,add_mul]
    exact Nat.add_le_add hE ih
def fill (S:Finset (Fin n)) (z:S→Digest) (i:Fin n) :=
  if h:i∈S then z ⟨i,h⟩ else default
/-- For fixed values of the shortening rows, count each translated list
    through its nonzero part. No order of these remaining messages is needed. -/
def branches (r:Row Digest K k) (S T:Finset (Fin n)) (m:Nat) (z:S→Digest) :=
  if FreeRows r (fill S z) S then
    ((zeroMessages r (fill S z) S).powersetCard m).biUnion fun C =>
      fixedEvent S T z (colliders r (insert 0 C))
  else ∅
def collisions (r:Row Digest K k) (S T:Finset (Fin n)) (m:Nat) :=
  univ.biUnion (branches r S T m)
theorem collisions_count (hq:Fintype.card K=2^64) (hr:Rate r a b)
    (hd:Disjoint S T) (m:Nat) :
    (collisions r S T m).card * b^T.card ≤
      ((2^64)^(k-S.card))^m * (((m+1).choose 2*a)^T.card * Fintype.card (Fin n→Digest)):=by
  let B:=((m+1).choose 2*a)^T.card * Fintype.card (Fin n→Digest)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α:=Digest)) S.card)
  rw [mul_assoc]
  refine (Setup.sum_bound _ _ _ (((2^64)^(k-S.card))^m * B) ?_).trans_eq ?_
  · intro z _
    by_cases h:FreeRows r (fill S z) S
    · rw [branches,ite_eq_left h]
      refine (Setup.sum_bound _ _ _ B ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro C hC
        rw [← mul_assoc]
        apply fixed_event_count hd z
        refine (collider_count hr _).trans ?_
        rw [← mul_assoc]
        have hu:=(card_insert_le (0:Fin k→K) C).trans_eq
          (congrArg (· + 1) (mem_powersetCard.mp hC).2)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hu))
      rw [card_powersetCard,h.2,hq]
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
    simp [branches,h]
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,mul_comm]
theorem collision_member (hS:FreeRows r w S)
    {C:Finset (Fin k→K)} (hc:C.card=m+1) (hz : ∀ x∈C,x∈shortened r w S)
    (ht : ∀ i∈T,∃ x∈C,∃ y∈C,x≠y∧r (w i) x=r (w i) y) :
    w∈collisions r S T m:=by
  let z:S→Digest:=fun i => w i
  have he:zeroMessages r (fill S z) S=zeroMessages r w S:=by
    ext x
    rw [mem_zeroMessages,mem_zeroMessages]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [fill,hi,z]
  have hF:FreeRows r (fill S z) S:=⟨hS.1,(congrArg Finset.card he).trans hS.2⟩
  obtain ⟨v,hv⟩:=card_pos.mp (show 0 < C.card by lia)
  let D:=C.image (· - v)
  have h0:0∈D:=mem_image.mpr ⟨v,hv,sub_self _⟩
  have hd:D.card=m+1:=(card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)).trans hc
  refine mem_biUnion.mpr ⟨z,mem_univ _,?_⟩
  rw [branches,ite_eq_left hF,he]
  refine mem_biUnion.mpr ⟨D.erase 0,mem_powersetCard.mpr ⟨?_,by
    rw [card_erase_of_mem h0,hd,Nat.add_sub_cancel]⟩,?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_erase.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,(shortened r w S).sub_mem (hz _ hx) (hz _ hv)⟩
  rw [insert_erase h0]
  refine Fintype.mem_piFinset.mpr ?_
  intro i
  by_cases hi:i∈S
  · simp [hi,z]
  by_cases hj:i∈T
  · simp only [hi,dite_false,hj,ite_true]
    obtain ⟨x,hx,y,hy,hn,hxy⟩:=ht i hj
    exact mem_filter.mpr ⟨mem_univ _,x-v,mem_image_of_mem _ hx,y-v,mem_image_of_mem _ hy,
      (fun h => hn (sub_left_inj.mp h)),by rw [map_sub,map_sub,hxy]⟩
  simp [hi,hj]
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddlePairs
section SourceQuadTaskMiddleCaps
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K] {k n m U units a b:Nat}
  {r:Row Digest K k} {w:Fin n→Digest} {S T:Finset (Fin n)}
structure Test where
  s:Nat
  m:Nat
  cap:Nat
def Test.cost (R:Test) (n k a b:Nat) :=
  n.choose R.s * (n-R.s).choose (R.cap+1) * ((2^64)^(k-R.s))^R.m *
    ((R.m+1).choose 2 * a)^(R.cap+1) * 2^197≤b^(R.cap+1)
def Test.event (R:Test) (r:Row Digest K k) (n:Nat) :=
  ((univ:Finset (Fin n)).powersetCard R.s).biUnion fun S =>
    (Sᶜ.powersetCard (R.cap+1)).biUnion fun T => collisions r S T R.m
def pairSites (r:Row Digest K k) (w:Fin n→Digest) (S:Finset (Fin n))
    (C:Finset (Fin k→K)) :=
  (univ \ S).filter fun i => ∃ x∈C,∃ z∈C,x≠z∧r (w i) x=r (w i) z
def Test.good (R:Test) (r:Row Digest K k) (w:Fin n→Digest) :=
  ∀ S:Finset (Fin n),S.card=R.s→FreeRows r w S → ∀ C:Finset (Fin k→K),
    C.card=R.m+1→(∀ x∈C,x∈shortened r w S)→(pairSites r w S C).card≤R.cap
variable {R:Test} {C:Finset (Fin k→K)}
theorem Test.count (hq:Fintype.card K=2^64) (hr:Rate r a b) (hb:0 < b)
    (hc:R.cost n k a b) :
    (R.event r n).card * 2^197≤Fintype.card (Fin n→Digest):=by
  let B:=((2^64)^(k-R.s))^R.m *
    (((R.m+1).choose 2*a)^(R.cap+1) * Fintype.card (Fin n→Digest))
  have hs : ∀ S∈(univ:Finset (Fin n)).powersetCard R.s,
      ((Sᶜ.powersetCard (R.cap+1)).biUnion fun T => collisions r S T R.m).card *
        b^(R.cap+1)≤(n-R.s).choose (R.cap+1) * B:=by
    intro S hS
    have hsc:=(mem_powersetCard.mp hS).2
    refine (Setup.sum_bound _ _ _ B (fun T hT => ?_)).trans_eq ?_
    · obtain ⟨ht,he⟩:=mem_powersetCard.mp hT
      have hd:Disjoint S T:=disjoint_left.mpr fun _ hi hj => mem_compl.mp (ht hj) hi
      have h:=collisions_count hq hr hd R.m
      rw [he,hsc] at h
      exact h
    rw [card_powersetCard,card_compl,Fintype.card_fin,hsc]
  have h:=Setup.sum_bound _ _ _ _ hs
  rw [card_powersetCard,card_univ,Fintype.card_fin] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb (R.cap+1))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  calc
    _=n.choose R.s * (n-R.s).choose (R.cap+1) * ((2^64)^(k-R.s))^R.m *
        ((R.m+1).choose 2 * a)^(R.cap+1) * 2^197 * Fintype.card (Fin n→Digest):=by
      dsimp [B]; ac_rfl
    _≤_:=by rw [mul_comm (Fintype.card _)]; exact Nat.mul_le_mul_right _ hc
theorem Test.good_of_notMem (hw:w∉R.event r n):R.good r w:=by
  intro S hs hS C hC hz
  by_contra! h
  obtain ⟨T,_,ht,hT⟩:=exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le _) h
  apply hw
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,?_⟩
  refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨?_,hT⟩,collision_member hS hC hz ?_⟩
  · exact fun _ hi => mem_compl.mpr (mem_sdiff.mp (mem_filter.mp (ht hi)).1).2
  exact fun _ hi => (mem_filter.mp (ht hi)).2
omit [Fintype K] in
theorem full_pair (hC:2≤C.card) (hz : ∀ x∈C,x∈shortened r w S) :
    (pairSites r w S C).card + S.card≤(pairSites r w ∅ C).card:=by
  obtain ⟨x,hx⟩:=card_pos.mp (show 0 < C.card by lia)
  obtain ⟨y,hy⟩:=card_pos.mp (show 0 < (C.erase x).card by rw [card_erase_of_mem hx]; lia)
  obtain ⟨hn,hy⟩:=mem_erase.mp hy
  have hd:Disjoint (pairSites r w S C) S :=
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).2
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨by simp,?_⟩
  rcases mem_union.mp hi with h | h
  · exact (mem_filter.mp h).2
  exact ⟨x,hx,y,hy,hn.symm,(mem_shortened.mp (hz _ hx) i h).trans
    (mem_shortened.mp (hz _ hy) i h).symm⟩
structure PairTable (P:Table n k m U units a b) (δ:Nat) where
  len:Nat
  test:Fin len→Test
  prices : ∀ j,(test j).cost n k a b
  budget:k + len≤P.base
  distance : ∃ j,(test j).s=0∧(test j).m=1∧(test j).cap < k + δ
  covers : ∀ i u,2≤u→u≤(P.line i).m+1 →
    n - (P.line i).s≤(P.line i).cap u ∨
    ∃ j,(test j).m+1=u∧((test j).s=(P.line i).s∨(test j).s=0) ∧
       (test j).cap + (test j).s≤(P.line i).cap u + (P.line i).s
variable {P:Table n k m U units a b} {δ:Nat} {Q:PairTable P δ}
theorem PairTable.safe (hg : ∀ j,(Q.test j).good r w) (i:Fin P.len)
    (hs:S.card=(P.line i).s) (hS:FreeRows r w S) :
    PairSafe r w S ((P.line i).m+1) (P.line i).cap:=by
  intro C hC hz
  change (pairSites r w S C).card≤_
  by_cases hu:2≤C.card
  · rcases Q.covers i C.card hu hC with h | ⟨j,hj,hsj,hcap⟩
    · refine (card_le_card (filter_subset _ _)).trans (le_trans ?_ h)
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs]
    rcases hsj with he | he
    · exact (hg j S (hs.trans he.symm) hS C hj.symm hz).trans (by lia)
    have hfull:=hg j ∅ he.symm (free_empty r w) C hj.symm
      (fun _ _ => mem_shortened.mpr (by simp))
    have h:=(full_pair hu hz).trans hfull
    lia
  have he:pairSites r w S C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨x,hx,y,hy,hn,_⟩:=(mem_filter.mp hi).2
    exact hn (card_le_one.mp (by lia:C.card≤1) x hx y hy)
  rw [he,card_empty]
  exact Nat.zero_le _
theorem PairTable.zeros (hg : ∀ j,(Q.test j).good r w) (x:Fin k→K) (hx:x≠0) :
    (univ.filter fun i => r (w i) x=0).card < k+δ:=by
  obtain ⟨j,hs,hm,hc⟩:=Q.distance
  have hh:=hg j ∅ hs.symm (free_empty r w) {x,0} (by simp [hx,hm])
    (fun _ _ => mem_shortened.mpr (by simp))
  refine lt_of_le_of_lt (le_trans (card_le_card ?_) hh) hc
  intro i hi
  exact mem_filter.mpr ⟨by simp,x,by simp,0,by simp,hx,
    ((mem_filter.mp hi).2.trans (map_zero _).symm)⟩
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddleCaps
section SourceQuadTaskLastArithmetic
namespace Quad.Tasks.Inner
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
theorem factorial_line {M C:Nat} (hm:0 < M)
    (h:M^M≤M.factorial * C) (j:Nat):M^j≤j.factorial * C:=by
  rcases le_total j M with hj|hj
  · refine Nat.decreasingInduction' (motive:=fun i => M^i≤ i.factorial * C) ?_ hj h
    intro i hi _ ih
    rw [pow_succ,Nat.factorial_succ,mul_assoc,mul_comm (M^i)] at ih
    exact Nat.le_of_mul_le_mul_left (ih.trans (Nat.mul_le_mul_right _ hi)) hm
  induction j,hj using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    rw [pow_succ,Nat.factorial_succ,mul_assoc,mul_comm (M^i)]
    exact Nat.mul_le_mul (by lia) ih
theorem choose_line {h c L:Nat} (hc:c≤h)
    (hl:(2^c)^(2^c)≤(2^c).factorial * 2^L) (j:Nat) :
    (2^h).choose j≤2^((h-c)*j+L):=by
  have hh:=Nat.mul_le_mul_right ((2^h).choose j) (factorial_line (by positivity) hl j)
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0 < (2^c)^j)
  refine hh.trans ?_
  rw [mul_right_comm,← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)).trans_eq ?_
  rw [pow_add,pow_mul 2 (h-c),← mul_assoc,← mul_pow,← pow_add,Nat.add_sub_of_le hc]
theorem spanCost_of_lines {h p P j u X Y:Nat} (hp:p^4≤2^P)
    (hx:(2^h).choose j≤2^X) (hy:(2^h).choose u≤2^Y)
    (he:(X+Y+197)*4 + P*u≤256*u):spanCost (2^h) p j u:=by
  have ha:=Nat.mul_le_mul hx ((Nat.choose_le_choose u (Nat.sub_le (2^h) j)).trans hy)
  have hb:=Nat.mul_le_mul_right (2^197) ha
  have hc:=Nat.mul_le_mul (Nat.pow_le_pow_left hb 4) (Nat.pow_le_pow_left hp u)
  unfold spanCost
  apply (Nat.pow_le_pow_iff_left (by decide:4≠0)).mp
  rw [mul_right_comm _ (p^u),mul_pow _ (p^u),pow_right_comm p]
  refine hc.trans ?_
  rw [← pow_add,← pow_add,← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (he.trans_eq (by ring))
theorem last_spanCost (j:Nat):spanCost (2^20) 4 j (5+38*j/100+1):=by
  have hh:=choose_line (h:=20) (c:=3) (L:=9) (by decide) (by decide +kernel)
  exact spanCost_of_lines (P:=8) (by decide) (hh _) (hh _) (by lia)
theorem middle_spanCost (j:Nat):spanCost (2^21) 9 j (8+33*j/100+1):=by
  have hh:=choose_line (h:=21) (c:=6) (L:=89) (by decide) (by decide +kernel)
  have hg:=choose_line (h:=21) (c:=5) (L:=43) (by decide) (by decide +kernel)
  by_cases hj:j≤100
  · exact spanCost_of_lines (P:=13) (by decide) (hh _) (hg _) (by lia)
  exact spanCost_of_lines (P:=13) (by decide) (hh _) (hh _) (by lia)
end Quad.Tasks.Inner
end SourceQuadTaskLastArithmetic
end

-- QuadPairReplayBatch.lean
section
section SourceQuadTaskMiddleEnd
namespace Quad.Tasks.Inner.Exposure
open Finset RecursionFast
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
  {k n m U units a b p δ:Nat} {r:Row Digest K k} {P:Table n k m U units a b}
theorem basis_of_pairs (hq:Fintype.card K=2^64)
    (hr:Rate r a b) (hb:0 < b) (hp:ZeroRate r p)
    (hn:k + δ≤n) (Q:PairTable P δ)
    (f:Nat→Nat) (hc : ∀ j < k,spanCost n p j (f j + 1))
    (hd : ∀ j < k,min δ (f j)≤P.defect j):Basis r P:=by
  obtain ⟨E,hE,hs⟩:=span_exception hp f hc
  let F:=fun j => (Q.test j).event r n
  refine ⟨E∪univ.biUnion F,?_,?_⟩
  · have hF:(univ.biUnion F).card * 2^197≤Q.len * Fintype.card (Fin n→Digest):=by
      refine (Setup.sum_bound _ _ _ _ (fun j _ => Test.count hq hr hb (Q.prices j))).trans_eq ?_
      rw [card_univ,Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    rw [add_mul]
    refine (Nat.add_le_add hE hF).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ Q.budget
  intro w hw
  obtain ⟨hwE,hwF⟩:=not_or.mp (mt mem_union.mpr hw)
  have hg : ∀ j,(Q.test j).good r w:=fun j =>
    Test.good_of_notMem fun h => hwF (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  refine ⟨?_,fun i _ hi => PairTable.safe hg i hi⟩
  intro A ha _
  have h₁:=hs w hwE A ha
  have h₂:=closureRows_le_of_distance ha hn (PairTable.zeros hg)
  exact le_trans (by lia:(closureRows r w A).card≤A.card + min δ (f A.card))
    (Nat.add_le_add_left (hd _ ha) _)
def MiddleReplay:Prop :=
  ∃ T:MiddleTable,Nonempty (PairTable T 1076) ∧
    ∀ j < 4096,min 1076 (8 + 33*j/100)≤T.defect j
def LastReplay:Prop :=
  ∃ T:LastTable,Nonempty (PairTable T 83) ∧
    ∀ j < 256,min 83 (5 + 38*j/100)≤T.defect j
theorem middle_of_replay (P:Parameters K) (h:MiddleReplay):MiddleEstimate P:=by
  obtain ⟨T,⟨Q⟩,hd⟩:=h
  exact middle P T (basis_of_pairs (card_field P.val)
    (sampler_rate P.val P.middle middleTaps (middleBlock P.val)) (by decide)
    (middle_rate P.middle P.val) (by decide) Q (fun j => 8+33*j/100)
    (fun j _ => middle_spanCost j) hd)
theorem last_of_replay (P:Parameters K) (h:LastReplay):LastEstimate P:=by
  obtain ⟨T,⟨Q⟩,hd⟩:=h
  exact last P T (basis_of_pairs (card_field P.val)
    (sampler_rate P.val P.last lastTaps (lastBlock P.val)) (by decide)
    (last_rate P.last P.val) (by decide) Q (fun j => 5+38*j/100)
    (fun j _ => last_spanCost j) hd)
end
end Quad.Tasks.Inner.Exposure
end SourceQuadTaskMiddleEnd
section SourceQuadMiddleReplay
namespace Quad.Tasks.Inner.Exposure
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
theorem Test.cost_of_choose_bound {R:Test} {n k a b c:Nat}
    (h:(n-R.s).choose (R.cap+1)≤c)
    (hu:n.choose R.s * c * ((2^64)^(k-R.s))^R.m *
      ((R.m+1).choose 2 * a)^(R.cap+1) * 2^197≤b^(R.cap+1)) :
    R.cost n k a b :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ h)))).trans hu
theorem Test.distance_of_cost {n k c addr d p:Nat} (hc:Inner.cost n k (c+1) p)
    (hp:numerator k addr d≤p * (2^addr)^8) :
    (Test.mk 0 1 c).cost n k (numerator k addr d) (denominator addr):=by
  simp only [Test.cost,Nat.choose_zero_right,one_mul,Nat.sub_zero,pow_one,denominator,
    show (1+1:Nat).choose 2=1 by decide]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))).trans ?_
  rw [mul_pow,mul_pow,← mul_assoc,mul_right_comm _ _ (2^197),mul_right_comm _ ((2^64)^k)]
  exact Nat.mul_le_mul_right _ hc
theorem middle_distance_cost :
    (Test.mk 0 1 5171).cost (2^21) 4096 (numerator 4096 20 8) (denominator 20) :=
  Test.distance_of_cost middle_cost (by decide)
variable {n m:Nat}
private theorem degree_product (p:Plan n m) (d:Fin (m+1)→Nat) :
    (∏ j,d j ^ degree p j) = ∏ i∈sites p,(d (p i).1 * d (p i).2):=by
  have he (j:Fin (m+1)):d j ^ degree p j =
      ∏ i∈sites p,if (p i).1=j∨(p i).2=j then d j else 1:=by
    rw [← prod_filter,prod_const]
    rfl
  simp_rw [he]
  rw [prod_comm]
  refine prod_congr rfl fun i hi => ?_
  rw [← prod_filter]
  have hp:(univ.filter fun j => (p i).1=j∨(p i).2=j) =
      {(p i).1,(p i).2}:=by ext j; simp [eq_comm]
  rw [hp,prod_pair (mem_filter.mp hi).2.ne]
theorem degree_sum (p:Plan n m) :
    ∑ j,degree p j=2 * (sites p).card:=by
  have h:=degree_product p (fun _ => 2)
  rw [Finset.prod_pow_eq_pow_sum,prod_const,show (2:Nat)*2=2^2 by decide,← pow_mul] at h
  exact Nat.pow_right_injective (by decide:2≤2) h
private theorem sites_card_eq {p q:Plan n m} (h:degree p=degree q) :
    (sites p).card=(sites q).card:=by
  apply Nat.eq_of_mul_eq_mul_left (by decide:0 < 2)
  rw [← degree_sum,← degree_sum,h]
private def pairWeight (d:Fin (m+1)→Nat) (v:Fin (m+1) × Fin (m+1)) :=
  if v.1 < v.2 then d v.1 * d v.2 else 0
private theorem double_pair (d:Fin (m+1)→Nat) :
    (∑ v,pairWeight d v) * (2*(m+1))≤(∑ j,d j)^2 * m:=by
  have hp:2 * (∑ v,pairWeight d v) + ∑ j,d j ^ 2=(∑ j,d j)^2:=by
    rw [two_mul,Fintype.sum_prod_type]
    conv_lhs => lhs; rhs; rw [sum_comm]
    rw [← sum_add_distrib,← sum_add_distrib,pow_two,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have he:d i ^ 2 = ∑ j,if i=j then d j ^ 2 else 0:=by simp
    rw [← sum_add_distrib,he,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [pairWeight,h,h.not_gt,h.ne]
    · subst j; simp [pairWeight,pow_two]
    · simp [pairWeight,h,h.not_gt,h.ne.symm,mul_comm]
  have h:(∑ j,d j)^2≤(m+1) * ∑ j,d j ^ 2:=by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) d
  apply Nat.le_of_add_le_add_right (b:=(∑ j,d j)^2)
  refine (Nat.add_le_add_left h _).trans_eq ?_
  rw [← hp]
  ring
private theorem simple_pair (d:Fin (m+1)→Nat) :
    (∑ v,pairWeight d v) * (2*1)≤(∑ j,d j)^2 * 1:=by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
  rw [mul_one,mul_one,mul_assoc]
  exact (double_pair d).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
private def siteWeight (S:Finset (Fin n)) (d:Fin (m+1)→Nat) (i:Fin n)
    (v:Fin (m+1) × Fin (m+1)) :=
  if i∈S then pairWeight d v else if v=(0,0) then 1 else 0
private theorem siteWeight_total (S:Finset (Fin n)) (d:Fin (m+1)→Nat) :
    (∑ p:Plan n m,∏ i,siteWeight S d i (p i))=(∑ v,pairWeight d v)^S.card:=by
  rw [← Fintype.prod_sum (siteWeight S d)]
  have h (i:Fin n):(∑ v,siteWeight S d i v) =
      if i∈S then ∑ v,pairWeight d v else 1:=by
    by_cases hi:i∈S <;> simp [siteWeight,hi]
  simp_rw [h]
  rw [prod_ite_mem,univ_inter,prod_const]
private theorem siteWeight_plan (p:Plan n m) (d:Fin (m+1)→Nat)
    (hu : ∀ i∉sites p,p i=(0,0)) :
    (∏ i,siteWeight (sites p) d i (p i)) = ∏ j,d j ^ degree p j:=by
  rw [degree_product]
  have h (i:Fin n):siteWeight (sites p) d i (p i) =
      if i∈sites p then d (p i).1 * d (p i).2 else 1:=by
    by_cases hi:i∈sites p
    · simp [siteWeight,hi,pairWeight,(mem_filter.mp hi).2]
    simp [siteWeight,hi,hu i hi]
  simp_rw [h]
  rw [prod_ite_mem,univ_inter]
private theorem constSum {α:Type} (A:Finset α) (w:Nat):A.card * w = ∑ _p∈A,w:=by
  simp
private theorem scaled_sites {u v:Nat}
    (hpair : ∀ d:Fin (m+1)→Nat,(∑ z,pairWeight d z) * (2*v)≤(∑ j,d j)^2 * u)
    (A:Finset (Plan n m)) (T:Finset (Fin n))
    (d:Fin (m+1)→Nat) (hd : ∑ j,d j=2*T.card)
    (h : ∀ p∈A,sites p=T∧(∀ i∉sites p,p i=(0,0))∧degree p=d) :
    A.card * (∏ j,d j ^ d j) * (2^T.card * v^T.card)≤(2*T.card)^(2*T.card) * u^T.card:=by
  have hc:A.card * (∏ j,d j ^ d j)≤(∑ v,pairWeight d v)^T.card:=by
    rw [← siteWeight_total,constSum]
    refine (sum_congr rfl ?_).le.trans (sum_le_sum_of_subset (subset_univ _))
    intro p hp
    obtain ⟨ht,hu,he⟩:=h p hp
    rw [← ht,siteWeight_plan p d hu,he]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [← mul_pow,← mul_pow,pow_mul _ 2 T.card,← mul_pow]
  exact Nat.pow_le_pow_left ((hpair d).trans_eq (by rw [hd])) _
theorem fixed_sites_count (A:Finset (Plan n m)) (T:Finset (Fin n))
    (d:Fin (m+1)→Nat) (hd : ∑ j,d j=2*T.card)
    (h : ∀ p∈A,sites p=T∧(∀ i∉sites p,p i=(0,0))∧degree p=d) :
    A.card * (∏ j,d j ^ d j) * 2^T.card≤(2*T.card)^(2*T.card):=by
  simpa using scaled_sites simple_pair A T d hd h
variable {L:Line} {S:Finset (Fin n)}
private theorem scaled_endpoint {u v:Nat}
    (hpair : ∀ d:Fin (L.m+1)→Nat,(∑ z,pairWeight d z) * (2*v)≤(∑ j,d j)^2 * u)
    (A:Finset (Plan n L.m)) (ha:A ⊆ plans L S)
    (q:Plan n L.m) (he : ∀ p∈A,degree p=degree q) :
    A.card * (∏ j,degree q j ^ degree q j) * (2^(sites q).card * v^(sites q).card) ≤
      (n-S.card).choose (sites q).card * ((2*(sites q).card)^(2*(sites q).card) * u^(sites q).card):=by
  let B:=Sᶜ.powersetCard (sites q).card
  have hs (p:Plan n L.m) (hp:p∈A):sites p∈B:=by
    apply mem_powersetCard.mpr
    constructor
    · exact fun _ hi => mem_compl.mpr fun hS =>
        disjoint_left.mp (mem_filter.mp (ha hp)).2.1 hS hi
    exact sites_card_eq (he p hp)
  have hB:B.card=(n-S.card).choose (sites q).card:=by simp [B,card_compl]
  rw [← hB,constSum B,mul_assoc,constSum,← sum_fiberwise_of_maps_to hs]
  refine sum_le_sum fun T hT => ?_
  have ht:=(mem_powersetCard.mp hT).2
  rw [← constSum,← mul_assoc,← ht]
  refine scaled_sites hpair _ T _ (by rw [degree_sum,ht]) ?_
  intro p hp
  obtain ⟨hp,hpT⟩:=mem_filter.mp hp
  exact ⟨hpT,(mem_filter.mp (ha hp)).2.2.1,he p hp⟩
theorem endpoint_count (A:Finset (Plan n L.m)) (ha:A ⊆ plans L S)
    (q:Plan n L.m) (he : ∀ p∈A,degree p=degree q) :
    A.card * (∏ j,degree q j ^ degree q j) * 2^(sites q).card ≤
      (n-S.card).choose (sites q).card * (2*(sites q).card)^(2*(sites q).card):=by
  simpa using scaled_endpoint simple_pair A ha q he
private def profile (p:Plan n m) (j:Fin (m+1)):Fin (n+1) :=
  ⟨degree p j,Nat.lt_succ_of_le (by
    simpa [degree] using card_le_univ ((sites p).filter fun i => (p i).1=j∨(p i).2=j))⟩
private theorem same_weight {p q:Plan n L.m} (h:degree p=degree q) (a b:Nat) :
    weight L a b p=weight L a b q:=by
  simp only [weight,size,h,sites_card_eq h]
private theorem budget_scaled {a b u v:Nat} (hv:0 < v)
    (hpair : ∀ d:Fin (L.m+1)→Nat,(∑ z,pairWeight d z) * (2*v)≤(∑ j,d j)^2 * u)
    (h : ∀ S:Finset (Fin n),S.card=L.s → ∀ p∈plans L S,
      let J:=(sites p).card
      (n+1)^(L.m+1) * (n.choose L.s * 2^197 * weight L a b p) *
        ((n-L.s).choose J * ((2*J)^(2*J) * u^J)) ≤
        L.charge * b^n * ((∏ j,degree p j ^ degree p j) * (2^J * v^J))) :
    Budget L n a b:=by
  intro S hs
  let C:=n.choose L.s * 2^197
  let K:=(n+1)^(L.m+1)
  let f:=fun p:Plan n L.m => C * weight L a b p
  rw [mul_right_comm,mul_sum,← sum_fiberwise _ profile]
  have hk:K=(univ:Finset (Fin (L.m+1)→Fin (n+1))).card:=by
    simp [K]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K by dsimp [K]; positivity)
  rw [mul_sum]
  conv_rhs => rw [hk,constSum]
  refine sum_le_sum fun d _ => ?_
  let A:=(plans L S).filter fun p => profile p=d
  change K * (∑ p∈A,f p)≤_
  rcases A.eq_empty_or_nonempty with he|⟨q,hq⟩
  · simp [he]
  have ha:A ⊆ plans L S:=filter_subset _ _
  have hd (p) (hp:p∈A):degree p=degree q:=by
    have eq:=(mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    exact funext fun j => congrArg Fin.val (congrFun eq j)
  have he:(∑ p∈A,f p)=A.card * f q:=by
    rw [constSum]
    exact sum_congr rfl fun p hp => congrArg (C * ·) (same_weight (hd p hp) a b)
  rw [he]
  let D:=(∏ j,degree q j ^ degree q j) * (2^(sites q).card * v^(sites q).card)
  have hD:0 < D:=by
    refine Nat.mul_pos (prod_pos fun j _ => ?_) (by positivity)
    by_cases hj:degree q j=0
    · simp [hj]
    exact pow_pos (Nat.pos_of_ne_zero hj) _
  have hc:=scaled_endpoint hpair A ha q hd
  rw [hs,mul_assoc] at hc
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    _=K * f q * (A.card * D):=by ac_rfl
    _≤_:=(Nat.mul_le_mul_left _ hc).trans (h S hs q (ha hq))
theorem budget_of_endpoint_bound {a b:Nat}
    (h : ∀ S:Finset (Fin n),S.card=L.s → ∀ p∈plans L S,
      let J:=(sites p).card
      (n+1)^(L.m+1) * (n.choose L.s * 2^197 * weight L a b p) *
        ((n-L.s).choose J * (2*J)^(2*J)) ≤
        L.charge * b^n * ((∏ j,degree p j ^ degree p j) * 2^J)) :
    Budget L n a b:=by
  apply budget_scaled (by decide:0 < 1) simple_pair
  intro S hs p hp
  simpa using h S hs p hp
theorem budget_of_sharp_endpoint {a b:Nat}
    (h : ∀ S:Finset (Fin n),S.card=L.s → ∀ p∈plans L S,
      let J:=(sites p).card
      (n+1)^(L.m+1) * (n.choose L.s * 2^197 * weight L a b p) *
        ((n-L.s).choose J * ((2*J)^(2*J) * L.m^J)) ≤
        L.charge * b^n * ((∏ j,degree p j ^ degree p j) * (2^J * (L.m+1)^J))) :
    Budget L n a b:=by
  exact budget_scaled (Nat.succ_pos _) double_pair h
theorem budget_of_inactive {a b:Nat} (h:L.U + L.cap (L.m+1) < L.m * L.D) :
    Budget L n a b:=by
  apply budget_of_endpoint_bound
  intro S _ p hp
  obtain ⟨_,_,hr,hl,_⟩:=(mem_filter.mp hp).2
  exact (h.not_ge (hl.trans (Nat.add_le_add_left hr.upper _))).elim
theorem Budget.of_uncharged {a b:Nat} (h:L.charge=0):Budget L n a b :=
  budget_of_inactive (by simpa [Line.charge] using h)
theorem rank_price {h J k ℓ:Nat} (hh:h≤64) (hJ:J≤2^h) (hℓ:ℓ≤k) :
    J.choose ℓ * (2^64)^(k-ℓ) / ℓ.choose ℓ≤2^(64*k-(64-h)*ℓ):=by
  have hc:J.choose ℓ≤(2^h)^ℓ:=by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans ((Nat.descFactorial_le_pow _ _).trans
      (Nat.pow_le_pow_left hJ _))
  rw [Nat.choose_self,Nat.div_one]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,Nat.sub_mul,Nat.mul_sub]
  have hk:=Nat.mul_le_mul_left 64 hℓ
  have hhℓ:=Nat.mul_le_mul_right ℓ hh
  exact Nat.pow_le_pow_right (by decide) (by lia)
variable {t:Nat} {line:Fin t→Line} {i:Fin t} {k:Nat} {defect:Nat→Nat}
theorem Prices.of_uncharged (h:(line i).charge=0):Prices line defect k i:=by
  intro J _ hl hu _
  simp [Line.charge] at h
  lia
theorem Prices.of_rank {h:Nat} (r:Nat→Nat) (hh:h≤64)
    (hr : ∀ t,(line i).s + r t≤k)
    (hd : ∀ t u,u < r t→defect ((line i).s+u) + r t≤t)
    (hc:(line i).cap ((line i).m+1)≤2^h)
    (hp : ∀ J e,(line i).m * (line i).D≤(line i).U + J →
      J≤(line i).cap ((line i).m+1)→e≤J →
      2^(64*(k-(line i).s)-(64-h)*r ((line i).D-e))≤(line i).bound J e) :
    Prices line defect k i:=by
  intro J e hl hu he
  refine ⟨_,_,le_rfl,hr _,hd _,.inl ?_⟩
  exact (rank_price hh (hu.trans hc) (Nat.le_sub_of_add_le' (hr _))).trans (hp J e hl hu he)
theorem middleRank_price {s J ℓ:Nat} (hJ:J≤2^21) (hℓ:s+ℓ≤4096) :
    J.choose ℓ * (2^64)^(4096-s-ℓ) / ℓ.choose ℓ≤2^(64*(4096-s)-43*ℓ) :=
  rank_price (by decide) hJ (Nat.le_sub_of_add_le' hℓ)
def middleDefect (j:Nat):=min 1076 (8 + 33*j/100)
theorem middle_rank_price (s t:Nat) (hs:s≤4096) (ht:t≤4096-s+1076) :
    let ℓ:=((t-(8+(33*s+99)/100))*100+132)/133
    s+ℓ≤4096 ∧ ∀ u < ℓ,middleDefect (s+u) + ℓ≤t:=by
  dsimp [middleDefect]
  constructor <;> lia
theorem middle_short_price (s t ℓ:Nat) (h:ℓ≤t - 1076) :
    ∀ u < ℓ,middleDefect (s+u) + (t-1076)≤t:=by
  unfold middleDefect
  lia
end
end Quad.Tasks.Inner.Exposure
end SourceQuadMiddleReplay
section SourceQuadPairReplay
namespace Quad.Tasks.Inner.Exposure.PairReplay
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
def shift (t j:Nat):=t / 128^j - 40
theorem shift_le (t j:Nat):shift t j * 128^j≤t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)
def low (x t:Nat):Nat→Bool
  | 0 => decide (2^t≤x)
  | j+1 =>
    let s:=shift t (j+1)
    low ((x / 2^s)^128) (t-s*128^(j+1)) j
def high (x t:Nat):Nat→Bool
  | 0 => decide (x≤2^t)
  | j+1 =>
    let s:=shift t (j+1)
    high ((x / 2^s+1)^128) (t-s*128^(j+1)) j
theorem low_bound {x t j:Nat} (hc:low x t j=true):2^t≤x^(128^j):=by
  induction j generalizing x t with
  | zero => simpa only [low,pow_zero,pow_one,decide_eq_true_eq] using hc
  | succ j ih =>
    rw [low] at hc
    have hh:=ih hc
    let s:=shift t (j+1)
    have h:2^s * (x / 2^s)≤x:=Nat.mul_div_le _ _
    have h':t=s*128^(j+1)+(t-s*128^(j+1)):=(Nat.add_sub_of_le (shift_le _ _)).symm
    rw [h',pow_add,pow_mul 2 s]
    refine (Nat.mul_le_mul_left _ hh).trans ?_
    rw [← pow_mul (x / _),← pow_succ',← mul_pow]
    exact Nat.pow_le_pow_left h _
theorem high_bound {x t j:Nat} (hc:high x t j=true):x^(128^j)≤2^t:=by
  induction j generalizing x t with
  | zero => simpa only [high,pow_zero,pow_one,decide_eq_true_eq] using hc
  | succ j ih =>
    rw [high] at hc
    have hh:=ih hc
    let s:=shift t (j+1)
    have h:x≤2^s * (x / 2^s+1):=(Nat.lt_mul_div_succ _ (by positivity)).le
    have h':t=s*128^(j+1)+(t-s*128^(j+1)):=(Nat.add_sub_of_le (shift_le _ _)).symm
    refine (Nat.pow_le_pow_left h _).trans ?_
    rw [h',pow_add 2,pow_mul 2 s,mul_pow]
    apply Nat.mul_le_mul_left
    rw [pow_succ',pow_mul]
    simpa only [s,pow_succ'] using hh
theorem entropy (n i:Nat) (hi:i≤n) :
    n.choose i * (i^i * (n-i)^(n-i))≤n^n:=by
  have h:=single_le_sum (s:=range (n+1))
    (f:=fun t => i^t * (n-i)^(n-t) * (n.choose t:Nat))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))
  simpa only [Nat.cast_id,Nat.add_sub_of_le hi,Nat.mul_comm (Nat.choose n i)]
    using h.trans_eq (add_pow i (n-i) n).symm
theorem three_entropy {n s t:Nat} (hs:s≤n) (ht:t≤n-s) :
    (n.choose s * (n-s).choose t) * (s^s * t^t * (n-s-t)^(n-s-t))≤n^n:=by
  refine le_trans ?_ (entropy n s hs)
  calc
    _=n.choose s * (s^s * ((n-s).choose t * (t^t * (n-s-t)^(n-s-t)))):=by ac_rfl
    _≤_:=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (entropy _ _ ht))
def D:=128^4
theorem self_power {x l:Nat} (hl:low (max 1 x) l 4=true):2^(l*x)≤(x^x)^D:=by
  by_cases hx:x=0
  · simp [hx]
  rw [max_eq_right (Nat.pos_of_ne_zero hx)] at hl
  rw [pow_mul,pow_right_comm x]
  exact Nat.pow_le_pow_left (low_bound hl) _
theorem denominator_bound {s t u i j l:Nat}
    (hs:low (max 1 s) i 4=true) (ht:low (max 1 t) j 4=true)
    (hu:low (max 1 u) l 4=true) :
    2^(i*s + j*t + l*u)≤(s^s * t^t * u^u)^D:=by
  rw [pow_add,pow_add,mul_pow,mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (self_power hs) (self_power ht)) (self_power hu)
-- Check the same four rounds using shifts instead of dividing by
-- powers of two. The scale factors are 128^4, 128^3, 128^2 and 128.
theorem shiftRight_div (a b:Nat): Nat.shiftRight a b = a / 2^b :=Nat.shiftRight_eq_div_pow _ _
private theorem ble_decide (a b : Nat) : Nat.ble a b=true ↔ decide (a ≤ b)=true := by
  rw [Nat.ble_eq, decide_eq_true_eq]
def testLow (x t:Nat) : Bool :=
  let s4:=Nat.sub (Nat.div t 268435456) 40
  let t4:=Nat.sub t (Nat.mul s4 268435456)
  let x4:=Nat.pow (Nat.shiftRight x s4) 128
  let s3:=Nat.sub (Nat.div t4 2097152) 40
  let t3:=Nat.sub t4 (Nat.mul s3 2097152)
  let x3:=Nat.pow (Nat.shiftRight x4 s3) 128
  let s2:=Nat.sub (Nat.div t3 16384) 40
  let t2:=Nat.sub t3 (Nat.mul s2 16384)
  let x2:=Nat.pow (Nat.shiftRight x3 s2) 128
  let s1:=Nat.sub (Nat.div t2 128) 40
  let t1:=Nat.sub t2 (Nat.mul s1 128)
  let x1:=Nat.pow (Nat.shiftRight x2 s1) 128
  Nat.ble (Nat.pow 2 t1) x1

theorem testLow_eq (x t:Nat) : testLow x t=true ↔ low x t 4=true:=by
  rw [low,low,low,low,low]
  simp only [testLow,shiftRight_div,shift]
  exact ble_decide _ _

def testHigh (x t:Nat) : Bool :=
  let s4:=Nat.sub (Nat.div t 268435456) 40
  let t4:=Nat.sub t (Nat.mul s4 268435456)
  let x4:=Nat.pow (Nat.add (Nat.shiftRight x s4) 1) 128
  let s3:=Nat.sub (Nat.div t4 2097152) 40
  let t3:=Nat.sub t4 (Nat.mul s3 2097152)
  let x3:=Nat.pow (Nat.add (Nat.shiftRight x4 s3) 1) 128
  let s2:=Nat.sub (Nat.div t3 16384) 40
  let t2:=Nat.sub t3 (Nat.mul s2 16384)
  let x2:=Nat.pow (Nat.add (Nat.shiftRight x3 s2) 1) 128
  let s1:=Nat.sub (Nat.div t2 128) 40
  let t1:=Nat.sub t2 (Nat.mul s1 128)
  let x1:=Nat.pow (Nat.add (Nat.shiftRight x2 s1) 1) 128
  Nat.ble x1 (Nat.pow 2 t1)

theorem testHigh_eq (x t:Nat) : testHigh x t=true ↔ high x t 4=true:=by
  rw [high,high,high,high,high]
  simp only [testHigh,shiftRight_div,shift]
  exact ble_decide _ _

def numerical (h e z s t u p i j l v:Nat):Bool :=
  testLow (max 1 s) i && testLow (max 1 t) j && testLow (max 1 u) l && testHigh p v &&
  Nat.ble (Nat.add (Nat.mul (Nat.add (Nat.mul h (Nat.pow 2 h)) e) D) (Nat.mul v t))
    (Nat.add (Nat.add (Nat.add (Nat.mul i s) (Nat.mul j t)) (Nat.mul l u))
       (Nat.mul (Nat.mul z t) D))
theorem numerical_sound {h e z s t u p i j l v:Nat}
    (hc:numerical h e z s t u p i j l v=true) :
    (2^h)^(2^h) * 2^e * p^t≤(s^s * t^t * u^u) * (2^z)^t:=by
  simp only [numerical,Bool.and_eq_true,testLow_eq,testHigh_eq,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨hs,ht⟩,hu⟩,hv⟩,hnum⟩:=hc
  apply (Nat.pow_le_pow_iff_left (by decide:D≠0)).mp
  rw [mul_pow,mul_pow,mul_pow (s^s * t^t * u^u),pow_right_comm p]
  have hp:=Nat.pow_le_pow_left (high_bound hv) t
  refine (Nat.mul_le_mul_left _ hp).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (denominator_bound hs ht hu))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add,
      ← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change (h*2^h+e)*D + v*t ≤ i*s + j*t + l*u + z*t*D at hnum
  rw [Nat.add_mul,Nat.mul_assoc h,Nat.mul_assoc z] at hnum
  exact hnum
theorem entropy_price {h e z s t p i j l v:Nat}
    (hs:s≤2^h) (ht:t≤2^h-s)
    (hc:numerical h e z s t (2^h-s-t) p i j l v=true) :
    ((2^h).choose s * (2^h-s).choose t) * 2^e * p^t≤(2^z)^t:=by
  have hpos (x:Nat):0 < x^x:=by
    by_cases hx:x=0
    · simp [hx]
    exact pow_pos (Nat.pos_of_ne_zero hx) _
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.mul_pos (hpos s) (hpos t)) (hpos (2^h-s-t)))
  refine le_trans ?_ (numerical_sound hc)
  rw [← mul_assoc,← mul_assoc,mul_comm (s^s * t^t * _)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (three_entropy hs ht))
def check (h k addr d s m c i j l v:Nat):Bool :=
  let n := Nat.pow 2 h
  let t := Nat.add c 1
  let u := Nat.sub (Nat.sub n s) t
  let e := Nat.add (Nat.mul (Nat.mul 64 (Nat.sub k s)) m) 197
  let z := Nat.add 64 (Nat.mul addr 8)
  let q := Nat.mul (Nat.div (Nat.mul (Nat.add m 1) m) 2) (numerator k addr d)
  Nat.ble s n && Nat.ble t (Nat.sub n s) && numerical h e z s t u q i j l v
theorem check_sound {h k addr d s m c i j l v:Nat} (hc:check h k addr d s m c i j l v=true) :
    (Test.mk s m c).cost (2^h) k (numerator k addr d) (denominator addr):=by
  simp only [check,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨hs,ht⟩,hp⟩:=hc
  have he:=entropy_price (h:=h) hs ht hp
  unfold Test.cost denominator
  simp only [Nat.choose_two_right,Nat.add_sub_cancel]
  rw [← pow_mul 2 addr,← pow_add 2 64,← pow_mul 2 64,← pow_mul 2 (64 * _),
    mul_right_comm _ _ (2^197),mul_assoc _ (2^(64 * _ * _)),← pow_add]
  exact he
end Quad.Tasks.Inner.Exposure.PairReplay
end SourceQuadPairReplay
section SourceQuadPairReplayBatch
namespace Quad.Tasks.Inner.Exposure.PairReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
structure Batch where
  s:Nat
  first:Nat
  count:Nat
  floor:Nat
  data:Nat
def radix:Nat:=2097152
def stride:Nat:=2^124
def series (s m x:Nat):Nat→List Test
  | 0 => []
  | r+1 => ⟨s,m,x % radix⟩ :: series s (m+1) (x / stride) r
def verify (h k addr d s i m x:Nat):Nat→Bool
  | 0 => true
  | r+1 => check h k addr d s m (Nat.mod x radix) i
      (Nat.mod (Nat.shiftRight x 21) 8589934592) (Nat.mod (Nat.shiftRight x 54) 8589934592)
      (Nat.mod (Nat.shiftRight x 87) 68719476736) &&
    verify h k addr d s i (Nat.add m 1) (Nat.shiftRight x 124) r
def Batch.tests (B:Batch):=series B.s B.first B.data B.count
def Batch.valid (h k addr d:Nat) (B:Batch) :=
  verify h k addr d B.s B.floor B.first B.data B.count
theorem series_sound {h k addr d s i m x r:Nat}
    (hc:verify h k addr d s i m x r=true) :
    ∀ R∈series s m x r,R.cost (2^h) k (numerator k addr d) (denominator addr):=by
  induction r generalizing m x with
  | zero => simp [series]
  | succ r ih =>
    rw [verify,Bool.and_eq_true,shiftRight_div,shiftRight_div,shiftRight_div,shiftRight_div] at hc
    intro R hR
    rw [series,List.mem_cons] at hR
    rcases hR with rfl | hR
    · exact check_sound hc.1
    exact ih hc.2 _ hR
theorem batches_sound {h k addr d:Nat} {Bs:List Batch}
    (hb:Bs.all (Batch.valid h k addr d)=true) :
    ∀ R∈Bs.flatMap Batch.tests,R.cost (2^h) k (numerator k addr d) (denominator addr):=by
  intro R hR
  obtain ⟨B,hB,hR⟩:=List.mem_flatMap.mp hR
  exact series_sound (List.all_eq_true.mp hb B hB) R hR
theorem series_length (s m x r:Nat):(series s m x r).length=r:=by
  induction r generalizing m x with
  | zero => rfl
  | succ r ih => simp only [series,List.length_cons,ih]
structure Bundle (h k addr d:Nat) where
  blocks:List Batch
  checked:blocks.all (Batch.valid h k addr d)=true
variable {h k addr d:Nat} (L:List (Bundle h k addr d))
def catalogue:=(L.flatMap Bundle.blocks).flatMap Batch.tests
theorem catalogue_prices :
    ∀ R∈catalogue L,R.cost (2^h) k (numerator k addr d) (denominator addr):=by
  apply batches_sound
  refine List.all_eq_true.mpr ?_
  intro B hB
  obtain ⟨A,_,hA⟩:=List.mem_flatMap.mp hB
  exact List.all_eq_true.mp A.checked B hA
theorem catalogue_length :
    (catalogue L).length=((L.flatMap Bundle.blocks).map Batch.count).sum:=by
  unfold catalogue
  rw [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun B _ => series_length _ _ _ _)
def entry {n:Nat} (hlen:(catalogue L).length=n) (j:Fin n) :=
  (catalogue L).get (j.cast hlen.symm)
theorem entry_price {n:Nat} (hlen:(catalogue L).length=n) (j:Fin n) :
    (entry L hlen j).cost (2^h) k (numerator k addr d) (denominator addr) :=
  catalogue_prices L _ (List.get_mem _ _)
end Quad.Tasks.Inner.Exposure.PairReplay
end SourceQuadPairReplayBatch
end
