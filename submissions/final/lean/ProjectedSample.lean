import ProjectedOuterZeros
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
/- The greedy-sampling proof and notation come from QuadTaskNumbers and
   QuadTaskHighState, prior profile 111680622. The new parameters change
   the sample, the affine obstruction, the credit and the tangent point.
   The credit calculation uses integer twentieths of a bit. -/
namespace Lvm6.ProjectedCode.Width25
open Finset Outer
open scoped Classical
noncomputable section
abbrev Scalar (H:Type):=Fin 65536→H
abbrev Label:=Fin 941
abbrev Row:=Fin 4194304
abbrev Table (H:Type):=Tape H 4194304
abbrev Domain (H:Type) [Field H]:=Rows H 4194304 65536
variable {H:Type} [Field H] [Fintype H] [DecidableEq H]
def scalarAgreements (P:Domain H) (u:Table H) (m:Scalar H) (y:Row→H) :=
  (univ.filter fun j => rows P u j m=y j).card
def failedList (P:Domain H):Finset (Table H) :=
  univ.filter fun u => ∃ (y:Row→H) (f:Label→Scalar H),
    Function.Injective f ∧ ∀ i,211977≤scalarAgreements P u (f i) y
def flat (f:Fin 37→Scalar H):Prop :=
  ∃ b:Scalar H,∃ v:Fin 24→Scalar H,∀ i,
    ∃ a:Fin 24→H,f i=b + ∑ j,a j • v j
def independent (f:Fin 25→Scalar H):Prop :=
  LinearIndependent H (fun i:Fin 24 => f i.succ - f 0)
def score (h:Nat):=553 * (h - 1) - if 2≤h then 105 else 0
def hits {n:Nat} {J:Type} [DecidableEq J] (R:Fin n→Finset J) (j:J) :=
  (univ.filter fun i => j∈R i).card
def matchSet {n:Nat} (P:Domain H) (u:Table H) (y:Row→H)
    (f:Fin n→Scalar H) (i:Fin n):=univ.filter fun j => rows P u j (f i)=y j
def lowRank (P:Domain H):Finset (Table H) :=
  univ.filter fun u => ∃ (y:Row→H) (f:Fin 37→Scalar H),
    Function.Injective f∧flat f∧3562384 < ∑ j,(hits (matchSet P u y f) j - 1)
def highScore (P:Domain H):Finset (Table H) :=
  univ.filter fun u => ∃ (y:Row→H) (f:Fin 25→Scalar H),
    independent f∧1062050071 ≤ ∑ j,score (hits (matchSet P u y f) j)
def sampleClaim (H:Type) [Field H]:Prop :=
  ∀ f:Label→Scalar H,Function.Injective f →
    (∀ s:Fin 37 ↪ Label,¬ flat (f ∘ s)) →
    ∀ R:Label→Finset Row,(∀ i,211977≤(R i).card) →
      ∃ s:Fin 25 ↪ Label,independent (f ∘ s) ∧
        1062050071 ≤ ∑ j,score (hits (R ∘ s) j)
theorem total_hits {J:Type} [Fintype J] [DecidableEq J] {n:Nat}
    (R:Fin n→Finset J) :
    (∑ i,(R i).card) = ∑ j:J,(univ.filter fun i => j∈R i).card:=by
  simp only [card_filter]
  rw [sum_comm (s:=(univ:Finset J))]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1
  ext
  simp
theorem excess {n m:Nat} (R:Fin n→Finset (Fin m)) (A:Nat) (h : ∀ i,A≤(R i).card) :
    n*A≤m + ∑ j,(hits R j - 1):=by
  have h₀:=sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,total_hits] at h₀
  have hh (a:Nat):a≤1 + (a - 1):=by omega
  have h₁:=sum_le_sum (s:=univ) (fun j _ => hh (hits R j))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h₁
  exact h₀.trans h₁
theorem spread (P:Domain H) (u:Table H) (hu:u∉lowRank P)
    (y:Row→H) (f:Label→Scalar H) (hf:Function.Injective f)
    (ha : ∀ i,211977≤scalarAgreements P u (f i) y)
    (s:Fin 37 ↪ Label) : ¬ flat (f ∘ s):=by
  intro h
  apply hu
  rw [lowRank,mem_filter_univ]
  refine ⟨y,f ∘ s,hf.comp s.injective,h,?_⟩
  have hs:=excess (matchSet P u y (f ∘ s)) 211977 (fun i => ha (s i))
  exact (show ∀ b:Nat,37 * 211977≤4194304 + b→3562384 < b by omega) _ hs
theorem subset_split {A:Type} [Fintype A] [DecidableEq A] {p q:A→Prop}
    [DecidablePred p] [DecidablePred q] (S:Finset A)
    (h : ∀ a,a∉S→p a→q a):univ.filter p ⊆ S∪univ.filter q:=by
  intro a ha
  rw [mem_filter_univ] at ha
  rw [mem_union,mem_filter_univ]
  exact or_iff_not_imp_left.mpr fun hn => h a hn ha
theorem split_list (P:Domain H) (h:sampleClaim H) :
    failedList P ⊆ lowRank P∪highScore P:=by
  unfold failedList highScore
  refine subset_split _ (fun u hl hu => hu.elim fun y hy => hy.elim fun f hf => ?_)
  have he:=h f hf.1 (spread P u hl y f hf.1 hf.2) (matchSet P u y f) hf.2
  exact he.elim fun s hs => ⟨y,f ∘ s,hs⟩
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
private theorem quotient (n k:Nat) :
    n.choose k=n.descFactorial k / k.factorial:=by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
theorem score_arithmetic :
    1062050071 * Nat.choose 930 25 + 658 * 4194304 * Nat.choose 930 25 ≤
      553 * (25 * 211977) * Nat.choose 930 25 +
      (4194304 - (941 * 211977 - 4194304 * 47)) *
        (658 * Nat.choose 883 25 + 105 * 47 * Nat.choose 883 24) +
      (941 * 211977 - 4194304 * 47) *
        (658 * Nat.choose 882 25 + 105 * 48 * Nat.choose 882 24):=by
  simp only [quotient]
  decide +kernel
end
end Lvm6.ProjectedCode.Width25
section SourceQuadTaskSampleSpan
namespace Lvm6.ProjectedCode.Width25.Sample
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat}
def inside (f:Label→Scalar H) (b:Scalar H) (v:Fin k→Scalar H):Finset Label :=
  univ.filter fun i => f i - b∈Submodule.span H (Set.range v)
theorem inside_top (f:Label→Scalar H) (hs : ∀ s:Fin 37 ↪ Label,¬ flat (f ∘ s))
    (b:Scalar H) (v:Fin 24→Scalar H):(inside f b v).card≤36:=by
  by_contra! h
  have hc:Fintype.card (Fin 37)≤Fintype.card ↥(inside f b v):=by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact h
  obtain ⟨s⟩:=Function.Embedding.nonempty_of_card_le hc
  apply hs (s.trans (Function.Embedding.subtype _))
  refine ⟨b,v,?_⟩
  intro i
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun H).mp
    (mem_filter.mp (s i).property).2
  refine ⟨a,?_⟩
  rw [ha,add_comm,sub_add_cancel]
  rfl
theorem inside_extend (f:Label→Scalar H) (b:Scalar H) (v:Fin k→Scalar H)
    (x:Label) :
    insert x (inside f b v) ⊆ inside f b (Fin.cons (f x - b) v):=by
  intro y hy
  rw [inside,mem_filter_univ]
  rcases mem_insert.mp hy with rfl | hy
  · exact Submodule.subset_span ⟨0,Fin.cons_zero _ _⟩
  refine Submodule.span_mono ?_ (mem_filter.mp hy).2
  exact Set.range_subset_iff.mpr fun i => ⟨i.succ,Fin.cons_succ _ _ _⟩
theorem label_count:Fintype.card Label=941:=Fintype.card_fin _
theorem inside_bound (f:Label→Scalar H) (hs : ∀ s:Fin 37 ↪ Label,¬ flat (f ∘ s))
    (b:Scalar H) (hk:k≤24) (v:Fin k→Scalar H) :
    (inside f b v).card≤12 + k:=by
  induction hk using Nat.decreasingInduction with
  | self => exact inside_top f hs b v
  | of_succ k hk ih =>
    have h (x:Label):(insert x (inside f b v)).card≤12 + (k + 1) :=
      (card_le_card (inside_extend f b v x)).trans (ih _)
    have ht:(inside f b v).card < (univ:Finset Label).card:=by
      rw [card_univ,label_count]
      have ht:=(card_le_card (subset_insert (0:Label) (inside f b v))).trans (h 0)
      omega
    obtain ⟨x,_,hx⟩:=exists_mem_notMem_of_card_lt_card ht
    have he:=h x
    rw [card_insert_of_notMem hx] at he
    omega
theorem independent_cons (v:Fin k→Scalar H) (hv:LinearIndependent H v)
    (x:Scalar H) (hx:x∉Submodule.span H (Set.range v)) :
    LinearIndependent H (Fin.cons x v:Fin (k+1)→Scalar H):=by
  rw [Fintype.linearIndependent_iff] at *
  intro a ha
  rw [Fin.sum_univ_succ] at ha
  simp only [Fin.cons_zero,Fin.cons_succ] at ha
  have h:a 0=0:=by
    by_contra hn
    apply hx
    refine (Submodule.smul_mem_iff _ hn).mp ?_
    rw [eq_neg_of_add_eq_zero_left ha]
    exact Submodule.neg_mem _ ((Submodule.mem_span_range_iff_exists_fun H).mpr
      ⟨fun i => a i.succ,rfl⟩)
  rw [h,zero_smul,zero_add] at ha
  exact Fin.cases h (hv (fun i => a i.succ) ha)
def admissible (f:Label→Scalar H):{n:Nat}→(Fin n→Label)→Prop
  | 0,_ => True
  | n+1,s => LinearIndependent H (fun i:Fin n => f (s i.succ) - f (s 0))
def grow:{n:Nat}→(Fin n→Label)→Label→Fin (n+1)→Label
  | 0,_,x => fun _ => x
  | n+1,s,x => Fin.cons (s 0) (Fin.cons x (fun i:Fin n => s i.succ))
theorem injective {f:Label→Scalar H} {s:Fin k→Label}
    (hs:admissible f s):Function.Injective s:=by
  cases k with
  | zero => exact Function.injective_of_subsingleton _
  | succ k =>
    rw [admissible] at hs
    rw [← Fin.cons_self_tail s,Fin.cons_injective_iff]
    constructor
    · rintro ⟨i,hi⟩
      apply hs.ne_zero i
      change s i.succ=s 0 at hi
      rw [hi,sub_self]
    · intro i j he
      change s i.succ=s j.succ at he
      exact hs.injective (by rw [he])
theorem candidates (f:Label→Scalar H) (hf : ∀ s:Fin 37 ↪ Label,¬ flat (f ∘ s))
    {s:Fin k→Label} (hs:admissible f s) (hk:k < 25) :
    ∃ T:Finset Label,T.card=930 - k ∧
      ∀ x∈T,x∉Set.range s∧admissible f (grow s x):=by
  cases k with
  | zero =>
    obtain ⟨T,_,ht⟩:=exists_subset_card_eq (s:=(univ:Finset Label)) (n:=930)
      (by rw [card_univ,label_count]; decide)
    refine ⟨T,ht,fun x _ => ⟨?_,?_⟩⟩
    · rintro ⟨i,_⟩
      exact Fin.elim0 i
    · rw [admissible]
      exact linearIndependent_empty_type
  | succ k =>
    let b:=f (s 0)
    let v:=fun i:Fin k => f (s i.succ) - b
    have hc:930 - (k+1)≤(inside f b v)ᶜ.card:=by
      rw [card_compl,label_count]
      have:=inside_bound f hf b (by omega) v
      omega
    obtain ⟨T,hT,ht⟩:=exists_subset_card_eq hc
    refine ⟨T,ht,?_⟩
    intro x hx
    have hn:f x - b∉Submodule.span H (Set.range v):=fun h =>
      (mem_compl.mp (hT hx)) (mem_filter.mpr ⟨mem_univ _,h⟩)
    constructor
    · rintro ⟨i,rfl⟩
      apply hn
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [b]
      · exact Submodule.subset_span (Set.mem_range_self (f:=v) j)
    · rw [admissible] at hs ⊢
      have he:(fun i:Fin (k+1) => f (grow s x i.succ) - f (grow s x 0)) =
          Fin.cons (f x - b) v:=by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [grow,v,b]
      rw [he]
      exact independent_cons v hs _ hn
theorem hits_grow (R:Label→Finset Row) (s:Fin k→Label) (x:Label) (j:Row) :
    hits (R ∘ grow s x) j=if j∈R x then hits (R ∘ s) j + 1 else hits (R ∘ s) j:=by
  cases k with
  | zero => by_cases hj:j∈R x <;> simp [hits,grow,hj]
  | succ k =>
    unfold hits
    rw [card_filter,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [card_filter,Function.comp_apply,Fin.sum_univ_succ,grow,
      Fin.cons_zero,Fin.cons_succ]
    by_cases hj:j∈R x <;> simp only [hj,ite_true,ite_false] <;> omega
end
end Lvm6.ProjectedCode.Width25.Sample
end SourceQuadTaskSampleSpan
section SourceQuadTaskSampleCredit
namespace Lvm6.ProjectedCode.Width25.Sample
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def bonus:Nat→Nat
  | 0 => 658
  | 1 => 105
  | _+2 => 0
theorem bonus_mono (h:Nat):bonus (h+1)≤bonus h:=by
  match h with
  | 0 | 1 | _+2 => simp [bonus]
theorem score_eq (h:Nat):score h + 658=553 * h + bonus h:=by
  match h with
  | 0 | 1 | _+2 => simp only [score,bonus]; split <;> omega
def prev (n:Nat):Nat→Nat
  | 0 => 0
  | r+1 => n.choose r
def credit (n r h a:Nat):Nat :=
  bonus h * (n-a).choose r + bonus (h+1) * min a n * prev (n-a) r
theorem credit_end (n h a:Nat):credit n 0 h a=bonus h:=by
  simp [credit,prev]
theorem credit_hit (n r h a:Nat) :
    credit n r (h+1) a=bonus (h+1) * (n-a).choose r:=by
  simp [credit,bonus]
theorem hit_le_miss (n r h a:Nat) :
    credit n r (h+1) (a-1)≤credit n r h a:=by
  rw [credit_hit]
  cases r with
  | zero => simpa [credit_end] using bonus_mono h
  | succ r =>
    rw [credit,prev]
    by_cases he:a=0
    · subst a
      simp only [Nat.zero_sub,Nat.sub_zero,min_eq_left (Nat.zero_le _),mul_zero,
        zero_mul,add_zero]
      exact Nat.mul_le_mul_right _ (bonus_mono h)
    by_cases ha:a≤n
    · rw [show n - (a-1)=(n-a) + 1 by omega,Nat.choose_succ_succ',mul_add,add_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (bonus_mono h))
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
    · rw [show n - (a-1)=0 by omega,Nat.choose_zero_succ,mul_zero]
      exact Nat.zero_le _
theorem choose_decrease (d r:Nat) :
    (d-1).choose r * d=d.choose (r+1) * (r+1):=by
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.succ_sub_one,mul_comm]
    exact Nat.add_one_mul_choose_eq d r
theorem prev_decrease (d r:Nat):prev (d-1) r * d=d.choose r * r:=by
  cases r with
  | zero => simp [prev]
  | succ r => exact choose_decrease _ _
theorem credit_split (n r h a:Nat) :
    credit (n+1) (r+1) h a * (r+1) =
      credit n r h a * (n+1-a) + credit n r (h+1) (a-1) * min a (n+1):=by
  rw [credit_hit,credit,credit,prev]
  have he:n-a=n+1-a-1:=by omega
  rw [he,add_mul,add_mul,mul_assoc (bonus h) _ (n+1-a),
    mul_assoc (bonus (h+1) * min a n) _ (n+1-a),
    choose_decrease,prev_decrease]
  by_cases hzero:a=0
  · subst a
    simp [mul_assoc]
  rw [show n-(a-1)=n+1-a by omega]
  by_cases ha:a≤n
  · rw [min_eq_left ha,min_eq_left (by omega:a≤n+1)]
    ring
  · rw [show n+1-a=0 by omega]
    cases r <;> simp [mul_comm,mul_left_comm]
theorem credit_step (n r h a t:Nat) (ht:t≤a) (ht':t≤n+1) :
    credit (n+1) (r+1) h a * (r+1) ≤
      credit n r h a * (n+1-t) + credit n r (h+1) (a-1) * t:=by
  rw [credit_split]
  let u:=min a (n+1) - t
  have he:n+1-t=(n+1-a) + u:=by dsimp [u]; omega
  have he':min a (n+1)=t + u:=by dsimp [u]; omega
  rw [he,he',mul_add,mul_add]
  have hm:=Nat.mul_le_mul_right u (hit_le_miss n r h a)
  omega
def initial (a:Nat):=658 * (930-a).choose 25 + 105 * a * (930-a).choose 24
theorem credit_start (a:Nat):credit 930 25 0 a=initial a:=by
  change 658 * (930-a).choose 25 + 105 * min a 930 * (930-a).choose 24=_
  unfold initial
  by_cases ha:a≤930
  · rw [min_eq_left ha]
  rw [show 930-a=0 by omega,Nat.choose_eq_zero_of_lt (by decide:0 < 24),mul_zero,mul_zero]
end
end Lvm6.ProjectedCode.Width25.Sample
end SourceQuadTaskSampleCredit
section SourceQuadTaskSampleDraw
namespace Lvm6.ProjectedCode.Width25.Sample
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat}
theorem available (R:Label→Finset Row) (s:Fin k→Label) (hi:Function.Injective s)
    (T:Finset Label) (hT : ∀ x∈T,x∉Set.range s) (j:Row) :
    (T.filter fun x => j∈R x).card≤hits R j - hits (R ∘ s) j:=by
  let A:=T.filter fun x => j∈R x
  let B:=univ.filter fun i => j∈R (s i)
  have hd:Disjoint A (B.image s):=by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,_,hi'⟩:=mem_image.mp hx'
    exact hT x (mem_filter.mp hx).1 ⟨i,hi'⟩
  have he:A∪B.image s ⊆ univ.filter fun x => j∈R x:=by
    intro x hx
    rw [mem_filter_univ]
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp hx).2
    obtain ⟨i,hi',rfl⟩:=mem_image.mp hx
    exact (mem_filter.mp hi').2
  have hl:=card_le_card he
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi] at hl
  exact Nat.le_sub_of_add_le hl
def site (R:Label→Finset Row) (s:Fin k→Label) (n r:Nat) (j:Row) :=
  credit n r (hits (R ∘ s) j) (hits R j - hits (R ∘ s) j)
def potential (R:Label→Finset Row) (s:Fin k→Label) (n r:Nat) :=
  ∑ j,site R s n r j
theorem site_step (R:Label→Finset Row) (s:Fin k→Label) (hi:Function.Injective s)
    (T:Finset Label) (hT : ∀ x∈T,x∉Set.range s)
    (n r:Nat) (hc:T.card=n+1) (j:Row) :
    site R s (n+1) (r+1) j * (r+1) ≤ ∑ x∈T,site R (grow s x) n r j:=by
  let t:=(T.filter fun x => j∈R x).card
  have ht:t≤n+1:=(card_filter_le _ _).trans_eq hc
  let h:=hits (R ∘ s) j
  let a:=hits R j - h
  have hm:(T.filter fun x => j∉R x).card=n+1-t:=by
    have he:=card_filter_add_card_filter_not (s:=T) (fun x => j∈R x)
    dsimp [t]
    omega
  refine (credit_step n r h a t (available R s hi T hT j) ht).trans ?_
  have he:(∑ x∈T,site R (grow s x) n r j) =
      ∑ x∈T,if j∈R x then credit n r (h+1) (a-1) else credit n r h a:=by
    apply sum_congr rfl
    intro x _
    unfold site
    rw [hits_grow]
    split
    · rw [← Nat.sub_sub]
    · rfl
  rw [he,sum_ite,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hm,add_comm,
    mul_comm _ (n+1-t),mul_comm _ t]
theorem best_step (R:Label→Finset Row) (s:Fin k→Label) (hi:Function.Injective s)
    (T:Finset Label) (hT : ∀ x∈T,x∉Set.range s)
    (n r:Nat) (hc:T.card=n+1) :
    ∃ x∈T,potential R s (n+1) (r+1) * (r+1) ≤
      (n+1) * potential R (grow s x) n r:=by
  obtain ⟨x,hx,hmax⟩:=exists_max_image T (fun x => potential R (grow s x) n r)
    (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have he:=sum_le_sum (s:=univ) (fun j _ => site_step R s hi T hT n r hc j)
  rw [← sum_mul,sum_comm] at he
  refine he.trans ((sum_le_sum hmax).trans ?_)
  rw [sum_const,smul_eq_mul,hc]
theorem scale_step (u v n r w:Nat) (hs:u * (r+1)≤(n+1)*v)
    (hi:v≤n.choose r * w):u≤(n+1).choose (r+1) * w:=by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  refine (hs.trans (Nat.mul_le_mul_left _ hi)).trans ?_
  rw [← mul_assoc,Nat.add_one_mul_choose_eq,mul_right_comm]
theorem attain (f:Label→Scalar H) (hf : ∀ s:Fin 37 ↪ Label,¬ flat (f ∘ s))
    (R:Label→Finset Row) {s:Fin k→Label} (hs:admissible f s)
    (r:Nat) (hr:k + r=25) :
    ∃ t:Fin 25→Label,admissible f t ∧
      potential R s (905+r) r≤(905+r).choose r * ∑ j,bonus (hits (R ∘ t) j):=by
  induction r generalizing k with
  | zero =>
    rw [Nat.add_zero] at hr
    subst k
    refine ⟨s,hs,?_⟩
    simp only [potential,site,credit_end,Nat.choose_zero_right,one_mul,le_refl]
  | succ r ih =>
    obtain ⟨T,hc,hT⟩:=candidates f hf hs (by omega)
    obtain ⟨x,hx,hstep⟩:=best_step R s (injective hs) T (fun x hx => (hT x hx).1)
      (905+r) r (by omega)
    obtain ⟨t,ht,hend⟩:=ih (hT x hx).2 (by omega)
    exact ⟨t,ht,scale_step _ _ _ _ _ hstep hend⟩
theorem sample_bonus (f:Label→Scalar H) (hf : ∀ s:Fin 37 ↪ Label,¬ flat (f ∘ s))
    (R:Label→Finset Row) :
    ∃ t:Fin 25 ↪ Label,independent (f ∘ t) ∧
      (∑ j,initial (hits R j))≤Nat.choose 930 25 * ∑ j,bonus (hits (R ∘ t) j):=by
  let s:Fin 0→Label:=Fin.elim0
  obtain ⟨t,ht,hscore⟩:=attain f hf R (s:=s) (by rw [admissible]; trivial) 25 rfl
  refine ⟨⟨t,injective ht⟩,?_,?_⟩
  · rw [admissible] at ht
    exact ht
  · refine le_trans ?_ hscore
    unfold potential
    apply sum_le_sum
    intro j _
    have he:hits (R ∘ s) j=0:=by simp [hits]
    unfold site
    rw [he,Nat.sub_zero]
    exact (credit_start _).symm.le
end
end Lvm6.ProjectedCode.Width25.Sample
end SourceQuadTaskSampleDraw
section SourceQuadTaskSampleConvex
namespace Lvm6.ProjectedCode.Width25.Sample
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def loss (a:Nat):=553 * (929-a).choose 24 + 105 * a * (929-a).choose 23
theorem initial_diff_aux (a d:Nat) :
    658 * (d+1).choose 25 + 105 * a * (d+1).choose 24 =
      658 * d.choose 25 + 105 * (a+1) * d.choose 24 +
        (553 * d.choose 24 + 105 * a * d.choose 23):=by
  rw [Nat.choose_succ_succ' d 24,Nat.choose_succ_succ' d 23]
  ring
theorem initial_diff (a:Nat):initial a=initial (a+1) + loss a:=by
  unfold initial loss
  rw [show 930-(a+1)=929-a by omega]
  by_cases ha:a≤929
  · rw [show 930-a=(929-a)+1 by omega]
    exact initial_diff_aux _ _
  rw [show 930-a=0 by omega,show 929-a=0 by omega]
  simp
theorem second_diff_aux (a d:Nat) :
    553 * (d+1).choose 24 + 105 * a * (d+1).choose 23 =
      553 * d.choose 24 + 105 * (a+1) * d.choose 23 +
        (448 * d.choose 23 + 105 * a * d.choose 22):=by
  rw [Nat.choose_succ_succ' d 23,Nat.choose_succ_succ' d 22]
  ring
theorem decreasing_loss:Antitone loss:=by
  refine antitone_nat_of_succ_le (fun a => ?_)
  unfold loss
  rw [show 929-(a+1)=928-a by omega]
  by_cases ha:a≤928
  · rw [show 929-a=(928-a)+1 by omega,second_diff_aux]
    exact Nat.le_add_right _ _
  rw [show 929-a=0 by omega,show 928-a=0 by omega]
  simp
theorem tangent (x a:Nat) :
    initial x + x * loss x≤ initial a + a * loss x:=by
  rcases le_total a x with ha | ha
  · induction ha using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      rw [Nat.succ_mul] at ih
      have hm:=decreasing_loss (Nat.le_of_lt hi)
      have he:=initial_diff i
      omega
  · induction a,ha using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      rw [Nat.succ_mul]
      have hm:=decreasing_loss hi
      have he:=initial_diff i
      omega
def remainder:Nat:=941 * 211977 - 4194304 * 47
theorem balanced_aux (x y d z:Nat)
    (he:4194304 * (x + 47 * d)≤z + 941 * 211977 * d)
    (ht:x=y + d) :
    (4194304 - remainder) * x + remainder * y≤z:=by
  unfold remainder
  omega
theorem total_tangent {J:Type} [Fintype J] (a:J→Nat) (x b:Nat)
    (ha : ∑ j,a j=b) :
    Fintype.card J * (initial x + x * loss x)≤(∑ j,initial (a j)) + b * loss x:=by
  have he:=sum_le_sum (s:=univ) (fun j _ => tangent x (a j))
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_mul,ha] at he
  exact he
theorem balanced {J:Type} [Fintype J] (a:J→Nat) (ha : ∑ j,a j=941 * 211977)
    (hc:Fintype.card J=4194304) :
    (4194304 - remainder) * initial 47 + remainder * initial (47+1) ≤
      ∑ j,initial (a j):=by
  have he:=total_tangent a 47 _ ha
  rw [hc] at he
  exact balanced_aux (initial 47) (initial (47+1)) (loss 47) _ he (initial_diff 47)
end
end Lvm6.ProjectedCode.Width25.Sample
end SourceQuadTaskSampleConvex
section SourceQuadTaskSample
namespace Lvm6.ProjectedCode.Width25
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
namespace Sample
theorem score_mono:Monotone score:=by
  intro i j h
  unfold score
  split <;> split <;> omega
theorem total {J:Type} [Fintype J] [DecidableEq J] {k:Nat} (R:Fin k→Finset J)
    (hR : ∀ i,(R i).card=211977) :
    ∑ j,hits R j=k * 211977:=by
  unfold hits
  rw [← total_hits,sum_const_nat (fun i _ => hR i),card_univ,Fintype.card_fin]
theorem total_score {J:Type} [Fintype J] (h:J→Nat)
    (he : ∑ j,h j=25 * 211977) (hc:Fintype.card J=4194304) :
    (∑ j,score (h j)) + 658 * 4194304=553 * (25 * 211977) + ∑ j,bonus (h j):=by
  have hs:=sum_congr (s₁:=univ) rfl (fun j _ => score_eq (h j))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
    mul_comm 4194304,← mul_sum,he] at hs
  exact hs
theorem conclude (c x y b s:Nat) (hc:0 < c)
    (ha:1062050071 * c + 658 * 4194304 * c ≤
      553 * (25 * 211977) * c + (4194304 - remainder) * x + remainder * y)
    (hb:(4194304 - remainder) * x + remainder * y≤c * b)
    (hs:s + 658 * 4194304=553 * (25 * 211977) + b) :
    1062050071≤s:=by
  apply Nat.le_of_mul_le_mul_right _ hc
  have he:=congrArg (· * c) hs
  rw [add_mul,add_mul,mul_comm b c] at he
  omega
theorem initial_at (a d:Nat) (he:930-a=d) :
    initial a=658 * d.choose 25 + 105 * a * d.choose 24:=by
  rw [initial,he]
private theorem target_arith {n r r' x y a b:Nat}
    (h:1062050071 * n + 658 * 4194304 * n ≤
       553 * (25 * 211977) * n + (4194304 - r) * x + r * y)
    (hx:a=x) (hy:b=y) (hr:r'=r) :
    1062050071 * n + 658 * 4194304 * n ≤
      553 * (25 * 211977) * n + (4194304 - r') * a + r' * b:=by
  rw [hx,hy,hr]
  exact h
theorem target :
    1062050071 * Nat.choose 930 25 + 658 * 4194304 * Nat.choose 930 25 ≤
      553 * (25 * 211977) * Nat.choose 930 25 +
      (4194304 - remainder) * initial 47 + remainder * initial (47+1):=by
  have h48:initial (47+1)=658 * Nat.choose 882 25 + 105 * 48 * Nat.choose 882 24:=by
    rw [show 47+1=48 by decide]
    exact initial_at 48 882 rfl
  exact target_arith score_arithmetic (initial_at 47 883 rfl) h48
    (show remainder=941 * 211977 - 4194304 * 47 from rfl)
theorem exact_size {H:Type} [Field H] (f:Label→Scalar H)
    (hf : ∀ s:Fin 37 ↪ Label,¬ flat (f ∘ s)) (R:Label→Finset Row)
    (hR : ∀ i,(R i).card=211977) :
    ∃ t:Fin 25 ↪ Label,independent (f ∘ t) ∧
      1062050071 ≤ ∑ j,score (hits (R ∘ t) j):=by
  obtain ⟨t,ht,hb⟩:=sample_bonus f hf R
  have hm:=balanced (hits R) (total R hR) (Fintype.card_fin 4194304)
  have hs:=total_score (hits (R ∘ t)) (total _ (fun i => hR (t i))) (Fintype.card_fin 4194304)
  exact ⟨t,ht,conclude _ _ _ _ _ (Nat.choose_pos (by decide:25≤930)) target (hm.trans hb) hs⟩
end Sample
theorem sample {H:Type} [Field H]:sampleClaim H:=by
  intro f _ hf R hR
  choose S hs he using fun x => exists_subset_card_eq (hR x)
  obtain ⟨t,ht,h⟩:=Sample.exact_size f hf S he
  refine ⟨t,ht,h.trans (sum_le_sum (fun j _ => Sample.score_mono ?_))⟩
  apply card_le_card
  intro i hi
  rw [mem_filter_univ] at hi ⊢
  exact hs (t i) hi
end
end Lvm6.ProjectedCode.Width25
end SourceQuadTaskSample
