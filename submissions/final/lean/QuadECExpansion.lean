import QuadTaskNumbers

-- QuadTaskHighState.lean
section
section SourceQuadTaskSampleSpan
namespace Quad.Tasks.OuterSetup.Sample
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat}
def inside (f:Label→Scalar H) (b:Scalar H) (v:Fin k→Scalar H):Finset Label :=
  univ.filter fun i => f i - b∈Submodule.span H (Set.range v)
theorem inside_top (f:Label→Scalar H) (hs : ∀ s:Fin 53 ↪ Label,¬ flat (f ∘ s))
    (b:Scalar H) (v:Fin 38→Scalar H):(inside f b v).card≤52:=by
  by_contra! h
  have hc:Fintype.card (Fin 53)≤Fintype.card ↥(inside f b v):=by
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
theorem inside_bound (f:Label→Scalar H) (hs : ∀ s:Fin 53 ↪ Label,¬ flat (f ∘ s))
    (b:Scalar H) (hk:k≤38) (v:Fin k→Scalar H) :
    (inside f b v).card≤14 + k:=by
  induction hk using Nat.decreasingInduction with
  | self => exact inside_top f hs b v
  | of_succ k hk ih =>
    have h (x:Label):(insert x (inside f b v)).card≤14 + (k + 1) :=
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
theorem candidates (f:Label→Scalar H) (hf : ∀ s:Fin 53 ↪ Label,¬ flat (f ∘ s))
    {s:Fin k→Label} (hs:admissible f s) (hk:k < 39) :
    ∃ T:Finset Label,T.card=928 - k ∧
      ∀ x∈T,x∉Set.range s∧admissible f (grow s x):=by
  cases k with
  | zero =>
    obtain ⟨T,_,ht⟩:=exists_subset_card_eq (s:=(univ:Finset Label)) (n:=928)
      (by rw [card_univ,label_count]; decide)
    refine ⟨T,ht,fun x _ => ⟨?_,?_⟩⟩
    · rintro ⟨i,_⟩
      exact Fin.elim0 i
    · rw [admissible]
      exact linearIndependent_empty_type
  | succ k =>
    let b:=f (s 0)
    let v:=fun i:Fin k => f (s i.succ) - b
    have hc:928 - (k+1)≤(inside f b v)ᶜ.card:=by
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
end Quad.Tasks.OuterSetup.Sample
end SourceQuadTaskSampleSpan
section SourceQuadTaskSampleCredit
namespace Quad.Tasks.OuterSetup.Sample
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def bonus:Nat→Nat
  | 0 => 671
  | 1 => 110
  | _+2 => 0
theorem bonus_mono (h:Nat):bonus (h+1)≤bonus h:=by
  match h with
  | 0 | 1 | _+2 => simp [bonus]
theorem score_eq (h:Nat):score h + 671=561 * h + bonus h:=by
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
def initial (a:Nat):=671 * (928-a).choose 39 + 110 * a * (928-a).choose 38
theorem credit_start (a:Nat):credit 928 39 0 a=initial a:=by
  change 671 * (928-a).choose 39 + 110 * min a 928 * (928-a).choose 38=_
  unfold initial
  by_cases ha:a≤928
  · rw [min_eq_left ha]
  rw [show 928-a=0 by omega,Nat.choose_eq_zero_of_lt (by decide:0 < 38),mul_zero,mul_zero]
end
end Quad.Tasks.OuterSetup.Sample
end SourceQuadTaskSampleCredit
section SourceQuadTaskSampleDraw
namespace Quad.Tasks.OuterSetup.Sample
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
theorem attain (f:Label→Scalar H) (hf : ∀ s:Fin 53 ↪ Label,¬ flat (f ∘ s))
    (R:Label→Finset Row) {s:Fin k→Label} (hs:admissible f s)
    (r:Nat) (hr:k + r=39) :
    ∃ t:Fin 39→Label,admissible f t ∧
      potential R s (889+r) r≤(889+r).choose r * ∑ j,bonus (hits (R ∘ t) j):=by
  induction r generalizing k with
  | zero =>
    rw [Nat.add_zero] at hr
    subst k
    refine ⟨s,hs,?_⟩
    simp only [potential,site,credit_end,Nat.choose_zero_right,one_mul,le_refl]
  | succ r ih =>
    obtain ⟨T,hc,hT⟩:=candidates f hf hs (by omega)
    obtain ⟨x,hx,hstep⟩:=best_step R s (injective hs) T (fun x hx => (hT x hx).1)
      (889+r) r (by omega)
    obtain ⟨t,ht,hend⟩:=ih (hT x hx).2 (by omega)
    exact ⟨t,ht,scale_step _ _ _ _ _ hstep hend⟩
theorem sample_bonus (f:Label→Scalar H) (hf : ∀ s:Fin 53 ↪ Label,¬ flat (f ∘ s))
    (R:Label→Finset Row) :
    ∃ t:Fin 39 ↪ Label,independent (f ∘ t) ∧
      (∑ j,initial (hits R j))≤Nat.choose 928 39 * ∑ j,bonus (hits (R ∘ t) j):=by
  let s:Fin 0→Label:=Fin.elim0
  obtain ⟨t,ht,hscore⟩:=attain f hf R (s:=s) (by rw [admissible]; trivial) 39 rfl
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
end Quad.Tasks.OuterSetup.Sample
end SourceQuadTaskSampleDraw
section SourceQuadTaskSampleConvex
namespace Quad.Tasks.OuterSetup.Sample
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def loss (a:Nat):=561 * (927-a).choose 38 + 110 * a * (927-a).choose 37
theorem initial_diff_aux (a d:Nat) :
    671 * (d+1).choose 39 + 110 * a * (d+1).choose 38 =
      671 * d.choose 39 + 110 * (a+1) * d.choose 38 +
        (561 * d.choose 38 + 110 * a * d.choose 37):=by
  rw [Nat.choose_succ_succ' d 38,Nat.choose_succ_succ' d 37]
  ring
theorem initial_diff (a:Nat):initial a=initial (a+1) + loss a:=by
  unfold initial loss
  rw [show 928-(a+1)=927-a by omega]
  by_cases ha:a≤927
  · rw [show 928-a=(927-a)+1 by omega]
    exact initial_diff_aux _ _
  rw [show 928-a=0 by omega,show 927-a=0 by omega]
  simp
theorem second_diff_aux (a d:Nat) :
    561 * (d+1).choose 38 + 110 * a * (d+1).choose 37 =
      561 * d.choose 38 + 110 * (a+1) * d.choose 37 +
        (451 * d.choose 37 + 110 * a * d.choose 36):=by
  rw [Nat.choose_succ_succ' d 37,Nat.choose_succ_succ' d 36]
  ring
theorem decreasing_loss:Antitone loss:=by
  refine antitone_nat_of_succ_le (fun a => ?_)
  unfold loss
  rw [show 927-(a+1)=926-a by omega]
  by_cases ha:a≤926
  · rw [show 927-a=(926-a)+1 by omega,second_diff_aux]
    exact Nat.le_add_right _ _
  rw [show 927-a=0 by omega,show 926-a=0 by omega]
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
def remainder:Nat:=941 * 134350 - 2097152 * 60
theorem balanced_aux (x y d z:Nat)
    (he:2097152 * (x + 60 * d)≤z + 941 * 134350 * d)
    (ht:x=y + d) :
    (2097152 - remainder) * x + remainder * y≤z:=by
  unfold remainder
  omega
theorem total_tangent {J:Type} [Fintype J] (a:J→Nat) (x b:Nat)
    (ha : ∑ j,a j=b) :
    Fintype.card J * (initial x + x * loss x)≤(∑ j,initial (a j)) + b * loss x:=by
  have he:=sum_le_sum (s:=univ) (fun j _ => tangent x (a j))
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_mul,ha] at he
  exact he
theorem balanced {J:Type} [Fintype J] (a:J→Nat) (ha : ∑ j,a j=941 * 134350)
    (hc:Fintype.card J=2097152) :
    (2097152 - remainder) * initial 60 + remainder * initial (60+1) ≤
      ∑ j,initial (a j):=by
  have he:=total_tangent a 60 _ ha
  rw [hc] at he
  exact balanced_aux (initial 60) (initial (60+1)) (loss 60) _ he (initial_diff 60)
end
end Quad.Tasks.OuterSetup.Sample
end SourceQuadTaskSampleConvex
section SourceQuadTaskSample
namespace Quad.Tasks.OuterSetup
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
    (hR : ∀ i,(R i).card=134350) :
    ∑ j,hits R j=k * 134350:=by
  unfold hits
  rw [← total_hits,sum_const_nat (fun i _ => hR i),card_univ,Fintype.card_fin]
theorem total_score {J:Type} [Fintype J] (h:J→Nat)
    (he : ∑ j,h j=39 * 134350) (hc:Fintype.card J=2097152) :
    (∑ j,score (h j)) + 671 * 2097152=561 * (39 * 134350) + ∑ j,bonus (h j):=by
  have hs:=sum_congr (s₁:=univ) rfl (fun j _ => score_eq (h j))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
    mul_comm 2097152,← mul_sum,he] at hs
  exact hs
theorem conclude (c x y b s:Nat) (hc:0 < c)
    (ha:1674055518 * c + 671 * 2097152 * c ≤
      561 * (39 * 134350) * c + (2097152 - remainder) * x + remainder * y)
    (hb:(2097152 - remainder) * x + remainder * y≤c * b)
    (hs:s + 671 * 2097152=561 * (39 * 134350) + b) :
    1674055518≤s:=by
  apply Nat.le_of_mul_le_mul_right _ hc
  have he:=congrArg (· * c) hs
  rw [add_mul,add_mul,mul_comm b c] at he
  omega
theorem initial_at (a d:Nat) (he:928-a=d) :
    initial a=671 * d.choose 39 + 110 * a * d.choose 38:=by
  rw [initial,he]
theorem target :
    1674055518 * Nat.choose 928 39 + 671 * 2097152 * Nat.choose 928 39 ≤
      561 * (39 * 134350) * Nat.choose 928 39 +
      (2097152 - remainder) * initial 60 + remainder * initial (60+1):=by
  rw [show 60+1=61 by decide,initial_at 60 868 rfl,initial_at 61 867 rfl]
  exact score_arithmetic
theorem exact_size {H:Type} [Field H] (f:Label→Scalar H)
    (hf : ∀ s:Fin 53 ↪ Label,¬ flat (f ∘ s)) (R:Label→Finset Row)
    (hR : ∀ i,(R i).card=134350) :
    ∃ t:Fin 39 ↪ Label,independent (f ∘ t) ∧
      1674055518 ≤ ∑ j,score (hits (R ∘ t) j):=by
  obtain ⟨t,ht,hb⟩:=sample_bonus f hf R
  have hm:=balanced (hits R) (total R hR) (Fintype.card_fin 2097152)
  have hs:=total_score (hits (R ∘ t)) (total _ (fun i => hR (t i))) (Fintype.card_fin 2097152)
  exact ⟨t,ht,conclude _ _ _ _ _ (Nat.choose_pos (by decide:39≤928)) target (hm.trans hb) hs⟩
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
end Quad.Tasks.OuterSetup
end SourceQuadTaskSample
section SourceQuadTaskHighCycle
namespace Quad.Tasks.OuterSetup.High
open Finset
open scoped Classical NNReal
noncomputable section
section Cycle
variable {S:Type} [Fintype S] (K:S→S→ℝ≥0)
def walk {n:Nat} (i:S) (f:Fin n→S) (j:S):ℝ≥0 :=
  ∏ a:Fin (n + 1),K (Fin.cons (α:=fun _ => S) i f a) (Fin.snoc (α:=fun _ => S) f j a)
theorem walk_bound (v:S→ℝ≥0) (Z:ℝ≥0)
    (h : ∀ i,∑ j,K i j * v j≤Z * v i)
    (n:Nat) (i j:S) :
    (∑ f:Fin n→S,walk K i f j) * v j≤Z^(n+1) * v i:=by
  induction n generalizing i with
  | zero =>
    have hs:=(single_le_sum (f:=fun t => K i t * v t)
      (fun _ _ => zero_le) (mem_univ j)).trans (h i)
    simpa [walk,Fin.prod_univ_succ,Fin.snoc_zero] using hs
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1) => S)),Fintype.sum_prod_type]
    have hs (k:S) (f:Fin n→S) :
        walk K i (Fin.cons k f) j=K i k * walk K k f j:=by
      unfold walk
      rw [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    simp only [Fin.consEquiv_apply,hs,← mul_sum]
    rw [sum_mul]
    calc
      _ ≤ ∑ k,K i k * (Z^(n+1) * v k):=by
        apply sum_le_sum
        intro k _
        rw [mul_assoc]
        exact mul_le_mul_right (ih k) _
      _=Z^(n+1) * (∑ k,K i k * v k):=by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => mul_left_comm _ _ _
      _≤Z^(n+1) * (Z * v i):=mul_le_mul_right (h i) _
      _=_:=by rw [pow_succ Z (n+1),mul_assoc]
def cycle {n:Nat} [NeZero n] (f:Fin n→S) :=
  ∏ a,K (f a) (f (a + 1))
theorem cycle_bound (v:S→ℝ≥0) (Z:ℝ≥0)
    (hv : ∀ i,0 < v i) (h : ∀ i,∑ j,K i j * v j≤Z * v i) (n:Nat) :
    (∑ f:Fin (n+1)→S,cycle K f)≤Fintype.card S * Z^(n+1):=by
  have hc (i:S) (f:Fin n→S):cycle K (Fin.cons i f)=walk K i f i:=by
    apply prod_congr rfl
    intro a _
    induction a using Fin.lastCases with
    | last => rw [Fin.last_add_one,Fin.cons_zero,Fin.snoc_last]
    | cast a =>
      have ha:a.castSucc + 1=a.succ:=by
        apply Fin.ext
        rw [Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last a)]
        rfl
      rw [ha,Fin.cons_succ,Fin.snoc_castSucc]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1) => S)),Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,hc]
  calc
    _ ≤ ∑ _:S,Z^(n+1):=sum_le_sum fun i _ =>
      (mul_le_mul_iff_left₀ (hv i)).mp (walk_bound K v Z h n i i)
    _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]
end Cycle
end
end Quad.Tasks.OuterSetup.High
end SourceQuadTaskHighCycle
section SourceQuadTaskHighState
namespace Quad.Tasks.OuterSetup.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
abbrev Support:=Finset (Fin 39)
abbrev State:={p:Support × Fin 39 // p.1.card≠1∧p.2.val≤p.1.card - 1}
def labels (s:State):=s.val.1
def loss (s:State):=s.val.2.val
def rank (s:State):=(labels s).card - 1
theorem state_count {n:Nat} (p:Finset (Fin n) × Fin n→Prop) [DecidablePred p] :
    Fintype.card {x // p x}≤2^n*n:=by
  have h:=Fintype.card_subtype_le p
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] at h
  exact h
theorem states:Fintype.card State≤2^45 :=
  (state_count (n:=39) (fun p => p.1.card≠1∧p.2.val≤p.1.card - 1)).trans
    (show (2:Nat)^39*39≤2^45 by decide)
def x:ℝ≥0:=81 / 1250
def z:ℝ≥0:=221 / 10000
def r:ℝ≥0:=1 / 10000
def base:ℝ≥0:=1035265 / 1000000
def bonus (a:Nat):ℝ≥0:=if a=0 then 1 else z * x^a
def degree (a t:Nat):ℝ≥0 := ↑(a - t + 1)^t
def common (a t:Nat):ℝ≥0 := ↑((a+1).choose (t+1))
def vector (s:State):ℝ≥0 :=
  if loss s=0 then 1 else 2 * r * common (rank s) (loss s)
theorem common_one {t a:Nat} (h:t≤a):1≤common a t:=by
  unfold common
  exact_mod_cast (Nat.choose_pos (Nat.succ_le_succ h):1≤_)
theorem vector_pos (s:State):0 < vector s:=by
  unfold vector
  split
  · exact one_pos
  have hc:=lt_of_lt_of_le zero_lt_one (common_one (show loss s≤rank s from s.property.2))
  unfold r
  positivity
def extra (i j:State):Prop :=
  loss i=loss j∧0 < loss i∧(labels i∩labels j).card≤loss i
def damping (i j:State):ℝ≥0 :=
  r^(loss i - loss j + (loss j - loss i)) * (if extra i j then r^2 else 1)
def edge (i j:State):ℝ≥0 :=
  (1/2^32)^(rank j) * degree (rank j) (loss j) * damping i j
def kernel (i j:State):ℝ≥0 :=
  bonus (rank j) * degree (rank j) (loss j) * damping i j
theorem base_one:1≤base:=by
  rw [base,le_div_iff₀ (by positivity)]
  norm_num
theorem base_bit:2≤base^20:=by
  rw [base,div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast (show (2:Nat)*1000000^20≤1035265^20 by decide)
set_option exponentiation.threshold 1000 in
theorem base_x:base^561 * (1/2^32)≤x:=by
  rw [base,x,div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (1035265:Nat)^561 * 1 * 1250≤81 * (1000000^561 * 2^32) by decide)
theorem base_z:1≤z * base^110:=by
  rw [base,z,div_pow,div_mul_div_comm,le_div_iff₀ (by positivity)]
  exact_mod_cast (show 1*((10000:Nat)*1000000^110)≤221 * 1035265^110 by decide)
theorem score_bonus (h:Nat) :
    base^(score h) * (1/2^32)^(h-1)≤bonus (h-1):=by
  by_cases hh:2≤h
  · have hscore:score h + 110=561 * (h - 1):=by
      rw [score,ite_eq_left hh]
      omega
    rw [bonus,ite_eq_right (show h-1≠0 by omega)]
    apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le base_one) 110)).mp
    rw [mul_right_comm,← pow_add,hscore,pow_mul,← mul_pow,mul_right_comm z]
    exact (pow_le_pow_left' base_x _).trans (le_mul_of_one_le_left zero_le base_z)
  · have hz:h - 1=0:=by omega
    simp [score,hh,hz,bonus]
theorem score_cycle (f:Row→State) :
    base^(∑ j,score (labels (f j)).card) * cycle edge f≤cycle kernel f:=by
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => score (labels (f j)).card)
  rw [← hs,← prod_pow_eq_pow_sum,cycle,cycle,← prod_mul_distrib]
  apply prod_le_prod
  intro j _
  change base^(score (labels (f (j+1))).card) * edge (f j) (f (j+1))≤_
  rw [edge,kernel,← mul_assoc,← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_left (score_bonus _) _) _
set_option exponentiation.threshold 1000 in
theorem chunk:(15/4:ℝ≥0)^512≤2^977:=by
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast (show (15:Nat)^512≤2^977 * 4^512 by decide)
theorem budget :
    (2:ℝ≥0)^197 * 2^(32*38*65536) * (Fintype.card State * (15/4)^2097152)
      ≤ base^1674055518:=by
  have hs:(Fintype.card State:ℝ≥0)≤2^45:=by exact_mod_cast states
  have hc:(15/4:ℝ≥0)^2097152≤2^(977*4096):=by
    rw [show 2097152=512*4096 by decide,pow_mul,pow_mul]
    exact pow_le_pow_left' chunk _
  refine (mul_le_mul_right (mul_le_mul' hs hc) _).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  apply (pow_le_pow_left' base_bit _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ base_one (by decide)
theorem weighted
    (hr : ∀ i,∑ j,kernel i j * vector j≤15/4 * vector i) :
    (2:ℝ≥0)^197 * 2^(32*38*65536) * (∑ f:Row→State,cycle kernel f)
      ≤ base^1674055518 :=
  (mul_le_mul_right (cycle_bound kernel vector (15/4) vector_pos hr 2097151) _).trans budget
end
end Quad.Tasks.OuterSetup.High
end SourceQuadTaskHighState
end

-- QuadECExpansion.lean
section
section SourceQuadTaskHighIncidence
namespace Quad.Tasks.OuterSetup.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:OuterEnd.Domain H)
abbrev Differences (H:Type):=Fin 38→Scalar H
def translate (d:Differences H):Fin 39→Scalar H:=Fin.cons 0 d
def solutions (d:Differences H) (j:Row) (I:Support):Finset (Taps H) :=
  univ.filter fun v => ∀ i∈I,∀ k∈I,
    row P (fun _ => v) j (translate d i)=row P (fun _ => v) j (translate d k)
def rate (a t:Nat):ℝ≥0:=((2:ℝ≥0)^32)^t * (1/2^32)^a
def covers (d:Differences H) (j:Row) (I:Support) (t:Nat):Prop :=
  ((solutions P d j I).card:ℝ≥0)≤Fintype.card (Taps H) * rate (I.card - 1) t
def exactLoss (d:Differences H) (j:Row) (s:State):Prop :=
  (solutions P d j (labels s)).Nonempty∧covers P d j (labels s) (loss s) ∧
    ∀ t < loss s,¬covers P d j (labels s) t
def stratum (f:Row→State):Finset (Differences H) :=
  univ.filter fun d => LinearIndependent H d ∧ ∀ j,exactLoss P d j (f j)
def incidenceEdge (i j:State):ℝ≥0 :=
  degree (rank j) (loss j) * damping i j / ((2:ℝ≥0)^32)^(loss j)
/-- This is the additional geometric hypothesis on the cyclic parent.
    It counts translated tuples for one prescribed pattern of supports
    and losses, before any random table is chosen. -/
def Incidence:Prop :=
  ∀ f:Row→State,((stratum P f).card:ℝ≥0)≤2^(32*38*65536) * cycle incidenceEdge f
def tables (f:Row→State) (d:Differences H):Finset (Table H) :=
  Fintype.piFinset fun j => solutions P d j (labels (f j))
def event (f:Row→State):=(stratum P f).biUnion (tables P f)
def patterns:Finset (Row→State) :=
  univ.filter fun f => 1674055518 ≤ ∑ j,score (labels (f j)).card
theorem covers_full (d:Differences H) (j:Row) (I:Support) :
    covers P d j I (I.card - 1):=by
  rw [covers,rate,← mul_pow,mul_one_div,div_self (by positivity),one_pow,mul_one]
  exact Nat.cast_le.mpr (card_le_univ _)
theorem choose_loss (d:Differences H) (j:Row) (I:Support)
    (hI:I.card≠1) (hne:(solutions P d j I).Nonempty) :
    ∃ s:State,labels s=I∧exactLoss P d j s:=by
  have h : ∃ t,covers P d j I t:=⟨_,covers_full P d j I⟩
  have ht:=Nat.find_min' h (covers_full P d j I)
  have hc:=card_le_univ I
  rw [Fintype.card_fin] at hc
  exact ⟨⟨(I,⟨Nat.find h,by omega⟩),hI,ht⟩,rfl,hne,Nat.find_spec h,fun _ => Nat.find_min h⟩
def occupied (I:Support):=if I.card=1 then ∅ else I
theorem occupied_ok (I:Support) :
    (occupied I).card≠1∧occupied I ⊆ I∧score (occupied I).card=score I.card:=by
  by_cases h:I.card=1
  · simp [occupied,h,score]
  · simp [occupied,h]
omit [Fintype H] [DecidableEq H] in
theorem translated (f:Fin 39→Scalar H) (i:Fin 39) :
    translate (fun k:Fin 38 => f k.succ - f 0) i=f i - f 0:=by
  induction i using Fin.cases with
  | zero => simp [translate]
  | succ k => simp [translate]
theorem cover_from_sets (u:Table H) (y:Row→H) (f:Fin 39→Scalar H)
    (I:Row→Support) (hit : ∀ j,∀ i∈I j,row P u j (f i)=y j)
    (hf:independent f) (hs:1674055518 ≤ ∑ j,score (I j).card) :
    ∃ g∈patterns,u∈event P g:=by
  let d:=fun k:Fin 38 => f k.succ - f 0
  have sol (j:Row):u j∈solutions P d j (occupied (I j)):=by
    rw [solutions,mem_filter_univ]
    intro i hi k hk
    change row P u j (translate d i)=row P u j (translate d k)
    rw [translated,translated,map_sub,map_sub,hit j i ((occupied_ok _).2.1 hi),
      hit j k ((occupied_ok _).2.1 hk)]
  choose g hg he using fun j => choose_loss P d j (occupied (I j)) (occupied_ok _).1 ⟨_,sol j⟩
  refine ⟨g,?_,?_⟩
  case refine_2 =>
    rw [event,mem_biUnion]
    refine ⟨d,?_,?_⟩
    · rw [stratum,mem_filter_univ]
      exact ⟨hf,he⟩
    · rw [tables,Fintype.mem_piFinset]
      intro j
      rw [hg]
      exact sol j
  · rw [patterns,mem_filter_univ]
    exact hs.trans_eq (sum_congr rfl fun j _ => by rw [hg,(occupied_ok _).2.2])
theorem cover:highScore P ⊆ patterns.biUnion (event P):=by
  intro u
  rw [mem_biUnion,highScore,mem_filter_univ]
  intro hu
  refine hu.elim fun y hy => hy.elim fun f hf => ?_
  refine cover_from_sets P u y f (fun j => univ.filter fun i => j∈matchSet P u y f i)
    ?_ hf.1 hf.2
  intro j i
  rw [mem_filter_univ,matchSet,mem_filter_univ]
  exact id
theorem tables_count (f:Row→State) (d:Differences H) :
    d∈stratum P f →
    ((tables P f d).card:ℝ≥0)≤Fintype.card (Table H) *
      ∏ j,rate (rank (f j)) (loss (f j)):=by
  rw [tables,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  rw [stratum,mem_filter_univ]
  intro hd
  exact prod_le_prod fun j _ => (hd.2 j).2.1
theorem cancel_loss (f:Row→State) :
    cycle incidenceEdge f * (∏ j,rate (rank (f j)) (loss (f j)))=cycle edge f:=by
  have hs:=Equiv.prod_comp (Equiv.addRight (1:Row)) (fun j => rate (rank (f j)) (loss (f j)))
  rw [← hs,cycle,cycle,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  change incidenceEdge (f j) (f (j+1)) * rate (rank (f (j+1))) (loss (f (j+1)))=_
  rw [incidenceEdge,rate,← mul_assoc,div_mul_cancel₀ _ (by positivity),edge]
  ac_rfl
theorem union_card {A B:Type} [DecidableEq B] (s:Finset A) (g:A→Finset B) :
    ((s.biUnion g).card:ℝ≥0) ≤ ∑ i∈s,((g i).card:ℝ≥0):=by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le
theorem event_count (hi:Incidence P) (f:Row→State) :
    ((event P f).card:ℝ≥0)≤Fintype.card (Table H) * 2^(32*38*65536) * cycle edge f:=by
  apply (union_card (stratum P f) (tables P f)).trans
  apply (sum_le_card_nsmul _ _ _ (tables_count P f)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_left (hi f) _).trans
  rw [← cancel_loss,mul_mul_mul_comm,mul_comm _ (Fintype.card (Table H):ℝ≥0)]
end
end Quad.Tasks.OuterSetup.High
end SourceQuadTaskHighIncidence
section SourceQuadIncidenceCheck
namespace Quad.Tasks.OuterSetup.High
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:OuterEnd.Domain H)
/-- With zero loss at every site the full space of translated tuples
    gives the incidence bound for arbitrary prescribed supports. -/
theorem incidence_zero (hq:Fintype.card H=2^32) (f:Row→State)
    (h : ∀ j,loss (f j)=0) :
    ((stratum P f).card:ℝ≥0)≤2^(32*38*65536) * cycle incidenceEdge f:=by
  have hc:cycle incidenceEdge f=1:=by
    simp [cycle,incidenceEdge,degree,damping,extra,h]
  rw [hc,mul_one]
  apply (Nat.cast_le.mpr (card_le_univ _)).trans
  simp only [Differences,Scalar,Fintype.card_fun,Fintype.card_fin,hq,Nat.cast_pow,
    Nat.cast_ofNat,← pow_mul]
  exact le_rfl
def orderAt (i j:State):Nat :=
  max (loss i) (loss j) + if extra i j then 1 else 0
def overlap (f:Row→State):Nat :=
  ∑ i,(orderAt (f i) (f (i+1)) - loss (f (i+1)))
theorem total_orders (f:Row→State) :
    (∑ i,orderAt (f i) (f (i+1)))=overlap f + ∑ i,loss (f i):=by
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j))
  rw [overlap,← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (Nat.sub_add_cancel (show loss (f (i+1))≤orderAt (f i) (f (i+1)) from
    (le_max_right _ _).trans (Nat.le_add_right _ _))).symm
theorem damping_order (i j:State) :
    damping i j * r^(loss i + loss j)=(r^2)^(orderAt i j):=by
  unfold damping orderAt
  split
  · simp only [← pow_add,← pow_mul]
    congr 1
    omega
  · simp only [mul_one,← pow_add,← pow_mul]
    congr 1
    omega
theorem cycle_damping (f:Row→State) :
    cycle damping f=(r^2)^(overlap f):=by
  have hs:(∑ i,(loss (f i) + loss (f (i+1))))=2 * ∑ i,loss (f i):=by
    rw [sum_add_distrib,two_mul]
    exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j)))
  apply mul_right_cancel₀ (show (r^2)^(∑ i,loss (f i))≠0 by unfold r; positivity)
  rw [← pow_add,← total_orders,← pow_mul,← hs,← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum,cycle,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => damping_order _ _
theorem incidence_factor (f:Row→State) :
    cycle incidenceEdge f =
      (∏ j,degree (rank (f j)) (loss (f j))) * (r^2)^(overlap f) /
        ((2:ℝ≥0)^32)^(∑ j,loss (f j)):=by
  have hd:=Equiv.prod_comp (Equiv.addRight (1:Row))
    (fun j => degree (rank (f j)) (loss (f j)))
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j))
  rw [← hd,← hs,← cycle_damping,← prod_pow_eq_pow_sum]
  simp only [cycle,incidenceEdge,prod_div_distrib,prod_mul_distrib,Equiv.coe_addRight]
section Rank
variable {V:Type} [AddCommGroup V] [Module H V]
omit [DecidableEq H] in
theorem fiber_bound (L:Taps H →ₗ[H] V) (b:V) (S:Finset (Taps H))
    (hne:S.Nonempty) (eq : ∀ x∈S,L x = -b) {k:Nat} (a:Fin k→H)
    (v:Fin k→Taps H) (hi:LinearIndependent H (fun i => a i • b + L (v i))) :
    Fintype.card H ^ k * S.card≤Fintype.card (Taps H):=by
  obtain ⟨w,hw⟩:=hne
  let u:=fun i => v i - a i • w
  have hu (i):L (u i)=a i • b + L (v i):=by
    rw [show u i=v i - a i • w by rfl,map_sub,map_smul,eq w hw,smul_neg,
      sub_neg_eq_add,add_comm]
  let e:=fun x:(Fin k→H) × ↥S => (∑ i,x.1 i • u i) + x.2.val
  have hinj:Function.Injective e:=by
    rintro ⟨x,s⟩ ⟨y,t⟩ h
    change (∑ i,x i • u i) + s.val=(∑ i,y i • u i) + t.val at h
    have he:=congrArg L h
    simp only [map_add,map_sum,map_smul,hu,eq s.val s.property,eq t.val t.property,
      add_left_inj] at he
    have hxy:=funext (Fintype.linearIndependent_iffₛ.mp hi x y he)
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective e hinj
end Rank
abbrev Pairs (I:Support) := ↥I × ↥I
def difference (d:Differences H) {I:Support} (p:Pairs I) :=
  translate d p.1.val - translate d p.2.val
def anchor (d:Differences H) (j:Row) (I:Support) (p:Pairs I):H :=
  (normalizedCode P).tap (difference d p) j
def randomColumns (d:Differences H) (j:Row) (I:Support) :
    Taps H →ₗ[H] (Pairs I→H) :=
  LinearMap.pi fun p => (normalizedCode P).tail (difference d p) j
theorem solution_eq (d:Differences H) (j:Row) (I:Support)
    (x:Taps H) (hx:x∈solutions P d j I) :
    randomColumns P d j I x = -anchor P d j I:=by
  funext p
  have he:Setup.projected (normalizedCode P) (fun _ => x) (difference d p) j=0:=by
    rw [projected_eq,difference,map_sub,sub_eq_zero]
    exact (mem_filter.mp hx).2 p.1.val p.1.property p.2.val p.2.property
  exact eq_neg_of_add_eq_zero_right he
def rankCondition (d:Differences H) (j:Row) (s:State):Prop :=
  0 < loss s → ∀ (k:Nat) (a:Fin k→H) (v:Fin k→Taps H),
    LinearIndependent H (fun i => a i • anchor P d j (labels s) +
      randomColumns P d j (labels s) (v i))→k + loss s≤rank s
theorem rank_of_loss (hq:Fintype.card H=2^32)
    (d:Differences H) (j:Row) (s:State) (hs:exactLoss P d j s) :
    rankCondition P d j s:=by
  intro h k a v hi
  have hb:=fiber_bound _ _ _ hs.1 (solution_eq P d j (labels s)) a v hi
  rw [hq,mul_comm] at hb
  by_contra! hk
  apply hs.2.2 (loss s - 1) (by omega)
  have hb':((solutions P d j (labels s)).card:ℝ≥0) * ((2:ℝ≥0)^32)^k ≤
      Fintype.card (Taps H):=by exact_mod_cast hb
  rw [covers,rate,one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_left hb' (((2:ℝ≥0)^32)^(loss s-1)))
  rw [mul_assoc,← pow_add]
  apply mul_le_mul_right
  exact pow_le_pow_right₀ (by norm_num) (show rank s≤k + (loss s - 1) by omega)
/-- The rank conditions ignore consistency and allow larger losses.
    The injective locus still excludes dependent translated tuples. -/
def rankLocus (f:Row→State):Finset (Differences H) :=
  univ.filter fun d => LinearIndependent H d ∧ ∀ j,rankCondition P d j (f j)
theorem stratum_subset (hq:Fintype.card H=2^32) (f:Row→State) :
    stratum P f ⊆ rankLocus P f:=by
  unfold stratum rankLocus
  exact monotone_filter_right _ (fun d _ hd =>
    ⟨hd.1,fun j => rank_of_loss P hq d j _ (hd.2 j)⟩)
theorem incidence_of_positive (hq:Fintype.card H=2^32)
    (bound : ∀ f:Row→State,(∃ i,0 < loss (f i)) →
      ((rankLocus P f).card:ℝ≥0)≤2^(32*38*65536) *
        ((∏ j,degree (rank (f j)) (loss (f j))) * (38 / 2^32)^(overlap f) /
          (2^32)^(∑ j,loss (f j)))):Incidence P:=by
  intro f
  by_cases h : ∃ i,0 < loss (f i)
  · rw [incidence_factor]
    have hr:(38:ℝ≥0) / 2^32≤r^2:=by
      rw [r,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
    apply (Nat.cast_le.mpr (card_le_card (stratum_subset P hq f))).trans
    apply (bound f h).trans
    have hm (a b c:ℝ≥0) (k:Nat) :
        a * (b * (38 / 2^32)^k / c)≤a * (b * (r^2)^k / c):=by
      simp only [div_eq_mul_inv] at hr ⊢
      exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hr k) b) c⁻¹) a
    exact hm _ _ _ _
  · exact incidence_zero P hq f fun i => Nat.eq_zero_of_not_pos fun hi => h ⟨i,hi⟩
end
end Quad.Tasks.OuterSetup.High
end SourceQuadIncidenceCheck
section SourceQuadCommonGeometry
namespace Quad.Tasks.OuterSetup.Geometry
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] (P:OuterEnd.Domain H)
variable {k:Nat}
abbrev BasisRows (H:Type) (k:Nat):=Row→Fin k→Fin k→H
def changeBasis (b:Fin k→Fin k→H) (d:Fin k→Scalar H):Differences H :=
  fun i => if h:i.val < k then ∑ t,b ⟨i.val,h⟩ t • d t else 0
def valid (B:BasisRows H k) (f:Row→State) :=
  (∀ j,LinearIndependent H (B j)) ∧ ∀ j,∀ i∈labels (f j),i.val≤k
def locus (B:BasisRows H k) (f:Row→State):Finset (Fin k→Scalar H) :=
  univ.filter fun d => LinearIndependent H d ∧
    ∀ j,rankCondition P (changeBasis (B j) d) j (f j)
def gain (B:BasisRows H k) (f:Row→State) :=
  ∑ j,if B j=B (j+1) then orderAt (f j) (f (j+1)) - loss (f (j+1))
       else loss (f j) - loss (f (j+1))
def variation (f:Row→State) := ∑ j,(loss (f j) - loss (f (j+1)))
omit [Field H] [Fintype H] in
theorem variation_le (B:BasisRows H k) (f:Row→State):variation f≤gain B f:=by
  apply sum_le_sum
  intro j _
  split
  · unfold orderAt
    omega
  · exact le_rfl
def estimate:Prop :=
  ∀ {k:Nat},2≤k→k≤38 → ∀ (B:BasisRows H k) (f:Row→State),valid B f →
    (∃ j,0 < loss (f j)) →
    ((locus P B f).card:ℝ≥0)≤2^(32*(k*65536)) *
      ((∏ j,degree (rank (f j)) (loss (f j))) * (k / 2^32:ℝ≥0)^(gain B f) /
        (2^32)^(∑ j,loss (f j)))
def standard (H:Type) [Field H] (k:Nat):BasisRows H k :=
  fun _ i t => if i=t then 1 else 0
omit [DecidableEq H] [Fintype H] in
theorem standard_independent (j:Row):LinearIndependent H (standard H k j):=by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  simpa [standard,sum_apply] using congrFun h i
omit [DecidableEq H] [Fintype H] in
theorem standard_apply (j:Row) (d:Differences H) :
    changeBasis (standard H 38 j) d=d:=by
  funext i
  simp [changeBasis,i.isLt,standard,ite_smul]
theorem high (hq:Fintype.card H=2^32) (h:estimate P):Incidence P:=by
  apply incidence_of_positive P hq
  intro f hf
  have hv:valid (standard H 38) f :=
    ⟨standard_independent,fun _ i _ => Nat.le_of_lt_succ i.isLt⟩
  have ht:=h (by decide:2≤38) le_rfl _ f hv hf
  have he:locus P (standard H 38) f=rankLocus P f:=by
    simp only [locus,standard_apply,rankLocus]
  have hg:gain (standard H 38) f=overlap f:=by
    apply sum_congr rfl
    exact fun i _ => ite_eq_left (show standard H 38 i=standard H 38 (i+1) from rfl)
  rw [he,hg,Nat.cast_ofNat] at ht
  exact ht
def exactTuples (B:BasisRows H k) (f:Row→State):Finset (Fin k→Scalar H) :=
  univ.filter fun d => LinearIndependent H d ∧
    ∀ j,exactLoss P (changeBasis (B j) d) j (f j)
def choices (B:BasisRows H k) (f:Row→State) (d:Fin k→Scalar H) :
    Finset (Table H) :=
  Fintype.piFinset fun j => solutions P (changeBasis (B j) d) j (labels (f j))
def pattern (B:BasisRows H k) (f:Row→State) :=
  (exactTuples P B f).biUnion (choices P B f)
theorem tuples_bound (hq:Fintype.card H=2^32) (h:estimate P) (hk:2≤k)
    (ht:k≤38) (B:BasisRows H k) (f:Row→State) (hv:valid B f) :
    ((exactTuples P B f).card:ℝ≥0)≤2^(32*(k*65536)) *
      ((∏ j,degree (rank (f j)) (loss (f j))) * (k / 2^32:ℝ≥0)^(variation f) /
        (2^32)^(∑ j,loss (f j))):=by
  by_cases he : ∃ j,0 < loss (f j)
  · have hs:exactTuples P B f ⊆ locus P B f:=by
      unfold exactTuples locus
      exact monotone_filter_right _ (fun d _ hd =>
        ⟨hd.1,fun j => rank_of_loss P hq _ j _ (hd.2 j)⟩)
    refine ((Nat.cast_le.mpr (card_le_card hs)).trans (h hk ht B f hv he)).trans ?_
    have hu:(k / 2^32:ℝ≥0)≤1:=by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast ht.trans (show 38≤2^32 by decide)
    have hp:=pow_le_pow_of_le_one (show (0:ℝ≥0)≤k / 2^32 from zero_le) hu
      (variation_le B f)
    simp only [div_eq_mul_inv] at hp ⊢
    exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hp _) _) _
  · have hz : ∀ j,loss (f j)=0 :=
      fun j => Nat.eq_zero_of_not_pos fun hj => he ⟨j,hj⟩
    apply (Nat.cast_le.mpr (card_le_univ _)).trans
    simp only [variation,degree,hz,Nat.sub_zero,sum_const_zero,pow_zero,prod_const_one,
      mul_one,div_one,Scalar,Fintype.card_fun,Fintype.card_fin,hq,Nat.cast_pow,Nat.cast_ofNat,
      ← pow_mul]
    rw [mul_assoc,mul_comm 65536]
theorem choices_bound (B:BasisRows H k) (f:Row→State) (d:Fin k→Scalar H)
    (hd:d∈exactTuples P B f) :
    ((choices P B f d).card:ℝ≥0)≤Fintype.card (Table H) *
      ∏ j,rate (rank (f j)) (loss (f j)):=by
  rw [choices,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  exact prod_le_prod fun j _ => ((mem_filter.mp hd).2.2 j).2.1
theorem charges (f:Row→State) :
    (∏ j,rate (rank (f j)) (loss (f j))) =
      ((2:ℝ≥0)^32)^(∑ j,loss (f j)) * ∏ j,(1/2^32:ℝ≥0)^(rank (f j)):=by
  rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
  rfl
theorem pattern_bound (hq:Fintype.card H=2^32) (h:estimate P) (hk:2≤k)
    (ht:k≤38) (B:BasisRows H k) (f:Row→State) (hv:valid B f) :
    ((pattern P B f).card:ℝ≥0)≤Fintype.card (Table H) * 2^(32*(k*65536)) *
      ((∏ j,((1/2^32:ℝ≥0)^(rank (f j)) * degree (rank (f j)) (loss (f j)))) *
        (k / 2^32:ℝ≥0)^(variation f)):=by
  apply (union_card (exactTuples P B f) (choices P B f)).trans
  apply (sum_le_card_nsmul _ _ _ (choices_bound P B f)).trans
  rw [nsmul_eq_mul,charges,prod_mul_distrib]
  apply (mul_le_mul_left (tuples_bound P hq h hk ht B f hv) _).trans
  have aux (a b c d u v:ℝ≥0) (hu:u≠0) :
      a * (b * c / u) * (d * (u * v))≤d * a * (v * b * c):=by
    rw [mul_left_comm d,← mul_assoc,
      mul_assoc a _ u,div_mul_cancel₀ _ hu]
    exact le_of_eq (by ac_rfl)
  exact aux _ _ _ _ _ _ (by positivity)
def jump (i j:State):=loss i - loss j + (loss j - loss i)
theorem jumps (f:Row→State):(∑ j,jump (f j) (f (j+1)))=2 * variation f:=by
  let a:=fun j => loss (f j)
  have hs:(∑ j,a (j+1)) = ∑ j,a j:=Equiv.sum_comp (Equiv.addRight (1:Row)) a
  have he:(∑ j,(a (j+1) - a j)) + ∑ j,a j =
      (∑ j,(a j - a (j+1))) + ∑ j,a (j+1):=by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    omega
  rw [hs] at he
  rw [two_mul]
  unfold jump variation
  rw [sum_add_distrib]
  exact congrArg (_ + ·) (Nat.add_right_cancel he)
def weight (x ρ:ℝ≥0) (i j:State) :=
  x^(rank i) * degree (rank i) (loss i) * ρ^(jump i j)
theorem tilt (x ρ:ℝ≥0) (f:Row→State) :
    ((∏ j,((1/2^32:ℝ≥0)^(rank (f j)) * degree (rank (f j)) (loss (f j)))) *
      (ρ^2)^(variation f)) * (2^32 * x)^(∑ j,rank (f j))=cycle (weight x ρ) f:=by
  have hh (a b:Nat) :
      (1/2^32:ℝ≥0)^a * degree a b * (2^32 * x)^a=x^a * degree a b:=by
    rw [mul_right_comm,← mul_pow,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  rw [mul_right_comm,← prod_pow_eq_pow_sum,← prod_mul_distrib,← pow_mul,
    ← jumps,← prod_pow_eq_pow_sum,← prod_mul_distrib,cycle]
  exact prod_congr rfl fun i _ => congrArg (· * _) (hh _ _)
theorem weighted_pattern (hq:Fintype.card H=2^32) (h:estimate P) (hk:2≤k)
    (ht:k≤38) (B:BasisRows H k) (f:Row→State) (hv:valid B f)
    (x ρ:ℝ≥0) (hr:(k / 2^32:ℝ≥0)≤ρ^2) {t:Nat}
    (hx:1≤2^32 * x) (hf:t ≤ ∑ j,rank (f j)) :
    ((pattern P B f).card:ℝ≥0) * (2^32*x)^t ≤
      Fintype.card (Table H) * 2^(32*(k*65536)) * cycle (weight x ρ) f:=by
  apply (mul_le_mul' (pattern_bound P hq h hk ht B f hv) (pow_le_pow_right₀ hx hf)).trans
  rw [← tilt,mul_assoc]
  exact mul_le_mul_right (mul_le_mul_left
    (mul_le_mul_right (pow_le_pow_left' hr _) _) _) _
theorem cover_pattern (B:BasisRows H k) (d:Fin k→Scalar H) (u:Table H)
    (I:Row→Support) (hd:LinearIndependent H d) (hI : ∀ j,(I j).card≠1)
    (hit : ∀ j,∀ i∈I j,∀ l∈I j,
      row P u j (translate (changeBasis (B j) d) i) =
        row P u j (translate (changeBasis (B j) d) l)) :
    ∃ f:Row→State,(∀ j,labels (f j)=I j)∧u∈pattern P B f:=by
  have hs (j:Row):u j∈solutions P (changeBasis (B j) d) j (I j):=by
    rw [solutions,mem_filter_univ]
    exact hit j
  choose f hf he using fun j => choose_loss P _ j (I j) (hI j) ⟨_,hs j⟩
  refine ⟨f,hf,?_⟩
  rw [pattern,mem_biUnion]
  refine ⟨d,?_,?_⟩
  · rw [exactTuples,mem_filter_univ]
    exact ⟨hd,he⟩
  · rw [choices,Fintype.mem_piFinset]
    intro j
    rw [hf]
    exact hs j
end
end Quad.Tasks.OuterSetup.Geometry
end SourceQuadCommonGeometry
section SourceQuadECSpan
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H V:Type} [Field H] [AddCommGroup V] [Module H V] {k:Nat}
theorem extend (v:Fin k→V) (hv:LinearIndependent H v)
    (x:V) (hx:x∉Submodule.span H (Set.range v)) :
    LinearIndependent H (Fin.cons x v:Fin (k+1)→V):=by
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
theorem span_bound {A:Type} (g:A→V) (n:Nat)
    (h : ∀ {m:Nat} (a:Fin m→A),LinearIndependent H (g ∘ a)→m≤n) :
    ∃ m≤n,∃ v:Fin m→V,∀ x,g x∈Submodule.span H (Set.range v):=by
  have go (m:Nat) (hm:m≤n) (a:Fin m→A) (ha:LinearIndependent H (g ∘ a)) :
      ∃ t≤n,∃ v:Fin t→V,∀ x,g x∈Submodule.span H (Set.range v):=by
    induction hm using Nat.decreasingInduction with
    | self =>
      refine ⟨n,le_rfl,g ∘ a,fun x => ?_⟩
      by_contra hn
      have he:g ∘ (Fin.cons x a:Fin (n+1)→A) =
          (Fin.cons (g x) (g ∘ a):Fin (n+1)→V):=by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      exact (Nat.not_succ_le_self n) (h _ (he.symm ▸ extend _ ha _ hn))
    | of_succ m hm ih =>
      by_cases hs : ∀ x,g x∈Submodule.span H (Set.range (g ∘ a))
      · exact ⟨m,hm.le,g ∘ a,hs⟩
      push Not at hs
      obtain ⟨x,hx⟩:=hs
      apply ih (Fin.cons x a)
      have he:g ∘ (Fin.cons x a:Fin (m+1)→A) =
          (Fin.cons (g x) (g ∘ a):Fin (m+1)→V):=by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [he]
      exact extend _ ha _ hx
  exact go 0 (Nat.zero_le _) Fin.elim0 linearIndependent_empty_type
abbrev Values (H:Type):=Fin 39→H
abbrev Coeff (H:Type) (k:Nat):=Fin k→H
def small (Y:Fin k→Values H) (I:Support) (n:Nat):Prop :=
  ∃ m≤n,∃ code:Coeff H k→Coeff H m,∀ a b,code a=code b →
    ∀ i∈I,∀ l∈I,
      (∑ t,a t • Y t) i - (∑ t,a t • Y t) l =
      (∑ t,b t • Y t) i - (∑ t,b t • Y t) l
def diffCol (I:Support) (y:Values H) (p:Pairs I):=y p.1 - y p.2
theorem small_of_span {I:Support} (Y:Fin k→Values H) {m n:Nat} (hm:m≤n)
    (v:Fin m→Pairs I→H)
    (hv : ∀ i,diffCol I (Y i)∈Submodule.span H (Set.range v)):small Y I n:=by
  have hs (a:Coeff H k) : ∃ c:Coeff H m,
      ∑ j,c j • v j = ∑ i,a i • diffCol I (Y i) :=
    (Submodule.mem_span_range_iff_exists_fun H).mp
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i))
  choose c hc using hs
  refine ⟨m,hm,c,?_⟩
  intro a b hab i hi l hl
  have he:=congrFun ((hc a).symm.trans ((congrArg (fun z:Coeff H m => ∑ j,z j • v j)
    hab).trans (hc b))) (⟨i,hi⟩,⟨l,hl⟩)
  simpa only [Values,Pairs,Coeff,Finset.sum_apply,diffCol,Pi.smul_apply,smul_sub,sum_sub_distrib] using he
variable (P:OuterEnd.Domain H)
def values (d:Differences H) (j:Row) (i:Fin 39):H:=value P (translate d i) j
def forms (d:Differences H) (j:Row) (I:Support) (a:H × Taps H) :=
  a.1 • anchor P d j I + randomColumns P d j I a.2
theorem at_anchor (d:Differences H) (j:Row) (I:Support) :
    diffCol I (values P d j)=forms P d j I (1,0):=by
  funext p
  simp only [forms,one_smul,map_zero,add_zero]
  change OuterEnd.entry P j _ - OuterEnd.entry P j _=OuterEnd.entry P j (difference d p)
  rw [difference,map_sub]
theorem at_tail (d:Differences H) (j:Row) (I:Support) (t:Fin 38) :
    diffCol I (values P d (nextRow j t))=forms P d j I (0,Pi.single t 1):=by
  funext p
  simp [forms,randomColumns,normalizedCode,Pi.single_apply]
  change OuterEnd.entry P (nextRow j t) _ - OuterEnd.entry P (nextRow j t) _ =
    OuterEnd.entry P (nextRow j t) (difference d p)
  rw [difference,map_sub]
def block (hk:k≤38) (d:Differences H) (j:Row) (i:Fin k):Values H :=
  values P d (nextRow j (i.castLE hk))
theorem second (j:Row) (t:Fin 38) (ht:0 < t.val) :
    nextRow j t=nextRow (j+1) ⟨t.val-1,by omega⟩:=by
  apply Fin.ext
  simp only [nextRow,Fin.val_add,Fin.val_one]
  rw [add_assoc ((j.val + 1) % 2097152),Nat.mod_add_mod]
  omega
theorem block_small (hk:k≤38) (d:Differences H) (j z:Row)
    (hz:z=j∨z=j+1) (s:State) (hs:0 < loss s) (hr:rankCondition P d z s) :
    small (block P hk d j) (labels s) (rank s - loss s):=by
  have hbound : ∀ {m} (a:Fin m→H × Taps H),
      LinearIndependent H (forms P d z (labels s) ∘ a)→m≤rank s - loss s:=by
    intro m a ha
    have h:=hr hs m (fun i => (a i).1) (fun i => (a i).2) ha
    omega
  obtain ⟨m,hm,v,hv⟩:=span_bound _ _ hbound
  apply small_of_span _ hm v
  intro i
  unfold block
  rcases hz with rfl | rfl
  · rw [at_tail]
    exact hv _
  · by_cases ht:(i.castLE hk).val=0
    · rw [show nextRow j (i.castLE hk)=j+1 by
        apply Fin.ext
        simp [nextRow,Fin.val_add,show i.val=0 from ht],at_anchor]
      exact hv _
    · rw [second j _ (Nat.pos_of_ne_zero ht),at_tail]
      exact hv _
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECSpan
section SourceQuadECOverlap
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat}
def agrees (I:Support) (x y:Values H) :=
  ∀ i∈I,∀ l∈I,x i - x l=y i - y l
def recovers (U I J C:Support) (H:Type) [Field H] :=
  ∀ x y:Values H,(∀ i∈C,x i=y i)→agrees I x y→agrees J x y →
    ∀ i∈U,x i=y i
theorem recover_piece {x y:Values H} {I:Support} {u:Fin 39} (hu:u∈I)
    (he:x u=y u) (ha:agrees I x y) : ∀ i∈I,x i=y i:=by
  intro i hi
  have h:=ha i hi u hu
  rwa [he,sub_left_inj] at h
theorem encode_single {U I:Support} (hI:I.Nonempty) (hs:I ⊆ U) :
    ∃ C,recovers U I ∅ C H∧C.card + I.card≤U.card + 1:=by
  obtain ⟨u,hu⟩:=hI
  refine ⟨insert u (U \ I),?_,?_⟩
  · intro x y hc hi _ i hiU
    by_cases h:i∈I
    · exact recover_piece hu (hc _ (mem_insert_self _ _)) hi i h
    · exact hc _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hiU,h⟩))
  · have h₀:=card_insert_le u (U \ I)
    have h₁:=card_sdiff_add_card_eq_card hs
    omega
theorem encode_pair {U I J:Support} (hI:I.Nonempty) (hJ:J.Nonempty)
    (hs:I ⊆ U) (ht:J ⊆ U) :
    ∃ C,recovers U I J C H ∧
      C.card + I.card + J.card≤U.card + 2 + ((I∩J).card - 1):=by
  let D:=U \ (I∪J)
  have h₁:D.card + (I∪J).card=U.card:=card_sdiff_add_card_eq_card (union_subset hs ht)
  have h₂:=card_union_add_card_inter I J
  by_cases hn:(I∩J).Nonempty
  · obtain ⟨u,hu⟩:=hn
    refine ⟨insert u D,?_,?_⟩
    · intro x y hc hi hj i hiU
      have he:=hc _ (mem_insert_self _ _)
      by_cases h:i∈I∪J
      · rcases mem_union.mp h with hi' | hj'
        · exact recover_piece (mem_inter.mp hu).1 he hi i hi'
        · exact recover_piece (mem_inter.mp hu).2 he hj i hj'
      · exact hc _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hiU,h⟩))
    · have h₃:=card_insert_le u D
      omega
  · obtain ⟨u,hu⟩:=hI
    obtain ⟨v,hv⟩:=hJ
    refine ⟨insert u (insert v D),?_,?_⟩
    · intro x y hc hi hj i hiU
      by_cases h:i∈I∪J
      · rcases mem_union.mp h with hi' | hj'
        · exact recover_piece hu (hc _ (mem_insert_self _ _)) hi i hi'
        · exact recover_piece hv (hc _ (mem_insert_of_mem (mem_insert_self _ _))) hj i hj'
      · exact hc _ (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨hiU,h⟩)))
    · have h₃:=card_insert_le u (insert v D)
      have h₄:=card_insert_le v D
      have h₅:(I∩J).card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
      omega
def combine (Y:Fin k→Values H) (a:Coeff H k):Values H := ∑ i,a i • Y i
def separates (Y:Fin k→Values H) (U:Support) (T:Finset (Fin k)) :=
  ∀ a b,(∀ i∈T,a i=b i)→(∀ i∈U,combine Y a i=combine Y b i)→a=b
theorem small_empty (Y:Fin k→Values H):small Y ∅ 0:=by
  refine ⟨0,le_rfl,fun _ => 0,?_⟩
  simp
theorem translated_agrees {I:Support} {x y:Values H} (h:agrees I x y) (a b:H) :
    agrees I (fun i => x i + a) (fun i => y i + b):=by
  intro i hi l hl
  simpa only [add_sub_add_right_eq_sub] using h i hi l hl
variable [Fintype H]
theorem compress {Y:Fin k→Values H} {T:Finset (Fin k)} {U I J C:Support}
    {n m:Nat} (hz : ∀ i,Y i 0=0) (hU:0∈U) (hsep:separates Y U T)
    (hc:recovers U I J C H) (hi:small Y I n) (hj:small Y J m) :
    k + 1≤T.card + C.card + n + m:=by
  obtain ⟨p,hp,f,hf⟩:=hi
  obtain ⟨q,hq,g,hg⟩:=hj
  let enc:=fun a:Coeff H k × H =>
    (((fun i : ↥T => a.1 i.val),(fun i : ↥C => combine Y a.1 i.val + a.2)),f a.1,g a.1)
  have hinj:Function.Injective enc:=by
    rintro ⟨a,u⟩ ⟨b,v⟩ hab
    simp only [enc,Prod.mk.injEq] at hab
    obtain ⟨⟨ht,he⟩,h₁,h₂⟩:=hab
    have hw:=hc (fun i => combine Y a i + u) (fun i => combine Y b i + v)
      (fun i hi => congrFun he ⟨i,hi⟩)
      (translated_agrees (x:=combine Y a) (y:=combine Y b) (hf _ _ h₁) u v)
      (translated_agrees (x:=combine Y a) (y:=combine Y b) (hg _ _ h₂) u v)
    have hzero (c:Coeff H k):combine Y c 0=0:=by
      simp only [combine,Values,Finset.sum_apply,Pi.smul_apply,hz,smul_zero,sum_const_zero]
    have huv:=hw 0 hU
    rw [hzero,hzero,zero_add,zero_add] at huv
    subst v
    exact Prod.ext (hsep a b (fun i hi => congrFun ht ⟨i,hi⟩)
      (fun i hi => add_right_cancel (hw i hi))) rfl
  have h:=Fintype.card_le_of_injective enc hinj
  simp only [Coeff,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  have h':Fintype.card H ^ (k+1)≤Fintype.card H ^ (T.card + C.card + (p+q)):=by
    rw [pow_succ,pow_add,pow_add,pow_add]
    exact h
  have:=(Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h'
  omega
theorem loss_le {Y:Fin k→Values H} {T:Finset (Fin k)} {U:Support}
    (hz : ∀ i,Y i 0=0) (hU:0∈U) (hc:U.card=k+1) (hsep:separates Y U T)
    {s:State} (hi:labels s ⊆ U) (hs:0 < loss s)
    (hr:small Y (labels s) (rank s - loss s)):loss s≤T.card:=by
  have hn:loss s≤(labels s).card - 1:=s.property.2
  obtain ⟨C,hC,hc'⟩:=encode_single (H:=H) (card_pos.mp (by omega)) hi
  have h:=compress hz hU hsep hC hr (small_empty Y)
  unfold rank at h
  omega
theorem bonus_le {Y:Fin k→Values H} {T:Finset (Fin k)} {U:Support}
    (hz : ∀ i,Y i 0=0) (hU:0∈U) (hc:U.card=k+1) (hsep:separates Y U T)
    {s t:State} (hi:labels s ⊆ U) (hj:labels t ⊆ U) (he:extra s t)
    (hr:small Y (labels s) (rank s - loss s))
    (ht:small Y (labels t) (rank t - loss t)):loss s + 1≤T.card:=by
  have hn:loss s≤(labels s).card - 1:=s.property.2
  have hm:loss t≤(labels t).card - 1:=t.property.2
  obtain ⟨heq,hpos,hcI⟩:=he
  obtain ⟨C,hC,hc'⟩:=encode_pair (H:=H) (card_pos.mp (by omega)) (card_pos.mp (by omega)) hi hj
  have h:=compress hz hU hsep hC hr ht
  unfold rank at h
  omega
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECOverlap
section SourceQuadECFold
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat} (P:OuterEnd.Domain H)
def active (hk:k≤38):Support:=Iic ⟨k,by omega⟩
theorem active_zero (hk:k≤38):0∈active hk:=mem_Iic.mpr (Nat.zero_le _)
theorem active_card (hk:k≤38):(active hk).card=k+1:=Fin.card_Iic _
def columns (hk:k≤38) (d:Fin k→Scalar H) (j:Row) (i:Fin k):Coeff H k :=
  fun t => OuterEnd.entry P (nextRow j (i.castLE hk)) (d t)
def response (X:Fin k→Coeff H k) (a:Coeff H k):Coeff H k →ₗ[H] H :=
  ∑ i,a i • ∑ t,X i t • (LinearMap.proj t:Coeff H k →ₗ[H] H)
theorem on_basis (hk:k≤38) (d:Fin k→Scalar H) (j:Row)
    (B:Fin k→Coeff H k) (a:Coeff H k) (t:Fin k) :
    response (columns P hk d j) a (B t) =
      combine (block P hk (changeBasis B d) j) a (t.castLE hk).succ:=by
  simp only [response,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,combine,
    Values,Finset.sum_apply,Pi.smul_apply,block,values,translate,Fin.cons_succ,changeBasis,
    Fin.val_castLE,dite_eq_left t.isLt,columns]
  apply sum_congr rfl
  intro i _
  change _=a i • OuterEnd.entry P (nextRow j (i.castLE hk)) (∑ r,B t r • d r)
  rw [map_sum]
  apply congrArg (a i • ·)
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
theorem on_unit (X:Fin k→Coeff H k) (a:Coeff H k) (t:Fin k) :
    response X a (Pi.single t 1)=(∑ i,a i • X i) t:=by
  simp [response,LinearMap.sum_apply,Coeff,Finset.sum_apply,Pi.single_apply]
theorem fixed_sum {X Z:Fin k→Coeff H k} {T:Finset (Fin k)}
    (h : ∀ i∉T,Z i=X i) {a b:Coeff H k} (he : ∀ i∈T,a i=b i)
    (hs : ∑ i,a i • X i = ∑ i,b i • X i) :
    ∑ i,a i • Z i = ∑ i,b i • Z i:=by
  rw [← sub_eq_zero,← sum_sub_distrib]
  rw [← sub_eq_zero,← sum_sub_distrib] at hs
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hs
  by_cases hi:i∈T
  · rw [he i hi,sub_self,sub_self]
  · rw [h i hi]
variable [Fintype H]
theorem basis_ext (B:Fin k→Coeff H k) (hb:LinearIndependent H B)
    (L M:Coeff H k →ₗ[H] H) (he : ∀ t,L (B t)=M (B t)) (x:Coeff H k) :
    L x=M x:=by
  let g:Coeff H k→Coeff H k:=fun a => ∑ t,a t • B t
  have hi:Function.Injective g :=
    fun a b h => funext (Fintype.linearIndependent_iffₛ.mp hb a b h)
  obtain ⟨a,rfl⟩:=((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,rfl⟩).2 x
  simp only [g,map_sum,map_smul,he]
theorem separates_block (hk:k≤38) (d:Fin k→Scalar H) (j:Row)
    (B:Fin k→Coeff H k) (hb:LinearIndependent H B) (T:Finset (Fin k))
    (Z:Fin k→Coeff H k) (ho : ∀ i∉T,Z i=columns P hk d j i)
    (hz:LinearIndependent H Z) :
    separates (block P hk (changeBasis B d) j) (active hk) T:=by
  intro a b hab he
  apply funext
  apply Fintype.linearIndependent_iffₛ.mp hz a b
  apply fixed_sum ho hab
  funext t
  rw [← on_unit,← on_unit]
  refine basis_ext B hb _ _ (fun r => ?_) _
  rw [on_basis,on_basis]
  exact he _ (mem_Iic.mpr (show r.val+1≤k from r.isLt))
omit [Fintype H] in
theorem block_zero (hk:k≤38) (d:Differences H) (j:Row) (i:Fin k) :
    block P hk d j i 0=0:=by
  simp [block,values,translate,value]
def forced (B:BasisRows H k) (f:Row→State) (j:Row):Nat :=
  if B j=B (j+1) then orderAt (f j) (f (j+1))
  else max (loss (f j)) (loss (f (j+1)))
variable [DecidableEq H]
omit [Field H] [Fintype H] in
theorem forced_total (B:BasisRows H k) (f:Row→State) :
    (∑ j,forced B f j)=gain B f + ∑ j,loss (f j):=by
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j))
  rw [gain,← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change forced B f j=_ + loss (f (j+1))
  unfold forced orderAt
  split <;> omega
omit [DecidableEq H] in
theorem replacements (hk:k≤38) (B:BasisRows H k) (f:Row→State) (hv:valid B f)
    (d:Fin k→Scalar H) (hd:d∈locus P B f) (j:Row)
    (T:Finset (Fin k)) (Z:Fin k→Coeff H k)
    (ho : ∀ i∉T,Z i=columns P hk d j i) (hz:LinearIndependent H Z) :
    forced B f j≤T.card:=by
  have hr:=(mem_filter.mp hd).2.2
  have hs (z:Row):=separates_block P hk d j (B z) (hv.1 z) T Z ho hz
  have hu (z:Row):labels (f z) ⊆ active hk :=
    fun i hi => mem_Iic.mpr (hv.2 z i hi)
  have bound (z:Row) (h:z=j∨z=j+1):loss (f z)≤T.card:=by
    by_cases hpos:0 < loss (f z)
    · exact loss_le (block_zero P hk _ j) (active_zero hk) (active_card hk) (hs z)
        (hu z) hpos (block_small P hk _ j z h _ hpos (hr z))
    · omega
  have hm:=max_le (bound j (.inl rfl)) (bound (j+1) (.inr rfl))
  unfold forced orderAt
  split
  · rename_i hb
    split
    · rename_i he
      have ha:=block_small P hk _ j (j+1) (.inr rfl) _ (he.1 ▸ he.2.1) (hr (j+1))
      rw [← hb] at ha
      rw [← he.1,max_self]
      exact bonus_le (block_zero P hk _ j) (active_zero hk) (active_card hk) (hs j)
        (hu j) (hu (j+1)) he (block_small P hk _ j j (.inl rfl) _ he.2.1 (hr j)) ha
    · exact hm
  · exact hm
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECFold
section SourceQuadECExpansion
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat}
abbrev Square (H:Type) (k:Nat):=Fin k→Coeff H k
structure Alternating (H:Type) [Field H] (k:Nat) where
  form:Square H k→H
  linear:Square H k→Fin k→Coeff H k →ₗ[H] H
  update : ∀ X i x,linear X i x=form (Function.update X i x)
  repeated : ∀ X i j,i≠j→X i=X j→form X=0
theorem Alternating.independent (D:Alternating H k) {X:Square H k}
    (hn:D.form X≠0):LinearIndependent H X:=by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h:=congrArg (D.linear X i) ha
  rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ i)] at h
  · rw [map_smul,D.update,Function.update_eq_self,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hn
  · intro j _ hj
    rw [map_smul,D.update,D.repeated _ i j hj.symm,smul_zero]
    rw [Function.update_self,Function.update_of_ne hj]
def terms (k m:Nat):Finset (Fin k→Fin (m+1)) :=
  univ.filter fun a => ∑ i,(a i).val=m
def coefficient (D:Alternating H k) (A:Nat→Square H k) (m:Nat):H :=
  ∑ a∈terms k m,D.form (fun i => A (a i).val i)
theorem changed_le {m:Nat} (a:Fin k→Fin (m+1)) (ha:a∈terms k m) :
    (univ.filter fun i => 0 < (a i).val).card≤m:=by
  rw [card_filter]
  apply le_trans _ (mem_filter.mp ha).2.le
  apply sum_le_sum
  intro i _
  split <;> omega
def vanishes (u:Nat→H) (s:Nat) := ∀ m < s,u m=0
theorem normalize {u v w:Nat→H} {s:Nat} (hu:vanishes u s)
    (hv:v 0≠0) (h : ∀ m,u m = ∑ i∈range (m+1),w i * v (m-i)) :
    vanishes w s:=by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hh:=h m
    rw [hu m hm,sum_range_succ,sum_eq_zero,zero_add,Nat.sub_self] at hh
    · exact (mul_eq_zero.mp hh.symm).resolve_right hv
    · intro i hi
      have hi':=mem_range.mp hi
      rw [ih i hi' (hi'.trans hm),zero_mul]
variable [Fintype H] (P:OuterEnd.Domain H)
theorem determinant_vanishes (hk:k≤38) (B:BasisRows H k) (f:Row→State)
    (hv:valid B f) (d:Fin k→Scalar H) (hd:d∈locus P B f) (j:Row)
    (D:Alternating H k) (A:Nat→Square H k) (ha:A 0=columns P hk d j) :
    vanishes (coefficient D A) (forced B f j):=by
  intro m hm
  apply sum_eq_zero
  intro a ht
  by_contra hn
  have ho : ∀ i∉(univ.filter fun i => 0 < (a i).val),A (a i).val i=columns P hk d j i:=by
    intro i hi
    rw [mem_filter_univ] at hi
    rw [Nat.eq_zero_of_not_pos hi,ha]
  exact (not_le.mpr hm) ((replacements P hk B f hv d hd j _ _ ho
    (D.independent hn)).trans (changed_le a ht))
theorem normalized_vanishes (hk:k≤38) (B:BasisRows H k) (f:Row→State)
    (hv:valid B f) (d:Fin k→Scalar H) (hd:d∈locus P B f)
    (D:Alternating H k) (A:Row→Nat→Square H k)
    (ha : ∀ j,A j 0=columns P hk d j)
    (v w:Row→Nat→H) (hu : ∀ j,v j 0≠0)
    (he : ∀ j m,coefficient D (A j) m = ∑ i∈range (m+1),w j i * v j (m-i)) :
    ∀ j,vanishes (w j) (forced B f j) :=
  fun j => normalize (determinant_vanishes P hk B f hv d hd j D (A j) (ha j)) (hu j) (he j)
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECExpansion
end
