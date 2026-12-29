import QuadRepair
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring
section SourceQuadSetup
namespace Quad.Setup
open Finset
noncomputable section
open scoped Classical
variable {H B:Type} [Field H] [Fintype H] [DecidableEq H]
  [AddCommGroup B] [Module H B] [Fintype B] {n k:Nat}
structure Code (H B:Type) [Field H] [AddCommGroup B] [Module H B] (n k:Nat) where
  tap:(Fin k→H)→Fin n→H
  zero : ∀ i,tap 0 i=0
  tail:(Fin k→H)→Fin n→B →ₗ[H] H
  unique : ∀ S:Finset (Fin n),S.card=k → ∀ x y,(∀ i∈S,tap x i=tap y i)→x=y
def rowChoices (a:H) (L:B →ₗ[H] H):=univ.filter fun w => a + L w=0
theorem one_row (a:H) (ha:a≠0) (L:B →ₗ[H] H) :
    (rowChoices a L).card * Fintype.card H≤Fintype.card B:=by
  by_cases h:(rowChoices a L).Nonempty
  · obtain ⟨w,hw⟩:=h
    have hw':L w = -a:=eq_neg_of_add_eq_zero_right ((mem_filter.mp hw).2)
    let f:=fun x:B × H => x.1 + x.2 • w
    have hin:Set.InjOn f ↑(rowChoices a L ×ˢ (univ:Finset H)):=by
      rintro ⟨b,x⟩ hx ⟨c,y⟩ hy hh
      have hb:L b = -a:=eq_neg_of_add_eq_zero_right ((mem_filter.mp (mem_product.mp hx).1).2)
      have hc:L c = -a:=eq_neg_of_add_eq_zero_right ((mem_filter.mp (mem_product.mp hy).1).2)
      change b + x • w=c + y • w at hh
      have he:=congrArg L hh
      rw [map_add,map_add,map_smul,map_smul,hw',hb,hc] at he
      have hxy:x=y:=mul_right_cancel₀ (neg_ne_zero.mpr ha) (add_left_cancel he)
      subst y
      exact Prod.ext (add_right_cancel hh) rfl
    have hh:=card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hin
    simpa only [card_product,card_univ] using hh
  · simp [not_nonempty_iff_eq_empty.mp h]
variable (C:Code H B n k)
def messages (S Z:Finset (Fin n)):Finset (Fin k→H) :=
  univ.filter fun m => m≠0 ∧ ∀ i∈S,(i∈Z↔C.tap m i=0)
omit [Fintype B] in
theorem message_bound (hk:k≤n) (S Z:Finset (Fin n)) (hz:Z ⊆ S) :
    (messages C S Z).card * Fintype.card H ^ Z.card≤Fintype.card H ^ k:=by
  have ha : ∀ m∈messages C S Z,∀ i∈Z,C.tap m i=0 :=
    fun m hm i hi => ((mem_filter.mp hm).2.2 i (hz hi)).mp hi
  by_cases he:(messages C S Z).Nonempty
  · have hl:Z.card < k:=by
      by_contra! h
      obtain ⟨U,_,hu,hc⟩:=exists_subsuperset_card_eq (empty_subset Z) (Nat.zero_le k) h
      obtain ⟨m,hm⟩:=he
      exact (mem_filter.mp hm).2.1 (C.unique U hc m 0 (fun i hi =>
        (ha m hm i (hu hi)).trans (C.zero i).symm))
    obtain ⟨V,hv,_,hc⟩:=exists_subsuperset_card_eq (subset_univ Z) hl.le (by simpa using hk)
    let f:=fun (m:Fin k→H) (i : ↥(V \ Z)) => C.tap m i
    have hf:Set.InjOn f ↑(messages C S Z):=by
      intro x hx y hy h
      apply C.unique V hc
      intro i hi
      by_cases h₀:i∈Z
      · exact (ha x hx i h₀).trans (ha y hy i h₀).symm
      · exact congrFun h ⟨i,mem_sdiff.mpr ⟨hi,h₀⟩⟩
    have hh:=card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hf
    rw [card_univ,Fintype.card_fun,Fintype.card_coe] at hh
    apply (Nat.mul_le_mul_right _ hh).trans
    rw [← pow_add,card_sdiff_add_card_eq_card hv,hc]
  · simp [not_nonempty_iff_eq_empty.mp he]
def choices (S:Finset (Fin n)) (m:Fin k→H):Finset (Fin n→B) :=
  Fintype.piFinset fun i => if i∈S then rowChoices (C.tap m i) (C.tail m i) else univ
theorem choices_bound (S Z:Finset (Fin n)) (m:Fin k→H) (hm:m∈messages C S Z) :
    (choices C S m).card * Fintype.card H ^ (S \ Z).card≤Fintype.card (Fin n→B):=by
  have he:(∏ i:Fin n,if i∈S \ Z then Fintype.card H else 1) =
      Fintype.card H ^ (S \ Z).card:=by
    rw [prod_ite_mem,univ_inter,prod_const]
  rw [choices,Fintype.card_piFinset,← he,← prod_mul_distrib,Fintype.card_pi]
  apply prod_le_prod
  intro i _
  by_cases hi:i∈S \ Z
  · obtain ⟨hs,hz⟩:=mem_sdiff.mp hi
    have hn:=mt ((mem_filter.mp hm).2.2 i hs).mpr hz
    simp only [hi,hs,ite_true]
    exact one_row _ hn _
  · simp only [hi,ite_false,mul_one]
    exact card_le_univ _
theorem sum_bound {α β:Type} [DecidableEq β] (s:Finset α) (f:α→Finset β)
    (p b:Nat) (h : ∀ a∈s,(f a).card * p≤b) :
    (s.biUnion f).card * p≤s.card * b:=by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h
def byZeros (S Z:Finset (Fin n)) :=
  (messages C S Z).biUnion (choices C S)
theorem zeros_bound (hk:k≤n) (S Z:Finset (Fin n)) (hz:Z ⊆ S) :
    (byZeros C S Z).card * Fintype.card H ^ S.card ≤
    Fintype.card H ^ k * Fintype.card (Fin n→B):=by
  have hh:=sum_bound (messages C S Z) (choices C S)
    (Fintype.card H ^ (S \ Z).card) (Fintype.card (Fin n→B)) (choices_bound C S Z)
  have hh':=Nat.mul_le_mul_right (Fintype.card H ^ Z.card) hh
  rw [mul_assoc,← pow_add,card_sdiff_add_card_eq_card hz,
    mul_right_comm _ (Fintype.card (Fin n→B))] at hh'
  exact hh'.trans (Nat.mul_le_mul_right _ (message_bound C hk S Z hz))
def badAt (S:Finset (Fin n)):=S.powerset.biUnion (byZeros C S)
def bad (t:Nat) :=
  ((univ:Finset (Fin n)).powersetCard t).biUnion (badAt C)
theorem union_bound (hk:k≤n) (t:Nat) :
    (bad C t).card * Fintype.card H ^ t ≤
      n.choose t * 2^t * Fintype.card H ^ k * Fintype.card (Fin n→B):=by
  have h : ∀ S∈(univ:Finset (Fin n)).powersetCard t,(badAt C S).card *
      Fintype.card H ^ t≤2^t * (Fintype.card H ^ k * Fintype.card (Fin n→B)):=by
    intro S hS
    rw [← (mem_powersetCard.mp hS).2,← card_powerset]
    exact sum_bound _ _ _ _ (fun Z hz => zeros_bound C hk S Z (mem_powerset.mp hz))
  have he:=sum_bound _ _ _ _ h
  rw [card_powersetCard,card_univ,Fintype.card_fin,← mul_assoc,← mul_assoc] at he
  exact he
def projected (w:Fin n→B) (x:Fin k→H) (i:Fin n) :=
  C.tap x i + C.tail x i (w i)
theorem distance {t:Nat} {w:Fin n→B} (hw:w∉bad C t)
    (x:Fin k→H) (hx:x≠0) :
    (univ.filter fun i => projected C w x i=0).card < t:=by
  by_contra! ht
  obtain ⟨S,_,hs,hc⟩:=exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le t) ht
  apply hw
  let Z:=S.filter fun i => C.tap x i=0
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  refine mem_biUnion.mpr ⟨Z,mem_powerset.mpr (filter_subset _ _),?_⟩
  refine mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx,?_⟩,?_⟩
  · intro i hi
    simp [Z,hi]
  · apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi:i∈S
    · simp only [hi,ite_true]
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hs hi)).2⟩
    · simp [hi]
end
end Quad.Setup
end SourceQuadSetup
section SourceQuadDistance
namespace Quad.Distance
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
theorem choose_bound (n t:Nat) (ht:t≤n) :
    n.choose t * 24^(n-t)≤25^n:=by
  have h:=single_le_sum (s:=range (n+1))
    (f:=fun i => (1:Nat)^i * 24^(n-i) * (n.choose i:Nat))
    (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le ht))
  simpa only [one_pow,one_mul,Nat.cast_id,Nat.mul_comm (Nat.choose n t)]
    using h.trans_eq (add_pow (1:Nat) 24 n).symm
theorem block_bound (b m:Nat) (h:25^b≤2^m * 24^b)
    (u t:Nat) (ht:t≤b*u) :
    (b*u).choose t≤2^(m*u) * 24^t:=by
  have hh:=Nat.pow_le_pow_left h u
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at hh
  have hw:=(choose_bound _ _ ht).trans hh
  apply Nat.le_of_mul_le_mul_right _ (by positivity:0 < 24^(b*u-t))
  rw [mul_assoc _ (24^t),← pow_add,Nat.add_sub_of_le ht]
  exact hw
set_option exponentiation.threshold 85000 in
theorem v15_choose:Nat.choose 2097152 84122≤2^509642:=by
  have h₁:25^2048≤2^121 * 24^2048:=by decide +kernel
  have h₂:24^2048≤2^9391:=by decide +kernel
  have h₃:24^154≤2^707:=by decide +kernel
  have h:=Nat.mul_le_mul (Nat.pow_le_pow_left h₂ 41) h₃
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add] at h
  apply (block_bound 2048 121 h₁ 1024 84122 (by decide)).trans
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← pow_add]
theorem numerical :
    Nat.choose 2097152 84122 * 2^84122 * (2^32)^65536 * 2^988 ≤
    (2^32)^84122:=by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v15_choose))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
variable {H B:Type} [Field H] [Fintype H] [DecidableEq H] [AddCommGroup B]
  [Module H B] [Fintype B]
noncomputable section
abbrev Parent (H B:Type) [Field H] [AddCommGroup B] [Module H B] :=
  Setup.Code H B 2097152 65536
theorem rare (C:Parent H B) (hq:Fintype.card H=2^32) :
    (Setup.bad C 84122).card * 2^988≤Fintype.card (Fin 2097152→B):=by
  have h:=Setup.union_bound C (by decide) 84122
  rw [hq] at h
  have h₁:=Nat.mul_le_mul_right (2^988) h
  rw [mul_right_comm,mul_right_comm _ (Fintype.card (Fin 2097152→B))] at h₁
  have h₂:=Nat.mul_le_mul_right (Fintype.card (Fin 2097152→B)) numerical
  rw [mul_comm ((2^32:Nat)^84122) _] at h₂
  exact Nat.le_of_mul_le_mul_right (h₁.trans h₂) (by positivity)
theorem selected (C:Parent H B) (w:Fin 2097152→B) (hw:w∉Setup.bad C 84122)
    (P:Repair.Selected H 65536)
    (rows:Fin 84186 ↪ Fin 2097152)
    (he : ∀ m j,P.enc m j=Setup.projected C w m (rows j)) :
    Repair.distance P:=by
  intro x hx
  have h:=Setup.distance C hw x hx
  refine Nat.le_trans ?_ (Nat.le_of_lt_succ h)
  apply card_le_card_of_injOn rows
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(he x i).symm.trans (mem_filter.mp hi).2⟩
  exact rows.injective.injOn
end
end Quad.Distance
end SourceQuadDistance
section SourceQuadWindow
namespace Quad.Window
open Finset Polynomial
noncomputable section
variable {H:Type} [Field H] {n k:Nat}
abbrev Block (H:Type):=Fin 5→Fin 8→H
structure Parent (H:Type) [Field H] (n k:Nat) where
  point:Fin n ↪ H
  poly:(Fin k→H) →ₗ[H] Polynomial H
  inj:Function.Injective poly
  deg : ∀ x,(poly x).natDegree < k
def value (P:Parent H n k) (m:Fin k→H) (j:Fin n) :=
  eval (P.point j) (P.poly m)
def limb (u:Fin 5) (v:Fin 8):Block H →ₗ[H] H where
  toFun w:=w u v
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def weight (t:Fin 38):Block H →ₗ[H] H :=
  if t.val=0 then ∑ u,limb u 0
  else if h:t.val < 36 then
    limb ⟨(t.val-1)/7,by omega⟩ ⟨(t.val-1)%7+1,by omega⟩
  else limb ⟨t.val-36,by omega⟩ 0
variable [NeZero n]
def nextRow (j:Fin n) (t:Fin 38):Fin n :=
  ⟨(j.val+t.val+1)%n,Nat.mod_lt _ (NeZero.pos n)⟩
def code (P:Parent H n k):Setup.Code H (Block H) n k where
  tap:=value P
  zero:=by intro i; simp [value]
  tail:=fun m j => ∑ t,value P m (nextRow j t) • weight t
  unique:=by
    intro S hc x y he
    apply P.inj
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f:=fun i : ↥S => P.point i)
    · intro a b h
      exact Subtype.ext (P.point.injective h)
    · intro i
      exact he i i.property
    rw [Fintype.card_coe,hc]
    exact max_lt (P.deg x) (P.deg y)
theorem projected (P:Parent H n k) (w:Fin n→Block H) (m:Fin k→H) (j:Fin n) :
    Setup.projected (code P) w m j =
      value P m j + ∑ t,weight t (w j) * value P m (nextRow j t):=by
  simp only [Setup.projected,code,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _
variable [DecidableEq H] [Fintype H]
theorem distance (P:Parent H 2097152 65536) (hq:Fintype.card H=2^32) :
    ∃ E:Finset (Fin 2097152→Block H),
      E.card * 2^988≤Fintype.card (Fin 2097152→Block H) ∧
      ∀ w∉E,∀ m,m≠0 →
      (univ.filter fun j => Setup.projected (code P) w m j=0).card≤84121:=by
  exact ⟨_,Distance.rare (code P) hq,fun _ hw m hm =>
    Nat.le_of_lt_succ (Setup.distance (code P) hw m hm)⟩
end
end Quad.Window
end SourceQuadWindow
section SourceQuadBasis
namespace Quad.Basis
open Finset
noncomputable section
open scoped Classical
variable {H:Type} [Field H] {k n d:Nat}
abbrev Mat (H:Type) [Field H] (k n:Nat):=(Fin k→H) →ₗ[H] (Fin n→H)
def cut (M:Mat H k n) (S:Finset (Fin n)) :
    (Fin k→H) →ₗ[H] (↥S→H) where
  toFun x i:=M x i
  map_add' x y:=by funext i; simp
  map_smul' a x:=by funext i; simp
def determines (M:Mat H k n) (S:Finset (Fin n)) :=
  ∀ x,(∀ i∈S,M x i=0)→x=0
theorem minimal (M:Mat H k n) (hM:Function.Injective M) :
    ∃ S,determines M S ∧ ∀ i∈S,¬ determines M (S.erase i):=by
  let good:=univ.filter (determines M)
  have h:univ∈good:=by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx
    apply hM
    rw [map_zero]
    exact funext fun i => hx i (mem_univ i)
  obtain ⟨S,hs,hm⟩:=exists_min_image good Finset.card ⟨_,h⟩
  refine ⟨S,(mem_filter.mp hs).2,?_⟩
  intro i hi he
  have hc:=hm (S.erase i) (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hp:=card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  rw [card_erase_of_mem hi] at hc
  omega
theorem reversible (M:Mat H k n) (S:Finset (Fin n))
    (h:determines M S) (hm : ∀ i∈S,¬ determines M (S.erase i)) :
    Function.Bijective (cut M S):=by
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply h
    intro i hi
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun hxy ⟨i,hi⟩
  · have single : ∀ i : ↥S,∃ x,∀ j : ↥S,M x j=if i=j then 1 else 0:=by
      intro i
      have he:=hm i i.property
      unfold determines at he
      push Not at he
      obtain ⟨x,hx,hn⟩:=he
      have hz:M x i≠0:=by
        intro hz
        apply hn
        apply h
        intro j hj
        by_cases hji:j=i.val
        · exact hji.symm ▸ hz
        exact hx j (mem_erase.mpr ⟨hji,hj⟩)
      refine ⟨(M x i)⁻¹ • x,?_⟩
      intro j
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      split
      · rename_i heq
        subst j
        exact inv_mul_cancel₀ hz
      · rename_i hne
        rw [hx j (mem_erase.mpr ⟨fun hj => hne (Subtype.ext hj.symm),j.property⟩),mul_zero]
    choose a ha using single
    intro y
    refine ⟨∑ i : ↥S,y i • a i,?_⟩
    funext j
    change M _ j=y j
    simp [map_sum,map_smul,ha]
variable [Fintype H]
theorem basis_rows (M:Mat H k n) (hM:Function.Injective M) :
    ∃ (S:Finset (Fin n)) (_:S.card=k),Function.Bijective (cut M S):=by
  obtain ⟨S,hs,hm⟩:=minimal M hM
  have he:=reversible M S hs hm
  have hc:=Fintype.card_congr (Equiv.ofBijective _ he)
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hc
  exact ⟨S,Nat.pow_right_injective (Fintype.one_lt_card (α:=H)) hc.symm,he⟩
theorem plan (M:Mat H k n) (hM:Function.Injective M) (hd:n-k≤2^d) :
    ∃ P:Parity.Plan H k n d,P.enc=M:=by
  obtain ⟨S,hc,he⟩:=basis_rows M hM
  let e:=S.orderIsoOfFin hc
  let J:Mat H k k:={
    toFun:=fun x i => M x (e i)
    map_add':=by intro x y; funext i; simp
    map_smul':=by intro a x; funext i; simp
  }
  have hJ:Function.Bijective J:=by
    constructor
    · intro x y hxy
      apply he.1
      funext i
      obtain ⟨j,rfl⟩:=e.surjective i
      exact congrFun hxy j
    · intro y
      obtain ⟨x,hx⟩:=he.2 (fun i => y (e.symm i))
      refine ⟨x,?_⟩
      funext i
      change cut M S x (e i)=y i
      simp only [hx,e.symm_apply_apply]
  let eqv:=LinearEquiv.ofBijective J hJ
  have hn:Fintype.card (↥(Sᶜ))≤Fintype.card (Fin d→Bool):=by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,hc,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin]
    exact hd
  obtain ⟨embed⟩:=Function.Embedding.nonempty_of_card_le hn
  refine ⟨{
    enc:=M
    row:=fun i => e i
    inv:=eqv.symm.toLinearMap
    left:=fun x => eqv.symm_apply_apply x
    right:=fun y i => congrFun (eqv.apply_symm_apply y) i
    slot:=fun b => (Function.partialInv embed b).map Subtype.val
    covers := ?_
  },rfl⟩
  intro j
  by_cases hj:j∈S
  · obtain ⟨i,hi⟩:=e.surjective ⟨j,hj⟩
    exact Or.inl ⟨i,congrArg Subtype.val hi⟩
  · let z : ↥(Sᶜ):=⟨j,mem_compl.mpr hj⟩
    exact Or.inr ⟨embed z,by rw [Function.partialInv_left embed.injective]; rfl⟩
end
end Quad.Basis
end SourceQuadBasis
section SourceQuadOuterEnd
namespace Quad.OuterEnd
open Finset Window Probe Family Polynomial
noncomputable section
variable {H:Type} [Field H] {n k a:Nat} [NeZero n]
def entry (P:Parent H n k) (i:Fin n):=(leval (P.point i)).comp P.poly
def matrix (P:Parent H n k) (w:Fin n→Block H) (R:Fin a ↪ Fin n) :
    Basis.Mat H k a :=
  LinearMap.pi fun i => entry P (R i) +
    ∑ t,weight t (w (R i)) • entry P (nextRow (R i) t)
theorem on_rows (P:Parent H n k) (w:Fin n→Block H) (R:Fin a ↪ Fin n)
    (m:Fin k→H) (i:Fin a) :
    matrix P w R m i=Setup.projected (code P) w m (R i):=by
  rw [projected]
  simp only [matrix,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rfl
variable [DecidableEq H] [Fintype H]
abbrev Domain (H:Type) [Field H]:=Parent H 2097152 65536
abbrev Sites:=Fin 84186 ↪ Fin 2097152
abbrev Weights (H:Type):=Fin 2097152→Block H
theorem full_rank (P:Domain H) (w:Weights H)
    (hw:w∉Setup.bad (code P) 84122) (R:Sites) :
    Function.Injective (matrix P w R):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have h:=Setup.distance (code P) hw x hn
  have hh:(univ:Finset (Fin 84186)).card ≤
      (univ.filter fun j => Setup.projected (code P) w x j=0).card:=by
    apply card_le_card_of_injOn R
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,(on_rows _ _ _ _ _).symm.trans (congrFun hx i)⟩
    exact R.injective.injOn
  rw [card_univ,Fintype.card_fin] at hh
  omega
variable {F:Type} [Field F] [Algebra H F] [Fintype F] [DecidableEq F]
theorem v15 (P:Domain H) (hH:Fintype.card H=2^32) (hF:Fintype.card F=2^128)
    (split:F →ₗ[H] Outer.Col H 4) (hs:Function.Injective split)
    (encode:H→Fin (2^32)) (he:Function.Injective encode) :
    ∃ E:Finset (Weights H),E.card * 2^988≤Fintype.card (Weights H) ∧
    ∀ w∉E,∀ (R:Index→Sites),
      ∃ A:Index→Repair.Selected H 65536,
      (∀ i,(A i).enc=matrix P w (R i)) ∧
      ∀ I:Finset Index,(∀ i∈I,i.2.card≤2) →
      ∃ B:Finset (Triple F 20),
      B.card * (2^128)^3≤ProjectedRS.compression 2097152 2500 2 * Fintype.card (Triple F 20) ∧
      B.card * 2^161 < Fintype.card (Triple F 20) ∧
      ∀ z∉B,∀ i∈I,∀ (m:Fin 75→Fin 65536→H) (y:Fin 75→Fin 84186→H)
        (S:Finset (Fin 84186)),S.card≤2 →
        (∀ l j,j∉S→y l j=Setup.projected (code P) w (m l) (R i j)) →
        ∀ l,Repair.recover (A i) split z encode y l=some (m l):=by
  refine ⟨_,Distance.rare (code P) hH,?_⟩
  intro w hw R
  choose A ha using fun i => Basis.plan (d:=20) (matrix P w (R i))
    (full_rank P w hw (R i)) (by decide)
  refine ⟨A,ha,?_⟩
  intro I hi
  have hrow : ∀ i m j,(A i).enc m j=Setup.projected (code P) w m (R i j) :=
    fun i m j => by rw [ha]; exact on_rows _ _ _ _ _
  have hd : ∀ i∈I,Repair.distance (A i) :=
    fun i _ => Distance.selected (code P) w hw (A i) (R i) (hrow i)
  obtain ⟨B,hb,hp,hr⟩:=Repair.v15 split hs hH hF encode he I hi A hd
  refine ⟨B,hb,hp,?_⟩
  intro z hz i h m y S hS hy
  exact hr z hz i h m y S hS (fun l j hj => (hy l j hj).trans (hrow i (m l) j).symm)
end
end Quad.OuterEnd
end SourceQuadOuterEnd
section SourceQuadBatch
namespace Quad.Batch
open Finset Polynomial
noncomputable section
variable {F:Type} [Field F] {b:Nat}
def poly (c:F) (a:Fin b→F):Polynomial F :=
  C c + ∑ i,C (a i) * X^(i.val+1)
def total (c:F) (a:Fin b→F) (z:F):F :=
  c + ∑ i,a i * z^(i.val+1)
theorem poly_eval (c:F) (a:Fin b→F) (z:F) :
    eval z (poly c a)=total c a z:=by
  simp [poly,total,eval_finsetSum]
theorem degree (c:F) (a:Fin b→F):(poly c a).natDegree≤b:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact i.isLt
theorem coefficients {c:F} {a:Fin b→F} (h:poly c a=0) :
    c=0 ∧ ∀ i,a i=0:=by
  constructor
  · have hz:=congrArg (fun p:Polynomial F => p.eval 0) h
    simpa [poly_eval,total] using hz
  intro i
  have hp:=congrArg (fun p:Polynomial F => p.coeff (i.val+1)) h
  simp only [poly,coeff_add,coeff_C,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,
    Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,zero_add,Nat.add_right_cancel_iff] at hp
  rw [sum_eq_single i] at hp
  · simpa only [ite_true] using hp
  · intro j _ hj
    have hn:i.val≠j.val:=fun he => hj (Fin.ext he.symm)
    simp [hn]
  · simp
variable [DecidableEq F]
def exceptional (c:F) (a:Fin b→F):=(poly c a).roots.toFinset
theorem count (c:F) (a:Fin b→F):(exceptional c a).card≤b :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree c a))
theorem sound {c:F} {a:Fin b→F} {z:F} (h:z∉exceptional c a)
    (hz:total c a z=0):c=0 ∧ ∀ i,a i=0:=by
  by_cases he:poly c a=0
  · exact coefficients he
  apply False.elim
  apply h
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots he).mpr
  exact (poly_eval _ _ _).trans hz
theorem all_candidates {I:Type} (S:Finset I) (c:I→F) (a:I→Fin b→F) :
    ∃ E:Finset F,E.card≤S.card*b ∧ ∀ z∉E,∀ i∈S,
    total (c i) (a i) z=0→c i=0 ∧ ∀ j,a i j=0:=by
  refine ⟨_,card_biUnion_le_card_mul S (fun i => exceptional (c i) (a i)) b
    (fun i _ => count _ _),?_⟩
  intro z hz i hi
  exact sound (fun he => hz (mem_biUnion.mpr ⟨i,hi,he⟩))
end
end Quad.Batch
end SourceQuadBatch
section SourceQuadClaim
namespace Quad.Claim
open Finset
noncomputable section
variable {F V:Type} [Field F] [AddCommGroup V] [Module F V] {b:Nat}
structure Round (F V:Type) [Field F] [AddCommGroup V] [Module F V] (b:Nat) where
  L:V →ₗ[F] F
  R:V →ₗ[F] F
  sigma:F
  c0:F
  c1:F
  probe:Fin b→V →ₗ[F] F
  first:Fin b→F
  second:Fin b→F
variable (p:Round F V b)
def claim (z:F):=p.c0 + z*(p.c1 + z*(p.sigma-p.c0))
def matchesParent (x y:V) :=
  ∀ i,p.probe i x=p.first i∧p.probe i y=p.second i
def matchesChild (z:F) (u:V) :=
  ∀ i,p.probe i u=p.first i + z*p.second i
def scalarError (z:F) (u:V):=claim p z - (p.L u + z*p.R u)
def discrepancies (z:F) (u:V) (i:Fin b) :=
  p.first i + z*p.second i - p.probe i u
def outgoing (z beta:F) (u:V):Prop :=
  claim p z + (∑ i,beta^(i.val+1)*(p.first i+z*p.second i)) =
    (p.L u + z*p.R u) + (∑ i,beta^(i.val+1)*p.probe i u)
def higher (x y:V) (i:Fin 2) :=
  if i.val=0 then p.c1 - p.L y - p.R x else p.sigma-p.c0-p.R y
theorem quadratic (x y:V) (z:F) :
    scalarError p z (x+z • y)=Batch.total (p.c0-p.L x) (higher p x y) z:=by
  simp [Batch.total,scalarError,claim,Fin.sum_univ_two,higher,map_add,map_smul]
  ring
theorem in_characteristic_two [CharP F 2] (z:F) :
    claim p z=p.c0 + z*(p.c1 + z*(p.sigma+p.c0)):=by
  have hz:(1:F)+1=0:=by simpa [one_add_one_eq_two] using (CharP.cast_eq_zero F 2)
  have h : -p.c0=p.c0:=by
    apply neg_eq_of_add_eq_zero_right
    simpa [add_mul] using congrArg (fun r => r*p.c0) hz
  rw [claim,sub_eq_add_neg,h]
theorem valid_fold (x y:V) (h:matchesParent p x y) (z:F) :
    matchesChild p z (x+z • y):=by
  intro i
  rw [map_add,map_smul,smul_eq_mul,(h i).1,(h i).2]
theorem from_two (x y:V) (a c:F) (hac:a≠c)
    (ha:matchesChild p a (x+a • y)) (hc:matchesChild p c (x+c • y)) :
    matchesParent p x y:=by
  intro i
  have hu:=ha i
  have hv:=hc i
  rw [map_add,map_smul,smul_eq_mul] at hu hv
  have hy:p.probe i y=p.second i:=by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hac)
    rw [sub_mul,sub_mul]
    have hd:=congrArg₂ (· - ·) hu hv
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at hd
    exact hd
  rw [hy] at hu
  exact ⟨add_right_cancel hu,hy⟩
variable [DecidableEq F]
theorem scalar (x y:V) : ∃ E:Finset F,E.card≤2 ∧ ∀ z∉E,
    scalarError p z (x+z • y)=0→p.L x + p.R y=p.sigma:=by
  refine ⟨_,Batch.count (p.c0-p.L x) (higher p x y),?_⟩
  intro z hz h
  rw [quadratic] at h
  obtain ⟨h₀,h₁⟩:=Batch.sound hz h
  have h₂:=h₁ 1
  simp only [higher,Fin.val_one,one_ne_zero,ite_false] at h₂
  have he:=sub_eq_iff_eq_add.mp (sub_eq_zero.mp h₂)
  rw [sub_eq_zero.mp h₀] at he
  exact (add_comm _ _).trans he.symm
theorem batch (U:Finset V) (z:F) :
    ∃ E:Finset F,E.card≤U.card*b ∧ ∀ beta∉E,∀ u∈U,
      outgoing p z beta u→scalarError p z u=0∧matchesChild p z u:=by
  obtain ⟨E,he,h⟩:=Batch.all_candidates U (scalarError p z) (discrepancies p z)
  refine ⟨E,he,?_⟩
  intro beta hb u hu ho
  have hr:Batch.total (scalarError p z u) (discrepancies p z u) beta=0:=by
    simp only [Batch.total,scalarError,discrepancies,sub_mul,sum_sub_distrib]
    simp only [outgoing] at ho
    simp_rw [mul_comm _ (beta ^ _)]
    rw [sub_add_sub_comm]
    exact sub_eq_zero.mpr ho
  obtain ⟨ht,hs⟩:=h beta hb u hu hr
  exact ⟨ht,fun i => (sub_eq_zero.mp (hs i)).symm⟩
end
end Quad.Claim
end SourceQuadClaim
