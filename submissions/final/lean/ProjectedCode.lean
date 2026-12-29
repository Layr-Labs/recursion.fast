import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
/- Whole-column list and distance bounds for the two projected codes.
   The elementary mixing argument is adapted from Quad.Tasks.Mixing in
   QuadTaskNumbers and Quad.Setup.sum_bound in QuadClaim, profile 111680622.
   We allow any number of lanes, both field representations and erasures. -/
namespace Lvm6.ProjectedCode
open Finset
noncomputable section
theorem sum_bound {α β:Type} [DecidableEq β] (s:Finset α) (f:α→Finset β)
    (p b:Nat) (h : ∀ a∈s,(f a).card * p≤b) :
    (s.biUnion f).card * p≤s.card * b:=by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] {k n M:Nat}
def mix (x:Fin n→Fin k→H):(Fin n→H) →ₗ[H] (Fin k→H) where
  toFun z := ∑ l,z l • x l
  map_add' z z':=by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' z z':=by simp only [Pi.smul_apply,smul_sum,smul_eq_mul,mul_smul,RingHom.id_apply]
def collisions (x y:Fin n→Fin k→H):=univ.filter fun z => mix x z=mix y z
theorem collision_bound (x y:Fin n→Fin k→H) (hxy:x≠y) :
    (collisions x y).card * Fintype.card H≤Fintype.card (Fin n→H):=by
  obtain ⟨l,hl⟩ : ∃ l,x l≠y l:=by
    by_contra! e
    exact hxy (funext e)
  let w:(Fin n→H):=Pi.single l 1
  have single (m:Fin n→Fin k→H):mix m w=m l:=by
    simp [mix,w,Pi.single_apply,ite_smul]
  let D:=mix x - mix y
  have hn:D w≠0:=by
    rw [show D w=x l - y l by simp only [D,LinearMap.sub_apply,single]]
    exact sub_ne_zero.mpr hl
  have he (z:(Fin n→H)) (hz:z∈collisions x y):D z=0 :=
    sub_eq_zero.mpr (mem_filter.mp hz).2
  let f:=fun z:(Fin n→H) × H => z.1 + z.2 • w
  have hi:Set.InjOn f ↑(collisions x y ×ˢ (univ:Finset H)):=by
    rintro ⟨a,s⟩ ha ⟨b,t⟩ hb h
    change a + s • w=b + t • w at h
    have hh:=congrArg D h
    rw [map_add,map_add,map_smul,map_smul,he a (mem_product.mp ha).1,
      he b (mem_product.mp hb).1] at hh
    have st:s=t:=smul_left_injective H hn (add_left_cancel hh)
    subst t
    exact Prod.ext (add_right_cancel h) rfl
  have hc:=card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hi
  simpa only [card_product,card_univ] using hc
theorem preserve (hM:M * M < Fintype.card H) (f:Fin M→Fin n→Fin k→H) (hf:Function.Injective f) :
    ∃ z:Fin n→H,Function.Injective (fun i => mix (f i) z):=by
  let I:=(univ:Finset (Fin M × Fin M)).filter fun p => p.1≠p.2
  let E:=fun p:Fin M × Fin M => collisions (f p.1) (f p.2)
  have hpair : ∀ p∈I,(E p).card * Fintype.card H≤Fintype.card (Fin n→H):=by
    intro p hp
    have hp':p.1≠p.2:=(mem_filter.mp hp).2
    exact collision_bound _ _ (hf.ne hp')
  have hs:=sum_bound I E _ _ hpair
  have hi:I.card < Fintype.card H:=by
    apply (card_filter_le _ _).trans_lt
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    exact hM
  have h:(I.biUnion E).card < (univ:Finset (Fin n→H)).card:=by
    rw [card_univ]
    apply Nat.lt_of_mul_lt_mul_right
    apply hs.trans_lt
    rw [mul_comm (Fintype.card (Fin n→H))]
    exact Nat.mul_lt_mul_of_pos_right hi Fintype.card_pos
  obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card h
  refine ⟨z,?_⟩
  intro i j e
  by_contra hij
  exact hz (mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,
    mem_filter.mpr ⟨mem_univ _,e⟩⟩)
abbrev Rows (H:Type) [Field H] (n k:ℕ):=Fin n→(Fin k→H) →ₗ[H] H
structure Scalar (r:Rows H n k) (A L z:ℕ):Prop where
  zeros : ∀ x,x≠0→(univ.filter fun j => r j x=0).card≤z
  list : ∀ y:Fin n→H,∀ S:Finset (Fin k→H),S.card=L+1 →
    ¬ ∀ x∈S,A≤(univ.filter fun j => r j x=y j).card
variable {A L z d s:ℕ} {V X:Type} [DecidableEq V]
def support (C:X→Fin n→V) (x:X) (Y:Fin n→Option V) :=
  univ.filter fun j => some (C x j)=Y j
structure Whole (C:X→Fin n→V) (A L z:ℕ):Prop where
  distance : ∀ x x',x≠x'→(univ.filter fun j => C x j=C x' j).card≤z
  list : ∀ Y:Fin n→Option V,∀ f:Fin (L+1)→X,Function.Injective f →
    ¬ ∀ i,A≤(support C (f i) Y).card
theorem Whole.card_le {C:X→Fin n→V} (hc:Whole C A L z)
    (Y:Fin n→Option V) (S:Finset X)
    (hs : ∀ x∈S,A≤(support C x Y).card):S.card≤L:=by
  classical
  by_contra! h
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (L+1))≤Fintype.card ↥S by simpa using h)
  exact hc.list Y (fun i => (f i).val) (Subtype.val_injective.comp f.injective)
    (fun i => hs _ (f i).property)
theorem Whole.unique {C:X→Fin n→V} (hc:Whole C A L z)
    (x x':X) (S:Finset (Fin n)) (hS:z < S.card)
    (h : ∀ j∈S,C x j=C x' j):x=x':=by
  by_contra ne
  exact hS.not_ge ((card_le_card (show S ⊆ univ.filter fun j => C x j=C x' j
    from fun j hj => mem_filter.mpr ⟨mem_univ _,h j hj⟩)).trans (hc.distance x x' ne))
theorem lift {r:Rows H n k} (hr:Scalar r A L z)
    (hL:(L+1)*(L+1) < Fintype.card H) (C:X→Fin n→V)
    (msg:X→Fin d→Fin k→H) (symbol:V→Fin d→H)
    (hinj:Function.Injective msg)
    (hrow : ∀ x j i,r j (msg x i)=symbol (C x j) i) :
    Whole C A L z:=by
  constructor
  · intro x x' hne
    obtain ⟨i,hi⟩:=Function.ne_iff.mp (hinj.ne hne)
    apply le_trans _ (hr.zeros _ (sub_ne_zero.mpr hi))
    refine card_le_card ?_
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_sub,hrow,hrow,(mem_filter.mp hj).2,sub_self]
  · intro y f hf ha
    obtain ⟨u,hu⟩:=preserve hL (fun i => msg (f i)) (hinj.comp hf)
    let T:=univ.image (fun i => mix (msg (f i)) u)
    let Y:=fun j => ∑ i,u i * ((y j).map symbol).getD 0 i
    apply hr.list Y T (by unfold T; rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin])
    intro x hx
    obtain ⟨a,_,rfl⟩:=mem_image.mp hx
    refine (ha a).trans (card_le_card ?_)
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change r j (∑ i,u i • msg (f a) i)=_
    unfold Y
    rw [map_sum,← (mem_filter.mp hj).2]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,hrow]
    rfl
variable {E:Type} [DecidableEq E]
def extend (r:Rows H n k) (b:E ≃ (Fin d→H)) (s:ℕ)
    (x:Fin s→Fin k→E) (j:Fin n) (i:Fin s):E :=
  b.symm fun v => r j (fun a => b (x i a) v)
theorem interleaved {r:Rows H n k} (hr:Scalar r A L z)
    (hL:(L+1)*(L+1) < Fintype.card H) (b:E ≃ (Fin d→H)) (s:ℕ) :
    Whole (extend r b s) A L z:=by
  let e:Fin (s*d) ≃ Fin s × Fin d:=finProdFinEquiv.symm
  let msg:=fun (x:Fin s→Fin k→E) (i:Fin (s*d)) (a:Fin k) =>
    b (x (e i).1 a) (e i).2
  let symbol:=fun (v:Fin s→E) (i:Fin (s*d)) => b (v (e i).1) (e i).2
  apply lift hr hL _ msg symbol
  · intro x x' h
    funext i a
    apply b.injective
    funext v
    simpa only [msg,e.apply_symm_apply] using congrFun (congrFun h (e.symm (i,v))) a
  · intro x j i
    simp only [extend,symbol,msg,Equiv.apply_symm_apply]
theorem outer {r:Rows H (2^22) 65536} (hq:Fintype.card H=2^32)
    (hr:Scalar r 211977 940 84121) (b:E ≃ (Fin 4→H)) (s:ℕ) :
    Whole (extend r b s) 211977 940 84121 :=
  interleaved hr (by rw [hq]; decide) b s
theorem middle {r:Rows H (2^21) 4096} (hq:Fintype.card H=2^64)
    (hr:Scalar r 12905 3367 5171) (b:E ≃ (Fin 2→H)) (s:ℕ) :
    Whole (extend r b s) 12905 3367 5171 :=
  interleaved hr (by rw [hq]; decide) b s
theorem wordList {ι:Type} [Fintype ι] [DecidableEq ι] [Fintype V] (e:ι ≃ Fin n)
    (C:X→Fin n→V) (h:Whole C A L z)
    (S:Set (ι→V)) [DecidablePred (· ∈ S)]
    (hs : ∀ c∈S,∃ x,∀ j,C x (e j)=c j)
    (y:ι→V) :
    (univ.filter fun c:ι→V => c∈S∧A≤(univ.filter fun j => c j=y j).card).card≤L:=by
  classical
  let B:=univ.filter fun c:ι→V => c∈S∧A≤(univ.filter fun j => c j=y j).card
  by_contra! hh
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (L+1))≤Fintype.card ↥B by simpa only [Fintype.card_fin,
      Fintype.card_coe,B] using (Nat.succ_le_of_lt hh))
  have hf (i:Fin (L+1)):=(mem_filter.mp (f i).property).2
  choose x hx using fun i => hs _ (hf i).1
  apply h.list (fun j => some (y (e.symm j))) x
  · intro i i' hxx
    apply f.injective
    apply Subtype.ext
    funext j
    exact (hx i j).symm.trans ((congrArg (fun a => C a (e j)) hxx).trans (hx i' j))
  intro i
  refine (hf i).2.trans (card_le_card_of_injOn e ?_ e.injective.injOn)
  intro j hj
  apply mem_filter.mpr
  exact ⟨mem_univ _,by simp only [hx,(mem_filter.mp hj).2,e.symm_apply_apply]⟩
def extendOne (r:Rows H n k) (b:E ≃ (Fin d→H)) (x:Fin k→E) (j:Fin n):E :=
  b.symm fun v => r j (fun a => b (x a) v)
theorem single {r:Rows H n k} (hr:Scalar r A L z)
    (hL:(L+1)*(L+1) < Fintype.card H) (b:E ≃ (Fin d→H)) :
    Whole (extendOne r b) A L z:=by
  apply lift hr hL _ (fun x i a => b (x a) i) b
  · intro x x' h
    funext j
    apply b.injective
    funext i
    exact congrFun (congrFun h i) j
  · intro x j i
    simp only [extendOne,Equiv.apply_symm_apply]
end
end Lvm6.ProjectedCode
