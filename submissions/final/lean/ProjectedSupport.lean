import LvmWhirCounting
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace

-- ProjectedMatrix.lean
section
namespace ProjectedMatrix
open Finset
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
section Shear
variable {ι:Type} [Fintype ι]
def rowSum (a v:ι→F):F := ∑ i,a i * v i
def act (R:ι→ι→F) (v:ι→F) (i:ι):F := ∑ j,R i j * v j
def adj (R:ι→ι→F) (a:ι→F) (j:ι):F := ∑ i,a i * R i j
omit [CharP F 2] in
theorem adj_eq (a v:ι→F) (R:ι→ι→F) :
    rowSum a (act R v)=rowSum (adj R a) v:=by
  simp only [rowSum,act,adj,mul_sum,sum_mul,mul_assoc]
  exact Finset.sum_comm
theorem shear_total (a b u v:ι→F) (R:ι→ι→F) :
    rowSum a (fun i => u i + act R v i) +
      rowSum (fun i => b i + adj R a i) v=rowSum a u + rowSum b v:=by
  have h:=adj_eq a v R
  unfold rowSum at h ⊢
  simp only [mul_add,add_mul,sum_add_distrib]
  rw [h,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
omit [CharP F 2] in
theorem shear_eval (a b u v:ι→F) (x:F) :
    rowSum (fun i => a i + x * b i) (fun i => u i + x * v i) =
      rowSum a u + x * (rowSum b u + rowSum a v + x * rowSum b v):=by
  simp only [rowSum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
theorem shear_check (a b u v:ι→F) (R:ι→ι→F) (x:F) :
    let u':=fun i => u i + act R v i
    let b':=fun i => b i + adj R a i
    let σ:=rowSum a u + rowSum b v
    let g₀:=rowSum a u'
    let g₁:=rowSum b' u' + rowSum a v
    rowSum (fun i => a i + x * b' i) (fun i => u' i + x * v i) =
      g₀ + x * (g₁ + x * (σ + g₀)):=by
  dsimp only
  rw [shear_eval,← shear_total a b u v R,add_right_comm
    (rowSum a (fun i => u i + act R v i)) (rowSum (fun i => b i + adj R a i) v),
    CharTwo.add_self_eq_zero,zero_add]
theorem shear_bad [Fintype F] [DecidableEq F]
    (σ g₀ g₁ c₀ c₁ c₂:F) (wrong:σ≠c₀ + c₂) :
    (univ.filter fun x:F =>
      g₀ + x * (g₁ + x * (σ + g₀))=c₀ + x * (c₁ + x * c₂)).card≤2:=by
  let r:Fin 3→F := ![g₀,g₁,σ + g₀]
  let c:Fin 3→F := ![c₀,c₁,c₂]
  have ne:r≠c:=by
    intro h
    have h₀:g₀=c₀:=congrFun h 0
    have h₂:σ + g₀=c₂:=congrFun h 2
    apply wrong
    rw [← h₀,← h₂,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  exact LeanVM.Protocol.Whir.card_quadratic_eq_le r c ne
end Shear
theorem trace_check (a₀ b₀ a₁ b₁ u₀ v₀ u₁ v₁ x y z:F) :
    let σ:=a₀*u₀ + b₀*v₀ + a₁*u₁ + b₁*v₁
    let gx:=(a₀*v₀ + b₁*u₁) + (a₁*v₁ + b₀*u₀)
    let gy:=a₀*v₁ + b₀*u₁
    let gz:=a₁*v₀ + b₁*u₀
    let gd:=b₀*v₀ + b₁*v₁
    (a₀ + (x*b₀ + z*b₁)) * (u₀ + (x*v₀ + y*v₁)) +
      (a₁ + (y*b₀ + x*b₁)) * (u₁ + (z*v₀ + x*v₁)) =
    σ + gd + gx*x + gy*y + gz*z + (x*x + y*z)*gd:=by
  dsimp only
  let e:=x*y*b₀*v₁ + x*z*b₁*v₀ - (b₀*v₀ + b₁*v₁)
  have h:e + e=0:=CharTwo.add_self_eq_zero e
  apply sub_eq_zero.mp
  rw [← h]
  dsimp only [e]
  ring
def discrepancy (δ a b c d:F) (p:F × F × F):F :=
  (δ + d) + a*p.1 + b*p.2.1 + c*p.2.2 + (p.1*p.1 + p.2.1*p.2.2)*d
omit [CharP F 2] in
theorem trace_distinct [Fintype F] [DecidableEq F]
    (δ a b c d:F) (wrong:a=0→b=0→c=0→d=0→δ≠0) :
    (univ.filter fun p => discrepancy δ a b c d p=0).card ≤
      Fintype.card F ^ 2 * 2:=by
  let S:=univ.filter fun p => discrepancy δ a b c d p=0
  change S.card≤_
  have small:(univ:Finset (F × F)).card≤Fintype.card F ^ 2 * 2:=by
    rw [card_univ,Fintype.card_prod,pow_two]
    omega
  by_cases both:a=0∧d=0
  · obtain ⟨rfl,rfl⟩:=both
    have hz (p) (hp:p∈S):δ + b*p.2.1 + c*p.2.2=0:=by
      simpa only [discrepancy,add_zero,zero_mul,mul_zero] using (mem_filter.mp hp).2
    by_cases hb:b=0
    · refine le_trans (card_le_card_of_injOn (fun p:F × F × F => (p.1,p.2.1))
        (fun _ _ => mem_univ _) ?_) small
      intro p hp r hr e
      have hc:c≠0:=by
        intro h
        exact wrong rfl hb h rfl (by simpa [hb,h] using hz p hp)
      change (p.1,p.2.1)=(r.1,r.2.1) at e
      obtain ⟨e₀,e₁⟩:=Prod.mk.inj e
      have h:=hz p hp
      rw [e₁] at h
      exact Prod.ext e₀ (Prod.ext e₁ (mul_left_cancel₀ hc
        (add_left_cancel (h.trans (hz r hr).symm))))
    · refine le_trans (card_le_card_of_injOn (fun p:F × F × F => (p.1,p.2.2))
        (fun _ _ => mem_univ _) ?_) small
      intro p hp r hr e
      change (p.1,p.2.2)=(r.1,r.2.2) at e
      obtain ⟨e₀,e₂⟩:=Prod.mk.inj e
      have h:=hz p hp
      rw [e₂] at h
      exact Prod.ext e₀ (Prod.ext (mul_left_cancel₀ hb
        (add_left_cancel (add_right_cancel (h.trans (hz r hr).symm)))) e₂)
  · let slice:=fun t:F × F => S.filter fun p => p.2=t
    have sub:S ⊆ univ.biUnion slice:=fun p hp =>
      mem_biUnion.mpr ⟨p.2,mem_univ _,mem_filter.mpr ⟨hp,rfl⟩⟩
    have two (t:F × F):(slice t).card≤2:=by
      let coeff:Fin 3→F := ![(δ+d) + b*t.1 + c*t.2 + t.1*t.2*d,a,d]
      have hn:coeff≠(0:Fin 3→F) :=
        fun h => both ⟨congrFun h 1,congrFun h 2⟩
      refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
        (LeanVM.Protocol.Whir.card_quadratic_eq_le coeff 0 hn)
      · intro p hp
        obtain ⟨hs,ht⟩:=mem_filter.mp hp
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        change (δ+d) + b*t.1 + c*t.2 + t.1*t.2*d + p.1*(a + p.1*d) =
          0 + p.1*(0 + p.1*0)
        rw [← ht]
        simp only [mul_zero,add_zero]
        refine Eq.trans ?_ (show discrepancy δ a b c d p=0 from (mem_filter.mp hs).2)
        unfold discrepancy
        ring
      · intro p hp r hr e
        exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul univ slice 2
      (fun t _ => two t)).trans ?_)
    simp only [card_univ,Fintype.card_prod,pow_two,le_refl]
omit [CharP F 2] in
theorem trace_bad [Fintype F] [DecidableEq F]
    (δ a b c d:F) (wrong:δ≠0) :
    (univ.filter fun p => discrepancy δ a b c d p=0).card ≤
      Fintype.card F ^ 2 * 2 :=
  trace_distinct δ a b c d (fun _ _ _ _ => wrong)
end
end ProjectedMatrix
end

-- ProjectedTraceCount.lean
section
namespace ProjectedMatrix
open Finset
noncomputable section
variable {F:Type} [Field F]
def dot2 (l v:F × F):=l.1*v.1 + l.2*v.2
def view (l:F × F) (p:F × F × F):F × F :=
  (l.1*p.1 + l.2*p.2.2,l.1*p.2.1 + l.2*p.1)
def action (p:F × F × F) (v:F × F):F × F :=
  (p.1*v.1 + p.2.1*v.2,p.2.2*v.1 + p.1*v.2)
theorem view_unique [CharP F 2] {l v:F × F} {p q:F × F × F}
    (hn:dot2 l v≠0) (hv:view l p=view l q)
    (ha:action p v=action q v):p=q:=by
  let d:=l.1*v.1 - l.2*v.2
  have hd:d≠0:=by
    dsimp only [d]
    rw [CharTwo.sub_eq_add]
    exact hn
  have hx (r:F × F × F) :
      d*r.1=v.1*(view l r).1 - l.2*(action r v).2:=by
    dsimp only [d,view,action]
    ring
  have hy (r:F × F × F) :
      d*r.2.1=v.1*(view l r).2 - l.2*(action r v).1:=by
    dsimp only [d,view,action]
    ring
  have hz (r:F × F × F) :
      d*r.2.2=l.1*(action r v).2 - v.2*(view l r).1:=by
    dsimp only [d,view,action]
    ring
  refine Prod.ext (mul_left_cancel₀ hd ?_) (Prod.ext (mul_left_cancel₀ hd ?_) (mul_left_cancel₀ hd ?_))
  · rw [hx p,hx q,hv,ha]
  · rw [hy p,hy q,hv,ha]
  · rw [hz p,hz q,hv,ha]
variable [Fintype F] [DecidableEq F]
theorem zero_rows (v:F × F) (hv:v≠0) :
    (univ.filter fun l:F × F => dot2 l v=0).card≤Fintype.card F:=by
  rw [← card_univ]
  by_cases h:v.1=0
  · have h':v.2≠0:=fun he => hv (Prod.ext h he)
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    intro l hl r hr e
    have a:=(mem_filter.mp hl).2
    have b:=(mem_filter.mp hr).2
    unfold dot2 at a b
    change l.1=r.1 at e
    rw [e] at a
    exact Prod.ext e (mul_right_cancel₀ h' (add_left_cancel (a.trans b.symm)))
  · refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro l hl r hr e
    have a:=(mem_filter.mp hl).2
    have b:=(mem_filter.mp hr).2
    unfold dot2 at a b
    change l.2=r.2 at e
    rw [e] at a
    exact Prod.ext (mul_right_cancel₀ h (add_right_cancel (a.trans b.symm))) e
variable [CharP F 2]
theorem fixed_row {L:ℕ} (l:F × F) (S:Finset (F × F × F))
    (choices:F × F→Finset ((F × F) × (F × F)))
    (size : ∀ t,(choices t).card≤L)
    (cover : ∀ p∈S,∃ e∈choices (view l p),
      dot2 l e.1≠0∧action p e.1=e.2) :
    S.card≤Fintype.card F ^ 2 * L:=by
  let fiber:=fun (t:F × F) (e:(F × F) × (F × F)) =>
    S.filter fun p => view l p=t∧dot2 l e.1≠0∧action p e.1=e.2
  have one (t:F × F) (e:(F × F) × (F × F)):(fiber t e).card≤1:=by
    refine card_le_one.mpr ?_
    intro p hp q hq
    obtain ⟨h₁,h₂,h₃⟩:=(mem_filter.mp hp).2
    obtain ⟨h₄,_,h₅⟩:=(mem_filter.mp hq).2
    exact view_unique h₂ (h₁.trans h₄.symm) (h₃.trans h₅.symm)
  let candidates:=fun t => (choices t).biUnion (fiber t)
  have small (t:F × F):(candidates t).card≤L:=by
    refine (card_biUnion_le_card_mul (choices t) (fiber t) 1 (fun e _ => one t e)).trans ?_
    simpa only [mul_one] using size t
  have sub:S ⊆ univ.biUnion candidates:=by
    intro p hp
    obtain ⟨e,he,hn,ha⟩:=cover p hp
    exact mem_biUnion.mpr ⟨view l p,mem_univ _,mem_biUnion.mpr
      ⟨e,he,mem_filter.mpr ⟨hp,rfl,hn,ha⟩⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul univ candidates L
    (fun t _ => small t)).trans ?_)
  simp only [card_univ,Fintype.card_prod,pow_two,le_refl]
theorem trace_lift_count {n L:ℕ} (S:Finset (F × F × F))
    (guard:(F × F × F)→Finset (F × F))
    (few : ∀ p∈S,(guard p).card≤n+1)
    (nz : ∀ p∈S,∀ v∈guard p,v≠0)
    (choices:(F × F)→(F × F)→Finset ((F × F) × (F × F)))
    (size : ∀ l t,(choices l t).card≤L)
    (cover : ∀ p∈S,∀ l,(∀ v∈guard p,dot2 l v≠0) →
      ∃ e∈choices l (view l p),dot2 l e.1≠0∧action p e.1=e.2) :
    let q:=Fintype.card F
    S.card * (q^2 - (n+1)*q)≤q^2 * (q^2*L):=by
  classical
  let q:=Fintype.card F
  let hidden:=fun (p:F × F × F) (l:F × F) => ∃ v∈guard p,dot2 l v=0
  let count:=fun (p:F × F × F) (l:F × F) => if ¬ hidden p l then 1 else (0:ℕ)
  have lower (p) (hp:p∈S):q^2 - (n+1)*q ≤ ∑ l,count p l:=by
    have lost:(univ.filter (hidden p)).card≤(n+1)*q:=by
      refine le_trans (LeanVM.Protocol.Whir.card_filter_exists_le (guard p)
        (fun v l => dot2 l v=0) (N:=q) (fun v hv => zero_rows v (nz p hp v hv))) ?_
      exact Nat.mul_le_mul_right q (few p hp)
    have partition:=card_filter_add_card_filter_not (s:=(univ:Finset (F × F))) (hidden p)
    rw [card_univ,Fintype.card_prod] at partition
    change _ + _=q*q at partition
    simp only [count,← Finset.card_filter,pow_two]
    omega
  have upper (l):(∑ p∈S,count p l)≤q^2 * L:=by
    simp only [count,← Finset.card_filter]
    apply fixed_row l _ (choices l) (size l)
    intro p hp
    obtain ⟨hs,hg⟩:=mem_filter.mp hp
    exact cover p hs l (fun v hv he => hg ⟨v,hv,he⟩)
  calc
    S.card * (q^2 - (n+1)*q) = ∑ _p∈S,(q^2 - (n+1)*q):=by
      rw [sum_const,smul_eq_mul]
    _ ≤ ∑ p∈S,∑ l,count p l:=sum_le_sum lower
    _ = ∑ l,∑ p∈S,count p l:=sum_comm
    _ ≤ ∑ _l:F × F,q^2 * L:=sum_le_sum (fun l _ => upper l)
    _=q^2 * (q^2 * L):=by
      rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul,pow_two]
end
end ProjectedMatrix
end

-- ProjectedShear.lean
section
namespace ProjectedMatrix
open Finset
noncomputable section
abbrev ShearMatrix (b:ℕ) (F:Type):=Fin 4→Fin b→F
variable {F:Type} [Field F] {b:ℕ}
def shearP (_hb:4≤b) (R:ShearMatrix b F) (x:F) (i j:Fin b):F :=
  (if h:i.val < 4 then R ⟨i.val,h⟩ j else 0) + if i=j then x else 0
namespace Sparse
abbrev Vec (b:ℕ) (F:Type):=Fin b→F
def pad (_hb:4≤b) (y:Vec 4 F) (i:Fin b):F :=
  if h:i.val < 4 then y ⟨i.val,h⟩ else 0
def push (R:ShearMatrix b F) (t:Fin b) (y:Vec 4 F):ShearMatrix b F :=
  fun i j => R i j + if j=t then y i else 0
theorem shifted (hb:4≤b) (R:ShearMatrix b F) (x:F) (t:Fin b)
    (y:Vec 4 F) (i j:Fin b) :
    shearP hb (push R t y) x i j =
      shearP hb R x i j + if j=t then pad hb y i else 0:=by
  by_cases hi:i.val < 4 <;> by_cases hj:j=t <;>
    simp [shearP,push,pad,hi,hj,add_right_comm]
theorem view_push (hb:4≤b) (R:ShearMatrix b F) (x:F) (t:Fin b)
    (l:Vec b F) (y:Vec 4 F) (hy:rowSum l (pad hb y)=0) :
    adj (shearP hb (push R t y) x) l=adj (shearP hb R x) l:=by
  funext j
  by_cases h:j=t
  · unfold rowSum at hy
    simp only [adj,shifted,ite_eq_left h,mul_add,sum_add_distrib,hy,add_zero]
  · simp only [adj,shifted,ite_eq_right h,add_zero]
theorem act_push (hb:4≤b) (R:ShearMatrix b F) (x:F) (t:Fin b)
    (v:Vec b F) (y:Vec 4 F) (i:Fin b) :
    act (shearP hb (push R t y) x) v i =
      act (shearP hb R x) v i + pad hb y i * v t:=by
  simp [act,shifted,add_mul,sum_add_distrib,ite_mul]
theorem recover (hb:4≤b) (x:F) (t:Fin b) (v:Vec b F) (hv:v t≠0)
    {R R':ShearMatrix b F} {y y':Vec 4 F}
    (hR:push R t y=push R' t y')
    (ha:act (shearP hb R x) v=act (shearP hb R' x) v):R=R'∧y=y':=by
  have hy:y=y':=by
    funext i
    let j:Fin b:=⟨i.val,lt_of_lt_of_le i.isLt hb⟩
    have he:=congrArg (fun B => act (shearP hb B x) v j) hR
    rw [act_push,act_push,ha] at he
    have hh:=mul_right_cancel₀ hv (add_left_cancel he)
    simpa only [pad,j,dite_eq_left i.isLt] using hh
  refine ⟨?_,hy⟩
  subst y'
  funext i j
  exact add_right_cancel (congrFun (congrFun hR i) j)
variable [Fintype F] [DecidableEq F]
def kernel (hb:4≤b) (l:Vec b F) :=
  univ.filter fun y:Vec 4 F => rowSum l (pad hb y)=0
theorem kernel_card (hb:4≤b) (l:Vec b F) :
    Fintype.card F ^ 3≤(kernel hb l).card:=by
  classical
  let f (y:Vec 4 F):=rowSum l (pad hb y)
  have hs (s:F) : ∃ z,∀ y,f y=s→f z=s:=by
    by_cases h : ∃ y,f y=s
    · obtain ⟨z,hz⟩:=h
      exact ⟨z,fun _ _ => hz⟩
    · exact ⟨0,fun y hy => False.elim (h ⟨y,hy⟩)⟩
  choose rep hr using hs
  have hsub (y z:Vec 4 F):f (y-z)=f y - f z:=by
    have hp:pad hb (y-z)=pad hb y - pad hb z:=by
      funext i
      by_cases hi:i.val < 4 <;> simp [pad,hi]
    simp only [f,rowSum,hp,Pi.sub_apply,mul_sub,sum_sub_distrib]
  let tag (y:Vec 4 F):=(y - rep (f y),f y)
  have h:(univ:Finset (Vec 4 F)).card ≤
      (kernel hb l ×ˢ (univ:Finset F)).card:=by
    refine card_le_card_of_injOn tag ?_ ?_
    · intro y _
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      change f (y - rep (f y))=0
      rw [hsub,hr (f y) y rfl,sub_self]
    · intro y _ z _ he
      have h₁:f y=f z:=congrArg Prod.snd he
      have h₂:y - rep (f y)=z - rep (f z):=congrArg Prod.fst he
      rw [h₁] at h₂
      exact sub_left_inj.mp h₂
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,card_product,card_univ] at h
  rw [pow_succ (Fintype.card F) 3] at h
  exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
theorem hidden_row (v:Vec b F) (hv:v≠0) :
    (univ.filter fun l:Vec b F => rowSum l v=0).card * Fintype.card F ≤
      Fintype.card (Vec b F):=by
  obtain ⟨i,hi⟩ : ∃ i,v i≠0:=by
    by_contra! h
    exact hv (funext h)
  let translate (p:Vec b F × F):=fun j => p.1 j + if j=i then p.2 else 0
  have eval (p:Vec b F × F) :
      rowSum (translate p) v=rowSum p.1 v + p.2 * v i:=by
    simp [translate,rowSum,add_mul,ite_mul,sum_add_distrib]
  rw [← card_univ,← card_product,← card_univ]
  refine card_le_card_of_injOn translate (fun _ _ => mem_univ _) ?_
  intro p hp q hq e
  have h₁:=(mem_filter.mp (mem_product.mp hp).1).2
  have h₂:=(mem_filter.mp (mem_product.mp hq).1).2
  have hh:=(eval p).symm.trans ((congrArg (fun z => rowSum z v) e).trans (eval q))
  rw [h₁,h₂] at hh
  have hs:=mul_right_cancel₀ hi (add_left_cancel hh)
  refine Prod.ext (funext fun j => ?_) hs
  have he:=congrFun e j
  unfold translate at he
  rw [hs] at he
  exact add_right_cancel he
theorem fixed_row (hb:4≤b) (x:F) (l:Vec b F) {L:ℕ}
    (S:Finset (ShearMatrix b F))
    (choices:Vec b F→Finset (Vec b F × Vec b F))
    (size : ∀ t,(choices t).card≤L)
    (cover : ∀ R∈S,∃ e∈choices (adj (shearP hb R x) l),
      e.1≠0∧act (shearP hb R x) e.1=e.2) :
    S.card * Fintype.card F ^ 3≤Fintype.card (ShearMatrix b F) * L:=by
  classical
  let view (R:ShearMatrix b F):=adj (shearP hb R x) l
  have pick (R:ShearMatrix b F) : ∃ e:Vec b F × Vec b F,R∈S →
      e∈choices (view R)∧e.1≠0∧act (shearP hb R x) e.1=e.2:=by
    by_cases h:R∈S
    · obtain ⟨e,he,hn,ha⟩:=cover R h
      exact ⟨e,fun _ => ⟨he,hn,ha⟩⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  choose witness hw using pick
  have point (v:Vec b F) : ∃ i,v≠0→v i≠0:=by
    by_cases h:v=0
    · exact ⟨⟨0,lt_of_lt_of_le (by decide:0 < 4) hb⟩,fun h' => False.elim (h' h)⟩
    have : ∃ i,v i≠0:=by
      by_contra! he
      exact h (funext he)
    obtain ⟨i,hi⟩:=this
    exact ⟨i,fun _ => hi⟩
  choose pivot hp using point
  let pack (p:ShearMatrix b F × Vec 4 F) :=
    (push p.1 (pivot (witness p.1).1) p.2,witness p.1)
  let options (R:ShearMatrix b F):=(choices (view R)).image (fun e => (R,e))
  have hi:(S ×ˢ kernel hb l).card≤(univ.biUnion options).card:=by
    refine card_le_card_of_injOn pack ?_ ?_
    · intro p h
      obtain ⟨hS,hK⟩:=mem_product.mp h
      obtain ⟨hC,_,_⟩:=hw _ hS
      refine mem_biUnion.mpr ⟨(pack p).1,mem_univ _,mem_image.mpr ⟨witness p.1,?_,rfl⟩⟩
      change witness p.1∈choices (adj (shearP hb (push p.1 _ p.2) x) l)
      rw [view_push hb _ _ _ _ _ (mem_filter.mp hK).2]
      exact hC
    · intro p hp' q hq he
      have h₁:=hw _ (mem_product.mp hp').1
      have h₂:=hw _ (mem_product.mp hq).1
      have hw':witness p.1=witness q.1:=congrArg Prod.snd he
      have hr:push p.1 (pivot (witness p.1).1) p.2 =
          push q.1 (pivot (witness q.1).1) q.2:=congrArg Prod.fst he
      rw [← hw'] at h₂ hr
      obtain ⟨ha,hb'⟩:=recover hb x _ _ (hp _ h₁.2.1) hr (h₁.2.2.trans h₂.2.2.symm)
      exact Prod.ext ha hb'
  rw [card_product] at hi
  refine (Nat.mul_le_mul_left S.card (kernel_card hb l)).trans (hi.trans ?_)
  rw [← card_univ]
  exact card_biUnion_le_card_mul _ _ _ fun R _ => card_image_le.trans (size (view R))
theorem preserved {n:ℕ} (G:Finset (Vec b F)) (hG:G.card≤n)
    (hn : ∀ v∈G,v≠0) :
    let q:=Fintype.card F
    let good (l:Vec b F) := ¬ ∃ v∈G,rowSum l v=0
    Fintype.card (Vec b F) * (q-n)≤(∑ l,if good l then 1 else (0:ℕ)) * q:=by
  classical
  let q:=Fintype.card F
  let V:=Fintype.card (Vec b F)
  let hidden (l:Vec b F) := ∃ v∈G,rowSum l v=0
  have lost:(univ.filter hidden).card * q≤V * n:=by
    have h:=LeanVM.Protocol.Whir.card_filter_exists_le G (fun v l => rowSum l v=0)
      (N:=V / q) (fun v hv => (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
        (hidden_row v (hn v hv)))
    refine (Nat.mul_le_mul_right q h).trans ?_
    rw [Nat.mul_assoc,Nat.mul_comm V n]
    exact Nat.mul_le_mul hG (Nat.div_mul_le_self _ _)
  have h:=card_filter_add_card_filter_not (s:=(univ:Finset (Vec b F))) hidden
  rw [card_univ] at h
  change V * (q-n)≤(∑ l,if ¬ hidden l then 1 else (0:ℕ)) * q
  rw [← card_filter,Nat.mul_sub,Nat.sub_le_iff_le_add]
  calc
    V * q=((univ.filter fun l => ¬ hidden l).card + (univ.filter hidden).card) * q:=by
      rw [Nat.add_comm,h]
    _≤_:=by rw [Nat.add_mul]; exact Nat.add_le_add_left lost _
theorem fixed_scalar (hb:4≤b) (x:F) {n L:ℕ} (S:Finset (ShearMatrix b F))
    (guard:ShearMatrix b F→Finset (Vec b F))
    (few : ∀ R∈S,(guard R).card≤n)
    (nz : ∀ R∈S,∀ v∈guard R,v≠0)
    (choices:Vec b F→Vec b F→Finset (Vec b F × Vec b F))
    (size : ∀ l t,(choices l t).card≤L)
    (cover : ∀ R∈S,∀ l,(∀ v∈guard R,rowSum l v≠0) →
      ∃ e∈choices l (adj (shearP hb R x) l),
        e.1≠0∧act (shearP hb R x) e.1=e.2) :
    let q:=Fintype.card F
    S.card * (q^2 * (q-n))≤Fintype.card (ShearMatrix b F) * L:=by
  classical
  let q:=Fintype.card F
  let V:=Fintype.card (Vec b F)
  let M:=Fintype.card (ShearMatrix b F)
  let count (R:ShearMatrix b F) (l:Vec b F) :=
    if ¬ ∃ v∈guard R,rowSum l v=0 then 1 else (0:ℕ)
  have lower (R) (hr:R∈S):V * (q-n)≤(∑ l,count R l)*q :=
    preserved (guard R) (few R hr) (nz R hr)
  have upper (l):(∑ R∈S,count R l) * q^3≤M * L:=by
    simp only [count,← card_filter]
    apply fixed_row hb x l _ (choices l) (size l)
    intro R hr
    obtain ⟨hs,hg⟩:=mem_filter.mp hr
    exact cover R hs l (fun v hv e => hg ⟨v,hv,e⟩)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < V from Fintype.card_pos)
  calc
    V * (S.card * (q^2 * (q-n))) =
        (∑ _R∈S,V*(q-n)) * q^2:=by rw [sum_const,smul_eq_mul]; ring
    _≤(∑ R∈S,(∑ l,count R l)*q) * q^2 :=
      Nat.mul_le_mul_right _ (sum_le_sum lower)
    _ = ∑ l,(∑ R∈S,count R l) * q^3:=by
      rw [← sum_mul,sum_comm,← sum_mul,Nat.mul_assoc,Nat.mul_comm q (q^2),← pow_succ]
    _ ≤ ∑ _l:Vec b F,M * L:=sum_le_sum fun l _ => upper l
    _=V * (M * L):=by rw [sum_const,smul_eq_mul,card_univ]
end Sparse
variable [Fintype F] [DecidableEq F]
theorem shear_lift_count (hb:4≤b) {n L:ℕ}
    (S:F→Finset (ShearMatrix b F))
    (guard:F→ShearMatrix b F→Finset (Fin b→F))
    (few : ∀ x,∀ R∈S x,(guard x R).card≤n)
    (nz : ∀ x,∀ R∈S x,∀ v∈guard x R,v≠0)
    (choices:(Fin b→F)→(Fin b→F)→Finset ((Fin b→F) × (Fin b→F)))
    (size : ∀ l t,(choices l t).card≤L)
    (cover : ∀ x,∀ R∈S x,∀ l,(∀ v∈guard x R,rowSum l v≠0) →
      ∃ e∈choices l (adj (shearP hb R x) l),
        e.1≠0∧act (shearP hb R x) e.1=e.2) :
    let q:=Fintype.card F
    (univ.biUnion S).card * (q*(q-n))≤Fintype.card (ShearMatrix b F) * L:=by
  classical
  let q:=Fintype.card F
  let M:=Fintype.card (ShearMatrix b F)
  have each (x:F):=Sparse.fixed_scalar hb x (S x) (guard x) (few x) (nz x)
    choices size (cover x)
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < q from Fintype.card_pos)
  calc
    (univ.biUnion S).card * (q*(q-n)) * q =
        (univ.biUnion S).card * (q^2*(q-n)):=by ring
    _≤(∑ x,(S x).card) * (q^2*(q-n)):=Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ x,(S x).card * (q^2*(q-n)):=sum_mul _ _ _
    _ ≤ ∑ _x:F,M * L:=sum_le_sum fun x _ => each x
    _=M * L * q:=by rw [sum_const,smul_eq_mul,card_univ,Nat.mul_comm]
def readShear (p b:ℕ) (w:Fin (p + 4*b)→F):ShearMatrix b F :=
  fun i j => w ⟨p + (i.val*b + j.val),by
    have h:(i.val+1)*b≤4*b:=Nat.mul_le_mul_right b i.isLt
    rw [Nat.add_mul,Nat.one_mul] at h
    omega⟩
def readParity (p b:ℕ) (w:Fin (p + 4*b)→F):Fin p→F :=
  fun i => w ⟨i.val,by omega⟩
omit [Field F] [Fintype F] [DecidableEq F] in
theorem read_shear_injective (p:ℕ) (hb:4≤b) :
    Function.Injective (fun w:Fin (p+4*b)→F => (readParity p b w,readShear p b w)):=by
  intro w w' eq
  have hp:readParity p b w=readParity p b w':=congrArg Prod.fst eq
  have hr:readShear p b w=readShear p b w':=congrArg Prod.snd eq
  funext i
  by_cases hi:i.val < p
  · exact congrFun hp ⟨i.val,hi⟩
  let a:=i.val - p
  have hpos:0 < b:=by omega
  let r:Fin 4:=⟨a / b,(Nat.div_lt_iff_lt_mul hpos).mpr (by unfold a; omega)⟩
  let c:Fin b:=⟨a % b,Nat.mod_lt _ hpos⟩
  have pos:p + (r.val * b + c.val)=i.val:=by
    change p + (a/b * b + a%b)=_
    rw [Nat.mul_comm _ b,Nat.div_add_mod,Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
  have h:=congrFun (congrFun hr r) c
  unfold readShear at h
  have e:(⟨p + (r.val*b + c.val),by rw [pos]; exact i.isLt⟩:Fin (p+4*b))=i :=
    Fin.ext pos
  simpa only [e] using h
omit [Field F]
theorem shear_tapes (p:ℕ) (hb:4≤b) (S:Finset (ShearMatrix b F)) :
    (univ.filter fun w => readShear p b w∈S).card≤Fintype.card F ^ p * S.card:=by
  let dom:=(univ:Finset (Fin p→F)) ×ˢ S
  have count:dom.card=Fintype.card F ^ p * S.card:=by
    rw [show dom=(univ:Finset (Fin p→F)) ×ˢ S from rfl,card_product,
      card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [← count]
  exact card_le_card_of_injOn _ (fun _ hw =>
    mem_product.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩)
    (read_shear_injective p hb).injOn
omit [DecidableEq F] in
theorem shear_matrix_card (b:ℕ) :
    Fintype.card (ShearMatrix b F)=Fintype.card F ^ (4*b):=by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,Nat.mul_comm b 4]
omit [DecidableEq F] in
theorem read_shear_bijective (p:ℕ) (hb:4≤b) :
    Function.Bijective (fun w:Fin (p+4*b)→F => (readParity p b w,readShear p b w)):=by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨read_shear_injective p hb,?_⟩
  rw [Fintype.card_prod,shear_matrix_card,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin,pow_add]
theorem parity_tapes (p:ℕ) (hb:4≤b) (S:Finset (Fin p→F)) :
    (univ.filter fun w => readParity p b w∈S).card≤S.card * Fintype.card F ^ (4*b):=by
  let dom:=S ×ˢ (univ:Finset (ShearMatrix b F))
  have count:dom.card=S.card * Fintype.card F ^ (4*b):=by
    rw [show dom=S ×ˢ (univ:Finset (ShearMatrix b F)) from rfl,card_product,
      card_univ,shear_matrix_card]
  rw [← count]
  exact card_le_card_of_injOn _ (fun _ hw =>
    mem_product.mpr ⟨(mem_filter.mp hw).2,mem_univ _⟩)
    (read_shear_injective p hb).injOn
inductive ShearDraw:ℕ→ℕ→ℕ→ℕ→Prop where
  | outerFirst:ShearDraw 60 8 (2^22) 940
  | outerSecond:ShearDraw 0 4 (2^22) 940
  | middleFirst:ShearDraw 0 8 (2^21) 3367
  | middleSecond:ShearDraw 0 4 (2^21) 3367
theorem shear_draw_count {p n L:ℕ} (draw:ShearDraw p b n L)
    (field_size:Fintype.card F=2^128) (S:Finset (ShearMatrix b F))
    (h:S.card * (Fintype.card F * (Fintype.card F-n)) ≤
        Fintype.card (ShearMatrix b F) * L) :
    let q:ℕ:=2^128
    (univ.filter fun w => readShear p b w∈S).card * (q*(q-n)) ≤
      q^(p+4*b) * L:=by
  have hb:4≤b:=by cases draw <;> decide
  let q:=Fintype.card F
  rw [shear_matrix_card] at h
  dsimp only
  rw [← field_size]
  calc
    _≤(q^p * S.card) * (q*(q-n)):=Nat.mul_le_mul_right _ (shear_tapes p hb S)
    _=q^p * (S.card * (q*(q-n))):=Nat.mul_assoc _ _ _
    _≤q^p * (q^(4*b) * L):=Nat.mul_le_mul_left _ h
    _=q^(p+4*b) * L:=by rw [pow_add,Nat.mul_assoc]
end
end ProjectedMatrix
end

-- ProjectedSupport.lean
section
namespace ProjectedMatrix.Puncture
open Finset
open scoped Classical
noncomputable section
variable {F ι κ:Type} [Field F] [Fintype ι]
abbrev Code (F κ:Type) [Field F]:=Submodule F (κ→F)
abbrev Rows (F ι κ:Type):=ι→κ→F
def spanOn (C:Code F κ) (S:Finset κ):Code F κ where
  carrier:={w | ∃ c∈C,∀ j∈S,w j=c j}
  zero_mem':=⟨0,C.zero_mem,fun _ _ => rfl⟩
  add_mem':=by
    rintro u v ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
    exact ⟨a+b,C.add_mem ha hb,fun j hj => congrArg₂ (· + ·) (hu j hj) (hv j hj)⟩
  smul_mem':=by
    rintro a u ⟨v,hv,h⟩
    exact ⟨a • v,C.smul_mem a hv,fun j hj => congrArg (a * ·) (h j hj)⟩
def combine (l:ι→F) (U:Rows F ι κ):κ→F := ∑ i,l i • U i
theorem combine_at (l:ι→F) (U:Rows F ι κ) (j:κ) :
    combine l U j=rowSum l (fun i => U i j):=by
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rowSum]
theorem combine_mem {C:Code F κ} (l:ι→F) {U:Rows F ι κ} (h : ∀ i,U i∈C) :
    combine l U∈C:=C.sum_mem fun i _ => C.smul_mem _ (h i)
def mix (U V:Rows F ι κ) (P:ι→ι→F):Rows F ι κ :=
  fun i => U i + combine (P i) V
theorem mix_at (U V:Rows F ι κ) (P:ι→ι→F) (i:ι) (j:κ) :
    mix U V P i j=U i j + act P (fun t => V t j) i:=by
  rw [mix,Pi.add_apply,combine_at]; rfl
theorem mix_combine (U V:Rows F ι κ) (P:ι→ι→F) (l:ι→F) :
    combine l (mix U V P)=combine l U + combine (adj P l) V:=by
  funext j
  simp only [Pi.add_apply,combine_at,mix_at]
  rw [← adj_eq l (fun t => V t j) P]
  simp only [rowSum,mul_add,sum_add_distrib]
def agree (Ω:Finset κ) (Y W:Rows F ι κ) :=
  Ω.filter fun j => ∀ i,W i j=Y i j
def scalarAgree (Ω:Finset κ) (y w:κ→F) :=
  Ω.filter fun j => w j=y j
def bad (C:Code F κ) (Ω:Finset κ) (A:ℕ) (U V:Rows F ι κ)
    (P:ι→ι→F):Prop :=
  ∃ W:Rows F ι κ,(∀ i,W i∈C)∧A≤(agree Ω (mix U V P) W).card ∧
    ∃ i,V i∉spanOn C (agree Ω (mix U V P) W)
def determines (C:Code F κ) (A:ℕ):Prop :=
  ∀ S:Finset κ,A≤S.card → ∀ a∈C,∀ b∈C,(∀ j∈S,a j=b j)→a=b
theorem lift {C:Code F κ} {Ω:Finset κ} {A:ℕ} {U V W:Rows F ι κ}
    {P:ι→ι→F} (ok : ¬bad C Ω A U V P)
    (hw : ∀ i,W i∈C) (ha:A≤(agree Ω (mix U V P) W).card) :
    ∃ u v:Rows F ι κ,(∀ i,u i∈C)∧(∀ i,v i∈C)∧mix u v P=W ∧
      agree Ω U u∩agree Ω V v=agree Ω (mix U V P) W:=by
  let S:=agree Ω (mix U V P) W
  have hv (i:ι) : ∃ v∈C,∀ j∈S,V i j=v j:=by
    by_contra h
    exact ok ⟨W,hw,ha,i,h⟩
  choose v hcv hve using hv
  let u:Rows F ι κ:=fun i => W i - combine (P i) v
  have hcu (i):u i∈C:=C.sub_mem (hw i) (combine_mem _ hcv)
  have eq:mix u v P=W:=funext fun i => sub_add_cancel _ _
  have eval (i:ι) (j:κ) (e : ∀ t,v t j=V t j) :
      W i j=u i j + act P (fun t => V t j) i:=by
    rw [← eq,mix_at,funext e]
  refine ⟨u,v,hcu,hcv,eq,?_⟩
  ext j
  simp only [mem_inter,agree,mem_filter]
  constructor
  · rintro ⟨⟨hj,h₁⟩,_,h₂⟩
    exact ⟨hj,fun i => by rw [eval i j h₂,h₁ i,mix_at]⟩
  · rintro ⟨hj,h⟩
    have hs:j∈S:=mem_filter.mpr ⟨hj,h⟩
    have e : ∀ t,v t j=V t j:=fun t => (hve t j hs).symm
    exact ⟨⟨hj,fun i => add_right_cancel ((eval i j e).symm.trans
      ((h i).trans (mix_at U V P i j)))⟩,hj,e⟩
def separates (C:Code F κ) (V:Rows F ι κ) (S:Finset κ)
    (f:(κ→F) →ₗ[F] F):=spanOn C S≤LinearMap.ker f ∧ ∃ i,f (V i)≠0
def test (C:Code F κ) (V:Rows F ι κ) (S:Finset κ):(κ→F) →ₗ[F] F :=
  if h : ∃ f,separates C V S f then h.choose else 0
def residual (C:Code F κ) (U V:Rows F ι κ) (S:Finset κ) :
    (ι→F) × (ι→F) :=
  let f:=test C V S
  (fun i => f (V i),fun i => -f (U i))
theorem residual_eq {C:Code F κ} {S:Finset κ} {U V:Rows F ι κ}
    {P:ι→ι→F} (child : ∀ i,mix U V P i∈spanOn C S)
    (fails : ∃ i,V i∉spanOn C S) :
    (residual C U V S).1≠0∧act P (residual C U V S).1=(residual C U V S).2:=by
  have ex : ∃ f,separates C V S f:=by
    obtain ⟨i,hi⟩:=fails
    obtain ⟨f,hf,ker⟩:=Submodule.exists_le_ker_of_notMem hi
    exact ⟨f,ker,i,hf⟩
  have h:separates C V S (test C V S):=by rw [test,dite_eq_left ex]; exact ex.choose_spec
  obtain ⟨k,i,hi⟩:=h
  refine ⟨fun e => hi (congrFun e i),?_⟩
  funext j
  have hz:(test C V S) (mix U V P j)=0:=k (child j)
  simp only [mix,combine,map_add,map_sum,map_smul,smul_eq_mul] at hz
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
def errors (Ω:Finset κ) (Y W:Rows F ι κ):Finset (ι→F) :=
  (Ω.image fun j i => W i j - Y i j).erase 0
theorem preserve {Ω:Finset κ} {Y W:Rows F ι κ} (l:ι→F)
    (h : ∀ v∈errors Ω Y W,rowSum l v≠0) :
    scalarAgree Ω (combine l Y) (combine l W)=agree Ω Y W:=by
  ext j
  simp only [scalarAgree,agree,mem_filter]
  constructor
  · rintro ⟨hj,eq⟩
    refine ⟨hj,?_⟩
    have he:(fun i => W i j - Y i j)=0:=by
      by_contra hn
      apply h _ (mem_erase.mpr ⟨hn,mem_image.mpr ⟨j,hj,rfl⟩⟩)
      simp only [rowSum,mul_sub,sum_sub_distrib]
      rw [combine_at,combine_at] at eq
      exact sub_eq_zero.mpr eq
    exact fun i => sub_eq_zero.mp (congrFun he i)
  · rintro ⟨hj,h'⟩
    exact ⟨hj,by rw [combine_at,combine_at,funext h']⟩
variable [Fintype F] [Fintype κ]
def near (C:Code F κ) (A:ℕ) (y:κ→F):Finset (κ→F) :=
  univ.filter fun c => c∈C∧A≤(scalarAgree univ y c).card
def listBound (C:Code F κ) (A L:ℕ):Prop := ∀ y,(near C A y).card≤L
def options (C:Code F κ) (Ω:Finset κ) (A:ℕ) (U V:Rows F ι κ)
    (l t:ι→F):Finset ((ι→F) × (ι→F)) :=
  let y:=combine l U + combine t V
  (near C A y).image fun c => residual C U V (scalarAgree Ω y c)
theorem few_options {C:Code F κ} {A L:ℕ} (h:listBound C A L)
    (Ω:Finset κ) (U V:Rows F ι κ) (l t:ι→F) :
    (options C Ω A U V l t).card≤L:=card_image_le.trans (h _)
theorem exhibit {C:Code F κ} {Ω:Finset κ} {A:ℕ} {U V:Rows F ι κ}
    {P:ι→ι→F} (h:bad C Ω A U V P) :
    ∃ (G:Finset (ι→F)) (e:(ι→F) × (ι→F)),
      G.card≤Ω.card∧0∉G∧e.1≠0∧act P e.1=e.2 ∧
      ∀ l,(∀ v∈G,rowSum l v≠0)→e∈options C Ω A U V l (adj P l):=by
  obtain ⟨W,hw,ha,hfail⟩:=h
  let S:=agree Ω (mix U V P) W
  have valid : ∀ i,mix U V P i∈spanOn C S :=
    fun i => ⟨W i,hw i,fun _ hj => ((mem_filter.mp hj).2 i).symm⟩
  obtain ⟨ne,hit⟩:=residual_eq valid hfail
  refine ⟨errors Ω (mix U V P) W,residual C U V S,
    card_erase_le.trans card_image_le,notMem_erase _ _,ne,hit,?_⟩
  intro l good
  have agree':scalarAgree Ω (combine l U + combine (adj P l) V) (combine l W)=S:=by
    rw [← mix_combine]
    exact preserve l good
  refine mem_image.mpr ⟨combine l W,?_,congrArg (residual C U V) agree'⟩
  refine mem_filter.mpr ⟨mem_univ _,combine_mem l hw,?_⟩
  apply le_trans ha
  change S.card≤_
  rw [← agree']
  exact card_le_card (filter_subset_filter _ (subset_univ _))
theorem families (C:Code F κ) (Ω:Finset κ) (A:ℕ) (U V:Rows F ι κ) :
    ∃ (G:(ι→ι→F)→Finset (ι→F))
      (e:(ι→ι→F)→(ι→F) × (ι→F)),
    ∀ P,bad C Ω A U V P→(G P).card≤Ω.card∧0∉G P∧(e P).1≠0 ∧
      act P (e P).1=(e P).2 ∧
      ∀ l,(∀ v∈G P,rowSum l v≠0)→e P∈options C Ω A U V l (adj P l):=by
  have pick (P) : ∃ (H:Finset (ι→F)) (w:(ι→F) × (ι→F)),
      bad C Ω A U V P→H.card≤Ω.card∧0∉H∧w.1≠0∧act P w.1=w.2 ∧
      ∀ l,(∀ v∈H,rowSum l v≠0)→w∈options C Ω A U V l (adj P l):=by
    by_cases h:bad C Ω A U V P
    · obtain ⟨g,e,hh⟩:=exhibit h
      exact ⟨g,e,fun _ => hh⟩
    · exact ⟨∅,0,fun hh => (h hh).elim⟩
  choose G e h using pick
  exact ⟨G,e,h⟩
def shearFailures {b:ℕ} (hb:4≤b) (C:Code F κ) (Ω:Finset κ) (A:ℕ)
    (U V:Rows F (Fin b) κ):Finset (ShearMatrix b F) :=
  univ.biUnion fun x => univ.filter fun R => bad C Ω A U V (shearP hb R x)
theorem shear_bound {b n A L:ℕ} (hb:4≤b) {C:Code F κ} {Ω:Finset κ}
    (hΩ:Ω.card≤n) (hL:listBound C A L) (U V:Rows F (Fin b) κ) :
    let q:=Fintype.card F
    (shearFailures hb C Ω A U V).card * (q*(q-n))≤Fintype.card (ShearMatrix b F) * L:=by
  obtain ⟨G,e,H⟩:=families C Ω A U V
  refine shear_lift_count hb
    (fun x => univ.filter fun R => bad C Ω A U V (shearP hb R x))
    (fun x R => G (shearP hb R x)) ?_ ?_
    (options C Ω A U V) (few_options hL Ω U V) ?_
  · exact fun x R h => (H _ (mem_filter.mp h).2).1.trans hΩ
  · intro x R h v hv he
    exact (H _ (mem_filter.mp h).2).2.1 (he ▸ hv)
  · intro x R h l good
    obtain ⟨_,_,hne,he,hopt⟩:=H _ (mem_filter.mp h).2
    exact ⟨_,hopt l good,hne,he⟩
omit [Fintype κ] in
theorem shear_lift {b A:ℕ} {hb:4≤b} {C:Code F κ} {Ω:Finset κ}
    {U V W:Rows F (Fin b) κ} {R:ShearMatrix b F} (x:F)
    (good:R∉shearFailures hb C Ω A U V)
    (hw : ∀ i,W i∈C) (ha:A≤(agree Ω (mix U V (shearP hb R x)) W).card) :
    ∃ u v:Rows F (Fin b) κ,(∀ i,u i∈C)∧(∀ i,v i∈C) ∧
      mix u v (shearP hb R x)=W ∧
      agree Ω U u∩agree Ω V v=agree Ω (mix U V (shearP hb R x)) W :=
  lift (fun h => good (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) hw ha
section Trace
abbrev Triple (F:Type):=F × F × F
def pair (v:Fin 2→F):=(v 0,v 1)
def unpack (z:F × F):Fin 2→F := ![z.1,z.2]
def traceP (p:Triple F):Fin 2→Fin 2→F :=
  ![![p.1,p.2.1],![p.2.2,p.1]]
def toPairs (e:(Fin 2→F) × (Fin 2→F)):=(pair e.1,pair e.2)
omit [Fintype F] in
theorem pair_dot (l:F × F) (v:Fin 2→F) :
    rowSum (unpack l) v=dot2 l (pair v):=by
  rw [rowSum,Fin.sum_univ_two]; rfl
omit [Fintype F] in
theorem pair_nonzero {v:Fin 2→F} (h:v≠0):pair v≠0:=by
  intro he
  apply h
  have h0:v 0=0:=congrArg Prod.fst he
  have h1:v 1=0:=congrArg Prod.snd he
  exact funext (Fin.cases h0 (Fin.cases h1 (fun ii => Fin.elim0 ii)))
omit [Fintype F] in
theorem pair_act (p:Triple F) (v:Fin 2→F) :
    pair (act (traceP p) v)=action p (pair v):=by
  simp only [pair,act,Fin.sum_univ_two]
  rfl
omit [Fintype F] in
theorem pair_adj (p:Triple F) (l:F × F) :
    adj (traceP p) (unpack l)=unpack (view l p):=by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun ii => Fin.elim0 ii)) i <;>
    rw [adj,Fin.sum_univ_two] <;> rfl
def traceFailures (C:Code F κ) (Ω:Finset κ) (A:ℕ) (U V:Rows F (Fin 2) κ) :=
  univ.filter fun p => bad C Ω A U V (traceP p)
theorem trace_bound [CharP F 2] {n A L:ℕ} {C:Code F κ} {Ω:Finset κ}
    (hΩ:Ω.card≤n) (hL:listBound C A L) (U V:Rows F (Fin 2) κ) :
    let q:=Fintype.card F
    (traceFailures C Ω A U V).card * (q^2 - (n+1)*q)≤q^2 * (q^2*L):=by
  obtain ⟨G,e,H⟩:=families C Ω A U V
  let guarded:=fun p => insert (pair (e (traceP p)).1) ((G (traceP p)).image pair)
  let opts:=fun l t:F × F => (options C Ω A U V (unpack l) (unpack t)).image toPairs
  refine trace_lift_count (traceFailures C Ω A U V) guarded ?_ ?_ opts
    (fun l t => card_image_le.trans (few_options hL Ω U V _ _)) ?_
  · intro p hp
    have few:=(H _ (mem_filter.mp hp).2).1.trans hΩ
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans few) 1)
  · intro p hp z hz
    obtain ⟨_,no,hv,_⟩:=H _ (mem_filter.mp hp).2
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ pair_nonzero hv
    · obtain ⟨v,hm,rfl⟩:=mem_image.mp h
      exact pair_nonzero (fun h => no (h ▸ hm))
  · intro p hp l good
    obtain ⟨_,_,_,ha,hopt⟩:=H _ (mem_filter.mp hp).2
    have ok : ∀ v∈G (traceP p),rowSum (unpack l) v≠0:=by
      intro v hv
      rw [pair_dot]
      exact good _ (mem_insert_of_mem (mem_image_of_mem pair hv))
    refine ⟨toPairs (e (traceP p)),?_,good _ (mem_insert_self _ _),?_⟩
    · have h:=hopt (unpack l) ok
      rw [pair_adj] at h
      exact mem_image_of_mem _ h
    · exact (pair_act p _).symm.trans (congrArg pair ha)
omit [Fintype κ] in
theorem trace_lift {A:ℕ} {C:Code F κ} {Ω:Finset κ}
    {U V W:Rows F (Fin 2) κ} {p:Triple F}
    (good:p∉traceFailures C Ω A U V)
    (hw : ∀ i,W i∈C) (ha:A≤(agree Ω (mix U V (traceP p)) W).card) :
    ∃ u v:Rows F (Fin 2) κ,(∀ i,u i∈C)∧(∀ i,v i∈C) ∧
      mix u v (traceP p)=W∧agree Ω U u∩agree Ω V v=agree Ω (mix U V (traceP p)) W :=
  lift (fun h => good (mem_filter.mpr ⟨mem_univ _,h⟩)) hw ha
end Trace
end
end ProjectedMatrix.Puncture
end
