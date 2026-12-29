import ProjectedLedger
import ProjectedCode
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
/- Fourth fold for the two projected stages. Adapted from the earlier private
   ben-v15 QuadProbe, QuadBatch, QuadClaim, QuadGain,
   QuadFold, QuadLines, QuadIncidence, QuadAligned and QuadSoundFold modules.
   The triple count controls every possible reply, even with more than one
   compatible child at a scalar. It therefore suffices on its own. -/
namespace ProjectedScalar.Probe
open MvPolynomial Finset
open scoped NNRat
variable {F:Type} [Field F] {d:Nat}
abbrev Table (F:Type) (d:Nat):=(Fin d→Bool)→F
abbrev Point (F:Type) (d:Nat):=Fin d→F
noncomputable section
def factor (i:Fin d) (b:Bool):MvPolynomial (Fin d) F :=
  if b then X i else 1 + C (-1) * X i
def poly (v:Table F d):MvPolynomial (Fin d) F :=
  ∑ b,C (v b) * ∏ i,factor i (b i)
theorem degree (v:Table F d):(poly v).totalDegree≤d:=by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro b _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i:Fin d,1:=by
      apply sum_le_sum
      intro i _
      rw [factor]
      split
      · exact (totalDegree_X i).le
      apply (totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
    _=d:=by simp
def point (b:Fin d→Bool):Point F d:=fun i => if b i then 1 else 0
theorem on_cube (v:Table F d) (b:Fin d→Bool) :
    eval (point b) (poly v)=v b:=by
  rw [poly,map_sum,sum_eq_single b]
  · rw [map_mul,eval_C,map_prod]
    have he : ∀ i,eval (point b) (factor i (b i))=(1:F):=by
      intro i
      cases hb:b i <;> simp [factor,point,hb]
    simp [he]
  · intro c _ h
    obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    rw [map_mul,map_prod,prod_eq_zero (mem_univ i),mul_zero]
    cases h₁:c i <;> cases h₂:b i <;> simp_all [factor,point]
  · simp
theorem poly_ne {v:Table F d} (h:v≠0):poly v≠0:=by
  intro he
  apply h
  funext b
  rw [← on_cube v b,he,map_zero]
  rfl
variable [DecidableEq F] [Fintype F]
def zeros (v:Table F d):Finset (Point F d) :=
  univ.filter fun z => eval z (poly v)=0
theorem zero_count {v:Table F d} (hv:v≠0) :
    (zeros v).card * Fintype.card F≤d * Fintype.card F ^ d:=by
  have h:=schwartz_zippel_totalDegree (poly_ne hv) (univ:Finset F)
  rw [Fintype.piFinset_univ,card_univ] at h
  have hq:(0:ℚ≥0) < Fintype.card F:=by exact_mod_cast Fintype.card_pos
  have he:=(div_le_div_iff₀ (pow_pos hq d) hq).mp h
  apply le_trans _ (Nat.mul_le_mul_right _ (degree v))
  unfold zeros
  exact_mod_cast he
end
end ProjectedScalar.Probe
namespace ProjectedScalar.Batch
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
end ProjectedScalar.Batch
namespace ProjectedScalar.Claim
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
    scalarError p z (x+z • y)=0 →
    p.L x + p.R y=p.sigma∧p.c0=p.L x∧p.c1=p.L y + p.R x:=by
  refine ⟨_,Batch.count (p.c0-p.L x) (higher p x y),?_⟩
  intro z hz h
  rw [quadratic] at h
  obtain ⟨h₀,h₁⟩:=Batch.sound hz h
  have h₂:=h₁ 1
  simp only [higher,Fin.val_one,one_ne_zero,ite_false] at h₂
  have he:=sub_eq_iff_eq_add.mp (sub_eq_zero.mp h₂)
  rw [sub_eq_zero.mp h₀] at he
  refine ⟨(add_comm _ _).trans he.symm,sub_eq_zero.mp h₀,?_⟩
  have h₃:=h₁ 0
  simp only [higher,Fin.val_zero,ite_true] at h₃
  rw [sub_sub] at h₃
  exact sub_eq_zero.mp h₃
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
end ProjectedScalar.Claim
namespace ProjectedScalar.Gain
open Finset
noncomputable section
variable {F V W I:Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
structure Word (F V W I:Type) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] where
  sites:Finset I
  enc:I→V →ₗ[F] W
  left:I→W
  right:I→W
variable [DecidableEq W] [DecidableEq I] (w:Word F V W I)
def parent (x y:V) :=
  w.sites.filter fun i => w.enc i x=w.left i∧w.enc i y=w.right i
def child (z:F) (u:V) :=
  w.sites.filter fun i => w.enc i u=w.left i + z • w.right i
def gain (x y:V) (z:F) :=
  child w z (x+z • y) \ parent w x y
omit [DecidableEq I] in
theorem keep (x y:V) (z:F) :
    parent w x y ⊆ child w z (x+z • y):=by
  intro i hi
  obtain ⟨hs,hx,hy⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨hs,by rw [map_add,map_smul,hx,hy]⟩
theorem gain_size (x y:V) (z:F) :
    (gain w x y z).card + (parent w x y).card=(child w z (x+z • y)).card :=
  card_sdiff_add_card_eq_card (keep w x y z)
theorem disjoint (x y:V) (a c:F) (hne:a≠c) :
    Disjoint (gain w x y a) (gain w x y c):=by
  apply Finset.disjoint_left.mpr
  intro i ha hc
  obtain ⟨ha',hp⟩:=mem_sdiff.mp ha
  obtain ⟨hs,he⟩:=mem_filter.mp ha'
  have he':=(mem_filter.mp (mem_sdiff.mp hc).1).2
  rw [map_add,map_smul] at he he'
  have hd:=congrArg₂ (· - ·) he he'
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← sub_smul,← sub_smul] at hd
  have hy:=smul_right_injective W (sub_ne_zero.mpr hne) hd
  rw [hy] at he
  exact hp (mem_filter.mpr ⟨hs,add_right_cancel he,hy⟩)
theorem total (x y:V) (T:Finset F) (m:Nat)
    (h : ∀ z∈T,m≤(gain w x y z).card) :
    T.card*m + (parent w x y).card≤w.sites.card:=by
  have hsub:T.biUnion (gain w x y) ⊆ w.sites \ parent w x y:=by
    intro i hi
    obtain ⟨z,_,hz⟩:=mem_biUnion.mp hi
    obtain ⟨hu,hp⟩:=mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp hu).1,hp⟩
  have hsum:=card_le_card hsub
  rw [card_biUnion (fun a _ c _ hne => disjoint w x y a c hne)] at hsum
  have hc:=(sum_le_sum h).trans hsum
  rw [sum_const,smul_eq_mul] at hc
  exact (Nat.add_le_add_right hc _).trans_eq
    (card_sdiff_add_card_eq_card (filter_subset _ _))
def limit (n a d:Nat):=(n-a+1+d)/(d+1)
theorem small (x y:V) (T:Finset F) (a d:Nat)
    (hp:(parent w x y).card < a)
    (h : ∀ z∈T,a+d≤(child w z (x+z • y)).card) :
    T.card≤limit w.sites.card a d:=by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  let m:=a - (parent w x y).card - 1
  have ht:=total w x y T (d+1+m) (by
    intro z hz
    have:=gain_size w x y z
    have:=h z hz
    unfold m
    omega)
  rw [mul_add] at ht
  have hu:m≤T.card * m:=by
    simpa using Nat.mul_le_mul_right m hpos
  apply (Nat.le_div_iff_mul_le (by omega:0 < d+1)).mpr
  unfold m at *
  omega
theorem large (x y:V) (T:Finset F) (a d:Nat)
    (hp:a≤(parent w x y).card)
    (h : ∀ z∈T,d < (gain w x y z).card) :
    T.card≤limit w.sites.card a d:=by
  have ht:=total w x y T (d+1) h
  apply (Nat.le_div_iff_mul_le (by omega:0 < d+1)).mpr
  omega
end
end ProjectedScalar.Gain
namespace ProjectedScalar.Fold
open Finset Gain Claim
noncomputable section
open scoped Classical
variable {F V W I:Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [DecidableEq I] [DecidableEq W] {b:Nat}
variable (w:Word F V W I) (p:Round F V b)
def possible (a d:Nat) (z:F) (u:V) :=
  a+d≤(child w z u).card∧matchesChild p z u
def scalars (a d:Nat) :=
  univ.filter fun z => ∃ u,possible w p a d z u
def aligned (a d H:Nat) :=
  H < (scalars w p a d).card →
    ∃ x y,∀ z u,possible w p a d z u→u=x + z • y
def predecessor (a d:Nat) (z:F) (u:V) :=
  ∃ x y,u=x + z • y∧a≤(parent w x y).card ∧
    matchesParent p x y ∧
    (p.L x + p.R y=p.sigma∧p.c0=p.L x∧p.c1=p.L y + p.R x) ∧
    (child w z u \ parent w x y).card≤d
theorem scalar_step (a d H:Nat) (hh:0 < H)
    (hlim:limit w.sites.card a d≤H) (hl:aligned w p a d H) :
    ∃ E:Finset F,E.card≤H+2 ∧ ∀ z∉E,∀ u,
      possible w p a d z u→scalarError p z u=0→predecessor w p a d z u:=by
  by_cases hc:(scalars w p a d).card≤H
  · refine ⟨scalars w p a d,hc.trans (by omega),?_⟩
    intro z hz u hu
    exact False.elim (hz (mem_filter.mpr ⟨mem_univ _,u,hu⟩))
  have ht:=Nat.lt_of_not_le hc
  obtain ⟨x,y,he⟩:=hl ht
  have hline : ∀ z∈scalars w p a d,possible w p a d z (x+z • y):=by
    intro z hz
    obtain ⟨u,hu⟩:=(mem_filter.mp hz).2
    exact (he z u hu) ▸ hu
  have hp:a≤(parent w x y).card:=by
    by_contra! h
    exact hc ((small w x y (scalars w p a d) a d h (fun z hz => (hline z hz).1)).trans hlim)
  obtain ⟨z₁,h₁,z₂,h₂,hn⟩:=one_lt_card.mp
    (show 1 < (scalars w p a d).card by omega)
  have hmatch:=from_two p x y z₁ z₂ hn (hline z₁ h₁).2 (hline z₂ h₂).2
  let T:=univ.filter fun z => d < (gain w x y z).card
  have hT:T.card≤H :=
    (large w x y T a d hp (fun _ h => (mem_filter.mp h).2)).trans hlim
  obtain ⟨R,hR,hr⟩:=scalar p x y
  refine ⟨T∪R,(card_union_le T R).trans (Nat.add_le_add hT hR),?_⟩
  intro z hz u hu hs
  have hn:=he z u hu
  subst u
  have h₃:z∉T:=fun h => hz (mem_union.mpr (Or.inl h))
  have h₄:z∉R:=fun h => hz (mem_union.mpr (Or.inr h))
  refine ⟨x,y,rfl,hp,hmatch,hr z h₄ hs,?_⟩
  exact Nat.le_of_not_lt (fun h => h₃ (mem_filter.mpr ⟨mem_univ _,h⟩))
theorem one_fold (a d H L:Nat) (hh:0 < H)
    (hlim:limit w.sites.card a d≤H) (hl:aligned w p a d H)
    (U:F→Finset V) (hu : ∀ z,(U z).card≤L)
    (hall : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    ∃ E:Finset F,E.card≤H+2 ∧ ∀ z∉E,
      ∃ B:Finset F,B.card≤L*b ∧ ∀ beta∉B,∀ u,
        a+d≤(child w z u).card→ outgoing p z beta u→predecessor w p a d z u:=by
  obtain ⟨E,he,hs⟩:=scalar_step w p a d H hh hlim hl
  refine ⟨E,he,?_⟩
  intro z hz
  obtain ⟨B,hb,hr⟩:=batch p (U z) z
  refine ⟨B,hb.trans (Nat.mul_le_mul_right _ (hu z)),?_⟩
  intro beta hbeta u ha ho
  obtain ⟨ht,hp⟩:=hr beta hbeta u (hall z u ha) ho
  exact hs z hz u ⟨ha,hp⟩ ht
end
end ProjectedScalar.Fold
namespace ProjectedScalar.Lines
open Finset
noncomputable section
open scoped Classical
variable {F V:Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
def fits (f:F→V) (S:Finset F) := ∃ x y:V,∀ i∈S,f i=x + i • y
def pairslope (f:F→V) (a b:F):=(b-a)⁻¹ • (f b - f a)
def predict (f:F→V) (a b i:F):=f a + (i-a) • pairslope f a b
omit [DecidableEq F] in
theorem slope (f:F→V) {a b:F} (hn:a≠b) (x y:V)
    (ha:f a=x+a • y) (hb:f b=x+b • y) :
    pairslope f a b=y:=by
  rw [pairslope,ha,hb,add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀
    (sub_ne_zero.mpr hn.symm)]
omit [DecidableEq F] in
theorem predict_ok (f:F→V) {a b:F} (hn:a≠b) (x y:V)
    (ha:f a=x+a • y) (hb:f b=x+b • y) (i:F) :
    predict f a b i=x+i • y:=by
  rw [predict,slope f hn x y ha hb,ha,sub_smul]
  abel
def crooked (f:F→V) (S:Finset F) :=
  (S.powersetCard 3).filter fun T => ¬ fits f T
omit [DecidableEq F] in
theorem realize {f:F→V} {S:Finset F} {a b:F}
    (h : ∀ i∈S,f i=predict f a b i):fits f S:=by
  refine ⟨f a-a • pairslope f a b,pairslope f a b,?_⟩
  intro i hi
  rw [h i hi,predict,sub_smul]
  abel
omit [Field F] in
theorem triple_size {a b c:F} (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    ({a,b,c}:Finset F).card=3:=by simp [hab,hac,hbc]
theorem seed {f:F→V} {S:Finset F} (h : ¬ fits f S) (hs:1 < S.card) :
    ∃ T,T ⊆ S∧T.card=3 ∧ ¬ fits f T:=by
  obtain ⟨a,ha,b,hb,hn⟩:=one_lt_card.mp hs
  have hc : ¬ ∀ i∈S,f i=predict f a b i:=fun he => h (realize he)
  push Not at hc
  obtain ⟨c,hc,he⟩:=hc
  have hac:a≠c:=by rintro rfl; exact he (by simp [predict])
  have hbc:b≠c:=by
    rintro rfl
    apply he
    rw [predict,pairslope,smul_inv_smul₀ (sub_ne_zero.mpr hn.symm)]
    abel
  refine ⟨{a,b,c},by simp [insert_subset_iff,ha,hb,hc],triple_size hn hac hbc,?_⟩
  rintro ⟨x,y,hxy⟩
  exact he ((hxy c (by simp)).trans (predict_ok f hn x y
    (hxy a (by simp)) (hxy b (by simp)) c).symm)
theorem new_triples {f:F→V} {S:Finset F} (h : ¬ fits f S) (hs:S.Nonempty)
    {z:F} (hz:z∉S) :
    (crooked f S).card + (S.card-1)≤(crooked f (insert z S)).card:=by
  obtain ⟨p,hp⟩:=hs
  let A:=S.filter fun a => pairslope f z a=pairslope f z p
  let B:=S \ A
  have hA:A.Nonempty:=⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  have hB:B.Nonempty:=by
    by_contra hh
    apply h
    apply realize (a:=z) (b:=p)
    intro i hi
    have hm:i∈A:=by
      by_contra hh'
      exact hh ⟨i,mem_sdiff.mpr ⟨hi,hh'⟩⟩
    have hn:i≠z:=by rintro rfl; exact hz hi
    rw [predict,← (mem_filter.mp hm).2,pairslope,smul_inv_smul₀ (sub_ne_zero.mpr hn)]
    abel
  let g:=fun e:F × F => ({z,e.1,e.2}:Finset F)
  have h₁ : ∀ a∈A,a∈S:=fun _ ha => (mem_filter.mp ha).1
  have h₂ : ∀ b∈B,b∈S∧b∉A:=fun _ hb => mem_sdiff.mp hb
  have inj:Set.InjOn g ↑(A ×ˢ B):=by
    rintro ⟨a,b⟩ he ⟨c,d⟩ he' hh
    obtain ⟨ha,hb⟩:=mem_product.mp he
    obtain ⟨hc,hd⟩:=mem_product.mp he'
    change ({z,a,b}:Finset F)={z,c,d} at hh
    have hca:a=c:=by
      have ht:a∈({z,c,d}:Finset F):=hh ▸ (by simp:a∈({z,a,b}:Finset F))
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|h'|h'
      · exact False.elim (hz (h₁ _ ha))
      · exact h'
      · exact False.elim ((h₂ _ hd).2 (h' ▸ ha))
    have hbd:b=d:=by
      have ht:b∈({z,c,d}:Finset F):=hh ▸ (by simp:b∈({z,a,b}:Finset F))
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|h'|h'
      · exact False.elim (hz (h₂ _ hb).1)
      · exact False.elim ((h₂ _ hb).2 (h'.symm ▸ hc))
      · exact h'
    exact Prod.ext hca hbd
  have sub:crooked f S∪(A ×ˢ B).image g ⊆ crooked f (insert z S):=by
    intro T ht
    rcases mem_union.mp ht with ho|hn
    · obtain ⟨hu,hu'⟩:=mem_filter.mp ho
      obtain ⟨hsub,hc⟩:=mem_powersetCard.mp hu
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hsub.trans (subset_insert _ _),hc⟩,hu'⟩
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=mem_image.mp hn
    obtain ⟨ha,hb⟩:=mem_product.mp hab
    have has:=h₁ _ ha
    have hbs:=(h₂ _ hb).1
    have hza:z≠a:=fun he => hz (he.symm ▸ has)
    have hzb:z≠b:=fun he => hz (he.symm ▸ hbs)
    have hne:a≠b:=fun he => (h₂ _ hb).2 (he ▸ ha)
    change ({z,a,b}:Finset F)∈_
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨by simp [insert_subset_iff,has,hbs],triple_size hza hzb hne⟩,?_⟩
    rintro ⟨x,y,hxy⟩
    have he:=slope f hza x y (hxy z (by simp)) (hxy a (by simp))
    have he':=slope f hzb x y (hxy z (by simp)) (hxy b (by simp))
    exact (h₂ _ hb).2 (mem_filter.mpr ⟨hbs,he'.trans
      (he.symm.trans (mem_filter.mp ha).2)⟩)
  have hd:Disjoint (crooked f S) ((A ×ˢ B).image g):=by
    apply Finset.disjoint_left.mpr
    intro T ht hu
    obtain ⟨e,_,rfl⟩:=mem_image.mp hu
    exact hz ((mem_powersetCard.mp (mem_filter.mp ht).1).1 (by simp [g]))
  have hc:=card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injOn inj,card_product] at hc
  apply le_trans _ hc
  apply Nat.add_le_add_left
  have ht:B.card + A.card=S.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  have ha:=card_pos.mpr hA
  have hb:=card_pos.mpr hB
  have hu:=Nat.zero_le ((A.card-1)*(B.card-1))
  nlinarith [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.sub_add_cancel
    (show 1≤S.card by omega)]
theorem count_from {f:F→V} {T:Finset F} (ht:T.card=3)
    (hn : ¬ fits f T) (S:Finset F) (hs:T ⊆ S) :
    (S.card - 1).choose 2≤(crooked f S).card:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he:T=S
    · subst S
      have h:T∈crooked f T:=mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨Subset.rfl,ht⟩,hn⟩
      rw [ht]
      exact (card_pos.mpr ⟨T,h⟩:0 < (crooked f T).card)
    obtain ⟨z,hz,hnt⟩:=exists_of_ssubset (ssubset_of_subset_of_ne hs he)
    have hu:T ⊆ S.erase z:=by
      intro i hi
      exact mem_erase.mpr ⟨fun hij => hnt (hij ▸ hi),hs hi⟩
    have h₀:=ih _ (erase_ssubset hz) hu
    have hc:3≤(S.erase z).card:=ht ▸ card_le_card hu
    have hf : ¬fits f (S.erase z):=by
      rintro ⟨x,y,h⟩
      exact hn ⟨x,y,fun i hi => h i (hu hi)⟩
    have hh:=new_triples hf (card_pos.mp (by omega)) (notMem_erase z S)
    rw [insert_erase hz] at hh
    have heq:(S.card-1).choose 2 =
        ((S.erase z).card - 1).choose 2 + ((S.erase z).card - 1):=by
      rw [← card_erase_of_mem hz]
      have hh':=Nat.choose_succ_succ ((S.erase z).card - 1) 1
      rw [show ((S.erase z).card-1).succ=(S.erase z).card by omega,Nat.choose_one_right,add_comm] at hh'
      exact hh'
    rw [heq]
    exact (Nat.add_le_add_right h₀ _).trans hh
theorem count {f:F→V} {S:Finset F} {H:Nat} (h : ¬ fits f S)
    (hh:1≤H) (hs:H < S.card):H.choose 2≤(crooked f S).card:=by
  obtain ⟨T,ht,hc,hn⟩:=seed h (by omega)
  exact (Nat.choose_le_choose 2 (by omega:H≤S.card-1)).trans (count_from hc hn S ht)
end
end ProjectedScalar.Lines
namespace ProjectedScalar.Incidence
open Finset Lines
noncomputable section
open scoped Classical
theorem many {T Ω:Type} [Fintype Ω] [DecidableEq Ω] (S:Finset T)
    (A:T→Finset Ω) (D n k:Nat) (h : ∀ t∈S,(A t).card * D≤n) :
    (univ.filter fun o => k≤(S.filter fun t => o∈A t).card).card * k * D ≤
    S.card * n:=by
  let f:=fun o => (S.filter fun t => o∈A t).card
  let U:=univ.filter fun o => k≤f o
  have h₁:U.card * k ≤ ∑ o,f o:=by
    calc
      _ = ∑ _o∈U,k:=by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ o∈U,f o:=sum_le_sum (fun _ h' => (mem_filter.mp h').2)
      _≤_:=sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h₂:(∑ o,f o) = ∑ t∈S,(A t).card:=by
    simp only [f,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← card_filter]
    simp
  apply (Nat.mul_le_mul_right _ h₁).trans
  rw [h₂,sum_mul]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h
variable {F V Y Ω:Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] [Fintype Ω] [DecidableEq Ω]
variable (A:Ω→V →ₗ[F] Y)
def cost (D n:Nat) :=
  ∀ v:V,v≠0→(univ.filter fun o => A o v=0).card * D≤n
def hit (T:Finset F) (f:F→V):Finset Ω :=
  univ.filter fun o => ¬fits f T∧fits (fun i => A o (f i)) T
omit [DecidableEq Ω] [DecidableEq F] in
theorem single (D n:Nat) (hc:cost A D n) (T:Finset F) (ht:1 < T.card)
    (f:F→V):(hit A T f).card * D≤n:=by
  by_cases h:fits f T
  · simp [hit,h]
  obtain ⟨a,ha,b,hb,hn⟩:=one_lt_card.mp ht
  have he : ¬ ∀ i∈T,f i=predict f a b i:=fun hu => h (realize hu)
  push Not at he
  obtain ⟨i,hi,he⟩:=he
  let v:=f i - predict f a b i
  have hv:v≠0:=sub_ne_zero.mpr he
  apply le_trans _ (hc v hv)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro o ho
  obtain ⟨_,_,x,y,hxy⟩:=mem_filter.mp ho
  have hz:=predict_ok (fun t => A o (f t)) hn x y (hxy a ha) (hxy b hb) i
  have hi':=hxy i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  dsimp only [v]
  rw [map_sub,sub_eq_zero]
  simpa only [predict,pairslope,map_add,map_smul,map_sub] using hi'.trans hz.symm
def extend (T:Finset F) (x : ↥T→V) (i:F) :=
  if hi:i∈T then x ⟨i,hi⟩ else 0
variable (U:F→Finset V)
def some_hit (T:Finset F) :=
  (Fintype.piFinset (fun i : ↥T => U i)).biUnion (fun x => hit A T (extend T x))
theorem triple (D n L:Nat) (hc:cost A D n) (hu : ∀ i,(U i).card≤L)
    (T:Finset F) (ht:T.card=3):(some_hit A U T).card * D≤L^3*n:=by
  apply (Lvm6.ProjectedCode.sum_bound _ _ _ n (fun x _ =>
    single A D n hc T (by omega) (extend T x))).trans
  apply Nat.mul_le_mul_right
  rw [Fintype.card_piFinset]
  have he:=prod_le_prod (s:=(univ:Finset ↥T))
    (f:=fun i => (U i.val).card) (g:=fun _ => L) (fun i _ => hu i)
  rwa [prod_const,card_univ,Fintype.card_coe,ht] at he
theorem counted (o:Ω) (S:Finset F) (f:F→V)
    (hf : ∀ i∈S,f i∈U i) (hm:fits (fun i => A o (f i)) S)
    (T:Finset F) (ht:T∈crooked f S):o∈some_hit A U T:=by
  obtain ⟨hs,hn⟩:=mem_filter.mp ht
  have sub:=(mem_powersetCard.mp hs).1
  let x:=fun i : ↥T => f i
  have he : ∀ i∈T,extend T x i=f i:=by
    intro i hi
    simp [extend,x,hi]
  refine mem_biUnion.mpr ⟨x,Fintype.mem_piFinset.mpr
    (fun i => hf _ (sub i.property)),?_⟩
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rintro ⟨r,s,ha⟩
    exact hn ⟨r,s,fun i hi => (he i hi).symm.trans (ha i hi)⟩
  · obtain ⟨r,s,ha⟩:=hm
    exact ⟨r,s,fun i hi => (congrArg (A o) (he i hi)).trans (ha i (sub hi))⟩
variable [Fintype F]
def bad (H:Nat) :=
  univ.filter fun o => H.choose 2 ≤
    ((univ:Finset F).powersetCard 3 |>.filter fun T => o∈some_hit A U T).card
theorem bound (D n L H:Nat) (hc:cost A D n) (hu : ∀ i,(U i).card≤L) :
    (bad A U H).card * H.choose 2 * D≤(Fintype.card F).choose 3 * (L^3*n):=by
  have h:=many ((univ:Finset F).powersetCard 3) (some_hit A U) D (L^3*n) (H.choose 2)
    (fun _ ht => triple A U D n L hc hu _ (mem_powersetCard.mp ht).2)
  rw [card_powersetCard,card_univ] at h
  exact h
theorem line {o:Ω} {H:Nat} (ho:o∉bad A U H) (hh:1≤H)
    {S:Finset F} (hs:H < S.card) (f:F→V)
    (hf : ∀ i∈S,f i∈U i) (hm:fits (fun i => A o (f i)) S):fits f S:=by
  by_contra he
  apply ho
  refine mem_filter.mpr ⟨mem_univ _,(Lines.count he hh hs).trans (card_le_card ?_)⟩
  intro T ht
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp ht).1).2⟩,counted A U o S f hf hm T ht⟩
end
end ProjectedScalar.Incidence
namespace ProjectedScalar.Aligned
open Finset Lines Fold Gain Claim
noncomputable section
open scoped Classical
variable {F V W I Ω:Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [DecidableEq W] [DecidableEq I] [Fintype Ω] [DecidableEq Ω] {b:Nat}
omit [Fintype F] [DecidableEq F] in
theorem determined {S:Finset F} (hn:1 < S.card) (x y x' y':V)
    (he : ∀ i∈S,x+i • y=x'+i • y') : ∀ i:F,x+i • y=x'+i • y':=by
  obtain ⟨a,ha,c,hc,hn⟩:=one_lt_card.mp hn
  let g:=fun i:F => x+i • y
  intro i
  exact (predict_ok g hn x y rfl rfl i).symm.trans
    (predict_ok g hn x' y' (he a ha) (he c hc) i)
omit [DecidableEq I] in
theorem alignment (A:Ω→V →ₗ[F] (Fin b→F)) (U:F→Finset V)
    (w:Word F V W I) (p:Round F V b) (a d H:Nat) (hh:2≤H)
    (o:Ω) (ho:o∉Incidence.bad A U H)
    (hp : ∀ v i,p.probe i v=A o v i)
    (hu : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    aligned w p a d H:=by
  let S:=scalars w p a d
  intro hc
  change H < S.card at hc
  have h : ∀ i,∃ v,i∈S→possible w p a d i v:=by
    intro i
    by_cases hi:i∈S
    · obtain ⟨v,hv⟩:=(mem_filter.mp hi).2
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hm => False.elim (hi hm)⟩
  choose f hf using h
  have hline : ∀ g:F→V,(∀ i∈S,possible w p a d i (g i))→fits g S:=by
    intro g hg
    apply Incidence.line A U ho (by omega) hc g (fun i hi => hu i _ (hg i hi).1)
    refine ⟨p.first,p.second,?_⟩
    intro i hi
    funext j
    exact (hp (g i) j).symm.trans ((hg i hi).2 j)
  obtain ⟨x,y,hxy⟩:=hline f hf
  refine ⟨x,y,?_⟩
  intro z u hzu
  have hz:z∈S:=mem_filter.mpr ⟨mem_univ _,u,hzu⟩
  let g:=fun i => if i=z then u else f i
  have hg : ∀ i∈S,possible w p a d i (g i):=by
    intro i hi
    by_cases h:i=z
    · subst i
      simpa [g] using hzu
    simpa [g,h] using hf i hi
  obtain ⟨x',y',he⟩:=hline g hg
  have hst:1 < (S.erase z).card:=by rw [card_erase_of_mem hz]; omega
  have heq : ∀ i∈S.erase z,x'+i • y'=x+i • y:=by
    intro i hi
    obtain ⟨hn,hs⟩:=mem_erase.mp hi
    rw [← he i hs,← hxy i hs]
    simp [g,hn]
  have hx:=determined hst x' y' x y heq z
  simpa [g] using (he z hz).trans hx
end
end ProjectedScalar.Aligned
namespace ProjectedScalar.SoundFold
open Finset Probe Fold Gain Claim
noncomputable section
set_option maxHeartbeats 380000
variable {F:Type} [Field F] {m b:Nat}
abbrev Draws (F:Type) (m b:Nat):=Fin b→Point F m
def probes (r:Draws F m b):Table F m →ₗ[F] (Fin b→F) where
  toFun v i:=MvPolynomial.eval (r i) (poly v)
  map_add' u v:=by
    funext i
    simp only [poly,Pi.add_apply,map_sum,map_mul,MvPolynomial.eval_C,add_mul,sum_add_distrib]
  map_smul' a v:=by
    funext i
    simp only [poly,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,MvPolynomial.eval_C,
      mul_assoc,mul_sum,RingHom.id_apply]
variable [DecidableEq F] [Fintype F]
theorem cost (m b:Nat) :
    Incidence.cost (probes (F:=F) (m:=m) (b:=b))
      (Fintype.card F ^ b) (m^b * Fintype.card (Draws F m b)):=by
  intro v hv
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card (t :=
    Fintype.piFinset (fun _:Fin b => zeros v)) ?_)) ?_
  · intro r hr
    apply Fintype.mem_piFinset.mpr
    intro i
    simp only [mem_filter] at hr
    exact mem_filter.mpr ⟨mem_univ _,congrFun hr.2 i⟩
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  simp only [Draws,Point,Fintype.card_fun,Fintype.card_fin]
  rw [← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left (zero_count hv) b
variable {I W:Type} [DecidableEq I] [AddCommGroup W] [Module F W] [DecidableEq W]
theorem generic {V Ω:Type} [AddCommGroup V] [Module F V] [Fintype Ω] [DecidableEq Ω]
    (w:Word F V W I)
    (a d H L b:Nat) (hh:2≤H) (hlim:limit w.sites.card a d≤H)
    (A:Ω→V →ₗ[F] (Fin b→F)) (D N:Nat) (hc:Incidence.cost A D N)
    (U:F→Finset V) (hu : ∀ z,(U z).card≤L)
    (hall : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    ∃ E:Finset Ω,
      E.card * H.choose 2 * D ≤
        (Fintype.card F).choose 3 * (L^3 * N) ∧
    ∀ r∉E,∀ p:Round F V b,
      (∀ v i,p.probe i v=A r v i) →
      ∃ S:Finset F,S.card≤H+2 ∧ ∀ z∉S,
        ∃ B:Finset F,B.card≤L*b ∧ ∀ beta∉B,∀ u,
          a+d≤(child w z u).card→ outgoing p z beta u→predecessor w p a d z u:=by
  refine ⟨_,Incidence.bound A U D N L H hc hu,?_⟩
  intro r hr p hp
  have hline:=Aligned.alignment A U w p a d H hh r hr hp hall
  exact one_fold w p a d H L (by omega) hlim hline U hu hall
theorem recover (w:Word F (Table F m) W I)
    (a d H L b:Nat) (hh:2≤H) (hlim:limit w.sites.card a d≤H)
    (U:F→Finset (Table F m)) (hu : ∀ z,(U z).card≤L)
    (hall : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    ∃ E:Finset (Draws F m b),
      E.card * H.choose 2 * Fintype.card F^b ≤
        (Fintype.card F).choose 3 * (L^3 * (m^b * Fintype.card (Draws F m b))) ∧
    ∀ r∉E,∀ p:Round F (Table F m) b,
      (∀ v i,p.probe i v=MvPolynomial.eval (r i) (poly v)) →
      ∃ S:Finset F,S.card≤H+2 ∧ ∀ z∉S,
        ∃ B:Finset F,B.card≤L*b ∧ ∀ beta∉B,∀ u,
          a+d≤(child w z u).card→ outgoing p z beta u→predecessor w p a d z u :=
  generic w a d H L b hh hlim (probes (F:=F) (m:=m) (b:=b))
    (Fintype.card F^b) (m^b * Fintype.card (Draws F m b)) (cost m b) U hu hall
end
end ProjectedScalar.SoundFold
namespace ProjectedScalar
open Finset Probe Fold Gain Claim SoundFold
noncomputable section
variable {F:Type} [Field F] {m:ℕ}
def mleWeight (t:Point F m) (i:Fin m→Bool):F :=
  ∏ j,if i j then t j else 1 - t j
def dot (w u:Table F m) := ∑ i,w i * u i
def form (w:Table F m):Table F m →ₗ[F] F where
  toFun:=dot w
  map_add' u v:=by simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' z v:=by
    simp only [dot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem mle_apply (t:Point F m) (u:Table F m) :
    form (mleWeight t) u=MvPolynomial.eval t (poly u):=by
  change dot _ _=_
  rw [dot,poly,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,MvPolynomial.eval_C,map_prod,mul_comm]
  congr 1
  unfold mleWeight
  refine prod_congr rfl fun j _ => ?_
  cases i j <;> simp [factor,sub_eq_add_neg]
def message (t:Draws F m 4) (w₀ w₁:Table F m) (σ:F)
    (a:Fin 4→Fin 2→F) (g:Fin 2→F):Round F (Table F m) 4 where
  L:=form w₀
  R:=form w₁
  sigma:=σ
  c0:=g 0
  c1:=g 1
  probe i:=form (mleWeight (t i))
  first i:=a i 0
  second i:=a i 1
def nextTarget (σ:F) (a:Fin 4→Fin 2→F) (g:Fin 2→F) (x β:F) :=
  g 0 + x * (g 1 + x * (σ + g 0)) +
    ∑ j,β^(j.val+1) * (a j 0 + x * a j 1)
def nextWeight (t:Draws F m 4) (w₀ w₁:Table F m) (x β:F):Table F m :=
  fun i => (w₀ i + x * w₁ i) + ∑ j,β^(j.val+1) * mleWeight (t j) i
theorem nextWeight_dot (t:Draws F m 4) (w₀ w₁ u:Table F m) (x β:F) :
    dot (nextWeight t w₀ w₁ x β) u =
      (dot w₀ u + x * dot w₁ u) + ∑ j,β^(j.val+1) * dot (mleWeight (t j)) u:=by
  simp only [dot,nextWeight,add_mul,sum_add_distrib,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => β^(j.val+1) * (mleWeight (t j) i * u i))]
variable [CharP F 2]
theorem wire (t:Draws F m 4) (w₀ w₁ u:Table F m) (σ:F)
    (a:Fin 4→Fin 2→F) (g:Fin 2→F) (x β:F) :
    dot (nextWeight t w₀ w₁ x β) u=nextTarget σ a g x β ↔
    outgoing (message t w₀ w₁ σ a g) x β u:=by
  rw [nextWeight_dot,outgoing,in_characteristic_two,eq_comm]
  rfl
theorem honest (t:Draws F m 4) (w₀ w₁ u v:Table F m) (σ:F)
    (a:Fin 4→Fin 2→F) (g:Fin 2→F) (x β:F)
    (hσ:dot w₀ u + dot w₁ v=σ) (h₀:g 0=dot w₀ u)
    (h₁:g 1=dot w₀ v + dot w₁ u)
    (ha : ∀ j,a j 0=dot (mleWeight (t j)) u∧a j 1=dot (mleWeight (t j)) v) :
    dot (nextWeight t w₀ w₁ x β) (u + x • v)=nextTarget σ a g x β:=by
  apply (wire _ _ _ _ _ _ _ _ _).mpr
  unfold outgoing
  apply congrArg₂ (· + ·)
  · simp only [claim,message,map_add,map_smul,smul_eq_mul]
    change g 0 + x * (g 1 + x * (σ - g 0)) =
      (dot w₀ u + x * dot w₀ v) + x * (dot w₁ u + x * dot w₁ v)
    rw [h₀,h₁,← hσ]
    ring
  · refine sum_congr rfl fun j _ => ?_
    simp only [message,map_add,map_smul,smul_eq_mul,(ha j).1,(ha j).2]
    rfl
end
end ProjectedScalar
namespace ProjectedScalar
open Finset Probe Fold Gain Claim SoundFold
noncomputable section
variable {F:Type} [Field F] [DecidableEq F] {m n:ℕ}
abbrev Received (F:Type) [Field F] (m n:ℕ) :=
  Word F (Table F m) F (Fin n)
def zeroCap (w:Received F m n) (z:ℕ) :=
  ∀ v:Table F m,v≠0→(univ.filter fun i => w.enc i v=0).card≤z
def correctable (w:Received F m n) (S:Finset (Fin n)) (D:ℕ)
    (r:Fin n→F) (v:Table F m) :=
  (S.filter fun i => w.enc i v≠r i).card≤D
theorem unique_row (w:Received F m n) (z D:ℕ) (S:Finset (Fin n)) (r:Fin n→F)
    (u v:Table F m) (hz:zeroCap w z) (hs:z + D + D < S.card)
    (hu:correctable w S D r u) (hv:correctable w S D r v):u=v:=by
  by_contra hn
  let Z:=univ.filter fun i => w.enc i (u-v)=0
  let X:=S.filter fun i => w.enc i u≠r i
  let Y:=S.filter fun i => w.enc i v≠r i
  have h:S ⊆ Z∪X∪Y:=by
    intro i hi
    by_cases hx:w.enc i u=r i
    · by_cases hy:w.enc i v=r i
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr
          ⟨mem_univ _,by rw [map_sub,hx,hy,sub_self]⟩))))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,hy⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,hx⟩))))
  apply Nat.not_le.mpr hs
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (hz _ (sub_ne_zero.mpr hn)) hu)) hv))
def reverseStep (w:Received F m n) (t:Draws F m 4) (w₀ w₁:Table F m)
    (σ:F) (a:Fin 4→Fin 2→F) (g:Fin 2→F)
    (A D:ℕ) (x:F) (u:Table F m) :=
  let S:=child w x u
  ∃ v₀ v₁,
    u=v₀ + x • v₁∧A≤(parent w v₀ v₁).card ∧
    parent w v₀ v₁ ⊆ S∧(S \ parent w v₀ v₁).card≤D ∧
    dot w₀ v₀ + dot w₁ v₁=σ ∧
    g 0=dot w₀ v₀∧g 1=dot w₀ v₁ + dot w₁ v₀ ∧
    (∀ j,dot (mleWeight (t j)) v₀=a j 0∧dot (mleWeight (t j)) v₁=a j 1) ∧
    (∀ v,correctable w S D w.left v↔v=v₀) ∧
    (∀ v,correctable w S D w.right v↔v=v₁)
theorem reverse_of_predecessor (w:Received F m n) (t:Draws F m 4)
    (w₀ w₁:Table F m) (σ:F) (a:Fin 4→Fin 2→F) (g:Fin 2→F)
    (A D z:ℕ) (x:F) (u:Table F m)
    (hz:zeroCap w z) (hA:z + D < A) (hu:A+D≤(child w x u).card)
    (hp:predecessor w (message t w₀ w₁ σ a g) A D x u) :
    reverseStep w t w₀ w₁ σ a g A D x u:=by
  obtain ⟨v₀,v₁,rfl,ha,hm,⟨hσ,h₀,h₁⟩,hd⟩:=hp
  let S:=child w x (v₀ + x • v₁)
  have hs:z + D + D < S.card:=lt_of_lt_of_le (Nat.add_lt_add_right hA D) hu
  have hl:correctable w S D w.left v₀:=by
    apply le_trans _ hd
    apply card_le_card
    intro i hi
    obtain ⟨hi,he⟩:=mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hi,fun hp => he (mem_filter.mp hp).2.1⟩
  have hr:correctable w S D w.right v₁:=by
    apply le_trans _ hd
    apply card_le_card
    intro i hi
    obtain ⟨hi,he⟩:=mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hi,fun hp => he (mem_filter.mp hp).2.2⟩
  refine ⟨v₀,v₁,rfl,ha,keep w v₀ v₁ x,hd,hσ,h₀,h₁,hm,?_,?_⟩
  · exact fun v => ⟨fun h => unique_row w z D S _ v v₀ hz hs h hl,
                     fun e => e.symm ▸ hl⟩
  · exact fun v => ⟨fun h => unique_row w z D S _ v v₁ hz hs h hr,
                     fun e => e.symm ▸ hr⟩
end
end ProjectedScalar
namespace ProjectedScalar
open Finset Probe Fold Gain Claim SoundFold Lvm6.ProjectedLedger
noncomputable section
def probeOrder (F:Type) (m:ℕ):(Fin (4*m)→F) ≃ Draws F m 4 where
  toFun block j i:=block (finProdFinEquiv (j,i))
  invFun t i:=t (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv f:=by
    funext i
    exact congrArg f (finProdFinEquiv.apply_symm_apply i)
  right_inv t:=by funext j i; simp
theorem counter (F:Type) (m:ℕ) (block:Fin (4*m)→F) (j:Fin 4) (i:Fin m) :
    probeOrder F m block j i=block ⟨i.val + m*j.val,(finProdFinEquiv (j,i)).isLt⟩:=rfl
def cap:Stage→ℕ | .outer => 84121 | .middle => 5171
theorem schedule :
    Stage.outer.last=1327443∧Stage.middle.last=416850 ∧
    4*Stage.outer.m=64∧4*Stage.middle.m=48 ∧
    Stage.outer.agreement + Stage.outer.loss=211979 ∧
    Stage.middle.agreement + Stage.middle.loss=12909 ∧
    4*Stage.outer.size=3760∧4*Stage.middle.size=13468:=by decide +kernel
theorem cap_gap (s:Stage):cap s + s.loss < s.agreement:=by
  cases s <;> decide +kernel
theorem points_ratio (s:Stage) (e N:ℕ) (hn:0 < N)
    (he:e * s.last.choose 2 * q^4≤q.choose 3 * (s.size^3 * (s.m^4 * N))) :
    (e:ℚ) / N≤fourPoints s:=by
  have hq:0 < (q:ℚ):=by unfold q; positivity
  have hd:0 < s.last.choose 2:=Nat.choose_pos s.last_spec.1
  have h:(e:ℚ) * s.last.choose 2 * (q:ℚ)^4 ≤
      (q.choose 3:ℚ) * ((s.size:ℚ)^3 * ((s.m:ℚ)^4 * N)):=by exact_mod_cast he
  unfold fourPoints
  rw [bin_eq,bin_eq,bin_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (by positivity))
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h
variable {F:Type} [Field F] [DecidableEq F] [Fintype F]
def listAt {m n:ℕ} (w:Received F m n) (A:ℕ) (x:F) :=
  univ.filter fun v => A≤(child w x v).card
theorem listAt_le {m n A L:ℕ} (w:Received F m n)
    (h : ∀ r:Fin n→F,
      (univ.filter fun v:Table F m =>
        A≤(univ.filter fun i => w.enc i v=r i).card).card≤L)
    (x:F):(listAt w A x).card≤L:=by
  refine le_trans (card_le_card ?_) (h fun i => w.left i + x * w.right i)
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans (card_le_card ?_)⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
def fraction {α:Type} [Fintype α] (U:Finset α):ℚ:=(U.card:ℚ) / Fintype.card α
variable [CharP F 2]
theorem fourth (s:Stage) (w:Received F s.m s.n)
    (hq:Fintype.card F=q)
    (hz:zeroCap w (cap s))
    (hL : ∀ r:Fin s.n→F,
      (univ.filter fun v:Table F s.m =>
        s.agreement≤(univ.filter fun i => w.enc i v=r i).card).card≤s.size) :
    ∃ E:Finset (Fin (4*s.m)→F),fraction E≤fourPoints s ∧
    ∀ block∉E,∀ (w₀ w₁:Table F s.m) (σ:F)
      (a:Fin 4→Fin 2→F) (g:Fin 2→F),
    ∃ X:Finset F,fraction X≤lastScalar s ∧ ∀ x∉X,
    ∃ B:Finset F,fraction B≤lastBatch s ∧ ∀ β∉B,
    ∀ u:Table F s.m,s.agreement + s.loss≤(child w x u).card →
      dot (nextWeight (probeOrder F s.m block) w₀ w₁ x β) u=nextTarget σ a g x β →
      reverseStep w (probeOrder F s.m block) w₀ w₁ σ a g s.agreement s.loss x u:=by
  have lim:limit w.sites.card s.agreement s.loss≤s.last:=by
    apply Nat.div_le_div_right
    have hn:w.sites.card≤s.n:=by simpa using card_le_univ w.sites
    omega
  obtain ⟨E,he,hp⟩:=recover w s.agreement s.loss s.last s.size 4
    s.last_spec.1 lim (listAt w s.agreement) (listAt_le w hL)
    (fun _ _ h => mem_filter.mpr ⟨mem_univ _,(Nat.le_add_right _ _).trans h⟩)
  refine ⟨E.map (probeOrder F s.m).symm.toEmbedding,?_,?_⟩
  · rw [fraction,card_map,Fintype.card_congr (probeOrder F s.m)]
    rw [hq] at he
    exact points_ratio s _ _ Fintype.card_pos he
  intro block hblock w₀ w₁ σ a g
  let t:=probeOrder F s.m block
  have ht:t∉E:=fun h =>
    hblock (mem_map.mpr ⟨t,h,(probeOrder F s.m).symm_apply_apply block⟩)
  obtain ⟨X,hX,ha⟩:=hp t ht (message t w₀ w₁ σ a g)
    (fun v i => mle_apply (t i) v)
  refine ⟨X,?_,?_⟩
  · rw [fraction,hq,lastScalar]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hX) (by positivity)
  intro x hx
  obtain ⟨B,hB,hb⟩:=ha x hx
  refine ⟨B,?_,?_⟩
  · rw [fraction,hq,lastBatch]
    exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact_mod_cast hB) (by positivity)
  intro β hβ u hu heq
  exact reverse_of_predecessor w t w₀ w₁ σ a g _ _ _ x u hz (cap_gap s) hu
    (hb β hβ u hu ((wire t w₀ w₁ u σ a g x β).mp heq))
theorem fourth_extension (s:Stage) (w:Received F s.m s.n)
    (hq:Fintype.card F=q) {H:Type} [Field H] [Fintype H] [DecidableEq H]
    (hh:Fintype.card H=2^(match s with | .outer => 32 | .middle => 64))
    {k d:ℕ} (r:Lvm6.ProjectedCode.Rows H s.n k)
    (hbase:Lvm6.ProjectedCode.Scalar r s.agreement s.size (cap s))
    (e:Fin k ≃ (Fin s.m→Bool)) (b:F ≃ (Fin d→H))
    (enc : ∀ v j,w.enc j v=Lvm6.ProjectedCode.extendOne r b (v ∘ e) j) :
    ∃ E:Finset (Fin (4*s.m)→F),fraction E≤fourPoints s ∧
    ∀ block∉E,∀ (w₀ w₁:Table F s.m) (σ:F)
      (a:Fin 4→Fin 2→F) (g:Fin 2→F),
    ∃ X:Finset F,fraction X≤lastScalar s ∧ ∀ x∉X,
    ∃ B:Finset F,fraction B≤lastBatch s ∧ ∀ β∉B,
    ∀ u:Table F s.m,s.agreement + s.loss≤(child w x u).card →
      dot (nextWeight (probeOrder F s.m block) w₀ w₁ x β) u=nextTarget σ a g x β →
      reverseStep w (probeOrder F s.m block) w₀ w₁ σ a g s.agreement s.loss x u:=by
  have hsmall:(s.size + 1) * (s.size + 1) < Fintype.card H:=by
    rw [hh]
    cases s <;> decide +kernel
  let C:=fun (v:Table F s.m) (j:Fin s.n) => w.enc j v
  have hc:Lvm6.ProjectedCode.Whole C s.agreement s.size (cap s):=by
    apply Lvm6.ProjectedCode.lift hbase hsmall C (fun x i a => b (x (e a)) i) b
    · intro x y h
      funext a
      apply b.injective
      funext i
      simpa only [e.apply_symm_apply] using congrFun (congrFun h i) (e.symm a)
    · intro x j i
      simp only [C,enc,Lvm6.ProjectedCode.extendOne,Function.comp_apply,Equiv.apply_symm_apply]
  apply fourth s w hq
  · intro v hv
    simpa only [C,map_zero] using hc.distance v 0 hv
  · intro y
    apply hc.card_le (fun j => some (y j))
    intro v hv
    refine (mem_filter.mp hv).2.trans (card_le_card ?_)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,congrArg some (mem_filter.mp hj).2⟩
end
end ProjectedScalar
