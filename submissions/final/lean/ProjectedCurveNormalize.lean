import ProjectedCurveSectionSpan
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nullstellensatz

-- ProjectedCurveSectionCone.lean
section
section SourceQuadECSectionExpansion
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Growth
variable [CharP E 2] {b d:Nat}
abbrev BlockIndex (k:Nat):=Fin k × Fin k
abbrev Sample (U:Set (Tuple E k)) (a:Axis k) :=
  {x:Tuple E k // x∈U∧minors x a≠0}
def coordinate (x:Tuple E k) (v:Variable k):=x v.1 v.2
def blockEntry (a:Axis k) (x:Tuple E k) (j:BlockIndex k):=x j.1 (a j.2)
def axis (a:Axis k):Option (Variable k)→Option (Fin k)→Axis k
  | some v,some i => Function.update a i v.2
  | _,_ => a
def blockIndex:Option (Variable k)→Option (Fin k)→Option (BlockIndex k)
  | some v,some i => some (v.1,i)
  | _,_ => none
def weight (E:Type) [Field E] (v:Option (Variable k)) (i:Option (Fin k)):E :=
  if v.isSome=i.isSome then 1 else 0
theorem term (x:Tuple E k) (a:Axis k) (v:Option (Variable k)) :
    minors x a * v.elim 1 (coordinate x) =
      ∑ i,(weight E v i * minors x (axis a v i)) *
        (blockIndex v i).elim 1 (blockEntry a x):=by
  rw [Fintype.sum_option]
  cases v with
  | none => simp [axis,weight,blockIndex]
  | some v =>
    simpa [axis,weight,blockIndex,coordinate,blockEntry,chart] using
      (reconstruct x a v.2 v.1).symm
def letter (t:Fin b→Variable k) (w:Powers (Fin b) d) (s:Slots b d) :
    Option (Variable k):=if s.2.val < (w s.1).val then some (t s.1) else none
variable {U:Set (Tuple E k)} {a:Axis k}
def source (t:Fin b→Variable k) (w:Powers (Fin b) d) (x:Sample U a):E :=
  ∏ s,(letter t w s).elim 1 (coordinate x.val)
def imageTerm (p:Slots b d→Axis k) (x:Sample U a):E :=
  ∏ s,minors x.val (p s)
def fiberTerm (m:Powers (BlockIndex k) (b*d)) (x:Sample U a):E :=
  ∏ j,(blockEntry a x.val j) ^ (m j).val
def scale (b d:Nat) (x:Sample U a):=(minors x.val a) ^ (b*d)
def ell (t:Fin b→Variable k) (w:Powers (Fin b) d)
    (g:Slots b d→Option (Fin k)) (s:Slots b d):=axis a (letter t w s) (g s)
def blockCount (t:Fin b→Variable k) (w:Powers (Fin b) d)
    (g:Slots b d→Option (Fin k)) :=
  frequency (fun s => blockIndex (letter t w s) (g s))
theorem expansion (t:Fin b→Variable k) (w:Powers (Fin b) d) :
    (fun x:Sample U a => scale b d x * source t w x) =
      ∑ g:Slots b d→Option (Fin k),(∏ s,weight E (letter t w s) (g s)) •
        (fun x => imageTerm (ell (a:=a) t w g) x * fiberTerm (b:=b) (d:=d) (blockCount t w g) x):=by
  funext x
  have he:scale b d x = ∏ _s:Slots b d,minors x.val a:=by
    simp [scale,Slots]
  rw [he,source,← prod_mul_distrib]
  simp only [term,Fintype.prod_sum (κ:=fun _:Slots b d => Option (Fin k)),
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,compress,mul_assoc]
  rfl
end Growth
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionExpansion
section SourceQuadECSectionDimension
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Growth
variable [CharP E 2] {U:Set (Tuple E k)} {a:Axis k} {b d r:Nat}
theorem chart_count [Fintype E] (t:Fin b→Variable k)
    (hi:LinearIndependent E (source (U:=U) (a:=a) (d:=d) t))
    (v:Fin r→Sample U a→E)
    (hv : ∀ p:Slots b d→Axis k,imageTerm p∈Submodule.span E (Set.range v)) :
    (d+1)^b≤r * (b*d+1)^(k*k):=by
  let basis:=fun z:Fin r × Powers (BlockIndex k) (b*d) =>
    fun x => v z.1 x * fiberTerm (b:=b) (d:=d) z.2 x
  have hs:=independent_mul _ hi (scale b d)
    (fun x => pow_ne_zero _ x.property.2)
  have hm (w:Powers (Fin b) d) :
      (fun x:Sample U a => scale b d x * source t w x) ∈
        Submodule.span E (Set.range basis):=by
    rw [expansion]
    apply Submodule.sum_mem
    intro g _
    exact Submodule.smul_mem _ _
      (product_span v (fiberTerm (b:=b) (d:=d)) _ (hv _) (blockCount t w g))
  have he:=compare _ basis hs hm
  simpa only [Powers,BlockIndex,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] using he
theorem exponent {b d n C:Nat} (hd:C * (b+1)^b≤d)
    (h:(d+1)^b≤C * (b*d+1)^n):b≤n:=by
  by_contra! hn
  have h₁:b*d+1≤(b+1)*(d+1):=by rw [Nat.add_mul,Nat.mul_add]; omega
  have h₂:C * (b+1)^n≤d :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos b) hn.le)).trans hd
  apply (lt_irrefl ((d+1)^b))
  calc
    _≤C * (b*d+1)^n:=h
    _≤C * ((b+1)*(d+1))^n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ n)
    _=C * (b+1)^n * (d+1)^n:=by rw [mul_pow,mul_assoc]
    _≤d * (d+1)^n:=Nat.mul_le_mul_right _ h₂
    _ < (d+1) * (d+1)^n :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) (pow_pos (Nat.succ_pos _) _)
    _=(d+1)^(n+1):=(pow_succ' _ _).symm
    _≤(d+1)^b:=Nat.pow_le_pow_right (Nat.succ_pos _) hn
def Witness (U:Set (Tuple E k)) (b n:Nat):Prop :=
  ∃ C d,C * (b+1)^b≤d ∧ ∃ a:Axis k,∃ t:Fin b→Variable k,
    LinearIndependent E (source (U:=U) (a:=a) (d:=d) t) ∧
    ∃ r≤C * (b*d+1)^n,∃ v:Fin r→Sample U a→E,
      ∀ p:Slots b d→Axis k,imageTerm p∈Submodule.span E (Set.range v)
theorem dimension [Fintype E] {n:Nat} (h:Witness U b n):b≤n + k*k:=by
  obtain ⟨C,d,hd,a,t,hi,r,hr,v,hv⟩:=h
  have he:=(chart_count t hi v hv).trans (Nat.mul_le_mul_right _ hr)
  rw [mul_assoc,← pow_add] at he
  exact exponent hd he
end Growth
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionDimension
section SourceQuadECSectionClosure
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
inductive Form (E:Type) [Field E] (k:Nat):Nat→(Coordinates E k→E)→Prop
  | linear (L:Coordinates E k →ₗ[E] E):Form E k 1 L
  | mul {m n} {f g} (hf:Form E k m f) (hg:Form E k n g) :
      Form E k (m+n) (fun x => f x * g x)
  | sub {n} {f g} (hf:Form E k n f) (hg:Form E k n g) :
      Form E k n (fun x => f x - g x)
  | sum {I:Type} {n} {f:I→Coordinates E k→E} (s:Finset I)
      (h : ∀ i,Form E k n (f i)):Form E k n (fun x => ∑ i∈s,f i x)
  | prod {n} {f:Fin n→Coordinates E k→E} (h : ∀ i,Form E k 1 (f i)) :
      Form E k n (fun x => ∏ i,f i x)
theorem coordinate_form (a:Axis k):Form E k 1 (fun y => y a) :=
  Form.linear (LinearMap.proj a)
theorem power_form (a:Axis k):Form E k k (fun y => y a ^ k):=by
  have h:=Form.prod (f:=fun _:Fin k => fun y:Coordinates E k => y a)
    (fun _ => coordinate_form _)
  simpa only [prod_const,card_univ,Fintype.card_fin] using h
variable [CharP E 2]
theorem chart_form (a r:Axis k):Form E k k (fun y => minors (chart y a) r):=by
  apply Form.sum (f:=fun w:Fin k→Fin k =>
    fun y:Coordinates E k => ∏ i,y (Function.update a (w i) (r i))) (injections _ _)
  intro w
  exact Form.prod (f:=fun i => fun y => y (Function.update a (w i) (r i)))
    (fun _ => coordinate_form _)
def closure (U:Set (Tuple E k)):Set (Coordinates E k) :=
  {y | ∀ n≤k+1,∀ f,Form E k n f→(∀ x∈U,f (minors x)=0)→f y=0}
variable {U:Set (Tuple E k)} {y:Coordinates E k}
theorem closure_chart (hy:y∈closure U) (a r:Axis k) :
    minors (chart y a) r * y a=y a ^ k * y r:=by
  apply sub_eq_zero.mp
  apply hy (k+1) le_rfl _
    (Form.sub (Form.mul (chart_form a r) (coordinate_form a))
      (Form.mul (power_form a) (coordinate_form r)))
  exact fun x _ => sub_eq_zero.mpr (chart_identity x a r)
theorem realize (hy:y∈closure U) (hn:y≠0) :
    ∃ x:Tuple E k,LinearIndependent E x ∧ ∃ t:E,minors x=t • y:=by
  obtain ⟨a,ha⟩:=Function.ne_iff.mp hn
  change y a≠0 at ha
  refine ⟨chart y a,minor_independent _ a ?_,y a ^ k / y a,?_⟩
  · have h:=closure_chart hy a a
    exact fun hz => (mul_ne_zero (pow_ne_zero k ha) ha) (h.symm.trans (by rw [hz,zero_mul]))
  · funext r
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff ha]
    exact closure_chart hy a r
variable {Q:OuterEnd.Domain E} {hk:k≤24} (W:Series Q hk)
theorem from_closure (hW:W.D=alternating E k) (hy:y∈closure U)
    {x:Tuple E k} {t:E} (hx:minors x=t • y) :
    W.inSpan U x:=by
  intro L hL
  rw [hW]
  change L (minors x)=0
  rw [hx,map_smul,hy 1 (by omega) L (Form.linear L) (by rw [hW] at hL; exact hL),smul_zero]
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionClosure
section SourceQuadECSectionReduction
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Reduction
open Growth
variable {X I J:Type} {n r s:Nat}
def monomial (v:I→X→E) (w:Fin s→I):X→E := ∏ i,v (w i)
theorem prepend (v:I→X→E) (i:I) (w:Fin s→I) :
    monomial v (Fin.cons i w:Fin (s+1)→I)=v i * monomial v w:=by
  simp only [monomial,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
theorem times [Fintype I] (v:I→X→E) (W:Submodule E (X→E))
    (g f:X→E) (hf:f∈Submodule.span E (Set.range v))
    (h : ∀ i,g * v i∈W):g * f∈W:=by
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun E).mp hf
  rw [← hc,mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [mul_smul_comm]
  exact W.smul_mem _ (h i)
variable (v:I→X→E) (l:Fin (n+1)→X→E)
def reduces (r:Nat):Prop :=
  ∀ w:Fin (r+1)→I,monomial v w∈Submodule.span E
    (Set.range (fun z:(Fin r→I) × Fin (n+1) => monomial v z.1 * l z.2))
def family (r s:Nat) (z:(Fin r→I) × (Fin s→Fin (n+1))) :=
  monomial v z.1 * monomial l z.2
theorem iterate [Fintype I] (hr:reduces v l r) (s:Nat) (w:Fin (r+s)→I) :
    monomial v w∈Submodule.span E (Set.range (family v l r s)):=by
  induction s with
  | zero =>
    apply Submodule.subset_span
    refine ⟨(w,Fin.elim0),?_⟩
    simp [family,monomial]
  | succ s ih =>
    have hw:monomial v w=v (w 0) * monomial v (fun i:Fin (r+s) => w i.succ):=by
      exact Fin.prod_univ_succ (n:=r+s) (fun i => v (w i))
    rw [hw]
    apply times _ _ _ _ (ih _)
    rintro ⟨u,p⟩
    change v (w 0) * (monomial v u * monomial l p)∈_
    rw [← mul_assoc,← prepend,mul_comm]
    apply times _ _ _ _ (hr _)
    rintro ⟨z,i⟩
    apply Submodule.subset_span
    refine ⟨(z,Fin.cons i p),?_⟩
    change monomial v z * monomial l (Fin.cons i p:Fin (s+1)→Fin (n+1)) =
      monomial l p * (monomial v z * l i)
    rw [prepend]
    ac_rfl
def exponents (g:Fin s→Fin (n+1)):Powers (Fin n) s :=
  fun i => ⟨(univ.filter fun t => g t=i.succ).card,Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩
def homogeneous (p:Powers (Fin n) s) :=
  l 0 ^ (s - ∑ i,(p i).val) * ∏ i,l i.succ ^ (p i).val
theorem compress (g:Fin s→Fin (n+1)) :
    monomial l g=homogeneous l (exponents g):=by
  have h:=sum_card_fiberwise_eq_card_filter univ univ g
  rw [Fin.sum_univ_succ] at h
  simp only [mem_univ,filter_true,card_univ,Fintype.card_fin] at h
  have hp:=prod_fiberwise_of_maps_to' (s:=univ) (t:=univ) (g:=g)
    (fun _ _ => mem_univ _) l
  rw [monomial,← hp,Fin.prod_univ_succ]
  simp only [homogeneous,exponents,prod_const]
  rw [show s - (∑ i:Fin n,(univ.filter fun t => g t=i.succ).card) =
      (univ.filter fun t => g t=0).card by omega]
def basis (r s:Nat) (z:(Fin r→I) × Powers (Fin n) s) :=
  monomial v z.1 * homogeneous l z.2
theorem spans [Fintype I] (hr:reduces v l r) (s:Nat) (w:Fin (r+s)→I) :
    monomial v w∈Submodule.span E (Set.range (basis v l r s)):=by
  apply Submodule.span_mono _ (iterate v l hr s w)
  rintro _ ⟨⟨u,p⟩,rfl⟩
  exact ⟨(u,exponents p),congrArg (monomial v u * ·) (compress l p).symm⟩
end Reduction
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionReduction
section SourceQuadECSectionNull
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Reduction
open Growth
variable {X I T:Type} {n r m:Nat}
theorem bound [Fintype I] [Fintype T] (v:I→X→E) (l:Fin (n+1)→X→E)
    (hr:reduces v l r) (hm:Fintype.card T=m) (hrm:r≤m) :
    ∃ h≤Fintype.card I ^ r * (m+1)^n,∃ g:Fin h→X→E,
      ∀ p:T→I,(fun x => ∏ i,v (p i) x)∈Submodule.span E (Set.range g):=by
  let s:=m-r
  let J:=(Fin r→I) × Powers (Fin n) s
  let e:=Fintype.equivFin J
  let u:=Fintype.equivFinOfCardEq (show Fintype.card T=r+s by unfold s; omega)
  refine ⟨Fintype.card J,?_,basis v l r s ∘ e.symm,?_⟩
  · simp only [J,Powers,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold s; omega) _)
  intro p
  have he:(fun x => ∏ i,v (p i) x)=monomial v (p ∘ u.symm):=by
    funext x
    simp only [monomial,Finset.prod_apply,Function.comp_apply]
    exact (Equiv.prod_comp u.symm (fun t => v (p t) x)).symm
  rw [he]
  apply Submodule.span_mono _ (spans v l hr s _)
  rintro _ ⟨z,rfl⟩
  exact ⟨e z,congrArg (basis v l r s) (e.symm_apply_apply z)⟩
variable [Fintype E] [CharP E 2] {U:Set (Tuple E k)} {a:Axis k} {b d:Nat}
def imageCoordinate (i:Axis k) (x:Sample U a):=minors x.val i
theorem dimension (hd:(Fintype.card (Axis k))^r * (b+1)^b≤d)
    (hr:r≤b*d) (t:Fin b→Variable k)
    (hi:LinearIndependent E (source (U:=U) (a:=a) (d:=d) t))
    (l:Fin (n+1)→Sample U a→E) (hz:reduces imageCoordinate l r) :
    b≤n + k*k:=by
  apply Growth.dimension (U:=U)
  refine ⟨_,d,hd,a,t,hi,?_⟩
  exact bound (T:=Slots b d) imageCoordinate l hz
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]) hr
end Reduction
open Growth
variable [CharP E 2] {Q:OuterEnd.Domain E} {hk:k≤24} (W:Series Q hk)
structure Projective (U:Set (Tuple E k)) (b:Nat) where
  point : ∃ x∈U,LinearIndependent E x
  r:Nat
  d:Nat
  hd:Fintype.card (Axis k)^r * (b+1)^b≤d
  bound:0 < b→ r≤b*d
  a:Axis k
  t:Fin b→Variable k
  rich:LinearIndependent E (source (U:=U) (a:=a) (d:=d) t)
  null : ∀ n (l:Fin (n+1)→Row × Nat),
    (∀ y∈closure U,(∀ i,W.coeff (l i).1 (l i).2 y=0)→y=0) →
    Reduction.reduces Reduction.imageCoordinate
      (fun i (x:Sample U a) => W.coeff (l i).1 (l i).2 (minors x.val)) r
variable {W} {U:Set (Tuple E k)} {b:Nat}
theorem Projective.intersects [Fintype E] (P:Projective W U b) (n:Nat)
    (hn:n + k*k < b) (l:Fin (n+1)→Row × Nat) :
    ∃ y∈closure U,y≠0 ∧ ∀ i,W.coeff (l i).1 (l i).2 y=0:=by
  by_contra! h
  have hz:=P.null n l (fun y hy hv => by
    by_contra he
    obtain ⟨i,hi⟩:=h y hy he
    exact hi (hv i))
  exact hn.not_ge (Reduction.dimension P.hd (P.bound (by omega)) P.t P.rich _ hz)
theorem Projective.meets [Fintype E] (P:Projective W U b)
    (hW:W.D=alternating E k):W.meets U b:=by
  unfold Series.meets
  generalize he:b-k*k=m
  cases m with
  | zero =>
    intro l
    obtain ⟨x,hx,hi⟩:=P.point
    exact ⟨x,hi,fun L hL => hL x hx,fun i => Fin.elim0 i⟩
  | succ n =>
    intro l
    obtain ⟨y,hy,hn,hv⟩:=P.intersects n (by omega) l
    obtain ⟨x,hi,t,ht⟩:=realize hy hn
    refine ⟨x,hi,from_closure W hW hy ht,?_⟩
    intro i
    rw [hW]
    change W.coeff _ _ (minors x)=0
    rw [ht,map_smul,hv,smul_zero]
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionNull
section SourceQuadECSectionInfinite
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Growth
variable {I J T:Type}
theorem compare_field [Fintype I] [Fintype J] (u:I→T→E) (v:J→T→E)
    (hu:LinearIndependent E u) (hv : ∀ i,u i∈Submodule.span E (Set.range v)) :
    Fintype.card I≤Fintype.card J:=by
  have hi:LinearIndepOn E id (Set.range u) :=
    (linearIndepOn_range_iff hu.injective id).mpr hu
  have hs:Set.range u ⊆ Submodule.span E (Set.range v):=by
    rintro _ ⟨i,rfl⟩
    exact hv i
  obtain ⟨h,hc⟩:=exists_finite_card_le_of_finite_of_linearIndependent_of_span
    (Set.finite_range v) hi hs
  rw [Set.Finite.toFinset_range,Set.Finite.toFinset_range,card_image_of_injective _ hu.injective,
    card_univ] at hc
  exact hc.trans (card_image_le.trans card_univ.le)
variable [CharP E 2] {U:Set (Tuple E k)} {a:Axis k} {b d r n:Nat}
theorem chart_field (t:Fin b→Variable k)
    (hi:LinearIndependent E (source (U:=U) (a:=a) (d:=d) t))
    (v:Fin r→Sample U a→E)
    (hv : ∀ p:Slots b d→Axis k,imageTerm p∈Submodule.span E (Set.range v)) :
    (d+1)^b≤r * (b*d+1)^(k*k):=by
  let basis:=fun z:Fin r × Powers (BlockIndex k) (b*d) =>
    fun x => v z.1 x * fiberTerm (b:=b) (d:=d) z.2 x
  have hs:=independent_mul _ hi (scale b d)
    (fun x => pow_ne_zero _ x.property.2)
  have hm (w:Powers (Fin b) d) :
      (fun x:Sample U a => scale b d x * source t w x) ∈
        Submodule.span E (Set.range basis):=by
    rw [expansion]
    apply Submodule.sum_mem
    intro g _
    exact Submodule.smul_mem _ _
      (product_span v (fiberTerm (b:=b) (d:=d)) _ (hv _) (blockCount t w g))
  have he:=compare_field _ basis hs hm
  simpa only [Powers,BlockIndex,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] using he
def dense (U:Set (Tuple E k)) (b:Nat) (a:Axis k) (t:Fin b→Variable k) :=
  ∀ d,LinearIndependent E (source (U:=U) (a:=a) (d:=d) t)
theorem obstruction (t:Fin b→Variable k) (hi:dense U b a t)
    (hn:n + k*k < b) (l:Fin (n+1)→Sample U a→E)
    (hz:Reduction.reduces Reduction.imageCoordinate l r):False:=by
  let C:=Fintype.card (Axis k)^r
  let d:=C * (b+1)^b + r
  have hd:C * (b+1)^b≤d:=Nat.le_add_right _ _
  have hr:r≤b*d:=(Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left d (by omega))
  obtain ⟨h,hh,v,hv⟩:=Reduction.bound (T:=Slots b d) Reduction.imageCoordinate l hz
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]) hr
  have he:=(chart_field t (hi d) v hv).trans (Nat.mul_le_mul_right _ hh)
  rw [mul_assoc,← pow_add] at he
  exact hn.not_ge (exponent hd he)
end Growth
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionInfinite
section SourceQuadECSectionCone
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Cone
open MvPolynomial Reduction
variable {I T:Type} (v:I→T→E)
def ray (x:I→E):MvPolynomial I E →+* Polynomial E :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)
theorem ray_C (x:I→E) (a:E):ray x (C a)=Polynomial.C a:=eval₂Hom_C _ _ _
theorem ray_X (x:I→E) (i:I) :
    ray x (X i)=Polynomial.C (x i) * Polynomial.X:=eval₂_X _ _ _
def part (r:Nat) (p:MvPolynomial I E) (t:T) :=
  (ray (fun i => v i t) p).coeff r
theorem part_add (r:Nat) (p q:MvPolynomial I E) :
    part v r (p+q)=part v r p + part v r q:=by
  funext t
  simp only [part,map_add,Polynomial.coeff_add,Pi.add_apply]
variable [Fintype I]
theorem part_mem (p:MvPolynomial I E) (r:Nat) :
    part v r p∈Submodule.span E (Set.range (monomial (s:=r) v)):=by
  induction p using MvPolynomial.induction_on generalizing r with
  | C a =>
    cases r with
    | zero =>
      have he:part v 0 (C a)=a • monomial v (Fin.elim0:Fin 0→I):=by
        funext t
        simp [part,ray_C,Reduction.monomial]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    | succ r =>
      have he:part v (r+1) (C a)=0:=by
        funext t
        simp [part,ray_C]
      rw [he]
      exact Submodule.zero_mem _
  | add p q hp hq =>
    rw [part_add]
    exact Submodule.add_mem _ (hp r) (hq r)
  | mul_X p i hp =>
    cases r with
    | zero =>
      have he:part v 0 (p * X i)=0:=by
        funext t
        simp only [part,map_mul,ray_X,← mul_assoc,Polynomial.coeff_mul_X_zero,Pi.zero_apply]
      rw [he]
      exact Submodule.zero_mem _
    | succ r =>
      have he:part v (r+1) (p * X i)=v i * part v r p:=by
        funext t
        simp only [part,map_mul,ray_X,← mul_assoc,Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C,Pi.mul_apply,mul_comm (v i t)]
      rw [he]
      apply times _ _ _ _ (hp r)
      intro w
      exact Submodule.subset_span ⟨Fin.cons i w,prepend v i w⟩
omit [Fintype I] in
theorem part_product {r:Nat} (w:Fin r→I) :
    part v r (∏ i,X (w i))=monomial v w:=by
  funext t
  simp only [part,map_prod,ray_X,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  simp only [← map_prod,Polynomial.coeff_C_mul_X_pow,ite_true,Reduction.monomial,Finset.prod_apply]
def hyperplane (L:(I→E) →ₗ[E] E):MvPolynomial I E :=
  ∑ i,X i * C (L (Pi.single i 1))
theorem apply_linear (L:(I→E) →ₗ[E] E) (x:I→E) :
    ∑ i,x i * L (Pi.single i 1)=L x:=by
  have he:(∑ i,x i • Pi.single i (1:E))=x:=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L he
theorem ray_linear (L:(I→E) →ₗ[E] E) (x:I→E) :
    ray x (hyperplane L)=Polynomial.C (L x) * Polynomial.X:=by
  simp only [hyperplane,map_sum,map_mul,ray_X,ray_C,mul_right_comm _ Polynomial.X]
  simp only [← map_mul,← sum_mul,← map_sum,apply_linear]
theorem part_linear (L:(I→E) →ₗ[E] E) (p:MvPolynomial I E) (r:Nat) :
    part v (r+1) (p * hyperplane L) =
      (fun t => L (fun i => v i t)) * part v r p:=by
  funext t
  simp only [part,map_mul,ray_linear,← mul_assoc,Polynomial.coeff_mul_X,
    Polynomial.coeff_mul_C,Pi.mul_apply,mul_comm (L _)]
end Cone
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionCone
end

-- ProjectedCurveNormalize.lean
section
section SourceQuadECSectionDescent
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Descent
variable {K:Type} [Field K] (e:E →+* K)
def extendForm {I:Type} [Fintype I] (L:(I→E) →ₗ[E] E) :
    (I→K) →ₗ[K] K :=
  ∑ i,e (L (Pi.single i 1)) • (LinearMap.proj i:(I→K) →ₗ[K] K)
theorem extend_apply {I:Type} [Fintype I] (L:(I→E) →ₗ[E] E) (x:I→E) :
    extendForm e L (fun i => e (x i))=e (L x):=by
  rw [← Cone.apply_linear L x]
  simp only [extendForm,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,map_sum,map_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _
theorem descend_independent (x:Tuple E k) (h:LinearIndependent K (lift e x)) :
    LinearIndependent E x:=by
  rw [Fintype.linearIndependent_iff] at *
  intro a ha i
  have hz:(∑ j,e (a j) • lift e x j)=0:=by
    funext t
    have ht:=congrArg e (congrFun ha t)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Pi.zero_apply,
      map_zero,lift] using ht
  exact e.injective ((h _ hz i).trans (map_zero e).symm)
variable [CharP K 2]
theorem lift_minors [CharP E 2] (x:Tuple E k) :
    minors (lift e x)=fun i => e (minors x i):=by
  funext i
  rw [minors_apply,minors_apply,det_map]
  rfl
def preserves (U:Set (Tuple K k)) (x:Tuple K k):Prop :=
  ∀ L:Coordinates K k →ₗ[K] K,(∀ z∈U,L (minors z)=0)→L (minors x)=0
theorem finite_span (U:Set (Tuple K k)) :
    ∃ S:Finset (Tuple K k),↑S ⊆ U ∧ ∀ L:Coordinates K k →ₗ[K] K,
      (∀ z∈S,L (minors z)=0) → ∀ z∈U,L (minors z)=0:=by
  obtain ⟨T,ht,_,he,_⟩:=Submodule.exists_finset_span_eq_linearIndepOn K (minors '' U)
  choose g hg hm using fun i : ↥T => ht i.property
  refine ⟨univ.image g,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact hg i
  intro L hL z hz
  have hsub:Submodule.span K (minors '' U)≤LinearMap.ker L:=by
    rw [← he,Submodule.span_le]
    intro y hy
    let i : ↥T:=⟨y,hy⟩
    exact LinearMap.mem_ker.mpr ((congrArg L (hm i).symm).trans
      (hL _ (mem_image_of_mem _ (mem_univ i))))
  exact LinearMap.mem_ker.mp (hsub (Submodule.subset_span ⟨z,hz,rfl⟩))
def available (S:Finset (Tuple K k)) :=
  ∀ z∈S,∃ x:Tuple E k,lift e x=z
def restricted (U:Set (Tuple K k)):Set (Tuple E k) :=
  {x | lift e x∈U}
variable {I:Type}
abbrev Forms (K:Type) [Field K] (k:Nat) (I:Type):=I→Coordinates K k →ₗ[K] K
def compatible {Q:OuterEnd.Domain E} {hk:k≤24} (W:Series Q hk) (Γ:Forms K k I) :=
  ∀ j n,∃ i,∀ x:Coordinates E k,
    Γ i (fun s => e (x s))=e (W.coeff j n x)
def meets (Γ:Forms K k I) (U:Set (Tuple K k)) (b:Nat) :=
  ∀ l:Fin (b-k*k)→I,∃ x,LinearIndependent K x∧preserves U x ∧
    ∀ i,Γ (l i) (minors x)=0
theorem finite_witnesses [Fintype I] (Γ:Forms K k I) (U:Set (Tuple K k)) (b:Nat)
    (h:meets Γ U b) :
    ∃ S:Finset (Tuple K k),∀ {E:Type} [Field E] [CharP E 2] (e:E →+* K),
      available e S → ∀ {Q:OuterEnd.Domain E} {hk:k≤24} (W:Series Q hk),
        W.D=alternating E k→compatible e W Γ→W.meets (restricted e U) b:=by
  choose x hx hs hh using h
  obtain ⟨T,ht,he⟩:=finite_span U
  refine ⟨T∪univ.image x,?_⟩
  intro E fE cE e hS Q hk W hW hΓ l
  choose g hg using fun i => hΓ (l i).1 (l i).2
  obtain ⟨y,hy⟩:=hS (x g) (mem_union_right _ (mem_image_of_mem _ (mem_univ g)))
  refine ⟨y,descend_independent e y (hy.symm ▸ hx g),?_,?_⟩
  · intro L hL
    rw [hW] at hL ⊢
    apply e.injective
    rw [map_zero,← extend_apply]
    change extendForm e L (fun s => e (minors y s))=0
    rw [← lift_minors,hy]
    apply hs
    apply he
    intro z hz
    obtain ⟨t,rfl⟩:=hS z (mem_union_left _ hz)
    rw [lift_minors,extend_apply]
    exact (congrArg e (hL t (ht hz))).trans (map_zero e)
  · intro i
    rw [hW]
    apply e.injective
    rw [map_zero,← hg i]
    change Γ (g i) (fun s => e (minors y s))=0
    rw [← lift_minors,hy]
    exact hh g i
end Descent
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionDescent
section SourceQuadECSectionConeIdeal
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Cone
open MvPolynomial
variable {I T:Type} (v:I→T→E) {n:Nat}
def cone:Ideal (MvPolynomial I E) where
  carrier:={p | ∀ t,ray (fun i => v i t) p=0}
  zero_mem' _:=map_zero _
  add_mem' hp hq t:=by rw [map_add,hp t,hq t,zero_add]
  smul_mem' p q hq t:=by rw [smul_eq_mul,map_mul,hq t,mul_zero]
theorem cone_zero (r:Nat) {p:MvPolynomial I E} (h:p∈cone v):part v r p=0:=by
  funext t
  rw [part,h t,Polynomial.coeff_zero,Pi.zero_apply]
theorem part_sum {J:Type} (r:Nat) (s:Finset J) (p:J→MvPolynomial I E) :
    part v r (∑ i∈s,p i) = ∑ i∈s,part v r (p i):=by
  funext t
  simp only [part,map_sum,Polynomial.finsetSum_coeff,Finset.sum_apply]
variable [Fintype I] (L:Fin (n+1)→(I→E) →ₗ[E] E)
def sectionIdeal :=
  cone v ⊔ Ideal.span (Set.range (fun i => hyperplane (L i)))
def forms (i:Fin (n+1)) (t:T):=L i (fun j => v j t)
theorem reduction (r:Nat)
    (h : ∀ w:Fin (r+1)→I,∏ i,X (w i)∈sectionIdeal v L) :
    Reduction.reduces v (forms v L) r:=by
  intro w
  obtain ⟨p,hp,q,hq,he⟩:=Submodule.mem_sup.mp (h w)
  obtain ⟨c,hc⟩:=Ideal.mem_span_range_iff_exists_fun.mp hq
  rw [← part_product v w,← he,part_add,cone_zero v _ hp,zero_add,← hc,part_sum]
  apply Submodule.sum_mem
  intro i _
  rw [part_linear]
  apply Reduction.times _ _ _ _ (part_mem v _ _)
  intro z
  exact Submodule.subset_span ⟨(z,i),mul_comm _ _⟩
omit [Fintype I] in
theorem factor {r:Nat} (w:Fin r→I) (i:I) (m:Nat)
    (hm:m≤(univ.filter (fun j => w j=i)).card) :
    (X i:MvPolynomial I E)^m ∣ ∏ j,X (w j):=by
  have hd:(X i:MvPolynomial I E)^m ∣
      ∏ j∈univ.filter (fun t => w t=i),X (w j):=by
    rw [prod_eq_pow_card (b:=X i) (fun j hj => congrArg X (mem_filter.mp hj).2)]
    exact pow_dvd_pow _ hm
  exact hd.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
theorem of_powers (h : ∀ i,∃ m:Nat,X i ^ m∈sectionIdeal v L) :
    ∃ r,Reduction.reduces v (forms v L) r:=by
  choose m hm using h
  refine ⟨∑ i,m i,reduction v L _ ?_⟩
  intro w
  have he:=sum_card_fiberwise_eq_card_filter univ univ w
  simp only [mem_univ,filter_true,card_univ,Fintype.card_fin] at he
  obtain ⟨i,_,hi⟩:=exists_lt_of_sum_lt (lt_of_lt_of_eq (Nat.lt_succ_self _) he.symm)
  exact Ideal.mem_of_dvd _ (factor w i (m i) hi.le) (hm i)
end Cone
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionConeIdeal
section SourceQuadECSectionConeForm
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Cone
open MvPolynomial
theorem ray_one {I:Type} (x:I→E) (p:MvPolynomial I E) :
    Polynomial.eval 1 (ray x p)=aeval x p:=by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ray_C]
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp => simp [map_mul,ray_X,hp]
theorem eval_hyperplane {I:Type} [Fintype I] (x:I→E) (L:(I→E) →ₗ[E] E) :
    aeval x (hyperplane L)=L x:=by
  rw [← ray_one,ray_linear]
  simp
theorem represent {n:Nat} {f:Coordinates E k→E} (h:Form E k n f) :
    ∃ p:MvPolynomial (Axis k) E,∀ y:Coordinates E k,
      ray y p=Polynomial.C (f y) * Polynomial.X^n:=by
  induction h with
  | linear L => exact ⟨hyperplane L,fun y => by rw [ray_linear,pow_one]⟩
  | mul hf hg ih ig =>
    obtain ⟨p,hp⟩:=ih
    obtain ⟨q,hq⟩:=ig
    exact ⟨p*q,fun y => by rw [map_mul,hp,hq,map_mul,pow_add,mul_mul_mul_comm]⟩
  | sub hf hg ih ig =>
    obtain ⟨p,hp⟩:=ih
    obtain ⟨q,hq⟩:=ig
    exact ⟨p-q,fun y => by rw [map_sub,hp,hq,map_sub,sub_mul]⟩
  | sum s h ih =>
    choose p hp using ih
    refine ⟨∑ i∈s,p i,fun y => ?_⟩
    rw [map_sum,map_sum,sum_mul]
    exact sum_congr rfl fun i _ => hp i y
  | prod h ih =>
    choose p hp using ih
    refine ⟨∏ i,p i,fun y => ?_⟩
    rw [map_prod,map_prod]
    simp only [hp,pow_one,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
theorem evaluate {n:Nat} {f:Coordinates E k→E} (h:Form E k n f) :
    ∃ p:MvPolynomial (Axis k) E,∀ y:Coordinates E k,aeval y p=f y ∧
      (f y=0→ ray y p=0):=by
  obtain ⟨p,hp⟩:=represent h
  refine ⟨p,fun y => ?_⟩
  rw [← ray_one,hp]
  simp
end Cone
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionConeForm
section SourceQuadECSectionIntersect
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Cone
open MvPolynomial
variable {I T:Type} [Fintype I] (v:I→T→E) {n:Nat}
variable (L:Fin (n+1)→(I→E) →ₗ[E] E)
theorem hyperplane_zero {y:I→E} (h:y∈zeroLocus E (sectionIdeal v L)) :
    ∀ i,L i y=0:=by
  intro i
  rw [← eval_hyperplane]
  exact h _ (Ideal.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩))
theorem nullstellensatz [IsAlgClosed E]
    (h : ∀ y∈zeroLocus E (sectionIdeal v L),y=0) :
    ∃ r,Reduction.reduces v (forms v L) r:=by
  apply of_powers
  intro i
  change X i∈(sectionIdeal v L).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K:=E)]
  apply mem_vanishingIdeal_iff.mpr
  intro y hy
  rw [aeval_X,h y hy,Pi.zero_apply]
end Cone
namespace Descent
open Growth MvPolynomial
variable [CharP E 2] {I:Type} {b n:Nat} {U:Set (Tuple E k)} {a:Axis k}
variable (L:Fin (n+1)→Coordinates E k →ₗ[E] E)
theorem cone_closure {y:Coordinates E k}
    (hy:y∈zeroLocus E
      (Cone.sectionIdeal (Reduction.imageCoordinate (U:=U) (a:=a)) L)):y∈closure U:=by
  intro m _ f hf hz
  obtain ⟨p,hp⟩:=Cone.evaluate hf
  rw [← (hp y).1]
  apply hy p
  apply Ideal.mem_sup_left
  exact fun t => (hp _).2 (hz t.val t.property.1)
theorem intersects [IsAlgClosed E] (t:Fin b→Variable k) (hi:dense U b a t)
    (hn:n + k*k < b) :
    ∃ x,LinearIndependent E x∧preserves U x ∧ ∀ i,L i (minors x)=0:=by
  let v:=Reduction.imageCoordinate (U:=U) (a:=a)
  have h : ∃ y∈zeroLocus E (Cone.sectionIdeal v L),y≠0:=by
    by_contra! he
    obtain ⟨r,hr⟩:=Cone.nullstellensatz v L he
    exact obstruction t hi hn _ hr
  obtain ⟨y,hy,hne⟩:=h
  have hc:y∈closure U:=cone_closure (a:=a) L hy
  obtain ⟨x,hx,c,he⟩:=realize hc hne
  refine ⟨x,hx,?_,?_⟩
  · intro F hF
    rw [he,map_smul,hc 1 (by omega) F (Form.linear F) hF,smul_zero]
  · intro i
    rw [he,map_smul,Cone.hyperplane_zero v L hy i,smul_zero]
theorem projective [IsAlgClosed E] (Γ:Forms E k I) (t:Fin b→Variable k)
    (hi:dense U b a t) (h : ∃ x∈U,LinearIndependent E x):meets Γ U b:=by
  unfold meets
  generalize he:b-k*k=m
  cases m with
  | zero =>
    intro l
    obtain ⟨x,hx,hi⟩:=h
    exact ⟨x,hi,fun L hL => hL x hx,fun i => Fin.elim0 i⟩
  | succ n =>
    intro l
    exact intersects (Γ ∘ l) t hi (by omega)
end Descent
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionIntersect
section SourceQuadECPlucker
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {I K J S E:Type} [Fintype I] [Fintype K] [Fintype J] [Fintype S] [Field E]
def supportSet (f:I→K):=univ.image f
def supports (I K:Type) [Fintype I] [Fintype K] :=
  (injections I K).image supportSet
def representative [Inhabited K] (I:Type) [Fintype I] (t:Finset K):I→K :=
  if h:t∈supports I K then (mem_image.mp h).choose else default
theorem repr_spec [Inhabited K] {t:Finset K} (h:t∈supports I K) :
    Function.Injective (representative I t)∧supportSet (representative I t)=t:=by
  rw [representative,dite_eq_left h,← inj_mem]
  exact (mem_image.mp h).choose_spec
theorem fiber_sum (d:I→K→E) (B:K→J→E[X]) (W:S→J→E[X])
    (g:I→K) (hg:Function.Injective g) :
    ∑ f∈injections I K with supportSet f=supportSet g,
      (∏ i,C (d i (f i))) * bordered (B ∘ f) W =
    C (det (fun i l => d l (g i))) * bordered (B ∘ g) W:=by
  rw [← det_transpose (fun i l => d l (g i)) rfl,det,_root_.map_sum,sum_mul]
  symm
  apply sum_bij (fun f _ => g ∘ f)
  · intro f hf
    have hb:=(Fintype.bijective_iff_injective_and_card f).mpr ⟨(inj_mem _).mp hf,rfl⟩
    refine mem_filter.mpr ⟨(inj_mem _).mpr (hg.comp hb.1),?_⟩
    ext a
    simp only [supportSet,mem_image,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,he⟩ => ⟨f i,he⟩,fun ⟨i,he⟩ => by
      obtain ⟨t,rfl⟩:=hb.2 i
      exact ⟨t,he⟩⟩
  · intro f _ l _ he
    exact funext fun i => hg (congrFun he i)
  · intro f hf
    obtain ⟨hi,hs⟩:=mem_filter.mp hf
    have he (i:I) : ∃ l,g l=f i:=by
      have h:f i∈supportSet g:=hs ▸ (show f i∈supportSet f from
        mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      simpa [supportSet] using h
    choose l hl using he
    refine ⟨l,(inj_mem _).mpr ?_,funext hl⟩
    intro i j h
    exact (inj_mem _).mp hi (by rw [← hl i,← hl j,h])
  · intro f hf
    let e:=Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨(inj_mem _).mp hf,rfl⟩)
    rw [_root_.map_prod]
    exact congrArg (_ * ·) (bordered_reindex (B ∘ g) W e).symm
variable [Inhabited K]
def sectionPoly (I:Type) [Fintype I] (B:K→J→E[X]) (W:S→J→E[X])
    (t:Finset K):=bordered (B ∘ representative I t) W
theorem maximal_expansion [CharP E 2] (d:I→K→E) (B:K→J→E[X])
    (W:S→J→E[X]) :
    bordered (fun i j => ∑ t,C (d i t) * B t j) W =
      ∑ t∈supports I K,C (det (fun i l => d l (representative I t i))) *
        sectionPoly I B W t:=by
  have hm (f:I→K) (hf:f∈injections I K):supportSet f∈supports I K :=
    mem_image.mpr ⟨f,hf,rfl⟩
  rw [bordered_expand B W (fun i t => C (d i t)),← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hi,he⟩:=repr_spec ht
  have h:=fiber_sum d B W _ hi
  rw [he] at h
  exact h
def sectionMap (I:Type) [Fintype I] (B:K→J→E[X]) (W:S→J→E[X])
    (x:E) (m:Nat):((I→K)→E) →ₗ[E] E :=
  ∑ t∈supports I K,Orbit.taylor (sectionPoly I B W t) x m •
    (LinearMap.proj (representative I t):((I→K)→E) →ₗ[E] E)
theorem linear_taylor [CharP E 2] (d:I→K→E) (B:K→J→E[X])
    (W:S→J→E[X]) (x:E) (m:Nat) :
    sectionMap I B W x m (fun g => det (fun i l => d l (g i))) =
      Orbit.taylor (bordered (fun i j => ∑ t,C (d i t) * B t j) W) x m:=by
  rw [maximal_expansion d B W]
  simp only [sectionMap,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Orbit.taylor,Polynomial.sum_comp,mul_comp,C_comp,finsetSum_coeff,coeff_C_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECPlucker
section SourceQuadECReference
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {k:Nat} {E:Type} [Field E]
def lagProd (z:Fin k→E) (i:Fin k):E[X] :=
  ∏ t∈univ.erase i,(X-C (z t))
def lag (z:Fin k→E) (i:Fin k):E[X] :=
  C ((lagProd z i).eval (z i))⁻¹ * lagProd z i
theorem lag_value (z:Fin k→E) (hz:Function.Injective z) (i j:Fin k) :
    (lag z i).eval (z j)=if i=j then 1 else 0:=by
  rw [lag,eval_mul,eval_C]
  split
  · rename_i h; subst j
    apply inv_mul_cancel₀
    rw [lagProd,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (fun h => (mem_erase.mp ht).1 (hz h.symm))
  · rename_i h
    apply mul_eq_zero_of_right
    rw [lagProd,eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)
      (by rw [eval_sub,eval_X,eval_C,sub_self])
theorem lag_deg (hk:k≤24) (z:Fin k→E) (i:Fin k) :
    (lag z i).natDegree < 65536:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_C,zero_add,lagProd,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin]
  omega
def headRows (p:Fin k→E[X]) (i:Fin k) (t:Fin 65536):E[X] :=
  C ((p i).coeff t.val)
def lowerRows (k:Nat) (G:E[X][X]) (i:Fin (65536-k)) (t:Fin 65536) :=
  (G * X^i.val).coeff t.val
def ref (z:Fin k→E) (G:E[X][X]):=bordered (headRows (lag z)) (lowerRows k G)
theorem ref_eval (z:Fin k→E) (G:E[X][X]) (x:E) :
    (ref z G).eval x=perm (entries (lag z) (G.map (evalRingHom x))):=by
  rw [ref,bordered,← coe_evalRingHom,det_map]
  change det _=det _
  apply congrArg det
  funext i t
  cases i with
  | inl i =>
    exact eval_C
  | inr i =>
    change (evalRingHom x) ((G * X^i.val).coeff t.val)=(G.map (evalRingHom x) * X^i.val).coeff t.val
    rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,map_X]
theorem index_card (hk:k≤24):Fintype.card (Index k)=Fintype.card (Fin 65536):=by
  unfold Index
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega
theorem ref_unit [Fintype E] [CharP E 2] (hk:k≤24)
    (z:Fin k→E) (hz:Function.Injective z) (G:E[X][X]) (x:E)
    {u:E} (hu:u≠0) (hg:G.map (evalRingHom x)=C u * rootProduct z) :
    (ref z G).eval x≠0:=by
  rw [ref_eval,hg]
  apply perm_ne_zero _ (index_card hk)
  rw [block_independent hk _ (lag_deg hk z) _ hz hu]
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  simpa [Finset.sum_apply,onBlock,lag_value z hz] using congrFun ha i
namespace Orbit
variable {Q:OuterEnd.Domain E} (O:Orbit Q)
def sites (Q:OuterEnd.Domain E) (hk:k≤24) (j:Row) (i:Fin k) :=
  Q.point (nextRow j (i.castLE hk))
theorem sites_injective (Q:OuterEnd.Domain E) (hk:k≤24) (j:Row) :
    Function.Injective (sites Q hk j):=by
  intro a b he
  have h:=congrArg Fin.val (Q.point.injective he)
  simp only [nextRow,Fin.val_castLE] at h
  exact Fin.ext (by omega)
theorem sampled_factor [CharP E 2] (hk:k≤24) (j:Row) : ∃ u≠0,
    (O.blockPoly k).map (evalRingHom (O.midpoint k j))=C u * rootProduct (sites Q hk j):=by
  refine ⟨_,O.denom_nonzero hk j,?_⟩
  rw [block_map O hk j]
  exact congrArg (_ * ·) (Fin.prod_univ_eq_prod_range (linear Q j) k).symm
theorem sampled_unit [Fintype E] [CharP E 2] (hk:k≤24) (j:Row) :
    (ref (sites Q hk j) (O.blockPoly k)).eval (O.midpoint k j)≠0:=by
  obtain ⟨u,hu,hg⟩:=O.sampled_factor hk j
  exact ref_unit hk _ (sites_injective Q hk j) _ _ hu hg
end Orbit
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECReference
section SourceQuadECNormalize
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {I J E:Type} [Fintype I] [Fintype J] [Field E] {k:Nat}
theorem pick_row [CharP E 2] [DecidableEq I] (A:I→J→E) (v w:J→E) (l:I)
    (hc:Fintype.card I=Fintype.card J)
    (h : ∀ i,∑ t,A i t * w t=if i=l then 1 else 0) :
    det (Function.update A l v)=det A * ∑ t,v t * w t:=by
  have he:=sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun t _ => congrArg (· * w t) (cramer A v hc t))
  simp only [sum_mul,mul_assoc] at he
  rw [sum_comm] at he
  simpa only [← mul_sum,h,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using he
theorem eval_coefficients (p:E[X]) (hp:p.natDegree < 65536) (x:E) :
    ∑ t:Fin 65536,p.coeff t.val * x^t.val=p.eval x:=by
  have he:=congrArg (eval x) (p.as_sum_range_C_mul_X_pow' hp)
  rw [Fin.sum_univ_eq_sum_range (fun t => p.coeff t * x^t)]
  simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using he.symm
def baseRows (z:Fin k→E) (G:E[X][X]):Index k→Fin 65536→E[X] :=
  Sum.elim (headRows (lag z)) (lowerRows k G)
theorem eval_dual (hk:k≤24) (z:Fin k→E) (hz:Function.Injective z)
    (G:E[X][X]) (x:E) {u:E} (hu:u≠0)
    (hg:G.map (evalRingHom x)=C u * rootProduct z)
    (l:Fin k) (i:Index k) : ∑ t,(baseRows z G i t).eval x * z l ^ t.val =
      if i=Sum.inl l then 1 else 0:=by
  cases i with
  | inl i =>
    simp only [baseRows,Sum.elim_inl,headRows,eval_C,Sum.inl.injEq]
    rw [eval_coefficients _ (lag_deg hk _ i),lag_value z hz]
  | inr i =>
    let g:=G.map (evalRingHom x)
    have he (t:Fin 65536):(baseRows z G (.inr i) t).eval x=(g*X^i.val).coeff t.val:=by
      change (evalRingHom x) ((G * X^i.val).coeff t.val)=_
      rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,map_X]
    have hd:(g*X^i.val).natDegree < 65536:=by
      apply lt_of_le_of_lt natDegree_mul_le
      dsimp [g]
      rw [hg,(root_factor hu z).2,natDegree_X_pow]
      omega
    simp only [he,reduceCtorEq,ite_false]
    rw [eval_coefficients _ hd,eval_mul]
    apply mul_eq_zero_of_left
    dsimp [g]
    rw [hg,eval_mul,rootProduct,eval_prod]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ l)
      (by rw [eval_sub,eval_X,eval_C,sub_self]))
theorem update_map [dI:DecidableEq I] {R:Type} [CommRing R] (A:I→J→R) (v:J→R)
    (φ:R →+* E) (i:I) (D:DecidableEq I) :
    φ (det (@Function.update I (fun _ => J→R) D A i v)) =
      det (@Function.update I (fun _ => J→E) dI (fun l t => φ (A l t)) i (fun t => φ (v t))):=by
  have he:D=dI:=Subsingleton.elim _ _
  subst D
  rw [det_map]
  apply congrArg det
  funext l t
  by_cases hl:l=i
  · subst l; rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne hl,Function.update_of_ne hl]
theorem eval_replacement [CharP E 2] (hk:k≤24) (z:Fin k→E) (hz:Function.Injective z)
    (G:E[X][X]) (x:E) {u:E} (hu:u≠0)
    (hg:G.map (evalRingHom x)=C u * rootProduct z)
    (p:Fin k→E[X]) (hp : ∀ i,(p i).natDegree < 65536)
    (i l:Fin k) :
    (replace (headRows p) (headRows (lag z)) (lowerRows k G) i l).eval x =
      (ref z G).eval x * (p i).eval (z l):=by
  let A:=baseRows z G
  let B:=fun (t:Index k) (r:Fin 65536) => (A t r).eval x
  let v:=fun r:Fin 65536 => (p i).coeff r.val
  let w:=fun r:Fin 65536 => z l ^ r.val
  have hm:=pick_row B v w (Sum.inl l) (index_card hk) (eval_dual hk z hz G x hu hg l)
  have he : ∑ t,v t * w t=(p i).eval (z l):=eval_coefficients _ (hp i) _
  rw [he] at hm
  have hr:(ref z G).eval x=det B:=det_map A (evalRingHom x)
  rw [hr,← hm,replace,← coe_evalRingHom,update_map]
  have hh:(fun t => evalRingHom x (headRows p i t))=v :=
    funext fun t => eval_C
  rw [hh]
  rfl
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECNormalize
end
