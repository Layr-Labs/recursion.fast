import ProjectedCurveSectionBoxes
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import ProjectedCurveSectionRestrict
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas

-- ProjectedCurveSectionPositive.lean
section
section SourceQuadECSectionTiling
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Boxes
variable {I:Type} [Fintype I] (A:Set (I→Nat)) (m:Nat)
abbrev Cell:={z:Box I m // corner z∈A}
abbrev Counted (n:Nat):={x:I→Nat // x∈A ∧ ∑ i,x i≤n}
abbrev Region (n:Nat):=Σ z:Cell A m,Simplex (Active z.val) (n-cost z.val)
def profile:Profile where
  cells:=Cell A m
  dim z:=Fintype.card (Active z.val)
  cost z:=cost z.val
theorem cost_le (z:Cell A m):cost z.val≤(profile A m).weight :=
  single_le_sum (f:=(profile A m).cost) (fun _ _ => Nat.zero_le _) (mem_univ z)
variable {A m}
def point (h:threshold A m) {n:Nat} (hn:(profile A m).weight≤n)
    (z:Region A m n):Counted A n :=
  ⟨inflate z.1.val z.2.val,(h _).mpr (by rw [clip_inflate]; exact z.1.property),by
    rw [inflate_sum]
    exact (Nat.add_le_add_left z.2.property _).trans_eq
      (Nat.add_sub_of_le ((cost_le A m z.1).trans hn))⟩
theorem point_injective (h:threshold A m) {n:Nat} (hn:(profile A m).weight≤n) :
    Function.Injective (point h hn):=by
  rintro ⟨z,u⟩ ⟨w,v⟩ he
  have h₁:inflate z.val u.val=inflate w.val v.val:=congrArg Subtype.val he
  have h₂:z=w:=by
    apply Subtype.ext
    exact (clip_inflate z.val u.val).symm.trans
      ((congrArg (clip m) h₁).trans (clip_inflate w.val v.val))
  subst w
  have h₃:u=v:=Subtype.ext (inflate_injective _ h₁)
  rw [h₃]
theorem point_surjective (h:threshold A m) {n:Nat} (hn:(profile A m).weight≤n) :
    Function.Surjective (point h hn):=by
  rintro ⟨x,hx,hs⟩
  obtain ⟨u,hu⟩:=exists_inflate (m:=m) x
  have he:=inflate_sum _ u
  rw [hu] at he
  refine ⟨⟨⟨clip m x,(h x).mp hx⟩,⟨u,?_⟩⟩,Subtype.ext hu⟩
  change ∑ i,u i≤n-cost (clip m x)
  omega
theorem counted (h:threshold A m) {n:Nat} (hn:(profile A m).weight≤n) :
    Nat.card (Counted A n)=(profile A m).size n:=by
  let e:=Equiv.ofBijective (point h hn) ⟨point_injective h hn,point_surjective h hn⟩
  have hf : ∀ z:Cell A m,Finite (Simplex (Active z.val) (n-cost z.val)) :=
    fun z => simplex_finite _ _
  rw [← Nat.card_congr e,Nat.card_sigma]
  exact sum_congr rfl fun _ _ => simplex_card _ _
omit [Fintype I] in
theorem free (ha:IsLowerSet A) (h:threshold A m) (z:Cell A m)
    (x:I→Nat) (hx : ∀ i,(z.val i).val≠m→x i=0):x∈A:=by
  apply (h _).mpr
  refine ha (show corner (clip m x)≤corner z.val from ?_) z.property
  intro i
  change min (x i) m≤(z.val i).val
  by_cases he:(z.val i).val=m
  · rw [he]; exact min_le_right _ _
  rw [hx i he]
  omega
end Boxes
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionTiling
section SourceQuadECBases
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Cardinal MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {K I R:Type} [Field K] [CommRing R] [Algebra K R] [IsDomain R]
theorem normalized_trdeg {s:Nat} (g:MvPolynomial (Fin s) K →ₐ[K] R)
    (hi:Function.Injective g) (ht:g.IsIntegral):Algebra.trdeg K R=s:=by
  let:=g.toRingHom.toAlgebra
  have:IsScalarTower K (MvPolynomial (Fin s) K) R :=
    .of_algebraMap_eq fun x => (g.commutes x).symm
  have:FaithfulSMul (MvPolynomial (Fin s) K) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have:Algebra.IsIntegral (MvPolynomial (Fin s) K) R:=⟨ht⟩
  have hb:=(IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A:=R)
  exact hb.cardinalMk_eq_trdeg.symm.trans (mk_fin s)
theorem independent_generators (v:I→R) (hv:Algebra.adjoin K (Set.range v) = ⊤)
    {s:Nat} (hs:Algebra.trdeg K R=s) :
    ∃ t:Fin s→I,AlgebraicIndependent K (v ∘ t):=by
  have ha:Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) R:=by
    rw [hv]
    have:=Algebra.isIntegral_of_surjective (R:=(⊤ : Subalgebra K R)) (B:=R)
      (fun x => ⟨⟨x,⟨⟩⟩,rfl⟩)
    infer_instance
  obtain ⟨t,ht,hb⟩:=exists_isTranscendenceBasis_subset (R:=K) (Set.range v)
  have he:Cardinal.mk (Fin s)=Cardinal.mk t:=(mk_fin s).trans (hs.symm.trans hb.cardinalMk_eq_trdeg.symm)
  obtain ⟨e⟩:=Cardinal.eq.mp he
  have hx (i:Fin s) : ∃ j,v j=(e i).val:=ht (e i).property
  choose f hf using hx
  refine ⟨f,?_⟩
  have he':v ∘ f=Subtype.val ∘ e:=funext hf
  rw [he']
  exact hb.1.comp _ e.injective
theorem quotient_coordinates_generate (P:Ideal (MvPolynomial I K)) :
    Algebra.adjoin K (Set.range (fun i => Ideal.Quotient.mk P (X i))) = ⊤ := by
  let q:=Ideal.Quotient.mkₐ K P
  change Algebra.adjoin K (Set.range (q ∘ (X:I→MvPolynomial I K))) = ⊤
  rw [Set.range_comp,← AlgHom.map_adjoin,adjoin_range_X,Algebra.map_top,AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective K P
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECBases
section SourceQuadPurityDimension
namespace Lvm6.ProjectedCode.Width25.Purity
theorem dimension_of_integral (A R:Type*) [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.IsIntegral A R] [FaithfulSMul A R]:ringKrullDim R=ringKrullDim A:=by
  refine le_antisymm (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A R)) ?_) ?_
  · intro p q hpq
    exact Ideal.IsIntegral.under_lt_under (R:=A) (I:=p.asIdeal) (J:=q.asIdeal) hpq
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨⟨P,hP,h⟩⟩:=Ideal.nonempty_primesOver (S:=R) l.head.asIdeal
  obtain ⟨L,hL,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL]
  exact le_iSup_of_le L le_rfl
theorem dimension_of_finite {K R:Type*} [Field K] [CommRing R] [Algebra K R]
    {s:Nat} (g:MvPolynomial (Fin s) K →ₐ[K] R) (hinj:Function.Injective g)
    (hint:g.IsIntegral):ringKrullDim R = ↑s:=by
  let A:=MvPolynomial (Fin s) K
  let:Algebra A R:=g.toRingHom.toAlgebra
  have:FaithfulSMul A R:=(faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have:Algebra.IsIntegral A R:=⟨hint⟩
  rw [dimension_of_integral A R]
  simp [A,ringKrullDim_eq_zero_of_field]
end Lvm6.ProjectedCode.Width25.Purity
end SourceQuadPurityDimension
section SourceQuadECIndependent
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Cardinal MvPolynomial
open scoped Classical
noncomputable section
theorem dimension_and_trdeg (K R:Type) [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [Algebra.FiniteType K R] :
    ∃ d:Nat,ringKrullDim R=d∧Algebra.trdeg K R=d:=by
  obtain ⟨s,f,hi,ht⟩:=exists_integral_inj_algHom_of_fg K R
  exact ⟨s,Lvm6.ProjectedCode.Width25.Purity.dimension_of_finite f hi ht,normalized_trdeg f hi ht⟩
variable {K I:Type} [Field K] [Fintype I]
variable (P:Ideal (MvPolynomial I K)) [P.IsPrime]
theorem exists_independent_coordinates :
    ∃ d:Nat,ringKrullDim (MvPolynomial I K ⧸ P)=d ∧
      ∃ t:Fin d→I,AlgebraicIndependent K (fun j => Ideal.Quotient.mk P (X (t j))):=by
  obtain ⟨d,he,ht⟩:=dimension_and_trdeg K (MvPolynomial I K ⧸ P)
  exact ⟨d,he,independent_generators _ (quotient_coordinates_generate P) ht⟩
theorem independent_coordinates_le {J:Type} [Fintype J] (t:J→I)
    (h:AlgebraicIndependent K (fun j => Ideal.Quotient.mk P (X (t j)))) :
    ↑(Fintype.card J)≤ringKrullDim (MvPolynomial I K ⧸ P):=by
  obtain ⟨d,he,ht⟩:=dimension_and_trdeg K (MvPolynomial I K ⧸ P)
  have hi:=h.cardinalMk_le_trdeg
  rw [mk_fintype,ht,Nat.cast_le] at hi
  rw [he]
  exact Nat.cast_le.mpr hi
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECIndependent
section SourceQuadECSectionStandard
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open MonomialOrder MvPolynomial Boxes
variable {I K:Type} [Fintype I] [LinearOrder I] [Field K]
abbrev Ring (I K:Type) [Field K]:=MvPolynomial I K
abbrev Variety (I K:Type) [Field K]:=Ideal (Ring I K)
def standard (P:Variety I K):Set (I→Nat) :=
  {x | ∀ p∈P,p≠0 → ¬ ∀ i,degLex.degree p i≤x i}
theorem standard_lower (P:Variety I K):IsLowerSet (standard P) :=
  fun _ _ h hs p hp hn hm => hs p hp hn (fun i => (hm i).trans (h i))
theorem zero_normal (P:Variety I K) (p:Ring I K)
    (hs : ∀ m∈p.support,(fun i => m i)∈standard P)
    (hp:p∈P):p=0:=by
  by_contra hn
  exact hs _ (degLex.degree_mem_support hn) p hp hn (fun _ => le_rfl)
theorem coordinate_independent (P:Variety I K) {m:Nat} (hm:threshold (standard P) m)
    (z:Cell (standard P) m) :
    AlgebraicIndependent K (fun j:Active z.val => Ideal.Quotient.mk P (X j.val)):=by
  let t:Active z.val→I:=Subtype.val
  have ht:Function.Injective t:=Subtype.val_injective
  have he:aeval (R:=K) (fun j:Active z.val => Ideal.Quotient.mk P (X j.val)) =
      (Ideal.Quotient.mkₐ K P).comp (rename t):=by
    ext j
    simp only [aeval_X,AlgHom.comp_apply,rename_X,Ideal.Quotient.mkₐ_eq_mk,t]
  unfold AlgebraicIndependent
  rw [he]
  intro f g h
  have hp:rename t (f-g)∈P:=by
    rw [map_sub,← Ideal.Quotient.eq]
    exact h
  have hz:rename t (f-g)=0:=by
    refine zero_normal P _ ?_ hp
    intro x hx
    rw [support_rename_of_injective ht] at hx
    obtain ⟨y,_,rfl⟩:=mem_image.mp hx
    apply free (standard_lower P) hm z
    intro i hi
    exact Finsupp.mapDomain_of_notMem_range y i (by
      rintro ⟨j,rfl⟩
      exact hi j.property)
  exact sub_eq_zero.mp (rename_injective t ht (hz.trans (map_zero (rename t)).symm))
abbrev Index (P:Variety I K):=Counted (standard P)
def term (P:Variety I K) {n:Nat} (z:Index P n):Ring I K :=
  monomial (Finsupp.equivFunOnFinite.symm z.val) 1
theorem degree_term (P:Variety I K) {n:Nat} (z:Index P n) :
    (term P z).totalDegree≤n:=by
  apply (totalDegree_monomial_le _ _).trans
  change Finsupp.degree (Finsupp.equivFunOnFinite.symm z.val)≤n
  rw [Finsupp.degree_eq_sum]
  exact z.property.2
theorem finite_index (P:Variety I K) (n:Nat):Finite (Index P n):=by
  have:=simplex_finite I n
  exact Finite.of_injective (fun z:Index P n => (⟨z.val,z.property.2⟩:Simplex I n))
    (fun _ _ h => Subtype.ext (congrArg (fun v:Simplex I n => v.val) h))
def quotient (P:Variety I K):=Ideal.Quotient.mkₐ K P
theorem independent (P:Variety I K) (n:Nat) [Fintype (Index P n)] :
    LinearIndependent K (fun z:Index P n => quotient P (term P z)):=by
  rw [Fintype.linearIndependent_iff]
  intro c hc z
  let p := ∑ j,c j • term P j
  have hp:p∈P:=by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.mkₐ_eq_mk K P]
    simpa only [p,map_sum,map_smul,quotient] using hc
  have hz:p=0:=by
    apply zero_normal P _ _ hp
    intro m hm
    by_contra hn
    apply mem_support_iff.mp hm
    rw [show p=_ from rfl,coeff_sum]
    apply sum_eq_zero
    intro j _
    have hne:Finsupp.equivFunOnFinite.symm j.val≠m:=by
      intro he
      subst m
      exact hn j.property.1
    rw [term,coeff_smul,coeff_monomial,ite_eq_right hne,smul_zero]
  have ht:=congrArg (fun f:Ring I K => f.coeff (Finsupp.equivFunOnFinite.symm z.val)) hz
  dsimp only [p] at ht
  rw [coeff_sum,sum_eq_single_of_mem z (mem_univ _)] at ht
  · simpa only [term,coeff_smul,coeff_monomial,ite_true,smul_eq_mul,mul_one,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using ht
  intro j _ hj
  rw [term,coeff_smul,coeff_monomial,ite_eq_right,smul_zero]
  exact fun he => hj (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he))
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionStandard
section SourceQuadECSectionBasis
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open MonomialOrder MvPolynomial Boxes
variable {I K:Type} [Fintype I] [LinearOrder I] [Field K]
theorem normal (P:Variety I K) (p:Ring I K) {n:Nat} (h:p.totalDegree≤n) :
    ∃ r:Ring I K,r.totalDegree≤n∧quotient P p=quotient P r ∧
      ∀ m∈r.support,(fun i => m i)∈standard P:=by
  let B:Set (Ring I K):={b | b∈P∧b≠0}
  have hb : ∀ b∈B,IsUnit (degLex.leadingCoeff b) :=
    fun _ h' => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero_iff.mpr h'.2)
  obtain ⟨g,r,he,hd,hs⟩:=div_set hb p
  let q := ∑ b∈g.support,g b * b.val
  have he':p=q+r:=by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul] using he
  have hq:q∈P:=Ideal.sum_mem _ (fun b _ => P.mul_mem_left _ b.property.1)
  have hh:q∈restrictTotalDegree I K n:=by
    apply Submodule.sum_mem
    intro b _
    rw [mem_restrictTotalDegree,mul_comm]
    exact (degLex_totalDegree_monotone (hd b)).trans h
  refine ⟨r,?_,?_,fun m hm b h₁ h₂ => hs m hm b ⟨h₁,h₂⟩⟩
  · rw [← mem_restrictTotalDegree,show r=p-q by rw [he',add_sub_cancel_left]]
    exact Submodule.sub_mem _ ((mem_restrictTotalDegree _ _ _).mpr h) hh
  · rw [he',map_add]
    have hz:quotient P q=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hq
    rw [hz,zero_add]
theorem spans (P:Variety I K) (p:Ring I K) {n:Nat} (h:p.totalDegree≤n) :
    quotient P p∈Submodule.span K
      (Set.range (fun z:Index P n => quotient P (term P z))):=by
  obtain ⟨r,hr,he,hs⟩:=normal P p h
  rw [he,r.as_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hd:Finsupp.degree m≤n:=(le_totalDegree hm).trans hr
  rw [Finsupp.degree_eq_sum] at hd
  let z:Index P n:=⟨fun i => m i,hs m hm,hd⟩
  have he':term P z=monomial m 1:=by
    unfold term
    exact congrArg (fun a => monomial a (1:K)) (Finsupp.equivFunOnFinite.symm_apply_apply m)
  have hu:monomial m (r.coeff m)=r.coeff m • term P z:=by
    rw [he',smul_monomial,smul_eq_mul,mul_one]
  rw [hu,map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)
def value (P:Variety I K) (n:Nat):=Nat.card (Index P n)
def cutoff (P:Variety I K):Nat :=
  if P = ⊥ then 0 else (threshold_exists _ (standard_lower P)).choose
theorem bot_standard:standard (⊥ : Variety I K)=Set.univ:=by
  apply Set.eq_univ_of_forall
  exact fun x p hp hn => False.elim (hn (Ideal.mem_bot.mp hp))
theorem cutoff_spec (P:Variety I K):threshold (standard P) (cutoff P):=by
  by_cases hp:P = ⊥
  · subst P
    rw [bot_standard]
    exact fun _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _)
  rw [cutoff,ite_eq_right hp]
  exact (threshold_exists _ (standard_lower P)).choose_spec
def data (P:Variety I K):=profile (standard P) (cutoff P)
theorem data_represents (P:Variety I K) [P.IsPrime] {d:Nat}
    (hd:ringKrullDim (Ring I K ⧸ P) = ↑d) :
    (data P).represents (value P) d:=by
  refine ⟨?_,fun _ hn => counted (cutoff_spec P) hn⟩
  intro z
  have he:=independent_coordinates_le P _ (coordinate_independent P (cutoff_spec P) z)
  rw [hd] at he
  exact Nat.cast_le.mp he
theorem compare {V J L:Type} [AddCommGroup V] [Module K V] [Fintype J] [Fintype L]
    (u:J→V) (v:L→V) (hu:LinearIndependent K u)
    (hv : ∀ i,u i∈Submodule.span K (Set.range v)) :
    Fintype.card J≤Fintype.card L:=by
  have hi:LinearIndepOn K id (Set.range u) :=
    (linearIndepOn_range_iff hu.injective id).mpr hu
  have hs:Set.range u ⊆ Submodule.span K (Set.range v):=by
    rintro _ ⟨i,rfl⟩
    exact hv i
  obtain ⟨h,hc⟩:=exists_finite_card_le_of_finite_of_linearIndependent_of_span
    (Set.finite_range v) hi hs
  rw [Set.Finite.toFinset_range,Set.Finite.toFinset_range,card_image_of_injective _ hu.injective,
    card_univ] at hc
  exact hc.trans (card_image_le.trans card_univ.le)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionBasis
section SourceQuadECSectionPositive
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open MonomialOrder MvPolynomial Boxes
variable {I K:Type} [Fintype I] [LinearOrder I] [Field K]
def dim (P:Variety I K):Nat :=
  if _hp:P.IsPrime then (exists_independent_coordinates P).choose else 0
def degree (P:Variety I K):Nat:=(data P).degree (dim P)
variable (P:Variety I K) [P.IsPrime]
omit [LinearOrder I] in
theorem dim_spec :
    ringKrullDim (Ring I K ⧸ P)=(dim P:Nat) ∧
    ∃ t:Fin (dim P)→I,AlgebraicIndependent K (fun j => Ideal.Quotient.mk P (X (t j))):=by
  rw [dim,dite_eq_left (inferInstance:P.IsPrime)]
  exact (exists_independent_coordinates P).choose_spec
theorem lower (n:Nat):vol (dim P) n≤value P n:=by
  obtain ⟨t,ht⟩:=(dim_spec P).2
  let g:=(quotient P).comp (rename t)
  have hg:Function.Injective g:=by
    have he:g=aeval (R:=K) (fun j => Ideal.Quotient.mk P (X (t j))):=by
      ext i
      simp [g,quotient]
    rw [he]
    exact ht
  let a:=fun z:Simplex (Fin (dim P)) n => Finsupp.equivFunOnFinite.symm z.val
  have ha:Function.Injective a:=fun _ _ h =>
    Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
  have hu:=((basisMonomials _ K).linearIndependent.comp a ha).map'
    g.toLinearMap (LinearMap.ker_eq_bot.mpr hg)
  have hv (z:Simplex (Fin (dim P)) n) :
      (g.toLinearMap ∘ (basisMonomials _ K ∘ a)) z ∈
        Submodule.span K (Set.range (fun u:Index P n => quotient P (term P u))):=by
    apply spans P (rename t (monomial (a z) 1))
    apply (totalDegree_rename_le _ _).trans
    apply (totalDegree_monomial_le _ _).trans
    change Finsupp.degree (a z)≤n
    rw [Finsupp.degree_eq_sum]
    exact z.property
  have:=simplex_finite (Fin (dim P)) n
  have:=finite_index P n
  let:Fintype (Index P n):=Fintype.ofFinite _
  let:Fintype (Simplex (Fin (dim P)) n):=Fintype.ofFinite _
  have h:=compare _ _ hu hv
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,simplex_card,Fintype.card_fin] at h
  exact h
theorem degree_pos:1≤degree P:=by
  let D:=data P
  let d:=dim P
  let N:=D.weight + Fintype.card D.cells * d + 1
  have rep:=data_represents P (dim_spec P).1
  have h₀:vol d N≤D.size N:=(lower P N).trans_eq
    (rep.2 N (show D.weight≤N by unfold N; omega))
  have hi:D.size N≤D.degree d * vol d N + Fintype.card D.cells * edge d N:=by
    rw [Profile.size,Profile.degree,sum_mul,
      show Fintype.card D.cells * edge d N = ∑ _:D.cells,edge d N by
        rw [sum_const,card_univ,smul_eq_mul],← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have hz:D.dim z≤d:=rep.1 z
    have hw:vol (D.dim z) (N-D.cost z)≤vol (D.dim z) N :=
      Nat.choose_le_choose _ (by omega)
    split
    · rename_i he
      rw [one_mul,← he]
      exact hw.trans (Nat.le_add_right _ _)
    · have h:D.dim z≤d-1:=by omega
      rw [zero_mul,zero_add,edge,ite_eq_right (show d≠0 by omega)]
      exact hw.trans (vol_mono h _)
  apply compare_leading (d:=d) (n:=N) (c:=Fintype.card D.cells)
    (by unfold N; omega)
  rw [one_mul]
  exact h₀.trans hi
omit [P.IsPrime] in
theorem degree_bot:degree (⊥ : Variety I K)=1:=by
  apply le_antisymm _ (degree_pos _)
  apply (sum_le_card_nsmul _ _ 1 (fun _ _ => by split <;> decide)).trans
  rw [card_univ,smul_eq_mul,mul_one]
  apply Fintype.card_le_one_iff.mpr
  change ∀ x y:Cell (standard (⊥ : Variety I K)) (cutoff (⊥ : Variety I K)),x=y
  rw [cutoff,ite_eq_left rfl]
  exact fun x y => Subtype.ext (funext fun i => Fin.ext (by omega))
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionPositive
end

-- ProjectedCurvePrimeDegree.lean
section
section SourceQuadPurity
namespace Lvm6.ProjectedCode.Width25.Purity
open Ideal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
theorem maximal_height {K I:Type*} [Field K] [Finite I]
    (M:Ideal (MvPolynomial I K)) [M.IsMaximal] :
    (M.height:WithBot ℕ∞)=ringKrullDim (MvPolynomial I K):=by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    let f:=(MvPolynomial.renameEquiv K e.symm).toRingEquiv
    have:(M.map f).IsMaximal:=Ideal.map_isMaximal_of_equiv f
    rw [← f.height_map M,ringKrullDim_eq_of_ringEquiv f]
    exact ih _
  | h_empty =>
    refine le_antisymm Ideal.height_le_ringKrullDim_of_isPrime ?_
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyRingEquiv K _),
      ringKrullDim_eq_zero_of_field]
    exact WithBot.coe_le_coe.mpr (bot_le:(0:ℕ∞)≤M.height)
  | @h_option I _ ih =>
    let f:=(MvPolynomial.optionEquivLeft K I).toRingEquiv
    let N:=M.map f
    let p:=N.under (MvPolynomial I K)
    have:N.IsMaximal:=Ideal.map_isMaximal_of_equiv f
    have:p.IsMaximal:=Polynomial.isMaximal_comap_C_of_isJacobsonRing N
    rw [← f.height_map M,ringKrullDim_eq_of_ringEquiv f,
      Polynomial.height_eq_height_add_one p N,Polynomial.ringKrullDim_of_isNoetherianRing,
      WithBot.coe_add,WithBot.coe_one,ih p]
theorem quotient_height_one {K I:Type*} [Field K] [Finite I]
    (p:Ideal (MvPolynomial I K)) [p.IsPrime] (hp:p.height=1) :
    ringKrullDim (MvPolynomial I K ⧸ p) + 1=ringKrullDim (MvPolynomial I K):=by
  obtain ⟨M,hM,hpM⟩:=Ideal.exists_le_maximal p Ideal.IsPrime.ne_top'
  obtain ⟨⟨x,hx⟩⟩:=UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  have hx':x≠0:=by
    intro hn
    exact p.ne_bot_of_height_eq_one hp (by simpa [hn] using hx)
  rw [hx] at hpM ⊢
  refine le_antisymm (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hx')) ?_
  rw [← maximal_height M]
  exact Ideal.height_le_ringKrullDim_quotient_add_one ((Ideal.span_singleton_le_iff_mem M).mp hpM)
theorem quotient_normalized (K R:Type*) [Field K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] [IsNoetherianRing R]
    (J:Ideal R) [J.IsPrime] (hj:J ≠ ⊥) (hh:J.height≤1) :
    ringKrullDim (R ⧸ J) + 1=ringKrullDim R:=by
  obtain ⟨s,g,hinj,hint⟩:=exists_integral_inj_algHom_of_fg K R
  let A:=MvPolynomial (Fin s) K
  let:Algebra A R:=g.toRingHom.toAlgebra
  have:FaithfulSMul A R:=(faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have:Algebra.IsIntegral A R:=⟨hint⟩
  let p:=J.under A
  have hp:p ≠ ⊥ := Ideal.under_ne_bot A hj
  have he:p.height=1:=by
    refine le_antisymm ?_ ?_
    · apply le_trans _ hh
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p J]
      exact le_self_add
    · simpa using (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hp))
  rw [dimension_of_integral (A ⧸ p) (R ⧸ J),dimension_of_integral A R]
  exact quotient_height_one p he
theorem purity {K I:Type*} [Field K] [Fintype I]
    (P:Ideal (MvPolynomial I K)) [P.IsPrime] (f:MvPolynomial I K) (hf:f∉P)
    (Q:Ideal (MvPolynomial I K)) (hQ:Q∈(P ⊔ Ideal.span {f}).minimalPrimes) :
    ringKrullDim (MvPolynomial I K ⧸ Q) + 1=ringKrullDim (MvPolynomial I K ⧸ P):=by
  have hPQ:P≤Q:=le_sup_left.trans hQ.le
  have hmem:f∈Q:=(Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQ.le)
  have:Q.IsPrime:=hQ.isPrime
  let J:=Q.map (Ideal.Quotient.mk P)
  have:J.IsPrime:=Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPQ)
  have hj:J ≠ ⊥ := by
    intro hj
    have h:=Ideal.mem_map_of_mem (Ideal.Quotient.mk P) hmem
    rw [show Q.map (Ideal.Quotient.mk P) = ⊥ from hj,Ideal.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem] at h
    exact hf h
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)]
  exact quotient_normalized K _ J hj (Ideal.map_height_le_one_of_mem_minimalPrimes hQ)
end Lvm6.ProjectedCode.Width25.Purity
end SourceQuadPurity
section SourceQuadECSectionSeparate
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {I K J:Type} [Field K] [Fintype J]
theorem separators (L:Variety I K) (Q:J→Variety I K)
    (hq:Function.Injective Q) (hm : ∀ j,Q j∈L.minimalPrimes) :
    ∃ g:J→Ring I K,(∀ j,g j∉Q j)∧(∀ i j,i≠j→g j∈Q i):=by
  have h : ∀ i j:J,∃ u:Ring I K,i≠j→u∈Q i∧u∉Q j:=by
    intro i j
    by_cases hij:i=j
    · exact ⟨1,fun hn => (hn hij).elim⟩
    have hn : ¬ Q i≤Q j :=
      fun hle => hij (hq (le_antisymm hle ((hm j).2 (hm i).1 hle)))
    obtain ⟨u,hu,hv⟩:=Set.not_subset.mp (show ¬ (Q i:Set (Ring I K)) ⊆ Q j from hn)
    exact ⟨u,fun _ => ⟨hu,hv⟩⟩
  choose u hu using h
  refine ⟨fun j => ∏ i∈univ.erase j,u i j,?_,?_⟩
  · intro j hj
    have:(Q j).IsPrime:=(hm j).isPrime
    obtain ⟨i,hi,hij⟩:=Ideal.IsPrime.prod_mem_iff.mp hj
    exact (hu i j (mem_erase.mp hi).1).2 hij
  · intro i j hij
    exact (Q i).prod_mem (mem_erase.mpr ⟨hij,mem_univ _⟩) (hu i j hij).1
theorem isolate (P:Variety I K) (f:Ring I K) (Q:J→Variety I K)
    (hm : ∀ j,Q j∈(P ⊔ Ideal.span {f}).minimalPrimes)
    (g:J→Ring I K) (hg : ∀ j,g j∉Q j) (hv : ∀ i j,i≠j→g j∈Q i)
    (a:Ring I K) (b:J→Ring I K) (h:f*a + ∑ j,g j * b j∈P) :
    ∀ i,b i∈Q i:=by
  intro i
  have hpi:P≤Q i:=le_sup_left.trans (hm i).le
  have hfi:f∈Q i:=(Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans (hm i).le)
  have hb : ∑ j,g j * b j∈Q i :=
    ((Q i).add_mem_iff_right ((Q i).mul_mem_right _ hfi)).mp (hpi h)
  rw [← add_sum_erase _ _ (mem_univ i)] at hb
  have ht : ∑ j∈univ.erase i,g j * b j∈Q i :=
    Ideal.sum_mem _ (fun j hj => (Q i).mul_mem_right _ (hv i j (mem_erase.mp hj).1.symm))
  exact ((hm i).isPrime.mem_or_mem (((Q i).add_mem_iff_left ht).mp hb)).resolve_left (hg i)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionSeparate
section SourceQuadECSectionRelations
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {I K J X:Type} [Field K] [Fintype J] [Fintype X]
variable {Y:J→Type} [∀ j,Fintype (Y j)]
def modIndependent (P:Variety I K) (u:X→Ring I K):Prop :=
  ∀ c:X→K,(∑ x,c x • u x)∈P → ∀ x,c x=0
theorem modIndependent_iff (P:Variety I K) (u:X→Ring I K) :
    modIndependent P u↔LinearIndependent K (fun i => quotient P (u i)):=by
  rw [Fintype.linearIndependent_iff]
  simp only [modIndependent,quotient,← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.mkₐ_eq_mk K P,map_sum,map_smul]
def combined (f:Ring I K) (g:J→Ring I K)
    (u:X→Ring I K) (v:(j:J)→Y j→Ring I K):X ⊕ Sigma Y→Ring I K :=
  Sum.elim (fun x => f * u x) (fun z => g z.1 * v z.1 z.2)
theorem combined_independent (P:Variety I K) [P.IsPrime] (f:Ring I K) (hf:f∉P)
    (Q:J→Variety I K) (hm : ∀ j,Q j∈(P ⊔ Ideal.span {f}).minimalPrimes)
    (g:J→Ring I K) (hg : ∀ j,g j∉Q j) (hv : ∀ i j,i≠j→g j∈Q i)
    (u:X→Ring I K) (v:(j:J)→Y j→Ring I K)
    (hu:modIndependent P u) (hw : ∀ j,modIndependent (Q j) (v j)) :
    modIndependent P (combined f g u v):=by
  intro c hc
  let a := ∑ x,c (.inl x) • u x
  let b:=fun j => ∑ y,c (.inr ⟨j,y⟩) • v j y
  have h:f * a + ∑ j,g j * b j∈P:=by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma] at hc
    simpa only [combined,Sum.elim_inl,Sum.elim_inr,← mul_smul_comm,← mul_sum] using hc
  have hb:=isolate P f Q hm g hg hv a b h
  have hz (j:J) (y:Y j):c (.inr ⟨j,y⟩)=0 :=
    hw j (fun y => c (.inr ⟨j,y⟩)) (hb j) y
  have hz' (j:J):b j=0:=by simp only [b,hz,zero_smul,sum_const_zero]
  simp only [hz',mul_zero,sum_const_zero,add_zero] at h
  have ha:a∈P:=(Ideal.IsPrime.mem_or_mem' h).resolve_left hf
  rintro (x | ⟨j,y⟩)
  · exact hu (fun x => c (.inl x)) ha x
  · exact hz j y
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionRelations
section SourceQuadECSectionCard
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open MonomialOrder MvPolynomial Boxes
variable {I K:Type} [Fintype I] [LinearOrder I] [Field K]
variable {J:Type} [Fintype J]
theorem cut_bound (P:Variety I K) [P.IsPrime] (f:Ring I K) (hf:f∉P)
    (Q:J→Variety I K) (hm : ∀ j,Q j∈(P ⊔ Ideal.span {f}).minimalPrimes)
    (g:J→Ring I K) (hg : ∀ j,g j∉Q j) (hv : ∀ i j,i≠j→g j∈Q i)
    (s n:Nat) (hd : ∀ j,(g j).totalDegree≤s) (hs:s≤n) (he:f.totalDegree≤n) :
    (∑ j,value (Q j) (n-s)) + value P (n-f.totalDegree)≤value P n:=by
  let X:=Index P (n-f.totalDegree)
  let Y:=fun j => Index (Q j) (n-s)
  let:Fintype X := @Fintype.ofFinite _ (finite_index _ _)
  let : ∀ j,Fintype (Y j):=fun j => @Fintype.ofFinite _ (finite_index _ _)
  let:Fintype (Index P n) := @Fintype.ofFinite _ (finite_index _ _)
  let u:=fun z:X => term P z
  let v:=fun j (z:Y j) => term (Q j) z
  have hu:modIndependent P u:=(modIndependent_iff P u).mpr (independent P _)
  have hw (j):modIndependent (Q j) (v j) :=
    (modIndependent_iff (Q j) (v j)).mpr (independent (Q j) _)
  have hi:=(modIndependent_iff _ _).mp (combined_independent P f hf Q hm g hg hv u v hu hw)
  have ht : ∀ z,(combined f g u v z).totalDegree≤n:=by
    rintro (x | ⟨j,y⟩)
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left (degree_term P x) _).trans
        (Nat.add_sub_of_le he).le)
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hd j) (degree_term (Q j) y)).trans
        (Nat.add_sub_of_le hs).le)
  have hc:=compare _ _ hi (fun z => spans P _ (ht z))
  rw [Fintype.card_sum,Fintype.card_sigma,add_comm] at hc
  simp only [← Nat.card_eq_fintype_card] at hc
  exact hc
theorem hilbert_bound (P:Variety I K) [P.IsPrime] (f:Ring I K) (hf:f∉P)
    (Q:J→Variety I K) (hq:Function.Injective Q)
    (hm : ∀ j,Q j∈(P ⊔ Ideal.span {f}).minimalPrimes)
    (d:Nat) (hp:dim P=d + 1) (hd : ∀ j,dim (Q j)=d) :
    ∑ j,degree (Q j)≤f.totalDegree * degree P:=by
  obtain ⟨g,hg,hv⟩:=separators _ Q hq hm
  let s := ∑ j,(g j).totalDegree
  have hs (j):(g j).totalDegree≤s :=
    single_le_sum (f:=fun i => (g i).totalDegree) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hr:(data P).represents (value P) (d+1) :=
    data_represents P (by rw [← hp]; exact (dim_spec P).1)
  have hc (j):(data (Q j)).represents (value (Q j)) d:=by
    have:(Q j).IsPrime:=(hm j).isPrime
    exact data_represents _ (by rw [← hd j]; exact (dim_spec (Q j)).1)
  simp only [degree,hd,hp]
  exact Profile.bezout (Q:=fun j => data (Q j)) (G:=fun j => value (Q j))
    hr hc s f.totalDegree (fun n => cut_bound P f hf Q hm g hg hv s n hs)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionCard
section SourceQuadECOpenPoints
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
open Finset MvPolynomial Growth
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {K I:Type} [Field K] {k:Nat}
def openPoints (P:Ideal (Equation K k)):Set (Tuple K k) :=
  {x | LinearIndependent K x∧(fun i:Variable k => x i.1 i.2)∈zeroLocus K P}
theorem dual_rows [Fintype I] (x:Fin k→I→K) (h:LinearIndependent K x) :
    ∃ B:Fin k→I→K,∀ i j,∑ t,B i t * x j t=if i=j then 1 else 0:=by
  let f:=Fintype.linearCombination K x
  have hi:Function.Injective f :=
    fun _ _ hh => funext (Fintype.linearIndependent_iffₛ.mp h _ _ hh)
  obtain ⟨g,hg⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hx (j:Fin k):g (x j)=Pi.single j 1:=by
    have he:f (Pi.single j 1)=x j:=by
      change ∑ i:Fin k,(Pi.single j (1:K):Fin k→K) i • x i=x j
      simp [Pi.single_apply]
    rw [← he,← LinearMap.comp_apply,hg,LinearMap.id_apply]
  refine ⟨fun i t => g (Pi.single t 1) i,?_⟩
  intro i j
  have hh : ∑ t,x j t • (Pi.single t (1:K):I→K)=x j:=by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  have ht:=congrFun ((congrArg g hh).trans (hx j)) i
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,
    Pi.single_apply] using ht
variable [CharP K 2]
theorem minor_exists_field (x:Tuple K k) (h:LinearIndependent K x) :
    ∃ a,minors x a≠0:=by
  obtain ⟨B,hB⟩:=dual_rows x h
  by_contra! hz
  have hp:=perm_row_mix (fun t j => x j t) B (fun w => hz w)
  simp only [hB] at hp
  have hu:perm (fun i j:Fin k => if i=j then (1:K) else 0)=1:=by
    refine Eq.trans (congrArg perm ?_) (perm_unit (L:=K) (J:=Fin k))
    funext i j
    by_cases he:i=j <;> simp [he]
  exact one_ne_zero (hu.symm.trans hp)
def pivot (K:Type) [Field K] (a:Axis k):Equation K k :=
  det (fun i j => X (j,a i))
theorem pivot_value (x:Tuple K k) (a:Axis k) :
    run (RingHom.id K) x (pivot K a)=minors x a:=by
  rw [pivot,det_map,minors_apply]
  simp only [run_X]
  rfl
omit [CharP K 2] in
theorem run_aeval (x:Tuple K k) (f:Equation K k) :
    run (RingHom.id K) x f=aeval (coordinate x) f:=rfl
variable [IsAlgClosed K]
theorem prime_of_chart (P:Ideal (Equation K k)) [hp:P.IsPrime]
    (a:Axis k) (hn : ∃ x∈openPoints P,minors x a≠0)
    (f:Equation K k) (hf : ∀ x:Sample (openPoints P) a,run (RingHom.id K) x.val f=0) :
    f∈P:=by
  have hnot:pivot K a∉P:=by
    obtain ⟨x,hx,he⟩:=hn
    intro h
    exact he ((pivot_value x a).symm.trans (hx.2 _ h))
  have hprod:f * pivot K a∈P:=by
    rw [← hp.radical,← vanishingIdeal_zeroLocus_eq_radical (K:=K)]
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    let x:Tuple K k:=fun i t => y (i,t)
    have he:coordinate x=y:=by funext i; cases i; rfl
    rw [← he,← run_aeval,map_mul,pivot_value]
    by_cases hz:minors x a=0
    · rw [hz,mul_zero]
    have hx:x∈openPoints P :=
      ⟨minor_independent x a hz,show coordinate x∈zeroLocus K P by rwa [he]⟩
    exact mul_eq_zero_of_left (hf ⟨x,hx,hz⟩) _
  exact (hp.mem_or_mem hprod).resolve_right hnot
theorem prime_of_openPoints (P:Ideal (Equation K k)) [P.IsPrime]
    (hn:(openPoints P).Nonempty) (f:Equation K k)
    (hf : ∀ x∈openPoints P,run (RingHom.id K) x f=0):f∈P:=by
  obtain ⟨x,hx⟩:=hn
  obtain ⟨a,ha⟩:=minor_exists_field x hx.1
  exact prime_of_chart P a ⟨x,hx,ha⟩ f fun y => hf y.val y.property.1
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
end SourceQuadECOpenPoints
section SourceQuadECDense
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
open Finset MvPolynomial Growth
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {K:Type} [Field K] {k b d:Nat}
theorem count_letters (u:Fin (d+1)) :
    (univ.filter fun j:Fin d => j.val < u.val).card=u.val:=by
  by_cases hu:u.val < d
  · let v:Fin d:=⟨u.val,hu⟩
    have he:(univ.filter fun j:Fin d => j.val < u.val)=Iio v:=by
      ext j
      rw [mem_filter_univ,mem_Iio]
      rfl
    rw [he,Fin.card_Iio]
  · have he:(univ.filter fun j:Fin d => j.val < u.val)=univ:=by
      ext j
      simp only [mem_filter_univ,mem_univ,iff_true]
      omega
    rw [he,card_univ,Fintype.card_fin]
    omega
theorem source_powers [CharP K 2] (t:Fin b→Variable k) (w:Powers (Fin b) d)
    {U:Set (Tuple K k)} {a:Axis k} (x:Sample U a) :
    source t w x = ∏ i,coordinate x.val (t i) ^ (w i).val:=by
  rw [source,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  have he (j:Fin d):(letter t w (i,j)).elim 1 (coordinate x.val) =
      if j.val < (w i).val then coordinate x.val (t i) else 1:=by
    dsimp [letter]
    split <;> rfl
  simp only [he]
  rw [← prod_filter (fun j:Fin d => j.val < (w i).val) (fun _ => coordinate x.val (t i)),
    prod_const,count_letters]
def boxPoly (c:Powers (Fin b) d→K):MvPolynomial (Fin b) K :=
  ∑ w,C (c w) * ∏ i,X i ^ (w i).val
theorem box_independent (c:Powers (Fin b) d→K) (h:boxPoly c=0) :
    ∀ w,c w=0:=by
  let index:=fun w:Powers (Fin b) d => Finsupp.indicator univ (fun i _ => (w i).val)
  have hi:Function.Injective index:=by
    intro u v he
    funext i
    apply Fin.ext
    simpa only [index,Finsupp.indicator_of_mem (mem_univ i)] using DFunLike.congr_fun he i
  intro w
  have ht:=congrArg (fun p:MvPolynomial (Fin b) K => p.coeff (index w)) h
  simp only [boxPoly,coeff_sum,coeff_C_mul] at ht
  have he (v:Powers (Fin b) d) :
      (∏ i,X i ^ (v i).val:MvPolynomial (Fin b) K).coeff (index w) =
      if w=v then 1 else 0:=by
    rw [coeff_prod_X_pow _ (fun i => (v i).val)]
    change (if index w=index v then 1 else 0:K)=_
    simp only [hi.eq_iff]
  simpa [he] using ht
theorem eval_box {R:Type} [CommRing R] [Algebra K R] (v:Fin b→R)
    (c:Powers (Fin b) d→K) :
    aeval v (boxPoly c) = ∑ w,algebraMap K R (c w) * ∏ i,v i ^ (w i).val:=by
  simp only [boxPoly,map_sum,map_mul,aeval_C,map_prod,map_pow,aeval_X]
variable [CharP K 2] [IsAlgClosed K]
theorem dense_coordinates (P:Ideal (Equation K k)) [P.IsPrime]
    (a:Axis k) (hn : ∃ x∈openPoints P,minors x a≠0)
    (t:Fin b→Variable k)
    (ht:AlgebraicIndependent K (fun j => Ideal.Quotient.mk P (X (t j)))) :
    Growth.dense (openPoints P) b a t:=by
  intro d
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply box_independent
  let f:Fin b→Equation K k:=fun i => X (t i)
  have hmem:aeval f (boxPoly c)∈P:=by
    apply prime_of_chart P a hn
    intro x
    rw [run_aeval,← AlgHom.comp_apply,comp_aeval,eval_box]
    have hh:=congrFun hc x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,source_powers,
      f,aeval_X,show ∀ u:K,algebraMap K K u=u from fun _ => rfl] using hh
  apply algebraicIndependent_iff_injective_aeval.mp ht
  rw [map_zero]
  have he:=Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [← Ideal.Quotient.mkₐ_eq_mk K P,← AlgHom.comp_apply,comp_aeval] at he
  exact he
theorem dense_of_prime (P:Ideal (Equation K k)) [P.IsPrime]
    (hd:ringKrullDim (Equation K k ⧸ P) = ↑d) (hn:(openPoints P).Nonempty) :
    ∃ (a:Axis k) (t:Fin d→Variable k),Growth.dense (openPoints P) d a t:=by
  obtain ⟨b,hb,t,ht⟩:=exists_independent_coordinates P
  have he:b=d:=Nat.cast_injective (hb.symm.trans hd)
  subst b
  obtain ⟨x,hx⟩:=hn
  obtain ⟨a,ha⟩:=minor_exists_field x hx.1
  exact ⟨a,t,dense_coordinates P a ⟨x,hx,ha⟩ t ht⟩
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
end SourceQuadECDense
section SourceQuadECPrimeDegree
noncomputable section
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
def PrimeDegree (K:Type) [Field K] (k:Nat):Prop :=
  ∃ degree:Ideal (Equation K k)→Nat,degree ⊥ = 1 ∧
    (∀ P,P.IsPrime→1≤degree P) ∧
    (∀ (P:Ideal (Equation K k)),P.IsPrime → ∀ f:Equation K k,f∉P →
      ∀ S:Finset (Ideal (Equation K k)),
      (∀ Q∈S,Q∈(P ⊔ Ideal.span {f}).minimalPrimes) →
      ∑ Q∈S,degree Q≤f.totalDegree * degree P)
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
end
end SourceQuadECPrimeDegree
end

-- ProjectedCurvePhysical.lean
section
section SourceQuadECSectionPrime
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open MonomialOrder MvPolynomial Boxes
variable {I K:Type} [Fintype I] [LinearOrder I] [Field K]
omit [LinearOrder I] in
theorem child_dim (P:Variety I K) [P.IsPrime] (f:Ring I K) (hf:f∉P)
    (Q:Variety I K) (hq:Q∈(P ⊔ Ideal.span {f}).minimalPrimes) :
    dim Q + 1=dim P:=by
  have:Q.IsPrime:=hq.isPrime
  have hd:=Lvm6.ProjectedCode.Width25.Purity.purity P f hf Q hq
  rw [(dim_spec Q).1,(dim_spec P).1] at hd
  exact_mod_cast hd
theorem prime_bound (P:Variety I K) [P.IsPrime] (f:Ring I K) (hf:f∉P)
    (S:Finset (Variety I K)) (hs : ∀ Q∈S,Q∈(P ⊔ Ideal.span {f}).minimalPrimes) :
    ∑ Q∈S,degree Q≤f.totalDegree * degree P:=by
  rcases S.eq_empty_or_nonempty with rfl | ⟨Q,hQ⟩
  · rw [sum_empty]
    exact Nat.zero_le _
  have hp:=(child_dim P f hf Q (hs Q hQ)).symm
  have hd (j:S):dim j.val=dim Q :=
    Nat.add_right_cancel ((child_dim P f hf j.val (hs j.val j.property)).trans hp)
  rw [← sum_attach]
  exact hilbert_bound P f hf (fun j:S => j.val) Subtype.val_injective
    (fun j => hs _ j.property) (dim Q) hp hd
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
theorem prime_degree (K:Type) [Field K] (k:Nat):PrimeDegree K k:=by
  let E:=Fintype.equivFin (Variable k)
  let:LinearOrder (Variable k):=LinearOrder.lift' E E.injective
  refine ⟨Hilbert.degree,Hilbert.degree_bot,?_,?_⟩
  · intro P hp
    exact Hilbert.degree_pos P
  · intro P hp f hf S hs
    exact Hilbert.prime_bound P f hf S hs
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
end SourceQuadECSectionPrime
section SourceQuadECPrimeChart
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
open MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
abbrev PrimeChart (K:Type) [Field K] (k:Nat) :=
  {P:Ideal (Equation K k) // P.IsPrime∧(openPoints P).Nonempty}
namespace PrimeChart
variable {K:Type} [Field K] {k:Nat}
def point (x:Tuple K k):=RingHom.ker (run (RingHom.id K) x)
theorem maximal_point (x:Tuple K k):(point x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a,run_C _ _ _⟩
theorem mem_open (P:Ideal (Equation K k)) (x:Tuple K k) :
    x∈openPoints P↔LinearIndependent K x∧P≤point x:=by
  constructor
  · exact fun h => ⟨h.1,fun _ hf => h.2 _ hf⟩
  · exact fun h => ⟨h.1,fun _ hf => h.2 hf⟩
def root (K:Type) [Field K] (h:k≤65536):PrimeChart K k :=
  ⟨⊥,Ideal.isPrime_bot,Domain.coord K ∘ Fin.castLE h,
    (mem_open _ _).mpr ⟨(Domain.coord_independent K 65536).comp _ (Fin.castLE_injective h),
      bot_le⟩⟩
theorem root_iff (h:k≤65536) (x:Tuple K k) :
    x∈openPoints (root K h).val↔LinearIndependent K x :=
  (mem_open _ _).trans ⟨And.left,fun hx => ⟨hx,bot_le⟩⟩
variable (P:PrimeChart K k)
def dim:Nat:=by
  let:P.val.IsPrime:=P.property.1
  exact (exists_independent_coordinates P.val).choose
theorem dimension:ringKrullDim (Equation K k ⧸ P.val) = ↑(dim P):=by
  let:P.val.IsPrime:=P.property.1
  exact (exists_independent_coordinates P.val).choose_spec.1
theorem drop (f:Equation K k) (hf:f∉P.val) (Q:PrimeChart K k)
    (hQ:Q.val∈(P.val ⊔ Ideal.span {f}).minimalPrimes) :
    dim Q < dim P:=by
  let:P.val.IsPrime:=P.property.1
  have h:=Lvm6.ProjectedCode.Width25.Purity.purity P.val f hf Q.val hQ
  rw [dimension Q,dimension P,← Nat.cast_succ,Nat.cast_inj] at h
  exact h.le
theorem zero_iff_maximal:dim P=0↔P.val.IsMaximal:=by
  let:P.val.IsPrime:=P.property.1
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  constructor
  · intro h
    have:Ring.KrullDimLE 0 (Equation K k ⧸ P.val) :=
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr (by rw [dimension P,h,Nat.cast_zero])
    exact Ring.KrullDimLE.isField_of_isDomain
  intro h
  have he:=ringKrullDim_eq_zero_of_isField h
  rwa [dimension P,Nat.cast_eq_zero] at he
theorem simple [CharP K 2] [IsAlgClosed K] :
    dim P=0↔(openPoints P.val).Subsingleton:=by
  rw [zero_iff_maximal]
  constructor
  · intro hm x hx y hy
    have he:P.val=point x :=
      hm.eq_of_le (maximal_point x).ne_top ((mem_open _ _).mp hx).2
    funext i j
    apply (slice_iff (e:=RingHom.id K) i j (y i j) x).mp
    have h:slice i j (y i j)∈point y :=
      (slice_iff (e:=RingHom.id K) i j (y i j) y).mpr rfl
    rwa [← hm.eq_of_le (maximal_point y).ne_top ((mem_open _ _).mp hy).2,he] at h
  intro h
  obtain ⟨x,hx⟩:=P.property.2
  let:P.val.IsPrime:=P.property.1
  have he:P.val=point x:=by
    apply le_antisymm ((mem_open _ _).mp hx).2
    intro f hf
    apply prime_of_openPoints _ P.property.2
    intro y hy
    rwa [h hy hx]
  exact he.symm ▸ maximal_point x
end PrimeChart
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
end SourceQuadECPrimeChart
section SourceQuadECPrimeFamily
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.PrimeChart
open MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {H K:Type} [Field H] [Field K] {k:Nat} (j:H →+* K)
theorem eval_mapped (x:Tuple K k) (p:Equation H k) :
    run (RingHom.id K) x (MvPolynomial.map j p)=run j x p :=
  MvPolynomial.eval_map j (fun v:Variable k => x v.1 v.2) p
theorem mapped_degree (p:Equation H k) :
    (MvPolynomial.map j p).totalDegree=p.totalDegree:=by
  simp only [totalDegree,support_map_of_injective _ j.injective]
def step (P Q:PrimeChart K k):Prop :=
  ∃ p:Equation H k,p.totalDegree≤k∧MvPolynomial.map j p∉P.val ∧
    Q.val∈(P.val ⊔ Ideal.span {MvPolynomial.map j p}).minimalPrimes
variable [Fintype H]
theorem finite_step (P:PrimeChart K k):{Q | step j P Q}.Finite:=by
  let B:=restrictTotalDegree (Variable k) H k
  have:Finite B:=Module.finite_of_finite H
  let T (p:B):=(P.val ⊔ Ideal.span {MvPolynomial.map j p.val}).minimalPrimes
  have ht:(⋃ p,T p).Finite:=Set.finite_iUnion
    (fun p => Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  refine (ht.preimage (f:=fun Q:PrimeChart K k => Q.val)
    Subtype.val_injective.injOn).subset ?_
  rintro Q ⟨p,hp,_,hQ⟩
  exact Set.mem_iUnion.mpr ⟨⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩,hQ⟩
def closed (T:Set (PrimeChart K k)):Prop :=
  ∀ P∈T,∀ Q,step j P Q→Q∈T
theorem finite_family (P:PrimeChart K k) :
    ∃ T:Set (PrimeChart K k),T.Finite∧P∈T∧closed j T:=by
  induction he:dim P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    let S:={Q | step j P Q}
    have:Finite S:=(finite_step j P).to_subtype
    have hd (Q:S):dim Q.val < n:=by
      obtain ⟨p,_,hf,hQ⟩:=Q.property
      exact (drop P _ hf _ hQ).trans_eq he
    choose T ht hm hc using fun Q:S => ih _ (hd Q) Q.val rfl
    refine ⟨insert P (⋃ Q,T Q),(Set.finite_iUnion ht).insert _,Set.mem_insert _ _,?_⟩
    intro Q hQ R hR
    apply Set.mem_insert_of_mem
    rcases Set.mem_insert_iff.mp hQ with rfl | hQ
    · exact Set.mem_iUnion.mpr ⟨⟨R,hR⟩,hm _⟩
    obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hQ
    exact Set.mem_iUnion.mpr ⟨q,hc q _ hq _ hR⟩
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.PrimeChart
end SourceQuadECPrimeFamily
section SourceQuadECPrimeCut
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.PrimeChart
open MvPolynomial Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {H K:Type} [Field H] [Field K] {k:Nat} {j:H →+* K}
variable {T:Set (PrimeChart K k)}
def equations (P:T):Ideal (Equation K k):=P.val.val
theorem equations_injective:Function.Injective (equations (T:=T)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
variable [Fintype T]
def children (P:T) (f:Equation K k):Finset T :=
  univ.filter fun Q => equations Q∈(equations P ⊔ Ideal.span {f}).minimalPrimes
theorem child_iff (P Q:T) (f:Equation K k) :
    Q∈children P f↔equations Q∈(equations P ⊔ Ideal.span {f}).minimalPrimes:=by
  simp only [children,mem_filter,mem_univ,true_and]
theorem meet (ht:closed j T) (P:T) (p:Equation H k) (hp:p.totalDegree≤k)
    (hf:MvPolynomial.map j p∉equations P) (x:Tuple K k) :
    (∃ Q∈children P (MvPolynomial.map j p),x∈openPoints (equations Q)) ↔
      x∈openPoints (equations P)∧run j x p=0:=by
  rw [← eval_mapped j x p]
  let f:=MvPolynomial.map j p
  let J:=equations P ⊔ Ideal.span {f}
  have hJ:J≤point x↔equations P≤point x∧run (RingHom.id K) x f=0 :=
    sup_le_iff.trans (and_congr_right' ((Ideal.span_singleton_le_iff_mem _).trans RingHom.mem_ker))
  constructor
  · rintro ⟨Q,hQ,hx⟩
    obtain ⟨hi,he⟩:=(mem_open _ _).mp hx
    obtain ⟨h₁,h₂⟩:=hJ.mp (((child_iff _ _ _).mp hQ).1.2.trans he)
    exact ⟨(mem_open _ _).mpr ⟨hi,h₁⟩,h₂⟩
  rintro ⟨hx,hz⟩
  obtain ⟨hi,he⟩:=(mem_open _ _).mp hx
  have:(point x).IsPrime:=(maximal_point x).isPrime
  obtain ⟨Q,hQ,hQx⟩:=Ideal.exists_minimalPrimes_le (hJ.mpr ⟨he,hz⟩)
  have hm:x∈openPoints Q:=(mem_open _ _).mpr ⟨hi,hQx⟩
  let A:PrimeChart K k:=⟨Q,hQ.1.1,x,hm⟩
  have hA:A∈T:=ht _ P.property A ⟨p,hp,hf,hQ⟩
  exact ⟨⟨A,hA⟩,(child_iff _ _ _).mpr hQ,hm⟩
variable (degree:Ideal (Equation K k)→Nat)
def data (T:Set (PrimeChart K k)):Data T :=
  ⟨fun c => dim c.val,fun c => degree (equations c)⟩
theorem bound (P:T) (f:Equation K k) (hf:f∉equations P) {d:Nat} (hd:f.totalDegree≤d)
    (h : ∀ S:Finset (Ideal (Equation K k)),
      (∀ Q∈S,Q∈(equations P ⊔ Ideal.span {f}).minimalPrimes) →
      ∑ Q∈S,degree Q≤f.totalDegree * degree (equations P)) :
    (data degree T).proper d P (children P f):=by
  refine ⟨fun Q hQ => drop P.val f hf Q.val ((child_iff _ _ _).mp hQ),?_⟩
  have hi:=h ((children P f).image equations) (by
    intro Q hQ
    obtain ⟨R,hr,rfl⟩:=mem_image.mp hQ
    exact (child_iff _ _ _).mp hr)
  rw [sum_image equations_injective.injOn] at hi
  exact hi.trans (Nat.mul_le_mul_right _ hd)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.PrimeChart
end SourceQuadECPrimeCut
section SourceQuadECAffine
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
open MvPolynomial PrimeChart
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
theorem charts_of_prime_degree {H K:Type} [Field H] [Fintype H] [Field K]
    [CharP K 2] [IsAlgClosed K] (j:H →+* K) {k:Nat} (hk:k≤65536)
    (h:PrimeDegree K k):Charts j k:=by
  obtain ⟨degree,h₀,hp,hb⟩:=h
  obtain ⟨T,ht,hr,hc⟩:=finite_family j (PrimeChart.root K hk)
  let:Fintype T:=ht.fintype
  let D:=PrimeChart.data degree T
  let L:Components k j D:={
    U:=fun c => openPoints (equations c)
    root:=⟨PrimeChart.root K hk,hr⟩
    top:=root_iff hk
    affine:=h₀
    positive:=fun c => hp _ c.val.property.1
    simple:=fun c => PrimeChart.simple c.val
    intersect:=by
      intro c p d _ hd hpd hne
      have hf:MvPolynomial.map j p∉equations c:=by
        obtain ⟨x,hx,hz⟩:=hne
        intro he
        exact hz ((eval_mapped j x p).symm.trans (hx.2 _ he))
      refine ⟨children c (MvPolynomial.map j p),?_,meet hc c p (hpd.trans hd) hf⟩
      exact PrimeChart.bound degree c _ hf ((mapped_degree j p).trans_le hpd)
        (hb _ c.val.property.1 _ hf)
  }
  refine ⟨T,inferInstance,D,L,?_⟩
  intro c
  have:(equations c).IsPrime:=c.val.property.1
  have hn:(openPoints (equations c)).Nonempty:=c.val.property.2
  obtain ⟨x,hx⟩:=hn
  exact ⟨⟨x,hx,hx.1⟩,dense_of_prime (equations c) (dimension c.val) c.val.property.2⟩
theorem affine_of_prime_degree {H:Type} [Field H] [CharP H 2] [Fintype H]
    (h : ∀ k:Nat,2≤k→k≤24→PrimeDegree (AlgebraicClosure H) k):Affine H:=by
  intro k h₂ hk
  exact charts_of_prime_degree _ (by omega) (h k h₂ hk)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts
end SourceQuadECAffine
end
