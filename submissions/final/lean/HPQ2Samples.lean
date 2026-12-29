import HPQ2Basics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Polynomial.DegreeLT
attribute [local instance high] Module.Flat.self
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
attribute [local instance high] kfix_normal_of_finite
section
open Finset
namespace UniformProbability
variable {Ω:Type*} [Fintype Ω]
open Classical in
noncomputable def Pr (p:Ω→Prop):ℚ:=((univ.filter p).card:ℚ) / Fintype.card Ω
lemma Pr_nonneg (p:Ω→Prop):0≤Pr p:=by unfold Pr; positivity
lemma Pr_mono {p q:Ω→Prop} (h : ∀ ω,p ω→q ω):Pr p≤Pr q:=by
  classical
  unfold Pr
  gcongr with ω
  exact h ω
lemma Pr_false {p:Ω→Prop} (h : ∀ ω,¬ p ω):Pr p=0:=by
  unfold Pr; simp [h]
lemma mf {α:Type*} {p:α→Prop} {d:DecidablePred p} {s:Finset α} {a:α}
    (h:a ∈ @Finset.filter α p d s):p a:=(@Finset.mem_filter α p d s a).1 h |>.2
end UniformProbability
end
section
open Polynomial Finset
namespace PinProtocolCounts
open UniformProbability (Pr)
set_option linter.unusedSectionVars false
variable {F ι R:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
def Tr (x:ι→F) (S:Finset ι):Prop:=Set.InjOn x S
def dual (x:ι→F) (κ:ℕ) (S:Finset ι):Submodule F (ι→F) where
  carrier:={l | (∀ s,s∉S→l s=0) ∧ ∀ t < κ,∑ s,l s * x s ^ t=0}
  zero_mem':=by simp
  add_mem':=fun ha hb => ⟨fun s h => by simp [ha.1 s h,hb.1 s h],fun t h => by
    simp [add_mul,sum_add_distrib,ha.2 t h,hb.2 t h]⟩
  smul_mem':=fun c a ha => ⟨fun s h => by simp [ha.1 s h],fun t h => by
    simp [mul_assoc,← mul_sum,ha.2 t h]⟩
def I {A:Type} [AddCommGroup A] [Module F A] (x:ι→F) (κ:ℕ) (W:ι→A) (S:Finset ι) :
    Submodule F A:=(dual x κ S).map (Fintype.linearCombination F W)
abbrev PG (F R:Type) [Field F]:=F[X] × (R→F[X])
noncomputable def nrm (κ:ℕ) (π:PG F R):ℕ :=
  max π.1.natDegree (univ.sup fun i => (π.2 i).natDegree - κ)
def Red (π:PG F R):Prop:=π.1.Monic ∧ ∃ a,∃ b:R→F[X],a * π.1 + ∑ i,b i * π.2 i=1
open Classical in
noncomputable def Ag (x:ι→F) (v:ι→R→F) (π:PG F R):Finset ι :=
  univ.filter fun s => ∀ i,π.1.eval (x s) * v s i=(π.2 i).eval (x s)
noncomputable def cross (π π':PG F R):R→F[X]:=fun i => π.2 i * π'.1 - π'.2 i * π.1
def Fam (x:ι→F) (v:ι→R→F) (κ:ℕ) (S0:Finset ι) (s:ι):Set (PG F R) :=
  {π | s∉S0∧Tr x (insert s S0)∧κ + nrm κ π≤S0.card∧insert s S0 ⊆ Ag x v π ∧
    π.1.eval (x s)=1}
noncomputable def pg (x:ι→F) (v:ι→R→F) (S:Finset ι) (l:ι→F):PG F R :=
  (∑ s∈S,C (l s) * ∏ s'∈S.erase s,(X - C (x s')),
   fun i => ∑ s∈S,C (l s * v s i) * ∏ s'∈S.erase s,(X - C (x s')))
def Ker {A:Type} [AddCommGroup A] [Module F A] (x:ι→F) (v:ι→R→F) (κ:ℕ) (W:ι→A)
    (E:Finset ι) (π:PG F R):Prop :=
  (∃ l∈dual x κ E,l≠0 ∧ ∑ s,l s • W s=0) ∧
  ∀ l∈dual x κ E,∑ s,l s • W s=0→cross π (pg x v E l)=0
section
variable {B:Type} [CommRing B] [Algebra F B]
def Fit (θ:B) (ψ:R→B) (y:B) (π:PG F R):Prop :=
  ∑ i,ψ i * aeval θ (π.2 i)=y * aeval θ π.1
def Gen (F:Type) [Field F] [Algebra F B] (θ:B) (D:ℕ):Prop :=
  ∀ h:F[X],h≠0→h.natDegree < D→IsUnit (aeval θ h)
noncomputable def quo (θ:B) (ψ:R→B) (y:B) (a:F) (w:R→F):B :=
  (∑ i,w i • ψ i - y) * Ring.inverse (algebraMap F B a - θ)
variable {K0:Type} [Field K0] [Algebra F K0]
noncomputable def Wd (x:ι→F) (v:ι→R→F) (ξ:K0) (φ:R→K0) (y0:K0)
    (θ:B) (ψ:R→B) (y:B) (s:ι):K0 × B :=
  (quo ξ φ y0 (x s) (v s),quo θ ψ y (x s) (v s))
end
noncomputable instance finLin {A G:Type} [AddCommGroup A] [Module F A] [Finite A]
    [AddCommGroup G] [Module F G] [Finite G]:Fintype (A →ₗ[F] G) :=
  @Fintype.ofFinite _ (Finite.of_injective _ DFunLike.coe_injective)
def Chk {A G:Type} [AddCommGroup A] [Module F A] [AddCommGroup G] [Module F G] {κ:ℕ}
    (x:ι→F) (W:ι→A) (γ:A →ₗ[F] G) (z:Fin κ→G) (s:ι):Prop :=
  ∑ t:Fin κ,x s ^ (t:ℕ) • z t=γ (W s)
def PinOK (G:Type) [AddCommGroup G] [Module F G] [Finite G] {K0 Ω:Type} [Field K0] [Algebra F K0]
    [Finite K0] [Fintype Ω] (ξ:Ω→K0) (φ:Ω→R→K0) (x:ι→F) (v:ι→R→F)
    (κ a D' σ0:ℕ) (εp εg:ℚ):Prop :=
  ∃ bad:Ω→Prop,Pr bad≤εp ∧ ∀ ω,¬ bad ω → ∀ y0:K0,∃ π:PG F R,Red π∧nrm κ π≤σ0 ∧
    ∀ (B:Type) [CommRing B] [Algebra F B] [Finite B] (θ:B) (ψ:R→B) (y:B),Gen F θ D' →
      Pr (fun γ:(K0 × B) →ₗ[F] G => ∃ (z:Fin κ→G) (E:Finset ι),Tr x E∧E.card=a ∧
        (∀ s∈E,Chk x (Wd x v (ξ ω) (φ ω) y0 θ ψ y) γ z s) ∧
        ¬ (Fit θ ψ y π∧Fit (ξ ω) (φ ω) y0 π ∧
            Ker x v κ (Wd x v (ξ ω) (φ ω) y0 θ ψ y) E π))≤εg
end PinProtocolCounts
end
section
open Polynomial Finset Module
namespace PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
set_option linter.unusedSectionVars false
section Prob
variable {Ω β:Type*} [Fintype Ω]
open Classical in
lemma markov (J:Finset β) (w:β→ℚ) (hw : ∀ j∈J,0≤w j) (ev:β→Ω→Prop) {c:ℚ}
    (hc:0 < c) (p:Ω→Prop) (hp : ∀ ω,p ω→c ≤ ∑ j∈J,if ev j ω then w j else 0) :
    Pr p≤(∑ j∈J,w j * Pr (ev j)) / c:=by
  rw [le_div_iff₀ hc]
  unfold Pr
  simp only [← mul_div_assoc,← sum_div]
  rw [div_mul_eq_mul_div]
  gcongr
  calc ((univ.filter p).card:ℚ) * c = ∑ ω∈univ.filter p,c:=by simp
    _ ≤ ∑ ω∈univ.filter p,∑ j∈J,if ev j ω then w j else 0 :=
      sum_le_sum fun ω h => hp ω (mem_filter.1 h).2
    _ ≤ ∑ ω,∑ j∈J,if ev j ω then w j else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => sum_nonneg fun j hj => by
        split_ifs; exacts [hw j hj,le_rfl]
    _=_:=by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter]; simp [mul_comm]
lemma union (J:Finset β) (ev:β→Ω→Prop) (b:β→ℚ) (hb : ∀ j∈J,Pr (ev j)≤b j)
    (p:Ω→Prop) (hp : ∀ ω,p ω → ∃ j∈J,ev j ω):Pr p ≤ ∑ j∈J,b j:=by
  classical
  refine (markov J (fun _ => 1) (by simp) ev one_pos p fun ω h => ?_).trans ?_
  · obtain ⟨j,hj,e⟩:=hp ω h
    refine le_trans ?_ (single_le_sum (fun i _ => ?_) hj)
    · simp [e]
    · split_ifs <;> norm_num
  · simpa using sum_le_sum hb
lemma Pr_or {p p':Ω→Prop} {a b:ℚ} (h:Pr p≤a) (h':Pr p'≤b) :
    Pr (fun ω => p ω∨p' ω)≤a + b:=by
  have:=union (univ:Finset Bool) (fun j => cond j p p') (fun j => cond j a b)
    (by rintro (_ | _) <;> simpa) (fun ω => p ω∨p' ω) (by
      rintro ω (h | h)
      exacts [⟨true,by simp,h⟩,⟨false,by simp,h⟩])
  simpa using this
lemma pair_union (H:Finset β) (ev:β→β→Ω→Prop) (hs : ∀ a b ω,ev a b ω→ev b a ω) {c:ℚ}
    (hc:0≤c) (hb : ∀ a∈H,∀ b∈H,a≠b→Pr (ev a b)≤c) :
    Pr (fun ω => ∃ a∈H,∃ b∈H,a≠b∧ev a b ω)≤(H.card:ℚ) ^ 2 / 2 * c:=by
  classical
  refine (markov (H ×ˢ H) (fun _ => 1) (by simp) (fun j ω => j.1≠j.2∧ev j.1 j.2 ω) two_pos _
    ?_).trans ?_
  · rintro ω ⟨a,ha,b,hb,hab,e⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:={(a,b),(b,a)}) ?_ fun i _ _ => ?_)
    · rw [sum_pair (by simp [hab]),ite_eq_left ⟨hab,e⟩,ite_eq_left ⟨hab.symm,hs _ _ _ e⟩]; norm_num
    · intro j; simp only [mem_insert,mem_singleton]; rintro (rfl | rfl) <;> simp [ha,hb]
    · split_ifs <;> norm_num
  · rw [div_mul_eq_mul_div]
    gcongr
    refine (sum_le_card_nsmul _ _ c fun j hj => ?_).trans (by simp [sq])
    rw [one_mul]
    by_cases h:j.1=j.2
    · rw [Pr_false fun ω e => e.1 h]; exact hc
    · exact (Pr_mono fun ω e => e.2).trans (hb _ (mem_product.1 hj).1 _ (mem_product.1 hj).2 h)
end Prob
variable {F ι R:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
section Elim
variable {A G:Type} [AddCommGroup A] [Module F A] [Finite A] [AddCommGroup G] [Module F G]
  [Fintype G]
lemma Pr_kill (V:Submodule F A) {ρ:ℕ} (h:ρ≤finrank F V) :
    Pr (fun γ:A →ₗ[F] G => ∀ a∈V,γ a=0)≤1 / (Fintype.card G:ℚ) ^ ρ:=by
  classical
  have:Module.Finite F V:=Module.Finite.of_finite
  let r:(A →ₗ[F] G) →+ (V →ₗ[F] G):=(LinearMap.lcomp F G V.subtype).toAddMonoidHom
  have hr:Function.Surjective r:=fun f => LinearMap.exists_extend f
  have c1:Nat.card (V →ₗ[F] G)=Fintype.card G ^ finrank F V:=by
    rw [← Nat.card_congr ((finBasis F V).constr F (M':=G)).toEquiv]; simp
  have c2:=AddSubgroup.card_mul_index r.ker
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.2 hr,AddSubgroup.card_top,c1] at c2
  have c3:Nat.card r.ker=(univ.filter fun γ:A →ₗ[F] G => ∀ a∈V,γ a=0).card:=by
    rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_)
    simp [r,LinearMap.ext_iff]
  have hG:0 < Fintype.card G:=Fintype.card_pos
  unfold Pr
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity),one_mul]
  norm_cast
  rw [← Nat.card_eq_fintype_card (α:=A →ₗ[F] G),← c2,c3]
  exact Nat.mul_le_mul (by convert le_rfl) (Nat.pow_le_pow_right hG h)
lemma I_mono' (x:ι→F) (κ:ℕ) (W:ι→A) {S E:Finset ι} (h:S ⊆ E) :
    I x κ W S≤I x κ W E :=
  Submodule.map_mono fun _ hl => ⟨fun s hs => hl.1 s fun e => hs (h e),hl.2⟩
lemma chk_kill {κ:ℕ} {x:ι→F} {W:ι→A} {γ:A →ₗ[F] G} {z:Fin κ→G} {E:Finset ι}
    (h : ∀ s∈E,Chk x W γ z s) : ∀ a∈I x κ W E,γ a=0:=by
  rintro _ ⟨l,hl,rfl⟩
  rw [Fintype.linearCombination_apply,map_sum]
  have : ∀ s,γ (l s • W s) = ∑ t:Fin κ,(l s * x s ^ (t:ℕ)) • z t:=fun s => by
    by_cases hs:s∈E
    · rw [map_smul,← h s hs,smul_sum]; simp [smul_smul]
    · simp [hl.1 s hs]
  simp only [this]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => by rw [← sum_smul,hl.2 t t.2,zero_smul]
end Elim
lemma nrm_le' {κ N:ℕ} {π:PG F R} :
    nrm κ π≤N↔π.1.natDegree≤N ∧ ∀ i,(π.2 i).natDegree≤κ + N:=by
  simp only [nrm,max_le_iff,Finset.sup_le_iff,mem_univ,true_imp_iff]
  exact and_congr_right fun _ => forall_congr' fun i => by omega
lemma cross_deg {κ N:ℕ} {π π':PG F R} (h:nrm κ π≤N) (h':nrm κ π'≤N) (i:R) :
    (cross π π' i).natDegree≤κ + 2 * N:=by
  obtain ⟨a,b⟩:=nrm_le'.1 h
  obtain ⟨c,d⟩:=nrm_le'.1 h'
  have:=b i; have:=d i
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_mul_le.trans (by omega)
lemma cross_swap (π π':PG F R) (i:R):cross π' π i = - cross π π' i:=by simp [cross]
lemma red_dvd {π π':PG F R} (h:Red π) (e:cross π π'=0):π.1∣π'.1:=by
  obtain ⟨-,a,b,h⟩:=h
  have e' : ∀ i,π.2 i * π'.1=π'.2 i * π.1:=fun i => sub_eq_zero.1 (congrFun e i)
  have:π'.1=(a * π.1 + ∑ i,b i * π.2 i) * π'.1:=by rw [h,one_mul]
  rw [this,add_mul,sum_mul]
  refine dvd_add ⟨a * π'.1,by ring⟩ (dvd_sum fun i _ => ⟨b i * π'.2 i,?_⟩)
  rw [mul_assoc,e']; ring
lemma red_eq {π π':PG F R} (h:Red π) (h':Red π') (e:cross π π'=0):π=π':=by
  have e1:π.1=π'.1:=eq_of_monic_of_associated h.1 h'.1 (associated_of_dvd_dvd (red_dvd h e)
    (red_dvd h' (funext fun i => by rw [cross_swap,e]; simp)))
  refine Prod.ext e1 (funext fun i => ?_)
  have:=sub_eq_zero.1 (congrFun e i)
  rw [e1] at this
  exact mul_right_cancel₀ h'.1.ne_zero this
lemma fit_col {B:Type} [CommRing B] [Algebra F B] {θ y:B} {ψ:R→B} {π π':PG F R}
    (h:Fit θ ψ y π) (h':Fit θ ψ y π') : ∑ i,ψ i * aeval θ (cross π π' i)=0:=by
  unfold Fit at h h'
  simp only [cross,map_sub,map_mul,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,h,h']
  ring
lemma mem_Ag' {x:ι→F} {v:ι→R→F} {π:PG F R} {s:ι} :
    s∈Ag x v π ↔ ∀ i,π.1.eval (x s) * v s i=(π.2 i).eval (x s):=by simp [Ag]
lemma g_det {x:ι→F} {v:ι→R→F} {κ N:ℕ} {π π':PG F R} {S:Finset ι} (hS:Tr x S)
    (hc:κ + N < S.card) (h:nrm κ π≤N) (h':nrm κ π'≤N) (a:S ⊆ Ag x v π)
    (a':S ⊆ Ag x v π') (e:π.1=π'.1):π=π':=by
  classical
  refine Prod.ext e (funext fun i => sub_eq_zero.1 ?_)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image x) (fun y hy => ?_) ?_
  · obtain ⟨s,hs,rfl⟩:=mem_image.1 hy
    rw [eval_sub,← mem_Ag'.1 (a hs),← mem_Ag'.1 (a' hs),e,sub_self]
  · rw [card_image_of_injOn hS]
    exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans
      (max_le ((nrm_le'.1 h).2 i) ((nrm_le'.1 h').2 i))) hc
variable [Fintype F]
lemma poly_card {β:Type*} (P:Finset β) (f:β→F[X]) (hf:Set.InjOn f P) (m:ℕ)
    (h : ∀ p∈P,(f p).degree < m):P.card≤Fintype.card F ^ m:=by
  classical
  refine (card_le_card_of_injOn (t:=(univ:Finset (Fin m→F))) (fun p i => (f p).coeff i)
    (by simp) fun p hp p' hp' e => hf hp hp' ?_).trans (by simp)
  ext n
  by_cases hn:n < m
  · exact congrFun e ⟨n,hn⟩
  · have:(m:WithBot ℕ)≤n:=by exact_mod_cast not_lt.1 hn
    rw [coeff_eq_zero_of_degree_lt ((h p hp).trans_le this),
      coeff_eq_zero_of_degree_lt ((h p' hp').trans_le this)]
lemma fin_deg (N:ℕ):{p:F[X] | p.natDegree≤N}.Finite:=by
  refine Set.Finite.of_injOn (f:=fun p (i:Fin (N+1)) => p.coeff i) (Set.mapsTo_univ _ _)
    (fun p hp p' hp' e => ?_) Set.finite_univ
  ext n
  by_cases hn:n < N + 1
  · exact congrFun e ⟨n,hn⟩
  · have h1:p.natDegree≤N:=hp
    have h2:p'.natDegree≤N:=hp'
    rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
lemma fin_nrm (κ N:ℕ):{π:PG F R | nrm κ π≤N}.Finite :=
  ((fin_deg N).prod (Set.Finite.pi' fun _:R => fin_deg (F:=F) (κ + N))).subset
    fun _ h => nrm_le'.1 h
lemma fam_fin (x:ι→F) (v:ι→R→F) (κ:ℕ) (S0:Finset ι) (s:ι) :
    (Fam x v κ S0 s).Finite:=(fin_nrm κ S0.card).subset fun π h => by
  have:=h.2.2.1
  show nrm κ π≤_
  omega
lemma fam_card (x:ι→F) (v:ι→R→F) {κ ρ:ℕ} {S0:Finset ι} (hS:S0.card=κ + ρ) (s:ι) :
    (fam_fin x v κ S0 s).toFinset.card≤Fintype.card F ^ ρ:=by
  refine poly_card _ (fun π => π.1 /ₘ (X - C (x s))) (fun π h π' h' e => ?_) ρ fun π h => ?_
  · simp only [Set.Finite.coe_toFinset] at h h'
    obtain ⟨a1,a2,a3,a4,a5⟩:=h
    obtain ⟨-,-,b3,b4,b5⟩:=h'
    refine g_det (κ:=κ) (N:=ρ) a2 (by rw [card_insert_of_notMem a1]; omega) (by omega) (by omega)
      a4 b4 ?_
    have e':π.1 /ₘ (X - C (x s))=π'.1 /ₘ (X - C (x s)):=e
    rw [← modByMonic_add_div π.1 (X - C (x s)),← modByMonic_add_div π'.1 (X - C (x s)),
      modByMonic_X_sub_C_eq_C_eval,modByMonic_X_sub_C_eq_C_eval,a5,b5,e']
  · simp only [Set.Finite.mem_toFinset] at h
    obtain ⟨-,-,a3,-,a5⟩:=h
    have h0:π.1≠0:=by intro h; simp [h] at a5
    refine (degree_divByMonic_lt _ _ h0 (by simp)).trans_le ?_
    exact degree_le_of_natDegree_le (nrm_le'.1 (show nrm κ π≤ρ by omega)).1
lemma monic_card (P:Finset F[X]) (σ:ℕ) (h : ∀ p∈P,p.Monic∧p.natDegree≤σ) :
    P.card ≤ ∑ d∈range (σ + 1),Fintype.card F ^ d:=by
  rw [card_eq_sum_card_fiberwise (f:=natDegree) (t:=range (σ + 1))
    (fun p hp => by simpa [Nat.lt_succ_iff] using (h p hp).2)]
  refine sum_le_sum fun d _ => poly_card _ (fun p => p - X ^ d) (fun _ _ _ _ e => by simpa using e) d
    fun p hp => ?_
  obtain ⟨h1,rfl⟩:=mem_filter.1 hp
  have m:=(h p h1).1
  rw [← degree_eq_natDegree m.ne_zero]
  exact degree_sub_lt_left (by simp [degree_eq_natDegree m.ne_zero]) m.ne_zero (by simp [m.leadingCoeff])
open Classical in
noncomputable def uu (x:ι→F) (v:ι→R→F) (a:ℕ) (π:PG F R):ℕ :=
  a - ((Ag x v π).image x).card
def Nc (q n κ a σ u:ℕ):ℚ :=
  ((∑ d∈range (σ + 1),q ^ d:ℕ):ℚ) * n.choose (κ + 1 + σ) / (a - u).choose (κ + 1 + σ)
lemma class_card (x:ι→F) (v:ι→R→F) {κ a σ u:ℕ} (ha:κ + 1 + σ + u≤a)
    (P:Finset (PG F R)) (h : ∀ π∈P,π.1.Monic∧nrm κ π≤σ∧uu x v a π≤u) :
    (P.card:ℚ)≤Nc (Fintype.card F) (Fintype.card ι) κ a σ u:=by
  classical
  have H : ∀ π:PG F R,∃ T ⊆ Ag x v π,Tr x T∧T.card=((Ag x v π).image x).card:=fun π => by
    obtain ⟨T,h1,h2,h3⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=x) (Ag x v π:Set ι)
      ((Ag x v π).image x) (by simpa using Set.surjOn_image _ _)
    exact ⟨T,by exact_mod_cast h1,h2,by rw [← h3,card_image_of_injOn h2]⟩
  choose T t1 t2 t3 using H
  have k:=card_le_card_of_injOn (s:=P.sigma fun π => powersetCard (κ + 1 + σ) (T π))
    (t:=(P.image Prod.fst) ×ˢ powersetCard (κ + 1 + σ) (univ:Finset ι)) (fun j => (j.1.1,j.2))
    (fun j hj => by
      obtain ⟨a,b⟩:=mem_sigma.1 hj
      exact mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ a,
        mem_powersetCard.2 ⟨subset_univ _,(mem_powersetCard.1 b).2⟩⟩))
    (by
      rintro ⟨π,S⟩ hj ⟨π',S'⟩ hj' e
      obtain ⟨a,b⟩:=mem_sigma.1 hj
      obtain ⟨a',b'⟩:=mem_sigma.1 hj'
      obtain ⟨e1,e2⟩:=Prod.mk.inj e
      dsimp only at *
      subst e2
      rw [mem_powersetCard] at b b'
      obtain rfl:=g_det (κ:=κ) (N:=σ) (Set.InjOn.mono (coe_subset.2 b.1) (t2 π)) (by omega)
        (h π a).2.1 (h π' a').2.1 (b.1.trans (t1 _)) (b'.1.trans (t1 _)) e1
      rfl)
  rw [card_sigma,card_product,card_powersetCard,card_univ] at k
  have m:=monic_card (P.image Prod.fst) σ fun p hp => by
    obtain ⟨π,a,rfl⟩:=mem_image.1 hp
    exact ⟨(h π a).1,(nrm_le'.1 (h π a).2.1).1⟩
  have l:=card_nsmul_le_sum P (fun π => (powersetCard (κ + 1 + σ) (T π)).card)
    ((a - u).choose (κ + 1 + σ)) fun π hπ => by
      rw [card_powersetCard,t3]
      refine Nat.choose_le_choose _ ?_
      have:=(h π hπ).2.2
      unfold uu at this
      omega
  unfold Nc
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  exact_mod_cast (l.trans k).trans (Nat.mul_le_mul_right _ m)
lemma red_det {x:ι→F} {v:ι→R→F} {κ N:ℕ} {π π':PG F R} {S:Finset ι} (hS:Tr x S)
    (hc:κ + 2 * N < S.card) (h:nrm κ π≤N) (h':nrm κ π'≤N) (a:S ⊆ Ag x v π)
    (a':S ⊆ Ag x v π') (r:Red π) (r':Red π'):π=π':=by
  classical
  refine red_eq r r' (funext fun i => ?_)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image x) (fun y hy => ?_) ?_
  · obtain ⟨s,hs,rfl⟩:=mem_image.1 hy
    simp only [cross,eval_sub,eval_mul,← mem_Ag'.1 (a hs) i,← mem_Ag'.1 (a' hs) i]; ring
  · rw [card_image_of_injOn hS]
    exact (cross_deg h h' i).trans_lt hc
lemma class_card_bound (x:ι→F) (v:ι→R→F) {κ a σ u:ℕ} (ha:κ + 1 + 2 * σ + u≤a)
    (P:Finset (PG F R)) (h : ∀ π∈P,Red π∧nrm κ π≤σ∧uu x v a π≤u) :
    (P.card:ℚ)≤((Fintype.card ι).choose (κ + 1 + 2 * σ):ℚ) / (a - u).choose (κ + 1 + 2 * σ):=by
  classical
  have H : ∀ π:PG F R,∃ T ⊆ Ag x v π,Tr x T∧T.card=((Ag x v π).image x).card:=fun π => by
    obtain ⟨T,h1,h2,h3⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=x) (Ag x v π:Set ι)
      ((Ag x v π).image x) (by simpa using Set.surjOn_image _ _)
    exact ⟨T,by exact_mod_cast h1,h2,by rw [← h3,card_image_of_injOn h2]⟩
  choose T t1 t2 t3 using H
  have k:=card_le_card_of_injOn (s:=P.sigma fun π => powersetCard (κ + 1 + 2 * σ) (T π))
    (t:=powersetCard (κ + 1 + 2 * σ) (univ:Finset ι)) (fun j => j.2)
    (fun j hj => by
      obtain ⟨a,b⟩:=mem_sigma.1 hj
      exact mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _,(mem_powersetCard.1 b).2⟩))
    (by
      rintro ⟨π,S⟩ hj ⟨π',S'⟩ hj' e
      obtain ⟨a,b⟩:=mem_sigma.1 hj
      obtain ⟨a',b'⟩:=mem_sigma.1 hj'
      dsimp only at *
      subst e
      rw [mem_powersetCard] at b b'
      obtain rfl:=red_det (κ:=κ) (N:=σ) (Set.InjOn.mono (coe_subset.2 b.1) (t2 π)) (by omega)
        (h π a).2.1 (h π' a').2.1 (b.1.trans (t1 _)) (b'.1.trans (t1 _)) (h π a).1 (h π' a').1
      rfl)
  rw [card_sigma,card_powersetCard,card_univ] at k
  have l:=card_nsmul_le_sum P (fun π => (powersetCard (κ + 1 + 2 * σ) (T π)).card)
    ((a - u).choose (κ + 1 + 2 * σ)) fun π hπ => by
      rw [card_powersetCard,t3]
      refine Nat.choose_le_choose _ ?_
      have:=(h π hπ).2.2
      unfold uu at this
      omega
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  exact_mod_cast l.trans k
def Nm (q n κ a σ u:ℕ):ℚ :=
  if κ + 1 + 2 * σ + u≤a then
    min (Nc q n κ a σ u) ((n.choose (κ + 1 + 2 * σ):ℚ) / (a - u).choose (κ + 1 + 2 * σ))
  else Nc q n κ a σ u
lemma Nm_le (q n κ a σ u:ℕ):Nm q n κ a σ u≤Nc q n κ a σ u:=by
  unfold Nm; split_ifs; exacts [min_le_left _ _,le_rfl]
lemma class_cardm (x:ι→F) (v:ι→R→F) {κ a σ u:ℕ} (ha:κ + 1 + σ + u≤a)
    (P:Finset (PG F R)) (h : ∀ π∈P,Red π∧nrm κ π≤σ∧uu x v a π≤u) :
    (P.card:ℚ)≤Nm (Fintype.card F) (Fintype.card ι) κ a σ u:=by
  have:=class_card x v ha P fun π e => ⟨(h π e).1.1,(h π e).2⟩
  unfold Nm; split_ifs with c; exacts [le_min this (class_card_bound x v c P h),this]
end PinProtocolCounts
end
section
open Polynomial Finset Module
namespace PinProtocolCounts
set_option linter.unusedSectionVars false
variable {F ι R:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
noncomputable def Z (x:ι→F) (S:Finset ι):F[X] := ∏ s∈S,(X - C (x s))
noncomputable def P (x:ι→F) (S:Finset ι):(ι→F) →ₗ[F] F[X] where
  toFun l := ∑ s∈S,C (l s) * Z x (S.erase s)
  map_add' a b:=by simp [add_mul,sum_add_distrib]
  map_smul' c a:=by simp [smul_eq_C_mul,mul_sum,mul_assoc]
variable {x:ι→F} {κ:ℕ} {S E:Finset ι}
lemma Tr.mono (h:Tr x E) (hs:S ⊆ E):Tr x S:=Set.InjOn.mono (coe_subset.2 hs) h
lemma Z_monic:(Z x S).Monic:=monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
lemma Z_deg:(Z x S).natDegree=S.card:=by
  unfold Z; rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
lemma Z_erase {s} (h:s∈S):Z x S=(X - C (x s)) * Z x (S.erase s) :=
  (mul_prod_erase _ (fun s => X - C (x s)) h).symm
lemma Z_root {s} (h:s∈S):(Z x S).eval (x s)=0:=by simp [Z_erase h]
lemma Z_ne (hS:Tr x S) {s} (h:s∈S):(Z x (S.erase s)).eval (x s)≠0:=by
  unfold Z; rw [eval_prod]
  refine prod_ne_zero_iff.2 fun a ha => ?_
  simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
  exact fun e => (mem_erase.1 ha).1 (hS h (mem_erase.1 ha).2 e).symm
lemma Z_dvd (hS:Tr x S) {b:F[X]} (h : ∀ s∈S,b.eval (x s)=0):Z x S∣b :=
  Finset.prod_dvd_of_coprime (fun _ ha _ hb e => isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero_of_ne fun h => e (hS ha hb h)).isUnit) fun s hs => dvd_iff_isRoot.2 (h s hs)
lemma P_eval {s} (h:s∈S) (l:ι→F) :
    (P x S l).eval (x s)=l s * (Z x (S.erase s)).eval (x s):=by
  show eval _ (∑ s∈S,_)=_
  rw [eval_finsetSum,sum_eq_single s]
  · simp
  · intro b _ e
    rw [eval_mul,Z_root (mem_erase.2 ⟨e.symm,h⟩),mul_zero]
  · exact fun h' => absurd h h'
lemma P_coeff {l} (hl:l∈dual x κ S) {n} (hn:S.card≤n + κ):(P x S l).coeff n=0:=by
  show ((∑ s∈S,_:F[X])).coeff _=_
  have e : ∀ s∈S,(C (l s) * Z x (S.erase s)).coeff n =
      ∑ i∈Icc (n+1) S.card,l s * x s ^ (i - (n+1)) * (Z x S).coeff i:=fun s hs => by
    have:Z x (S.erase s)=Z x S /ₘ (X - C (x s)):=by
      rw [Z_erase hs,mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    rw [coeff_C_mul,this,coeff_divByMonic_X_sub_C,Z_deg,mul_sum]
    simp only [mul_assoc]
  rw [finsetSum_coeff,sum_congr rfl e,sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have h:=hl.2 (i - (n+1)) (by have:=mem_Icc.1 hi; omega)
  rw [← sum_subset (subset_univ S) fun s _ hs => by simp [hl.1 s hs]] at h
  rw [← sum_mul,h,zero_mul]
lemma P_deg {l} (hl:l∈dual x κ S) {m} (hm:S.card≤κ + m + 1):(P x S l).natDegree≤m :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ h => P_coeff hl (by omega)
lemma P_sub (h:S ⊆ E) {l:ι→F} (hl : ∀ s,s∉S→l s=0) :
    P x E l=Z x (E \ S) * P x S l:=by
  show (∑ s∈E,_)=_ * (∑ s∈S,_)
  rw [← sum_subset h fun s _ hs => by simp [hl s hs],mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have:Z x (E.erase s)=Z x (E \ S) * Z x (S.erase s):=by
    unfold Z
    rw [← prod_sdiff (erase_subset_erase s h)]
    congr 2
    ext a; simp only [mem_sdiff,mem_erase]
    constructor
    · tauto
    · exact fun h => ⟨⟨fun e => h.2 (e ▸ hs),h.1⟩,fun h' => h.2 h'.2⟩
  rw [this]; ring
lemma dual_rank (hS:Tr x S) {m} (hm:S.card≤κ + m):finrank F (dual x κ S)≤m:=by
  let f:dual x κ S →ₗ[F] (Fin m→F) :=
    LinearMap.pi fun i => lcoeff F i ∘ₗ P x S ∘ₗ (dual x κ S).subtype
  have:Function.Injective f:=by
    rw [injective_iff_map_eq_zero]
    intro l h
    have h0:P x S l=0:=by
      ext n
      by_cases hn:n < m
      · exact congrFun h ⟨n,hn⟩
      · exact P_coeff l.2 (by omega)
    ext s
    by_cases hs:s∈S
    · have:=P_eval (x:=x) hs l
      rw [h0,eval_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Z_ne hS hs)
    · exact l.2.1 s hs
  simpa using LinearMap.finrank_le_finrank_of_injective this
lemma interp (hS:Tr x S) (a:F) : ∃ c:ι→F,(∀ s,s∉S→c s=0) ∧
    ∀ t < S.card,∑ s,c s * x s ^ t=a ^ t:=by
  refine ⟨fun s => if s∈S then (Lagrange.basis S x s).eval a else 0,fun s h => by simp [h],
    fun t ht => ?_⟩
  have:=congrArg (eval a) (Lagrange.eq_interpolate (f:=X ^ t) hS
    (by rw [degree_X_pow]; exact_mod_cast ht))
  simp only [Lagrange.interpolate_apply,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C] at this
  simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,this]
  simp only [mul_comm]
lemma interp_poly {A:Type} [CommRing A] [Algebra F A] {c:ι→F} {a:F} {N:ℕ}
    (h : ∀ t < N,∑ s,c s * x s ^ t=a ^ t) (f:A[X]) (hf : ∀ n,N≤n→f.coeff n=0) :
    ∑ s,c s • f.eval (algebraMap F A (x s))=f.eval (algebraMap F A a):=by
  simp only [eval_eq_sum,Polynomial.sum,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn':n < N:=by by_contra h'; exact mem_support_iff.1 hn (hf n (by omega))
  rw [← map_pow,← h n hn',map_sum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def,map_mul,map_pow]; ring
lemma dual_mono (h:S ⊆ E):dual x κ S≤dual x κ E :=
  fun _ hl => ⟨fun s hs => hl.1 s fun h' => hs (h h'),hl.2⟩
lemma ex_dual (hS:Tr x S) (hκ:κ≤S.card) {y} (hy:y∉S) :
    ∃ μ∈dual x κ (insert y S),μ y=1:=by
  obtain ⟨c,h1,h2⟩:=interp hS (x y)
  refine ⟨Pi.single y 1 - c,⟨fun s hs => ?_,fun t ht => ?_⟩,by simp [h1 y hy]⟩
  · simp only [mem_insert,not_or] at hs
    simp [h1 s hs.2,hs.1]
  · simp [sub_mul,h2 t (by omega),Pi.single_apply]
lemma decomp (μ:ι→ι→F) (hμ : ∀ y∈E \ S,μ y∈dual x κ (insert y S)∧μ y y=1) {l}
    (hl:l∈dual x κ E):l - ∑ y∈E \ S,l y • μ y∈dual x κ S:=by
  have h:l - ∑ y∈E \ S,l y • μ y∈dual x κ univ :=
    sub_mem (dual_mono (subset_univ _) hl) (Submodule.sum_mem _ fun y hy =>
      Submodule.smul_mem _ _ (dual_mono (subset_univ _) (hμ y hy).1))
  refine ⟨fun s hs => ?_,h.2⟩
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single s]
  · by_cases h:s∈E
    · simp [(hμ s (mem_sdiff.2 ⟨h,hs⟩)).2]
    · simp [hl.1 s h]
  · intro b hb e
    rw [(hμ b hb).1.1 s (by simp [hs,e.symm]),mul_zero]
  · intro h
    rw [hl.1 s fun h' => h (mem_sdiff.2 ⟨h',hs⟩),zero_mul]
section
variable {A:Type} [AddCommGroup A] [Module F A] {W:ι→A}
local notation "L" => Fintype.linearCombination F W
lemma I_mono (h:S ⊆ E):I x κ W S≤I x κ W E:=Submodule.map_mono (dual_mono h)
lemma extend (h : ∀ y∈E \ S,∃ μ∈dual x κ (insert y S),μ y=1∧L μ∈I x κ W S) :
    I x κ W E≤I x κ W S:=by
  choose! μ h1 h2 h3 using h
  rintro _ ⟨l,hl,rfl⟩
  have:=decomp μ (fun y hy => ⟨h1 y hy,h2 y hy⟩) hl
  rw [← sub_add_cancel l (∑ y∈E \ S,l y • μ y),map_add,map_sum]
  refine add_mem ⟨_,this,rfl⟩ (Submodule.sum_mem _ fun y hy => ?_)
  rw [map_smul]; exact Submodule.smul_mem _ _ (h3 y hy)
lemma I_rank (hS:Tr x S) {m} (hm:S.card≤κ + m):finrank F (I x κ W S)≤m :=
  (Submodule.finrank_map_le _ _).trans (dual_rank hS hm)
lemma greedy [FiniteDimensional F A] (hE:Tr x E) (hS:S ⊆ E) (hc:S.card=κ) :
    ∀ m≤finrank F (I x κ W E),∃ T ⊆ E,S ⊆ T∧T.card=κ + m∧m≤finrank F (I x κ W T)
  | 0,_ => ⟨S,hS,Subset.rfl,hc,Nat.zero_le _⟩
  | m+1,hm => by
    obtain ⟨T,h1,h2,h3,h4⟩:=greedy hE hS hc m (by omega)
    by_contra hno
    have:I x κ W E≤I x κ W T:=extend fun y hy => by
      obtain ⟨hy1,hy2⟩:=mem_sdiff.1 hy
      obtain ⟨μ,a,b⟩:=ex_dual (κ:=κ) (hE.mono h1) (by omega) hy2
      refine ⟨μ,a,b,?_⟩
      have e:I x κ W T=I x κ W (insert y T) :=
        Submodule.eq_of_le_of_finrank_le (I_mono (subset_insert _ _)) (by
          by_contra h
          exact hno ⟨insert y T,insert_subset hy1 h1,h2.trans (subset_insert _ _),
            by rw [card_insert_of_notMem hy2]; omega,by omega⟩)
      rw [e]; exact ⟨μ,a,rfl⟩
    have a:=Submodule.finrank_mono this
    have b:=I_rank (W:=W) (hE.mono h1) h3.le
    omega
lemma ker_zero (hS:Tr x S) {m} (hm:S.card≤κ + m) (h:m≤finrank F (I x κ W S)) {l}
    (hl:l∈dual x κ S) (h0:L l=0):l=0:=by
  have h1:=LinearMap.finrank_range_add_finrank_ker (L ∘ₗ (dual x κ S).subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype] at h1
  have h2:=dual_rank hS hm
  have h3:LinearMap.ker (L ∘ₗ (dual x κ S).subtype) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by unfold I at h; omega)
  have:(⟨l,hl⟩:dual x κ S)∈LinearMap.ker (L ∘ₗ (dual x κ S).subtype):=h0
  rw [h3,Submodule.mem_bot] at this
  exact congrArg Subtype.val this
end
variable {v:ι→R→F}
lemma pg_eq (l:ι→F):pg x v S l=(P x S l,fun i => P x S fun s => l s * v s i):=rfl
lemma mem_Ag {π:PG F R} {s} :
    s∈Ag x v π ↔ ∀ i,π.1.eval (x s) * v s i=(π.2 i).eval (x s):=by simp [Ag]
lemma nrm_le {π:PG F R} {m} :
    nrm κ π≤m↔π.1.natDegree≤m ∧ ∀ i,(π.2 i).natDegree≤κ + m:=by
  simp [nrm,add_comm]
lemma Red.ne {π:PG F R} (h:Red π) {s} (hs:s∈Ag x v π):π.1.eval (x s)≠0:=by
  obtain ⟨-,a,b,e⟩:=h
  intro h0
  have:=congrArg (eval (x s)) e
  simp [eval_finsetSum,← mem_Ag.1 hs,h0] at this
lemma pg_Ag (l:ι→F):S ⊆ Ag x v (pg x v S l):=fun s hs => mem_Ag.2 fun i => by
  simp only [pg_eq,P_eval hs]; ring
lemma pg_nrm {l} (hl:l∈dual x κ S) {m} (hm:S.card≤κ + m + 1):nrm κ (pg x v S l)≤m :=
  nrm_le.2 ⟨P_deg hl hm,fun i => P_deg (κ:=0) (l:=fun s => l s * v s i)
    ⟨fun s hs => by simp [hl.1 s hs],by simp⟩ (by omega)⟩
lemma reduce (π:PG F R) (h:π.1≠0) :
    ∃ d,∃ π':PG F R,Red π'∧π.1=d * π'.1 ∧ ∀ i,π.2 i=d * π'.2 i:=by
  let f:Option R→F[X]:=fun o => o.elim π.1 π.2
  obtain ⟨d,hd⟩:=(IsPrincipalIdealRing.principal (Ideal.span (Set.range f))).principal
  have h1 : ∀ o,d∣f o:=fun o => Ideal.mem_span_singleton.1 (by
    change f o∈Submodule.span _ _; rw [← hd]; exact Ideal.subset_span ⟨o,rfl⟩)
  choose k hk using h1
  have h2:d∈Ideal.span (Set.range f):=by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c,hc⟩:=Ideal.mem_span_range_iff_exists_fun.1 h2
  have e0:π.1=d * k none:=hk none
  have hd0:d≠0:=fun e => h (by rw [e0,e,zero_mul])
  have hk0:k none≠0:=fun e => h (by rw [e0,e,mul_zero])
  have hu:C (k none).leadingCoeff * C (k none).leadingCoeff⁻¹=1:=by
    rw [← C_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hk0),C_1]
  have h1 : ∑ o,c o * k o=1:=mul_left_cancel₀ hd0 (by
    rw [mul_sum,mul_one]; refine Eq.trans (sum_congr rfl fun o _ => ?_) hc; rw [hk o]; ring)
  set u:=C (k none).leadingCoeff
  set w:=C (k none).leadingCoeff⁻¹
  refine ⟨d * u,(k none * w,fun i => k (some i) * w),⟨monic_mul_leadingCoeff_inv hk0,
    c none * u,fun i => c (some i) * u,?_⟩,?_,fun i => ?_⟩
  · rw [← h1,Fintype.sum_option]
    congr 1
    · linear_combination (c none * k none) * hu
    · exact sum_congr rfl fun i _ => by linear_combination (c (some i) * k (some i)) * hu
  · linear_combination e0 - (d * k none) * hu
  · have e:π.2 i=d * k (some i):=hk (some i)
    linear_combination e - (d * k (some i)) * hu
section
variable {A:Type} [CommRing A] [Algebra F A] {W:ι→A} {Θ Y:A} {Φ:R→A}
noncomputable def Dl (Θ:A) (Φ:R→A) (Y:A) (π:PG F R):A :=
  ∑ i,Φ i * aeval Θ (π.2 i) - Y * aeval Θ π.1
lemma Dl_pg (hW : ∀ s,W s * (algebraMap F A (x s) - Θ) = ∑ i,v s i • Φ i - Y) {l:ι→F}
    (hl : ∀ s,s∉S→l s=0) :
    Dl Θ Φ Y (pg x v S l) = - aeval Θ (Z x S) * ∑ s,l s • W s:=by
  rw [← sum_subset (subset_univ S) fun s _ hs => by simp [hl s hs]]
  show ∑ i,Φ i * aeval Θ (∑ s∈S,C (l s * v s i) * Z x (S.erase s)) -
    Y * aeval Θ (∑ s∈S,C (l s) * Z x (S.erase s))=_
  simp only [map_sum,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  have h:=hW s
  rw [Z_erase hs]
  simp only [map_mul,map_sub,aeval_C,aeval_X,Algebra.smul_def] at h ⊢
  have e : ∑ i,Φ i * (algebraMap F A (l s) * algebraMap F A (v s i) * aeval Θ (Z x (S.erase s))) =
      algebraMap F A (l s) * aeval Θ (Z x (S.erase s)) * ∑ i,algebraMap F A (v s i) * Φ i:=by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  linear_combination (-(algebraMap F A (l s) * aeval Θ (Z x (S.erase s)))) * h
lemma Z_unit (hU : ∀ a,IsUnit (algebraMap F A a - Θ)):IsUnit (aeval Θ (Z x S)):=by
  unfold Z; rw [map_prod]
  refine IsUnit.prod_iff.2 fun s _ => ?_
  simpa using (hU (x s)).neg
lemma canon (hW : ∀ s,W s * (algebraMap F A (x s) - Θ) = ∑ i,v s i • Φ i - Y)
    (hU : ∀ a,IsUnit (algebraMap F A a - Θ)) {π:PG F R} (hπ:Red π) {h0:F[X]} (hh:h0≠0)
    (ha:aeval Θ h0 * Dl Θ Φ Y π=0) (hS:Tr x S) (hA:S ⊆ Ag x v π)
    (hc:κ + nrm κ π + h0.natDegree≤S.card) {y} (hy:y∈Ag x v π) (hy':y∉S) :
    ∃ μ∈dual x κ (insert y S),μ y=1 ∧ ∑ s,μ s • W s=0:=by
  obtain ⟨h,e,hnd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 hh (x y)
  have hd:h.natDegree≤h0.natDegree:=natDegree_le_of_dvd (Dvd.intro_left _ e.symm) hh
  have ha':aeval Θ h * Dl Θ Φ Y π=0:=by
    rw [e,map_mul,map_pow,mul_assoc] at ha
    refine (IsUnit.mul_right_eq_zero (IsUnit.pow _ ?_)).1 ha
    simpa using (hU (x y)).neg
  have hQ:(h * π.1).eval (x y)≠0:=by
    rw [eval_mul]; exact mul_ne_zero (fun e => hnd (dvd_iff_isRoot.2 e)) (hπ.ne hy)
  obtain ⟨n1,n2⟩:=nrm_le.1 (le_refl (nrm κ π))
  set N:A[X]:=h.map (algebraMap F A) *
    (∑ i,C (Φ i) * (π.2 i).map (algebraMap F A) - C Y * π.1.map (algebraMap F A)) with hN
  have N0:N.IsRoot Θ:=by
    simpa [hN,IsRoot,eval_finsetSum,eval_map_algebraMap,Dl] using ha'
  have Nd:N.natDegree≤S.card:=by
    refine natDegree_mul_le.trans (le_trans (add_le_add natDegree_map_le
      ((natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (n2 i)))
        ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by omega)))))) (by omega))
  have Gv : ∀ s∈Ag x v π,(N /ₘ (X - C Θ)).eval (algebraMap F A (x s)) =
      (h * π.1).eval (x s) • W s:=fun s hs => by
    have:=congrArg (eval (algebraMap F A (x s))) (mul_divByMonic_eq_iff_isRoot.2 N0)
    rw [eval_mul,eval_sub,eval_X,eval_C] at this
    refine (hU (x s)).mul_left_cancel (this.trans ?_)
    rw [mul_smul_comm,mul_comm _ (W s),hW]
    simp only [hN,eval_mul,eval_sub,eval_finsetSum,eval_C,eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval,← mem_Ag.1 hs,map_mul,Algebra.smul_def,mul_sub,
      mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  obtain ⟨c,c1,c2⟩:=interp hS (x y)
  have i1:=interp_poly c2 (N /ₘ (X - C Θ)) fun n hn => by
    rw [coeff_divByMonic_X_sub_C,Icc_eq_empty (by omega),sum_empty]
  set Q:=h * π.1 with hQd
  refine ⟨Pi.single y 1 - fun s => (Q.eval (x y))⁻¹ * (c s * Q.eval (x s)),
    ⟨fun s hs => ?_,fun t ht => ?_⟩,by simp [c1 y hy'],?_⟩
  · simp only [mem_insert,not_or] at hs
    simp [c1 s hs.2,hs.1]
  · have i2:=interp_poly (A:=F) c2 (Q * X ^ t) fun n hn => coeff_eq_zero_of_natDegree_lt (by
      have a:=natDegree_mul_le (p:=Q) (q:=X ^ t)
      have b:Q.natDegree≤_:=natDegree_mul_le
      rw [natDegree_X_pow] at a; omega)
    simp only [Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul,eval_mul,eval_pow,eval_X] at i2
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,i2,Pi.single_apply]
    simp [hQ]
  · have : ∑ s,(c s * Q.eval (x s)) • W s=Q.eval (x y) • W y:=by
      rw [← Gv y hy,← i1]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs:s∈S
      · rw [Gv s (hA hs),mul_smul]
      · simp [c1 s hs]
    simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,mul_smul _ (_ * _),← smul_sum,this,
      Pi.single_apply]
    simp [smul_smul,hQ]
lemma Gen.unit {D} (h:Gen F Θ D) (hD:2≤D) (a:F):IsUnit (algebraMap F A a - Θ):=by
  have:=(h (X - C a) (X_sub_C_ne_zero a) (by simp; omega)).neg
  simpa using this
lemma quo_mul {a:F} (h:IsUnit (algebraMap F A a - Θ)) (w:R→F) :
    quo Θ Φ Y a w * (algebraMap F A a - Θ) = ∑ i,w i • Φ i - Y:=by
  rw [quo,mul_assoc,Ring.inverse_mul_cancel _ h,mul_one]
end
theorem ext_sound_form {K0 B:Type} [Field K0] [Algebra F K0] [FiniteDimensional F K0]
    [CommRing B] [Algebra F B] [FiniteDimensional F B]
    (x:ι→F) (v:ι→R→F) (κ t t0 D':ℕ) (ξ:K0) (φ:R→K0) (y0:K0)
    (θ:B) (ψ:R→B) (y:B) (hξ:Gen F ξ t) (ht:2≤t) (hθ:Gen F θ D') (hD:2≤D')
    (ht0:t0≤t) (E:Finset ι) (hE:Tr x E) (ha:κ + t0≤E.card)
    (W:ι→K0 × B) (hW:W=Wd x v ξ φ y0 θ ψ y) :
    (∀ S ⊆ E,S.card=κ → ∃ T ⊆ E,T.card=t0∧t0≤finrank F (I x κ W (S∪T))) ∨
    (∃ ρ < t0,∃ S0 ⊆ E,S0.card=κ + ρ∧ρ≤finrank F (I x κ W S0) ∧
      ∃ s s',s≠s' ∧ ∃ π∈Fam x v κ S0 s,∃ π'∈Fam x v κ S0 s',
        (∃ i,aeval ξ (cross π π' i)≠0) ∧ ∑ i,φ i * aeval ξ (cross π π' i)=0) ∨
    (∃ π:PG F R,∃ U ⊆ E,Red π∧E \ U ⊆ Ag x v π∧Fit ξ φ y0 π∧Ker x v κ W E π ∧
      I x κ W (Ag x v π∪U)=I x κ W E∧finrank F (I x κ W E) < t0 ∧
      nrm κ π + U.card≤finrank F (I x κ W E) ∧
      (¬ Fit θ ψ y π→nrm κ π + U.card + D'≤finrank F (I x κ W E))):=by
  have U1:=hξ.unit ht
  have U2:=hθ.unit hD
  have hU : ∀ a,IsUnit (algebraMap F (K0 × B) a - (ξ,θ)):=fun a =>
    Prod.isUnit_iff.2 ⟨U1 a,U2 a⟩
  have hWm : ∀ s,W s * (algebraMap F (K0 × B) (x s) - (ξ,θ)) =
      ∑ i,v s i • (φ i,ψ i) - (y0,y):=fun s => by
    subst hW
    ext
    · simpa [Wd,Prod.fst_sum] using quo_mul (U1 (x s)) (v s)
    · simpa [Wd,Prod.snd_sum] using quo_mul (U2 (x s)) (v s)
  have av : ∀ f:F[X],aeval (ξ,θ) f=(aeval ξ f,aeval θ f):=fun f =>
    Prod.ext (aeval_algHom_apply (AlgHom.fst F K0 B) (ξ,θ) f).symm
      (aeval_algHom_apply (AlgHom.snd F K0 B) (ξ,θ) f).symm
  have dv : ∀ π:PG F R,Dl (ξ,θ) (fun i => (φ i,ψ i)) (y0,y) π=(Dl ξ φ y0 π,Dl θ ψ y π):=fun π => by
    ext <;> simp [Dl,av,Prod.fst_sum,Prod.snd_sum]
  have LL : ∀ l,Fintype.linearCombination F W l = ∑ s,l s • W s:=fun l =>
    Fintype.linearCombination_apply _ _ _
  clear hW
  set ρ:=finrank F (I x κ W E) with hρ
  by_cases hf:t0≤ρ
  · left
    intro S hS hc
    obtain ⟨T,a,b,c,d⟩:=greedy (W:=W) hE hS hc t0 hf
    exact ⟨T \ S,sdiff_subset.trans a,by rw [card_sdiff_of_subset b]; omega,
      by rwa [union_sdiff_of_subset b]⟩
  right
  obtain ⟨S,hS,hc⟩:=exists_subset_card_eq (s:=E) (n:=κ) (by omega)
  obtain ⟨S0,s1,-,s3,s4⟩:=greedy (W:=W) hE hS hc ρ le_rfl
  have hI:I x κ W S0=I x κ W E:=Submodule.eq_of_le_of_finrank_le (I_mono s1) s4
  have T0:=hE.mono s1
  have hl : ∀ s∈E \ S0,∃ l∈dual x κ (insert s S0),l s=1 ∧ ∑ s,l s • W s=0:=by
    intro s hs
    obtain ⟨a,b⟩:=mem_sdiff.1 hs
    obtain ⟨μ,c,d⟩:=ex_dual (κ:=κ) T0 (by omega) b
    obtain ⟨ν,e,f⟩:Fintype.linearCombination F W μ∈I x κ W S0:=by
      rw [hI]; exact ⟨μ,dual_mono (insert_subset a s1) c,rfl⟩
    exact ⟨μ - ν,sub_mem c (dual_mono (subset_insert _ _) e),by simp [d,e.1 s b],
      by rw [← LL,map_sub,f,sub_self]⟩
  choose! l l1 l2 l3 using hl
  set c:ι→F:=fun s => (Z x ((insert s S0).erase s)).eval (x s)
  have Ts : ∀ s∈E \ S0,Tr x (insert s S0):=fun s hs =>
    hE.mono (insert_subset (mem_sdiff.1 hs).1 s1)
  have c0 : ∀ s∈E \ S0,c s≠0:=fun s hs => Z_ne (Ts s hs) (mem_insert_self _ _)
  set π:ι→PG F R:=fun s => pg x v (insert s S0) ((c s)⁻¹ • l s) with hπ
  have hn : ∀ s∈E \ S0,nrm κ (π s)≤ρ:=fun s hs => pg_nrm (Submodule.smul_mem _ _ (l1 s hs))
    (by rw [card_insert_of_notMem (mem_sdiff.1 hs).2]; omega)
  have hF : ∀ s∈E \ S0,π s∈Fam x v κ S0 s:=fun s hs =>
    ⟨(mem_sdiff.1 hs).2,Ts s hs,by have:=hn s hs; omega,pg_Ag _,by
      refine (P_eval (mem_insert_self _ _) _).trans ?_
      simp only [Pi.smul_apply,l2 s hs,smul_eq_mul,mul_one]
      exact inv_mul_cancel₀ (c0 s hs)⟩
  have hD0 : ∀ s∈E \ S0,Dl (ξ,θ) (fun i => (φ i,ψ i)) (y0,y) (π s)=0:=fun s hs => by
    rw [hπ,Dl_pg hWm (Submodule.smul_mem _ _ (l1 s hs)).1,← LL,map_smul,LL,l3 s hs]; simp
  by_cases hsp : ∃ s∈E \ S0,∃ s'∈E \ S0,∃ i,aeval ξ (cross (π s) (π s') i)≠0
  · left
    obtain ⟨s,hs,s',hs',i,hi⟩:=hsp
    refine ⟨ρ,by omega,S0,s1,s3,s4,s,s',?_,_,hF s hs,_,hF s' hs',⟨i,hi⟩,?_⟩
    · rintro rfl; simp [cross] at hi
    · have a:=congrArg Prod.fst ((dv _).symm.trans (hD0 s hs))
      have b:=congrArg Prod.fst ((dv _).symm.trans (hD0 s' hs'))
      simp only [Dl,Prod.fst_zero] at a b
      simp only [cross,map_sub,map_mul,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul]
      linear_combination aeval ξ (π s').1 * a - aeval ξ (π s).1 * b
  right
  push Not at hsp
  have hcr : ∀ s∈E \ S0,∀ s'∈E \ S0,∀ i,cross (π s) (π s') i=0:=by
    intro s hs s' hs' i
    obtain ⟨b,hb⟩:Z x S0∣cross (π s) (π s') i:=Z_dvd T0 fun u hu => by
      simp only [cross,eval_sub,eval_mul,← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_of_mem hu)),
        ← mem_Ag.1 ((hF s' hs').2.2.2.1 (mem_insert_of_mem hu))]
      ring
    by_contra h0
    have b0:b≠0:=fun e => h0 (by rw [hb,e,mul_zero])
    have d1:(cross (π s) (π s') i).natDegree≤κ + ρ + ρ :=
      (natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le.trans (add_le_add ((nrm_le.1 (hn s hs)).2 i) (nrm_le.1 (hn s' hs')).1))
        (natDegree_mul_le.trans (add_le_add ((nrm_le.1 (hn s' hs')).2 i) (nrm_le.1 (hn s hs)).1)))
    have:=hsp s hs s' hs' i
    rw [hb,natDegree_mul Z_monic.ne_zero b0,Z_deg] at d1
    rw [hb,map_mul] at this
    exact mul_ne_zero (Z_unit U1).ne_zero (hξ b b0 (by omega)).ne_zero this
  obtain ⟨s0,hs0⟩:(E \ S0).Nonempty:=card_pos.1 (by rw [card_sdiff_of_subset s1]; omega)
  have p0:(π s0).1≠0:=fun e => by
    have:=(hF s0 hs0).2.2.2.2
    simp [e] at this
  obtain ⟨d,π0,hR,e1,e2⟩:=reduce (π s0) p0
  have d0:d≠0:=fun e => p0 (by rw [e1,e,zero_mul])
  have hcr0 : ∀ s∈E \ S0,∀ i,cross π0 (π s) i=0:=fun s hs i => by
    have:=hcr s0 hs0 s hs i
    simp only [cross,e1,e2] at this ⊢
    refine (mul_eq_zero.1 ?_).resolve_left d0
    linear_combination this
  have hout : ∀ s∈E \ S0,s∈Ag x v π0:=fun s hs => mem_Ag.2 fun i => by
    have:=congrArg (eval (x s)) (hcr0 s hs i)
    simp only [cross,eval_sub,eval_mul,← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_self _ _)),
      (hF s hs).2.2.2.2,eval_zero] at this
    linear_combination -this
  set U:=E \ Ag x v π0 with hUd
  have hUE:U ⊆ E:=sdiff_subset
  have hEU:E \ U ⊆ Ag x v π0:=fun s hs => by
    by_contra h; exact (mem_sdiff.1 hs).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hs).1,h⟩)
  obtain ⟨h,eh⟩:Z x U∣d:=Z_dvd (hE.mono hUE) fun s hs => by
    obtain ⟨a,b⟩:=mem_sdiff.1 hs
    have hs0':s∈S0:=by by_contra h; exact b (hout s (mem_sdiff.2 ⟨a,h⟩))
    by_contra hne
    refine b (mem_Ag.2 fun i => mul_left_cancel₀ hne ?_)
    have:=mem_Ag.1 ((hF s0 hs0).2.2.2.1 (mem_insert_of_mem hs0')) i
    rwa [e1,e2,eval_mul,eval_mul,mul_assoc] at this
  have h0:h≠0:=fun e => d0 (by rw [eh,e,mul_zero])
  have dd:d.natDegree=U.card + h.natDegree:=by
    rw [eh,natDegree_mul Z_monic.ne_zero h0,Z_deg]
  have hnn:nrm κ π0 + d.natDegree≤ρ:=by
    obtain ⟨n1,n2⟩:=nrm_le.1 (hn s0 hs0)
    rw [e1,natDegree_mul d0 hR.1.ne_zero] at n1
    have:nrm κ π0≤ρ - d.natDegree:=nrm_le.2 ⟨by omega,fun i => by
      by_cases g0:π0.2 i=0
      · simp [g0]
      · have:=n2 i
        rw [e2,natDegree_mul d0 g0] at this; omega⟩
    omega
  have hann:aeval (ξ,θ) h * Dl (ξ,θ) (fun i => (φ i,ψ i)) (y0,y) π0=0:=by
    refine (Z_unit (x:=x) (S:=U) hU).mul_right_eq_zero.1 ?_
    rw [← hD0 s0 hs0,← mul_assoc,← map_mul,← eh]
    simp only [Dl,e1,e2,map_mul,mul_sub,mul_sum,mul_left_comm]
  have hann':=hann
  rw [av,dv,Prod.mk_mul_mk,Prod.mk_eq_zero] at hann'
  refine ⟨π0,U,hUE,hR,hEU,sub_eq_zero.1
    ((hξ h h0 (by omega)).mul_right_eq_zero.1 hann'.1),⟨⟨l s0,dual_mono (insert_subset
      (mem_sdiff.1 hs0).1 s1) (l1 s0 hs0),fun e => by simpa [e] using l2 s0 hs0,l3 s0 hs0⟩,
      fun m m1 m2 => ?_⟩,le_antisymm (extend fun s hs => ?_) (I_mono fun s hs => ?_),
    by omega,by omega,fun hfit => ?_⟩
  · have z:=ker_zero (W:=W) T0 s3.le s4 (decomp l (fun s hs => ⟨l1 s hs,l2 s hs⟩) m1) (by
      rw [map_sub,map_sum,LL,m2,sum_eq_zero,sub_zero]
      intro s hs; rw [map_smul,LL,l3 s hs,smul_zero])
    funext i
    let Ψ:(ι→F) →ₗ[F] F[X]:=LinearMap.mulLeft F (π0.2 i) ∘ₗ P x E -
      LinearMap.mulRight F π0.1 ∘ₗ P x E ∘ₗ LinearMap.mulRight F fun s => v s i
    show Ψ m=0
    rw [sub_eq_zero.1 z,map_sum]
    refine sum_eq_zero fun s hs => ?_
    have sub:=insert_subset (mem_sdiff.1 hs).1 s1
    have k1:=(Submodule.smul_mem _ (c s)⁻¹ (l1 s hs)).1
    have:Ψ ((c s)⁻¹ • l s)=Z x (E \ insert s S0) * cross π0 (π s) i:=by
      show π0.2 i * P x E _ - P x E (fun u => ((c s)⁻¹ • l s) u * v u i) * π0.1=_
      rw [P_sub sub k1,P_sub sub fun u hu => by rw [k1 u hu,zero_mul]]
      simp only [cross,hπ,pg_eq]; ring
    rw [hcr0 s hs,mul_zero,map_smul,smul_eq_zero] at this
    rw [map_smul,this.resolve_left (inv_ne_zero (c0 s hs)),smul_zero]
  · obtain ⟨a,b⟩:=mem_sdiff.1 hs
    obtain ⟨μ,m1,m2,m3⟩:=canon (κ:=κ) hWm hU hR h0 hann (hE.mono sdiff_subset) hEU
      (by have:=card_le_card hUE; rw [card_sdiff_of_subset hUE]; omega)
      ((mem_union.1 a).resolve_right fun h => b (hUE h)) fun h => b (mem_sdiff.1 h).1
    exact ⟨μ,dual_mono (insert_subset_insert _ sdiff_subset) m1,m2,by rw [LL,m3]; simp⟩
  · by_cases h:s∈Ag x v π0
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.2 ⟨hs,h⟩)
  · by_contra hlt
    exact hfit (sub_eq_zero.1 ((hθ h h0 (by omega)).mul_right_eq_zero.1 hann'.2))
end PinProtocolCounts
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)
noncomputable def Ex {Ω:Type*} [Fintype Ω] (f:Ω→ℚ):ℚ:=(∑ ω,f ω) / Fintype.card Ω
variable {F ι R J K:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]
open Classical in
def Sep (F:Type) [Field F] [Algebra F K] (ξ:J→K) (D:ℕ):Prop :=
  ∀ h:F[X],h≠0→D * (univ.filter fun j => aeval (ξ j) h=0).card≤h.natDegree
open Classical in
noncomputable def miss (ξ:J→K) (φ:J→R→K) (b:R→F[X]):ℕ :=
  (univ.filter fun j => ∑ i,φ j i * aeval (ξ j) (b i)≠0).card
structure SGen (F:Type) [Field F] [Algebra F K] {Ω:Type} [Fintype Ω] (ξ:Ω→J→K)
    (φ:Ω→J→R→K) (D δmax:ℕ) (e0:ℚ) (Em:ℕ→ℚ→ℚ):Prop where
  sep:Pr (fun ω => ¬ Sep F (ξ ω) D)≤e0
  pos : ∀ δ om,0≤om→0≤Em δ om
  mom : ∀ δ≤δmax,∀ b:R→F[X],b≠0→(∀ i,(b i).natDegree≤δ) → ∀ om:ℚ,0≤om→ om≤1 →
    Ex (fun ω => om ^ miss (ξ ω) (φ ω) b)≤Em δ om
def ClassBound (x:ι→F) (v:ι→R→F) (κ a t0:ℕ) (La:ℕ→ℕ→ℚ):Prop :=
  ∀ σ u,σ + u < t0 → ∀ P:Finset (PG F R),(∀ π∈P,Red π∧nrm κ π≤σ∧uu x v a π≤u) →
    (P.card:ℚ)≤La σ u
def LaFitted (q n κ a σ u m:ℕ):ℚ :=
  (n.choose (κ + m):ℚ) / (a - u).choose (κ + m) * (((q:ℚ) ^ (2 * σ + 2 - m) - 1) / (q - 1))
noncomputable def Wk {B M:Type} [CommRing B] [Algebra F B] [AddCommGroup M] [Module F M]
    (x:ι→F) (v:ι→R→F) (ξ:J→K) (φ:J→R→K) (y0:J→K)
    (θ:B) (ψ:R→B) (y:B) (mk:(R→F) →ₗ[F] M) (s:ι):((J→K) × B) × M :=
  ((fun j => quo (ξ j) (φ j) (y0 j) (x s) (v s),quo θ ψ y (x s) (v s)),mk (v s))
def PinOKu (u0:ℕ) (G:Type) [AddCommGroup G] [Module F G] [Finite G] {Ω:Type} [Finite K] [Fintype Ω]
    (ξ:Ω→J→K) (φ:Ω→J→R→K) (x:ι→F) (v:ι→R→F)
    (κ a D' σ0:ℕ) (εp εg:ℚ):Prop :=
  ∃ bad:Ω→Prop,Pr bad≤εp ∧ ∀ ω,¬ bad ω → ∀ y0:J→K,∃ π:PG F R,Red π∧nrm κ π≤σ0 ∧
    ∀ (B M:Type) [CommRing B] [Algebra F B] [Finite B] [AddCommGroup M] [Module F M] [Finite M]
      (θ:B) (ψ:R→B) (y:B) (mk:(R→F) →ₗ[F] M),Gen F θ D' →
      Pr (fun γ:(((J→K) × B) × M) →ₗ[F] G => ∃ (z:Fin κ→G) (E:Finset ι),
        Tr x E∧E.card=a ∧
        (∀ s∈E,Chk x (Wk x v (ξ ω) (φ ω) y0 θ ψ y mk) γ z s) ∧
        ¬ (Fit θ ψ y π∧(E \ Ag x v π).card≤u0 ∧
            Ker x v κ (Wk x v (ξ ω) (φ ω) y0 θ ψ y mk) E π))≤εg
def PinOK (G:Type) [AddCommGroup G] [Module F G] [Finite G] {Ω:Type} [Finite K] [Fintype Ω]
    (ξ:Ω→J→K) (φ:Ω→J→R→K) (x:ι→F) (v:ι→R→F)
    (κ a D' σ0:ℕ) (εp εg:ℚ):Prop:=PinOKu a G ξ φ x v κ a D' σ0 εp εg
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
section Bases
variable {A:Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A] {x:ι→F} {κ ρ:ℕ}
  (W:ι→A)
open Classical in
lemma bases_aux : ∀ (N:ℕ) (C E:Finset ι),(E \ C).card=N→Tr x E→C ⊆ E→C.card≤κ →
    κ + ρ≤E.card→ρ≤finrank F (I x κ W E) →
    (E.card - C.card - ρ).choose (κ - C.card) ≤
      ((powersetCard (κ + ρ) E).filter fun T => C ⊆ T∧ρ≤finrank F (I x κ W T)).card:=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro C E hN hE hC hc ha hr
  obtain ⟨S,s1,s2,s3⟩:=exists_subsuperset_card_eq (n:=κ) hC hc (by omega)
  obtain ⟨T0,t1,t2,t3,t4⟩:=greedy (W:=W) hE s2 s3 ρ hr
  have one:1≤((powersetCard (κ + ρ) E).filter
      fun T => C ⊆ T∧ρ≤finrank F (I x κ W T)).card :=
    card_pos.2 ⟨T0,mem_filter.2 ⟨mem_powersetCard.2 ⟨t1,t3⟩,s1.trans t2,t4⟩⟩
  by_cases h1:C.card=κ
  · rw [h1,Nat.sub_self,Nat.choose_zero_right]; exact one
  by_cases h2:E.card=κ + ρ
  · rw [show E.card - C.card - ρ=κ - C.card by omega,Nat.choose_self]; exact one
  obtain ⟨e,he,he'⟩:=exists_mem_notMem_of_card_lt_card (s:=T0) (t:=E) (by omega)
  have eC:e∉C:=fun h => he' (t2 (s1 h))
  have hcE:=card_le_card hC
  rw [card_sdiff_of_subset hC] at hN
  have ce:=card_erase_of_mem he
  have ci:=card_insert_of_notMem eC
  have sub:T0 ⊆ E.erase e:=subset_erase.2 ⟨t1,he'⟩
  have a:=ih (N - 1) (by omega) C (E.erase e)
    (by rw [card_sdiff_of_subset (subset_erase.2 ⟨hC,eC⟩)]; omega) (hE.mono (erase_subset _ _))
    (subset_erase.2 ⟨hC,eC⟩) hc (by omega) (t4.trans (Submodule.finrank_mono (I_mono sub)))
  have b:=ih (N - 1) (by omega) (insert e C) E
    (by rw [card_sdiff_of_subset (insert_subset he hC)]; omega) hE (insert_subset he hC)
    (by omega) ha hr
  rw [show E.card - C.card - ρ=(E.card - (insert e C).card - ρ) + 1 by omega,
    show κ - C.card=(κ - (insert e C).card) + 1 by omega,Nat.choose_succ_succ']
  rw [show (E.erase e).card - C.card - ρ=E.card - (insert e C).card - ρ by omega,
    show κ - C.card=(κ - (insert e C).card) + 1 by omega] at a
  refine (add_le_add b a).trans ?_
  rw [← card_union_of_disjoint]
  · refine card_le_card fun T hT => ?_
    simp only [mem_union,mem_filter,mem_powersetCard] at hT ⊢
    rcases hT with ⟨h,h',h''⟩ | ⟨h,h',h''⟩
    · exact ⟨h,(subset_insert _ _).trans h',h''⟩
    · exact ⟨⟨h.1.trans (erase_subset _ _),h.2⟩,h',h''⟩
  · refine disjoint_left.2 fun T h h' => ?_
    simp only [mem_filter,mem_powersetCard] at h h'
    exact notMem_erase e E (h'.1.1 (h.2.1 (mem_insert_self _ _)))
open Classical in
theorem bases_count {E:Finset ι} (hE:Tr x E) (ha:κ + ρ≤E.card)
    (hr:ρ≤finrank F (I x κ W E)):(E.card - ρ).choose κ ≤
      ((powersetCard (κ + ρ) E).filter fun T => ρ≤finrank F (I x κ W T)).card:=by
  simpa using bases_aux W _ ∅ E rfl hE (empty_subset _) (by simp) ha hr
end Bases
theorem pair_union_pairs {Ω β:Type*} [Fintype Ω] (H:Finset β) (ev:β→β→Ω→Prop)
    (hs : ∀ a b ω,ev a b ω→ev b a ω) {c:ℚ}
    (hb : ∀ a∈H,∀ b∈H,a≠b→Pr (ev a b)≤c) :
    Pr (fun ω => ∃ a∈H,∃ b∈H,a≠b∧ev a b ω)≤(H.card.choose 2:ℚ) * c:=by
  classical
  refine (union (powersetCard 2 H) (fun T ω => ∃ a b,T={a,b}∧ev a b ω) (fun _ => c) ?_ _ ?_).trans
    (by simp)
  · intro T hT
    obtain ⟨h1,h2⟩:=mem_powersetCard.1 hT
    obtain ⟨a,b,hab,rfl⟩:=card_eq_two.1 h2
    refine le_trans (Pr_mono ?_) (hb a (h1 (by simp)) b (h1 (by simp)) hab)
    rintro ω ⟨a',b',e,h⟩
    have ha:a∈({a',b'}:Finset β):=e ▸ (by simp)
    have hb:b∈({a',b'}:Finset β):=e ▸ (by simp)
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hab,h,hs _ _ _ h,absurd rfl hab]
  · rintro ω ⟨a,ha,b,hb,hab,e⟩
    exact ⟨{a,b},mem_powersetCard.2 ⟨by simp [insert_subset_iff,ha,hb],card_pair hab⟩,a,b,rfl,e⟩
section
variable (x:ι→F) (v:ι→R→F) (κ:ℕ) (T:Finset ι)
def Vs (j:ℕ):Submodule F (PG F R) where
  carrier:={π | (∀ n,j≤n→π.1.coeff n=0)∧(∀ i n,κ + j≤n→(π.2 i).coeff n=0) ∧
    ∀ s∈T,∀ i,π.1.eval (x s) * v s i=(π.2 i).eval (x s)}
  zero_mem':=by simp
  add_mem':=fun ha hb => ⟨fun n h => by simp [ha.1 n h,hb.1 n h],
    fun i n h => by simp [ha.2.1 i n h,hb.2.1 i n h],
    fun s h i => by simp [add_mul,ha.2.2 s h i,hb.2.2 s h i]⟩
  smul_mem':=fun c a ha => ⟨fun n h => by simp [ha.1 n h],fun i n h => by simp [ha.2.1 i n h],
    fun s h i => by simp [mul_assoc,ha.2.2 s h i]⟩
def lead (j:ℕ):PG F R →ₗ[F] F × (R→F) where
  toFun π:=(π.1.coeff j,fun i => (π.2 i).coeff (κ + j))
  map_add' a b:=by ext <;> simp
  map_smul' c a:=by ext <;> simp
noncomputable def sh (k:ℕ) (π:PG F R):PG F R:=(X ^ k * π.1,fun i => X ^ k * π.2 i)
variable {x v κ T}
lemma Vs_mono {i j:ℕ} (h:i≤j):Vs x v κ T i≤Vs x v κ T j:=fun _ a =>
  ⟨fun n e => a.1 n (by omega),fun r n e => a.2.1 r n (by omega),a.2.2⟩
lemma lead_zero {j:ℕ} {π:PG F R} (h:π∈Vs x v κ T (j + 1)) :
    lead κ j π=0↔π∈Vs x v κ T j:=by
  constructor
  · intro e
    have e1:π.1.coeff j=0:=congrArg Prod.fst e
    have e2 : ∀ i,(π.2 i).coeff (κ + j)=0:=congrFun (congrArg Prod.snd e)
    refine ⟨fun n hn => ?_,fun i n hn => ?_,h.2.2⟩
    · rcases hn.eq_or_lt with rfl | hn; exacts [e1,h.1 n hn]
    · rcases hn.eq_or_lt with rfl | hn; exacts [e2 i,h.2.1 i n hn]
  · exact fun e => Prod.ext (e.1 j le_rfl) (funext fun i => e.2.1 i _ le_rfl)
lemma sh_mem {j l:ℕ} {π:PG F R} (h:π∈Vs x v κ T j) (hl:j≤l) :
    sh (l - j) π∈Vs x v κ T l:=by
  refine ⟨fun n hn => ?_,fun i n hn => ?_,fun s hs i => ?_⟩
  · simp only [sh]; rw [coeff_X_pow_mul',h.1 _ (by omega),ite_self]
  · simp only [sh]; rw [coeff_X_pow_mul',h.2.1 _ _ (by omega),ite_self]
  · simp only [sh,eval_mul,mul_assoc,h.2.2 s hs i]
lemma lead_sh {j l:ℕ} (π:PG F R) (hl:j≤l):lead κ l (sh (l + 1 - (j + 1)) π)=lead κ j π:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  rw [show j + k + 1 - (j + 1)=k by omega]
  refine Prod.ext (coeff_X_pow_mul _ _ _) (funext fun i => ?_)
  show (X ^ k * π.2 i).coeff (κ + (j + k))=_
  rw [← add_assoc]; exact coeff_X_pow_mul _ _ _
lemma Vs_det (hT:Tr x T) {j:ℕ} (hc:κ + j≤T.card) {π:PG F R} (h:π∈Vs x v κ T j)
    (e:π.1=0):π=0:=by
  refine Prod.ext e (funext fun i => ?_)
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero T hT ?_ fun s hs => ?_
  · exact (degree_lt_iff_coeff_zero _ _).2 fun n hn => h.2.1 i n (by omega)
  · rw [← h.2.2 s hs i,e]; simp
lemma rank_one (hT:Tr x T) (hc:κ≤T.card) {l:ℕ}
    (H : ∀ a∈Vs x v κ T (l + 1),∀ b∈Vs x v κ T (l + 1),lead κ l b≠0 →
      ∃ c:F,lead κ l a=c • lead κ l b) :
    ∀ N i j,i + j≤N→i≤l + 1→j≤l + 1 → ∀ a∈Vs x v κ T i,∀ b∈Vs x v κ T j,
      cross a b=0:=by
  have z : ∀ a b,b∈Vs x v κ T 0→cross a b=0:=fun a b hb => by
    rw [Vs_det hT (j:=0) hc hb (Polynomial.ext fun n => hb.1 n n.zero_le)]
    funext i; simp [cross]
  intro N
  induction N with
  | zero => intro i j h _ _ a _ b hb; obtain rfl:j=0:=by omega
            exact z a b hb
  | succ N ih =>
    have key : ∀ i j,j≤ i→i + j≤N + 1→i≤l + 1 → ∀ a∈Vs x v κ T i,∀ b∈Vs x v κ T j,
        cross a b=0:=by
      intro i j hji h hi a ha b hb
      rcases j with _ | j
      · exact z a b hb
      rcases i with _ | i
      · omega
      by_cases e:lead κ j b=0
      · exact ih (i + 1) j (by omega) hi (by omega) a ha b ((lead_zero hb).1 e)
      obtain ⟨c,hc⟩:=H _ (sh_mem ha hi) _ (sh_mem hb (hji.trans hi))
        (by rwa [lead_sh b (by omega)])
      rw [lead_sh a (by omega),lead_sh b (by omega)] at hc
      have m:=(lead_zero (sub_mem ha (Submodule.smul_mem _ c (sh_mem hb hji)))).1
        (by rw [map_sub,map_smul,lead_sh b (by omega),hc,sub_self])
      rw [← ih i (j + 1) (by omega) (by omega) (by omega) _ m b hb]
      funext r
      simp only [cross,sh,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Pi.sub_apply,
        Pi.smul_apply,smul_eq_C_mul]
      ring
    intro i j h hi hj a ha b hb
    rcases le_total j i with e | e
    · exact key i j e h hi a ha b hb
    · funext r; rw [cross_swap,key j i e (by omega) hj b hb a ha]; simp
lemma Vs_top (hT:Tr x T) {m:ℕ} (hc:κ + m≤T.card) :
    FiniteDimensional F (Vs x v κ T m)∧finrank F (Vs x v κ T m)≤m:=by
  let f:Vs x v κ T m →ₗ[F] (Fin m→F) :=
    LinearMap.pi fun i => lcoeff F i ∘ₗ LinearMap.fst F _ _ ∘ₗ (Vs x v κ T m).subtype
  have:Function.Injective f:=by
    rw [injective_iff_map_eq_zero]
    intro π h
    refine Subtype.ext (Vs_det hT hc π.2 (Polynomial.ext fun n => ?_))
    by_cases hn:n < m
    · exact congrFun h ⟨n,hn⟩
    · exact π.2.1 n (by omega)
  exact ⟨FiniteDimensional.of_injective f this,by
    simpa using LinearMap.finrank_le_finrank_of_injective this⟩
lemma Vs_step (hT:Tr x T) {l j:ℕ} (hc:κ + (l + 1)≤T.card) (hj:j≤l + 1) {a b:PG F R}
    (ha:a∈Vs x v κ T j) (hb:b∈Vs x v κ T j) (h:cross a b≠0) :
    finrank F (Vs x v κ T l) + 2≤finrank F (Vs x v κ T (l + 1)):=by
  have:=(Vs_top (v:=v) hT hc).1
  let f:=lead κ l ∘ₗ (Vs x v κ T (l + 1)).subtype
  have e:=LinearMap.finrank_range_add_finrank_ker f
  have k:LinearMap.ker f=(Vs x v κ T l).comap (Vs x v κ T (l + 1)).subtype :=
    Submodule.ext fun π => lead_zero π.2
  rw [k,(Submodule.comapSubtypeEquivOfLe (Vs_mono l.le_succ)).finrank_eq] at e
  by_contra hn
  obtain ⟨w,hw⟩:=finrank_le_one_iff.1 (show finrank F (LinearMap.range f)≤1 by omega)
  refine h (rank_one hT (by omega) (l:=l) (fun a ha b hb e0 => ?_) _ j j le_rfl hj hj a ha b hb)
  obtain ⟨c,hc⟩:=hw ⟨_,⟨a,ha⟩,rfl⟩
  obtain ⟨d,hd⟩:=hw ⟨_,⟨b,hb⟩,rfl⟩
  have hc':c • w.1=lead κ l a:=congrArg Subtype.val hc
  have hd':d • w.1=lead κ l b:=congrArg Subtype.val hd
  have d0:d≠0:=by rintro rfl; exact e0 (by rw [← hd',zero_smul])
  exact ⟨c / d,by rw [← hc',← hd',smul_smul,div_mul_cancel₀ _ d0]⟩
theorem Vs_dim (hT:Tr x T) {m j:ℕ} (hc:κ + m≤T.card) (hj:j≤m) {a b:PG F R}
    (ha:a∈Vs x v κ T j) (hb:b∈Vs x v κ T j) (h:cross a b≠0) :
    finrank F (Vs x v κ T j) + m≤2 * j:=by
  have : ∀ k,j + k≤m→finrank F (Vs x v κ T j) + 2 * k≤finrank F (Vs x v κ T (j + k)):=by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro e
      have:=Vs_step hT (l:=j + k) (by omega) (by omega) ha hb h
      have:=ih (by omega)
      rw [← add_assoc]; omega
  have h1:=this (m - j) (by omega)
  rw [show j + (m - j)=m by omega] at h1
  have:=(Vs_top (v:=v) hT hc).2
  omega
variable [Fintype F]
lemma fit_card (hT:Tr x T) {m σ:ℕ} (hc:κ + m≤T.card) (h1:σ < m) (h2:m≤2 * σ + 1)
    (P:Finset (PG F R)) (h : ∀ π∈P,Red π∧nrm κ π≤σ∧T ⊆ Ag x v π) :
    (Fintype.card F - 1) * P.card + 1≤Fintype.card F ^ (2 * σ + 2 - m):=by
  classical
  have q1:=Fintype.one_lt_card (α:=F)
  by_cases hP:P.card≤1
  · have:=Nat.le_self_pow (n:=2 * σ + 2 - m) (by omega) (Fintype.card F)
    have:=Nat.mul_le_mul_left (Fintype.card F - 1) hP
    omega
  have mem : ∀ π∈P,π∈Vs x v κ T (σ + 1):=fun π hπ => by
    obtain ⟨-,a,b⟩:=h π hπ
    obtain ⟨a1,a2⟩:=nrm_le'.1 a
    exact ⟨fun n hn => coeff_eq_zero_of_natDegree_lt (by omega),
      fun i n hn => coeff_eq_zero_of_natDegree_lt (by have:=a2 i; omega),
      fun s hs => mem_Ag'.1 (b hs)⟩
  obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.1 (not_le.1 hP)
  have d:=Vs_dim (j:=σ + 1) hT hc h1 (mem a ha) (mem b hb) fun e => hab (red_eq (h a ha).1 (h b hb).1 e)
  have:=(Vs_top (v:=v) (κ:=κ) (m:=σ + 1) hT (by omega)).1
  have:Finite (Vs x v κ T (σ + 1)):=Module.finite_of_finite F
  have:=Fintype.ofFinite (Vs x v κ T (σ + 1))
  have k:=card_le_card_of_injOn (s:=((univ:Finset F).erase 0) ×ˢ P)
    (t:=((univ:Finset (Vs x v κ T (σ + 1))).image Subtype.val).erase 0) (fun j => j.1 • j.2)
    (fun j hj => by
      obtain ⟨c1,c2⟩:=mem_product.1 hj
      refine mem_coe.2 (mem_erase.2 ⟨smul_ne_zero (mem_erase.1 c1).1 fun e => ?_,
        mem_image.2 ⟨⟨_,Submodule.smul_mem _ _ (mem _ c2)⟩,mem_univ _,rfl⟩⟩)
      exact (h _ c2).1.1.ne_zero (by rw [e]; rfl))
    (by
      rintro ⟨c,π⟩ hj ⟨c',π'⟩ hj' e
      obtain ⟨c1,c2⟩:=mem_product.1 hj
      obtain ⟨-,c2'⟩:=mem_product.1 hj'
      dsimp only at *
      have e1:=congrArg (fun π:PG F R => π.1.leadingCoeff) e
      simp only [Prod.smul_fst,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,
        (h _ c2).1.1.leadingCoeff,(h _ c2').1.1.leadingCoeff,mul_one] at e1
      subst e1
      rw [smul_right_injective _ (mem_erase.1 c1).1 e])
  rw [card_product,card_erase_of_mem (mem_univ _),card_erase_of_mem (a:=(0:PG F R))
    (by exact mem_image.2 ⟨0,mem_univ _,rfl⟩),card_image_of_injective _ Subtype.val_injective,card_univ,
    card_univ,Module.card_eq_pow_finrank (K:=F) (V:=Vs x v κ T (σ + 1))] at k
  have p1:=Nat.pow_le_pow_right q1.le (show finrank F (Vs x v κ T (σ + 1))≤2 * σ + 2 - m by omega)
  have p2:=pow_pos (show 0 < Fintype.card F by omega) (finrank F (Vs x v κ T (σ + 1)))
  omega
end
variable [Fintype F]
theorem class_card3 (x:ι→F) (v:ι→R→F) {κ a σ u m:ℕ} (h1:σ < m) (h2:m≤2 * σ + 1)
    (ha:κ + m + u≤a) (P:Finset (PG F R))
    (h : ∀ π∈P,Red π∧nrm κ π≤σ∧uu x v a π≤u) :
    (P.card:ℚ)≤LaFitted (Fintype.card F) (Fintype.card ι) κ a σ u m:=by
  classical
  have H : ∀ π:PG F R,∃ T ⊆ Ag x v π,Tr x T∧T.card=((Ag x v π).image x).card:=fun π => by
    obtain ⟨T,h1,h2,h3⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=x) (Ag x v π:Set ι)
      ((Ag x v π).image x) (by simpa using Set.surjOn_image _ _)
    exact ⟨T,by exact_mod_cast h1,h2,by rw [← h3,card_image_of_injOn h2]⟩
  choose T t1 t2 t3 using H
  have q1:(1:ℚ) < Fintype.card F:=by exact_mod_cast Fintype.one_lt_card (α:=F)
  have k:=card_nsmul_le_card_nsmul (s:=P) (t:=powersetCard (κ + m) (univ:Finset ι))
    (fun π S => S ⊆ T π) (m:=(((a - u).choose (κ + m):ℕ):ℚ))
    (n:=((Fintype.card F:ℚ) ^ (2 * σ + 2 - m) - 1) / (Fintype.card F - 1))
    (fun π hπ => by
      have:bipartiteAbove (fun π S => S ⊆ T π) (powersetCard (κ + m) univ) π =
          powersetCard (κ + m) (T π):=by
        ext S; simp [mem_bipartiteAbove,mem_powersetCard,and_comm]
      rw [this,card_powersetCard,t3,Nat.cast_le]
      refine Nat.choose_le_choose _ ?_
      have:=(h π hπ).2.2
      unfold uu at this
      omega)
    (fun S hS => by
      rw [le_div_iff₀ (by linarith),le_sub_iff_add_le,mul_comm]
      rcases (bipartiteBelow (fun π S => S ⊆ T π) P S).eq_empty_or_nonempty with e | ⟨π,e⟩
      · rw [e]; simpa using one_le_pow₀ q1.le
      have:=fit_card (v:=v) ((t2 π).mono ((mem_bipartiteBelow _).1 e).2) (mem_powersetCard.1 hS).2.ge
        h1 h2 (bipartiteBelow (fun π S => S ⊆ T π) P S) fun π' e' =>
          have e2:=(mem_bipartiteBelow _).1 e'
          ⟨(h _ e2.1).1,(h _ e2.1).2.1,e2.2.trans (t1 _)⟩
      have c:=(Nat.cast_le (α:=ℚ)).2 this
      rwa [Nat.cast_add,Nat.cast_mul,Nat.cast_pred Fintype.card_pos,Nat.cast_pow,Nat.cast_one] at c)
  rw [card_powersetCard,card_univ,nsmul_eq_mul,nsmul_eq_mul] at k
  unfold LaFitted
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  exact k
variable (x:ι→F) (v:ι→R→F) {κ a t0:ℕ}
theorem classBound_mm (mm:ℕ→ℕ→ℕ)
    (hm : ∀ σ u,σ + u < t0→σ < mm σ u∧mm σ u≤2 * σ + 1∧κ + mm σ u + u≤a) :
    ClassBound x v κ a t0 fun σ u => LaFitted (Fintype.card F) (Fintype.card ι) κ a σ u (mm σ u) :=
  fun σ u e P h => class_card3 x v (hm σ u e).1 (hm σ u e).2.1 (hm σ u e).2.2 P h
theorem classBound_LaFitted (ha:κ + t0≤a):ClassBound x v κ a t0 fun σ u =>
    LaFitted (Fintype.card F) (Fintype.card ι) κ a σ u (min (2 * σ + 1) (a - κ - u)) :=
  classBound_mm x v _ fun σ u e => by omega
theorem classBound_Nm (ha:κ + t0≤a) :
    ClassBound x v κ a t0 (Nm (Fintype.card F) (Fintype.card ι) κ a) :=
  fun _ _ e P h => class_cardm x v (by omega) P h
variable {x v}
theorem classBound_min {L L':ℕ→ℕ→ℚ} (h:ClassBound x v κ a t0 L)
    (h':ClassBound x v κ a t0 L'):ClassBound x v κ a t0 fun σ u => min (L σ u) (L' σ u) :=
  fun σ u e P p => le_min (h σ u e P p) (h' σ u e P p)
theorem ClassBound.mono {L L':ℕ→ℕ→ℚ} (h:ClassBound x v κ a t0 L)
    (hl : ∀ σ u,σ + u < t0→L σ u≤L' σ u):ClassBound x v κ a t0 L' :=
  fun σ u e P p => (h σ u e P p).trans (hl σ u e)
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x:ι→F} {κ:ℕ} {S E:Finset ι} {v:ι→R→F}
noncomputable def beta (x:ι→F) (S:Finset ι) (π π':PG F R):R→F[X] :=
  fun i => cross π π' i /ₘ Z x S
section
variable {A:Type} [CommRing A] [Algebra F A] {W:ι→A} {Θ Y:A} {Φ:R→A}
lemma canon_form (hW : ∀ s,W s * (algebraMap F A (x s) - Θ) = ∑ i,v s i • Φ i - Y)
    (hU : ∀ a,IsUnit (algebraMap F A a - Θ)) {π:PG F R} (hπ:Red π) {h0:F[X]} (hh:h0≠0)
    (ha:aeval Θ h0 * Dl Θ Φ Y π=0) (hS:Tr x S) (hA:S ⊆ Ag x v π)
    (hc:κ + nrm κ π + h0.natDegree < S.card) {y} (hy:y∈Ag x v π) (hy':y∉S) :
    ∃ μ∈dual x κ (insert y S),μ y=1 ∧ ∑ s,μ s • W s=0 ∧ ∑ s,μ s • v s=0:=by
  obtain ⟨h,e,hnd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 hh (x y)
  have hd:h.natDegree≤h0.natDegree:=natDegree_le_of_dvd (Dvd.intro_left _ e.symm) hh
  have ha':aeval Θ h * Dl Θ Φ Y π=0:=by
    rw [e,map_mul,map_pow,mul_assoc] at ha
    refine (IsUnit.mul_right_eq_zero (IsUnit.pow _ ?_)).1 ha
    simpa using (hU (x y)).neg
  have hQ:(h * π.1).eval (x y)≠0:=by
    rw [eval_mul]; exact mul_ne_zero (fun e => hnd (dvd_iff_isRoot.2 e)) (hπ.ne hy)
  obtain ⟨n1,n2⟩:=nrm_le.1 (le_refl (nrm κ π))
  set N:A[X]:=h.map (algebraMap F A) *
    (∑ i,C (Φ i) * (π.2 i).map (algebraMap F A) - C Y * π.1.map (algebraMap F A)) with hN
  have N0:N.IsRoot Θ:=by
    simpa [hN,IsRoot,eval_finsetSum,eval_map_algebraMap,Dl] using ha'
  have Nd:N.natDegree≤S.card:=by
    refine natDegree_mul_le.trans (le_trans (add_le_add natDegree_map_le
      ((natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (n2 i)))
        ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by omega)))))) (by omega))
  have Gv : ∀ s∈Ag x v π,(N /ₘ (X - C Θ)).eval (algebraMap F A (x s)) =
      (h * π.1).eval (x s) • W s:=fun s hs => by
    have:=congrArg (eval (algebraMap F A (x s))) (mul_divByMonic_eq_iff_isRoot.2 N0)
    rw [eval_mul,eval_sub,eval_X,eval_C] at this
    refine (hU (x s)).mul_left_cancel (this.trans ?_)
    rw [mul_smul_comm,mul_comm _ (W s),hW]
    simp only [hN,eval_mul,eval_sub,eval_finsetSum,eval_C,eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval,← mem_Ag.1 hs,map_mul,Algebra.smul_def,mul_sub,
      mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  obtain ⟨c,c1,c2⟩:=interp hS (x y)
  have i1:=interp_poly c2 (N /ₘ (X - C Θ)) fun n hn => by
    rw [coeff_divByMonic_X_sub_C,Icc_eq_empty (by omega),sum_empty]
  set Q:=h * π.1 with hQd
  refine ⟨Pi.single y 1 - fun s => (Q.eval (x y))⁻¹ * (c s * Q.eval (x s)),
    ⟨fun s hs => ?_,fun t ht => ?_⟩,by simp [c1 y hy'],?_,?_⟩
  · simp only [mem_insert,not_or] at hs
    simp [c1 s hs.2,hs.1]
  · have i2:=interp_poly (A:=F) c2 (Q * X ^ t) fun n hn => coeff_eq_zero_of_natDegree_lt (by
      have a:=natDegree_mul_le (p:=Q) (q:=X ^ t)
      have b:Q.natDegree≤_:=natDegree_mul_le
      rw [natDegree_X_pow] at a; omega)
    simp only [Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul,eval_mul,eval_pow,eval_X] at i2
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,i2,Pi.single_apply]
    simp [hQ]
  · have : ∑ s,(c s * Q.eval (x s)) • W s=Q.eval (x y) • W y:=by
      rw [← Gv y hy,← i1]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs:s∈S
      · rw [Gv s (hA hs),mul_smul]
      · simp [c1 s hs]
    simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,mul_smul _ (_ * _),← smul_sum,this,
      Pi.single_apply]
    simp [smul_smul,hQ]
  · funext i
    have i2:=interp_poly (A:=F) c2 (h * π.2 i) fun n hn => coeff_eq_zero_of_natDegree_lt (by
      have a:=natDegree_mul_le (p:=h) (q:=π.2 i)
      have:=n2 i; omega)
    simp only [Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul,eval_mul] at i2
    have : ∑ s,c s * Q.eval (x s) * v s i=Q.eval (x y) * v y i:=by
      rw [hQd,eval_mul,mul_assoc,mem_Ag.1 hy,← i2]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs:s∈S
      · rw [eval_mul,← mem_Ag.1 (hA hs)]; ring
      · simp [c1 s hs]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,sub_mul,sum_sub_distrib,
      mul_assoc _ (_ * _),← mul_sum,this,Pi.single_apply,Pi.zero_apply]
    simp [hQ]
end
theorem split_or_whole {A M:Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] {W0:ι→A} {Θ Y:A} {Φ:R→A}
    (hWm : ∀ s,W0 s * (algebraMap F A (x s) - Θ) = ∑ i,v s i • Φ i - Y)
    (hU : ∀ a,IsUnit (algebraMap F A a - Θ)) (mk:(R→F) →ₗ[F] M)
    (W:ι→A × M) (hW : ∀ s,W s=(W0 s,mk (v s))) (hE:Tr x E) {ρ:ℕ}
    (hρ:ρ=finrank F (I x κ W E)) (ha:κ + ρ < E.card)
    {S0:Finset ι} (s1:S0 ⊆ E) (s3:S0.card=κ + ρ) (s4:ρ≤finrank F (I x κ W S0)) :
    (∃ s s',s≠s' ∧ ∃ π∈Fam x v κ S0 s,∃ π'∈Fam x v κ S0 s',
        beta x S0 π π'≠0 ∧ ∑ i,Φ i * aeval Θ (beta x S0 π π' i)=0) ∨
    (∃ π:PG F R,∃ U ⊆ E,∃ h:F[X],h≠0∧Red π∧E \ U ⊆ Ag x v π ∧
      aeval Θ h * Dl Θ Φ Y π=0∧Ker x v κ W E π ∧
      I x κ W (Ag x v π∪U)=I x κ W E∧nrm κ π + U.card + h.natDegree≤ρ):=by
  have LL : ∀ l,Fintype.linearCombination F W l = ∑ s,l s • W s:=fun l =>
    Fintype.linearCombination_apply _ _ _
  have hI:I x κ W S0=I x κ W E:=Submodule.eq_of_le_of_finrank_le (I_mono s1) (hρ ▸ s4)
  have T0:=hE.mono s1
  have hl : ∀ s∈E \ S0,∃ l∈dual x κ (insert s S0),l s=1 ∧ ∑ s,l s • W s=0:=by
    intro s hs
    obtain ⟨a,b⟩:=mem_sdiff.1 hs
    obtain ⟨μ,c,d⟩:=ex_dual (κ:=κ) T0 (by omega) b
    obtain ⟨ν,e,f⟩:Fintype.linearCombination F W μ∈I x κ W S0:=by
      rw [hI]; exact ⟨μ,dual_mono (insert_subset a s1) c,rfl⟩
    exact ⟨μ - ν,sub_mem c (dual_mono (subset_insert _ _) e),by simp [d,e.1 s b],
      by rw [← LL,map_sub,f,sub_self]⟩
  choose! l l1 l2 l3 using hl
  set c:ι→F:=fun s => (Z x ((insert s S0).erase s)).eval (x s)
  have Ts : ∀ s∈E \ S0,Tr x (insert s S0):=fun s hs =>
    hE.mono (insert_subset (mem_sdiff.1 hs).1 s1)
  have c0 : ∀ s∈E \ S0,c s≠0:=fun s hs => Z_ne (Ts s hs) (mem_insert_self _ _)
  set π:ι→PG F R:=fun s => pg x v (insert s S0) ((c s)⁻¹ • l s) with hπ
  have hn : ∀ s∈E \ S0,nrm κ (π s)≤ρ:=fun s hs => pg_nrm (Submodule.smul_mem _ _ (l1 s hs))
    (by rw [card_insert_of_notMem (mem_sdiff.1 hs).2]; omega)
  have hF : ∀ s∈E \ S0,π s∈Fam x v κ S0 s:=fun s hs =>
    ⟨(mem_sdiff.1 hs).2,Ts s hs,by have:=hn s hs; omega,pg_Ag _,by
      refine (P_eval (mem_insert_self _ _) _).trans ?_
      simp only [Pi.smul_apply,l2 s hs,smul_eq_mul,mul_one]
      exact inv_mul_cancel₀ (c0 s hs)⟩
  have hD0 : ∀ s∈E \ S0,Dl Θ Φ Y (π s)=0:=fun s hs => by
    have e:=congrArg Prod.fst (l3 s hs)
    simp only [Prod.fst_sum,Prod.smul_fst,hW,Prod.fst_zero] at e
    rw [hπ,Dl_pg hWm (Submodule.smul_mem _ _ (l1 s hs)).1]
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sum,e,smul_zero,mul_zero]
  by_cases hsp : ∃ s∈E \ S0,∃ s'∈E \ S0,∃ i,cross (π s) (π s') i≠0
  · left
    obtain ⟨s,hs,s',hs',i0,hi⟩:=hsp
    have hb : ∀ i,cross (π s) (π s') i=Z x S0 * beta x S0 (π s) (π s') i:=fun i => by
      obtain ⟨b,hb⟩:Z x S0∣cross (π s) (π s') i:=Z_dvd T0 fun u hu => by
        simp only [cross,eval_sub,eval_mul,← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_of_mem hu)),
          ← mem_Ag.1 ((hF s' hs').2.2.2.1 (mem_insert_of_mem hu))]
        ring
      rw [beta,hb,mul_divByMonic_cancel_left _ Z_monic]
    refine ⟨s,s',?_,_,hF s hs,_,hF s' hs',fun e => hi (by rw [hb,e]; simp),?_⟩
    · rintro rfl; simp [cross] at hi
    · have a:=fit_col (sub_eq_zero.1 (hD0 s hs)) (sub_eq_zero.1 (hD0 s' hs'))
      refine (Z_unit (x:=x) (S:=S0) hU).mul_right_eq_zero.1 ?_
      rw [← a,mul_sum]
      exact sum_congr rfl fun i _ => by rw [hb,map_mul]; ring
  right
  push Not at hsp
  have hcr:=hsp
  obtain ⟨s0,hs0⟩:(E \ S0).Nonempty:=card_pos.1 (by rw [card_sdiff_of_subset s1]; omega)
  have p0:(π s0).1≠0:=fun e => by
    have:=(hF s0 hs0).2.2.2.2
    simp [e] at this
  obtain ⟨d,π0,hR,e1,e2⟩:=reduce (π s0) p0
  have d0:d≠0:=fun e => p0 (by rw [e1,e,zero_mul])
  have hcr0 : ∀ s∈E \ S0,∀ i,cross π0 (π s) i=0:=fun s hs i => by
    have:=hcr s0 hs0 s hs i
    simp only [cross,e1,e2] at this ⊢
    refine (mul_eq_zero.1 ?_).resolve_left d0
    linear_combination this
  have hout : ∀ s∈E \ S0,s∈Ag x v π0:=fun s hs => mem_Ag.2 fun i => by
    have:=congrArg (eval (x s)) (hcr0 s hs i)
    simp only [cross,eval_sub,eval_mul,← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_self _ _)),
      (hF s hs).2.2.2.2,eval_zero] at this
    linear_combination -this
  set U:=E \ Ag x v π0 with hUd
  have hUE:U ⊆ E:=sdiff_subset
  have hEU:E \ U ⊆ Ag x v π0:=fun s hs => by
    by_contra h; exact (mem_sdiff.1 hs).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hs).1,h⟩)
  obtain ⟨h,eh⟩:Z x U∣d:=Z_dvd (hE.mono hUE) fun s hs => by
    obtain ⟨a,b⟩:=mem_sdiff.1 hs
    have hs0':s∈S0:=by by_contra h; exact b (hout s (mem_sdiff.2 ⟨a,h⟩))
    by_contra hne
    refine b (mem_Ag.2 fun i => mul_left_cancel₀ hne ?_)
    have:=mem_Ag.1 ((hF s0 hs0).2.2.2.1 (mem_insert_of_mem hs0')) i
    rwa [e1,e2,eval_mul,eval_mul,mul_assoc] at this
  have h0:h≠0:=fun e => d0 (by rw [eh,e,mul_zero])
  have dd:d.natDegree=U.card + h.natDegree:=by
    rw [eh,natDegree_mul Z_monic.ne_zero h0,Z_deg]
  have hnn:nrm κ π0 + d.natDegree≤ρ:=by
    obtain ⟨n1,n2⟩:=nrm_le.1 (hn s0 hs0)
    rw [e1,natDegree_mul d0 hR.1.ne_zero] at n1
    have:nrm κ π0≤ρ - d.natDegree:=nrm_le.2 ⟨by omega,fun i => by
      by_cases g0:π0.2 i=0
      · simp [g0]
      · have:=n2 i
        rw [e2,natDegree_mul d0 g0] at this; omega⟩
    omega
  have hann:aeval Θ h * Dl Θ Φ Y π0=0:=by
    refine (Z_unit (x:=x) (S:=U) hU).mul_right_eq_zero.1 ?_
    rw [← hD0 s0 hs0,← mul_assoc,← map_mul,← eh]
    simp only [Dl,e1,e2,map_mul,mul_sub,mul_sum,mul_left_comm]
  refine ⟨π0,U,hUE,h,h0,hR,hEU,hann,⟨⟨l s0,dual_mono (insert_subset
      (mem_sdiff.1 hs0).1 s1) (l1 s0 hs0),fun e => by simpa [e] using l2 s0 hs0,l3 s0 hs0⟩,
      fun m m1 m2 => ?_⟩,le_antisymm (extend fun s hs => ?_) (I_mono fun s hs => ?_),by omega⟩
  · have z:=ker_zero (W:=W) T0 s3.le s4 (decomp l (fun s hs => ⟨l1 s hs,l2 s hs⟩) m1) (by
      rw [map_sub,map_sum,LL,m2,sum_eq_zero,sub_zero]
      intro s hs; rw [map_smul,LL,l3 s hs,smul_zero])
    funext i
    let Ψ:(ι→F) →ₗ[F] F[X]:=LinearMap.mulLeft F (π0.2 i) ∘ₗ P x E -
      LinearMap.mulRight F π0.1 ∘ₗ P x E ∘ₗ LinearMap.mulRight F fun s => v s i
    show Ψ m=0
    rw [sub_eq_zero.1 z,map_sum]
    refine sum_eq_zero fun s hs => ?_
    have sub:=insert_subset (mem_sdiff.1 hs).1 s1
    have k1:=(Submodule.smul_mem _ (c s)⁻¹ (l1 s hs)).1
    have:Ψ ((c s)⁻¹ • l s)=Z x (E \ insert s S0) * cross π0 (π s) i:=by
      show π0.2 i * P x E _ - P x E (fun u => ((c s)⁻¹ • l s) u * v u i) * π0.1=_
      rw [P_sub sub k1,P_sub sub fun u hu => by rw [k1 u hu,zero_mul]]
      simp only [cross,hπ,pg_eq]; ring
    rw [hcr0 s hs,mul_zero,map_smul,smul_eq_zero] at this
    rw [map_smul,this.resolve_left (inv_ne_zero (c0 s hs)),smul_zero]
  · obtain ⟨a,b⟩:=mem_sdiff.1 hs
    obtain ⟨μ,m1,m2,m3,m4⟩:=canon_form (κ:=κ) hWm hU hR h0 hann (hE.mono sdiff_subset) hEU
      (by have:=card_le_card hUE; rw [card_sdiff_of_subset hUE]; omega)
      ((mem_union.1 a).resolve_right fun h => b (hUE h)) fun h => b (mem_sdiff.1 h).1
    exact ⟨μ,dual_mono (insert_subset_insert _ sdiff_subset) m1,m2,by
      have : ∑ s,μ s • W s=0:=by
        ext
        · simpa [Prod.fst_sum,hW] using m3
        · simpa [Prod.snd_sum,hW] using congrArg mk m4
      rw [LL,this]; simp⟩
  · by_cases h:s∈Ag x v π0
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.2 ⟨hs,h⟩)
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
section Prob
lemma amgm {J:Type} [Fintype J] (z:J→ℚ) (hz : ∀ i,0≤z i) {c:ℚ} (hp:0 < Fintype.card J)
    (h : ∑ i,z i≤Fintype.card J * c) : ∏ i,z i≤c ^ Fintype.card J:=by
  set t:=Fintype.card J with ht
  have hq:(0:ℝ) < t:=by exact_mod_cast hp
  have hz' : ∀ i,(0:ℝ)≤z i:=fun i => by exact_mod_cast hz i
  have key:=HPQ2Amgm.amgmExp (fun i => (z i:ℝ)) hz'
  have h3:(∑ i,(z i:ℝ))≤t * c:=by exact_mod_cast h
  have hS:0 ≤ ∑ i,(z i:ℝ):=sum_nonneg fun i _ => hz' i
  have : ∏ i,(z i:ℝ)≤(c:ℝ) ^ t:=by
    refine key.trans ?_
    rw [← ht]
    apply pow_le_pow_left₀ (div_nonneg hS hq.le)
    rwa [div_le_iff₀ hq,mul_comm]
  exact_mod_cast this
open Classical in
lemma Pr_eq_Ex {Ω:Type*} [Fintype Ω] (p:Ω→Prop):Pr p=Ex fun ω => if p ω then 1 else 0:=by
  unfold Pr Ex; rw [sum_boole]
lemma Ex_mono {Ω:Type*} [Fintype Ω] {f g:Ω→ℚ} (h : ∀ ω,f ω≤g ω):Ex f≤Ex g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (by positivity)
lemma Ex_add {Ω:Type*} [Fintype Ω] (f g:Ω→ℚ):Ex (fun ω => f ω + g ω)=Ex f + Ex g:=by
  unfold Ex; rw [sum_add_distrib,add_div]
lemma Ex_const_le {Ω:Type*} [Fintype Ω] {c:ℚ} (hc:0≤c):Ex (fun _:Ω => c)≤c:=by
  unfold Ex
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_assoc]
  exact mul_le_of_le_one_right hc (div_self_le_one _)
lemma Ex_prod {α β:Type*} [Fintype α] [Fintype β] (f:α × β→ℚ) :
    Ex f=Ex fun a => Ex fun b => f (a,b):=by
  unfold Ex
  rw [Fintype.sum_prod_type,← sum_div,Fintype.card_prod,div_div,Nat.cast_mul,mul_comm]
lemma Ex_pi {J:Type} [Fintype J] [DecidableEq J] {O:J→Type} [∀ j,Fintype (O j)]
    (f : ∀ j,O j→ℚ):Ex (fun ω : ∀ j,O j => ∏ j,f j (ω j)) = ∏ j,Ex (f j):=by
  unfold Ex
  rw [prod_div_distrib,prod_univ_sum,Fintype.card_pi,Nat.cast_prod,Fintype.piFinset_univ]
lemma Pr_le_one {Ω:Type*} [Fintype Ω] (p:Ω→Prop):Pr p≤1:=by
  rw [Pr_eq_Ex]
  exact (Ex_mono fun ω => by split_ifs <;> norm_num).trans (Ex_const_le zero_le_one)
lemma Pr_step {α β:Type*} [Fintype α] [Fintype β] (bad:α→Prop) (p:α × β→Prop) {c:ℚ}
    (hc:0≤c) (h : ∀ a,¬ bad a→Pr (fun b => p (a,b))≤c):Pr p≤Pr bad + c:=by
  classical
  rw [Pr_eq_Ex,Pr_eq_Ex bad,Ex_prod]
  refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add le_rfl (Ex_const_le hc)))
  rw [← Pr_eq_Ex fun b => p (a,b)]
  by_cases e:bad a
  · simp only [e,ite_true]; linarith [Pr_le_one fun b => p (a,b)]
  · simpa [e] using h a e
lemma Pr_equiv {α β:Type*} [Fintype α] [Fintype β] (e:α ≃ β) (p:β→Prop) :
    Pr (fun a => p (e a))=Pr p:=by
  classical
  rw [Pr_eq_Ex,Pr_eq_Ex]; unfold Ex
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp fun b => if p b then (1:ℚ) else 0
lemma Pr_bij {α β:Type*} [Fintype α] [Fintype β] {f:α→β} (hf:Function.Bijective f)
    (p:β→Prop):Pr (fun a => p (f a))=Pr p:=Pr_equiv (Equiv.ofBijective f hf) p
open Classical in
lemma prod_mom {J:Type} [Fintype J] [DecidableEq J] {O:J→Type} [∀ j,Fintype (O j)]
    (col : ∀ j,O j→Prop) {ep om:ℚ} (h0:0≤om) (hp:0 < Fintype.card J)
    (h : ∑ j,Pr (col j)≤Fintype.card J * ep) :
    Ex (fun ω : ∀ j,O j => om ^ (univ.filter fun j => ¬ col j (ω j)).card) ≤
      (ep + om) ^ Fintype.card J:=by
  have e : ∀ ω : ∀ j,O j,om ^ (univ.filter fun j => ¬ col j (ω j)).card =
      ∏ j,(fun j o => if col j o then 1 else om) j (ω j):=fun ω => by
    simp [prod_ite]
  simp only [e]
  rw [Ex_pi fun j o => if col j o then (1:ℚ) else om]
  refine amgm _ (fun j => div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (by positivity)) hp ?_
  refine (sum_le_sum (g:=fun j => Pr (col j) + om) fun j _ => ?_).trans ?_
  · rw [Pr_eq_Ex]
    refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add le_rfl (Ex_const_le h0)))
    split_ifs <;> linarith
  · rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]; linarith
end Prob
variable {F R J K C:Type} [Field F] [Fintype R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K]
theorem sep_of [FiniteDimensional F K] {ξ:J→K} {D:ℕ} (hD : ∀ j,D≤(minpoly F (ξ j)).natDegree)
    (hi:Function.Injective fun j => minpoly F (ξ j)):Sep F ξ D:=by
  classical
  intro h h0
  have hI : ∀ j,IsIntegral F (ξ j):=fun j => .of_finite F _
  have : ∏ j∈univ.filter fun j => aeval (ξ j) h=0,minpoly F (ξ j)∣h :=
    Finset.prod_dvd_of_coprime (fun a _ b _ e => (minpoly.irreducible (hI a)).coprime_iff_not_dvd.2
      fun d => e (hi (eq_of_monic_of_associated (minpoly.monic (hI a)) (minpoly.monic (hI b))
        ((minpoly.irreducible (hI a)).associated_of_dvd (minpoly.irreducible (hI b)) d))))
      fun j hj => minpoly.dvd F _ (mem_filter.1 hj).2
  refine le_trans ?_ (natDegree_le_of_dvd this h0)
  rw [natDegree_prod_of_monic _ _ fun j _ => minpoly.monic (hI j),mul_comm]
  exact card_nsmul_le_sum _ _ _ fun j _ => hD j
section Roots
open Classical in
lemma Pr_sub (A:Finset K) (p:K→Prop):Pr (fun ξ:A => p ξ.1)=((A.filter p).card:ℚ) / A.card:=by
  unfold Pr
  rw [Fintype.card_coe]
  congr 2
  refine card_bij (fun a _ => a.1) (fun a h => mem_filter.2 ⟨a.2,(mem_filter.1 h).2⟩)
    (fun _ _ _ _ e => Subtype.ext e) fun b hb => ⟨⟨b,(mem_filter.1 hb).1⟩,by simpa using UniformProbability.mf hb,rfl⟩
open Classical in
lemma roots_le (A:Finset K) {P:K[X]} (hP:P≠0) :
    (A.filter fun a => P.eval a=0).card≤P.natDegree :=
  card_le_degree_of_subset_roots fun a ha => by
    have:=(mem_filter.1 ha).2; simpa [hP] using this
lemma roots_shared (A:J→Finset K) (hA:Pairwise fun j j' => Disjoint (A j) (A j')) {N:ℕ}
    (hN : ∀ j,(A j).card=N) {P:K[X]} (hP:P≠0) {δ:ℕ} (hd:P.natDegree≤δ) :
    ∑ j,Pr (fun ξ:A j => P.eval ξ.1=0)≤δ / (N:ℚ):=by
  classical
  simp only [Pr_sub _ fun a => P.eval a=0,hN,← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have:=(roots_le (univ.biUnion A) hP).trans hd
  rw [filter_biUnion,card_biUnion fun a _ b _ e =>
    disjoint_filter_filter (hA e)] at this
  exact_mod_cast this
lemma Pr_pow [Fintype K] {w:ℕ} {c:Fin w→K} (hc:c≠0) :
    Pr (fun a:K => ∑ t:Fin w,a ^ (t:ℕ) * c t=0)≤((w - 1:ℕ):ℚ) / Fintype.card K:=by
  classical
  obtain ⟨t0,h0⟩:=Function.ne_iff.1 hc
  have hP:(∑ t:Fin w,monomial (t:ℕ) (c t):K[X])≠0:=fun e => h0 (by
    have:=congrArg (·.coeff t0) e
    simpa [coeff_monomial,Finsupp.single_apply,Fin.val_inj] using this)
  have:=(roots_le univ hP).trans (natDegree_sum_le_of_forall_le _ _ (n:=w - 1) fun t _ =>
    (natDegree_monomial_le _).trans (by have:=t.2; omega))
  unfold Pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  convert this using 3
  simp [eval_finsetSum,mul_comm]
end Roots
section Pack
variable {w:ℕ} (e:R→Fin w × C) (be:C→K)
noncomputable def pk (b:R→F[X]) (t:Fin w):K[X] :=
  ∑ i with (e i).1=t,Polynomial.C (be (e i).2) * (b i).map (algebraMap F K)
lemma pk_deg {b:R→F[X]} {δ:ℕ} (h : ∀ i,(b i).natDegree≤δ) (t):(pk e be b t).natDegree≤δ :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (h i))
lemma pk_eval (b:R→F[X]) (ξ a:K) : ∑ i,a ^ ((e i).1:ℕ) * be (e i).2 * aeval ξ (b i) =
    ∑ t:Fin w,a ^ (t:ℕ) * (pk e be b t).eval ξ:=by
  rw [← sum_fiberwise univ fun i => (e i).1]
  refine sum_congr rfl fun t _ => ?_
  rw [pk,eval_finsetSum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2,eval_mul,eval_C,eval_map_algebraMap,mul_assoc]
variable {e be}
lemma pk_ne (he:Function.Injective e) (hb:LinearIndependent F be) {b:R→F[X]} (h:b≠0) :
    ∃ t,pk e be b t≠0:=by
  by_contra! hz
  refine h ?_
  ext i n
  have:=congrArg (·.coeff n) (hz (e i).1)
  simp only [pk,finsetSum_coeff,coeff_C_mul,coeff_map,coeff_zero] at this
  have li:=hb.comp (fun l:{l // (e l).1=(e i).1} => (e l.1).2) fun a b h =>
    Subtype.ext (he (Prod.ext (a.2.trans b.2.symm) h))
  refine Fintype.linearIndependent_iff.1 li (fun l => (b l.1).coeff n) ?_ ⟨i,rfl⟩
  rw [sum_subtype (p:=fun l => (e l).1=(e i).1) _ (by simp)] at this
  rw [← this]
  exact sum_congr rfl fun l _ => by rw [Algebra.smul_def,mul_comm]; rfl
lemma node_two [Fintype K] (A:Finset K) {b:R→F[X]} (t:Fin w) :
    Pr (fun o:A × K => ∑ i,o.2 ^ ((e i).1:ℕ) * be (e i).2 * aeval o.1.1 (b i)=0) ≤
      Pr (fun ξ:A => (pk e be b t).eval ξ.1=0) + ((w - 1:ℕ):ℚ) / Fintype.card K :=
  Pr_step _ _ (by positivity) fun ξ h => by
    simp only [pk_eval]
    exact Pr_pow fun z => h (congrFun z t)
theorem gen_two [Fintype K] (he:Function.Injective e) (hb:LinearIndependent F be)
    (hp:0 < Fintype.card J) (A:J→Finset K) (hA:Pairwise fun j j' => Disjoint (A j) (A j'))
    {N D:ℕ} (hN : ∀ j,(A j).card=N) (hS : ∀ ξ:J→K,(∀ j,ξ j∈A j)→Sep F ξ D) (δmax:ℕ) :
    SGen F (fun (ω : ∀ j,A j × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ ((e i).1:ℕ) * be (e i).2) D δmax 0
      (fun δ om => (δ / (Fintype.card J * N:ℚ) + ((w - 1:ℕ):ℚ) / Fintype.card K + om) ^
        Fintype.card J):=by
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).1.2)).le,fun _ _ _ => by positivity,
    fun δ _ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t,ht⟩:=pk_ne he hb b0
  refine prod_mom (O:=fun j => A j × K)
    (fun j o => ∑ i,o.2 ^ ((e i).1:ℕ) * be (e i).2 * aeval o.1.1 (b i)=0) h0 hp ?_
  refine (sum_le_sum fun j _ => node_two (A j) t).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add,← mul_div_assoc _ (δ:ℚ),
    mul_div_mul_left _ _ (by positivity)]
  exact add_le_add (roots_shared A hA hN ht (pk_deg e be hd t)) le_rfl
lemma kron {H δ:ℕ} (hH:δ < H) {c:Fin w→K[X]} (hd : ∀ t,(c t).natDegree≤δ)
    (hz : ∑ t:Fin w,X ^ (H * t) * c t=0) (i:Fin w):c i=0:=by
  ext j
  by_cases hj:δ < j
  · exact coeff_eq_zero_of_natDegree_lt ((hd i).trans_lt hj)
  have:=congrArg (·.coeff (H * i + j)) hz
  simp only [finsetSum_coeff,coeff_X_pow_mul',coeff_zero] at this
  rw [sum_eq_single i (fun l _ hl => ?_) (by simp)] at this
  · simpa using this
  · split_ifs with c
    · refine coeff_eq_zero_of_natDegree_lt ((hd l).trans_lt ?_)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with g | g
      · have:=Nat.mul_le_mul_left H (Nat.succ_le_of_lt g)
        rw [Nat.mul_succ] at this; omega
      · have:=Nat.mul_le_mul_left H (Nat.succ_le_of_lt g)
        rw [Nat.mul_succ] at this; omega
    · rfl
theorem gen_one (he:Function.Injective e) (hb:LinearIndependent F be)
    (hp:0 < Fintype.card J) (A:J→Finset K) (hA:Pairwise fun j j' => Disjoint (A j) (A j'))
    {N D:ℕ} (hN : ∀ j,(A j).card=N) (hS : ∀ ξ:J→K,(∀ j,ξ j∈A j)→Sep F ξ D)
    {δmax H:ℕ} (hH:δmax < H) :
    SGen F (fun (ω : ∀ j,A j) j => (ω j).1)
      (fun ω j i => ((ω j).1 ^ H) ^ ((e i).1:ℕ) * be (e i).2) D δmax 0
      (fun δ om => ((δ + H * (w - 1):ℕ) / (Fintype.card J * N:ℚ) + om) ^ Fintype.card J):=by
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).2)).le,fun _ _ _ => by positivity,
    fun δ hδ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t,ht⟩:=pk_ne he hb b0
  refine prod_mom (O:=fun j => A j)
    (fun j o => ∑ i,(o.1 ^ H) ^ ((e i).1:ℕ) * be (e i).2 * aeval o.1 (b i)=0) h0 hp ?_
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  refine le_trans (le_of_eq ?_) (roots_shared A hA hN (P := ∑ t:Fin w,X ^ (H * t) * pk e be b t)
    (fun z => ht (kron (by omega) (pk_deg e be hd) z t)) ?_)
  · simp only [pk_eval,eval_finsetSum,eval_mul,eval_pow,eval_X,pow_mul]
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    have:=Nat.mul_le_mul_left H (show (i:ℕ)≤w - 1 by have:=i.2; omega)
    have:=pk_deg e be hd i
    rw [natDegree_X_pow]; omega
lemma Pr_pair {O:Type} [Fintype O] (ev:O→O→Prop) {c:ℚ} (hc:0≤c)
    (h : ∀ o,Pr (ev · o)≤c) {a b:J} (hab:a≠b):Pr (fun ω:J→O => ev (ω a) (ω b))≤c:=by
  rw [← Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.piSplitAt a fun _ => O).symm)]
  refine (Pr_step (fun _ => False) _ hc fun g _ => ?_).trans (by rw [Pr_false (by simp),zero_add])
  simpa [hab.symm] using h (g ⟨b,hab.symm⟩)
theorem gen_iid [Fintype K] (he:Function.Injective e) (hb:LinearIndependent F be)
    (hp:0 < Fintype.card J) (Ks:Finset K) {D:ℕ} (hD : ∀ ξ∈Ks,(minpoly F ξ).natDegree=D)
    (δmax:ℕ) :
    SGen F (fun (ω:J→Ks × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ ((e i).1:ℕ) * be (e i).2) D δmax
      ((Fintype.card J).choose 2 * (D / (Ks.card:ℚ)))
      (fun δ om => (δ / (Ks.card:ℚ) + ((w - 1:ℕ):ℚ) / Fintype.card K + om) ^ Fintype.card J):=by
  classical
  have:Module.Finite F K:=Module.Finite.of_finite
  have rt : ∀ P:K[X],P≠0 → ∀ δ:ℕ,P.natDegree≤δ →
      Pr (fun ξ:Ks => P.eval ξ.1=0)≤δ / (Ks.card:ℚ):=fun P hP δ hd => by
    simpa using roots_shared (J:=Unit) (fun _ => Ks) (Subsingleton.pairwise) (fun _ => rfl) hP hd
  refine ⟨?_,fun _ _ _ => by positivity,fun δ _ b b0 hd om h0 _ => ?_⟩
  · refine (union (powersetCard 2 (univ:Finset J))
      (fun S ω => ∀ a∈S,∀ b∈S,minpoly F (ω a).1.1=minpoly F (ω b).1.1)
      (fun _ => D / (Ks.card:ℚ)) (fun S hS => ?_) _ fun ω h => ?_).trans (by simp)
    · obtain ⟨a,b,hab,rfl⟩:=card_eq_two.1 (mem_powersetCard.1 hS).2
      refine (Pr_mono fun ω h => h a (by simp) b (by simp)).trans (Pr_pair
        (fun o o':Ks × K => minpoly F o.1.1=minpoly F o'.1.1) (by positivity) (fun o => ?_) hab)
      refine (Pr_step (fun ξ:Ks => ((minpoly F o.1.1).map (algebraMap F K)).eval ξ.1=0) _ le_rfl
        fun ξ hξ => (Pr_false fun _ z => hξ ?_).le).trans ?_
      · rw [← show minpoly F ξ.1=_ from z,eval_map_algebraMap,minpoly.aeval]
      · rw [add_zero]
        exact rt _ (Polynomial.map_ne_zero (minpoly.ne_zero (.of_finite F _))) _
          (natDegree_map_le.trans (hD _ o.1.2).le)
    · by_contra hn
      refine h (sep_of (fun j => (hD _ (ω j).1.2).ge) fun a b z => by_contra fun hab => hn
        ⟨{a,b},by simp [card_pair hab],?_⟩)
      have z':minpoly F (ω a).1.1=minpoly F (ω b).1.1:=z
      simp [z']
  obtain ⟨t,ht⟩:=pk_ne he hb b0
  refine prod_mom (O:=fun _ => Ks × K)
    (fun j o => ∑ i,o.2 ^ ((e i).1:ℕ) * be (e i).2 * aeval o.1.1 (b i)=0) h0 hp ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((node_two Ks t).trans
    (add_le_add (rt _ ht _ (pk_deg e be hd t)) le_rfl)) (by positivity)
end Pack
section Trace
variable [Fintype K] {V:Type} [AddCommGroup V] [Fintype V]
open Classical in
noncomputable def cl (K:Type) [Field K] [Algebra F K] [Fintype K] (τ:F →+ V) (lab:J→V)
    (j:J):Finset K:=univ.filter fun ξ => τ (Algebra.trace F K ξ)=lab j
variable {τ:F →+ V} {lab:J→V}
lemma mem_cl {j} {ξ:K}:ξ∈cl K τ lab j↔τ (Algebra.trace F K ξ)=lab j:=by simp [cl]
lemma cl_disj (hl:Function.Injective lab) :
    Pairwise fun j j' => Disjoint (cl K τ lab j) (cl K τ lab j'):=fun _ _ e =>
  disjoint_left.2 fun _ h h' => e (hl ((mem_cl.1 h).symm.trans (mem_cl.1 h')))
lemma cl_card [Finite F] (hτ:Function.Surjective τ) (j) :
    (cl K τ lab j).card=Fintype.card K / Fintype.card V:=by
  classical
  have:Module.Finite F K:=Module.Finite.of_finite
  let f:K →+ V:=τ.comp (Algebra.trace F K).toAddMonoidHom
  have hf:Function.Surjective f:=hτ.comp (Algebra.trace_surjective F K)
  have h1:=card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ) (by simp)
  rw [sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf (lab j)),
    sum_const,card_univ,card_univ,smul_eq_mul] at h1
  rw [h1,Nat.mul_div_cancel_left _ Fintype.card_pos]
  unfold cl; congr
open IntermediateField in
lemma full_of_trace [CharP F 2] {c:ℕ} (hK:finrank F K=2 ^ c) {ξ:K}
    (h:Algebra.trace F K ξ≠0) :
    (minpoly F ξ).natDegree=2 ^ c∧Algebra.trace F K ξ = -(minpoly F ξ).nextCoeff:=by
  have:Module.Finite F K:=Module.Finite.of_finite
  have h1:=trace_eq_finrank_mul_minpoly_nextCoeff F ξ
  have h2:=finrank_mul_finrank F F⟮ξ⟯ K
  rw [adjoin.finrank (.of_finite F ξ),hK] at h2
  obtain ⟨k,-,hk⟩:=(Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h2)
  rcases k with _ | k
  · rw [hk] at h1 h2; simpa using And.intro h2 h1
  · refine absurd ?_ h
    rw [h1,hk,pow_succ,Nat.cast_mul,CharP.cast_eq_zero F 2]; simp
lemma cl_sep [CharP F 2] {c:ℕ} (hK:finrank F K=2 ^ c) (hl:Function.Injective lab)
    (h0 : ∀ j,lab j≠0) (ξ:J→K) (h : ∀ j,ξ j∈cl K τ lab j):Sep F ξ (2 ^ c):=by
  have:Module.Finite F K:=Module.Finite.of_finite
  have k:=fun j => full_of_trace hK (ξ:=ξ j) fun z => h0 j (by rw [← mem_cl.1 (h j),z,map_zero])
  refine sep_of (fun j => (k j).1.ge) fun a b z => hl ?_
  have z':minpoly F (ξ a)=minpoly F (ξ b):=z
  rw [← mem_cl.1 (h a),← mem_cl.1 (h b),(k a).2,(k b).2,z']
variable [Finite F] [CharP F 2] {w c:ℕ} {e:R→Fin w × C} {be:C→K}
theorem gen_two_trace (he:Function.Injective e) (hb:LinearIndependent F be)
    (hp:0 < Fintype.card J) (hK:finrank F K=2 ^ c) (hτ:Function.Surjective τ)
    (hl:Function.Injective lab) (h0 : ∀ j,lab j≠0) (δmax:ℕ) :
    SGen F (fun (ω : ∀ j,cl K τ lab j × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ ((e i).1:ℕ) * be (e i).2) (2 ^ c) δmax 0
      (fun δ om => (δ / (Fintype.card J * (Fintype.card K / Fintype.card V:ℕ):ℚ) +
        ((w - 1:ℕ):ℚ) / Fintype.card K + om) ^ Fintype.card J) :=
  gen_two he hb hp _ (cl_disj hl) (cl_card hτ) (cl_sep hK hl h0) δmax
theorem gen_one_trace (he:Function.Injective e) (hb:LinearIndependent F be)
    (hp:0 < Fintype.card J) (hK:finrank F K=2 ^ c) (hτ:Function.Surjective τ)
    (hl:Function.Injective lab) (h0 : ∀ j,lab j≠0) {δmax H:ℕ} (hH:δmax < H) :
    SGen F (fun (ω : ∀ j,cl K τ lab j) j => (ω j).1)
      (fun ω j i => ((ω j).1 ^ H) ^ ((e i).1:ℕ) * be (e i).2) (2 ^ c) δmax 0
      (fun δ om => ((δ + H * (w - 1):ℕ) /
        (Fintype.card J * (Fintype.card K / Fintype.card V:ℕ):ℚ) + om) ^ Fintype.card J) :=
  gen_one he hb hp _ (cl_disj hl) (cl_card hτ) (cl_sep hK hl h0) hH
end Trace
section Coins
variable {A A' G C':Type} [AddCommGroup A] [Module F A] [AddCommGroup A'] [Module F A']
  [AddCommGroup G] [Module F G]
noncomputable def trc (F:Type) [Field F] [Algebra F K] (g:J→K):(J→K) →ₗ[F] F :=
  ∑ j,Algebra.traceForm F K (g j) ∘ₗ LinearMap.proj j
lemma trc_apply (g a:J→K):trc F g a = ∑ j,Algebra.trace F K (g j * a j):=by
  simp [trc,Algebra.traceForm_apply]
theorem trc_bij [Finite F] [Finite K]:Function.Bijective (trc F:(J→K)→_):=by
  have:Module.Finite F K:=Module.Finite.of_finite
  have h:=((Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)).bijective
  have:=(LinearMap.lsum F (fun _:J => K) F (M:=F)).bijective.comp
    (Function.Bijective.piMap fun _:J => h)
  convert this using 1
  funext g; refine LinearMap.ext fun a => ?_
  simp [trc_apply,LinearMap.BilinForm.toDual_def,Algebra.traceForm_apply]
noncomputable def dot (g:J→F):(J→F) →ₗ[F] F := ∑ j,g j • LinearMap.proj j
lemma dot_apply (g a:J→F):dot g a = ∑ j,g j * a j:=by simp [dot]
theorem dot_bij [Finite F]:Function.Bijective (dot:(J→F)→_):=by
  convert trc_bij (F:=F) (K:=F) (J:=J) using 1
  funext g; refine LinearMap.ext fun a => ?_
  simp [dot_apply,trc_apply]
theorem bij_comp {c:C→A' →ₗ[F] G} (h:Function.Bijective c) (L:A ≃ₗ[F] A') :
    Function.Bijective fun g => c g ∘ₗ L.toLinearMap :=
  (LinearEquiv.congrLeft G F L.symm).bijective.comp h
theorem bij_prod {c:C→A →ₗ[F] G} {c':C'→A' →ₗ[F] G} (h:Function.Bijective c)
    (h':Function.Bijective c'):Function.Bijective fun g:C × C' => (c g.1).coprod (c' g.2) :=
  (LinearMap.coprodEquiv F).bijective.comp (h.prodMap h')
theorem bij_pi {H:Type} {c:C→A →ₗ[F] F} (h:Function.Bijective c) :
    Function.Bijective fun g:H→C => (LinearMap.pi fun l => c (g l):A →ₗ[F] H→F):=by
  refine ⟨fun g g' z => funext fun l => h.1 (LinearMap.ext fun a => ?_),fun γ => ?_⟩
  · exact congrFun (LinearMap.congr_fun z a) l
  · choose g hg using fun l => h.2 (LinearMap.proj l ∘ₗ γ)
    exact ⟨g,by ext a l; simp [hg]⟩
variable {B J2 J3:Type} [AddCommGroup B] [Module F B] [Fintype J2] [DecidableEq J2] [Fintype J3]
  [DecidableEq J3] {η:ℕ}
noncomputable def gam (L:B ≃ₗ[F] (J2→K)) (g:Fin η→((J→K) × (J2→K)) × (J3→F)) :
    (((J→K) × B) × (J3→F)) →ₗ[F] (Fin η→F) :=
  LinearMap.pi fun l => ((trc F (g l).1.1).coprod (trc F (g l).1.2 ∘ₗ L.toLinearMap)).coprod (dot (g l).2)
theorem gam_apply (L:B ≃ₗ[F] (J2→K)) (g:Fin η→((J→K) × (J2→K)) × (J3→F)) (a) (l) :
    gam L g a l = ∑ j,Algebra.trace F K ((g l).1.1 j * a.1.1 j) +
      ∑ j,Algebra.trace F K ((g l).1.2 j * L a.1.2 j) + ∑ j,(g l).2 j * a.2 j:=by
  simp [gam,trc_apply,dot_apply]
theorem gam_bij [Finite F] [Finite K] (L:B ≃ₗ[F] (J2→K)) :
    Function.Bijective (gam (J:=J) (J3:=J3) (η:=η) L) :=
  by
  have:=bij_pi (H:=Fin η) (bij_prod (bij_prod (trc_bij (F:=F) (J:=J) (K:=K))
    (bij_comp trc_bij L)) (dot_bij (F:=F) (J:=J3)))
  exact this
theorem Pr_gam [Fintype F] [Fintype K] [Finite B] (L:B ≃ₗ[F] (J2→K))
    (p:((((J→K) × B) × (J3→F)) →ₗ[F] (Fin η→F))→Prop) :
    Pr (fun g => p (gam L g))=Pr p:=Pr_bij (gam_bij L) p
end Coins
lemma Ex_bij {α β:Type*} [Fintype α] [Fintype β] {f:α→β} (hf:Function.Bijective f)
    (g:β→ℚ):Ex (fun a => g (f a))=Ex g:=by
  unfold Ex; rw [Fintype.card_of_bijective hf,hf.sum_comp]
theorem SGen.transfer {Ω Ω':Type} [Fintype Ω] [Fintype Ω'] {ξ:Ω→J→K} {φ:Ω→J→R→K}
    {D δmax:ℕ} {e0 e0':ℚ} {Em Em':ℕ→ℚ→ℚ} (h:SGen F ξ φ D δmax e0 Em) {f:Ω'→Ω}
    (hf:Function.Bijective f) (h0:e0≤e0') (h1 : ∀ δ om,0≤om→0≤Em' δ om)
    (h2 : ∀ δ≤δmax,∀ om,0≤om→ om≤1→Em δ om≤Em' δ om) :
    SGen F (fun ω => ξ (f ω)) (fun ω => φ (f ω)) D δmax e0' Em' :=
  ⟨(Pr_bij hf fun ω => ¬ Sep F (ξ ω) D).le.trans (h.sep.trans h0),h1,fun δ a b c d om e g =>
    (Ex_bij hf fun ω => om ^ miss (ξ ω) (φ ω) b).le.trans ((h.mom δ a b c d om e g).trans (h2 δ a om e g))⟩
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F R J K:Type} [Field F] [Fintype R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K]
def Ecal (N:J→ℕ) (δ:ℕ) (c:ℚ):ℚ :=
  ((δ + c * ∑ j,(N j:ℚ)) / Fintype.card J) ^ Fintype.card J / ∏ j,(N j:ℚ)
lemma Ecal_nonneg (N:J→ℕ) (δ:ℕ) {c:ℚ} (hc:0≤c):0≤Ecal N δ c:=by
  unfold Ecal; positivity
lemma Ecal_mono (N:J→ℕ) {δ δ':ℕ} (h:δ≤δ') {c c':ℚ} (hc:0≤c) (h':c≤c') :
    Ecal N δ c≤Ecal N δ' c':=by
  unfold Ecal; gcongr
lemma Ecal_const {N:ℕ} (hN:0 < N) (hp:0 < Fintype.card J) (δ:ℕ) (c:ℚ) :
    Ecal (fun _:J => N) δ c=(δ / (Fintype.card J * N:ℚ) + c) ^ Fintype.card J:=by
  unfold Ecal
  rw [prod_const,sum_const,card_univ,← div_pow,nsmul_eq_mul]
  congr 1; field_simp
lemma prod_Ecal (N r:J→ℕ) (hN : ∀ j,0 < N j) (hp:0 < Fintype.card J) {δ:ℕ}
    (hr : ∑ j,r j≤δ) {c:ℚ} (hc:0≤c) : ∏ j,((r j:ℚ) / N j + c)≤Ecal N δ c:=by
  rw [prod_congr rfl (g:=fun j => (r j + c * N j) / N j) fun j _ => by
    have:=hN j; field_simp,prod_div_distrib]
  refine div_le_div_of_nonneg_right (amgm _ (fun _ => by positivity) hp ?_) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity),sum_add_distrib,← mul_sum]
  gcongr; exact_mod_cast hr
open Classical in
lemma prod_mom' {O:J→Type} [∀ j,Fintype (O j)] (col : ∀ j,O j→Prop) {om:ℚ} (h0:0≤om)
    (z:J→ℚ) (h : ∀ j,Pr (col j) + om≤z j) :
    Ex (fun ω : ∀ j,O j => om ^ (univ.filter fun j => ¬ col j (ω j)).card) ≤ ∏ j,z j:=by
  have e : ∀ ω : ∀ j,O j,om ^ (univ.filter fun j => ¬ col j (ω j)).card =
      ∏ j,(fun j o => if col j o then 1 else om) j (ω j):=fun ω => by
    simp [prod_ite]
  simp only [e]
  rw [Ex_pi fun j o => if col j o then (1:ℚ) else om]
  refine prod_le_prod₀ (fun j _ => div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (by positivity)) fun j _ => le_trans ?_ (h j)
  rw [Pr_eq_Ex]
  refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add le_rfl (Ex_const_le h0)))
  split_ifs <;> linarith
open Classical in
lemma roots_sum (A:J→Finset K) (hA:Pairwise fun j j' => Disjoint (A j) (A j'))
    {P:K[X]} (hP:P≠0) : ∑ j,((A j).filter fun a => P.eval a=0).card≤P.natDegree:=by
  have:=roots_le (univ.biUnion A) hP
  rwa [filter_biUnion,card_biUnion fun a _ b _ e => disjoint_filter_filter (hA e)] at this
variable {w:ℕ} {e:R→ℕ} {be:R→K}
lemma pk_ne' (he : ∀ i,e i < w) (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1)
    {b:R→F[X]} (h:b≠0) : ∃ t,pk (fun i => ((⟨e i,he i⟩:Fin w),i)) be b t≠0:=by
  by_contra! hz
  refine h ?_
  ext i n
  have:=congrArg (·.coeff n) (hz ⟨e i,he i⟩)
  simp only [pk,finsetSum_coeff,coeff_C_mul,coeff_map,coeff_zero] at this
  refine Fintype.linearIndependent_iff.1 (hb (e i)) (fun l => (b l.1).coeff n) ?_ ⟨i,rfl⟩
  rw [sum_subtype (p:=fun l => e l=e i) _ (by simp)] at this
  rw [← this]
  exact sum_congr rfl fun l _ => by rw [Algebra.smul_def,mul_comm]
theorem gen_two' [Fintype K] (he : ∀ i,e i < w)
    (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1)
    (hp:0 < Fintype.card J) (A:J→Finset K) (hA:Pairwise fun j j' => Disjoint (A j) (A j'))
    (hN : ∀ j,0 < (A j).card) {D:ℕ} (hS : ∀ ξ:J→K,(∀ j,ξ j∈A j)→Sep F ξ D) (δmax:ℕ) :
    SGen F (fun (ω : ∀ j,A j × K) j => (ω j).1.1) (fun ω j i => (ω j).2 ^ e i * be i) D δmax 0
      (fun δ om => Ecal (fun j => (A j).card) δ (((w - 1:ℕ):ℚ) / Fintype.card K + om)):=by
  classical
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).1.2)).le,
    fun _ _ _ => Ecal_nonneg _ _ (by positivity),fun δ _ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t,ht⟩:=pk_ne' he hb b0
  refine (prod_mom' (O:=fun j => A j × K)
    (fun j o => ∑ i,o.2 ^ e i * be i * aeval o.1.1 (b i)=0) h0 _ fun j => ?_).trans
    (prod_Ecal _ _ hN hp ((roots_sum A hA ht).trans (pk_deg _ _ hd t)) (by positivity))
  have:=node_two (e:=fun i => ((⟨e i,he i⟩:Fin w),i)) (be:=be) (b:=b) (A j) t
  rw [Pr_sub _ fun a => (pk _ be b t).eval a=0] at this
  rw [← add_assoc]
  exact add_le_add this le_rfl
theorem gen_one' (he : ∀ i,e i < w)
    (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1)
    (hp:0 < Fintype.card J) (A:J→Finset K) (hA:Pairwise fun j j' => Disjoint (A j) (A j'))
    (hN : ∀ j,0 < (A j).card) {D:ℕ} (hS : ∀ ξ:J→K,(∀ j,ξ j∈A j)→Sep F ξ D)
    {δmax H:ℕ} (hH:δmax < H) :
    SGen F (fun (ω : ∀ j,A j) j => (ω j).1) (fun ω j i => ((ω j).1 ^ H) ^ e i * be i) D δmax 0
      (fun δ om => Ecal (fun j => (A j).card) (δ + H * (w - 1)) om):=by
  classical
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).2)).le,
    fun _ _ h => Ecal_nonneg _ _ h,fun δ hδ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t,ht⟩:=pk_ne' he hb b0
  set e':=fun i => ((⟨e i,he i⟩:Fin w),i) with he'
  refine (prod_mom' (O:=fun j => A j)
    (fun j o => ∑ i,(o.1 ^ H) ^ e i * be i * aeval o.1 (b i)=0) h0 _ fun j => ?_).trans
    (prod_Ecal _ _ hN hp ((roots_sum A hA (P := ∑ t:Fin w,X ^ (H * t) * pk e' be b t)
      fun z => ht (kron (by omega) (pk_deg e' be hd) z t)).trans ?_) h0)
  · rw [← Pr_sub]
    refine add_le_add (Pr_mono fun o h => ?_) le_rfl
    have:=pk_eval e' be b o.1 (o.1 ^ H)
    simp only [eval_finsetSum,eval_mul,eval_pow,eval_X,pow_mul,← this]
    exact h
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    have:=Nat.mul_le_mul_left H (show (i:ℕ)≤w - 1 by have:=i.2; omega)
    have:=pk_deg e' be hd i
    rw [natDegree_X_pow]; omega
variable [Fintype K]
theorem sep_of_stable {A:J→Finset K} (hA:Pairwise fun j j' => Disjoint (A j) (A j')) {D:ℕ}
    (hD : ∀ j,∀ ξ∈A j,D≤(minpoly F ξ).natDegree)
    (hG : ∀ j,∀ σ:K ≃ₐ[F] K,∀ ξ∈A j,σ ξ∈A j) (ξ:J→K) (h : ∀ j,ξ j∈A j) :
    Sep F ξ D:=by
  have:Module.Finite F K:=Module.Finite.of_finite
  refine sep_of (fun j => hD j _ (h j)) fun a b z => by_contra fun hab => ?_
  obtain ⟨σ,hσ⟩:=IsConjRoot.exists_algEquiv (show IsConjRoot F (ξ a) (ξ b) from z)
  exact disjoint_left.1 (hA hab) (h a) (hσ ▸ hG b σ _ (h b))
open Classical in
noncomputable def tcl (K:Type) [Field K] [Algebra F K] [Fintype K] (Cs:Finset F):Finset K :=
  univ.filter fun ξ => Algebra.trace F K ξ∈Cs
lemma mem_tcl {Cs:Finset F} {ξ:K}:ξ∈tcl K Cs↔Algebra.trace F K ξ∈Cs:=by simp [tcl]
variable [Fintype F]
lemma tcl_card (Cs:Finset F) :
    (tcl K Cs).card=Cs.card * (Fintype.card K / Fintype.card F):=by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Algebra.trace F K) (t:=Cs) fun _ h => mem_tcl.1 h,
    ← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun y hy => ?_
  rw [← cl_card (K:=K) (τ:=AddMonoidHom.id F) (lab:=fun _:Unit => y)
    Function.surjective_id ()]
  congr 1; ext ξ
  simp only [mem_filter,mem_tcl,mem_cl,AddMonoidHom.id_apply]
  exact ⟨fun h => h.2,fun h => ⟨h ▸ hy,h⟩⟩
lemma tcl_pos {Cs:Finset F} (h:Cs.Nonempty):0 < (tcl K Cs).card:=by
  have:Module.Finite F K:=Module.Finite.of_finite
  obtain ⟨y,hy⟩:=h
  obtain ⟨ξ,rfl⟩:=Algebra.trace_surjective F K y
  exact card_pos.2 ⟨ξ,mem_tcl.2 hy⟩
variable {Cs:J→Finset F} [CharP F 2] {c:ℕ}
lemma tcl_disj (hC:Pairwise fun j j' => Disjoint (Cs j) (Cs j')) :
    Pairwise fun j j' => Disjoint (tcl K (Cs j)) (tcl K (Cs j')):=fun _ _ e =>
  disjoint_left.2 fun _ h h' => disjoint_left.1 (hC e) (mem_tcl.1 h) (mem_tcl.1 h')
lemma tcl_sep (hK:finrank F K=2 ^ c) (hC:Pairwise fun j j' => Disjoint (Cs j) (Cs j'))
    (h0 : ∀ j,0∉Cs j) (ξ:J→K) (h : ∀ j,ξ j∈tcl K (Cs j)):Sep F ξ (2 ^ c):=by
  have:Module.Finite F K:=Module.Finite.of_finite
  have k:=fun j => full_of_trace hK (ξ:=ξ j) fun z => h0 j (z ▸ mem_tcl.1 (h j))
  refine sep_of (fun j => (k j).1.ge) fun a b z => by_contra fun hab => ?_
  have z':minpoly F (ξ a)=minpoly F (ξ b):=z
  refine disjoint_left.1 (hC hab) (mem_tcl.1 (h a)) ?_
  rw [(k a).2,z',← (k b).2]; exact mem_tcl.1 (h b)
theorem gen_two_tcl (he : ∀ i,e i < w)
    (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1)
    (hp:0 < Fintype.card J) (hK:finrank F K=2 ^ c)
    (hC:Pairwise fun j j' => Disjoint (Cs j) (Cs j')) (h0 : ∀ j,0∉Cs j)
    (h1 : ∀ j,(Cs j).Nonempty) (δmax:ℕ) :
    SGen F (fun (ω : ∀ j,tcl K (Cs j) × K) j => (ω j).1.1) (fun ω j i => (ω j).2 ^ e i * be i)
      (2 ^ c) δmax 0
      (fun δ om => Ecal (fun j => (Cs j).card * (Fintype.card K / Fintype.card F)) δ
        (((w - 1:ℕ):ℚ) / Fintype.card K + om)):=by
  simpa only [tcl_card] using gen_two' he hb hp (fun j => tcl K (Cs j)) (tcl_disj hC)
    (fun j => tcl_pos (h1 j)) (tcl_sep hK hC h0) δmax
theorem gen_one_tcl (he : ∀ i,e i < w)
    (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1)
    (hp:0 < Fintype.card J) (hK:finrank F K=2 ^ c)
    (hC:Pairwise fun j j' => Disjoint (Cs j) (Cs j')) (h0 : ∀ j,0∉Cs j)
    (h1 : ∀ j,(Cs j).Nonempty) {δmax H:ℕ} (hH:δmax < H) :
    SGen F (fun (ω : ∀ j,tcl K (Cs j)) j => (ω j).1) (fun ω j i => ((ω j).1 ^ H) ^ e i * be i)
      (2 ^ c) δmax 0
      (fun δ om => Ecal (fun j => (Cs j).card * (Fintype.card K / Fintype.card F))
        (δ + H * (w - 1)) om):=by
  simpa only [tcl_card] using gen_one' he hb hp (fun j => tcl K (Cs j)) (tcl_disj hC)
    (fun j => tcl_pos (h1 j)) (tcl_sep hK hC h0) hH
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R J K:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]
def Kth (F:Type) [Field F] [Algebra F K] (ξ:K) (φ:R→K) (y:K):Submodule F[X] (PG F R) where
  carrier:={π | Fit ξ φ y π}
  zero_mem':=by simp [Fit]
  add_mem':=fun {a b} ha hb => by
    have ha:Fit ξ φ y a:=ha
    have hb:Fit ξ φ y b:=hb
    simp only [Set.mem_ofPred_eq,Fit,Prod.snd_add,Pi.add_apply,map_add,mul_add,sum_add_distrib,
      Prod.fst_add] at *
    rw [ha,hb]
  smul_mem':=fun c a ha => by
    have ha:Fit ξ φ y a:=ha
    simp only [Set.mem_ofPred_eq,Fit,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,map_mul,Prod.smul_fst,
      mul_left_comm _ (aeval ξ c),← mul_sum] at *
    rw [ha]
lemma mem_Kth {ξ:K} {φ:R→K} {y:K} {π:PG F R}:π∈Kth F ξ φ y↔Fit ξ φ y π:=Iff.rfl
noncomputable def KK (N:Submodule F[X] (PG F R)) (ξ:J→K) (φ:J→R→K) (y:J→K):Submodule F[X] (PG F R) :=
  N ⊓ ⨅ j,Kth F (ξ j) (φ j) (y j)
lemma mem_KK {N:Submodule F[X] (PG F R)} {ξ:J→K} {φ:J→R→K} {y:J→K} {π:PG F R} :
    π∈KK N ξ φ y↔π∈N ∧ ∀ j,Fit (ξ j) (φ j) (y j) π:=by simp [KK,mem_Kth]
variable (x:ι→F) (v:ι→R→F) (κ:ℕ) (T:Finset ι)
noncomputable def Lv (N:Submodule F[X] (PG F R)) (j:ℕ):Submodule F (PG F R):=Vs x v κ T j ⊓ N.restrictScalars F
noncomputable def dl (N:Submodule F[X] (PG F R)) (j:ℕ):ℕ:=finrank F (Lv x v κ T N j)
def Rk2 (U:Submodule F (PG F R)):Prop := ∃ a∈U,∃ b∈U,cross a b≠0
def SpT (m ρ:ℕ) (ξ:J→K) (φ:J→R→K):Prop :=
  ∃ y,Rk2 (Lv x v κ T (KK ⊤ ξ φ y) m)∧m≤dl x v κ T (KK ⊤ ξ φ y) m + ρ
def EndEv (m:ℕ) (N:Submodule F[X] (PG F R)) (e:ℕ) (ξ:J→K) (φ:J→R→K):Prop :=
  ∃ y j1 j2,j1≤j2∧j2≤m∧Lv x v κ T (KK N ξ φ y) j1 ≠ ⊥ ∧ Rk2 (Lv x v κ T (KK N ξ φ y) j2) ∧
    dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + j1 + j2≤2 * dl x v κ T (KK N ξ φ y) m + 2 * m + e
def cS (q l m:ℕ):ℚ:=(l + 1) * (1 + (m + 1).choose 2) * ((q:ℚ) / (q - 1)) ^ (l + 2)
end SampledLists
end
