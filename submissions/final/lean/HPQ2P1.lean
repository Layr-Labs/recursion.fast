import HPQ2Levels
import HPQ2Samples
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PicardGroup
attribute [local instance high] Module.Flat.self
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
attribute [local instance high] kfix_normal_of_finite
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
section
variable {B:Type} [Field B] {W:Type} [Fintype W]
  {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
lemma aeval_lsmul (f:B[X]) (v:R):aeval (Algebra.lsmul B B R (X:B[X])) f v=f • v:=by
  rw [aeval_algHom_apply,aeval_X_left_apply]; rfl
lemma defect_apply (ψ:W→R) (v:R) (φ:Vec B W):defect ψ v φ = ∑ i,φ.2 i • ψ i - φ.1 • v:=rfl
variable [Finite R]
lemma min_monic:(minpoly B (Algebra.lsmul B B R (X:B[X]))).Monic :=
  have:Module.Finite B R:=Module.Finite.of_finite
  minpoly.monic (LinearMap.isIntegral _)
lemma min_smul (v:R):minpoly B (Algebra.lsmul B B R (X:B[X])) • v=0:=by
  rw [← aeval_lsmul,minpoly.aeval]; rfl
theorem gap_iff {c:ℕ}:Gap B R c ↔ ∀ G:B[X],G≠0→G.natDegree < c → ∀ v:R,G • v=0→v=0:=by
  constructor
  · intro h G hG hd v hv
    have:IsCoprime G (minpoly B (Algebra.lsmul B B R (X:B[X]))) :=
      isCoprime_of_irreducible_dvd (by simp [hG]) fun p hp h1 h2 =>
        absurd ((h p hp h2).trans (natDegree_le_of_dvd h1 hG)) (by lia)
    obtain ⟨a,b,e⟩:=this
    rw [← one_smul B[X] v,← e,add_smul,mul_smul,mul_smul,hv,min_smul]; simp
  · rintro h p hp ⟨q,e⟩
    by_contra hc
    have hm:=(min_monic (B:=B) (R:=R)).ne_zero
    have hq:q≠0:=by rintro rfl; simp [e] at hm
    have:aeval (Algebra.lsmul B B R (X:B[X])) q=0:=by
      ext v
      rw [aeval_lsmul]
      exact h p hp.ne_zero (by lia) _ (by rw [← mul_smul,← e,min_smul])
    have h1:=natDegree_le_of_dvd (minpoly.dvd B _ this) hq
    rw [e,natDegree_mul hp.ne_zero hq] at h1
    have:=hp.natDegree_pos
    lia
lemma Gap.mono {c c':ℕ} (h:Gap B R c) (hc:c'≤c):Gap B R c':=fun p hp hd => hc.trans (h p hp hd)
lemma Gap.prod {R':Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
    [Finite R'] {c:ℕ} (h:Gap B R c) (h':Gap B R' c):Gap B (R × R') c :=
  gap_iff.2 fun G hG hd v hv => Prod.ext (gap_iff.1 h G hG hd _ (congrArg Prod.fst hv))
    (gap_iff.1 h' G hG hd _ (congrArg Prod.snd hv))
lemma ord_le {v:R} {G:B[X]} (hG:G≠0) (h:G • v=0):ord B v≤G.natDegree :=
  Nat.sInf_le ⟨G * C G.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv hG,by rw [mul_comm,mul_smul,h,smul_zero],
    natDegree_mul_leadingCoeff_inv _ hG⟩
lemma ord_spec (v:R) : ∃ G:B[X],G.Monic∧G • v=0∧G.natDegree=ord B v ∧
    ∀ f:B[X],f • v=0→G∣f:=by
  obtain ⟨G,h1,h2,h3⟩:ord B v∈{m | ∃ G:B[X],G.Monic∧G • v=0∧G.natDegree=m} :=
    Nat.sInf_mem ⟨_,_,min_monic,min_smul v,rfl⟩
  refine ⟨G,h1,h2,h3,fun f hf => ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd h1]
  by_contra h0
  have e:(f %ₘ G) • v=0:=by
    have:=modByMonic_add_div f G
    rw [← this,add_smul,mul_comm,mul_smul,h2,smul_zero,add_zero] at hf
    exact hf
  have:=ord_le h0 e
  have:=natDegree_lt_natDegree h0 (degree_modByMonic_lt f h1)
  lia
lemma ord_eq_zero {v:R}:ord B v=0↔v=0:=by
  constructor
  · intro h
    obtain ⟨G,h1,h2,h3,-⟩:=ord_spec (B:=B) v
    rw [h,h1.natDegree_eq_zero] at h3
    simpa [h3] using h2
  · rintro rfl
    exact Nat.le_zero.1 ((ord_le (G:=1) one_ne_zero (by simp)).trans (by simp))
lemma Gap.le_ord {c:ℕ} (h:Gap B R c) {v:R} (hv:v≠0):c≤ord B v:=by
  obtain ⟨G,h1,h2,h3,-⟩:=ord_spec (B:=B) v
  by_contra hc
  exact hv (gap_iff.1 h G h1.ne_zero (by lia) v h2)
lemma ord_comb_le (f f':B[X]) (v v':R):ord B (f • v + f' • v')≤ord B v + ord B v':=by
  obtain ⟨G,h1,h2,h3,-⟩:=ord_spec (B:=B) v
  obtain ⟨G',h1',h2',h3',-⟩:=ord_spec (B:=B) v'
  rw [← h3,← h3',← h1.natDegree_mul h1']
  refine ord_le (h1.mul h1').ne_zero ?_
  rw [smul_add,smul_comm _ f,smul_comm _ f',mul_smul G G' v',h2',mul_comm,mul_smul,h2]; simp
lemma ord_map_le {R':Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
    [Finite R'] (L:R →ₗ[B[X]] R') (v:R):ord B (L v)≤ord B v:=by
  obtain ⟨G,h1,h2,h3,-⟩:=ord_spec (B:=B) v
  exact h3 ▸ ord_le h1.ne_zero (by rw [← map_smul,h2,map_zero])
lemma unit_of_inj {Z:B[X]} (h : ∀ v:R,Z • v=0→v=0):IsUnit (algebraMap B[X] (End B[X] R) Z):=by
  rw [Module.End.isUnit_iff]
  have:Function.Injective (algebraMap B[X] (End B[X] R) Z):=(injective_iff_map_eq_zero _).2 h
  exact ⟨this,Finite.injective_iff_surjective.1 this⟩
lemma smul_inv {Z:B[X]} (h : ∀ v:R,Z • v=0→v=0) (v:R):Z • inv Z v=v :=
  congrArg (fun f:End B[X] R => f v) (Ring.mul_inverse_cancel _ (unit_of_inj h))
lemma inv_smul {Z:B[X]} (h : ∀ v:R,Z • v=0→v=0) (v:R):inv Z (Z • v)=v:=by
  rw [map_smul,smul_inv h]
lemma Gap.lin (h:Gap B R 2) (a:B) (v:R) (e:(X - C a:B[X]) • v=0):v=0 :=
  gap_iff.1 h _ (X_sub_C_ne_zero a) (by simp) v e
lemma Gap.lin' (h:Gap B R 2) (a:B) (v:R) (e:(C a - X:B[X]) • v=0):v=0 :=
  h.lin a v (by rw [← neg_sub,neg_smul,e,neg_zero])
lemma Gap.Z {ι:Type} (h:Gap B R 2) (x:ι→B) (S:Finset ι) (v:R) (e:Z x S • v=0):v=0:=by
  induction S using Finset.induction_on generalizing v with
  | empty => simpa [ProjQuotientTest.Z] using e
  | insert p S hp ih =>
    rw [ProjQuotientTest.Z,prod_insert hp,mul_smul] at e
    exact ih v (h.lin _ _ e)
end
lemma Pr_cast {Ω:Type} [Fintype Ω] (E:Ω→Prop):Pr E=(UniformProbability.Pr E:ℚ):=by
  unfold Pr UniformProbability.Pr; push_cast; congr
lemma Ex_cast {Ω:Type} [Fintype Ω] (f:Ω→ℚ):Ex (fun o => (f o:ℝ))=(SampledLists.Ex f:ℚ):=by
  unfold Ex SampledLists.Ex; push_cast; rfl
variable {B W ι:Type} [Field B] [Fintype W] [Fintype ι] {d:ℕ} {x:ι→B} {U:ι→W→B}
lemma mem_Lev {S:Finset ι} {j:ℕ} {φ:Vec B W}:φ∈Lev d x U S j ↔
    φ.1.degree < j∧(∀ i,(φ.2 i).degree < (d + j:ℕ)) ∧ ∀ p∈S,Fits x U φ p:=Iff.rfl
lemma Lev_eq (S:Finset ι) (j:ℕ):Lev d x U S j=SampledLists.Vs x U d S j:=by
  ext φ
  rw [mem_Lev,degree_lt_iff_coeff_zero]
  simp only [degree_lt_iff_coeff_zero]
  rfl
lemma Z_eq (S:Finset ι):Z x S=PinProtocolCounts.Z x S:=rfl
lemma Tr_eq (S:Finset ι):Tr x S=PinProtocolCounts.Tr x S:=rfl
lemma nrm_eq (φ:Vec B W):nrm d φ=PinProtocolCounts.nrm d φ:=rfl
lemma miss_eq (As:ℕ) (φ:Vec B W):miss x U As φ=PinProtocolCounts.uu x U As φ:=by
  unfold miss PinProtocolCounts.uu PinProtocolCounts.Ag Fits; congr
lemma bvec_eq (T:Finset ι) (a b:Vec B W):bvec x T a b=SampledLists.beta x T b a:=by
  funext i; simp [bvec,SampledLists.beta,PinProtocolCounts.cross,Z_eq,mul_comm]
lemma isFrac_iff {φ:Vec B W}:IsFrac φ↔PinProtocolCounts.Red φ:=by
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨g,φ',h3,h4,h5⟩:=PinProtocolCounts.reduce φ h1.ne_zero
    have hg:g=1:=by
      have hm:g.Monic:=h3.1.of_mul_monic_left (by rw [mul_comm,← h4]; exact h1)
      exact hm.eq_one_of_isUnit (h2 g ⟨_,h4⟩ fun i => ⟨_,h5 i⟩)
    have:φ=φ':=Prod.ext (by simp [h4,hg]) (funext fun i => by simp [h5,hg])
    exact this ▸ h3
  · rintro ⟨h1,a,b,e⟩
    exact ⟨h1,fun g h2 h3 => isUnit_of_dvd_one
      (e ▸ dvd_add (h2.mul_left _) (dvd_sum fun i _ => (h3 i).mul_left _))⟩
lemma indep_of_cross {a b:Vec B W} (h:PinProtocolCounts.cross a b≠0):LinearIndependent B[X] ![a,b]:=by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e1:s * a.1 + t * b.1=0:=congrArg Prod.fst e
  have e2 : ∀ i,s * a.2 i + t * b.2 i=0:=fun i => congrFun (congrArg Prod.snd e) i
  obtain ⟨i,hi⟩:=Function.ne_iff.1 h
  have hi:a.2 i * b.1 - b.2 i * a.1≠0:=hi
  exact ⟨(mul_eq_zero.1 (show s * (a.2 i * b.1 - b.2 i * a.1)=0 by
      linear_combination b.1 * e2 i - b.2 i * e1)).resolve_right hi,
    (mul_eq_zero.1 (show t * (a.2 i * b.1 - b.2 i * a.1)=0 by
      linear_combination a.2 i * e1 - a.1 * e2 i)).resolve_right hi⟩
lemma cross_of_indep {a b:Vec B W} (ha:a.1=0→a=0) (h:LinearIndependent B[X] ![a,b]) :
    PinProtocolCounts.cross a b≠0:=by
  intro e
  rw [LinearIndependent.pair_iff] at h
  have:=(h b.1 (-a.1) (Prod.ext (by simp [mul_comm]) (funext fun i => by
    have:a.2 i * b.1 - b.2 i * a.1=0:=congrFun e i
    simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Prod.snd_zero,
      Pi.zero_apply]
    linear_combination this))).2
  have h0:=ha (neg_eq_zero.1 this)
  exact one_ne_zero (h 1 0 (by simp [h0])).1
lemma Lev_det {T:Finset ι} (hT:Tr x T) {j:ℕ} (hc:d + j≤(Finset.card T)) {φ:Vec B W} (h:φ∈Lev d x U T j)
    (e:φ.1=0):φ=0:=SampledLists.Vs_det hT hc (Lev_eq (d:=d) (x:=x) (U:=U) T j ▸ h) e
lemma rank2_iff {T:Finset ι} (hT:Tr x T) {j:ℕ} (hc:d + j≤(Finset.card T)) {𝒦:Submodule B (Vec B W)}
    (h:𝒦≤Lev d x U T j):Rank2 𝒦↔SampledLists.Rk2 𝒦 :=
  ⟨fun ⟨a,ha,b,hb,e⟩ => ⟨a,ha,b,hb,cross_of_indep (Lev_det hT hc (h ha)) e⟩,
    fun ⟨a,ha,b,hb,e⟩ => ⟨a,ha,b,hb,indep_of_cross e⟩⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
namespace PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
set_option linter.unusedSectionVars false
def wt (n:ℕ) (Q:ℚ) (t0 σ u0:ℕ):ℚ := ∑ u∈Ico u0 (t0 - σ),(n.choose u:ℚ) / Q ^ (σ + u)
def cls (t0:ℕ):Finset (ℕ × ℕ):=(range t0 ×ˢ range t0).filter fun c => c.1 + c.2 < t0
def sumH (q n κ a t0:ℕ) (Hv:ℕ→ℕ→Bool):ℚ :=
  ∑ c∈cls t0,Nm q n κ a c.1 c.2 * if Hv c.1 c.2 then 1 else 0
def sumL (q n κ a t0:ℕ) (Q:ℚ) (Hv:ℕ→ℕ→Bool):ℚ :=
  ∑ c∈cls t0,Nm q n κ a c.1 c.2 * if Hv c.1 c.2 then 0 else wt n Q t0 c.1 c.2
def sumS (q n κ t0:ℕ) (Q:ℚ):ℚ :=
  ∑ ρ∈range t0,(n.choose (κ + ρ):ℚ) * ((n:ℚ) ^ 2 / 2 * q ^ (2 * ρ) / Q ^ ρ)
def epsPin (q n κ a t0:ℕ) (Q:ℚ) (Hv:ℕ→ℕ→Bool) (w0 al pc ps:ℚ):ℚ :=
  sumH q n κ a t0 Hv ^ 2 / 2 * pc + (sumL q n κ a t0 Q Hv ^ 2 * pc / w0 ^ 2 + sumS q n κ t0 Q * ps / al)
def epsGam (n κ a t0 D':ℕ) (Q w0 al:ℚ):ℚ :=
  (n.choose κ:ℚ) * n.choose t0 / Q ^ t0 / a.choose κ + (al + (2 * w0 + wt n Q t0 0 0 / Q ^ D'))
lemma wt_nonneg (n:ℕ) {Q:ℚ} (hQ:0≤Q) (t0 σ u:ℕ):0≤wt n Q t0 σ u :=
  sum_nonneg fun _ _ => by positivity
lemma wt_le (n:ℕ) {Q:ℚ} (hQ:1≤Q) (t0 σ u:ℕ):wt n Q t0 σ u≤wt n Q t0 0 0:=by
  refine (sum_le_sum (g:=fun u => (n.choose u:ℚ) / Q ^ (0 + u)) fun i _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) (by omega)) fun _ _ _ => by positivity)
  gcongr
  omega
variable {F ι R:Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  (x:ι→F) (v:ι→R→F) (κ a t0:ℕ)
open Classical in
noncomputable def Cand:Finset (PG F R) :=
  (fin_nrm (F:=F) (R:=R) κ t0).toFinset.filter fun π => Red π∧nrm κ π + uu x v a π < t0
lemma mem_Cand {π:PG F R}:π∈Cand x v κ a t0↔Red π∧nrm κ π + uu x v a π < t0:=by
  simp only [Cand,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,and_iff_right_iff_imp]
  omega
lemma cand_sum (ha:κ + t0≤a) (f:ℕ→ℕ→ℚ) (hf : ∀ σ u,0≤f σ u) :
    ∑ π∈Cand x v κ a t0,f (nrm κ π) (uu x v a π) ≤
      ∑ c∈cls t0,Nm (Fintype.card F) (Fintype.card ι) κ a c.1 c.2 * f c.1 c.2:=by
  rw [← sum_fiberwise_of_maps_to (t:=cls t0) (g:=fun π => (nrm κ π,uu x v a π)) (fun π h => by
    have:=((mem_Cand x v κ a t0).1 h).2
    simp only [cls,mem_filter,mem_product,mem_range]; omega)]
  refine sum_le_sum fun c hc => ?_
  rw [sum_congr rfl (g:=fun _ => f c.1 c.2) fun π h => by rw [← (mem_filter.1 h).2],
    sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (class_cardm x v (by have:=(mem_filter.1 hc).2; omega) _
    fun π h => ?_) (hf _ _)
  obtain ⟨h1,rfl⟩:=mem_filter.1 h
  exact ⟨((mem_Cand x v κ a t0).1 h1).1,le_rfl,le_rfl⟩
section Gam
variable {A G:Type} [AddCommGroup A] [Module F A] [Finite A] [AddCommGroup G] [Module F G]
  [Fintype G] (W:ι→A)
def KR (S:Finset ι) (ρ:ℕ) (γ:A →ₗ[F] G):Prop :=
  ρ≤finrank F (I x κ W S) ∧ ∀ b∈I x κ W S,γ b=0
lemma Pr_KR (S:Finset ι) (ρ:ℕ):Pr (KR (G:=G) x κ W S ρ)≤1 / (Fintype.card G:ℚ) ^ ρ:=by
  by_cases h:ρ≤finrank F (I x κ W S)
  · exact (Pr_mono fun _ h => h.2).trans (Pr_kill _ h)
  · rw [Pr_false fun _ e => h e.1]; positivity
def One (π:PG F R) (d:ℕ) (γ:A →ₗ[F] G):Prop :=
  ∃ U:Finset ι,uu x v a π≤U.card∧nrm κ π + U.card < t0 ∧
    KR x κ W (Ag x v π∪U) (nrm κ π + U.card + d) γ
lemma Pr_One (π:PG F R) (d:ℕ):Pr (One (G:=G) x v κ a t0 W π d) ≤
    wt (Fintype.card ι) (Fintype.card G) t0 (nrm κ π) (uu x v a π) / (Fintype.card G:ℚ) ^ d:=by
  refine (union ((Ico (uu x v a π) (t0 - nrm κ π)).sigma fun u => powersetCard u (univ:Finset ι))
    (fun j => KR x κ W (Ag x v π∪j.2) (nrm κ π + j.1 + d)) _ (fun j _ => Pr_KR x κ W _ _) _ ?_).trans
    (le_of_eq ?_)
  · rintro γ ⟨U,h1,h2,h3⟩
    exact ⟨⟨U.card,U⟩,by simp [h1]; omega,h3⟩
  · rw [sum_sigma,wt,sum_div]
    refine sum_congr rfl fun u _ => ?_
    simp only [sum_const,card_powersetCard,card_univ,nsmul_eq_mul]
    rw [pow_add _ _ d,div_div,mul_one_div]
end Gam
end PinProtocolCounts
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
def pairS (κ t0:ℕ) (La w:ℕ→ℕ→ℚ) (om:ℚ) (Em:ℕ→ℚ→ℚ):ℚ :=
  ∑ c∈cls t0,La c.1 c.2 * ∑ c'∈cls t0,La c'.1 c'.2 *
    (w c.1 c.2 * w c'.1 c'.2 * Em (κ + c.1 + c'.1) om)
def splS (q n κ a t0:ℕ) (Q:ℚ) (Em:ℕ→ℚ→ℚ):ℚ :=
  ∑ ρ∈range t0,(n.choose (κ + ρ):ℚ) *
    (1 / ((a - ρ).choose κ:ℚ) * (1 / Q ^ ρ) * (n.choose 2 * ((q:ℚ) ^ (2 * ρ) * Em ρ 0)))
def epsPin (q n κ a t0:ℕ) (Q:ℚ) (La w:ℕ→ℕ→ℚ) (om e0:ℚ) (Em:ℕ→ℚ→ℚ) (mu al:ℚ):ℚ :=
  e0 + (pairS κ t0 La w om Em / mu ^ 2 + splS q n κ a t0 Q Em / al)
def epsProj (n κ a t0 D' σ0:ℕ) (Q mu al:ℚ):ℚ :=
  (n.choose (κ + t0):ℚ) / Q ^ t0 / (a - t0).choose κ +
    (al + (mu + wt n Q t0 0 0 / Q ^ min (σ0 + 1) D'))
structure Wts (n t0 D:ℕ) (Q mu:ℚ) (w:ℕ→ℕ→ℚ) (om:ℚ):Prop where
  pos : ∀ σ u,0≤w σ u
  lo:1 / Q ^ D≤om
  hi:om≤1
  one : ∀ σ u,wt n Q t0 σ u * (1 / Q ^ D)≤w σ u * om
  zero : ∀ σ u,wt n Q t0 σ u≤w σ u∨mu≤w σ u
section Prob
variable {Ω β:Type*} [Fintype Ω]
lemma markovE (f:Ω→ℚ) (hf : ∀ ω,0≤f ω) {c:ℚ} (hc:0 < c) :
    Pr (fun ω => c≤f ω)≤Ex f / c:=by
  classical
  rw [le_div_iff₀ hc]
  unfold Pr Ex
  rw [div_mul_eq_mul_div]
  gcongr
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ f _ fun ω h => by simpa using h).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _)
lemma Ex_sum (S:Finset β) (f:β→Ω→ℚ):Ex (fun ω => ∑ j∈S,f j ω) = ∑ j∈S,Ex (f j):=by
  unfold Ex; rw [sum_comm,sum_div]
lemma Ex_mul (c:ℚ) (f:Ω→ℚ):Ex (fun ω => c * f ω)=c * Ex f:=by
  unfold Ex; rw [← mul_sum,mul_div_assoc]
lemma rest_sum [DecidableEq β] [Nonempty β] (S:Finset β) (w:β→ℚ) {mu:ℚ} (h0:0 < mu)
    (hw : ∀ j,0≤w j) (hY : ∑ i∈S,∑ j∈S.erase i,w i * w j < mu ^ 2) :
    ∃ j0,∑ j∈S.erase j0,w j < mu:=by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨Classical.arbitrary _,by simpa using h0⟩
  obtain ⟨j0,h1,h2⟩:=exists_max_image S w hS
  refine ⟨j0,lt_of_pow_lt_pow_left₀ 2 h0.le (lt_of_le_of_lt ?_ hY)⟩
  rw [sq,sum_mul]
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset j0 S)
    fun i _ _ => sum_nonneg fun j _ => mul_nonneg (hw _) (hw _))
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have a:=add_sum_erase S w h1
  have b:=add_sum_erase S w (mem_of_mem_erase hi)
  have c:=h2 i (mem_of_mem_erase hi)
  linarith
end Prob
lemma wt_shift (n:ℕ) {Q:ℚ} (hQ:1≤Q) (t0 σ u m:ℕ) :
    wt n Q t0 σ u / Q ^ (m - σ)≤wt n Q t0 0 0 / Q ^ m:=by
  unfold wt
  rw [sum_div,sum_div]
  refine (sum_le_sum (g:=fun u => (n.choose u:ℚ) / Q ^ (0 + u) / Q ^ m) fun i _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) (by omega)) fun _ _ _ => by positivity)
  rw [div_div,div_div,← pow_add,← pow_add]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hQ (by omega))
variable {F ι R J K:Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] (x:ι→F) (v:ι→R→F) (κ a t0:ℕ)
lemma cand_sum {La:ℕ→ℕ→ℚ} (hLa:ClassBound x v κ a t0 La) (f:ℕ→ℕ→ℚ) (hf : ∀ σ u,0≤f σ u) :
    ∑ π∈Cand x v κ a t0,f (nrm κ π) (uu x v a π) ≤ ∑ c∈cls t0,La c.1 c.2 * f c.1 c.2:=by
  rw [← sum_fiberwise_of_maps_to (t:=cls t0) (g:=fun π => (nrm κ π,uu x v a π)) (fun π h => by
    have:=((mem_Cand x v κ a t0).1 h).2
    simp only [cls,mem_filter,mem_product,mem_range]; omega)]
  refine sum_le_sum fun c hc => ?_
  rw [sum_congr rfl (g:=fun _ => f c.1 c.2) fun π h => by rw [← (mem_filter.1 h).2],sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (hLa _ _ (mem_filter.1 hc).2 _ fun π h => ?_) (hf _ _)
  obtain ⟨h1,rfl⟩:=mem_filter.1 h
  exact ⟨((mem_Cand x v κ a t0).1 h1).1,le_rfl,le_rfl⟩
lemma cross_deg2 {N N':ℕ} {π π':PG F R} (h:nrm κ π≤N) (h':nrm κ π'≤N') (i:R) :
    (cross π π' i).natDegree≤κ + N + N':=by
  obtain ⟨a,b⟩:=nrm_le'.1 h
  obtain ⟨c,d⟩:=nrm_le'.1 h'
  have:=b i; have:=d i
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_mul_le.trans (by omega)
lemma miss_zero {ξ:J→K} {φ:J→R→K} {b:R→F[X]} :
    miss ξ φ b=0 ↔ ∀ j,∑ i,φ j i * aeval (ξ j) (b i)=0:=by
  simp [miss]
lemma beta_swap (S:Finset ι) (π π':PG F R) (i:R):beta x S π' π i = - beta x S π π' i:=by
  simp only [beta]
  rw [cross_swap,← neg_one_smul F,smul_divByMonic,neg_one_smul]
variable {Ω:Type} [Fintype Ω] (ξ:Ω→J→K) (φ:Ω→J→R→K)
def Spl (S0:Finset ι) (ω:Ω):Prop := ∃ s∈(univ:Finset ι),∃ s'∈(univ:Finset ι),s≠s' ∧
  ∃ π∈Fam x v κ S0 s,∃ π'∈Fam x v κ S0 s',
    beta x S0 π π'≠0∧miss (ξ ω) (φ ω) (beta x S0 π π')=0
lemma Pr_Spl {D δm:ℕ} {e0:ℚ} {Em} (H:SGen F ξ φ D δm e0 Em) {ρ:ℕ} (hρ:ρ≤δm)
    {S0:Finset ι} (hS:S0.card=κ + ρ):Pr (Spl x v κ ξ φ S0) ≤
      ((Fintype.card ι).choose 2:ℚ) * ((Fintype.card F:ℚ) ^ (2 * ρ) * Em ρ 0):=by
  have hps:0≤Em ρ 0:=H.pos _ _ le_rfl
  refine pair_union_pairs univ _ ?_ fun s _ s' _ _ => ?_
  · rintro s s' ω ⟨π,h,π',h',e,e'⟩
    refine ⟨π',h',π,h,fun z => e (funext fun i => ?_),miss_zero.2 fun j => ?_⟩
    · rw [beta_swap,z]; simp
    · simp only [beta_swap x S0 π π',map_neg,mul_neg,sum_neg_distrib,miss_zero.1 e' j,neg_zero]
  refine (union ((fam_fin x v κ S0 s).toFinset ×ˢ (fam_fin x v κ S0 s').toFinset)
    (fun j ω => beta x S0 j.1 j.2≠0∧miss (ξ ω) (φ ω) (beta x S0 j.1 j.2)=0) (fun _ => Em ρ 0)
    (fun j hj => ?_) _ ?_).trans ?_
  · simp only [mem_product,Set.Finite.mem_toFinset] at hj
    have h1:=hj.1.2.2.1
    have h2:=hj.2.2.2.1
    by_cases hb:beta x S0 j.1 j.2=0
    · rw [Pr_false fun _ e => e.1 hb]; exact hps
    refine (Pr_mono fun ω e => ?_).trans ((markovE (fun ω => (0:ℚ) ^ miss (ξ ω) (φ ω)
      (beta x S0 j.1 j.2)) (fun _ => by positivity) one_pos).trans ?_)
    · simp [e.2]
    · rw [div_one]
      refine H.mom ρ hρ _ hb (fun i => ?_) 0 le_rfl zero_le_one
      have:=cross_deg (κ:=κ) (N:=ρ) (π:=j.1) (π':=j.2) (by omega) (by omega) i
      rw [beta,natDegree_divByMonic _ Z_monic,Z_deg]; omega
  · rintro ω ⟨π,h,π',h',e⟩
    exact ⟨(π,π'),by simp [h,h'],e⟩
  · rw [sum_const,card_product,nsmul_eq_mul,two_mul,pow_add]
    gcongr
    exact_mod_cast Nat.mul_le_mul (fam_card x v hS s) (fam_card x v hS s')
open Classical in
lemma many {A:Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A] (W:ι→A)
    {E:Finset ι} (hE:Tr x E) {ρ:ℕ} (h1:κ + ρ≤E.card) (h2:ρ≤finrank F (I x κ W E))
    (P:Finset ι→Prop) (hP : ∀ T ⊆ E,T.card=κ + ρ→ρ≤finrank F (I x κ W T)→P T) :
    (1:ℚ) ≤ ∑ T∈powersetCard (κ + ρ) univ,if P T then 1 / ((E.card - ρ).choose κ:ℚ) else 0:=by
  have p:(0:ℚ) < (E.card - ρ).choose κ:=by exact_mod_cast Nat.choose_pos (by omega)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div,le_div_iff₀ p,one_mul]
  exact_mod_cast (bases_count W hE h1 h2).trans (card_le_card fun T h => by
    obtain ⟨a,b⟩:=mem_filter.1 h
    obtain ⟨c,d⟩:=mem_powersetCard.1 a
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,d⟩,hP T c d b⟩)
theorem seeded_deep_pin (G:Type) [AddCommGroup G] [Module F G] [Fintype G] [Finite K]
    {D D' δm:ℕ} (σ0:ℕ) {e0 mu al om:ℚ} {Em:ℕ→ℚ→ℚ} {La ww:ℕ→ℕ→ℚ}
    (H:SGen F ξ φ D δm e0 Em) (hδ:κ + 2 * t0≤δm + 2) (hD:2≤D) (hD':2≤D')
    (ha:κ + t0≤a) (hLa:ClassBound x v κ a t0 La) (hmu:0 < mu) (hal:0 < al)
    (hw:Wts (Fintype.card ι) t0 D (Fintype.card G) mu ww om) :
    PinOK G ξ φ x v κ a D' σ0
      (epsPin (Fintype.card F) (Fintype.card ι) κ a t0 (Fintype.card G) La ww om e0 Em mu al)
      (epsProj (Fintype.card ι) κ a t0 D' σ0 (Fintype.card G) mu al):=by
  classical
  have hQ:(1:ℚ)≤Fintype.card G:=by exact_mod_cast Fintype.card_pos
  set Cd:=Cand x v κ a t0
  have mC : ∀ π,π∈Cd↔_:=fun π => mem_Cand x v κ a t0 (π:=π)
  have om0:0≤om:=le_trans (by positivity) hw.lo
  have om1:=hw.hi
  have wp:=hw.pos
  let w:PG F R→ℚ:=fun π => ww (nrm κ π) (uu x v a π)
  have w1 : ∀ π,0≤w π:=fun π => wp _ _
  let JS:=(range t0).sigma fun ρ => powersetCard (κ + ρ) (univ:Finset ι)
  refine ⟨fun ω => ¬ Sep F (ξ ω) D ∨
    (mu ^ 2 ≤ ∑ π∈Cd,∑ π'∈Cd.erase π,w π * w π' * om ^ miss (ξ ω) (φ ω) (cross π π')) ∨
    (al ≤ ∑ j∈JS,if Spl x v κ ξ φ j.2 ω then
      1 / ((a - j.1).choose κ:ℚ) * (1 / (Fintype.card G:ℚ) ^ j.1) else 0),
    Pr_or H.sep (Pr_or ?_ ?_),fun ω hω y0 => ?_⟩
  · refine (markovE _ (fun ω => sum_nonneg fun π _ => sum_nonneg fun π' _ =>
      mul_nonneg (mul_nonneg (w1 _) (w1 _)) (by positivity)) (by positivity)).trans ?_
    gcongr
    have La0 : ∀ c∈cls t0,0≤La c.1 c.2:=fun c hc => by
      simpa using hLa _ _ (mem_filter.1 hc).2 ∅ (by simp)
    refine le_trans ?_ (cand_sum x v κ a t0 hLa (fun σ u => ∑ c'∈cls t0,La c'.1 c'.2 *
      (ww σ u * ww c'.1 c'.2 * Em (κ + σ + c'.1) om)) fun σ u => sum_nonneg fun c hc =>
        mul_nonneg (La0 c hc) (mul_nonneg (mul_nonneg (wp _ _) (wp _ _)) (H.pos _ _ om0)))
    rw [Ex_sum]
    refine sum_le_sum fun π hπ => ?_
    refine le_trans ?_ (cand_sum x v κ a t0 hLa (fun σ u =>
      w π * ww σ u * Em (κ + nrm κ π + σ) om) fun σ u =>
        mul_nonneg (mul_nonneg (wp _ _) (wp _ _)) (H.pos _ _ om0))
    rw [Ex_sum]
    refine le_trans (sum_le_sum fun π' hπ' => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset π Cd)
      fun π' _ _ => mul_nonneg (mul_nonneg (wp _ _) (wp _ _)) (H.pos _ _ om0))
    rw [Ex_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w1 _) (w1 _))
    obtain ⟨e,h'⟩:=mem_erase.1 hπ'
    rw [mC] at hπ h'
    exact H.mom _ (by omega) _ (fun c => e (red_eq hπ.1 h'.1 c).symm) (cross_deg2 κ le_rfl le_rfl) om
      om0 om1
  · refine (markov JS (fun j => 1 / ((a - j.1).choose κ:ℚ) * (1 / (Fintype.card G:ℚ) ^ j.1))
      (fun _ _ => by positivity)
      (fun j ω => Spl x v κ ξ φ j.2 ω) hal _ fun ω h => by convert h).trans ?_
    refine div_le_div_of_nonneg_right ?_ hal.le
    rw [sum_sigma,splS]
    refine sum_le_sum fun ρ hρ => (sum_le_card_nsmul _ _ (1 / ((a - ρ).choose κ:ℚ) *
      (1 / (Fintype.card G:ℚ) ^ ρ) * ((Fintype.card ι).choose 2 * ((Fintype.card F:ℚ) ^ (2 * ρ) *
      Em ρ 0))) fun S hS => mul_le_mul_of_nonneg_left
      (Pr_Spl x v κ ξ φ H (ρ:=ρ) (by have:=mem_range.1 hρ; omega) (mem_powersetCard.1 hS).2)
      (by positivity)).trans (le_of_eq ?_)
    rw [card_powersetCard,card_univ,nsmul_eq_mul]
  rw [not_or,not_or,not_le,not_le,not_not] at hω
  obtain ⟨b1,b2,b3⟩:=hω
  let JJ:PG F R→ℕ:=fun π => (univ.filter fun j => ¬ Fit (ξ ω j) (φ ω j) (y0 j) π).card
  have:Nonempty (PG F R):=⟨(1,0)⟩
  obtain ⟨π1,h1⟩:=rest_sum Cd (fun π => w π * om ^ JJ π) hmu
    (fun π => mul_nonneg (w1 _) (by positivity)) (lt_of_le_of_lt (sum_le_sum fun π _ => sum_le_sum
      fun π' _ => by
        rw [mul_mul_mul_comm,← pow_add]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one om0 om1 ?_) (mul_nonneg (w1 _) (w1 _))
        refine le_trans (card_le_card fun j hj => ?_) (card_union_le _ _)
        by_contra hn
        simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hn
        exact UniformProbability.mf hj (fit_col hn.1 hn.2)) b2)
  obtain ⟨π0,r0,n0,u0⟩ : ∃ π0:PG F R,Red π0∧nrm κ π0≤σ0 ∧
      (Red π1→nrm κ π1≤σ0→π1=π0):=by
    by_cases h:Red π1∧nrm κ π1≤σ0
    · exact ⟨π1,h.1,h.2,fun _ _ => rfl⟩
    · exact ⟨(1,0),⟨monic_one,1,0,by simp⟩,nrm_le'.2 (by simp),fun c1 c2 => absurd ⟨c1,c2⟩ h⟩
  refine ⟨π0,r0,n0,fun B M _ _ _ _ _ _ θ ψ y mk hθ => ?_⟩
  have:Module.Finite F ((J→K) × B):=Module.Finite.of_finite
  have:Module.Finite F M:=Module.Finite.of_finite
  set W:=Wk x v (ξ ω) (φ ω) y0 θ ψ y mk with hW
  have e1:=(markov (powersetCard (κ + t0) (univ:Finset ι)) (fun _ => 1 / ((a - t0).choose κ:ℚ))
    (fun _ _ => by positivity) (fun T => KR (G:=G) x κ W T t0) one_pos _ fun _ h => h).trans
    (show _≤((Fintype.card ι).choose (κ + t0):ℚ) / (Fintype.card G:ℚ) ^ t0 / (a - t0).choose κ by
      rw [div_one]
      refine (sum_le_card_nsmul _ _ _ fun S _ => mul_le_mul_of_nonneg_left (Pr_KR x κ W S t0)
        (by positivity)).trans (le_of_eq ?_)
      rw [card_powersetCard,card_univ,nsmul_eq_mul]; ring)
  have e2:=(markov JS (fun j => 1 / ((a - j.1).choose κ:ℚ)) (fun _ _ => by positivity)
    (fun j γ => Spl x v κ ξ φ j.2 ω∧KR (G:=G) x κ W j.2 j.1 γ) one_pos _ fun _ h => h).trans
    (show _≤al by
      rw [div_one]
      refine (sum_le_sum fun j _ => ?_).trans b3.le
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left ((Pr_mono fun _ e => e.2).trans (Pr_KR x κ W _ _))
          (by positivity)
      · rw [Pr_false fun _ e => h e.1,mul_zero])
  have e3:=(union (Cd.erase π1) (fun π => One (G:=G) x v κ a t0 W π (D * JJ π))
    (fun π => w π * om ^ JJ π) (fun π hπ => (Pr_One x v κ a t0 W π _).trans (by
      have k:=(single_le_sum (f:=fun π => w π * om ^ JJ π)
        (fun π _ => mul_nonneg (w1 _) (by positivity)) hπ).trans_lt h1
      generalize JJ π=j at k ⊢
      rw [pow_mul,← mul_one_div,← one_div_pow]
      rcases j with _ | j
      · rw [pow_zero,mul_one] at k
        simpa using (hw.zero _ _).resolve_right (not_le.2 k)
      · rw [pow_succ',pow_succ',← mul_assoc,← mul_assoc]
        exact mul_le_mul (hw.one _ _) (pow_le_pow_left₀ (by positivity) hw.lo _) (by positivity)
          (mul_nonneg (w1 _) om0))) _ fun _ h => h).trans h1.le
  have e4:=(Pr_One (G:=G) x v κ a t0 W π1 (min (σ0 + 1) D' - nrm κ π1)).trans
    (wt_shift _ hQ _ _ _ _)
  refine le_trans (Pr_mono ?_) (Pr_or e1 (Pr_or e2 (Pr_or e3 e4)))
  rintro γ ⟨z,E,hE,rfl,chk,hn⟩
  have kl:=chk_kill chk
  have kr : ∀ ρ,∀ T ⊆ E,ρ≤finrank F (I x κ W T)→KR x κ W T ρ γ:=fun ρ T h1 h2 =>
    ⟨h2,fun b hb => kl b (I_mono' x κ W h1 hb)⟩
  by_cases hf:t0≤finrank F (I x κ W E)
  · left
    convert many x κ W hE ha hf (fun T => KR x κ W T t0 γ) fun T a _ c => kr _ T a c
  right
  set ρ:=finrank F (I x κ W E) with hρ
  by_cases hs : ∀ T ⊆ E,T.card=κ + ρ→ρ≤finrank F (I x κ W T)→Spl x v κ ξ φ T ω
  · left
    rw [sum_sigma]
    refine le_trans ?_ (single_le_sum (a:=ρ) (fun _ _ => sum_nonneg fun _ _ => by
      split_ifs <;> positivity) (mem_range.2 (by omega)))
    convert many x κ W hE (by omega) le_rfl (fun T => Spl x v κ ξ φ T ω∧KR x κ W T ρ γ)
      fun T a b c => ⟨hs T a b c,kr _ T a c⟩
  right
  push Not at hs
  obtain ⟨S0,s1,s3,s4,ns⟩:=hs
  have U1 : ∀ j c,IsUnit (algebraMap F K c - ξ ω j):=fun j c => Ne.isUnit fun e => by
    have:=b1 (X - C c) (X_sub_C_ne_zero c)
    rw [natDegree_X_sub_C] at this
    have:=(Nat.mul_le_mul hD (card_pos.2 ⟨j,mem_filter.2 ⟨mem_univ _,by
      simp [← sub_eq_zero.1 e]⟩⟩)).trans this
    omega
  have U2:=hθ.unit hD'
  have a1 : ∀ (f:F[X]) j,(aeval (ξ ω,θ) f).1 j=aeval (ξ ω j) f:=fun f j =>
    (aeval_algHom_apply ((Pi.evalAlgHom F (fun _ => K) j).comp (AlgHom.fst F (J→K) B)) (ξ ω,θ) f).symm
  have a2 : ∀ f:F[X],(aeval (ξ ω,θ) f).2=aeval θ f:=fun f =>
    (aeval_algHom_apply (AlgHom.snd F (J→K) B) (ξ ω,θ) f).symm
  rcases split_or_whole (Θ:=(ξ ω,θ)) (Φ:=fun i => (fun j => φ ω j i,ψ i)) (Y:=(y0,y))
    (W0:=fun s => (W s).1) (fun s => by
      ext j
      · simpa [hW,Wk,Prod.fst_sum] using quo_mul (U1 j (x s)) (v s)
      · simpa [hW,Wk,Prod.snd_sum] using quo_mul (U2 (x s)) (v s))
    (fun c => Prod.isUnit_iff.2 ⟨Pi.isUnit_iff.2 fun j => U1 j c,U2 c⟩) mk W (fun s => rfl) hE hρ
    (by omega) s1 s3 s4 with ⟨s,s',c1,π,c2,π',c3,c4,c5⟩ | ⟨π,U,c1,h,h0,c2,c3,c4,c5,c6,c7⟩
  · refine absurd ⟨s,mem_univ _,s',mem_univ _,c1,π,c2,π',c3,c4,miss_zero.2 fun j => ?_⟩ ns
    simpa [Prod.fst_sum,a1] using congrFun (congrArg Prod.fst c5) j
  have hu:uu x v E.card π≤U.card:=by
    have k1:=card_le_card (image_subset_image (f:=x) c3)
    rw [card_image_of_injOn (Set.InjOn.mono (coe_subset.2 sdiff_subset) hE),
      card_sdiff_of_subset c1] at k1
    unfold uu
    omega
  have hC:π∈Cd:=(mC _).2 ⟨c2,by omega⟩
  have hJ:D * JJ π≤h.natDegree:=le_trans (Nat.mul_le_mul_left _ (card_le_card fun j hj => by
    have e:aeval (ξ ω j) h * Dl (ξ ω j) (φ ω j) (y0 j) π=0:=by
      simpa [Dl,Prod.fst_sum,a1] using congrFun (congrArg Prod.fst c4) j
    exact mem_filter.2 ⟨mem_univ _,(mul_eq_zero.1 e).resolve_right fun e' =>
      UniformProbability.mf hj (sub_eq_zero.1 e')⟩)) (b1 h h0)
  have one : ∀ d≤h.natDegree,One x v κ E.card t0 W π d γ:=fun d hd =>
    ⟨U,hu,by omega,by rw [c6]; omega,by rw [c6]; exact kl⟩
  by_cases e:π=π1
  swap
  · exact .inl ⟨π,mem_erase.2 ⟨e,hC⟩,one _ hJ⟩
  subst e
  refine .inr (one _ ?_)
  by_contra hlt
  obtain rfl:=u0 c2 (by omega)
  refine hn ⟨?_,card_le_card sdiff_subset,c5⟩
  · have e:aeval θ h * Dl θ ψ y π=0:=by
      simpa [Dl,Prod.snd_sum,a2] using congrArg Prod.snd c4
    exact sub_eq_zero.1 ((hθ h h0 (by omega)).mul_right_eq_zero.1 e)
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]
lemma rank_null {V V':Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (f:V →ₗ[F] V') (U:Submodule F V) [FiniteDimensional F U] :
    finrank F (U.map f) + finrank F (U ⊓ LinearMap.ker f:Submodule F V)=finrank F U:=by
  have e:=LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,show LinearMap.ker (f ∘ₗ U.subtype) =
    (U ⊓ LinearMap.ker f).comap U.subtype from Submodule.ext fun a => by simp,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at e
  exact e
noncomputable def crL (a:PG F R):PG F R →ₗ[F] (R→F[X]) where
  toFun:=cross a
  map_add' b c:=by funext i; simp [cross]; ring
  map_smul' c b:=by funext i; simp [cross,smul_sub]
noncomputable def thL (F:Type) [Field F] [Algebra F K] (ξ:J→K) (φ:J→R→K) (y:J→K) :
    PG F R →ₗ[F] (J→K) where
  toFun π j:=Dl (ξ j) (φ j) (y j) π
  map_add' b c:=by funext j; simp [Dl,mul_add,sum_add_distrib]; ring
  map_smul' c b:=by funext j; simp [Dl,smul_sub,smul_sum]
lemma thL_zero {ξ:J→K} {φ:J→R→K} {y:J→K} {π:PG F R} {j} :
    thL F ξ φ y π j=0↔Fit (ξ j) (φ j) (y j) π:=sub_eq_zero
lemma ex_cross {U:Submodule F (PG F R)} (h:Rk2 U) {a:PG F R} (ha:a.1≠0) :
    ∃ b∈U,cross a b≠0:=by
  obtain ⟨b,hb,c,hc,e⟩:=h
  by_contra! hn
  refine e (funext fun i => mul_left_cancel₀ ha ?_)
  have h1:=congrFun (hn b hb) i
  have h2:=congrFun (hn c hc) i
  simp only [cross,Pi.zero_apply] at *
  linear_combination b.1 * h2 - c.1 * h1
lemma sep_unit {ξ:J→K} {D:ℕ} (h:Sep F ξ D) (hD:2≤D) (j) (c:F) :
    IsUnit (algebraMap F K c - ξ j):=by
  classical
  refine Ne.isUnit fun e => ?_
  have:=h (X - C c) (X_sub_C_ne_zero c)
  rw [natDegree_X_sub_C] at this
  have:=(Nat.mul_le_mul hD (card_pos.2 ⟨j,by simp [← sub_eq_zero.1 e]⟩)).trans this
  omega
lemma sep_surj [FiniteDimensional F K] {ξ:J→K} {D:ℕ} (h:Sep F ξ D) (hK:finrank F K=D)
    (u:J→K) : ∃ f:F[X],∀ j,aeval (ξ j) f=u j:=by
  let L:degreeLT F (D * Fintype.card J) →ₗ[F] (J→K) :=
    LinearMap.pi fun j => (aeval (ξ j)).toLinearMap ∘ₗ (degreeLT F _).subtype
  have inj:Function.Injective L:=(injective_iff_map_eq_zero L).2 fun f e => by
    by_contra h0
    have h0:f.1≠0:=fun z => h0 (Subtype.ext z)
    have h1:=h f.1 h0
    have e' : ∀ j,aeval (ξ j) f.1=0:=congrFun e
    simp only [e',filter_true,card_univ] at h1
    have:=(natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 f.2)
    omega
  have:=(degreeLTEquiv F (D * Fintype.card J)).symm.finiteDimensional
  obtain ⟨f,hf⟩:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(degreeLTEquiv F _).finrank_eq,finrank_pi_fintype F (M:=fun _:J => K)]
    simp [hK,mul_comm])).1 inj u
  exact ⟨f.1,congrFun hf⟩
lemma ideal_rank [FiniteDimensional F K] {ξ:J→K} {D:ℕ} (h:Sep F ξ D) (hK:finrank F K=D)
    (I:Submodule F (J→K)) (hI : ∀ a∈I,ξ * a∈I) :
    ∃ J0:Finset J,D * J0.card≤finrank F I ∧ ∀ a∈I,∀ j∉J0,a j=0:=by
  classical
  have st : ∀ f:F[X],∀ a∈I,(fun j => aeval (ξ j) f) * a∈I:=fun f a ha => by
    induction f using Polynomial.induction_on with
    | C c => convert I.smul_mem c ha using 1; funext j; simp [Algebra.smul_def]
    | add p q hp hq => convert I.add_mem hp hq using 1; funext j; simp [add_mul]
    | monomial n c ih => convert hI _ ih using 1; funext j; simp; ring
  let J0:=univ.filter fun j => ∃ a∈I,a j≠0
  refine ⟨J0,?_,fun a ha j hj => by_contra fun e => hj (mem_filter.2 ⟨mem_univ _,a,ha,e⟩)⟩
  have:I.map (LinearMap.funLeft F K (Subtype.val:J0→J)) = ⊤ := by
    refine top_unique fun u _ => ⟨∑ j:J0,Pi.single j.1 (u j),I.sum_mem fun j _ => ?_,?_⟩
    · obtain ⟨a,ha,e⟩:=(mem_filter.1 j.2).2
      obtain ⟨f,hf⟩:=sep_surj h hK (Pi.single j.1 (u j / a j))
      convert st f a ha using 1
      funext i
      by_cases hi:i=j.1
      · subst hi; simp [hf,e]
      · simp [hf,hi]
    · funext j
      simp only [LinearMap.funLeft_apply,Finset.sum_apply,Pi.single_apply,Subtype.val_inj]
      simp
  have h1:=Submodule.finrank_map_le (LinearMap.funLeft F K (Subtype.val:J0→J)) I
  rw [this,finrank_top,finrank_pi_fintype F (M:=fun _:J0 => K)] at h1
  simpa [hK,mul_comm] using h1
section Fs
variable [Fintype F] {V:Type} [AddCommGroup V] [Module F V]
noncomputable def fs (U:Submodule F V) [FiniteDimensional F U]:Finset V :=
  (@Set.toFinite _ (U:Set V) (Module.finite_of_finite F (M:=U))).toFinset
lemma mem_fs {U:Submodule F V} [FiniteDimensional F U] {a}:a∈fs U↔a∈U:=by simp [fs]
lemma card_fs (U:Submodule F V) [FiniteDimensional F U] :
    (fs U).card=Fintype.card F ^ finrank F U:=by
  rw [fs,← Set.ncard_eq_toFinset_card _ _,← Nat.card_eq_fintype_card,← Module.natCard_eq_pow_finrank]
  rfl
open Classical in
lemma off_count {V':Type} [AddCommGroup V'] [Module F V'] (f:V →ₗ[F] V') (U:Submodule F V)
    [FiniteDimensional F U] (h : ∃ b∈U,f b≠0) :
    (1 - 1 / Fintype.card F:ℚ) * Fintype.card F ^ finrank F U≤((fs U).filter fun b => f b≠0).card:=by
  obtain ⟨b,hb,e⟩:=h
  have lt:finrank F (U ⊓ LinearMap.ker f:Submodule F V) < finrank F U :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun z => e (z.ge hb).2)
  have c:=card_filter_add_card_filter_not (s:=fs U) fun b => f b=0
  rw [show (fs U).filter (fun b => f b=0)=fs (U ⊓ LinearMap.ker f) by ext; simp [mem_fs],
    card_fs,card_fs] at c
  have q:(1:ℚ)≤Fintype.card F:=by exact_mod_cast Fintype.card_pos
  have c':(Fintype.card F:ℚ) ^ finrank F (U ⊓ LinearMap.ker f:Submodule F V) +
    ((fs U).filter fun b => f b≠0).card=Fintype.card F ^ finrank F U:=by exact_mod_cast c
  have:=pow_le_pow_right₀ q (Nat.succ_le_of_lt lt)
  rw [pow_succ,← le_div_iff₀ (by positivity)] at this
  rw [sub_mul,one_div_mul_eq_div]
  linarith
end Fs
variable {x:ι→F} {v:ι→R→F} {κ m:ℕ} {T:Finset ι}
lemma cross_beta (hT:Tr x T) {j} {a b:PG F R} (ha:a∈Vs x v κ T j) (hb:b∈Vs x v κ T j) (i) :
    cross a b i=Z x T * beta x T a b i:=by
  obtain ⟨c,hc⟩:Z x T∣cross a b i:=Z_dvd hT fun u hu => by
    simp only [cross,eval_sub,eval_mul,← ha.2.2 u hu,← hb.2.2 u hu]
    ring
  rw [beta,hc,mul_divByMonic_cancel_left _ Z_monic]
lemma Vs_nrm {j} {a:PG F R} (ha:a∈Vs x v κ T j):nrm κ a≤j - 1 :=
  nrm_le.2 ⟨natDegree_le_iff_coeff_eq_zero.2 fun n h => ha.1 n (by lia),
    fun i => natDegree_le_iff_coeff_eq_zero.2 fun n h => ha.2.1 i n (by lia)⟩
lemma beta_deg [Fintype F] (hc:T.card=κ + m) {a b:PG F R} (ha:a∈Vs x v κ T m)
    (hb:b∈Vs x v κ T m) (i):(beta x T a b i).natDegree≤m - 2:=by
  have:=cross_deg (Vs_nrm ha) (Vs_nrm hb) i
  rw [beta,natDegree_divByMonic _ Z_monic,Z_deg]; lia
lemma miss_le (hT:Tr x T) {ξ:J→K} {φ:J→R→K} {y:J→K} {D:ℕ} (h:Sep F ξ D) (hD:2≤D)
    {a b:PG F R} (ha:a∈Vs x v κ T m) (hb:b∈Vs x v κ T m) (J0:Finset J)
    (h1 : ∀ j∉J0,Fit (ξ j) (φ j) (y j) a) (h2 : ∀ j∉J0,Fit (ξ j) (φ j) (y j) b) :
    miss ξ φ (beta x T a b)≤J0.card:=by
  refine card_le_card fun j hj => by_contra fun e => UniformProbability.mf hj ?_
  refine (Z_unit (x:=x) (S:=T) (sep_unit h hD j)).mul_right_eq_zero.1 ?_
  rw [← fit_col (h1 j e) (h2 j e),mul_sum]
  exact sum_congr rfl fun i _ => by rw [cross_beta hT ha hb,map_mul]; ring
lemma Lv_mono' (N:Submodule F[X] (PG F R)) {i j} (h:i≤j):Lv x v κ T N i≤Lv x v κ T N j :=
  inf_le_inf_right _ (Vs_mono h)
lemma Lv_KK (N:Submodule F[X] (PG F R)) (ξ:J→K) (φ:J→R→K) (y:J→K) (j) :
    Lv x v κ T (KK N ξ φ y) j=Lv x v κ T N j ⊓ LinearMap.ker (thL F ξ φ y):=by
  ext a
  simp only [Lv,Submodule.mem_inf,Submodule.restrictScalars_mem,mem_KK,LinearMap.mem_ker,
    funext_iff,Pi.zero_apply,thL_zero,and_assoc]
theorem pin_end_lemma [Fintype F] [Fintype K] (hT:Tr x T) (hc:T.card=κ + m) (N:Submodule F[X] (PG F R))
    (e:ℕ) {Ω:Type} [Fintype Ω] (ξ:Ω→J→K) (φ:Ω→J→R→K) {D:ℕ} (hK:finrank F K=D)
    (hD:2≤D) (hS : ∀ ω,Sep F (ξ ω) D) {E:ℚ} (hE0:0≤E)
    (hE : ∀ b:R→F[X],b≠0→(∀ i,(b i).natDegree≤m - 2) →
      Ex (fun ω => (1 / Fintype.card K:ℚ) ^ miss (ξ ω) (φ ω) b)≤E) :
    Pr (fun ω => EndEv x v κ T m N e (ξ ω) (φ ω))≤(1 + (m + 1).choose 2) *
      ((Fintype.card F:ℚ) / (Fintype.card F - 1)) ^ 2 * Fintype.card F ^ e * E:=by
  classical
  have:FiniteDimensional F K:=Module.Finite.of_finite
  have q1:(1:ℚ) < Fintype.card F:=by exact_mod_cast Fintype.one_lt_card
  have cK:(Fintype.card K:ℚ)=Fintype.card F ^ D:=by
    rw [Module.card_eq_pow_finrank (K:=F),hK]; simp
  rw [cK] at hE
  set q:ℚ:=(Fintype.card F:ℚ) with hq
  have t0:0 < 1 - 1 / q:=sub_pos.2 ((div_lt_one (by linarith)).2 q1)
  have t1:1 - 1 / q≤1:=sub_le_self _ (by positivity)
  have fV:=(Vs_top (v:=v) hT hc.ge).1
  have fd : ∀ N j,FiniteDimensional F (Lv x v κ T N j):=fun N j =>
    have:Finite (Lv x v κ T N j):=((fin_nrm κ (j - 1)).subset fun a (h:a∈(Lv x v κ T N j:Set (PG F R))) => Vs_nrm (Submodule.mem_inf.1 h).1).to_subtype
    Module.Finite.of_finite
  let g:PG F R→PG F R→Ω→ℚ:=fun a b ω =>
    if cross a b≠0 then (1 / q ^ D) ^ miss (ξ ω) (φ ω) (beta x T a b) else 0
  have g0 : ∀ a b ω,0≤g a b ω:=fun a b ω => by simp only [g]; split_ifs <;> positivity
  set c:ℚ:=(1 - 1 / q) ^ 2 / q ^ e with hcc
  have c0:0 < c:=by positivity
  let ev:Finset (PG F R)→Finset (PG F R)→Ω→Prop:=fun A B ω =>
    c * (A.card * B.card) ≤ ∑ a∈A,∑ b∈B,g a b ω
  have mk : ∀ A B:Finset (PG F R),A.Nonempty→B.Nonempty→(∀ a∈A,a∈Vs x v κ T m) →
      (∀ a∈B,a∈Vs x v κ T m)→Pr (ev A B)≤E / c:=fun A B hA hB a1 b1 => by
    have:=card_pos.2 hA
    have:=card_pos.2 hB
    refine (markovE _ (fun ω => sum_nonneg fun _ _ => sum_nonneg fun _ _ => g0 _ _ _)
      (by positivity)).trans ?_
    rw [mul_comm,← div_div]
    refine div_le_div_of_nonneg_right ?_ c0.le
    rw [div_le_iff₀ (by positivity),Ex_sum]
    refine (sum_le_card_nsmul _ _ (B.card * E) fun a ha => ?_).trans (le_of_eq (by simp; ring))
    rw [Ex_sum]
    refine (sum_le_card_nsmul _ _ E fun b hb => ?_).trans (by simp)
    by_cases h:cross a b=0
    · exact (Ex_mono fun ω => by simpa [g,h] using hE0).trans (Ex_const_le hE0)
    · refine le_trans (Ex_mono fun ω => by simp only [g]; rw [ite_eq_left h]) (hE _ (fun z => h ?_)
        (beta_deg hc (a1 a ha) (b1 b hb)))
      funext i; rw [cross_beta hT (a1 a ha) (b1 b hb),z]; simp
  have inner : ∀ ω (y:J→K) (J0:Finset J) (a:PG F R) (U W:Submodule F (PG F R)) [FiniteDimensional F U]
      [FiniteDimensional F W],a∈Vs x v κ T m→a≠0→U≤W→W≤Vs x v κ T m→Rk2 U →
      (∀ j∉J0,Fit (ξ ω j) (φ ω j) (y j) a)→(∀ b∈U,∀ j∉J0,Fit (ξ ω j) (φ ω j) (y j) b) →
      (1 - 1 / q) * q ^ finrank F U * (1 / q ^ D) ^ J0.card ≤ ∑ b∈fs W,g a b ω:=by
    intro ω y J0 a U W _ _ ha a0 hU hW r h1 h2
    refine (mul_le_mul_of_nonneg_right (off_count (crL a) U (ex_cross r fun z =>
      a0 (Vs_det hT hc.ge ha z))) (by positivity)).trans ?_
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun b => g a b ω) _ fun b hb => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => g0 _ _ _)
    · simp only [mem_filter,mem_fs] at hb
      simp only [g]
      rw [ite_eq_left (show cross a b≠0 from hb.2)]
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ q1.le))
        (miss_le hT (hS ω) hD ha (hW (hU hb.1)) J0 h1 (h2 b hb.1))
    · simp only [mem_filter,mem_fs] at hb ⊢
      exact hU hb.1
  obtain ⟨e1,e11,e12⟩ : ∃ e1∈Vs x v κ T m,∀ j≤m,Lv x v κ T N j ≠ ⊥ →
      e1∈Lv x v κ T N j∧e1≠0:=by
    by_cases h : ∃ j,j≤m∧Lv x v κ T N j ≠ ⊥
    · obtain ⟨a,ha,a0⟩:=(Submodule.ne_bot_iff _).1 (Nat.find_spec h).2
      exact ⟨a,Vs_mono (Nat.find_spec h).1 ha.1,fun j h1 h2 =>
        ⟨Lv_mono' N (Nat.find_min' h ⟨h1,h2⟩) ha,a0⟩⟩
    · exact ⟨0,zero_mem _,fun j h1 h2 => absurd ⟨j,h1,h2⟩ h⟩
  have ne : ∀ j,(fs (Lv x v κ T N j)).Nonempty:=fun j => ⟨0,mem_fs.2 (zero_mem _)⟩
  have sb : ∀ j≤m,∀ a∈fs (Lv x v κ T N j),a∈Vs x v κ T m:=fun j h a ha =>
    Vs_mono h (mem_fs.1 ha).1
  have pA:=mk {e1} _ (singleton_nonempty _) (ne m) (by simpa using e11) (sb m le_rfl)
  have pB:=union ((range m).sigma fun b => range (b + 1))
    (fun j => ev (fs (Lv x v κ T N (j.2 + 1))) (fs (Lv x v κ T N (j.1 + 1)))) (fun _ => E / c)
    (fun j hj => by
      simp only [mem_sigma,mem_range] at hj
      exact mk _ _ (ne _) (ne _) (sb _ (by omega)) (sb _ (by omega))) _ fun _ h => h
  refine le_trans (Pr_mono ?_) ((Pr_or pA pB).trans (le_of_eq ?_))
  swap
  · have : ∀ n:ℕ,∑ b∈range n,(b + 1)=(n + 1).choose 2:=fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ' (n + 1) 1]; simp [add_comm]
    rw [sum_const,card_sigma]
    simp only [card_range,this,nsmul_eq_mul,hcc]
    have:q - 1≠0:=by linarith
    field_simp
  rintro ω ⟨y,j1,j2,h12,h2m,n1,r2,d1,d2⟩
  set th:=thL F (ξ ω) (φ ω) y
  have rn : ∀ j,finrank F ((Lv x v κ T N j).map th) + dl x v κ T (KK N (ξ ω) (φ ω) y) j =
      dl x v κ T N j:=fun j => by
    unfold dl; rw [Lv_KK]; exact rank_null _ _
  have kl : ∀ j,Lv x v κ T (KK N (ξ ω) (φ ω) y) j≤Lv x v κ T N j:=fun j => by
    rw [Lv_KK]; exact inf_le_left
  have kf : ∀ j,∀ b∈Lv x v κ T (KK N (ξ ω) (φ ω) y) j,∀ i,Fit (ξ ω i) (φ ω i) (y i) b :=
    fun j b hb => (mem_KK.1 hb.2).2
  by_cases hA : ∃ j,j1≤j∧j < m∧(Lv x v κ T N (j + 1)).map th≤(Lv x v κ T N j).map th
  · left
    obtain ⟨j,a1,a2,a3⟩:=hA
    obtain ⟨J0,b1,b2⟩:=ideal_rank (hS ω) hK ((Lv x v κ T N j).map th) (by
      rintro _ ⟨a,ha,rfl⟩
      refine a3 ⟨sh (j + 1 - j) a,⟨sh_mem ha.1 j.le_succ,N.smul_mem (X ^ (j + 1 - j)) ha.2⟩,?_⟩
      funext i
      simp [th,thL,Dl,sh,mul_sub,mul_sum,mul_left_comm])
    obtain ⟨c1,c2⟩:=e12 j a2.le fun z => n1 (eq_bot_iff.2 ((kl j1).trans ((Lv_mono' N a1).trans z.le)))
    let U:=Lv x v κ T N m ⊓ ((Lv x v κ T N j).map th).comap th
    have kU:Lv x v κ T (KK N (ξ ω) (φ ω) y) m≤U:=fun b hb => ⟨kl m hb,by
      rw [Lv_KK] at hb
      show th b∈(Lv x v κ T N j).map th
      rw [hb.2]; exact zero_mem _⟩
    have i1:=inner ω y J0 e1 U (Lv x v κ T N m) e11 c2 inf_le_left inf_le_left
      (by obtain ⟨a,ha,b,hb,z⟩:=r2
          exact ⟨a,kU (Lv_mono' _ h2m ha),b,kU (Lv_mono' _ h2m hb),z⟩)
      (fun i hi => thL_zero.1 (b2 _ ⟨e1,c1,rfl⟩ i hi)) fun b hb i hi => thL_zero.1 (b2 _ hb.2 i hi)
    have u1:=rank_null th U
    have u2:finrank F ((Lv x v κ T N j).map th)≤finrank F (U.map th) :=
      Submodule.finrank_mono (Submodule.map_mono fun b hb => ⟨Lv_mono' N a2.le hb,⟨b,hb,rfl⟩⟩)
    have u3:dl x v κ T (KK N (ξ ω) (φ ω) y) m≤finrank F (U ⊓ LinearMap.ker th:Submodule F _) :=
      Submodule.finrank_mono (le_inf kU (by rw [Lv_KK]; exact inf_le_right))
    simp only [ev,sum_singleton,card_singleton,card_fs]
    refine le_trans ?_ i1
    push_cast
    rw [one_div_pow,← pow_mul,mul_one_div,one_mul,hcc,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc,← hq,← pow_add,← pow_add]
    exact mul_le_mul (by nlinarith) (pow_le_pow_right₀ q1.le (by unfold dl at *; omega))
      (by positivity) t0.le
  right
  have gr : ∀ k j,j1≤j→j + k≤m→finrank F ((Lv x v κ T N j).map th) + k ≤
      finrank F ((Lv x v κ T N (j + k)).map th):=fun k j h => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h'
      have h3:=ih (by omega)
      have:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
        (Submodule.map_mono (f:=th) (Lv_mono' N (j + k).le_succ)) fun z => hA ⟨j + k,by omega,by omega,z⟩)
      exact Nat.succ_le_of_lt (h3.trans_lt this)
  have g1:=gr (m - j1) j1 le_rfl (by omega)
  have g2:=gr (m - j2) j2 h12 (by omega)
  rw [show j1 + (m - j1)=m by omega] at g1
  rw [show j2 + (m - j2)=m by omega] at g2
  obtain ⟨a,ha,a0⟩:=(Submodule.ne_bot_iff _).1 n1
  rcases j1 with _ | j1
  · exact absurd (Vs_det hT (by omega) ha.1 (Polynomial.ext fun n => ha.1.1 n n.zero_le)) a0
  rcases j2 with _ | j2
  · omega
  refine ⟨⟨j2,j1⟩,by simp only [mem_sigma,mem_range]; omega,?_⟩
  have o:=off_count LinearMap.id _ ⟨a,ha,a0⟩
  have s:=card_nsmul_le_sum ((fs (Lv x v κ T (KK N (ξ ω) (φ ω) y) (j1 + 1))).filter (· ≠ 0))
    (fun a => ∑ b∈fs (Lv x v κ T N (j2 + 1)),g a b ω) _ fun a ha => by
      obtain ⟨h1,h2⟩:=mem_filter.1 ha
      have h1:=mem_fs.1 h1
      exact inner ω y ∅ a _ _ (Vs_mono (by omega) h1.1) h2 (kl _) (inf_le_left.trans (Vs_mono h2m)) r2
        (fun i _ => kf _ a h1 i) fun b hb i _ => kf _ b hb i
  refine le_trans ?_ (s.trans (sum_le_sum_of_subset_of_nonneg (fun b hb =>
    mem_fs.2 (kl _ (mem_fs.1 (mem_filter.1 hb).1))) fun _ _ _ => sum_nonneg fun _ _ => g0 _ _ _))
  rw [nsmul_eq_mul,card_empty,pow_zero,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by convert o) (by positivity))
  simp only [card_fs]
  push_cast
  rw [mul_mul_mul_comm,← sq,hcc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← hq,
    ← pow_add,← pow_add,← pow_add]
  have:=rn m; have:=rn (j1 + 1); have:=rn (j2 + 1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1.le (by unfold dl at *; omega)) (by positivity)
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x:ι→F} {v:ι→R→F} {κ:ℕ} {T:Finset ι} {N N':Submodule F[X] (PG F R)}
lemma Lv_mono {i j:ℕ} (h:i≤j) (hN:N≤N'):Lv x v κ T N i≤Lv x v κ T N' j :=
  fun _ a => ⟨Vs_mono h a.1,hN a.2⟩
lemma Rk2.mono {U U':Submodule F (PG F R)} (h:Rk2 U) (hU:U≤U'):Rk2 U' :=
  let ⟨a,ha,b,hb,e⟩:=h; ⟨a,hU ha,b,hU hb,e⟩
lemma Rk2.ne_bot {U:Submodule F (PG F R)} (h:Rk2 U):U ≠ ⊥ := by
  rintro rfl
  obtain ⟨a,ha,b,hb,e⟩:=h
  rw [Submodule.mem_bot] at ha
  exact e (by funext i; simp [cross,ha])
lemma lead_zeroN {j:ℕ} {π:PG F R} (h:π∈Lv x v κ T N (j + 1)) :
    lead κ j π=0↔π∈Lv x v κ T N j :=
  (lead_zero h.1).trans ⟨fun e => ⟨e,h.2⟩,fun e => e.1⟩
lemma sh_memN {j l:ℕ} {π:PG F R} (h:π∈Lv x v κ T N j) (hl:j≤l) :
    sh (l - j) π∈Lv x v κ T N l:=⟨sh_mem h.1 hl,N.smul_mem (X ^ (l - j)) h.2⟩
lemma Lv_fin (hT:Tr x T) {j:ℕ} (hc:κ + j≤T.card):FiniteDimensional F (Lv x v κ T N j) :=
  have:=(Vs_top (v:=v) hT hc).1
  Submodule.finiteDimensional_of_le inf_le_left
lemma dl_le (hT:Tr x T) {j:ℕ} (hc:κ + j≤T.card):dl x v κ T N j≤j :=
  have:=(Vs_top (v:=v) hT hc).1
  (Submodule.finrank_mono inf_le_left).trans (Vs_top hT hc).2
lemma Lv_zero (hT:Tr x T) (hc:κ≤T.card):Lv x v κ T N 0 = ⊥ :=
  have:=Lv_fin (v:=v) (N:=N) hT (j:=0) hc
  Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (dl_le hT hc))
lemma rank_oneN (hT:Tr x T) (hc:κ≤T.card) {l:ℕ}
    (H : ∀ a∈Lv x v κ T N (l + 1),∀ b∈Lv x v κ T N (l + 1),lead κ l b≠0 →
      ∃ c:F,lead κ l a=c • lead κ l b) :
    ∀ n i j,i + j≤n→i≤l + 1→j≤l + 1 → ∀ a∈Lv x v κ T N i,∀ b∈Lv x v κ T N j,
      cross a b=0:=by
  have z : ∀ a b,b∈Lv x v κ T N 0→cross a b=0:=fun a b hb => by
    rw [Vs_det hT (j:=0) hc hb.1 (Polynomial.ext fun n => hb.1.1 n n.zero_le)]
    funext i; simp [cross]
  intro n
  induction n with
  | zero => intro i j h _ _ a _ b hb; obtain rfl:j=0:=by omega
            exact z a b hb
  | succ n ih =>
    have key : ∀ i j,j≤ i→i + j≤n + 1→i≤l + 1 → ∀ a∈Lv x v κ T N i,∀ b∈Lv x v κ T N j,
        cross a b=0:=by
      intro i j hji h hi a ha b hb
      rcases j with _ | j
      · exact z a b hb
      rcases i with _ | i
      · omega
      by_cases e:lead κ j b=0
      · exact ih (i + 1) j (by omega) hi (by omega) a ha b ((lead_zeroN hb).1 e)
      obtain ⟨c,hc⟩:=H _ (sh_memN ha hi) _ (sh_memN hb (hji.trans hi))
        (by rwa [lead_sh b (by omega)])
      rw [lead_sh a (by omega),lead_sh b (by omega)] at hc
      have m:=(lead_zeroN (sub_mem ha (Submodule.smul_mem _ c (sh_memN hb hji)))).1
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
lemma dl_lead (hT:Tr x T) {l:ℕ} (hc:κ + (l + 1)≤T.card) :
    finrank F (LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)) + dl x v κ T N l =
      dl x v κ T N (l + 1):=by
  have:=Lv_fin (v:=v) (N:=N) hT hc
  have e:=LinearMap.finrank_range_add_finrank_ker (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)
  have k:LinearMap.ker (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype) =
      (Lv x v κ T N l).comap (Lv x v κ T N (l + 1)).subtype:=Submodule.ext fun π => lead_zeroN π.2
  rwa [k,(Submodule.comapSubtypeEquivOfLe (Lv_mono l.le_succ le_rfl)).finrank_eq] at e
lemma dl_two (hT:Tr x T) {l:ℕ} (hc:κ + (l + 1)≤T.card) (h:Rk2 (Lv x v κ T N (l + 1))) :
    dl x v κ T N l + 2≤dl x v κ T N (l + 1):=by
  have e:=dl_lead (v:=v) (N:=N) hT hc
  obtain ⟨a,ha,b,hb,h⟩:=h
  by_contra hn
  obtain ⟨w,hw⟩:=finrank_le_one_iff.1 (show finrank F (LinearMap.range
    (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype))≤1 by omega)
  refine h (rank_oneN hT (by omega) (l:=l) (fun a ha b hb e0 => ?_) _ _ _ le_rfl le_rfl le_rfl a ha b hb)
  obtain ⟨c,hc⟩:=hw ⟨_,⟨a,ha⟩,rfl⟩
  obtain ⟨d,hd⟩:=hw ⟨_,⟨b,hb⟩,rfl⟩
  have hc':c • w.1=lead κ l a:=congrArg Subtype.val hc
  have hd':d • w.1=lead κ l b:=congrArg Subtype.val hd
  have d0:d≠0:=by rintro rfl; exact e0 (by rw [← hd',zero_smul])
  exact ⟨c / d,by rw [← hc',← hd',smul_smul,div_mul_cancel₀ _ d0]⟩
lemma lead_smul {l k:ℕ} {a:PG F R} (ha:a∈Vs x v κ T (l + 1)) {f:F[X]} (hf:f.natDegree≤k) :
    lead κ (k + l) (f • a)=f.coeff k • lead κ l a:=by
  refine Prod.ext (coeff_mul_add_eq_of_natDegree_le hf (natDegree_le_iff_coeff_eq_zero.2 ha.1))
    (funext fun i => ?_)
  show (f * a.2 i).coeff (κ + (k + l))=_
  rw [add_left_comm]
  exact coeff_mul_add_eq_of_natDegree_le hf (natDegree_le_iff_coeff_eq_zero.2 (ha.2.1 i))
lemma dl_one (hT:Tr x T) {l:ℕ} (hc:κ + (l + 1)≤T.card) (h : ¬ Rk2 (Lv x v κ T N (l + 1))) :
    dl x v κ T N (l + 1)≤dl x v κ T N l + 1:=by
  have e:=dl_lead (v:=v) (N:=N) hT hc
  suffices finrank F (LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype))≤1 by lia
  by_cases z : ∃ b∈Lv x v κ T N (l + 1),lead κ l b≠0
  swap
  · push Not at z
    exact finrank_le_one 0 fun ⟨_,a,e⟩ => ⟨0,Subtype.ext (by simpa using (z _ a.2).symm.trans e)⟩
  obtain ⟨b,hb,b0⟩:=z
  refine finrank_le_one ⟨_,⟨b,hb⟩,rfl⟩ ?_
  rintro ⟨_,⟨a,ha⟩,rfl⟩
  have cr:cross a b=0:=by_contra fun e => h ⟨a,ha,b,hb,e⟩
  have e1:b.1 • a=a.1 • b:=Prod.ext (mul_comm _ _) (funext fun i => by
    have:a.2 i * b.1 - b.2 i * a.1=0:=congrFun cr i
    show b.1 * a.2 i=a.1 * b.2 i
    linear_combination this)
  have e2:=congrArg (lead κ (max a.1.natDegree b.1.natDegree + l)) e1
  rw [lead_smul ha.1 (le_max_right _ _),lead_smul hb.1 (le_max_left _ _)] at e2
  have p0:b.1≠0:=fun e => b0 (by rw [Vs_det hT hc hb.1 e,map_zero])
  have c0:b.1.coeff (max a.1.natDegree b.1.natDegree)≠0:=fun e => by
    rw [e,zero_smul,eq_comm,smul_eq_zero] at e2
    have e3:=e2.resolve_right b0
    rcases le_or_gt a.1.natDegree b.1.natDegree with c | c
    · rw [max_eq_right c] at e; exact p0 (leadingCoeff_eq_zero.1 e)
    · rw [max_eq_left c.le] at e3
      rw [leadingCoeff_eq_zero.1 e3] at c; simp at c
  refine ⟨(b.1.coeff (max a.1.natDegree b.1.natDegree))⁻¹ * a.1.coeff (max a.1.natDegree b.1.natDegree),
    Subtype.ext ?_⟩
  show _ • lead κ l b=lead κ l a
  rw [mul_smul,← e2,inv_smul_smul₀ c0]
lemma dl_rank1 (hT:Tr x T) {i:ℕ} (h0:Lv x v κ T N i = ⊥) : ∀ {j:ℕ},κ + j≤T.card →
    ¬ Rk2 (Lv x v κ T N j)→dl x v κ T N j≤j - i:=by
  intro j
  induction j with
  | zero => exact fun hc _ => (dl_le hT hc).trans (Nat.zero_le _)
  | succ j ih =>
    intro hc h
    by_cases e:j + 1≤ i
    · rw [dl,le_bot_iff.1 (h0 ▸ Lv_mono e le_rfl:Lv x v κ T N (j + 1) ≤ ⊥)]; simp
    have:=ih (by lia) fun r => h (r.mono (Lv_mono j.le_succ le_rfl))
    have:=dl_one hT hc h
    lia
lemma dl_twos (hT:Tr x T) {l:ℕ} (h:Rk2 (Lv x v κ T N (l + 1))) : ∀ k,κ + (l + k)≤T.card →
    dl x v κ T N l + 2 * k≤dl x v κ T N (l + k):=by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro e
    have:=dl_two hT (l:=l + k) e (h.mono (Lv_mono (by omega) le_rfl))
    have:=ih (by omega)
    rw [← add_assoc]; omega
lemma heights (hT:Tr x T) {m:ℕ} (hc:κ + m≤T.card) (h:Rk2 (Lv x v κ T N m)) :
    ∃ i1 i2,i1≤ i2∧i2 < m∧Lv x v κ T N i1 = ⊥ ∧ Lv x v κ T N (i1 + 1) ≠ ⊥ ∧
      ¬ Rk2 (Lv x v κ T N i2)∧Rk2 (Lv x v κ T N (i2 + 1)):=by
  classical
  have z:Lv x v κ T N 0 = ⊥ := Lv_zero hT (by lia)
  have e1 : ∃ j,Lv x v κ T N j ≠ ⊥ := ⟨m,h.ne_bot⟩
  have e2 : ∃ j,Rk2 (Lv x v κ T N j):=⟨m,h⟩
  have a1:=Nat.find_spec e1
  have a2:=Nat.find_spec e2
  have b1:Nat.find e1≤Nat.find e2:=Nat.find_min' e1 a2.ne_bot
  have b2:Nat.find e2≤m:=Nat.find_min' e2 h
  have b3:Nat.find e1≠0:=fun e => a1 (e ▸ z)
  refine ⟨Nat.find e1 - 1,Nat.find e2 - 1,by lia,by lia,not_not.1 (Nat.find_min e1 (by lia)),
    by rwa [Nat.sub_add_cancel (by lia)],Nat.find_min e2 (by lia),
    by rwa [Nat.sub_add_cancel (by lia)]⟩
lemma dl_sub (hT:Tr x T) {m j:ℕ} (hc:κ + m≤T.card) (hj:j≤m) (hN:N'≤N) :
    dl x v κ T N' m + dl x v κ T N j≤dl x v κ T N m + dl x v κ T N' j:=by
  have:=Lv_fin (v:=v) (N:=N) hT hc
  have:=Lv_fin (v:=v) (N:=N') hT hc
  have:=Lv_fin (v:=v) (N:=N) (κ:=κ) hT (j:=j) (by omega)
  have:=Lv_fin (v:=v) (N:=N') (κ:=κ) hT (j:=j) (by omega)
  unfold dl
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact add_le_add (Submodule.finrank_mono (sup_le (Lv_mono le_rfl hN) (Lv_mono hj le_rfl)))
    (Submodule.finrank_mono fun _ a => ⟨a.2.1,a.1.2⟩)
end SampledLists
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg)
lemma union_le {Ω β:Type} [Fintype Ω] (L:Finset β) (ev:β→Ω→Prop) {c:β→ℝ}
    (h : ∀ b∈L,Pr (ev b)≤c b) {p:Ω→Prop} (hp : ∀ o,p o → ∃ b∈L,ev b o):Pr p ≤ ∑ b∈L,c b:=by
  have:=PolyMultLevels.Pr_count L ev (Bad:=p) one_pos fun o ho => by
    obtain ⟨b,h1,h2⟩:=hp o ho
    exact card_pos.2 ⟨b,mem_filter.2 ⟨h1,h2⟩⟩
  exact this.trans (by simpa using sum_le_sum h)
lemma union_le' {Ω β:Type} [Fintype Ω] (L:Finset β) (ev:β→Ω→Prop) {c N:ℝ} (hc:0≤c)
    (hN:((Finset.card L):ℝ)≤N) (h : ∀ b∈L,Pr (ev b)≤c) {p:Ω→Prop} (hp : ∀ o,p o → ∃ b∈L,ev b o) :
    Pr p≤N * c :=
  (union_le L ev (c:=fun _ => c) h hp).trans (by rw [sum_const,nsmul_eq_mul]; gcongr)
lemma Pr_le_Ex {Ω:Type} [Fintype Ω] {p:Ω→Prop} {f:Ω→ℝ} (h0 : ∀ o,0≤f o) (h : ∀ o,p o→1≤f o) :
    Pr p≤Ex f:=by
  rw [PolyMultLevels.Pr_eq_sum,Ex]
  gcongr with o
  split_ifs with e
  exacts [h o e,h0 o]
variable {B:Type} [Field B] [Fintype B]
lemma Q_gt:(1:ℝ) < Fintype.card B:=by exact_mod_cast Fintype.one_lt_card
section
variable {V V':Type} [AddCommGroup V] [Module B V] [AddCommGroup V'] [Module B V']
lemma lines (E:Submodule B V) [FiniteDimensional B E] : ∃ L:Finset V,
    ((Finset.card L):ℝ)≤Fintype.card B ^ finrank B E / (Fintype.card B - 1) ∧
    ∀ a∈E,a≠0 → ∃ c:B,c≠0∧c • a∈L:=by
  have:Finite E:=Module.finite_of_finite B
  have:Fintype (Projectivization B E):=Fintype.ofFinite _
  refine ⟨univ.image fun p:Projectivization B E => (p.rep:V),?_,fun a ha h0 => ?_⟩
  · have h:=Projectivization.card' B E
    rw [Module.natCard_eq_pow_finrank (K:=B),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
    have q:=Q_gt (B:=B)
    rw [le_div_iff₀ (by linarith)]
    have h':(Fintype.card B:ℝ) ^ finrank B E =
        Fintype.card (Projectivization B E) * (Fintype.card B - 1) + 1:=by
      have:=congrArg (Nat.cast:ℕ→ℝ) h
      rwa [Nat.cast_add,Nat.cast_mul,Nat.cast_sub Fintype.one_lt_card.le,Nat.cast_pow,Nat.cast_one] at this
    have h2:(#(univ.image fun p:Projectivization B E => (p.rep:V)):ℝ) ≤
        Fintype.card (Projectivization B E):=by exact_mod_cast card_image_le
    nlinarith
  · obtain ⟨c,hc⟩:=Projectivization.exists_smul_eq_mk_rep B (⟨a,ha⟩:E) (by simpa using h0)
    exact ⟨c,c.ne_zero,mem_image.2 ⟨_,mem_univ _,(congrArg Subtype.val hc).symm⟩⟩
lemma meet (f:V →ₗ[B] V') (𝒲:Submodule B V) [FiniteDimensional B 𝒲] (ν:ℕ) : ∃ L:Finset V',
    ((Finset.card L):ℝ)≤Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ 𝒦≤𝒲,finrank B 𝒲≤finrank B 𝒦 + ν→(∃ a∈𝒦,f a≠0) → ∃ a∈𝒦,f a≠0∧f a∈L:=by
  have q:=Q_gt (B:=B)
  suffices ∃ E≤𝒲.map f,finrank B E≤ν + 1 ∧
      ∀ 𝒦≤𝒲,finrank B 𝒲≤finrank B 𝒦 + ν→(∃ a∈𝒦,f a≠0) → ∃ a∈𝒦,f a≠0∧f a∈E by
    obtain ⟨E,h1,h2,h3⟩:=this
    have:=Submodule.finiteDimensional_of_le h1
    obtain ⟨L,l1,l2⟩:=lines E
    refine ⟨L,l1.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ q.le h2) (by linarith)),
      fun 𝒦 k1 k2 k3 => ?_⟩
    obtain ⟨a,a1,a2,a3⟩:=h3 𝒦 k1 k2 k3
    obtain ⟨c,c1,c2⟩:=l2 _ a3 a2
    exact ⟨c • a,𝒦.smul_mem _ a1,by simp [c1,a2],by simpa using c2⟩
  by_cases h:finrank B (𝒲.map f)≤ν + 1
  · exact ⟨_,le_rfl,h,fun 𝒦 k1 _ ⟨a,a1,a2⟩ => ⟨a,a1,a2,⟨a,k1 a1,rfl⟩⟩⟩
  obtain ⟨g,hg⟩:=exists_linearIndependent_of_le_finrank (not_le.1 h).le
  have hg':=hg.map' (𝒲.map f).subtype (Submodule.ker_subtype _)
  have e1:=finrank_span_eq_card hg'
  have le:Submodule.span B (Set.range ((𝒲.map f).subtype ∘ g))≤𝒲.map f :=
    Submodule.span_le.2 (by rintro _ ⟨i,rfl⟩; exact (g i).2)
  rw [Fintype.card_fin] at e1
  refine ⟨_,le,e1.le,fun 𝒦 k1 k2 _ => ?_⟩
  generalize Submodule.span B (Set.range ((𝒲.map f).subtype ∘ g))=E at *
  have:=Submodule.finiteDimensional_of_le k1
  have:=Submodule.finiteDimensional_of_le le
  have r1:=SampledLists.rank_null f 𝒲
  have r2:=SampledLists.rank_null f 𝒦
  have r3:=Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f) k1)
  have r4:=Submodule.finrank_sup_add_finrank_inf_eq (𝒦.map f) E
  have r5:=Submodule.finrank_mono (sup_le (Submodule.map_mono (f:=f) k1) le)
  have:𝒦.map f ⊓ E ≠ ⊥ := fun z => by rw [z,finrank_bot] at r4; lia
  obtain ⟨_,⟨⟨a,a1,rfl⟩,a2⟩,a3⟩:=Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨a,a1,a3,a2⟩
end
variable {W ι:Type} [Fintype W] [Fintype ι] {d:ℕ} {x:ι→B} {U:ι→W→B} {T:Finset ι} {j:ℕ}
lemma VS_eq (hc:(Finset.card T)=d + j):VS d x U T=Lev d x U T j:=by rw [VS,hc,Nat.add_sub_cancel_left]
lemma Lev_fin (hT:Tr x T) (hc:d + j≤(Finset.card T)):FiniteDimensional B (Lev d x U T j) :=
  Lev_eq (d:=d) (x:=x) (U:=U) T j ▸ (SampledLists.Vs_top hT hc).1
lemma Z_bvec (hT:Tr x T) {a b:Vec B W} (ha:a∈Lev d x U T j) (hb:b∈Lev d x U T j) (i:W) :
    Z x T * bvec x T a b i=a.1 * b.2 i - b.1 * a.2 i:=by
  rw [Lev_eq] at ha hb
  rw [bvec_eq,Z_eq,← SampledLists.cross_beta hT hb ha i]
  simp [PinProtocolCounts.cross,mul_comm]
lemma bvec_deg (hc:(Finset.card T)=d + j) {a b:Vec B W} (ha:a∈Lev d x U T j) (hb:b∈Lev d x U T j) (i:W) :
    (bvec x T a b i).natDegree≤j - 2:=by
  rw [Lev_eq] at ha hb
  exact bvec_eq (x:=x) T a b ▸ SampledLists.beta_deg hc hb ha i
lemma bvec_ne (hT:Tr x T) {a b:Vec B W} (ha:a∈Lev d x U T j) (hb:b∈Lev d x U T j)
    (h:PinProtocolCounts.cross a b≠0):bvec x T a b≠0:=fun z => h (funext fun i => by
  have:=Z_bvec hT ha hb i
  rw [z] at this
  simp only [PinProtocolCounts.cross,Pi.zero_apply,mul_zero] at *
  linear_combination this)
lemma bvec_defect {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    (ψ:W→R) (v:R) (hT:Tr x T) {a b:Vec B W} (ha:a∈Lev d x U T j) (hb:b∈Lev d x U T j) :
    Z x T • ∑ i,bvec x T a b i • ψ i=a.1 • defect ψ v b - b.1 • defect ψ v a:=by
  simp only [smul_sum,← mul_smul,Z_bvec hT ha hb,defect_apply,smul_sub,sub_smul,sum_sub_distrib,
    mul_comm b.1 a.1]
  abel
theorem fixed_list (hT:Tr x T) (hc:(Finset.card T)=d + j) {𝒲:Submodule B (Vec B W)} (hW:𝒲≤Lev d x U T j)
    {a:Vec B W} (ha:a∈𝒲) (h0:a≠0) (ν:ℕ) : ∃ L:Finset (W→B[X]),
    ((Finset.card L):ℝ)≤Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ 𝒦≤𝒲,Rank2 𝒦→finrank B 𝒲≤finrank B 𝒦 + ν → ∃ b∈𝒦,PinProtocolCounts.cross a b≠0∧bvec x T a b∈L:=by
  have:=Lev_fin (U:=U) hT hc.ge
  have:=Submodule.finiteDimensional_of_le hW
  obtain ⟨L,l1,l2⟩:=meet (SampledLists.crL a) 𝒲 ν
  refine ⟨L.image fun c i => (-c i) /ₘ Z x T,le_trans (by exact_mod_cast card_image_le) l1,
    fun 𝒦 k1 k2 k3 => ?_⟩
  obtain ⟨b,b1,b2,b3⟩:=l2 𝒦 k1 k3 (SampledLists.ex_cross ((rank2_iff hT hc.ge (k1.trans hW)).1 k2)
    fun z => h0 (Lev_det hT hc.ge (hW ha) z))
  refine ⟨b,b1,b2,mem_image.2 ⟨_,b3,funext fun i => ?_⟩⟩
  simp [SampledLists.crL,PinProtocolCounts.cross,bvec,mul_comm]
variable {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
  [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
lemma one_list (hg : ∀ o,Gap B (R o) 2) (hT:Tr x T) (hc:(Finset.card T)=d + j) {𝒲:Submodule B (Vec B W)}
    (hW:𝒲≤Lev d x U T j) {a:Vec B W} (ha:a∈𝒲) (h0:a≠0) (ν m:ℕ) {p:ℝ} (p0:0≤p)
    (hp : ∀ b:W→B[X],b≠0→(∀ i,(b i).natDegree≤j - 2) →
      Pr (fun o => ord B (∑ i,b i • ψ o i)≤m)≤p) :
    Pr (fun o => ∃ v:R o,∃ 𝒦≤𝒲,Rank2 𝒦∧finrank B 𝒲≤finrank B 𝒦 + ν ∧
      ∀ b∈𝒦,ord B (a.1 • defect (ψ o) v b - b.1 • defect (ψ o) v a)≤m) ≤
      Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) * p:=by
  obtain ⟨L,l1,l2⟩:=fixed_list hT hc hW ha h0 ν
  refine union_le' L (fun b o => (b≠0 ∧ ∀ i,(b i).natDegree≤j - 2)∧ord B (∑ i,b i • ψ o i)≤m)
    p0 l1 (fun b _ => ?_) ?_
  · by_cases h:b≠0 ∧ ∀ i,(b i).natDegree≤j - 2
    · exact (Pr_mono fun _ e => e.2).trans (hp b h.1 h.2)
    · rw [Pr_false fun _ e => h e.1]; exact p0
  · rintro o ⟨v,𝒦,k1,k2,k3,k4⟩
    obtain ⟨b,b1,b2,b3⟩:=l2 𝒦 k1 k2 k3
    refine ⟨_,b3,⟨bvec_ne hT (hW ha) (hW (k1 b1)) b2,bvec_deg hc (hW ha) (hW (k1 b1))⟩,?_⟩
    rw [← inv_smul ((hg o).Z x T) (∑ i,_),bvec_defect (ψ o) v hT (hW ha) (hW (k1 b1))]
    exact (ord_map_le _ _).trans (k4 b b1)
lemma mem_kerOn {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
    {ψ:W→M} {v:M} {𝒲:Submodule B (Vec B W)} {φ:Vec B W} :
    φ∈kerOn ψ v 𝒲↔φ∈𝒲∧defect ψ v φ=0:=Iff.rfl
lemma two_lists (hg : ∀ o,Gap B (R o) 2) (hT:Tr x T) (hc:(Finset.card T)=d + j) {𝒲 𝒲':Submodule B (Vec B W)}
    (hW:𝒲≤Lev d x U T j) (hW':𝒲'≤𝒲) (ν ν':ℕ) {p:ℝ} (p0:0≤p)
    (hp : ∀ b:W→B[X],b≠0→(∀ i,(b i).natDegree≤j - 2) →
      Pr (fun o => ord B (∑ i,b i • ψ o i)≤0)≤p) :
    Pr (fun o => ∃ v:R o,Rank2 (kerOn (ψ o) v 𝒲)∧finrank B 𝒲≤finrank B (kerOn (ψ o) v 𝒲) + ν ∧
      kerOn (ψ o) v 𝒲' ≠ ⊥ ∧ finrank B 𝒲'≤finrank B (kerOn (ψ o) v 𝒲') + ν') ≤
      Fintype.card B ^ (ν' + 1) / (Fintype.card B - 1) *
        (Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) * p):=by
  have q:=Q_gt (B:=B)
  have q':(0:ℝ) < Fintype.card B - 1:=by linarith
  have:=Lev_fin (U:=U) hT hc.ge
  have:=Submodule.finiteDimensional_of_le (hW'.trans hW)
  obtain ⟨L,l1,l2⟩:=meet LinearMap.id 𝒲' ν'
  refine union_le' L (fun a o => (a∈𝒲∧a≠0) ∧ ∃ v:R o,∃ 𝒦≤𝒲,Rank2 𝒦 ∧
      finrank B 𝒲≤finrank B 𝒦 + ν ∧
      ∀ b∈𝒦,ord B (a.1 • defect (ψ o) v b - b.1 • defect (ψ o) v a)≤0)
    (by positivity) l1 (fun a _ => ?_) ?_
  · by_cases h:a∈𝒲∧a≠0
    · exact (Pr_mono fun _ e => e.2).trans (one_list hg hT hc hW h.1 h.2 ν 0 p0 hp)
    · rw [Pr_false fun _ e => h e.1]; positivity
  · rintro o ⟨v,k1,k2,k3,k4⟩
    obtain ⟨a,a1,a2,a3⟩:=l2 _ inf_le_left k4 (Submodule.exists_mem_ne_zero_of_ne_bot k3)
    refine ⟨a,a3,⟨hW' a1.1,a2⟩,v,_,inf_le_left,k1,k2,fun b hb => ?_⟩
    rw [(mem_kerOn.1 a1).2,(mem_kerOn.1 hb).2,Nat.le_zero,ord_eq_zero]; simp
lemma Rank2.ne_bot {𝒦:Submodule B (Vec B W)} (h:Rank2 𝒦):𝒦 ≠ ⊥ := by
  rintro rfl
  obtain ⟨a,ha,b,-,e⟩:=h
  exact e.ne_zero 0 (by simpa using ha)
lemma Col.pr_zero {db:ℕ} {ω col:ℝ} (h:Col B ψ db ω col) (h0:0≤ω) (b:W→B[X]) (hb:b≠0)
    (hd : ∀ i,(b i).natDegree≤db):Pr (fun o => ord B (∑ i,b i • ψ o i)≤0)≤col :=
  (Pr_le_Ex (fun _ => by positivity) fun o e => by rw [Nat.le_zero.1 e,pow_zero]).trans (h.2 b hb hd)
theorem sp_one (hg : ∀ o,Gap B (R o) 2) {col:ℝ} (h:Col B ψ (j - 2) 0 col) (ν:ℕ) :
    Sp d x U ψ j ν (sp1 (Fintype.card B) ν col):=by
  refine ⟨mul_nonneg (sq_nonneg _) h.1,fun T hT hc => ?_⟩
  refine (Pr_mono ?_).trans ((two_lists (U:=U) hg hT hc (VS_eq hc).le le_rfl ν ν h.1 (h.pr_zero le_rfl)).trans
    (le_of_eq (by rw [sp1]; ring)))
  exact fun o ⟨v,k1,k2⟩ => ⟨v,k2,k1,k2.ne_bot,k1⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x:ι→F} {κ:ℕ} {S E:Finset ι} {v:ι→R→F}
open Classical in
lemma up_aux (P:Finset ι→Prop) (N0 k:ℕ) (E0:Finset ι)
    (up : ∀ S T,S ⊆ T→T ⊆ E0→P S→P T)
    (ex : ∀ E ⊆ E0,P E→N0 + k≤E.card → ∀ C ⊆ E,C.card=N0 →
      ∃ T ⊆ E,C ⊆ T∧T.card≤N0 + k∧P T) :
    ∀ (N:ℕ) (C E:Finset ι),(E \ C).card=N→E ⊆ E0→C ⊆ E→C.card≤N0 →
    N0 + k≤E.card→P E→(E.card - C.card - k).choose (N0 - C.card) ≤
      ((powersetCard (N0 + k) E).filter fun T => C ⊆ T∧P T).card:=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro C E hN hE hC hc ha hr
  obtain ⟨S,s1,s2,s3⟩:=exists_subsuperset_card_eq (n:=N0) hC hc (by lia)
  obtain ⟨T1,u1,u2,u3,u4⟩:=ex E hE hr ha S s2 s3
  obtain ⟨T0,u5,t1,t3⟩:=exists_subsuperset_card_eq (n:=N0 + k) u1 u3 ha
  have t2:=u2.trans u5
  have t4:=up _ _ u5 (t1.trans hE) u4
  have one:1≤((powersetCard (N0 + k) E).filter fun T => C ⊆ T∧P T).card :=
    card_pos.2 ⟨T0,mem_filter.2 ⟨mem_powersetCard.2 ⟨t1,t3⟩,s1.trans t2,t4⟩⟩
  by_cases h1:C.card=N0
  · rw [h1,Nat.sub_self,Nat.choose_zero_right]; exact one
  by_cases h2:E.card=N0 + k
  · rw [show E.card - C.card - k=N0 - C.card by lia,Nat.choose_self]; exact one
  obtain ⟨e,he,he'⟩:=exists_mem_notMem_of_card_lt_card (s:=T0) (t:=E) (by lia)
  have eC:e∉C:=fun h => he' (t2 (s1 h))
  have hcE:=card_le_card hC
  rw [card_sdiff_of_subset hC] at hN
  have ce:=card_erase_of_mem he
  have ci:=card_insert_of_notMem eC
  have sub:T0 ⊆ E.erase e:=subset_erase.2 ⟨t1,he'⟩
  have a:=ih (N - 1) (by lia) C (E.erase e)
    (by rw [card_sdiff_of_subset (subset_erase.2 ⟨hC,eC⟩)]; lia) ((erase_subset _ _).trans hE)
    (subset_erase.2 ⟨hC,eC⟩) hc (by lia) (up _ _ sub ((erase_subset _ _).trans hE) t4)
  have b:=ih (N - 1) (by lia) (insert e C) E
    (by rw [card_sdiff_of_subset (insert_subset he hC)]; lia) hE (insert_subset he hC)
    (by lia) ha hr
  rw [show E.card - C.card - k=(E.card - (insert e C).card - k) + 1 by lia,
    show N0 - C.card=(N0 - (insert e C).card) + 1 by lia,Nat.choose_succ_succ']
  rw [show (E.erase e).card - C.card - k=E.card - (insert e C).card - k by lia,
    show N0 - C.card=(N0 - (insert e C).card) + 1 by lia] at a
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
section
variable {A:Type} [AddCommGroup A] [Module F A] {W:ι→A}
def RankTwoOn (x:ι→F) (v:ι→R→F) (κ:ℕ) (W:ι→A) (T:Finset ι):Prop :=
  ∃ l∈dual x κ T,∃ l'∈dual x κ T,∑ s,l s • W s=0 ∧ ∑ s,l' s • W s=0 ∧
    cross (pg x v T l) (pg x v T l')≠0
lemma rank_two_of {S' T:Finset ι} (h:S ⊆ T) (h':S' ⊆ T) {l l'} (a:l∈dual x κ S)
    (a':l'∈dual x κ S') (b : ∑ s,l s • W s=0) (b' : ∑ s,l' s • W s=0)
    (c:cross (pg x v S l) (pg x v S' l')≠0):RankTwoOn x v κ W T:=by
  refine ⟨l,dual_mono h a,l',dual_mono h' a',b,b',fun e => c (funext fun i => ?_)⟩
  have:=congrFun e i
  simp only [cross,pg_eq] at this ⊢
  rw [P_sub h a.1,P_sub h' a'.1,P_sub h (l:=fun s => l s * v s i) fun u hu => by rw [a.1 u hu,zero_mul],
    P_sub h' (l:=fun s => l' s * v s i) fun u hu => by rw [a'.1 u hu,zero_mul]] at this
  refine mul_left_cancel₀ (mul_ne_zero (Z_monic (x:=x) (S:=T \ S)).ne_zero
    (Z_monic (x:=x) (S:=T \ S')).ne_zero) ?_
  simp only [Pi.zero_apply] at this ⊢
  linear_combination this
lemma RankTwoOn.mono (h:S ⊆ E) (k:RankTwoOn x v κ W S):RankTwoOn x v κ W E:=by
  obtain ⟨l,a,l',a',b,b',c⟩:=k
  exact rank_two_of h h a a' b b' c
lemma RankTwoOn.not_ker (k:RankTwoOn x v κ W E) {π:PG F R} (hr:Red π) : ¬ Ker x v κ W E π:=fun h => by
  obtain ⟨l,a,l',a',b,b',c⟩:=k
  refine c (funext fun i => mul_left_cancel₀ hr.1.ne_zero ?_)
  have e:=congrFun (h.2 l a b) i
  have e':=congrFun (h.2 l' a' b') i
  simp only [cross,Pi.zero_apply] at e e' ⊢
  linear_combination (pg x v E l).1 * e' - (pg x v E l').1 * e
lemma dual_ge {m:ℕ} (hc:S.card=κ + m):m≤finrank F (dual x κ S):=by
  let f:(ι→F) →ₗ[F] ({s // s∉S}→F) × (Fin κ→F) :=
    (LinearMap.pi fun s => LinearMap.proj s.1).prod
      (LinearMap.pi fun t => Fintype.linearCombination F fun s => x s ^ (t:ℕ))
  have k:LinearMap.ker f≤dual x κ S:=fun l hl => by
    have hl:f l=0:=hl
    refine ⟨fun s hs => congrFun (congrArg Prod.fst hl) ⟨s,hs⟩,fun t ht => ?_⟩
    simpa [f,Fintype.linearCombination_apply] using congrFun (congrArg Prod.snd hl) ⟨t,ht⟩
  have h1:=LinearMap.finrank_range_add_finrank_ker f
  have h2:=Submodule.finrank_le (LinearMap.range f)
  have h3:=Submodule.finrank_mono k
  have h4:=card_le_univ S
  simp only [finrank_prod,finrank_pi,Fintype.card_fin,Fintype.card_subtype_compl,
    Fintype.card_coe] at h1 h2
  omega
variable {J K:Type} [Fintype J] [Field K] [Algebra F K] {ξ:J→K} {φ:J→R→K}
lemma RankTwoOn.spT [FiniteDimensional F A] (hS:Tr x S) {m ρ:ℕ} (hc:S.card=κ + m)
    (hr:finrank F (I x κ W S)≤ρ) (k:RankTwoOn x v κ W S) {y:J→K}
    (hf : ∀ l∈dual x κ S,∑ s,l s • W s=0 → ∀ j,Fit (ξ j) (φ j) (y j) (pg x v S l)) :
    SpT x v κ S m ρ ξ φ:=by
  have mem : ∀ l∈dual x κ S,∑ s,l s • W s=0→pg x v S l∈Lv x v κ S (KK ⊤ ξ φ y) m :=
    fun l a b => ⟨⟨fun n hn => P_coeff a (by omega),fun i n hn => P_coeff (κ:=0)
      (l:=fun s => l s * v s i) ⟨fun s hs => by simp [a.1 s hs],by simp⟩ (by omega),
      fun s hs => mem_Ag.1 (pg_Ag l hs)⟩,mem_KK.2 ⟨trivial,hf l a b⟩⟩
  obtain ⟨l,a,l',a',b,b',c⟩:=k
  refine ⟨y,⟨_,mem l a b,_,mem l' a' b',c⟩,?_⟩
  let L:=Fintype.linearCombination F W ∘ₗ (dual x κ S).subtype
  have h1:=LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_comp,Submodule.range_subtype] at h1
  have h2:=dual_ge (x:=x) hc
  let g:(ι→F) →ₗ[F] PG F R:=(P x S).prod
    (LinearMap.pi fun i => P x S ∘ₗ LinearMap.mulRight F fun s => v s i)
  have:=(Vs_top (v:=v) hS hc.ge).1
  have:FiniteDimensional F (Lv x v κ S (KK ⊤ ξ φ y) m) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have h3:=LinearMap.finrank_le_finrank_of_injective (f:=LinearMap.codRestrict
    (Lv x v κ S (KK ⊤ ξ φ y) m) (g ∘ₗ (dual x κ S).subtype ∘ₗ (LinearMap.ker L).subtype) fun l =>
      mem l.1.1 l.1.2 ((Fintype.linearCombination_apply _ _ _).symm.trans l.2)) (by
    rw [injective_iff_map_eq_zero]
    intro l h
    have h0:P x S l.1.1=0:=congrArg Prod.fst (congrArg Subtype.val h)
    refine Subtype.ext (Subtype.ext (funext fun s => ?_))
    by_cases hs:s∈S
    · have:=P_eval (x:=x) hs l.1.1
      rw [h0,eval_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Z_ne hS hs)
    · exact l.1.2.1 s hs)
  unfold I at hr
  unfold dl
  omega
end
theorem split_or_whole2 {A M:Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] {W0:ι→A} {Θ Y:A} {Φ:R→A}
    (hWm : ∀ s,W0 s * (algebraMap F A (x s) - Θ) = ∑ i,v s i • Φ i - Y)
    (hU : ∀ a,IsUnit (algebraMap F A a - Θ)) (mk:(R→F) →ₗ[F] M)
    (W:ι→A × M) (hW : ∀ s,W s=(W0 s,mk (v s))) (hE:Tr x E) {ρ:ℕ}
    (hρ:ρ=finrank F (I x κ W E)) (ha:κ + ρ < E.card)
    {S0:Finset ι} (s1:S0 ⊆ E) (s3:S0.card=κ + ρ) (s4:ρ≤finrank F (I x κ W S0)) :
    (∃ s∈E \ S0,∃ s'∈E \ S0,RankTwoOn x v κ W (insert s (insert s' S0))∧s≠s' ∧ ∃ π∈Fam x v κ S0 s,∃ π'∈Fam x v κ S0 s',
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
    have kz : ∀ s∈E \ S0,∑ u,((c s)⁻¹ • l s) u • W u=0:=fun s hs => by
      rw [← LL,map_smul,LL,l3 s hs,smul_zero]
    refine ⟨s,hs,s',hs',rank_two_of (insert_subset_insert _ (subset_insert _ _)) (subset_insert _ _)
      (Submodule.smul_mem _ _ (l1 s hs)) (Submodule.smul_mem _ _ (l1 s' hs')) (kz s hs) (kz s' hs')
      (fun e => hi (congrFun e i0)),?_,_,hF s hs,_,hF s' hs',fun e => hi (by rw [hb,e]; simp),?_⟩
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
open Classical in
theorem good_count {A M:Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] {W0:ι→A} {Θ Y:A} {Φ:R→A}
    (hWm : ∀ s,W0 s * (algebraMap F A (x s) - Θ) = ∑ i,v s i • Φ i - Y)
    (hU : ∀ a,IsUnit (algebraMap F A a - Θ)) (mk:(R→F) →ₗ[F] M)
    (W:ι→A × M) (hW : ∀ s,W s=(W0 s,mk (v s))) (hE:Tr x E) {ρ m:ℕ}
    (hρ:ρ=finrank F (I x κ W E)) (h1:ρ + 2≤m) (h2:κ + m≤E.card) (k:RankTwoOn x v κ W E) :
    (E.card - ρ - 2).choose (E.card - κ - m)≤((powersetCard (κ + m) E).filter fun T =>
      ρ≤finrank F (I x κ W T)∧RankTwoOn x v κ W T).card:=by
  have:=up_aux (fun T => ρ≤finrank F (I x κ W T)∧RankTwoOn x v κ W T) (κ + m - (ρ + 2)) (ρ + 2) E
    (fun S T a _ c => ⟨c.1.trans (Submodule.finrank_mono (I_mono a)),c.2.mono a⟩)
    (fun E' e1 e2 e3 C c1 c2 => by
      obtain ⟨S,a1,a2⟩:=exists_subset_card_eq (s:=C) (n:=κ) (by omega)
      obtain ⟨S0,b1,b2,b3,b4⟩:=greedy (W:=W) (hE.mono e1) (a1.trans c1) a2 ρ e2.1
      rcases split_or_whole2 hWm hU mk W hW (hE.mono e1) (le_antisymm e2.1
        (hρ ▸ Submodule.finrank_mono (I_mono e1))) (by omega) b1 b3 b4 with
        ⟨s,hs,s',hs',kk,-⟩ | ⟨π,U,-,h,-,r,-,-,kk,-⟩
      · have sub:insert s (insert s' S0) ⊆ insert s (insert s' (C∪S0)) :=
          insert_subset_insert _ (insert_subset_insert _ subset_union_right)
        refine ⟨insert s (insert s' (C∪S0)),insert_subset (mem_sdiff.1 hs).1
          (insert_subset (mem_sdiff.1 hs').1 (union_subset c1 b1)),
          subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _)),?_,
          b4.trans (Submodule.finrank_mono (I_mono (((subset_insert _ _).trans
            (subset_insert _ _)).trans sub))),kk.mono sub⟩
        have i1:=card_insert_le s (insert s' (C∪S0))
        have i2:=card_insert_le s' (C∪S0)
        have i3:=card_union_add_card_inter C S0
        have i4:=card_le_card (subset_inter a1 b2)
        omega
      · exact absurd kk (e2.2.not_ker r)) _ ∅ E rfl Subset.rfl (empty_subset _) (by simp) (by omega)
    ⟨hρ.le,k⟩
  rw [show κ + m - (ρ + 2) + (ρ + 2)=κ + m by omega] at this
  rw [← Nat.choose_symm (by omega),show E.card - ρ - 2 - (E.card - κ - m)=κ + m - (ρ + 2) by omega,
    Nat.sub_sub]
  simpa using this
end SampledLists
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
open PinProtocolCounts (dual pg)
variable {B W ι:Type} [Field B] [Fintype W] [Fintype ι] {d:ℕ} {x:ι→B} {U:ι→W→B}
  {S T:Finset ι}
lemma pg_mem (hd:d≤(Finset.card S)) {l:ι→B} (hl:l∈dual x d S):pg x U S l∈VS d x U S:=by
  rw [VS,Lev_eq]
  refine ⟨fun n hn => PinProtocolCounts.P_coeff hl (by lia),fun i n hn => ?_,fun p hp => PinProtocolCounts.mem_Ag.1 (PinProtocolCounts.pg_Ag l hp)⟩
  exact PinProtocolCounts.P_coeff (κ:=0) (l:=fun s => l s * U s i) ⟨fun s hs => by simp [hl.1 s hs],by simp⟩ (by lia)
noncomputable def chk (x:ι→B) (S:Finset ι) (D:B[X]) (p:ι):B :=
  if p∈S then D.eval (x p) / (Z x (S.erase p)).eval (x p) else 0
lemma chk_sum (hS:Tr x S) {D g:B[X]} (h:(D * g).degree < (Finset.card S)) :
    ∑ p,chk x S D p * g.eval (x p)=(D * g).coeff ((Finset.card S) - 1):=by
  rw [Lagrange.coeff_eq_sum hS h]
  simp only [chk,ite_mul,zero_mul,sum_ite_mem,univ_inter,Z,eval_prod,eval_mul,eval_sub,eval_X,eval_C]
  exact sum_congr rfl fun p _ => by ring
lemma chk_dual (hS:Tr x S) (hd:d≤(Finset.card S)) {D:B[X]} (h:D.degree < ((Finset.card S) - d:ℕ)) :
    chk x S D∈dual x d S:=by
  refine ⟨fun p hp => if_neg hp,fun t ht => ?_⟩
  have h1:(D * X ^ t:B[X]).degree < (((Finset.card S) - 1:ℕ):WithBot ℕ):=by
    rw [mul_comm]; exact PolyMultLevels.deg_mul_lt (natDegree_X_pow_le t) h (by lia)
  have:=chk_sum hS (PolyMultLevels.deg_lt_mono h1 (Nat.sub_le _ _))
  rw [coeff_eq_zero_of_degree_lt h1] at this
  simpa using this
lemma pg_chk (hS:Tr x S) (hd:d≤(Finset.card S)) {D:B[X]} (h:D.degree < ((Finset.card S) - d:ℕ)) :
    (pg x U S (chk x S D)).1=D:=by
  refine eq_of_degrees_lt_of_eval_index_eq S hS (PolyMultLevels.deg_lt_mono (pg_mem (U:=U) hd (chk_dual hS hd h)).1
    (Nat.sub_le _ _)) (PolyMultLevels.deg_lt_mono h (Nat.sub_le _ _)) fun p hp => ?_
  refine (PinProtocolCounts.P_eval hp _).trans ?_
  rw [chk,if_pos hp]
  exact div_mul_cancel₀ _ (PinProtocolCounts.Z_ne hS hp)
lemma ex_pg (hS:Tr x S) (hd:d≤(Finset.card S)) {φ:Vec B W} (h:φ∈VS d x U S) :
    ∃ l∈dual x d S,φ=pg x U S l :=
  ⟨_,chk_dual hS hd h.1,sub_eq_zero.1 (Lev_det hS (by lia) (sub_mem h (pg_mem hd (chk_dual hS hd h.1)))
    (by rw [Prod.fst_sub,pg_chk hS hd h.1,sub_self]))⟩
lemma pg_sub (h:T ⊆ S) {l:ι→B} (hl : ∀ p,p∉T→l p=0) :
    pg x U S l=Z x (S \ T) • pg x U T l:=by
  rw [PinProtocolCounts.pg_eq,PinProtocolCounts.pg_eq]
  exact Prod.ext (PinProtocolCounts.P_sub h hl) (funext fun i => PinProtocolCounts.P_sub h fun p hp => by simp [hl p hp])
theorem VS_bij (hS:Tr x S) (hd:d≤(Finset.card S)) :
    Set.BijOn Prod.fst (VS d x U S:Set (Vec B W)) (degreeLT B ((Finset.card S) - d)) :=
  ⟨fun φ h => mem_degreeLT.2 h.1,fun a ha b hb e => sub_eq_zero.1 (Lev_det hS (by lia) (sub_mem ha hb)
    (sub_eq_zero.2 e)),fun D h => ⟨_,pg_mem hd (chk_dual hS hd (mem_degreeLT.1 h)),
      pg_chk hS hd (mem_degreeLT.1 h)⟩⟩
lemma VS_fin (hS:Tr x S) (hd:d≤(Finset.card S)):FiniteDimensional B (VS d x U S):=by
  rw [VS,Lev_eq]; exact (SampledLists.Vs_top hS (by lia)).1
lemma VS_rank (hS:Tr x S) (hd:d≤(Finset.card S)):finrank B (VS d x U S)=(Finset.card S) - d:=by
  have:=VS_fin (U:=U) hS hd
  refine le_antisymm (by rw [VS,Lev_eq]; exact (SampledLists.Vs_top hS (by lia)).2) ?_
  have h:degreeLT B ((Finset.card S) - d)≤(VS d x U S).map (LinearMap.fst B B[X] (W→B[X])) :=
    fun D hD => (VS_bij hS hd).surjOn hD
  have h2:=(Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
  rwa [(degreeLTEquiv B _).finrank_eq,finrank_fin_fun] at h2
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O:Finset W} {ψ:W→M} {v:M}
lemma mem_NS {φ:Vec B W}:φ∈NS d x U O ψ v S ↔
    φ∈VS d x U S∧defect ψ v φ=0 ∧ ∀ i∈O,(φ.2 i).degree < ((Finset.card S) - 1:ℕ):=by
  simp [NS,kerOn,mem_degreeLT,and_assoc]
lemma syn_pg (hM:Gap B M 2) {l:ι→B} (hl : ∀ p,p∉S→l p=0) :
    syn x O ψ v S (pg x U S l) = - ∑ p,l p • word x U O ψ v p:=by
  rw [← sum_subset (subset_univ S) fun p _ hp => by simp [hl p hp]]
  refine Prod.ext ?_ (funext fun i => ?_)
  · have e:pg x U S l = ∑ p∈S,(C (l p) * Z x (S.erase p)) • ((1,fun i => C (U p i)):Vec B W):=by
      refine Prod.ext (by simp [pg,Prod.fst_sum,Z]) (funext fun i => ?_)
      simp only [pg,Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Z,map_mul]
      exact sum_congr rfl fun p _ => by ring
    show inv _ (defect ψ v _)=_
    rw [e,map_sum,map_sum,Prod.fst_neg,Prod.fst_sum,← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have e2:C (l p) * Z x (S.erase p) * (C (x p) - X)=Z x S * (- C (l p)):=by
      rw [Z_eq S,PinProtocolCounts.Z_erase hp,Z_eq]; ring
    rw [map_smul,← smul_inv (hM.lin' (x p)) (defect ψ v _),← mul_smul,e2,mul_smul,inv_smul (hM.Z x S),
      neg_smul,← algebraMap_eq,algebraMap_smul]
    rfl
  · show - ((∑ p∈S,_:B[X])).coeff _=_
    simp only [Prod.snd_neg,Prod.snd_sum,Pi.neg_apply,Finset.sum_apply,finsetSum_coeff,coeff_C_mul]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have:=(PinProtocolCounts.Z_monic (x:=x) (S:=S.erase p)).coeff_natDegree
    rw [PinProtocolCounts.Z_deg,card_erase_of_mem hp] at this
    rw [show (∏ s'∈S.erase p,(X - C (x s'):B[X])).coeff ((Finset.card S) - 1)=1 from this,mul_one]
    rfl
lemma IS_eq (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) :
    IS d x U O ψ v S=PinProtocolCounts.I x d (word x U O ψ v) S:=by
  ext a
  constructor
  · rintro ⟨φ,h,rfl⟩
    obtain ⟨l,hl,rfl⟩:=ex_pg hS hd h
    rw [syn_pg hM hl.1]
    exact neg_mem ⟨l,hl,Fintype.linearCombination_apply _ _ _⟩
  · rintro ⟨l,hl,rfl⟩
    rw [← neg_mem_iff,Fintype.linearCombination_apply,← syn_pg hM hl.1]
    exact ⟨_,pg_mem hd hl,rfl⟩
lemma NS_eq (hM:Gap B M 2) (hd:d≤(Finset.card S)) :
    NS d x U O ψ v S=VS d x U S ⊓ LinearMap.ker (syn x O ψ v S):=by
  ext φ
  rw [mem_NS,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun h => ⟨fun ⟨h1,h2⟩ => Prod.ext ?_ (funext fun i => ?_),fun e => ⟨?_,fun i hi => ?_⟩⟩
  · show inv _ _=0
    rw [h1,map_zero]
  · exact neg_eq_zero.2 (coeff_eq_zero_of_degree_lt (h2 i i.2))
  · have e1:inv (Z x S) (defect ψ v φ)=0:=congrArg Prod.fst e
    rw [← smul_inv (hM.Z x S) (defect ψ v φ),e1,smul_zero]
  · have e2:(φ.2 i).coeff ((Finset.card S) - 1)=0:=neg_eq_zero.1 (congrFun (congrArg Prod.snd e) ⟨i,hi⟩)
    have h3:=h.2.1 i
    rw [degree_lt_iff_coeff_zero] at h3 ⊢
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · exact e2
    · exact h3 m (by lia)
lemma mem_NS_pg (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) {φ:Vec B W}:φ∈NS d x U O ψ v S ↔
    ∃ l∈dual x d S,∑ p,l p • word x U O ψ v p=0∧φ=pg x U S l:=by
  rw [NS_eq hM hd]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨l,hl,rfl⟩:=ex_pg hS hd h
    exact ⟨l,hl,neg_eq_zero.1 ((syn_pg hM hl.1).symm.trans e),rfl⟩
  · rintro ⟨l,hl,e,rfl⟩
    exact ⟨pg_mem hd hl,(syn_pg hM hl.1).trans (neg_eq_zero.2 e)⟩
lemma NS_le:NS d x U O ψ v S≤VS d x U S:=fun _ h => (mem_NS.1 h).1
theorem cost_add (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) :
    cost d x U O ψ v S + finrank B (NS d x U O ψ v S)=(Finset.card S) - d:=by
  have:=VS_fin (U:=U) hS hd
  rw [NS_eq hM hd,← VS_rank (U:=U) hS hd]
  exact SampledLists.rank_null _ _
theorem agrees_iff (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) {s:ℕ} (γ:M × (O→B) →ₗ[B] Fin s→B) :
    (∃ g,∀ p∈S,Agrees d x U O ψ v γ g p) ↔ ∀ a∈IS d x U O ψ v S,γ a=0:=by
  have key : ∀ (D g:B[X]) (a:Fin s),(D * g).degree < (Finset.card S) →
      (∀ p∈S,g.eval (x p)=γ (word x U O ψ v p) a) →
      γ (syn x O ψ v S (pg x U S (chk x S D))) a = - (D * g).coeff ((Finset.card S) - 1):=fun D g a h hg => by
    rw [syn_pg hM (l:=chk x S D) fun p hp => if_neg hp,← chk_sum hS h]
    simp only [map_neg,map_sum,map_smul,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    by_cases hp:p∈S
    · rw [hg p hp]
    · simp [chk,hp]
  constructor
  · rintro ⟨g,hg⟩ _ ⟨φ,h,rfl⟩
    funext a
    have e:φ=pg x U S (chk x S φ.1):=(VS_bij hS hd).injOn h (pg_mem hd (chk_dual hS hd h.1))
      (pg_chk hS hd h.1).symm
    have h1:(φ.1 * (g a).1).degree < ((Finset.card S) - 1:ℕ):=by
      rcases (PolyMultLevels.deg_lt_iff _ _).1 h.1 with h0 | h0
      · simp [h0]
      · exact PolyMultLevels.deg_mul_lt le_rfl (mem_degreeLT.1 (g a).2) (by lia)
    rw [e,key _ _ a (PolyMultLevels.deg_lt_mono h1 (Nat.sub_le _ _)) fun p hp => hg p hp a,
      coeff_eq_zero_of_degree_lt h1]
    simp
  · intro h
    have hg : ∀ a,Lagrange.interpolate S x (fun p => γ (word x U O ψ v p) a)∈degreeLT B d:=fun a => by
      set g:=Lagrange.interpolate S x (fun p => γ (word x U O ψ v p) a)
      have h1:g.degree < (Finset.card S):=Lagrange.degree_interpolate_lt _ hS
      rw [mem_degreeLT,PolyMultLevels.deg_lt_iff] at *
      by_contra hc
      push Not at hc
      have h2:=h1.resolve_left hc.1
      have hD:(X ^ ((Finset.card S) - 1 - g.natDegree):B[X]).degree < ((Finset.card S) - d:ℕ):=by
        rw [degree_X_pow]; exact_mod_cast by lia
      have:=key (X ^ ((Finset.card S) - 1 - g.natDegree)) g a (PolyMultLevels.deg_mul_lt (n:=g.natDegree + 1) (natDegree_X_pow_le _)
        ((PolyMultLevels.deg_lt_iff _ _).2 (.inr (by lia))) (by lia))
        fun p hp => Lagrange.eval_interpolate_at_node _ hS hp
      rw [h _ ⟨_,pg_mem hd (chk_dual hS hd hD),rfl⟩,coeff_X_pow_mul',if_pos (by lia),
        show (Finset.card S) - 1 - ((Finset.card S) - 1 - g.natDegree)=g.natDegree by lia] at this
      exact hc.1 (by simpa using this)
    exact ⟨fun a => ⟨_,hg a⟩,fun p hp a => Lagrange.eval_interpolate_at_node _ hS hp⟩
theorem Pr_kills [Fintype B] {A:Type} [AddCommGroup A] [Module B A] [Finite A] (V:Submodule B A) (s:ℕ) :
    Pr (fun γ:A →ₗ[B] Fin s→B => ∀ a∈V,γ a=0)=1 / (Fintype.card B:ℝ) ^ (s * finrank B V):=by
  have:Module.Finite B V:=Module.Finite.of_finite
  let r:(A →ₗ[B] Fin s→B) →+ (V →ₗ[B] Fin s→B):=(LinearMap.lcomp B _ V.subtype).toAddMonoidHom
  have hr:Function.Surjective r:=fun f => LinearMap.exists_extend f
  have c1:Nat.card (V →ₗ[B] Fin s→B)=Fintype.card B ^ (s * finrank B V):=by
    rw [← Nat.card_congr ((finBasis B V).constr B (M':=Fin s→B)).toEquiv]; simp [pow_mul]
  have c2:=AddSubgroup.card_mul_index r.ker
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.2 hr,AddSubgroup.card_top,c1] at c2
  have c3:Nat.card r.ker = #{γ:A →ₗ[B] Fin s→B | ∀ a∈V,γ a=0}:=by
    rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_)
    simp [r,LinearMap.ext_iff]
  have hG:0 < Fintype.card B:=Fintype.card_pos
  unfold Pr
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_pos.ne') (by positivity),one_mul]
  norm_cast
  rw [← Nat.card_eq_fintype_card (α:=A →ₗ[B] Fin s→B),← c2,c3]
theorem VS_up (hS:Tr x S) (h:T ⊆ S) (hd:d≤(Finset.card T)) {φ:Vec B W} (hφ:φ∈VS d x U T) :
    Z x (S \ T) • φ∈VS d x U S:=by
  obtain ⟨l,hl,rfl⟩:=ex_pg (PinProtocolCounts.Tr.mono hS h) hd hφ
  rw [← pg_sub h hl.1]
  exact pg_mem (hd.trans (card_le_card h)) (PinProtocolCounts.dual_mono h hl)
theorem NS_up (hM:Gap B M 2) (hS:Tr x S) (h:T ⊆ S) (hd:d≤(Finset.card T)) {φ:Vec B W}
    (hφ:φ∈NS d x U O ψ v T):Z x (S \ T) • φ∈NS d x U O ψ v S:=by
  obtain ⟨l,hl,e,rfl⟩:=(mem_NS_pg hM (PinProtocolCounts.Tr.mono hS h) hd).1 hφ
  exact (mem_NS_pg hM hS (hd.trans (card_le_card h))).2 ⟨l,PinProtocolCounts.dual_mono h hl,e,(pg_sub h hl.1).symm⟩
theorem IS_mono (hM:Gap B M 2) (hS:Tr x S) (h:T ⊆ S) (hd:d≤(Finset.card T)) :
    IS d x U O ψ v T≤IS d x U O ψ v S:=by
  rw [IS_eq hM hS (hd.trans (card_le_card h)),IS_eq hM (PinProtocolCounts.Tr.mono hS h) hd]
  exact PinProtocolCounts.I_mono h
variable [Finite B]
lemma cost_mono (hM:Gap B M 2) (hS:Tr x S) (h:T ⊆ S) (hd:d≤(Finset.card T)) :
    cost d x U O ψ v T≤cost d x U O ψ v S :=
  have:Module.Finite B (M × (O→B)):=Module.Finite.of_finite
  Submodule.finrank_mono (IS_mono hM hS h hd)
theorem cost_base (hM:Gap B M 2) (hS:Tr x S) {S₀:Finset ι} (h:S₀ ⊆ S) (hd:(Finset.card S₀)=d) {ν:ℕ}
    (hν:ν≤cost d x U O ψ v S) : ∃ T ⊆ S,S₀ ⊆ T∧(Finset.card T)=d + ν∧cost d x U O ψ v T=ν:=by
  have:Module.Finite B (M × (O→B)):=Module.Finite.of_finite
  rw [cost,IS_eq hM hS (hd ▸ card_le_card h)] at hν
  obtain ⟨T,h1,h2,h3,h4⟩:=PinProtocolCounts.greedy hS h hd ν hν
  refine ⟨T,h1,h2,h3,?_⟩
  rw [cost,IS_eq hM (PinProtocolCounts.Tr.mono hS h1) (by lia)]
  exact le_antisymm (PinProtocolCounts.I_rank (PinProtocolCounts.Tr.mono hS h1) h3.le) h4
omit [Finite B] in
theorem deletion (Good:Finset ι→Prop) {l j:ℕ} (hS:Good S)
    (up : ∀ T T',T ⊆ T'→T' ⊆ S→Good T→Good T')
    (ex : ∀ E ⊆ S,Good E → ∀ S₀ ⊆ E,(Finset.card S₀)=d → ∃ T ⊆ E,S₀ ⊆ T∧(Finset.card T)≤d + l∧Good T)
    (h1:l≤j) (h2:d + j≤(Finset.card S)) :
    ((Finset.card S) - l).choose ((Finset.card S) - d - j) ≤ #{T∈powersetCard (d + j) S | Good T}:=by
  have:=SampledLists.up_aux Good (d + j - l) l S up (fun E hE g _ C hC hc => by
    obtain ⟨S₀,s1,s2⟩:=exists_subset_card_eq (s:=C) (n:=d) (by lia)
    obtain ⟨T,t1,t2,t3,t4⟩:=ex E hE g S₀ (s1.trans hC) s2
    refine ⟨T∪C,union_subset t1 hC,subset_union_right,?_,
      up _ _ subset_union_left ((union_subset t1 hC).trans hE) t4⟩
    have:=card_union_add_card_inter T C
    have:=card_le_card (subset_inter t2 s1)
    lia) _ ∅ S rfl Subset.rfl (empty_subset _) (by simp) (by lia) hS
  rw [show d + j - l + l=d + j by lia] at this
  simp only [card_empty,Nat.sub_zero,empty_subset,true_and] at this
  rw [← Nat.choose_symm (by lia),show (Finset.card S) - l - ((Finset.card S) - d - j)=d + j - l by lia]
  convert this
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
open PinProtocolCounts (dual pg cross)
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d:ℕ} {x:ι→B} {U:ι→W→B}
  {S T:Finset ι}
theorem cand_count {n As i u:ℕ} (hn:Fintype.card ι≤n) (h:d + 1 + i + u≤As) (P:Finset (Vec B W))
    (hP : ∀ φ∈P,IsFrac φ∧nrm d φ≤ i∧miss x U As φ≤u) :
    ((Finset.card P):ℝ)≤LL (Fintype.card B) n d As i u:=by
  refine le_csInf ⟨_,i + 1,⟨by lia,by lia⟩,rfl⟩ ?_
  rintro _ ⟨j,⟨h1,h2⟩,rfl⟩
  have:=SampledLists.class_card3 x U (κ:=d) (a:=As) (σ:=i) (u:=u) (m:=j) h1 (by lia) (by lia) P
    fun φ h => ⟨isFrac_iff.1 (hP φ h).1,(hP φ h).2.1,(miss_eq As φ).symm.trans_le (hP φ h).2.2⟩
  have h3:(((Finset.card P):ℚ):ℝ)≤(SampledLists.LaFitted (Fintype.card B) (Fintype.card ι) d As i u j:ℚ):=by exact_mod_cast this
  unfold SampledLists.LaFitted at h3
  push_cast at h3
  refine h3.trans ?_
  have hQ:(1:ℝ) < Fintype.card B:=by exact_mod_cast Fintype.one_lt_card
  have h4:(0:ℝ)≤((Fintype.card B:ℝ) ^ (2 * i + 2 - j) - 1) / (Fintype.card B - 1) :=
    div_nonneg (sub_nonneg.2 (one_le_pow₀ hQ.le)) (by linarith)
  rw [Lj,mul_comm]
  gcongr
omit [Fintype B] in
lemma nrm_smul_lt {φ:Vec B W} (h0:φ.1≠0) {f:B[X]} (hf:f≠0) {j:ℕ} (h:f • φ∈Lev d x U S j) :
    f.natDegree + nrm d φ < j:=by
  have h1:(f * φ.1).natDegree < j:=((PolyMultLevels.deg_lt_iff _ _).1 h.1).resolve_left (mul_ne_zero hf h0)
  rw [natDegree_mul hf h0] at h1
  have:PinProtocolCounts.nrm d φ≤j - 1 - f.natDegree:=PinProtocolCounts.nrm_le.2 ⟨by lia,fun i => by
    by_cases hi:φ.2 i=0
    · simp [hi]
    · have h2:(f * φ.2 i).natDegree < d + j :=
        ((PolyMultLevels.deg_lt_iff _ _).1 (h.2.1 i)).resolve_left (mul_ne_zero hf hi)
      rw [natDegree_mul hf hi] at h2
      lia⟩
  rw [nrm_eq]; lia
omit [Fintype B] in
lemma smul_mem_Lev {φ:Vec B W} {f:B[X]} {j:ℕ} (h:f.natDegree + nrm d φ < j)
    (hS : ∀ p∈S,Fits x U φ p):f • φ∈Lev d x U S j:=by
  obtain ⟨h1,h2⟩:=(PinProtocolCounts.nrm_le (κ:=d) (π:=φ)).1 le_rfl
  rw [← nrm_eq] at h1 h2
  refine ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (natDegree_mul_le.trans_lt (by lia))),fun i =>
    (PolyMultLevels.deg_lt_iff _ _).2 (.inr (natDegree_mul_le.trans_lt (by have:=h2 i; lia))),fun p hp i => ?_⟩
  simp [mul_assoc,hS p hp i]
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O:Finset W} {ψ:W→M} {v:M}
theorem whole_frac (hS:Tr x S) (hd:d≤(Finset.card S)) {𝒦:Submodule B (Vec B W)} (h:𝒦≤VS d x U S)
    (h0:𝒦 ≠ ⊥) (h1 : ¬ Rank2 𝒦) : ∃ φ,IsFrac φ ∧ ∀ χ∈𝒦,∃ f:B[X],χ=f • φ:=by
  obtain ⟨a,ha,a0⟩:=(Submodule.ne_bot_iff _).1 h0
  have a1:a.1≠0:=fun e => a0 (Lev_det hS (by lia) (h ha) e)
  obtain ⟨g,φ,h3,h4,h5⟩:=PinProtocolCounts.reduce a a1
  have g0:g≠0:=by rintro rfl; simp [h4] at a1
  refine ⟨φ,isFrac_iff.2 h3,fun χ hχ => ?_⟩
  have e:cross a χ=0:=by
    by_contra e; exact h1 ⟨a,ha,χ,hχ,indep_of_cross e⟩
  have e' : ∀ i,φ.2 i * χ.1 - χ.2 i * φ.1=0:=fun i => by
    have:a.2 i * χ.1 - χ.2 i * a.1=0:=congrFun e i
    rw [h4,h5] at this
    exact (mul_eq_zero.1 (show g * _=0 by linear_combination this)).resolve_left g0
  obtain ⟨f,hf⟩:=PinProtocolCounts.red_dvd (π':=χ) h3 (funext e')
  refine ⟨f,Prod.ext (by simp [hf,mul_comm]) (funext fun i => mul_left_cancel₀ h3.1.ne_zero ?_)⟩
  have:=e' i
  rw [hf] at this
  simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  linear_combination -this
lemma whole_dvd (hM:Gap B M 2) (hS:Tr x S) {φ:Vec B W} {G f:B[X]}
    (hG : ∀ f:B[X],f • defect ψ v φ=0→G∣f) (h:f • φ∈NS d x U O ψ v S) :
    ∃ k,f=k * (Z x {p∈S | ¬ Fits x U φ p} * G):=by
  obtain ⟨h1,h2,-⟩:=mem_NS.1 h
  obtain ⟨f₁,rfl⟩:Z x {p∈S | ¬ Fits x U φ p}∣f :=
    PinProtocolCounts.Z_dvd (PinProtocolCounts.Tr.mono hS (filter_subset _ _)) fun p hp => by
      obtain ⟨hp,hn⟩:=mem_filter.1 hp
      by_contra e
      refine hn fun i => mul_left_cancel₀ e ?_
      simpa [mul_assoc] using h1.2.2 p hp i
  rw [map_smul,mul_smul] at h2
  obtain ⟨k,rfl⟩:=hG _ (hM.Z x _ _ h2)
  exact ⟨k,by ring⟩
theorem whole_cost (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) {φ:Vec B W} (hφ:IsFrac φ)
    (h0:NS d x U O ψ v S ≠ ⊥) (h : ∀ χ∈NS d x U O ψ v S,∃ f:B[X],χ=f • φ) :
    nrm d φ + #{p∈S | ¬ Fits x U φ p} + ord B (defect ψ v φ)≤cost d x U O ψ v S ∧
      cost d x U O ψ v S < (Finset.card S) - d:=by
  obtain ⟨G,g1,g2,g3,g4⟩:=ord_spec (B:=B) (defect ψ v φ)
  set H:=Z x {p∈S | ¬ Fits x U φ p} * G
  have hH:H.Monic:=PinProtocolCounts.Z_monic.mul g1
  have dH:H.natDegree = #{p∈S | ¬ Fits x U φ p} + ord B (defect ψ v φ):=by
    rw [← g3,← PinProtocolCounts.Z_deg (x:=x)]; exact PinProtocolCounts.Z_monic.natDegree_mul g1
  have key : ∀ χ∈NS d x U O ψ v S,χ≠0 → ∃ k:B[X],χ=k • H • φ ∧
      k.natDegree + H.natDegree + nrm d φ < (Finset.card S) - d:=fun χ hχ c0 => by
    obtain ⟨f,rfl⟩:=h χ hχ
    obtain ⟨k,rfl⟩:=whole_dvd hM hS g4 hχ
    have k0:k≠0:=by rintro rfl; simp at c0
    have:=nrm_smul_lt hφ.1.ne_zero (mul_ne_zero k0 hH.ne_zero) (NS_le hχ)
    rw [natDegree_mul k0 hH.ne_zero] at this
    exact ⟨k,mul_smul _ _ _,this⟩
  obtain ⟨a,ha,a0⟩:=(Submodule.ne_bot_iff _).1 h0
  obtain ⟨-,-,k1⟩:=key a ha a0
  have le:NS d x U O ψ v S≤(degreeLT B ((Finset.card S) - d - H.natDegree - nrm d φ)).map
      ((LinearMap.toSpanSingleton B[X] _ (H • φ)).restrictScalars B):=fun χ hχ => by
    by_cases c0:χ=0
    · exact c0 ▸ zero_mem _
    · obtain ⟨k,e,hk⟩:=key χ hχ c0
      exact ⟨k,mem_degreeLT.2 ((PolyMultLevels.deg_lt_iff _ _).2 (.inr (by lia))),e.symm⟩
  have:FiniteDimensional B (degreeLT B ((Finset.card S) - d - H.natDegree - nrm d φ)) :=
    (degreeLTEquiv B _).symm.finiteDimensional
  have h2:=(Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  rw [(degreeLTEquiv B _).finrank_eq,finrank_fin_fun] at h2
  have h3:=cost_add (U:=U) (O:=O) (ψ:=ψ) (v:=v) hM hS hd
  have:=VS_fin (U:=U) hS hd
  have:FiniteDimensional B (NS d x U O ψ v S):=Submodule.finiteDimensional_of_le NS_le
  have h4:finrank B (NS d x U O ψ v S)≠0:=fun e => h0 (Submodule.finrank_eq_zero.1 e)
  lia
lemma canon (hM:Gap B M 2) (hS:Tr x S) {φ:Vec B W} (hφ:IsFrac φ) (hA : ∀ p∈S,Fits x U φ p)
    (hc:d + nrm d φ + ord B (defect ψ v φ) < (Finset.card S)) {y:ι} (hy:Fits x U φ y) (hy':y∉S) :
    ∃ μ∈dual x d (insert y S),μ y=1 ∧ ∑ p,μ p • word x U O ψ v p=0:=by
  have hD:φ.1.eval (x y)≠0:=(isFrac_iff.1 hφ).ne (v:=U) (PinProtocolCounts.mem_Ag.2 hy)
  by_cases hx : ∃ p∈S,x p=x y
  · obtain ⟨p,hp,e⟩:=hx
    have hU:U p=U y:=funext fun i => mul_left_cancel₀ hD (by rw [hy i,← e,hA p hp i])
    have ne:y≠p:=fun h => hy' (h ▸ hp)
    refine ⟨Pi.single y 1 - Pi.single p 1,⟨fun q hq => ?_,fun t _ => ?_⟩,by simp [ne],?_⟩
    · have:q≠p:=fun h => hq (h ▸ mem_insert_of_mem hp)
      have:q≠y:=fun h => hq (h ▸ mem_insert_self _ _)
      simp [*]
    · simp [sub_mul,Pi.single_apply,e]
    · simp [sub_smul,Pi.single_apply,ite_smul,word,e,hU]
  · obtain ⟨G,g1,g2,g3,g4⟩:=ord_spec (B:=B) (defect ψ v φ)
    have hT:Tr x (insert y S):=by
      rw [Tr,coe_insert,Set.injOn_insert (by simpa using hy')]
      exact ⟨hS,fun ⟨p,hp,e⟩ => hx ⟨p,hp,e⟩⟩
    have ci:=card_insert_of_notMem hy'
    have hF : ∀ p∈insert y S,Fits x U φ p:=by simpa [hy] using hA
    have hL:G • φ∈Lev d x U (insert y S) ((Finset.card S) - d):=smul_mem_Lev (by lia) hF
    have hN:G • φ∈NS d x U O ψ v (insert y S) :=
      mem_NS.2 ⟨smul_mem_Lev (by lia) hF,by rw [map_smul,g2],fun i _ =>
        PolyMultLevels.deg_lt_mono (hL.2.1 i) (by lia)⟩
    obtain ⟨l,l1,l2,l3⟩:=(mem_NS_pg hM hT (by lia)).1 hN
    have hG:G.eval (x y)≠0:=fun e => by
      obtain ⟨G',rfl⟩:=dvd_iff_isRoot.2 e
      have G0:G'≠0:=right_ne_zero_of_mul g1.ne_zero
      have:=natDegree_le_of_dvd (g4 G' (hM.lin (x y) _ (by rw [← mul_smul,g2]))) G0
      rw [natDegree_mul (X_sub_C_ne_zero _) G0,natDegree_X_sub_C] at this
      lia
    have hl:l y≠0:=fun e => by
      have h1:=PinProtocolCounts.P_eval (x:=x) (mem_insert_self y S) l
      have h2:G * φ.1=PinProtocolCounts.P x (insert y S) l:=congrArg Prod.fst l3
      rw [← h2,e,zero_mul,eval_mul] at h1
      exact mul_ne_zero hG hD h1
    refine ⟨(l y)⁻¹ • l,Submodule.smul_mem _ _ l1,by simp [hl],?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sum,l2,smul_zero]
theorem whole_image (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) {φ:Vec B W} (hφ:IsFrac φ)
    (h0:NS d x U O ψ v S ≠ ⊥) (h : ∀ χ∈NS d x U O ψ v S,∃ f:B[X],χ=f • φ)
    {S':Finset ι} (hS':Tr x S') (hd':d≤(Finset.card S')) (hT : ∀ p∈S',¬ Fits x U φ p→p∈S) :
    IS d x U O ψ v S'≤IS d x U O ψ v S:=by
  obtain ⟨h1,h2⟩:=whole_cost hM hS hd hφ h0 h
  have hc : #{p∈S | Fits x U φ p} + #{p∈S | ¬ Fits x U φ p}=(Finset.card S):=card_filter_add_card_filter_not _
  rw [IS_eq hM hS hd,IS_eq hM hS' hd']
  refine PinProtocolCounts.extend fun y hy => ?_
  obtain ⟨y1,y2⟩:=mem_sdiff.1 hy
  obtain ⟨μ,m1,m2,m3⟩:=canon (d:=d) (O:=O) (ψ:=ψ) (v:=v) (S:={p∈S | Fits x U φ p}) hM
    (PinProtocolCounts.Tr.mono hS (filter_subset _ _)) hφ (fun p hp => (mem_filter.1 hp).2) (by lia)
    (by_contra fun e => y2 (hT y y1 e)) fun e => y2 (mem_filter.1 e).1
  refine ⟨μ,PinProtocolCounts.dual_mono (insert_subset_insert _ (filter_subset _ _)) m1,m2,?_⟩
  rw [Fintype.linearCombination_apply,m3]
  exact zero_mem _
omit [Fintype B] in
lemma cross_smul (f g:B[X]) (a b:Vec B W):cross (f • a) (g • b)=(f * g) • cross a b:=by
  funext i; simp [cross]; ring
lemma rank2_up (hM:Gap B M 2) (hS:Tr x S) (h:T ⊆ S) (hd:d≤(Finset.card T)) (r:Rank2 (NS d x U O ψ v T)) :
    Rank2 (NS d x U O ψ v S):=by
  obtain ⟨a,ha,b,hb,e⟩:=(rank2_iff (PinProtocolCounts.Tr.mono hS h) (by lia) NS_le).1 r
  refine ⟨_,NS_up hM hS h hd ha,_,NS_up hM hS h hd hb,indep_of_cross ?_⟩
  rw [cross_smul]
  exact smul_ne_zero (mul_ne_zero PinProtocolCounts.Z_monic.ne_zero PinProtocolCounts.Z_monic.ne_zero) e
lemma rank2_small (hM:Gap B M 2) (hS:Tr x S) (h:T ⊆ S) {ν:ℕ} (hT:(Finset.card T)=d + ν)
    (c1:cost d x U O ψ v T=ν) (c2:cost d x U O ψ v S=ν) (r:Rank2 (NS d x U O ψ v S)) :
    ∃ y∈S,∃ y'∈S,Rank2 (NS d x U O ψ v (insert y (insert y' T))):=by
  have:Module.Finite B (M × (O→B)):=Module.Finite.of_finite
  have hTr:=PinProtocolCounts.Tr.mono hS h
  have hd:d≤(Finset.card S):=le_trans (by lia) (card_le_card h)
  have eI:IS d x U O ψ v T=IS d x U O ψ v S :=
    Submodule.eq_of_le_of_finrank_eq (IS_mono hM hS h (by lia)) (c1.trans c2.symm)
  rw [IS_eq hM hS hd,IS_eq hM hTr (by lia)] at eI
  have ex : ∀ y∈S \ T,∃ μ∈dual x d (insert y T),μ y=1 ∧ ∑ p,μ p • word x U O ψ v p=0:=by
    intro y hy
    obtain ⟨y1,y2⟩:=mem_sdiff.1 hy
    obtain ⟨μ,m1,m2⟩:=PinProtocolCounts.ex_dual (κ:=d) hTr (by lia) y2
    obtain ⟨l,l1,l2⟩:Fintype.linearCombination B (word x U O ψ v) μ∈PinProtocolCounts.I x d (word x U O ψ v) T:=by
      rw [eI]; exact ⟨μ,PinProtocolCounts.dual_mono (insert_subset y1 h) m1,rfl⟩
    refine ⟨μ - l,sub_mem m1 (PinProtocolCounts.dual_mono (subset_insert _ _) l1),by simp [m2,l1.1 y y2],?_⟩
    rw [← Fintype.linearCombination_apply,map_sub,l2,sub_self]
  choose! μ m1 m2 m3 using ex
  have sp : ∀ a∈NS d x U O ψ v S,∃ l:ι→B,a = ∑ y∈S \ T,C (l y) • pg x U S (μ y):=fun a ha => by
    obtain ⟨l,l1,l2,rfl⟩:=(mem_NS_pg hM hS hd).1 ha
    have e:=PinProtocolCounts.ker_zero (W:=word x U O ψ v) hTr hT.le
      (by rw [← IS_eq hM hTr (by lia)]; exact c1.ge) (PinProtocolCounts.decomp μ (fun y hy => ⟨m1 y hy,m2 y hy⟩) l1) (by
        rw [map_sub,map_sum,Fintype.linearCombination_apply,l2,zero_sub,neg_eq_zero]
        exact sum_eq_zero fun y hy => by rw [map_smul,Fintype.linearCombination_apply,m3 y hy,smul_zero])
    refine ⟨l,?_⟩
    conv_lhs => rw [sub_eq_zero.1 e]
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [PinProtocolCounts.pg_eq,map_sum,map_smul,Prod.fst_sum,Prod.smul_fst,smul_eq_C_mul,smul_eq_mul]
    · have:(fun s => (∑ y∈S \ T,l y • μ y) s * U s i) = ∑ y∈S \ T,l y • fun s => μ y s * U s i:=by
        funext s; simp [sum_mul,mul_assoc]
      refine (congrArg (PinProtocolCounts.P x S) this).trans ?_
      simp only [PinProtocolCounts.pg_eq,map_sum,map_smul,Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,
        Pi.smul_apply,smul_eq_C_mul,smul_eq_mul]
  by_contra hc
  push Not at hc
  have z : ∀ y∈S \ T,∀ y'∈S \ T,cross (pg x U S (μ y)) (pg x U S (μ y'))=0:=fun y hy y' hy' => by
    have s1:insert y (insert y' T) ⊆ S :=
      insert_subset (mem_sdiff.1 hy).1 (insert_subset (mem_sdiff.1 hy').1 h)
    have d1:=PinProtocolCounts.dual_mono (insert_subset_insert y (subset_insert y' T)) (m1 y hy)
    have d2:=PinProtocolCounts.dual_mono (subset_insert y _) (m1 y' hy')
    have hd1:d ≤ #(insert y (insert y' T)) :=
      le_trans (by lia) (card_le_card ((subset_insert _ _).trans (subset_insert _ _)))
    rw [pg_sub s1 d1.1,pg_sub s1 d2.1,cross_smul]
    by_contra e
    exact hc y (mem_sdiff.1 hy).1 y' (mem_sdiff.1 hy').1
      ⟨_,(mem_NS_pg hM (PinProtocolCounts.Tr.mono hS s1) hd1).2 ⟨_,d1,m3 y hy,rfl⟩,
        _,(mem_NS_pg hM (PinProtocolCounts.Tr.mono hS s1) hd1).2 ⟨_,d2,m3 y' hy',rfl⟩,
        indep_of_cross (right_ne_zero_of_smul e)⟩
  obtain ⟨a,ha,b,hb,e⟩:=(rank2_iff hS (by lia) NS_le).1 r
  obtain ⟨l,rfl⟩:=sp a ha
  obtain ⟨l',rfl⟩:=sp b hb
  refine e (funext fun i => ?_)
  simp only [cross,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,Pi.zero_apply]
  rw [mul_comm (∑ y∈S \ T,C (l' y) * _),sum_mul_sum,sum_mul_sum,← sum_sub_distrib]
  refine sum_eq_zero fun y hy => ?_
  rw [← sum_sub_distrib]
  refine sum_eq_zero fun y' hy' => ?_
  have:=congrFun (z y hy y' hy') i
  simp only [cross,Pi.zero_apply] at this
  linear_combination C (l y) * C (l' y') * this
theorem split_count (hM:Gap B M 2) (hS:Tr x S) {ν j:ℕ} (c:cost d x U O ψ v S=ν)
    (r:Rank2 (NS d x U O ψ v S)) (h1:ν + 2≤j) (h2:d + j≤(Finset.card S)) :
    ((Finset.card S) - ν - 2).choose ((Finset.card S) - d - j) ≤ #{T∈powersetCard (d + j) S |
      d≤(Finset.card T)∧cost d x U O ψ v T=ν∧Rank2 (NS d x U O ψ v T)}:=by
  have up : ∀ T T',T ⊆ T'→T' ⊆ S→d≤(Finset.card T)→cost d x U O ψ v T=ν→cost d x U O ψ v T'=ν :=
    fun T T' a b e f => le_antisymm (c ▸ cost_mono hM hS b (e.trans (card_le_card a)))
      (f ▸ cost_mono hM (PinProtocolCounts.Tr.mono hS b) a e)
  convert deletion (d:=d) (fun T => d≤(Finset.card T)∧cost d x U O ψ v T=ν∧Rank2 (NS d x U O ψ v T))
    ⟨by lia,c,r⟩ (fun T T' a b g => ⟨g.1.trans (card_le_card a),up T T' a b g.1 g.2.1,
      rank2_up hM (PinProtocolCounts.Tr.mono hS b) a g.1 g.2.2⟩) (fun E hE g S₀ s1 s2 => ?_) h1 h2
  obtain ⟨T,t1,t2,t3,t4⟩:=cost_base hM (PinProtocolCounts.Tr.mono hS hE) s1 s2 g.2.1.ge
  obtain ⟨y,hy,y',hy',r'⟩:=rank2_small hM (PinProtocolCounts.Tr.mono hS hE) t1 t3 t4 g.2.1 g.2.2
  have s3:T ⊆ insert y (insert y' T):=(subset_insert _ _).trans (subset_insert _ _)
  have s4:=insert_subset hy (insert_subset hy' t1)
  refine ⟨_,s4,t2.trans s3,?_,le_trans (by lia) (card_le_card s3),
    up T _ s3 (s4.trans hE) (by lia) t4,r'⟩
  have:=card_insert_le y (insert y' T)
  have:=card_insert_le y' T
  lia
theorem cost_count (hM:Gap B M 2) (hS:Tr x S) {ρ:ℕ} (c:ρ≤cost d x U O ψ v S) (h2:d + ρ≤(Finset.card S)) :
    ((Finset.card S) - ρ).choose d ≤ #{T∈powersetCard (d + ρ) S | d≤(Finset.card T)∧ρ≤cost d x U O ψ v T}:=by
  rw [← Nat.choose_symm (by lia),show (Finset.card S) - ρ - d=(Finset.card S) - d - ρ by lia]
  convert deletion (d:=d) (fun T => d≤(Finset.card T)∧ρ≤cost d x U O ψ v T) ⟨by lia,c⟩
    (fun T T' a b g => ⟨g.1.trans (card_le_card a),g.2.trans (cost_mono hM (PinProtocolCounts.Tr.mono hS b) a g.1)⟩)
    (fun E hE g S₀ s1 s2 => ?_) le_rfl h2
  obtain ⟨T,t1,t2,t3,t4⟩:=cost_base hM (PinProtocolCounts.Tr.mono hS hE) s1 s2 g.2
  exact ⟨T,t1,t2,t3.le,by lia,t4.ge⟩
omit [Fintype B] in
lemma Rank2.two_le {𝒦:Submodule B (Vec B W)} [FiniteDimensional B 𝒦] (h:Rank2 𝒦):2≤finrank B 𝒦:=by
  obtain ⟨a,ha,b,hb,e⟩:=h
  have:LinearIndependent B ![(⟨a,ha⟩:𝒦),⟨b,hb⟩]:=by
    rw [LinearIndependent.pair_iff] at e ⊢
    intro s t h
    have:=e (C s) (C t) (by
      rw [← algebraMap_eq,algebraMap_smul,algebraMap_smul]; exact congrArg Subtype.val h)
    simpa using this
  simpa using this.fintype_card_le_finrank
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg)
open PinProtocolCounts (cross)
lemma markov {Ω:Type} [Fintype Ω] {f:Ω→ℝ} (hf : ∀ o,0≤f o) {c:ℝ} (hc:0 < c) :
    Pr (fun o => c≤f o)≤Ex f / c:=by
  rw [PolyMultLevels.Pr_eq_sum,Ex,div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_div]
  refine sum_le_sum fun o _ => ?_
  split_ifs with h
  · exact (one_le_div hc).2 h
  · exact div_nonneg (hf o) hc.le
lemma Ex_sum {Ω τ:Type} [Fintype Ω] (Ts:Finset τ) (f:τ→Ω→ℝ) :
    Ex (fun o => ∑ t∈Ts,f t o) = ∑ t∈Ts,Ex (f t):=by
  simp only [Ex]; rw [sum_comm,sum_div]
lemma Ex_mul {Ω:Type} [Fintype Ω] (c:ℝ) (f:Ω→ℝ):Ex (fun o => c * f o)=c * Ex f:=by
  simp only [Ex]; rw [← mul_sum,mul_div_assoc]
lemma Ex_card {Ω τ:Type} [Fintype Ω] (Ts:Finset τ) (ev:τ→Ω→Prop) :
    Ex (fun o => (#{t∈Ts | ev t o}:ℝ)) = ∑ t∈Ts,Pr (ev t):=by
  simp only [card_filter,Nat.cast_sum,Ex_sum,PolyMultLevels.Pr_eq_sum]
  simp [Ex]
lemma Pr_union {Ω τ:Type} [Fintype Ω] (Ts:Finset τ) (ev:τ→Ω→Prop) :
    Pr (fun o => ∃ t∈Ts,ev t o) ≤ ∑ t∈Ts,Pr (ev t):=by
  simpa using Pr_count Ts ev one_pos fun a ⟨t,h1,h2⟩ => card_pos.2 ⟨t,mem_filter.2 ⟨h1,h2⟩⟩
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r:ℕ} {x:ι→B}
  {U:ι→W→B}
lemma tail {u:ℕ} (hn:Fintype.card ι≤n) {q:ℝ} (hq:0≤q) :
    ∑ T∈({T | u≤(Finset.card T)}:Finset (Finset ι)),q ^ (Finset.card T)≤Real.exp (n * q) * n ^ u / u.factorial * q ^ u:=by
  rw [sum_filter,← powerset_univ,sum_powerset_apply_card fun m => if u≤m then q ^ m else 0]
  simp only [smul_ite,smul_zero]
  rw [← sum_filter,show {m∈range (#(univ:Finset ι) + 1) | u≤m}=Ico u (#(univ:Finset ι) + 1) by
    ext m; simp [and_comm],sum_Ico_eq_sum_range]
  calc _ ≤ ∑ l∈range (#(univ:Finset ι) + 1 - u),(n * q) ^ l / l.factorial * (n ^ u / u.factorial * q ^ u):=by
        refine sum_le_sum fun l _ => ?_
        have h1:((#(univ:Finset ι)).choose (u + l):ℝ)≤n ^ (u + l) / (u.factorial * l.factorial:ℕ):=by
          refine (Nat.choose_le_pow_div _ _).trans ?_
          gcongr
          · exact hn
          · exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add u l)
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
        push_cast
        field_simp
        ring
    _≤_:=by
        rw [← sum_mul,mul_div_assoc,mul_assoc]
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _
section
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O:Finset W} {ψ:W→M} {v:M}
lemma Pr_kills_le {S:Finset ι} {ν:ℕ} (h:ν≤cost d x U O ψ v S) :
    Pr (fun γ:M × (O→B) →ₗ[B] Fin s→B => ∀ a∈IS d x U O ψ v S,γ a=0) ≤
      1 / (Fintype.card B:ℝ) ^ (s * ν):=by
  have:=Q_gt (B:=B)
  rw [Pr_kills]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ this.le (Nat.mul_le_mul_left _ h))
def Wh (d:ℕ) (x:ι→B) (U:ι→W→B) (O:Finset W) (ψ:W→M) (v:M) (As:ℕ) (φ:Vec B W)
    (S:Finset ι):Prop :=
  Tr x S∧(Finset.card S)=As∧NS d x U O ψ v S ≠ ⊥ ∧ ∀ χ∈NS d x U O ψ v S,∃ f:B[X],χ=f • φ
lemma Pr_whole (hM:Gap B M 2) (hn:Fintype.card ι≤n) (hA:d≤As) {φ:Vec B W} (hφ:IsFrac φ) (u:ℕ) :
    Pr (fun γ:M × (O→B) →ₗ[B] Fin s→B => ∃ S,Wh d x U O ψ v As φ S∧u ≤ #{p∈S | ¬ Fits x U φ p} ∧
      ∀ a∈IS d x U O ψ v S,γ a=0) ≤
      wt (Fintype.card B) n s (nrm d φ) u / Fintype.card B ^ (s * ord B (defect ψ v φ)):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_mono fun γ ⟨S,h1,h2,h3⟩ => ?_).trans ((Pr_union ({T | u≤(Finset.card T)}:Finset (Finset ι))
    fun T (γ:M × (O→B) →ₗ[B] Fin s→B) => ∃ S,Wh d x U O ψ v As φ S∧{p∈S | ¬ Fits x U φ p}=T ∧
      ∀ a∈IS d x U O ψ v S,γ a=0).trans ?_)
  swap
  · exact ⟨_,by simpa using h2,S,h1,rfl,h3⟩
  calc _ ≤ ∑ T∈({T | u≤(Finset.card T)}:Finset (Finset ι)),(1 / (Fintype.card B:ℝ) ^ s) ^ (Finset.card T) *
          (1 / Fintype.card B ^ (s * (nrm d φ + ord B (defect ψ v φ)))):=by
        refine sum_le_sum fun T _ => ?_
        by_cases h : ∃ S,Wh d x U O ψ v As φ S∧{p∈S | ¬ Fits x U φ p}=T
        · obtain ⟨S₀,⟨a1,a2,a3,a4⟩,rfl⟩:=h
          refine (Pr_mono fun γ ⟨S,⟨b1,b2,b3,b4⟩,b5,b6⟩ a ha => b6 a (whole_image hM b1 (by lia) hφ b3 b4
            a1 (by lia) (fun p hp hf => filter_subset _ _ (b5 ▸ mem_filter.2 ⟨hp,hf⟩)) ha)).trans
            ((Pr_kills_le (whole_cost hM a1 (by lia) hφ a3 a4).1).trans (le_of_eq ?_))
          ring
        · rw [Pr_false fun γ ⟨S,h1,h2,_⟩ => h ⟨S,h1,h2⟩]
          positivity
    _≤_:=by
        rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (tail hn (by positivity)) (by positivity)).trans (le_of_eq ?_)
        rw [wt,w0,mul_one_div]
        ring_nf
lemma Pr_high (hM:Gap B M 2) (hn:Fintype.card ι≤n) {ρ:ℕ} (hA:d + ρ≤As) :
    Pr (fun γ:M × (O→B) →ₗ[B] Fin s→B => ∃ S,Tr x S∧(Finset.card S)=As∧ρ≤cost d x U O ψ v S ∧
      ∀ a∈IS d x U O ψ v S,γ a=0)≤bb n d As ρ / Fintype.card B ^ (s * ρ):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_count {T∈powersetCard (d + ρ) (univ:Finset ι) | ρ≤cost d x U O ψ v T}
    (fun T γ => ∀ a∈IS d x U O ψ v T,γ a=0) (Nat.choose_pos (by lia:d≤As - ρ))
    fun γ ⟨S,h1,h2,h3,h4⟩ => ?_).trans ?_
  swap
  · subst h2
    refine (cost_count hM h1 h3 hA).trans (card_le_card fun T hT => ?_)
    simp only [mem_filter,mem_powersetCard] at hT ⊢
    exact ⟨⟨⟨subset_univ _,hT.1.2⟩,hT.2.2⟩,fun a ha => h4 a (IS_mono hM h1 hT.1.1 hT.2.1 ha)⟩
  · rw [bb,div_right_comm]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_le (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul,mul_one_div]
    gcongr
    exact (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
end
variable {R R':Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
  [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
  {O:Finset W} {ψ:W→R} {v:R} {ψ':W→R'} {v':R'}
omit [Fintype B] [Finite R] [Finite R'] in
lemma defect_pair (φ:Vec B W) :
    defect (fun i => (ψ i,ψ' i)) (v,v') φ=(defect ψ v φ,defect ψ' v' φ) :=
  Prod.ext (by simp [defect_apply,Prod.fst_sum]) (by simp [defect_apply,Prod.snd_sum])
noncomputable def spSet (d:ℕ) (x:ι→B) (U:ι→W→B) (ψ:W→R) (j ν:ℕ):Finset (Finset ι) :=
  {T∈{T∈powersetCard (d + j) univ | Tr x T} | ∃ v:R,
    finrank B (VS d x U T)≤finrank B (kerOn ψ v (VS d x U T)) + ν∧Rank2 (kerOn ψ v (VS d x U T))}
lemma Pr_split (hM:Gap B (R × R') 2) {ν j:ℕ} (h1:ν + 2≤j) (h2:d + j≤As) :
    Pr (fun γ:(R × R') × (O→B) →ₗ[B] Fin s→B => ∃ S,Tr x S∧(Finset.card S)=As ∧
      cost d x U O (fun i => (ψ i,ψ' i)) (v,v') S=ν∧Rank2 (NS d x U O (fun i => (ψ i,ψ' i)) (v,v') S) ∧
      ∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') S,γ a=0) ≤
      1 / (Fintype.card B ^ (s * ν) * (As - ν - 2).choose (As - d - j)) * #(spSet d x U ψ j ν):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_count {T∈spSet d x U ψ j ν | ν≤cost d x U O (fun i => (ψ i,ψ' i)) (v,v') T}
    (fun T γ => ∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') T,γ a=0)
    (Nat.choose_pos (by lia:As - d - j≤As - ν - 2)) fun γ ⟨S,a1,a2,a3,a4,a5⟩ => ?_).trans ?_
  swap
  · subst a2
    refine (split_count hM a1 a3 a4 h1 h2).trans (card_le_card fun T hT => ?_)
    simp only [spSet,mem_filter,mem_powersetCard] at hT ⊢
    obtain ⟨⟨t1,t2⟩,t3,t4,t5⟩:=hT
    have hT:=PinProtocolCounts.Tr.mono a1 t1
    have le:NS d x U O (fun i => (ψ i,ψ' i)) (v,v') T≤kerOn ψ v (VS d x U T):=fun φ h =>
      ⟨NS_le h,congrArg Prod.fst ((defect_pair φ).symm.trans (mem_NS.1 h).2.1)⟩
    refine ⟨⟨⟨⟨⟨subset_univ _,t2⟩,hT⟩,v,?_,?_⟩,t4.ge⟩,fun a ha => a5 a (IS_mono hM a1 t1 t3 ha)⟩
    · have:=VS_fin (U:=U) hT t3
      have:FiniteDimensional B (kerOn ψ v (VS d x U T)):=Submodule.finiteDimensional_of_le inf_le_left
      have:=Submodule.finrank_mono le
      have:=cost_add (U:=U) (O:=O) (ψ:=fun i => (ψ i,ψ' i)) (v:=(v,v')) hM hT t3
      rw [VS_rank hT t3]
      lia
    · obtain ⟨a,ha,b,hb,e⟩:=t5
      exact ⟨a,le ha,b,le hb,e⟩
  · rw [← div_div,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_le (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul,mul_comm]
    gcongr
    exact filter_subset _ _
omit [Fintype B] in
lemma miss_le {S:Finset ι} (hS:Tr x S) (φ:Vec B W):miss x U (Finset.card S) φ ≤ #{p∈S | ¬ Fits x U φ p}:=by
  have hc : #{p∈S | Fits x U φ p} + #{p∈S | ¬ Fits x U φ p}=(Finset.card S):=card_filter_add_card_filter_not _
  have h1:=card_image_of_injOn (f:=x) (PinProtocolCounts.Tr.mono hS (filter_subset (fun p => Fits x U φ p) S))
  have h2:=card_le_card (image_subset_image (f:=x)
    (filter_subset_filter (fun p => Fits x U φ p) (subset_univ S)))
  unfold miss
  lia
noncomputable def cands (d:ℕ) (x:ι→B) (U:ι→W→B) (As r:ℕ):Finset (Vec B W) :=
  {φ∈(PinProtocolCounts.fin_nrm (F:=B) (R:=W) d r).toFinset | Cand d x U As r φ}
lemma mem_cands {φ:Vec B W}:φ∈cands d x U As r↔Cand d x U As r φ:=by
  rw [cands,mem_filter,Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2,fun h => ⟨le_of_add_le_left h.2,h⟩⟩
lemma kinds (hM:Gap B (R × R') 2) (hA:d + 1 + r≤As) {S:Finset ι} (hS:Tr x S) (hc:(Finset.card S)=As) :
    r + 1≤cost d x U O (fun i => (ψ i,ψ' i)) (v,v') S ∨
    (cost d x U O (fun i => (ψ i,ψ' i)) (v,v') S∈costs d As r ∧
      Rank2 (NS d x U O (fun i => (ψ i,ψ' i)) (v,v') S)) ∨
    ∃ φ∈cands d x U As r,ord B (defect ψ v φ)≤r∧nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r ∧
      Wh d x U O (fun i => (ψ i,ψ' i)) (v,v') As φ S:=by
  subst hc
  refine (le_or_gt _ _).imp_right fun h => ?_
  have hd:d≤(Finset.card S):=by lia
  have:=VS_fin (U:=U) hS hd
  have:FiniteDimensional B (NS d x U O (fun i => (ψ i,ψ' i)) (v,v') S) :=
    Submodule.finiteDimensional_of_le NS_le
  have h1:=cost_add (U:=U) (O:=O) (ψ:=fun i => (ψ i,ψ' i)) (v:=(v,v')) hM hS hd
  refine (em _).imp (fun h2 => ⟨?_,h2⟩) fun h2 => ?_
  · have:=h2.two_le
    exact mem_filter.2 ⟨mem_range.2 h,by lia⟩
  · have h0:NS d x U O (fun i => (ψ i,ψ' i)) (v,v') S ≠ ⊥ := fun e => by
      rw [e,finrank_bot] at h1; lia
    obtain ⟨φ,f1,f2⟩:=whole_frac hS hd NS_le h0 h2
    have h3:=(whole_cost hM hS hd f1 h0 f2).1
    have h4:=miss_le (U:=U) hS φ
    have h5:=ord_map_le (LinearMap.fst B[X] R R') (defect (fun i => (ψ i,ψ' i)) (v,v') φ)
    rw [defect_pair] at h3 h5
    exact ⟨φ,mem_cands.2 ⟨f1,by lia⟩,h5.trans (by lia),by lia,hS,rfl,h0,f2⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg)
open PinProtocolCounts (cross)
lemma heaviest {α:Type} [DecidableEq α] (C:Finset α) (f:α→ℝ) (hf : ∀ a,0≤f a) {e:ℝ} (he:0 < e)
    (h : ∑ a∈C,∑ b∈C.erase a,f a * f b < e ^ 2) :
    ∃ o:Option α,(∀ a∈o,a∈C) ∧ ∑ a∈C with a∉o,f a < e:=by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact ⟨none,by simp,by simpa⟩
  obtain ⟨m,hm,hmax⟩:=exists_max_image C f hC
  refine ⟨some m,by simp [hm],?_⟩
  have e1:{a∈C | a∉some m}=C.erase m:=by ext a; simp [and_comm,eq_comm]
  rw [e1]
  refine lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_le_of_lt ?_ h)
  rw [sq,sum_mul]
  refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset m C)
    fun a _ _ => sum_nonneg fun b _ => mul_nonneg (hf a) (hf b))
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hf a)
  have h1:=add_sum_erase C f hm
  have h2:=add_sum_erase C f (mem_of_mem_erase ha)
  linarith [hmax a (mem_of_mem_erase ha)]
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r c:ℕ} {x:ι→B}
  {U:ι→W→B}
lemma wt_nonneg (Q n s i u:ℕ):0≤wt Q n s i u:=by unfold wt w0; positivity
lemma wt_le_w0 {Q:ℕ} (hQ:0 < Q) (h:n≤Q ^ s) (i u:ℕ):wt Q n s i u≤w0 Q n s:=by
  have h0:0 < w0 Q n s:=Real.exp_pos _
  rw [wt,div_div,mul_div_assoc]
  refine mul_le_of_le_one_right h0.le (div_le_one_of_le₀ ?_ (by positivity))
  have:n ^ u≤u.factorial * Q ^ (s * (i + u)) :=
    ((Nat.pow_le_pow_left h u).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right hQ (by nlinarith))).trans
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact_mod_cast this
noncomputable def wh (d:ℕ) (x:ι→B) (U:ι→W→B) (n s As:ℕ) (cap:ℝ) (φ:Vec B W):ℝ :=
  min cap (wt (Fintype.card B) n s (nrm d φ) (miss x U As φ))
lemma sum_types (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (F:ℕ × ℕ→ℝ) (hF : ∀ t∈types r,0≤F t) :
    ∑ φ∈cands d x U As r,F (nrm d φ,miss x U As φ) ≤
      ∑ t∈types r,LL (Fintype.card B) n d As t.1 t.2 * F t:=by
  rw [← sum_fiberwise_of_maps_to (g:=fun φ => (nrm d φ,miss x U As φ)) (t:=types r) fun φ h => by
    have:=(mem_cands.1 h).2
    simp only [types,mem_filter,mem_product,mem_range]; lia]
  refine sum_le_sum fun t ht => ?_
  rw [sum_congr rfl (g:=fun _ => F t) fun φ h => by rw [(mem_filter.1 h).2],sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (cand_count (x:=x) (U:=U) hn ?_ _ fun φ h => ?_) (hF t ht)
  · have:=(mem_filter.1 ht).2; lia
  · obtain ⟨h1,rfl⟩:=mem_filter.1 h
    exact ⟨(mem_cands.1 h1).1,le_rfl,le_rfl⟩
lemma LL_nonneg {i u:ℕ} (h:d + 1 + i + u≤As):0≤LL (Fintype.card B) n d As i u:=by
  simpa using cand_count (B:=B) (W:=Unit) (ι:=Empty) (x:=Empty.elim) (U:=Empty.elim) (n:=n)
    (by simp) h ∅ (by simp)
section
variable {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
noncomputable def pairSum (d:ℕ) (x:ι→B) (U:ι→W→B) (n s As r:ℕ) (cap ω:ℝ) (ψ:W→R):ℝ :=
  ∑ φ∈cands d x U As r,∑ φ'∈(cands d x U As r).erase φ,
    wh d x U n s As cap φ * wh d x U n s As cap φ' * ω ^ ord B (∑ i,cross φ φ' i • ψ i)
noncomputable def splitSum (d:ℕ) (x:ι→B) (U:ι→W→B) (s As r:ℕ) (j:ℕ→ℕ) (ψ:W→R):ℝ :=
  ∑ ν∈costs d As r,1 / (Fintype.card B ^ (s * ν) * (As - ν - 2).choose (As - d - j ν)) *
    #(spSet d x U ψ (j ν) ν)
omit [Fintype B] [Finite R] in
lemma cross_defect (ψ:W→R) (v:R) (φ φ':Vec B W) :
    ∑ i,cross φ φ' i • ψ i=φ'.1 • defect ψ v φ + (-φ.1) • defect ψ v φ':=by
  rw [neg_smul]
  simp only [defect_apply,cross,sub_smul,sum_sub_distrib,smul_sub,smul_sum,smul_smul,
    mul_comm (φ.2 _),mul_comm (φ'.2 _)]
  rw [mul_comm φ'.1 φ.1]
  abel
theorem projection {ε' ε'' cap ω:ℝ} {j:ℕ→ℕ} (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc:2≤c)
    (hR:Gap B R c) (h1:0 < ε') (h3:ε'≤cap) (o0:0≤ω) (o1:ω≤1)
    (hω:r < c∨(n≤Fintype.card B ^ s∧cap≤w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s≤cap * (ω * Fintype.card B ^ s) ^ c))
    (hj : ∀ ν∈costs d As r,ν + 2≤j ν∧d + j ν≤As) (ψ:W→R)
    (p1:pairSum d x U n s As r cap ω ψ < ε' ^ 2) (p2:splitSum d x U s As r j ψ < ε'') (v:R) :
    ∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
      ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' 2 → ∀ (ψ':W→R') (v':R') (O:Finset W),
      Pr (fun γ:(R × R') × (O→B) →ₗ[B] Fin s→B => ∃ S,Tr x S∧(Finset.card S)=As ∧
        (∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') S,γ a=0) ∧
        ¬ ∃ φ∈φs,nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r ∧
          Wh d x U O (fun i => (ψ i,ψ' i)) (v,v') As φ S) ≤
        bb n d As (r + 1) / Fintype.card B ^ (s * (r + 1)) + ε' + ε'':=by
  have hQ:=Q_gt (B:=B)
  have w1 : ∀ φ,0≤wh d x U n s As cap φ:=fun φ => le_min (h1.le.trans h3) (wt_nonneg ..)
  obtain ⟨φs,a1,a2⟩:=heaviest (cands d x U As r) (fun φ => wh d x U n s As cap φ * ω ^ ord B (defect ψ v φ))
    (fun φ => mul_nonneg (w1 φ) (pow_nonneg o0 _)) h1 (lt_of_le_of_lt (sum_le_sum fun φ _ => sum_le_sum
      fun φ' _ => by
        rw [mul_mul_mul_comm,← pow_add,cross_defect ψ v]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one o0 o1 (ord_comb_le ..))
          (mul_nonneg (w1 φ) (w1 φ'))) p1)
  refine ⟨φs,fun φ h => mem_cands.1 (a1 φ h),fun R' _ _ _ _ _ hR' ψ' v' O => ?_⟩
  have hM:Gap B (R × R') 2:=(hR.mono hc).prod hR'
  have k1:=Pr_high (x:=x) (U:=U) (s:=s) (O:=O) (ψ:=fun i => (ψ i,ψ' i)) (v:=(v,v')) hM hn
    (show d + (r + 1)≤As by lia)
  have k2:=((Pr_union _ _).trans (sum_le_sum fun ν hν => Pr_split (x:=x) (U:=U) (s:=s) (O:=O)
    (ψ:=ψ) (v:=v) (ψ':=ψ') (v':=v') hM (hj ν hν).1 (hj ν hν).2)).trans p2.le
  have k3:=((Pr_union {φ∈cands d x U As r | φ∉φs}
    fun φ (γ:(R × R') × (O→B) →ₗ[B] Fin s→B) => ord B (defect ψ v φ)≤r ∧
      ∃ S,Wh d x U O (fun i => (ψ i,ψ' i)) (v,v') As φ S∧miss x U As φ ≤ #{p∈S | ¬ Fits x U φ p} ∧
      ∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') S,γ a=0).trans
      (sum_le_sum fun φ hφ => ?_)).trans a2.le
  · refine (Pr_mono ?_).trans ((Pr_or_le _ _).trans (add_le_add ((Pr_or_le _ _).trans (add_le_add k1 k3)) k2))
    rintro γ ⟨S,s1,s2,s3,s4⟩
    rcases kinds (U:=U) (O:=O) (ψ:=ψ) (v:=v) (ψ':=ψ') (v':=v') hM hA s1 s2 with
      h | h | ⟨φ,f1,f2,f3,f4⟩
    · exact .inl (.inl ⟨S,s1,s2,h,s3⟩)
    · exact .inr ⟨_,h.1,S,s1,s2,rfl,h.2,s3⟩
    · exact .inl (.inr ⟨φ,mem_filter.2 ⟨f1,fun h => s4 ⟨φ,h,f3,f4⟩⟩,f2,S,f4,s2 ▸ miss_le s1 φ,s3⟩)
  by_cases hr:ord B (defect ψ v φ)≤r
  swap
  · rw [Pr_false fun γ h => hr h.1]
    exact mul_nonneg (w1 φ) (pow_nonneg o0 _)
  refine (Pr_mono fun γ h => h.2).trans ((Pr_whole hM hn (by lia) (mem_cands.1 (mem_filter.1 hφ).1).1 _).trans ?_)
  have h5:=ord_map_le (LinearMap.fst B[X] R R') (defect (fun i => (ψ i,ψ' i)) (v,v') φ)
  have lt:=(single_le_sum (fun φ _ => mul_nonneg (w1 φ) (pow_nonneg o0 _)) hφ).trans_lt a2
  rw [defect_pair] at h5 ⊢
  have w2:=wt_nonneg (Fintype.card B) n s (nrm d φ) (miss x U As φ)
  refine (div_le_div_of_nonneg_left w2 (by positivity)
    (pow_le_pow_right₀ hQ.le (Nat.mul_le_mul_left s h5))).trans ?_
  show _ / _ ^ (s * ord B (defect ψ v φ))≤_
  by_cases h0:defect ψ v φ=0
  · rw [ord_eq_zero.2 h0] at lt ⊢
    simp only [mul_zero,pow_zero,div_one,mul_one,wh] at lt ⊢
    exact le_min (((min_lt_iff.1 lt).resolve_left (not_lt.2 h3)).le.trans h3) le_rfl
  · have hm:=hR.le_ord h0
    obtain ⟨b1,b2,b3⟩:=hω.resolve_left (by lia)
    have c0:=h1.trans_le h3
    have y1:1≤ω * Fintype.card B ^ s:=(one_le_pow_iff_of_nonneg (by positivity) (by lia:c≠0)).1
      (le_of_mul_le_mul_left (by rw [mul_one]; exact b2.trans b3) c0)
    rw [div_le_iff₀ (by positivity),mul_assoc,pow_mul,← mul_pow,wh,min_mul_of_nonneg _ _ (by positivity)]
    exact le_min (((wt_le_w0 Fintype.card_pos b1 _ _).trans b3).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1 hm) c0.le)) (le_mul_of_one_le_right w2 (one_le_pow₀ y1))
end
variable {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
  [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
theorem bad_samples {ε' ε'' cap ω:ℝ} {col sp:ℕ→ℝ} {j:ℕ→ℕ} (hn:Fintype.card ι≤n)
    (hA:d + 1 + r≤As) (h1:0 < ε') (h2:0 < ε'') (h3:ε'≤cap) (o0:0≤ω)
    (hcol : ∀ t∈types r,∀ t'∈types r,Col B ψ (d + t.1 + t'.1) ω (col (d + t.1 + t'.1)))
    (hsp : ∀ ν∈costs d As r,Sp d x U ψ (j ν) ν (sp ν)) :
    Pr (fun o => ε' ^ 2≤pairSum d x U n s As r cap ω (ψ o)∨ε''≤splitSum d x U s As r j (ψ o)) ≤
      epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp:=by
  have hQ:=Q_gt (B:=B)
  have w0 : ∀ t:ℕ × ℕ,0≤min cap (wt (Fintype.card B) n s t.1 t.2) :=
    fun t => le_min (h1.le.trans h3) (wt_nonneg ..)
  have w1 : ∀ φ,0≤wh d x U n s As cap φ:=fun φ => w0 (_,_)
  have ty : ∀ φ∈cands d x U As r,(nrm d φ,miss x U As φ)∈types r:=fun φ h => by
    have:=(mem_cands.1 h).2
    simp only [types,mem_filter,mem_product,mem_range]; lia
  refine (Pr_or_le _ _).trans (add_le_add ((markov (fun o => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (w1 _) (w1 _)) (pow_nonneg o0 _)) (by positivity)).trans ?_)
    ((markov (fun o => sum_nonneg fun _ _ => by positivity) h2).trans ?_))
  · simp only [pairSum,Ex_sum,Ex_mul,div_mul_eq_mul_div,← sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans (sum_le_sum fun φ hφ => ?_) ((sum_types (x:=x) (U:=U) hn hA (fun t =>
      min cap (wt (Fintype.card B) n s t.1 t.2) * ∑ t'∈types r,LL (Fintype.card B) n d As t'.1 t'.2 *
        (min cap (wt (Fintype.card B) n s t'.1 t'.2) * col (d + t.1 + t'.1))) fun t ht =>
      mul_nonneg (w0 t) (sum_nonneg fun t' ht' => mul_nonneg (LL_nonneg (by
        have:=(mem_filter.1 ht').2; lia)) (mul_nonneg (w0 t') (hcol t ht t' ht').1))).trans (le_of_eq ?_))
    · simp only [mul_assoc,← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (sum_types (x:=x) (U:=U) hn hA (fun t' =>
        min cap (wt (Fintype.card B) n s t'.1 t'.2) * col (d + nrm d φ + t'.1))
        fun t' ht' => mul_nonneg (w0 t') (hcol _ (ty φ hφ) t' ht').1)) (w1 φ)
      refine (sum_le_sum fun φ' hφ' => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset φ _)
        fun φ' h _ => mul_nonneg (w1 φ') (hcol _ (ty φ hφ) _ (ty φ' h)).1)
      obtain ⟨ne,hφ'⟩:=mem_erase.1 hφ'
      refine mul_le_mul_of_nonneg_left ((hcol _ (ty φ hφ) _ (ty φ' hφ')).2 _ (fun e => ne (PinProtocolCounts.red_eq
        (isFrac_iff.1 (mem_cands.1 hφ).1) (isFrac_iff.1 (mem_cands.1 hφ').1) e).symm) fun i => ?_) (w1 φ')
      obtain ⟨a1,a2⟩:=(PinProtocolCounts.nrm_le (κ:=d) (π:=φ)).1 le_rfl
      obtain ⟨b1,b2⟩:=(PinProtocolCounts.nrm_le (κ:=d) (π:=φ')).1 le_rfl
      have:=a2 i
      have:=b2 i
      simp only [← nrm_eq] at *
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by lia))
        (natDegree_mul_le.trans (by lia)))
    · simp only [Lw,mul_sum]
      exact sum_congr rfl fun t _ => sum_congr rfl fun t' _ => by ring
  · simp only [splitSum,Ex_sum,Ex_mul,sum_div]
    refine sum_le_sum fun ν hν => ?_
    have:Ex (fun o => (#(spSet d x U (ψ o) (j ν) ν):ℝ))≤n.choose (d + j ν) * sp ν:=by
      refine le_trans (le_of_eq ?_) ((Ex_card {T∈powersetCard (d + j ν) univ | Tr x T} _).trans_le
        ((sum_le_card_nsmul _ _ _ fun T hT => (hsp ν hν).2 T (mem_filter.1 hT).2
          (mem_powersetCard.1 (mem_filter.1 hT).1).2).trans ?_))
      · rfl
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hsp ν hν).1
        exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) h2.le).trans (le_of_eq ?_)
    ring
theorem general_sample_names {r₀ c':ℕ} {ε' ε'' cap ω:ℝ} {col sp:ℕ→ℝ} {j:ℕ→ℕ} (O:Finset W)
    (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc:2≤c) (hc':2≤c') (hgap : ∀ o,Gap B (R o) c)
    (h1:0 < ε') (h2:0 < ε'') (h3:ε'≤cap) (o0:0≤ω) (o1:ω≤1)
    (hω:r < c∨(n≤Fintype.card B ^ s∧cap≤w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s≤cap * (ω * Fintype.card B ^ s) ^ c))
    (hcol : ∀ t∈types r,∀ t'∈types r,Col B ψ (d + t.1 + t'.1) ω (col (d + t.1 + t'.1)))
    (hsp : ∀ ν∈costs d As r,ν + 2≤j ν∧d + j ν≤As∧Sp d x U ψ (j ν) ν (sp ν)) :
    Names d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε''):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_).trans
    (bad_samples hn hA h1 h2 h3 o0 hcol fun ν h => (hsp ν h).2.2)
  rw [not_or,not_le,not_le] at ho
  obtain ⟨φs,a1,a2⟩:=projection hn hA hc (hgap o) h1 h3 o0 o1 hω
    (fun ν h => ⟨(hsp ν h).1,(hsp ν h).2.1⟩) (ψ o) ho.1 ho.2 v
  refine ⟨φs,a1,fun R' _ _ _ _ _ hR' ψ' v' => ?_⟩
  have hM:Gap B (R o × R') 2:=((hgap o).mono hc).prod (hR'.mono hc')
  have k4:Pr (fun γ:(R o × R') × (O→B) →ₗ[B] Fin s→B => ∃ φ∈φs,
      ¬ (nrm d φ≤r₀∧defect ψ' v' φ=0) ∧ ∃ S,Wh d x U O (fun i => (ψ o i,ψ' i)) (v,v') As φ S ∧
        0 ≤ #{p∈S | ¬ Fits x U φ p} ∧ ∀ a∈IS d x U O (fun i => (ψ o i,ψ' i)) (v,v') S,γ a=0) ≤
      w0 (Fintype.card B) n s / Fintype.card B ^ (s * min (r₀ + 1) c'):=by
    have h0:0 < w0 (Fintype.card B) n s:=Real.exp_pos _
    by_cases h : ∃ φ∈φs,¬ (nrm d φ≤r₀∧defect ψ' v' φ=0)
    swap
    · rw [Pr_false fun γ ⟨φ,b1,b2,_⟩ => h ⟨φ,b1,b2⟩]; positivity
    obtain ⟨φ,rfl,b2⟩:=h
    refine (Pr_mono ?_).trans ((Pr_whole (x:=x) (U:=U) (O:=O) (ψ:=fun i => (ψ o i,ψ' i)) (v:=(v,v'))
      hM hn (show d≤As by lia) (a1 φ rfl).1 0).trans ?_)
    · rintro γ ⟨φ',⟨⟩,-,b⟩; exact b
    have h5:=ord_map_le (LinearMap.snd B[X] (R o) R') (defect (fun i => (ψ o i,ψ' i)) (v,v') φ)
    have h6:min (r₀ + 1) c'≤nrm d φ + ord B (defect (fun i => (ψ o i,ψ' i)) (v,v') φ):=by
      by_cases e:defect ψ' v' φ=0
      · have : ¬ nrm d φ≤r₀:=fun h => b2 ⟨h,e⟩
        lia
      · have:=(hR'.le_ord e).trans (by rw [defect_pair] at h5 ⊢; exact h5 :
          ord B (defect ψ' v' φ)≤ord B (defect (fun i => (ψ o i,ψ' i)) (v,v') φ))
        lia
    simp only [wt,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,add_zero,div_div,← pow_add,
      ← mul_add]
    exact div_le_div_of_nonneg_left h0.le (by positivity) (pow_le_pow_right₀ hQ.le (Nat.mul_le_mul_left s h6))
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g S s1 s2 s3 => ?_).trans
    ((Pr_or_le _ _).trans (add_le_add (a2 R' (hR'.mono hc') ψ' v' O) k4))
  have s4:=(agrees_iff hM s1 (by lia) γ).1 ⟨g,s3⟩
  obtain ⟨φ,f1,f2,f3⟩:=not_not.1 fun h => hγ (.inl ⟨S,s1,s2,s4,h⟩)
  obtain ⟨f4,f5⟩:=not_not.1 fun h => hγ (.inr ⟨φ,f1,h,S,f3,Nat.zero_le _,s4⟩)
  exact ⟨φ,f1,⟨f4,f2⟩,f5,f3.2.2⟩
lemma pow_fact_mono {n a:ℕ} : ∀ b,a≤b→b≤n→(n ^ a / a.factorial:ℝ)≤n ^ b / b.factorial:=fun b h => by
  induction h with
  | refl => exact fun _ => le_rfl
  | @step b _ ih =>
    refine fun h => (ih (by omega)).trans ?_
    have:((b + 1:ℕ):ℝ)≤n:=by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.factorial_succ,pow_succ,Nat.cast_mul,mul_assoc]
    gcongr
theorem Names.fit {r₀ c':ℕ} {O:Finset W} {a b:ℝ} (h:Names d x U ψ s As r r₀ c' O a b)
    (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc':2≤c') (hgap : ∀ o,Gap B (R o) 2) :
    NamesFit d x U ψ s As r r₀ r₀ c' O a (b + wt (Fintype.card B) n s 0 (r₀ + 1)):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_mono fun o => mt fun h v => (h v).imp fun φs h => ⟨h.1,fun R' _ _ _ _ _ g ψ' v' => ?_⟩).trans h
  have hM:Gap B (R o × R') 2:=(hgap o).prod (g.mono hc')
  have k:Pr (fun γ:(R o × R') × (O→B) →ₗ[B] Fin s→B => ∃ φ∈φs,(nrm d φ≤r₀∧r₀ + 1≤n) ∧
      ∃ S,Wh d x U O (fun i => (ψ o i,ψ' i)) (v,v') As φ S∧r₀ + 1 - nrm d φ ≤ #{p∈S | ¬ Fits x U φ p} ∧
        ∀ a∈IS d x U O (fun i => (ψ o i,ψ' i)) (v,v') S,γ a=0)≤wt (Fintype.card B) n s 0 (r₀ + 1):=by
    by_cases h' : ∃ φ∈φs,nrm d φ≤r₀∧r₀ + 1≤n
    swap
    · rw [Pr_false fun γ ⟨φ,b1,b2,_⟩ => h' ⟨φ,b1,b2⟩]; exact wt_nonneg ..
    obtain ⟨φ,rfl,b2,b3⟩:=h'
    refine (Pr_mono ?_).trans ((Pr_whole (x:=x) (U:=U) (O:=O) (ψ:=fun i => (ψ o i,ψ' i)) (v:=(v,v'))
      hM hn (show d≤As by omega) (h.1 φ rfl).1 (r₀ + 1 - nrm d φ)).trans ?_)
    · rintro γ ⟨φ',⟨⟩,-,b⟩; exact b
    refine (div_le_self (wt_nonneg ..) (one_le_pow₀ hQ.le)).trans ?_
    have h0:0 < w0 (Fintype.card B) n s:=Real.exp_pos _
    rw [wt,wt,show nrm d φ + (r₀ + 1 - nrm d φ)=0 + (r₀ + 1) by omega]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pow_fact_mono _ (by omega) b3) h0.le
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g' S s1 s2 s3 => ?_).trans
    ((Pr_or_le _ _).trans (add_le_add (h.2 R' g ψ' v') k))
  obtain ⟨φ,f1,⟨f2,f3⟩,f4,f5⟩:=not_not.1 (not_or.1 hγ).1 g' S s1 s2 s3
  have:=(card_le_univ S).trans hn
  exact ⟨φ,f1,⟨f2,not_lt.1 fun h' => hγ (.inr ⟨φ,f1,⟨f2,by omega⟩,S,⟨s1,s2,f5⟩,by omega,
    (agrees_iff hM s1 (by omega) γ).1 ⟨g',s3⟩⟩)⟩,f4,f5⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg IsGenerator)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n s As r c:ℕ} {x:ι→B} {U:ι→W→B}
lemma Names.mono {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
    [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
    {r₀ c':ℕ} {O:Finset W} {a b a' b':ℝ} (h:Names d x U ψ s As r r₀ c' O a b) (ha:a≤a')
    (hb:b≤b'):Names d x U ψ s As r r₀ c' O a' b' :=
  ((Pr_mono fun o => mt fun h v => (h v).imp fun φs h =>
    ⟨h.1,fun R' _ _ _ _ _ g ψ' v' => (h.2 R' g ψ' v').trans hb⟩).trans h).trans ha
lemma omega_spec {Q:ℕ} (hQ:0 < Q) (hc:c≠0) {cap:ℝ} (h:0 < cap) :
    cap * (omega Q n s c cap * Q ^ s) ^ c=w0 Q n s:=by
  have h0:0 < w0 Q n s:=Real.exp_pos _
  rw [omega,div_mul_cancel₀ _ (by positivity),one_div,Real.rpow_inv_natCast_pow (by positivity) hc]
  field_simp
lemma omega_nonneg {Q:ℕ} {cap:ℝ} (h:0 < cap):0≤omega Q n s c cap:=by
  have h0:0 < w0 Q n s:=Real.exp_pos _
  unfold omega; positivity
omit [Fintype B] in
lemma gen_root {ξ:K} (h:IsGenerator B ξ) {G:B[X]} (hG:G≠0) (e:aeval ξ G=0) :
    finrank B K≤G.natDegree:=by
  have:Module.Finite B K:=Module.Finite.of_finite
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq B ξ).1 h]
  exact natDegree_le_of_dvd (minpoly.dvd B ξ e) hG
omit [Fintype B] in
lemma gap_field {ξ:K} (h:IsGenerator B ξ):Gap B (AEval B K ξ) (finrank B K) :=
  gap_iff.2 fun G hG hd v hv => by
    have:aeval ξ G * (AEval.of B K ξ).symm v=0:=congrArg (AEval.of B K ξ).symm hv
    exact (AEval.of B K ξ).symm.map_eq_zero_iff.1
      ((mul_eq_zero.1 this).resolve_left fun e => absurd (gen_root h hG e) (by omega))
omit [Fintype B] [Fintype K] in
lemma sum_field (ξ:K) (ψ:W→K) (b:W→B[X]) :
    ∑ i,b i • AEval.of B K ξ (ψ i)=AEval.of B K ξ (∑ i,aeval ξ (b i) * ψ i):=by
  rw [map_sum]; rfl
lemma col_long {Ψ:Type} [Fintype Ψ] {𝒜:Finset K} {ψ:Ψ→W→K} {δ p:ℝ} (h0:0≤δ) (p0:0≤p)
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) {db:ℕ}
    (hp : ∀ f:B[X],f≠0→f.natDegree≤db→Pr (fun ξ:𝒜 => aeval ξ.1 f=0)≤p) :
    Col B (R:=fun o:𝒜 × Ψ => AEval B K o.1.1) (fun o i => AEval.of B K _ (ψ o.2 i)) db 0 (p + δ):=by
  refine ⟨by positivity,fun b hb hd => ?_⟩
  obtain ⟨i,hi⟩:=Function.ne_iff.1 hb
  have e:Ex (fun o:𝒜 × Ψ => (0:ℝ) ^ ord B (∑ i,b i • AEval.of B K o.1.1 (ψ o.2 i))) =
      Pr (fun o:𝒜 × Ψ => ∑ i,aeval o.1.1 (b i) * ψ o.2 i=0):=by
    rw [PolyMultLevels.Pr_eq_sum,Ex]
    refine congrArg (· / _) (sum_congr rfl fun o _ => ?_)
    rw [zero_pow_eq,sum_field]
    exact if_congr (ord_eq_zero.trans (LinearEquiv.map_eq_zero_iff _)) rfl rfl
  have h2:=PolyMultLevels.Pr_prod_le (E:=fun o:𝒜 × Ψ => ∑ i,aeval o.1.1 (b i) * ψ o.2 i=0)
    (Bad:=fun ξ:𝒜 => aeval ξ.1 (b i)=0) zero_le_one h0 (fun _ _ => PolyMultLevels.Pr_le_one _)
    fun ξ h => hδ (fun i => aeval ξ.1 (b i)) (Function.ne_iff.2 ⟨i,h⟩)
  rw [mul_one] at h2
  exact e.trans_le (h2.trans (add_le_add (hp _ hi (hd i)) le_rfl))
omit [Fintype B] in
lemma Pr_root (𝒜:Finset K) {f:B[X]} (hf:f≠0) {db:ℕ} (hd:f.natDegree≤db) :
    Pr (fun ξ:𝒜 => aeval ξ.1 f=0)≤db / (Finset.card 𝒜):=by
  rw [← Fintype.card_coe 𝒜]
  refine PolyMultLevels.Pr_le_of_card ((card_le_card_of_injOn (t:=(f.aroots K).toFinset) Subtype.val (fun ξ h => ?_)
    Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans hd))))
  simpa [hf] using h
theorem long_sample {Ψ:Type} [Fintype Ψ] {𝒜:Finset K} {ψ:Ψ→W→K} {δ ε' ε'':ℝ} {r₀ c':ℕ} (O:Finset W)
    (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc':2≤c') (he:max r 1 < finrank B K)
    (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) (h0:0≤δ)
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) (h1:0 < ε') (h2:0 < ε'') :
    Names (R:=fun o:𝒜 × Ψ => AEval B K o.1.1) d x U (fun o i => AEval.of B K _ (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' (Finset.card 𝒜) δ) (epsG (Fintype.card B) n d s As r r₀ c' ε' ε''):=by
  have hQ:=Q_gt (B:=B)
  have hg : ∀ o:𝒜 × Ψ,Gap B (AEval B K o.1.1) (finrank B K):=fun o => gap_field (h𝒜 _ o.1.2)
  refine (general_sample_names (cap:=ε') (ω:=0) (col:=fun _ => (d + 2 * r:ℕ) / (Finset.card 𝒜) + δ) (j:=fun ν => ν + 2)
    (sp:=fun ν => sp1 (Fintype.card B) ν (0 + δ)) O hn hA (by omega) hc' hg h1 h2 le_rfl le_rfl zero_le_one
    (.inl (by omega)) (fun t ht t' ht' => col_long h0 (by positivity) hδ fun f hf hd => Pr_root 𝒜 hf ?_)
    fun ν hν => ⟨le_rfl,(mem_filter.1 hν).2,sp_one (fun o => (hg o).mono (by omega))
      (col_long h0 le_rfl hδ fun f hf hd => (Pr_false fun ξ e => ?_).le) ν⟩).mono (le_of_eq ?_) le_rfl
  · have:=(mem_filter.1 ht).2
    have:=(mem_filter.1 ht').2
    omega
  · have:=gen_root (h𝒜 _ ξ.2) hf e
    have:=mem_range.1 (mem_filter.1 hν).1
    omega
  · unfold epsLongG epsLong
    congr 1
    · rw [sq (∑ t∈_,_),sum_mul_sum]
      simp only [sum_div,sum_mul]
    · rw [mul_sum]
      refine sum_congr rfl fun ν hν => ?_
      have:=(mem_filter.1 hν).2
      simp only [sp1]
      rw [bb,← Nat.choose_symm (by omega:d≤As - (ν + 2)),show As - (ν + 2) - d=As - d - (ν + 2) by omega,
        Nat.sub_sub]
      ring
omit [Fintype B] in
lemma delta_unif (b:W→K) (hb:b≠0):Pr (fun ψ:W→K => ∑ i,b i * ψ i=0)≤1 / Fintype.card K:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.1 hb
  rw [← PolyMultLevels.Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i K).symm)]
  refine PolyMultLevels.Pr_prod_le' (by positivity) fun a => (PolyMultLevels.Pr_le_of_card (n:=1) (card_le_one.2 fun y hy z hz => ?_)).trans
    (by simp)
  simp only [mem_filter,mem_univ,true_and,← add_sum_erase _ _ (mem_univ i)] at hy hz
  have : ∀ t:K,∑ l∈univ.erase i,b l * ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i K).symm) (a,t) l =
      ∑ l∈univ.erase i,b l * ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i K).symm) (a,0) l :=
    fun t => sum_congr rfl fun l hl => by simp [(mem_erase.1 hl).1]
  rw [this] at hy hz
  have e:=add_right_cancel (hy.trans hz.symm)
  simpa [show b i≠0 from hi] using e
omit [Fintype B] in
lemma delta_pow {w:ℕ} (b:Fin w→K) (hb:b≠0) :
    Pr (fun α:K => ∑ i,b i * α ^ (i:ℕ)=0)≤(w - 1:ℕ) / Fintype.card K:=by
  have:=SampledLists.Pr_pow hb
  simp only [mul_comm (b _)]
  rw [Pr_cast]
  exact (Rat.cast_le.2 this).trans_eq (by simp)
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
theorem nongen_card : #{ξ:K | ¬ IsGenerator B ξ}≤2 * Fintype.card B ^ (finrank B K / 2):=by
  have hQ:2≤Fintype.card B:=Fintype.one_lt_card
  calc _ ≤ #((range (finrank B K / 2 + 1)).biUnion fun m =>
        (X ^ Fintype.card B ^ m - X:K[X]).roots.toFinset):=by
        refine card_le_card fun ξ hξ => ?_
        have hi:IsIntegral B ξ := .of_finite B ξ
        obtain ⟨t,ht⟩:=minpoly.degree_dvd hi
        have h1:t≠1:=by
          rintro rfl
          refine (mem_filter.1 hξ).2 (IntermediateField.eq_of_le_of_finrank_eq le_top ?_)
          rw [IntermediateField.adjoin.finrank hi,IntermediateField.finrank_top',ht,mul_one]
        have h0:t≠0:=by rintro rfl; exact (finrank_pos (R:=B) (M:=K)).ne' ht
        have hp:=minpoly.natDegree_pos hi
        have h2:2 * (minpoly B ξ).natDegree≤finrank B K:=by
          rw [ht,mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        have h3:=aeval_eq_zero_of_dvd_aeval_eq_zero
          ((minpoly.irreducible hi).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl) (minpoly.aeval B ξ)
        refine mem_biUnion.2 ⟨_,mem_range.2 (show (minpoly B ξ).natDegree < _ by omega),?_⟩
        rw [Multiset.mem_toFinset,mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero K hp.ne' hQ)]
        simpa using h3
    _ ≤ ∑ m∈range (finrank B K / 2 + 1),Fintype.card B ^ m:=by
        refine card_biUnion_le.trans (sum_le_sum fun m _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          ((natDegree_sub_le _ _).trans ?_)))
        simpa using Nat.one_le_pow _ _ (by omega)
    _≤_:=by
        have:=Nat.geomSum_lt hQ (s:=range (finrank B K / 2)) fun k => mem_range.1
        rw [sum_range_succ]; omega
lemma Pr_restrict {Ψ:Type} [Fintype Ψ] (𝒜:Finset K) (E:K × Ψ→Prop) :
    Pr E≤Pr (fun o:𝒜 × Ψ => E (o.1.1,o.2)) + (Finset.card 𝒜ᶜ) / Fintype.card K:=by
  rw [PolyMultLevels.Pr_prod,PolyMultLevels.Pr_prod,← sum_add_sum_compl 𝒜,add_div,← sum_coe_sort 𝒜]
  refine add_le_add ?_ ?_
  · rcases 𝒜.eq_empty_or_nonempty with rfl | h
    · simp
    · refine div_le_div_of_nonneg_left (sum_nonneg fun _ _ => PolyMultLevels.Pr_nonneg _) ?_ ?_
      · simpa using h
      · exact_mod_cast Fintype.card_subtype_le _
  · gcongr
    simpa using sum_le_card_nsmul 𝒜ᶜ _ (1:ℝ) fun a _ => PolyMultLevels.Pr_le_one _
variable {x:ι→B} {U:ι→W→B}
theorem long_sample_field {Ψ:Type} [Fintype Ψ] {ψ:Ψ→W→K} {δ ε' ε'':ℝ} {d n s As r r₀ c':ℕ} (O:Finset W)
    (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc':2≤c') (he:max r 1 < finrank B K) (h0:0≤δ)
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) (h1:0 < ε') (h2:0 < ε'') :
    Names (R:=fun o:K × Ψ => AEval B K o.1) d x U (fun o i => AEval.of B K o.1 (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #{ξ:K | IsGenerator B ξ} δ +
        2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε''):=by
  refine (Pr_restrict {ξ:K | IsGenerator B ξ} _).trans (add_le_add
    (long_sample O hn hA hc' he (fun ξ h => (mem_filter.1 h).2) h0 hδ h1 h2) ?_)
  rw [compl_filter,Module.card_eq_pow_finrank (K:=B) (V:=K),Nat.cast_pow]
  gcongr
  exact_mod_cast nongen_card
lemma gen_card:Fintype.card B ^ finrank B K ≤
    #{ξ:K | IsGenerator B ξ} + 2 * Fintype.card B ^ (finrank B K / 2):=by
  have : #{ξ:K | IsGenerator B ξ} + #{ξ:K | ¬ IsGenerator B ξ} = #(univ:Finset K):=by
    convert card_filter_add_card_filter_not (s:=(univ:Finset K)) (IsGenerator B)
  have:=nongen_card (B:=B) (K:=K)
  rw [← Module.card_eq_pow_finrank (K:=B) (V:=K),← card_univ]
  omega
namespace Row
variable {ρ:Row} (h:ρ.Holds) (hQ:Fintype.card B=ρ.Q) (hn:Fintype.card ι≤ρ.n) (O:Finset W)
include h hQ hn
theorem long {c₀:ℕ} (hl:ρ.law = .long c₀) (hK:finrank B K=ρ.c) {Ψ:Type} [Fintype Ψ] {ψ:Ψ→W→K}
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤c₀ / Fintype.card K) :
    Names (R:=fun o:K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=by
  obtain ⟨f,h1,h2,-⟩:=h
  rw [hl] at h1
  have:=f.hc
  have:=h1.1
  have g:=gen_card (B:=B) (K:=K)
  refine (long_sample_field O hn f.hA f.hc' (by omega) (by positivity) hδ f.h1 f.h2).mono ?_ (hQ ▸ h2)
  rw [Module.card_eq_pow_finrank (K:=B) (V:=K),Nat.cast_pow]
  rw [hQ,hK] at g ⊢
  exact h1.2 _ g
theorem general {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
    [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
    (hg : ∀ o,Gap B (R o) ρ.c) {col sp:ℕ→ℝ} (hc : ∀ db,Col B ψ db ρ.ω (col db))
    (hs : ∀ ν,Sp ρ.d x U ψ (ρ.j ν) ν (sp ν)) (h1:ρ.epsG1 col sp≤dy ρ.t₁) :
    Names ρ.d x U ψ ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=by
  obtain ⟨f,-,h2,-⟩:=h
  have c0:=f.h1.trans_le f.h3
  have:=f.hc
  refine (general_sample_names O hn f.hA f.hc f.hc' hg f.h1 f.h2 f.h3 (omega_nonneg c0) f.hω (Or.inr ?_) (fun _ _ _ _ => hc _)
    fun ν hν => ⟨(f.hj ν hν).1,(f.hj ν hν).2,hs ν⟩).mono (hQ ▸ h1) (hQ ▸ h2)
  rw [hQ]
  exact ⟨f.hn,f.h4,(omega_spec (Nat.two_pow_pos _) (by omega) c0).ge⟩
end Row
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Outcome Split)
noncomputable def top {K:Type} [Field K] {M:K[X]} (hM:M.Monic) (v:AdjoinRoot M):K :=
  (AdjoinRoot.modByMonicHom hM v).coeff (M.natDegree - 1)
section
variable {B W ι Ω Out St Wit Or Qs:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
structure Ends (W:Type) {Out:Type} (R':Out→Type) where
  ok:Out→Prop
  ψ : ∀ o,W→R' o
  v : ∀ o,R' o
def SoundFF (d r₀:ℕ) (E:Ends W R') (Rd:Vec B W→Option Wit) (Rel:Wit→Prop) (π:Proto Out) :
    Prop := ∀ φ,IsFrac φ→nrm d φ≤r₀→(¬ ∃ w∈Rd φ,Rel w) →
  π.RBR fun o => ¬ E.ok o∨defect (E.ψ o) (E.v o) φ≠0
structure State (B W ι St:Type) [Field B] where
  st:St
  ok:Prop
  x:ι→B
  agree:Finset ι
  N:Finset ι→Submodule B (Vec B W)
noncomputable def state {d s:ℕ} {O:Finset W} (x:ι→B) (U:ι→W→B) (ψ : ∀ o,W→R o)
    (E:Ends W R') {o:Ω} (v:R o) (st:St) {o':Out} (γ:(R o × R' o') × (O→B) →ₗ[B] Fin s→B)
    (g:Fin s→degreeLT B d):State B W ι St :=
  ⟨st,E.ok o',x,{p | Agrees d x U O (fun i => (ψ o i,E.ψ o' i)) (v,E.v o') γ g p},
    NS d x U O (fun i => (ψ o i,E.ψ o' i)) (v,E.v o')⟩
noncomputable def opening (d s:ℕ) (O:Finset W) (x:ι→B) (U:ι→W→B) (ψ : ∀ o,W→R o)
    (E:Ends W R') (π:Proto Out) (εγ:ℝ≥0) {o:Ω} (v:R o) (st:St):Proto (State B W ι St) :=
  π.bind fun o' =>
  .coin εγ ((R o × R' o') × (O→B) →ₗ[B] Fin s→B) fun γ =>
  .send (Fin s→degreeLT B d) fun g =>
  .done (state x U ψ E v st γ g)
noncomputable def commit (d s:ℕ) (O:Finset W) (x:Or→ι→B) (U:Or→ι→W→B)
    (ψ : ∀ o,W→R o) (E:Ends W R') (π : ∀ o,R o→St→Proto Out) (ε₁ εγ:ℝ≥0) :
    Proto (State B W ι St) :=
  .send Or fun a =>
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  opening d s O (x a) (U a) ψ E (π o m.1 m.2) εγ m.1 m.2
def State.accepts (p:State B W ι St) (𝒟':Finset ι) (T:Set Dom):Prop :=
  p.ok ∧ ∀ a∈T,∃ c∈𝒟',c∈p.agree∧p.x c=a
def State.Yields (p:State B W ι St) (As:ℕ) (𝒟':Finset ι) (φ:Vec B W):Prop :=
  IsFrac φ ∧ ∃ S ⊆ 𝒟'∩p.agree,Tr p.x S∧(Finset.card S)=As ∧ ∃ f:B[X],f≠0∧f • φ∈p.N S
def State.Columns (p:State B W ι St) (As:ℕ) (Rd:Vec B W→Option Wit) (Rel:St→Wit→Prop)
    (εq:ℝ) (pts:Qs→Set Dom):Prop :=
  ∀ 𝒟':Finset ι,εq < Pr (fun q => p.accepts 𝒟' (pts q)) →
    (∃ S ⊆ 𝒟'∩p.agree,Tr p.x S∧(Finset.card S)=As) ∧
    (∀ S ⊆ 𝒟'∩p.agree,Tr p.x S→(Finset.card S)=As→p.N S ≠ ⊥ ∧
      ∀ χ∈p.N S,χ≠0 → ∃ (f:B[X]) (φ:Vec B W),IsFrac φ∧χ=f • φ) ∧
    ∀ φ,p.Yields As 𝒟' φ → ∃ w∈Rd φ,Rel p.st w
noncomputable def State.extract (p:State B W ι St) (As:ℕ) (Rd:Vec B W→Option Wit):Option Wit :=
  if h : ∃ φ,p.Yields As univ φ then Rd h.choose else none
noncomputable def points (As:ℕ) (Rd:Vec B W→Option Wit) (εq:ℝ≥0) (pts:Qs→Set Dom)
    (p:State B W ι St):Proto (Outcome St Wit) :=
  .coin εq Qs fun q => .done ⟨p.st,p.accepts univ (pts q),p.extract As Rd⟩
structure Transcript (B:Type) [Field B] (d s:ℕ) (O:Finset W) (R:Ω→Type) (R':Out→Type)
    [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)]
    (St Qs:Type) where
  o:Ω
  v:R o
  st:St
  o':Out
  γ:(R o × R' o') × (O→B) →ₗ[B] Fin s→B
  g:Fin s→degreeLT B d
  q:Qs
noncomputable def clear (B:Type) [Field B] [Fintype B] (d s:ℕ) (O:Finset W) [∀ o,Module B (R o)]
    (R':Out→Type) [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Finite (R' o)]
    (π : ∀ o,R o→St→Proto Out) (ε₁ εγ εq:ℝ≥0) (Qs:Type) [Fintype Qs] :
    Proto (Transcript B d s O R R' St Qs) :=
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  (π o m.1 m.2).bind fun o' =>
  .coin εγ ((R o × R' o') × (O→B) →ₗ[B] Fin s→B) fun γ =>
  .send (Fin s→degreeLT B d) fun g =>
  .coin εq Qs fun q => .done ⟨o,m.1,m.2,o',γ,g,q⟩
end
section
variable {B₀ B F I W:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype I] [Fintype W] {μ:ℕ} (σ:Split B₀ B I μ)
noncomputable def Delta {D:B[X]} (hD:D.Monic):B₀[X] :=
  haveI:=(AdjoinRoot.powerBasis hD.ne_zero).finite
  haveI:Module.Finite B₀ (AdjoinRoot D):=Module.Finite.trans B _
  (Algebra.lmul B₀ (AdjoinRoot D) (AdjoinRoot.mk D σ.sg)).charpoly
noncomputable def Ptil {φ:Vec B W} (hD:φ.1.Monic) (j:W × I):B₀[X] :=
  σ.cmp (aeval σ.sg (Delta σ hD) * φ.2 j.1 /ₘ φ.1) j.2
noncomputable def Psi {φ:Vec B W} (hD:φ.1.Monic) (h:F[X]) (y:W × I→F[X]):F[X] :=
  h * (Delta σ hD).map (algebraMap B₀ F) - ∑ j,y j * (Ptil σ hD j).map (algebraMap B₀ F)
abbrev FoldMod (ζ:F):Type:=B[X] ⧸ Ideal.span {aeval σ.sg (minpoly B₀ ζ)}
structure Folding (ζ:F) (y:W × I→F[X]) (Φ:B[X]→F) (Mu:W→B[X]):Prop where
  add : ∀ p p',Φ (p + p')=Φ p + Φ p'
  semi : ∀ (f:B₀[X]) p,Φ (aeval σ.sg f * p)=aeval ζ f * Φ p
  weight : ∀ i u,Φ (Mu i * σ.b u)=(y (i,u)).eval ζ
instance [Finite B] [Finite F] (ζ:F):Finite (FoldMod σ ζ) :=
  haveI:=(AdjoinRoot.powerBasis (σ.aeval_ne (minpoly.ne_zero (IsIntegral.of_finite B₀ ζ)))).finite
  Module.finite_of_finite B (M:=AdjoinRoot (aeval σ.sg (minpoly B₀ ζ)))
variable {O:Type} (Zs:Finset F)
def foldRound (π₀:Proto O) (εζ:ℝ≥0):Proto (Σ t:O × Zs,FoldMod σ t.2.1) :=
  π₀.bind fun o => .coin εζ Zs fun ζ => .send (FoldMod σ ζ.1) fun v' => .done ⟨(o,ζ),v'⟩
noncomputable def foldEnds (ok:O→Prop) (h:O→F[X]) (Φ:O→F→B[X]→F) (Mu:O→F→W→B[X]) :
    Ends W fun t:Σ t:O × Zs,FoldMod σ t.2.1 => FoldMod σ t.1.2.1 where
  ok t:=ok t.1.1∧Φ t.1.1 t.1.2 t.2.out=(h t.1.1).eval t.1.2.1
  ψ t i:=Ideal.Quotient.mk _ (Mu t.1.1 t.1.2 i)
  v t:=t.2
noncomputable def readPart (H:ℕ) (φ:Vec B W):Option (W × I→B₀[X]) :=
  if h:φ.1.Monic then some fun j => (Ptil σ h j /ₘ Delta σ h) %ₘ X ^ H else none
noncomputable def readMod (M₀:B₀[X]) (φ:Vec B W):Option (W × I→AdjoinRoot M₀) :=
  if h:φ.1.Monic then some fun j => .mk M₀ (Ptil σ h j) * Ring.inverse (.mk M₀ (Delta σ h)) else none
end
section
variable (B:Type) {F:Type} (W:Type) [Field B] [Field F] [Algebra B F] [Finite F] [Fintype W]
  (μ H:ℕ) [NeZero μ]
noncomputable def monomials:Split B B (Fin μ) μ :=
  ⟨X ^ μ,monic_X_pow μ,natDegree_X_pow μ,NeZero.pos μ,degreeLT.basis B μ⟩
abbrev OpenMod (ζ:F):Type:=AEval B (AdjoinRoot (X ^ μ - C ζ)) (AdjoinRoot.root (X ^ μ - C ζ))
instance (ζ:F):Finite (AdjoinRoot (X ^ μ - C ζ)) :=
  haveI:=(AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (NeZero.pos μ) ζ)).finite
  Module.finite_of_finite F
abbrev Claim (F W:Type):Type:=(W→F) × F × F
variable (Zs:Finset F) {W}
noncomputable def openRound (r₀:ℕ) (st:Claim F W) :
    Proto (Σ t:(Claim F W × degreeLT F H) × Zs,OpenMod B μ t.2.1) :=
  .send (degreeLT F H) fun h => .coin ((H - 1 + r₀:ℕ) / (Finset.card Zs)) Zs fun ζ =>
  .send (OpenMod B μ ζ.1) fun v' => .done ⟨((st,h),ζ),v'⟩
noncomputable def openEnds:Ends W
    fun t:Σ t:(Claim F W × degreeLT F H) × Zs,OpenMod B μ t.2.1 => OpenMod B μ t.1.2.1 where
  ok:=fun ⟨(((_,χ,z),h),ζ),v'⟩ => h.1.eval (χ ^ μ)=z ∧
    (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C ζ.1 (NeZero.ne μ)) ((AEval.of B _ _).symm v')).eval χ =
      h.1.eval ζ.1
  ψ t i:=AEval.of B _ _ (AdjoinRoot.of _ (t.1.1.1.1 i))
  v t:=t.2
variable {B μ}
def Opens (st:Claim F W) (f:W × Fin μ→B[X]):Prop :=
  (∀ j,(f j).degree < H) ∧
    ∑ i,st.1 i * aeval st.2.1 (∑ u:Fin μ,X ^ (u:ℕ) * (f (i,u)).comp (X ^ μ))=st.2.2
variable [Fintype B] {Ω Qs:Type} [Fintype Ω] [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
variable (μ) in
noncomputable def pcs (d s As r₀:ℕ) (ψ : ∀ o,W→R o) (ε₁ εγ εq:ℝ≥0) (pts:Qs→Set Dom) :
    Proto (Outcome (Claim F W) (W × Fin μ→B[X])) :=
  (commit d s ∅ (fun _:Dom→W→B => Subtype.val) id ψ (openEnds B μ H Zs)
    (fun _ _ => openRound B μ H Zs r₀) ε₁ εγ).bind (points As (readPart (monomials B μ) H) εq pts)
def Example [Fintype F] (ψ : ∀ o,Fin 211→R o):Prop :=
  let Zs:Finset F:={ζ | PolyMultLevels.IsGenerator B ζ}
  let π:=pcs 18 23 Zs 413 1 729 3 ψ (1 / 2 ^ 128) (1 / 2 ^ 125) (1 / 2 ^ 108)
    fun x:Fin 13→Dom => Set.range x
  π.Knowledge (Opens 23)∧((23 - 1 + 3:ℕ):ℝ) / (Finset.card Zs)≤1 / 2 ^ 123 ∧
    (∀ P,π.failure (fun o => o.accept → ∃ f∈o.extracted,Opens 23 o.st f) P≤1 / 2 ^ 107) ∧
    ∀ st (f:Fin 211 × Fin 18→B[X]),Opens 23 st f→π.Complete fun o => o.st=st∧o.accept
end
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Outcome LastRound Pr_mono)
variable {B W ι Ω Out St Wit Or Qs:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
lemma frac_unique {φ φ':Vec B W} (h:IsFrac φ) (h':IsFrac φ') {f f':B[X]} (hf:f≠0)
    (e:f • φ=f' • φ'):φ=φ':=by
  refine PinProtocolCounts.red_eq (isFrac_iff.1 h) (isFrac_iff.1 h') (funext fun i => ?_)
  have e1:f * φ.1=f' * φ'.1:=congrArg Prod.fst e
  have e2:f * φ.2 i=f' * φ'.2 i:=congrFun (congrArg Prod.snd e) i
  exact (mul_eq_zero.1 (show f * (φ.2 i * φ'.1 - φ'.2 i * φ.1)=0 by
    linear_combination φ'.1 * e2 - φ'.2 i * e1)).resolve_left hf
lemma State.many {p:State B W ι St} {As:ℕ} {εq:ℝ} {pts:Qs→Set Dom}
    (hq:LastRound pts (As - 1) εq) {𝒟':Finset ι} (h:εq < Pr (fun q => p.accepts 𝒟' (pts q))) :
    p.ok ∧ ∃ S ⊆ 𝒟'∩p.agree,Tr p.x S∧(Finset.card S)=As:=by
  have h0:0≤εq:=(PolyMultLevels.Pr_nonneg _).trans (hq ∅ (by simp))
  refine ⟨by_contra fun hn => ?_,?_⟩
  · rw [PolyMultLevels.Pr_false fun q hq => hn hq.1] at h; linarith
  by_cases hc:As ≤ #((𝒟'∩p.agree).image p.x)
  · obtain ⟨T,h1,h2⟩:=exists_subset_card_eq hc
    obtain ⟨S,h3,h4,h5⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=p.x) (↑(𝒟'∩p.agree)) T
      (fun a ha => by simpa using h1 ha)
    exact ⟨S,by exact_mod_cast h3,h4,by rw [← card_image_of_injOn h4,h5,h2]⟩
  · exfalso
    have:=hq {a:Dom | a.1∈(𝒟'∩p.agree).image p.x} (by
      have : #{a:Dom | a.1∈(𝒟'∩p.agree).image p.x} ≤ #((𝒟'∩p.agree).image p.x) :=
        card_le_card_of_injOn Subtype.val (fun a ha => by simpa using ha) Subtype.val_injective.injOn
      omega)
    refine absurd (h.trans_le ((Pr_mono fun q hq a ha => ?_).trans this)) (lt_irrefl _)
    obtain ⟨c,c1,c2,c3⟩:=hq.2 a ha
    simp only [coe_filter,mem_univ,true_and,Set.mem_setOf_eq]
    exact mem_image.2 ⟨c,mem_inter.2 ⟨c1,c2⟩,c3⟩
def State.Named (p:State B W ι St) (As:ℕ) (φs:Option (Vec B W)) (Rd:Vec B W→Option Wit)
    (Rel:St→Wit→Prop):Prop :=
  p.ok → ∀ S ⊆ p.agree,Tr p.x S→(Finset.card S)=As → ∃ φ∈φs,IsFrac φ∧(∃ w∈Rd φ,Rel p.st w)∧p.N S ≠ ⊥ ∧
    ∀ χ∈p.N S,∃ f:B[X],χ=f • φ
variable {d s As r r₀ c':ℕ} {O:Finset W} {ψ : ∀ o,W→R o}
  {E:Ends W R'} {π : ∀ o,R o→St→Proto Out} {ε₁ εγ:ℝ≥0} {Rd:Vec B W→Option Wit}
  {Rel:St→Wit→Prop} {pts:Qs→Set Dom}
lemma named {x:ι→B} {U:ι→W→B} {ε₁:ℝ} (h1:Names d x U ψ s As r r₀ c' O ε₁ εγ)
    (hgap : ∀ o',Gap B (R' o') c') (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) :
    Pr (fun o => ¬ ∀ v:R o,∃ φs,∀ st,(opening d s O x U ψ E (π o v st) εγ v st).RBR
      fun p => p.st=st∧p.Named As φs Rd Rel)≤ε₁:=by
  refine (Pr_mono fun o => mt fun ho v => ?_).trans h1
  obtain ⟨φs,hc,hφ⟩:=ho v
  refine ⟨φs,fun st => ?_⟩
  rw [opening,Proto.rbr_bind]
  have key:(π o v st).RBR fun o' => ∀ φ∈φs,nrm d φ≤r₀→E.ok o' →
      defect (E.ψ o') (E.v o') φ=0 → ∃ w∈Rd φ,Rel st w:=by
    by_cases h : ∃ φ∈φs,nrm d φ≤r₀ ∧ ¬ ∃ w∈Rd φ,Rel st w
    · obtain ⟨φ,h2,h3,h4⟩:=h
      refine (hπ o v st φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl:φ=φ':=Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ,h2,h3,h4⟩) _
  refine key.mono fun o' ho' => ⟨_,hφ (R' o') (hgap o') (E.ψ o') (E.v o'),fun γ hγ g =>
    ⟨rfl,fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ,h4,h8,h9,h5,h6⟩:=not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ,h4,(hc φ h4).1,ho' φ h4 h8.1 hok h9,h5,h6⟩
lemma State.Named.yields {p:State B W ι St} {φs} (h:p.Named As φs Rd Rel) (hok:p.ok) {𝒟' φ}
    (hy:p.Yields As 𝒟' φ):φ∈φs ∧ ∃ w∈Rd φ,Rel p.st w:=by
  obtain ⟨h0,S,h1,h2,h3,f,hf,h7⟩:=hy
  obtain ⟨φ',h4,h8,h9,-,h6⟩:=h hok S (h1.trans inter_subset_right) h2 h3
  obtain ⟨f',e⟩:=h6 _ h7
  rw [frac_unique h0 h8 hf e]
  exact ⟨h4,h9⟩
lemma State.Named.columns {p:State B W ι St} {φs} (h:p.Named As φs Rd Rel) {εq:ℝ}
    (hq:LastRound pts (As - 1) εq):p.Columns As Rd Rel εq pts:=fun 𝒟' hp => by
  obtain ⟨hok,hS⟩:=State.many hq hp
  refine ⟨hS,fun S h1 h2 h3 => ?_,fun φ hy => (h.yields hok hy).2⟩
  obtain ⟨φ,-,h4,-,h5,h6⟩:=h hok S (h1.trans inter_subset_right) h2 h3
  exact ⟨h5,fun χ hχ _ => (h6 χ hχ).imp fun f e => ⟨φ,h4,e⟩⟩
lemma State.Named.last {p:State B W ι St} {φs} (h:p.Named As φs Rd Rel) {εq:ℝ≥0}
    (hq:LastRound pts (As - 1) εq):(points As Rd εq pts p).RBR fun out => out.st=p.st∧(out.accept →
      out.extracted=φs.bind Rd ∧ ∃ w∈out.extracted,Rel p.st w):=by
  by_cases hp:(εq:ℝ) < Pr (fun q => p.accepts univ (pts q))
  · obtain ⟨hok,S,s1,s2,s3⟩:=State.many hq hp
    obtain ⟨φ,-,h4,-,h5,h6⟩:=h hok S (s1.trans inter_subset_right) s2 s3
    obtain ⟨χ,h7,h8⟩:=(Submodule.ne_bot_iff _).1 h5
    obtain ⟨f,rfl⟩:=h6 χ h7
    have hy : ∃ φ,p.Yields As univ φ:=⟨φ,h4,S,s1,s2,s3,f,by rintro rfl; simp at h8,h7⟩
    obtain ⟨a,b⟩:=h.yields hok hy.choose_spec
    refine Proto.rbr_coin_of_forall fun q => ⟨rfl,fun _ => ?_⟩
    simp only [State.extract,dif_pos hy]
    exact ⟨by rw [Option.mem_def.1 a]; rfl,b⟩
  · exact ⟨_,not_lt.1 hp,fun q hq' => ⟨rfl,fun h' => (hq' h').elim⟩⟩
theorem compiled_fixed {x:ι→B} {U:ι→W→B} {ε₁:ℝ} {εq:ℝ≥0}
    (h1:Names d x U ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v:R o,∃ w₀:Option Wit,∀ st,
      ((opening d s O x U ψ E (π o v st) εγ v st).bind (points As Rd εq pts)).RBR
        fun out => out.accept→ out.extracted=w₀ ∧ ∃ w∈w₀,Rel st w)≤ε₁:=by
  refine (Pr_mono fun o => mt fun ho v => ?_).trans (named h1 hgap hπ)
  obtain ⟨φs,h⟩:=ho v
  refine ⟨φs.bind Rd,fun st => (Proto.rbr_bind _ _).2 ((h st).mono fun p hp => (hp.2.last hq).mono
    fun out h2 h3 => ⟨(h2.2 h3).1,?_⟩)⟩
  exact (h2.2 h3).1 ▸ hp.1 ▸ (h2.2 h3).2
section
variable {x:Or→ι→B} {U:Or→ι→W→B} (h1 : ∀ a,Names d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ)
  (hgap : ∀ o',Gap B (R' o') c') (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st))
include h1 hgap hπ
lemma commit_named:(commit d s O x U ψ E π ε₁ εγ).RBR fun p => ∃ φs,p.Named As φs Rd Rel:=fun a =>
  ⟨_,named (h1 a) hgap hπ,fun o ho m => by
    obtain ⟨φs,h⟩:=not_not.1 ho m.1
    exact (h m.2).mono fun p hp => ⟨φs,hp.2⟩⟩
theorem compiled_rbr {εq:ℝ} (hq:LastRound pts (As - 1) εq) :
    (commit d s O x U ψ E π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts :=
  (commit_named h1 hgap hπ).mono fun _ ⟨_,h⟩ => h.columns hq
theorem compiled_knowledge_form {εq:ℝ≥0} (hq:LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel :=
  (Proto.rbr_bind _ _).2 ((commit_named h1 hgap hπ).mono fun _ ⟨_,h⟩ => (h.last hq).mono
    fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2)
end
open PolyMultLevels (Query Prog Accepts descent) in
theorem compiled_knowledge_oracle {Lab Ext Str Inp:Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] [Inhabited B] {εq:ℝ≥0}
    (h:((commit d s O (fun _:Dom→W→B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε:ℝ}
    (fmt:(clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × Ext)) (hε:Proto.Ground ε _ fmt)
    (path:Dom→List Bool) (tag:Inp→Query (W→B) Lab Str) {n:ℕ} {adv:Prog Inp (Lab × Ext)}
    (hn:adv.Bound n) :
    Pr (fun H:Inp→Lab × Ext =>
      let log:=adv.run tag H []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w∈(state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w)≤n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=by
  refine PolyMultLevels.oracle_knowledge (start:=⟨_,fmt⟩) (good:=fun U tr =>
    ∃ w∈(state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).extract As Rd,Rel tr.st w) ?_ hε ?_ ?_ hn
  · obtain ⟨⟨γ,h,-⟩,-⟩:=hε
    exact le_trans (by positivity) h
  · refine fun tr U U' e ha => ⟨ha.1,fun a hx => ?_⟩
    obtain ⟨c,c1,c2,c3⟩:=ha.2 a hx
    obtain rfl:c=a:=Subtype.ext c3
    have c4:=(mem_filter.1 c2).2
    refine ⟨c,c1,mem_filter.2 ⟨mem_univ _,?_⟩,rfl⟩
    simpa only [Agrees,word,e c hx] using c4
  · intro U
    obtain ⟨bad,b1,b2⟩:=h U
    refine ⟨bad,b1,fun o ho m => (Proto.rbr_bind _ _).2 ?_⟩
    have:=(Proto.rbr_bind (π o m.1 m.2) _).1 ((Proto.rbr_bind _ _).1 (b2 o ho m))
    exact this
section
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
lemma quo_poly (hM:Gap B M 2) (l:M →ₗ[B] B) (m:M) : ∀ (n:ℕ) (f:B[X]),f.degree < (n + 1:ℕ) →
    ∃ g:B[X],g.degree < n ∧ ∀ a,g.eval a=l (inv (C a - X) ((C (f.eval a) - f) • m))
  | 0,f,h => ⟨0,by simp,fun a => by
      rw [eq_C_of_natDegree_le_zero (PolyMultLevels.natDegree_le_pred h)]; simp⟩
  | n + 1,f,h => by
    obtain ⟨g,h1,h2⟩:=quo_poly hM l m n f.divX (by
      rw [degree_lt_iff_coeff_zero] at h ⊢
      exact fun k hk => by rw [coeff_divX]; exact h _ (by omega))
    refine ⟨X * g + C (l (f.divX • m)),PolyMultLevels.deg_add_lt (PolyMultLevels.deg_mul_lt natDegree_X_le h1 le_rfl)
      (degree_C_le.trans_lt (by exact_mod_cast n.succ_pos)),fun a => ?_⟩
    have e:C (f.eval a) - f=a • (C (f.divX.eval a) - f.divX) + (C a - X) * f.divX:=by
      conv_lhs => rw [← f.divX_mul_X_add]
      simp only [eval_add,eval_mul,eval_X,eval_C,map_add,map_mul,smul_eq_C_mul]
      ring
    rw [e,add_smul,mul_smul,map_add,inv_smul (hM.lin' a),smul_assoc,(inv (C a - X)).map_smul_of_tower,
      map_add,l.map_smul,← h2]
    simp
theorem honest_all (hM:Gap B M 2) (x:ι→B) {f:W→B[X]} (hf : ∀ i,(f i).degree < (d + 1:ℕ))
    (hO : ∀ i∈O,(f i).degree < d) {ψ:W→M} {v:M} (hv:defect ψ v (1,f)=0)
    (γ:M × (O→B) →ₗ[B] Fin s→B) :
    ∃ g,∀ p,Agrees d x (fun p i => (f i).eval (x p)) O ψ v γ g p:=by
  choose g h1 h2 using fun (a:Fin s) i =>
    quo_poly hM (LinearMap.proj a ∘ₗ γ ∘ₗ LinearMap.inl B M (O→B)) (ψ i) d (f i) (hf i)
  refine ⟨fun a => ⟨∑ i,g a i + ∑ i:O,γ (0,Pi.single i 1) a • f i,mem_degreeLT.2 (PolyMultLevels.deg_add_lt
    (PolyMultLevels.deg_sum_lt _ fun i _ => h1 a i) (PolyMultLevels.deg_sum_lt _ fun i _ => (degree_smul_le _ _).trans_lt (hO i i.2)))⟩,
    fun p a => ?_⟩
  have e:word x (fun p i => (f i).eval (x p)) O ψ v p =
      ∑ i,LinearMap.inl B M (O→B) (inv (C (x p) - X) ((C ((f i).eval (x p)) - f i) • ψ i)) +
        ∑ i:O,(f i).eval (x p) • (0,Pi.single i 1):=by
    rw [← map_sum,← map_sum]
    rw [defect_apply,one_smul,sub_eq_zero] at hv
    ext
    · simp [word,quo,defect_apply,← hv,sub_smul,Prod.fst_sum]
    · simp [word,Prod.snd_sum,Pi.single_apply]
  rw [e]
  simp only [eval_add,eval_finsetSum,h2,map_add,map_sum,map_smul,eval_smul,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl
end
theorem compiled_complete {x:Or→ι→B} {U:Or→ι→W→B} {εq:ℝ≥0} (hg : ∀ o,Gap B (R o) 2)
    (hg' : ∀ o',Gap B (R' o') 2) {a:Or} {f:W→B[X]} (hf : ∀ i,(f i).degree < (d + 1:ℕ))
    (hO : ∀ i∈O,(f i).degree < d) (hU:U a=fun p i => (f i).eval (x a p))
    (hx : ∀ q,∀ b∈pts q,∃ p,x a p=b) {st:St}
    (hπ : ∀ o,(π o (∑ i,f i • ψ o i) st).Complete fun o' => E.ok o' ∧ ∑ i,f i • E.ψ o' i=E.v o') :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Complete fun o => o.st=st∧o.accept:=by
  refine (Proto.complete_bind _ _).2 ⟨a,fun o => ⟨(∑ i,f i • ψ o i,st),(Proto.complete_bind _ _).2
    ((hπ o).mono fun o' h γ => ?_)⟩⟩
  obtain ⟨g,hg⟩:=honest_all ((hg o).prod (hg' o')) (x a) hf hO (ψ:=fun i => (ψ o i,E.ψ o' i))
    (v:=(∑ i,f i • ψ o i,E.v o')) (by
      rw [defect_apply,one_smul,sub_eq_zero,← h.2]
      ext <;> simp [Prod.fst_sum,Prod.snd_sum]) γ
  refine ⟨g,fun q => ⟨rfl,h.1,fun b hb => ?_⟩⟩
  obtain ⟨p,hp⟩:=hx q b hb
  exact ⟨p,mem_univ _,mem_filter.2 ⟨mem_univ _,hU ▸ hg p⟩,hp⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto)
variable {B W ι Ω Out St Or:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
def NamesM (d:ℕ) (x:ι→B) (U:ι→W→B) (ψ : ∀ o,W→R o) (s As r r₀ c':ℕ) (O:Finset W)
    (ε₁ εγ:ℝ):Prop :=
  Pr (fun o => ¬ ∀ v:R o,∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
    ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' c' → ∀ (ψ':W→R') (v':R') (γO:(O→B) →ₗ[B] Fin s→B),
      Pr (fun γ:R o × R' →ₗ[B] Fin s→B => ¬ ∀ (g:Fin s→degreeLT B d) (S:Finset ι),Tr x S→(Finset.card S)=As →
        (∀ p∈S,Agrees d x U O (fun i => (ψ o i,ψ' i)) (v,v') (γ.coprod γO) g p) →
        ∃ φ∈φs,(nrm d φ≤r₀∧nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r)∧defect ψ' v' φ=0 ∧
          NS d x U ∅ (fun i => (ψ o i,ψ' i)) (v,v') S ≠ ⊥ ∧
          ∀ χ∈NS d x U ∅ (fun i => (ψ o i,ψ' i)) (v,v') S,∃ f:B[X],χ=f • φ)≤εγ)≤ε₁
noncomputable def commitM (d s:ℕ) (O:Finset W) (x:Or→ι→B) (U:Or→ι→W→B) (ψ : ∀ o,W→R o)
    (E:Ends W R') (γO:Out→(O→B) →ₗ[B] Fin s→B) (π : ∀ o,R o→St→Proto Out) (ε₁ εγ:ℝ≥0) :
    Proto (State B W ι St) :=
  .send Or fun a =>
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  (π o m.1 m.2).bind fun o' =>
  .coin εγ (R o × R' o' →ₗ[B] Fin s→B) fun γ =>
  .send (Fin s→degreeLT B d) fun g =>
  .done ⟨m.2,E.ok o',x a,
    {p | Agrees d (x a) (U a) O (fun i => (ψ o i,E.ψ o' i)) (m.1,E.v o') (γ.coprod (γO o')) g p},
    NS d (x a) (U a) ∅ (fun i => (ψ o i,E.ψ o' i)) (m.1,E.v o')⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg IsGenerator Proto LastRound)
open PinProtocolCounts (cross)
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r c:ℕ} {x:ι→B}
  {U:ι→W→B}
section
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O:Finset W} {ψ:W→M} {v:M} {γO:(O→B) →ₗ[B] Fin s→B} {S:Finset ι}
lemma Pr_kills_leM {ν:ℕ} (h:ν≤cost d x U ∅ ψ v S) :
    Pr (fun γ:M →ₗ[B] Fin s→B => ∀ a∈IS d x U O ψ v S,γ.coprod γO a=0) ≤
      1 / (Fintype.card B:ℝ) ^ (s * ν):=by
  have:=Q_gt (B:=B)
  have:Module.Finite B M := .of_finite
  by_cases e : ∃ γ:M →ₗ[B] Fin s→B,∀ a∈IS d x U O ψ v S,γ.coprod γO a=0
  swap
  · rw [Pr_false fun γ h => e ⟨γ,h⟩]; positivity
  obtain ⟨γ₀,h0⟩:=e
  let V:=(IS d x U O ψ v S).map (LinearMap.fst B _ _)
  have le:IS d x U ∅ ψ v S≤V.map (LinearMap.inl B _ _):=by
    rintro _ ⟨φ,h,rfl⟩
    exact ⟨_,⟨_,⟨φ,h,rfl⟩,rfl⟩,Prod.ext rfl (Subsingleton.elim _ _)⟩
  have k:ν≤finrank B V:=h.trans ((Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _))
  refine (Pr_mono fun γ h => ?_).trans ((PolyMultLevels.Pr_equiv (Equiv.subRight γ₀) fun γ => ∀ a∈V,γ a=0).trans_le
    ((Pr_kills V s).trans_le (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by assumption:(1:ℝ) < _).le (Nat.mul_le_mul_left _ k)))))
  rintro _ ⟨a,ha,rfl⟩
  exact sub_eq_zero.2 (add_right_cancel ((h a ha).trans (h0 a ha).symm))
theorem whole_imageM (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) {φ:Vec B W} (hφ:IsFrac φ)
    (h0:NS d x U ∅ ψ v S ≠ ⊥) (h : ∀ χ∈NS d x U ∅ ψ v S,∃ f:B[X],χ=f • φ)
    {S':Finset ι} (hS':Tr x S') (hd':d≤(Finset.card S')) (hT : ∀ p∈S',¬ Fits x U φ p→p∈S) :
    IS d x U O ψ v S'≤IS d x U O ψ v S:=by
  obtain ⟨h1,h2⟩:=whole_cost hM hS hd hφ h0 h
  have hc : #{p∈S | Fits x U φ p} + #{p∈S | ¬ Fits x U φ p}=(Finset.card S):=card_filter_add_card_filter_not _
  rw [IS_eq hM hS hd,IS_eq hM hS' hd']
  refine PinProtocolCounts.extend fun y hy => ?_
  obtain ⟨y1,y2⟩:=mem_sdiff.1 hy
  obtain ⟨μ,m1,m2,m3⟩:=canon (d:=d) (O:=O) (ψ:=ψ) (v:=v) (S:={p∈S | Fits x U φ p}) hM
    (PinProtocolCounts.Tr.mono hS (filter_subset _ _)) hφ (fun p hp => (mem_filter.1 hp).2) (by omega)
    (by_contra fun e => y2 (hT y y1 e)) fun e => y2 (mem_filter.1 e).1
  refine ⟨μ,PinProtocolCounts.dual_mono (insert_subset_insert _ (filter_subset _ _)) m1,m2,?_⟩
  rw [Fintype.linearCombination_apply,m3]
  exact zero_mem _
lemma Pr_wholeM (hM:Gap B M 2) (hn:Fintype.card ι≤n) (hA:d≤As) {φ:Vec B W} (hφ:IsFrac φ) (u:ℕ) :
    Pr (fun γ:M →ₗ[B] Fin s→B => ∃ S,Wh d x U ∅ ψ v As φ S∧u ≤ #{p∈S | ¬ Fits x U φ p} ∧
      ∀ a∈IS d x U O ψ v S,γ.coprod γO a=0) ≤
      wt (Fintype.card B) n s (nrm d φ) u / Fintype.card B ^ (s * ord B (defect ψ v φ)):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_mono fun γ ⟨S,h1,h2,h3⟩ => ?_).trans ((Pr_union ({T | u≤(Finset.card T)}:Finset (Finset ι))
    fun T (γ:M →ₗ[B] Fin s→B) => ∃ S,Wh d x U ∅ ψ v As φ S∧{p∈S | ¬ Fits x U φ p}=T ∧
      ∀ a∈IS d x U O ψ v S,γ.coprod γO a=0).trans ?_)
  swap
  · exact ⟨_,by simpa using h2,S,h1,rfl,h3⟩
  calc _ ≤ ∑ T∈({T | u≤(Finset.card T)}:Finset (Finset ι)),(1 / (Fintype.card B:ℝ) ^ s) ^ (Finset.card T) *
          (1 / Fintype.card B ^ (s * (nrm d φ + ord B (defect ψ v φ)))):=by
        refine sum_le_sum fun T _ => ?_
        by_cases h : ∃ S,Wh d x U ∅ ψ v As φ S∧{p∈S | ¬ Fits x U φ p}=T
        · obtain ⟨S₀,⟨a1,a2,a3,a4⟩,rfl⟩:=h
          refine (Pr_mono fun γ ⟨S,⟨b1,b2,b3,b4⟩,b5,b6⟩ a ha => b6 a (whole_imageM hM b1 (by omega) hφ b3 b4
            a1 (by omega) (fun p hp hf => filter_subset _ _ (b5 ▸ mem_filter.2 ⟨hp,hf⟩)) ha)).trans
            ((Pr_kills_leM (whole_cost hM a1 (by omega) hφ a3 a4).1).trans (le_of_eq ?_))
          ring
        · rw [Pr_false fun γ ⟨S,h1,h2,_⟩ => h ⟨S,h1,h2⟩]
          positivity
    _≤_:=by
        rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (tail hn (by positivity)) (by positivity)).trans (le_of_eq ?_)
        rw [wt,w0,mul_one_div]
        ring_nf
lemma Pr_highM (hM:Gap B M 2) (hn:Fintype.card ι≤n) {ρ:ℕ} (hA:d + ρ≤As) :
    Pr (fun γ:M →ₗ[B] Fin s→B => ∃ S,Tr x S∧(Finset.card S)=As∧ρ≤cost d x U ∅ ψ v S ∧
      ∀ a∈IS d x U O ψ v S,γ.coprod γO a=0)≤bb n d As ρ / Fintype.card B ^ (s * ρ):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_count {T∈powersetCard (d + ρ) (univ:Finset ι) | ρ≤cost d x U ∅ ψ v T}
    (fun T γ => ∀ a∈IS d x U O ψ v T,γ.coprod γO a=0) (Nat.choose_pos (by omega:d≤As - ρ))
    fun γ ⟨S,h1,h2,h3,h4⟩ => ?_).trans ?_
  swap
  · subst h2
    refine (cost_count hM h1 h3 hA).trans (card_le_card fun T hT => ?_)
    simp only [mem_filter,mem_powersetCard] at hT ⊢
    exact ⟨⟨⟨subset_univ _,hT.1.2⟩,hT.2.2⟩,fun a ha => h4 a (IS_mono hM h1 hT.1.1 hT.2.1 ha)⟩
  · rw [bb,div_right_comm]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_leM (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul,mul_one_div]
    gcongr
    exact (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
end
section
variable {R R':Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
  [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
  {O:Finset W} {ψ:W→R} {v:R} {ψ':W→R'} {v':R'} {γO:(O→B) →ₗ[B] Fin s→B}
lemma Pr_splitM (hM:Gap B (R × R') 2) {ν j:ℕ} (h1:ν + 2≤j) (h2:d + j≤As) :
    Pr (fun γ:R × R' →ₗ[B] Fin s→B => ∃ S,Tr x S∧(Finset.card S)=As ∧
      cost d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') S=ν∧Rank2 (NS d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') S) ∧
      ∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') S,γ.coprod γO a=0) ≤
      1 / (Fintype.card B ^ (s * ν) * (As - ν - 2).choose (As - d - j)) * #(spSet d x U ψ j ν):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_count {T∈spSet d x U ψ j ν | ν≤cost d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') T}
    (fun T γ => ∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') T,γ.coprod γO a=0)
    (Nat.choose_pos (by omega:As - d - j≤As - ν - 2)) fun γ ⟨S,a1,a2,a3,a4,a5⟩ => ?_).trans ?_
  swap
  · subst a2
    refine (split_count hM a1 a3 a4 h1 h2).trans (card_le_card fun T hT => ?_)
    simp only [spSet,mem_filter,mem_powersetCard] at hT ⊢
    obtain ⟨⟨t1,t2⟩,t3,t4,t5⟩:=hT
    have hT:=PinProtocolCounts.Tr.mono a1 t1
    have le:NS d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') T≤kerOn ψ v (VS d x U T):=fun φ h =>
      ⟨NS_le h,congrArg Prod.fst ((defect_pair φ).symm.trans (mem_NS.1 h).2.1)⟩
    refine ⟨⟨⟨⟨⟨subset_univ _,t2⟩,hT⟩,v,?_,?_⟩,t4.ge⟩,fun a ha => a5 a (IS_mono hM a1 t1 t3 ha)⟩
    · have:=VS_fin (U:=U) hT t3
      have:FiniteDimensional B (kerOn ψ v (VS d x U T)):=Submodule.finiteDimensional_of_le inf_le_left
      have:=Submodule.finrank_mono le
      have:=cost_add (U:=U) (O := ∅) (ψ:=fun i => (ψ i,ψ' i)) (v:=(v,v')) hM hT t3
      rw [VS_rank hT t3]
      omega
    · obtain ⟨a,ha,b,hb,e⟩:=t5
      exact ⟨a,le ha,b,le hb,e⟩
  · rw [← div_div,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_leM (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul,mul_comm]
    gcongr
    exact filter_subset _ _
end
section
variable {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
theorem projectionM {ε' ε'' cap ω:ℝ} {j:ℕ→ℕ} (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc:2≤c)
    (hR:Gap B R c) (h1:0 < ε') (h3:ε'≤cap) (o0:0≤ω) (o1:ω≤1)
    (hω:r < c∨(n≤Fintype.card B ^ s∧cap≤w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s≤cap * (ω * Fintype.card B ^ s) ^ c))
    (hj : ∀ ν∈costs d As r,ν + 2≤j ν∧d + j ν≤As) (ψ:W→R)
    (p1:pairSum d x U n s As r cap ω ψ < ε' ^ 2) (p2:splitSum d x U s As r j ψ < ε'') (v:R) :
    ∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
      ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' 2 → ∀ (ψ':W→R') (v':R') (O:Finset W) (γO:(O→B) →ₗ[B] Fin s→B),
      Pr (fun γ:R × R' →ₗ[B] Fin s→B => ∃ S,Tr x S∧(Finset.card S)=As ∧
        (∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') S,γ.coprod γO a=0) ∧
        ¬ ∃ φ∈φs,nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r ∧
          Wh d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') As φ S) ≤
        bb n d As (r + 1) / Fintype.card B ^ (s * (r + 1)) + ε' + ε'':=by
  have hQ:=Q_gt (B:=B)
  have w1 : ∀ φ,0≤wh d x U n s As cap φ:=fun φ => le_min (h1.le.trans h3) (wt_nonneg ..)
  obtain ⟨φs,a1,a2⟩:=heaviest (cands d x U As r) (fun φ => wh d x U n s As cap φ * ω ^ ord B (defect ψ v φ))
    (fun φ => mul_nonneg (w1 φ) (pow_nonneg o0 _)) h1 (lt_of_le_of_lt (sum_le_sum fun φ _ => sum_le_sum
      fun φ' _ => by
        rw [mul_mul_mul_comm,← pow_add,cross_defect ψ v]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one o0 o1 (ord_comb_le ..))
          (mul_nonneg (w1 φ) (w1 φ'))) p1)
  refine ⟨φs,fun φ h => mem_cands.1 (a1 φ h),fun R' _ _ _ _ _ hR' ψ' v' O γO => ?_⟩
  have hM:Gap B (R × R') 2:=(hR.mono hc).prod hR'
  have k1:=Pr_highM (x:=x) (U:=U) (s:=s) (O:=O) (γO:=γO) (ψ:=fun i => (ψ i,ψ' i)) (v:=(v,v')) hM hn
    (show d + (r + 1)≤As by omega)
  have k2:=((Pr_union _ _).trans (sum_le_sum fun ν hν => Pr_splitM (x:=x) (U:=U) (s:=s) (O:=O) (γO:=γO)
    (ψ:=ψ) (v:=v) (ψ':=ψ') (v':=v') hM (hj ν hν).1 (hj ν hν).2)).trans p2.le
  have k3:=((Pr_union {φ∈cands d x U As r | φ∉φs}
    fun φ (γ:R × R' →ₗ[B] Fin s→B) => ord B (defect ψ v φ)≤r ∧
      ∃ S,Wh d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') As φ S∧miss x U As φ ≤ #{p∈S | ¬ Fits x U φ p} ∧
      ∀ a∈IS d x U O (fun i => (ψ i,ψ' i)) (v,v') S,γ.coprod γO a=0).trans
      (sum_le_sum fun φ hφ => ?_)).trans a2.le
  · refine (Pr_mono ?_).trans ((Pr_or_le _ _).trans (add_le_add ((Pr_or_le _ _).trans (add_le_add k1 k3)) k2))
    rintro γ ⟨S,s1,s2,s3,s4⟩
    rcases kinds (U:=U) (O := ∅) (ψ:=ψ) (v:=v) (ψ':=ψ') (v':=v') hM hA s1 s2 with
      h | h | ⟨φ,f1,f2,f3,f4⟩
    · exact .inl (.inl ⟨S,s1,s2,h,s3⟩)
    · exact .inr ⟨_,h.1,S,s1,s2,rfl,h.2,s3⟩
    · exact .inl (.inr ⟨φ,mem_filter.2 ⟨f1,fun h => s4 ⟨φ,h,f3,f4⟩⟩,f2,S,f4,s2 ▸ miss_le s1 φ,s3⟩)
  by_cases hr:ord B (defect ψ v φ)≤r
  swap
  · rw [Pr_false fun γ h => hr h.1]
    exact mul_nonneg (w1 φ) (pow_nonneg o0 _)
  refine (Pr_mono fun γ h => h.2).trans ((Pr_wholeM hM hn (by omega) (mem_cands.1 (mem_filter.1 hφ).1).1 _).trans ?_)
  have h5:=ord_map_le (LinearMap.fst B[X] R R') (defect (fun i => (ψ i,ψ' i)) (v,v') φ)
  have lt:=(single_le_sum (fun φ _ => mul_nonneg (w1 φ) (pow_nonneg o0 _)) hφ).trans_lt a2
  rw [defect_pair] at h5 ⊢
  have w2:=wt_nonneg (Fintype.card B) n s (nrm d φ) (miss x U As φ)
  refine (div_le_div_of_nonneg_left w2 (by positivity)
    (pow_le_pow_right₀ hQ.le (Nat.mul_le_mul_left s h5))).trans ?_
  show _ / _ ^ (s * ord B (defect ψ v φ))≤_
  by_cases h0:defect ψ v φ=0
  · rw [ord_eq_zero.2 h0] at lt ⊢
    simp only [mul_zero,pow_zero,div_one,mul_one,wh] at lt ⊢
    exact le_min (((min_lt_iff.1 lt).resolve_left (not_lt.2 h3)).le.trans h3) le_rfl
  · have hm:=hR.le_ord h0
    obtain ⟨b1,b2,b3⟩:=hω.resolve_left (by omega)
    have c0:=h1.trans_le h3
    have y1:1≤ω * Fintype.card B ^ s:=(one_le_pow_iff_of_nonneg (by positivity) (by omega:c≠0)).1
      (le_of_mul_le_mul_left (by rw [mul_one]; exact b2.trans b3) c0)
    rw [div_le_iff₀ (by positivity),mul_assoc,pow_mul,← mul_pow,wh,min_mul_of_nonneg _ _ (by positivity)]
    exact le_min (((wt_le_w0 Fintype.card_pos b1 _ _).trans b3).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1 hm) c0.le)) (le_mul_of_one_le_right w2 (one_le_pow₀ y1))
end
section
variable {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
  [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
theorem general_sample_names_masked {r₀ c':ℕ} {ε' ε'' cap ω:ℝ} {col sp:ℕ→ℝ} {j:ℕ→ℕ} (O:Finset W)
    (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc:2≤c) (hc':2≤c') (hgap : ∀ o,Gap B (R o) c)
    (h1:0 < ε') (h2:0 < ε'') (h3:ε'≤cap) (o0:0≤ω) (o1:ω≤1)
    (hω:r < c∨(n≤Fintype.card B ^ s∧cap≤w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s≤cap * (ω * Fintype.card B ^ s) ^ c))
    (hcol : ∀ t∈types r,∀ t'∈types r,Col B ψ (d + t.1 + t'.1) ω (col (d + t.1 + t'.1)))
    (hsp : ∀ ν∈costs d As r,ν + 2≤j ν∧d + j ν≤As∧Sp d x U ψ (j ν) ν (sp ν)) :
    NamesM d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε''):=by
  have hQ:=Q_gt (B:=B)
  refine (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_).trans
    (bad_samples hn hA h1 h2 h3 o0 hcol fun ν h => (hsp ν h).2.2)
  rw [not_or,not_le,not_le] at ho
  obtain ⟨φs,a1,a2⟩:=projectionM hn hA hc (hgap o) h1 h3 o0 o1 hω
    (fun ν h => ⟨(hsp ν h).1,(hsp ν h).2.1⟩) (ψ o) ho.1 ho.2 v
  refine ⟨φs,a1,fun R' _ _ _ _ _ hR' ψ' v' γO => ?_⟩
  have hM:Gap B (R o × R') 2:=((hgap o).mono hc).prod (hR'.mono hc')
  have k4:Pr (fun γ:R o × R' →ₗ[B] Fin s→B => ∃ φ∈φs,
      ¬ (nrm d φ≤r₀∧defect ψ' v' φ=0) ∧ ∃ S,Wh d x U ∅ (fun i => (ψ o i,ψ' i)) (v,v') As φ S ∧
        0 ≤ #{p∈S | ¬ Fits x U φ p} ∧ ∀ a∈IS d x U O (fun i => (ψ o i,ψ' i)) (v,v') S,γ.coprod γO a=0) ≤
      w0 (Fintype.card B) n s / Fintype.card B ^ (s * min (r₀ + 1) c'):=by
    have h0:0 < w0 (Fintype.card B) n s:=Real.exp_pos _
    by_cases h : ∃ φ∈φs,¬ (nrm d φ≤r₀∧defect ψ' v' φ=0)
    swap
    · rw [Pr_false fun γ ⟨φ,b1,b2,_⟩ => h ⟨φ,b1,b2⟩]; positivity
    obtain ⟨φ,rfl,b2⟩:=h
    refine (Pr_mono ?_).trans ((Pr_wholeM (x:=x) (U:=U) (O:=O) (γO:=γO) (ψ:=fun i => (ψ o i,ψ' i)) (v:=(v,v'))
      hM hn (show d≤As by omega) (a1 φ rfl).1 0).trans ?_)
    · rintro γ ⟨φ',⟨⟩,-,b⟩; exact b
    have h5:=ord_map_le (LinearMap.snd B[X] (R o) R') (defect (fun i => (ψ o i,ψ' i)) (v,v') φ)
    have h6:min (r₀ + 1) c'≤nrm d φ + ord B (defect (fun i => (ψ o i,ψ' i)) (v,v') φ):=by
      by_cases e:defect ψ' v' φ=0
      · have : ¬ nrm d φ≤r₀:=fun h => b2 ⟨h,e⟩
        omega
      · have:=(hR'.le_ord e).trans (by rw [defect_pair] at h5 ⊢; exact h5 :
          ord B (defect ψ' v' φ)≤ord B (defect (fun i => (ψ o i,ψ' i)) (v,v') φ))
        omega
    simp only [wt,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,add_zero,div_div,← pow_add,
      ← mul_add]
    exact div_le_div_of_nonneg_left h0.le (by positivity) (pow_le_pow_right₀ hQ.le (Nat.mul_le_mul_left s h6))
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g S s1 s2 s3 => ?_).trans
    ((Pr_or_le _ _).trans (add_le_add (a2 R' (hR'.mono hc') ψ' v' O γO) k4))
  have s4:=(agrees_iff hM s1 (by omega) _).1 ⟨g,s3⟩
  obtain ⟨φ,f1,f2,f3⟩:=not_not.1 fun h => hγ (.inl ⟨S,s1,s2,s4,h⟩)
  obtain ⟨f4,f5⟩:=not_not.1 fun h => hγ (.inr ⟨φ,f1,h,S,f3,Nat.zero_le _,s4⟩)
  exact ⟨φ,f1,⟨f4,f2⟩,f5,f3.2.2⟩
end
variable {K:Type} [Field K] [Algebra B K] [Fintype K]
lemma NamesM.mono {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
    [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
    {r₀ c':ℕ} {O:Finset W} {a b a' b':ℝ} (h:NamesM d x U ψ s As r r₀ c' O a b) (ha:a≤a')
    (hb:b≤b'):NamesM d x U ψ s As r r₀ c' O a' b' :=
  ((Pr_mono fun o => mt fun h v => (h v).imp fun φs h =>
    ⟨h.1,fun R' _ _ _ _ _ g ψ' v' γO => (h.2 R' g ψ' v' γO).trans hb⟩).trans h).trans ha
theorem long_sample_names_masked {Ψ:Type} [Fintype Ψ] {𝒜:Finset K} {ψ:Ψ→W→K} {δ ε' ε'':ℝ} {r₀ c':ℕ} (O:Finset W)
    (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc':2≤c') (he:max r 1 < finrank B K)
    (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) (h0:0≤δ)
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) (h1:0 < ε') (h2:0 < ε'') :
    NamesM (R:=fun o:𝒜 × Ψ => AEval B K o.1.1) d x U (fun o i => AEval.of B K _ (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' (Finset.card 𝒜) δ) (epsG (Fintype.card B) n d s As r r₀ c' ε' ε''):=by
  have hQ:=Q_gt (B:=B)
  have hg : ∀ o:𝒜 × Ψ,Gap B (AEval B K o.1.1) (finrank B K):=fun o => gap_field (h𝒜 _ o.1.2)
  refine (general_sample_names_masked (cap:=ε') (ω:=0) (col:=fun _ => (d + 2 * r:ℕ) / (Finset.card 𝒜) + δ) (j:=fun ν => ν + 2)
    (sp:=fun ν => sp1 (Fintype.card B) ν (0 + δ)) O hn hA (by omega) hc' hg h1 h2 le_rfl le_rfl zero_le_one
    (.inl (by omega)) (fun t ht t' ht' => col_long h0 (by positivity) hδ fun f hf hd => Pr_root 𝒜 hf ?_)
    fun ν hν => ⟨le_rfl,(mem_filter.1 hν).2,sp_one (fun o => (hg o).mono (by omega))
      (col_long h0 le_rfl hδ fun f hf hd => (Pr_false fun ξ e => ?_).le) ν⟩).mono (le_of_eq ?_) le_rfl
  · have:=(mem_filter.1 ht).2
    have:=(mem_filter.1 ht').2
    omega
  · have:=gen_root (h𝒜 _ ξ.2) hf e
    have:=mem_range.1 (mem_filter.1 hν).1
    omega
  · unfold epsLongG epsLong
    congr 1
    · rw [sq (∑ t∈_,_),sum_mul_sum]
      simp only [sum_div,sum_mul]
    · rw [mul_sum]
      refine sum_congr rfl fun ν hν => ?_
      have:=(mem_filter.1 hν).2
      simp only [sp1]
      rw [bb,← Nat.choose_symm (by omega:d≤As - (ν + 2)),show As - (ν + 2) - d=As - d - (ν + 2) by omega,
        Nat.sub_sub]
      ring
theorem long_sample_field_masked {Ψ:Type} [Fintype Ψ] {ψ:Ψ→W→K} {δ ε' ε'':ℝ} {d n s As r r₀ c':ℕ} (O:Finset W)
    (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc':2≤c') (he:max r 1 < finrank B K) (h0:0≤δ)
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) (h1:0 < ε') (h2:0 < ε'') :
    NamesM (R:=fun o:K × Ψ => AEval B K o.1) d x U (fun o i => AEval.of B K o.1 (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #{ξ:K | IsGenerator B ξ} δ +
        2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε''):=by
  refine (Pr_restrict {ξ:K | IsGenerator B ξ} _).trans (add_le_add
    (long_sample_names_masked O hn hA hc' he (fun ξ h => (mem_filter.1 h).2) h0 hδ h1 h2) ?_)
  rw [compl_filter,Module.card_eq_pow_finrank (K:=B) (V:=K),Nat.cast_pow]
  gcongr
  exact_mod_cast nongen_card
namespace Row
variable {ρ:Row} (h:ρ.Holds) (hQ:Fintype.card B=ρ.Q) (hn:Fintype.card ι≤ρ.n) (O:Finset W)
include h hQ hn
theorem longM {c₀:ℕ} (hl:ρ.law = .long c₀) (hK:finrank B K=ρ.c) {Ψ:Type} [Fintype Ψ] {ψ:Ψ→W→K}
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤c₀ / Fintype.card K) :
    NamesM (R:=fun o:K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=by
  obtain ⟨f,h1,h2,-⟩:=h
  rw [hl] at h1
  have:=f.hc
  have:=h1.1
  have g:=gen_card (B:=B) (K:=K)
  refine (long_sample_field_masked O hn f.hA f.hc' (by omega) (by positivity) hδ f.h1 f.h2).mono ?_ (hQ ▸ h2)
  rw [Module.card_eq_pow_finrank (K:=B) (V:=K),Nat.cast_pow]
  rw [hQ,hK] at g ⊢
  exact h1.2 _ g
theorem generalM {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
    [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
    (hg : ∀ o,Gap B (R o) ρ.c) {col sp:ℕ→ℝ} (hc : ∀ db,Col B ψ db ρ.ω (col db))
    (hs : ∀ ν,Sp ρ.d x U ψ (ρ.j ν) ν (sp ν)) (h1:ρ.epsG1 col sp≤dy ρ.t₁) :
    NamesM ρ.d x U ψ ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=by
  obtain ⟨f,-,h2,-⟩:=h
  have c0:=f.h1.trans_le f.h3
  have:=f.hc
  refine (general_sample_names_masked O hn f.hA f.hc f.hc' hg f.h1 f.h2 f.h3 (omega_nonneg c0) f.hω (Or.inr ?_) (fun _ _ _ _ => hc _)
    fun ν hν => ⟨(f.hj ν hν).1,(f.hj ν hν).2,hs ν⟩).mono (hQ ▸ h1) (hQ ▸ h2)
  rw [hQ]
  exact ⟨f.hn,f.h4,(omega_spec (Nat.two_pow_pos _) (by omega) c0).ge⟩
end Row
variable {Ω Out St Wit Or Qs:Type} [Fintype Ω] [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
  {r₀ c':ℕ} {O:Finset W} {ψ : ∀ o,W→R o} {E:Ends W R'} {π : ∀ o,R o→St→Proto Out} {ε₁ εγ εq:ℝ≥0}
  {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom}
theorem compiled_knowledge_masked {x:Or→ι→B} {U:Or→ι→W→B} (γO:Out→(O→B) →ₗ[B] Fin s→B)
    (h1 : ∀ a,NamesM d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    ((commitM d s O x U ψ E γO π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel ∧
      (commitM d s O x U ψ E γO π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts:=by
  suffices k:(commitM d s O x U ψ E γO π ε₁ εγ).RBR fun p => ∃ φs,p.Named As φs Rd Rel from
    ⟨(Proto.rbr_bind _ _).2 (k.mono fun _ ⟨_,h⟩ => (h.last hq).mono fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2),
      k.mono fun _ ⟨_,h⟩ => h.columns hq⟩
  refine fun a => ⟨_,h1 a,fun o ho m => ?_⟩
  obtain ⟨φs,hc,hφ⟩:=not_not.1 ho m.1
  rw [Proto.rbr_bind]
  have key:(π o m.1 m.2).RBR fun o' => ∀ φ∈φs,nrm d φ≤r₀→E.ok o' →
      defect (E.ψ o') (E.v o') φ=0 → ∃ w∈Rd φ,Rel m.2 w:=by
    by_cases h : ∃ φ∈φs,nrm d φ≤r₀ ∧ ¬ ∃ w∈Rd φ,Rel m.2 w
    · obtain ⟨φ,h2,h3,h4⟩:=h
      refine (hπ o m.1 m.2 φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl:φ=φ':=Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ,h2,h3,h4⟩) _
  refine key.mono fun o' ho' => ⟨_,hφ (R' o') (hgap o') (E.ψ o') (E.v o') (γO o'),fun γ hγ g =>
    ⟨φs,fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ,h4,h8,h9,h5,h6⟩:=not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ,h4,(hc φ h4).1,ho' φ h4 h8.1 hok h9,h5,h6⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Split IsGenerator Realises)
section
variable {B K W:Type} [Field B] [Field K] [Algebra B K] [Fintype W] {M:K[X]} (hM:M.Monic)
lemma rep_deg (v:AdjoinRoot M):(AdjoinRoot.modByMonicHom hM v).degree < M.natDegree:=by
  obtain ⟨f,rfl⟩:=AdjoinRoot.mk_surjective v
  rw [AdjoinRoot.modByMonicHom_mk,← degree_eq_natDegree hM.ne_zero]
  exact degree_modByMonic_lt f hM
theorem functionals [Finite K] {τ:K →ₗ[B] B} (hτ:τ≠0) :
    (∀ γ₀,∃ L:AdjoinRoot M →ₗ[B] B,∀ v,L v=τ (top hM (γ₀ * v))) ∧
    ∀ L:AdjoinRoot M →ₗ[B] B,∃! γ₀,∀ v,L v=τ (top hM (γ₀ * v)):=by
  have:=(AdjoinRoot.powerBasis hM.ne_zero).finite
  have:Module.Finite B K:=Module.Finite.of_finite
  have:Module.Finite B (AdjoinRoot M):=Module.Finite.trans K _
  let T:AdjoinRoot M →ₗ[B] Module.Dual B (AdjoinRoot M):=(LinearMap.mul B _).compr₂
    (τ ∘ₗ ((lcoeff K (M.natDegree - 1)) ∘ₗ AdjoinRoot.modByMonicHom hM).restrictScalars B)
  have hT : ∀ γ₀ v,T γ₀ v=τ (top hM (γ₀ * v)):=fun _ _ => rfl
  have hi:Function.Injective T:=(injective_iff_map_eq_zero _).2 fun γ₀ h => by
    by_contra h0
    obtain ⟨a,ha⟩:=DFunLike.ne_iff.1 hτ
    set g:=AdjoinRoot.modByMonicHom hM γ₀ with hg
    have e:AdjoinRoot.mk M g=γ₀:=AdjoinRoot.mk_leftInverse hM γ₀
    have g0:g≠0:=fun h => h0 (by rw [← e,h,map_zero])
    have hd:g.natDegree < M.natDegree:=(natDegree_lt_iff_degree_lt g0).2 (rep_deg hM γ₀)
    have:=hT γ₀ (AdjoinRoot.mk M (monomial (M.natDegree - 1 - g.natDegree) (g.leadingCoeff⁻¹ * a)))
    rw [h,← e,← map_mul,top,AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff hM).2 (by
      refine degree_lt_degree (natDegree_mul_le.trans_lt ?_)
      have:=natDegree_monomial_le (g.leadingCoeff⁻¹ * a) (m:=M.natDegree - 1 - g.natDegree)
      omega)] at this
    nth_rewrite 3 [show M.natDegree - 1=g.natDegree + (M.natDegree - 1 - g.natDegree) by omega] at this
    rw [coeff_mul_monomial,coeff_natDegree,mul_inv_cancel_left₀ (leadingCoeff_ne_zero.2 g0)] at this
    exact ha this.symm
  have hs:Function.Surjective T:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K:=B) (V:=AdjoinRoot M)).symm).1 hi
  refine ⟨fun γ₀ => ⟨T γ₀,hT γ₀⟩,fun L => ?_⟩
  obtain ⟨γ₀,rfl⟩:=hs L
  exact ⟨γ₀,hT γ₀,fun γ h => hi (LinearMap.ext fun v => (hT γ v).trans (h v).symm)⟩
lemma top_div {a:K} {v₀ v₁:AdjoinRoot M} (h:AdjoinRoot.mk M (C a - X) * v₁=v₀) :
    top hM v₁ * M.eval a=(AdjoinRoot.modByMonicHom hM v₀).eval a:=by
  have d0:=rep_deg hM v₀
  have d1:=rep_deg hM v₁
  have e0:=AdjoinRoot.mk_leftInverse hM v₀
  have e1:=AdjoinRoot.mk_leftInverse hM v₁
  unfold top
  generalize AdjoinRoot.modByMonicHom hM v₀=p₀ at *
  generalize AdjoinRoot.modByMonicHom hM v₁=p₁ at *
  rw [degree_lt_iff_coeff_zero] at d0 d1
  have:(C a - X) * p₁ - p₀ + C (p₁.coeff (M.natDegree - 1)) * M=0:=by
    refine eq_zero_of_dvd_of_degree_lt (p:=M) (dvd_add (AdjoinRoot.mk_eq_mk.1 ?_) (dvd_mul_left _ _)) ?_
    · rw [map_mul,e1,e0,h]
    · rw [degree_eq_natDegree hM.ne_zero,degree_lt_iff_coeff_zero]
      intro m hm
      rcases m with _ | m
      · have z:M.natDegree=0:=by omega
        simp [sub_mul,d0 0 hm,d1 0 hm,z]
      · rw [coeff_add,coeff_sub,sub_mul,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul,d0 _ hm,d1 _ hm]
        rcases hm.eq_or_lt with e | e
        · rw [← e,hM.coeff_natDegree,e]; simp
        · rw [d1 m (by omega),coeff_eq_zero_of_natDegree_lt e]; simp
  have:=congrArg (eval a) this
  simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,sub_self,zero_mul,eval_zero] at this
  linear_combination this
theorem residue [Finite K] {a:B} (ha:M.eval (algebraMap B K a)≠0) (ψ:W→AdjoinRoot M)
    (v γ₀:AdjoinRoot M) (u:W→B) :
    top hM (γ₀ * (AEval.of B _ (AdjoinRoot.root M)).symm
      (quo (fun i => AEval.of B _ (AdjoinRoot.root M) (ψ i)) (AEval.of B _ (AdjoinRoot.root M) v) a u)) =
    (∑ i,(AdjoinRoot.modByMonicHom hM (γ₀ * ψ i)).eval (algebraMap B K a) * algebraMap B K (u i) -
      (AdjoinRoot.modByMonicHom hM (γ₀ * v)).eval (algebraMap B K a)) / M.eval (algebraMap B K a):=by
  have:=(AdjoinRoot.powerBasis hM.ne_zero).finite
  have:Finite (AdjoinRoot M):=Module.finite_of_finite K
  have k:aeval (AdjoinRoot.root M) (C a - X:B[X])=AdjoinRoot.mk M (C (algebraMap B K a) - X):=by
    rw [map_sub,map_sub,aeval_C,aeval_X,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
      IsScalarTower.algebraMap_apply B K (AdjoinRoot M)]; rfl
  have hu : ∀ z:AEval B (AdjoinRoot M) (AdjoinRoot.root M),(C a - X:B[X]) • z=0→z=0:=fun z hz => by
    have h1:=congrArg (AEval.of B _ (AdjoinRoot.root M)).symm hz
    rw [AEval.of_symm_smul,map_zero,k,smul_eq_mul] at h1
    obtain ⟨f,hf⟩:=AdjoinRoot.mk_surjective ((AEval.of B _ (AdjoinRoot.root M)).symm z)
    rw [← hf,← map_mul,AdjoinRoot.mk_eq_zero,← neg_sub,neg_mul,dvd_neg] at h1
    have h2:IsCoprime M (X - C (algebraMap B K a)) :=
      ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 fun h => ha (dvd_iff_isRoot.1 h)).symm
    rw [AdjoinRoot.mk_eq_zero.2 (h2.dvd_of_dvd_mul_left h1)] at hf
    simpa using hf.symm
  have h1:=congrArg (AEval.of B _ (AdjoinRoot.root M)).symm (smul_inv hu (defect
    (fun i => AEval.of B _ (AdjoinRoot.root M) (ψ i)) (AEval.of B _ (AdjoinRoot.root M) v) (1,fun i => C (u i))))
  rw [AEval.of_symm_smul,k,smul_eq_mul] at h1
  rw [eq_div_iff ha,top_div hM (v₀ := ∑ i,algebraMap B K (u i) • (γ₀ * ψ i) - γ₀ * v)]
  · simp only [map_sub,map_sum,map_smul,eval_sub,eval_finsetSum,eval_smul,smul_eq_mul,mul_comm]
  · rw [mul_left_comm,quo,h1]
    simp [defect_apply,mul_sub,mul_sum]
end
variable {B₀ B F I W:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype I] [Fintype W] {μ:ℕ} (σ:Split B₀ B I μ)
lemma Delta_spec {D:B[X]} (hD:D.Monic):(Delta σ hD).Monic ∧
    (Delta σ hD).natDegree=finrank B₀ B * D.natDegree∧D∣aeval σ.sg (Delta σ hD):=by
  have:=(AdjoinRoot.powerBasis hD.ne_zero).finite
  have:Module.Finite B₀ (AdjoinRoot D):=Module.Finite.trans B _
  refine ⟨LinearMap.charpoly_monic _,(LinearMap.charpoly_natDegree _).trans ?_,AdjoinRoot.mk_eq_zero.1 ?_⟩
  · rw [← Module.finrank_mul_finrank B₀ B (AdjoinRoot D),(AdjoinRoot.powerBasis hD.ne_zero).finrank]; rfl
  · exact (aeval_algHom_apply ((AdjoinRoot.mkₐ D).restrictScalars B₀) σ.sg _).symm.trans
      (Algebra.aeval_self_charpoly_lmul _)
lemma Ptil_deg {φ:Vec B W} (hD:φ.1.Monic) {d r₀:ℕ} (h:nrm d φ≤r₀) (j:W × I) :
    (Ptil σ hD j).natDegree≤d / μ + finrank B₀ B * r₀:=by
  obtain ⟨h1,h2⟩:=PinProtocolCounts.nrm_le.1 h
  refine PolyMultLevels.natDegree_le_pred (n:=d / μ + finrank B₀ B * r₀ + 1) (σ.cmp_deg ?_ _)
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)
  rw [natDegree_divByMonic _ hD]
  have a:=natDegree_mul_le (p:=aeval σ.sg (Delta σ hD)) (q:=φ.2 j.1)
  rw [PolyMultLevels.natDegree_aeval,(Delta_spec σ hD).2.1,σ.deg] at a
  have b:=Nat.lt_div_mul_add (a:=d) σ.pos
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le h1
  have c:t≤finrank B₀ B * μ * t:=Nat.le_mul_of_pos_left _ (Nat.mul_pos finrank_pos σ.pos)
  have:=h2 j.1
  have:=σ.pos
  have:μ * (d / μ + finrank B₀ B * (φ.1.natDegree + t) + 1) =
    d / μ * μ + μ + finrank B₀ B * φ.1.natDegree * μ + finrank B₀ B * μ * t:=by ring
  lia
lemma Psi_deg {φ:Vec B W} (hD:φ.1.Monic) {d r₀ H e:ℕ} (hn:nrm d φ≤r₀) {h:F[X]} (hh:h.natDegree≤H)
    {y:W × I→F[X]} (hy : ∀ j,(y j).natDegree≤e) :
    (Psi σ hD h y).natDegree≤finrank B₀ B * r₀ + max H (e + d / μ):=by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_sum_le_of_forall_le _ _
    fun j _ => natDegree_mul_le.trans ?_))
  · have:=Nat.mul_le_mul_left (finrank B₀ B) (PinProtocolCounts.nrm_le.1 hn).1
    rw [natDegree_map,(Delta_spec σ hD).2.1]; lia
  · have:=Ptil_deg σ hD hn j
    have:=hy j
    rw [natDegree_map]; lia
variable {σ} {ζ:F} {y:W × I→F[X]} {Φ:B[X]→F} {Mu:W→B[X]}
lemma Folding.real (H:Folding σ ζ y Φ Mu) :
    Realises σ ζ (fun j => (y j).eval ζ) (univ.sup fun i => (Mu i).natDegree) Φ Mu :=
  ⟨H.add,H.semi,fun i => le_sup (f:=fun i => (Mu i).natDegree) (mem_univ i),H.weight⟩
lemma Folding.congr (H:Folding σ ζ y Φ Mu) {g g':B[X]}
    (h:(Ideal.Quotient.mk _ g:FoldMod σ ζ)=Ideal.Quotient.mk _ g'):Φ g=Φ g':=by
  obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  rw [show g=g' + aeval σ.sg (minpoly B₀ ζ) * t by rw [← ht]; ring,H.add,H.semi,minpoly.aeval]
  simp
theorem fold_sound (H:Folding σ ζ y Φ Mu) {φ:Vec B W} (hD:φ.1.Monic) {h:F[X]}
    (hΨ:(Psi σ hD h y).eval ζ≠0) {g:B[X]} (hg:Φ g=h.eval ζ) :
    defect (R:=FoldMod σ ζ) (fun i => Ideal.Quotient.mk _ (Mu i)) (Ideal.Quotient.mk _ g) φ≠0:=by
  intro e
  obtain ⟨D',hD'⟩:=(Delta_spec σ hD).2.2
  have e1:(Ideal.Quotient.mk _ (∑ i,Mu i * σ.asm fun u => Ptil σ hD (i,u)):FoldMod σ ζ) =
      Ideal.Quotient.mk _ (aeval σ.sg (Delta σ hD) * g):=by
    have : ∀ i,(σ.asm fun u => Ptil σ hD (i,u))=D' * φ.2 i:=fun i => by
      refine (σ.asm_cmp (aeval σ.sg (Delta σ hD) * φ.2 i /ₘ φ.1)).trans ?_
      rw [hD',mul_assoc,mul_divByMonic_cancel_left _ hD]
    have e2 : ∀ a b:B[X],a • (Ideal.Quotient.mk _ b:FoldMod σ ζ)=Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b :=
      fun _ _ => rfl
    simp only [defect_apply,e2,sub_eq_zero] at e
    simp only [this,hD',map_sum,map_mul]
    rw [mul_right_comm,← e,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have e3:=H.congr e1
  rw [H.real.apply_asm (Ptil σ hD),PolyMultLevels.fold_eval,H.semi,hg] at e3
  refine hΨ ?_
  simp only [Psi,eval_sub,eval_mul,eval_finsetSum,eval_map_algebraMap,e3]
  ring
variable [Fintype B] [Finite F] {L:Type} [Field L] [Finite L] [Algebra B L] [Algebra F L]
lemma fold_dvd (hL:Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ:IsGenerator B₀ ζ) {p:B[X]}
    (hp:Irreducible p) (h:p∣aeval σ.sg (minpoly B₀ ζ)):finrank B L∣p.natDegree:=by
  have:=Fact.mk hp
  have:=(AdjoinRoot.powerBasis hp.ne_zero).finite
  have:Finite (AdjoinRoot p):=Module.finite_of_finite B
  have:=Fintype.ofFinite (AdjoinRoot p)
  have:Module.Finite B₀ F:=Module.Finite.of_finite
  have hc:Fintype.card (AdjoinRoot p)=Fintype.card B ^ p.natDegree:=by
    rw [Module.card_eq_pow_finrank (K:=B),(AdjoinRoot.powerBasis hp.ne_zero).finrank]; rfl
  have h1:aeval (AdjoinRoot.mk p σ.sg) (minpoly B₀ ζ)=0 :=
    (aeval_algHom_apply ((AdjoinRoot.mkₐ p).restrictScalars B₀) σ.sg _).trans (AdjoinRoot.mk_eq_zero.2 h)
  have h2:=minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (.of_finite B₀ ζ)) h1
    (minpoly.monic (.of_finite B₀ ζ))
  have h3 : ∀ a:F,a ^ Fintype.card B ^ p.natDegree=a:=fun a => by
    obtain ⟨t,ht⟩:=minpoly.dvd B₀ (AdjoinRoot.mk p σ.sg)
      (p:=PolyMultLevels.rep B₀ ζ a ^ Fintype.card B ^ p.natDegree - PolyMultLevels.rep B₀ ζ a)
      (by rw [map_sub,map_pow,← hc,FiniteField.pow_card,sub_self])
    have:=congrArg (aeval ζ) ht
    rwa [← h2,map_sub,map_pow,(PolyMultLevels.rep_spec hζ a).2,map_mul,minpoly.aeval,zero_mul,sub_eq_zero] at this
  rw [← FiniteField.orderOf_frobeniusAlgHom B L]
  refine orderOf_dvd_of_pow_eq_one (AlgHom.ext_of_adjoin_eq_top hL ?_)
  rintro _ ⟨a,rfl⟩
  rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]
  simp only [← map_pow,h3]; rfl
lemma fold_min:minpoly B (Algebra.lsmul B B (FoldMod σ ζ) (X:B[X]))∣aeval σ.sg (minpoly B₀ ζ):=by
  refine minpoly.dvd _ _ (LinearMap.ext fun v => ?_)
  obtain ⟨g,rfl⟩:=Ideal.Quotient.mk_surjective v
  rw [aeval_lsmul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
theorem fold_gap (hL:Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ:IsGenerator B₀ ζ) :
    Gap B (FoldMod σ ζ) (finrank B L):=fun p hp h =>
  Nat.le_of_dvd hp.natDegree_pos (fold_dvd hL hζ hp (h.trans fold_min))
theorem fold_gap_two (hL:Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ:IsGenerator B₀ ζ)
    (hr : ∀ θ:L,aeval θ (aeval σ.sg (minpoly B₀ ζ))≠0):Gap B (FoldMod σ ζ) (2 * finrank B L):=by
  intro p hp h
  have h:=h.trans fold_min
  obtain ⟨t,ht⟩:=fold_dvd hL hζ hp h
  have:=hp.natDegree_pos
  obtain rfl | rfl | h2:t=0∨t=1∨2≤t:=by omega
  · omega
  · exfalso
    have:=Fintype.ofFinite L
    have h3:=hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 (show p.natDegree∣finrank B L by simp [ht])
    rw [Nat.card_eq_fintype_card,← Module.card_eq_pow_finrank] at h3
    have h4:(p.map (algebraMap B L)).Splits:=by
      refine Splits.of_dvd (g:=X ^ Fintype.card L - X) ?_
        (X_pow_sub_X_ne_zero Fintype.one_lt_card) (by simpa using map_dvd (algebraMap B L) h3)
      rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
        natDegree_X_pow_sub_X Fintype.one_lt_card]; rfl
    obtain ⟨θ,hθ⟩:=h4.exists_eval_eq_zero (by rw [degree_map]; exact (natDegree_pos_iff_degree_pos.1 ‹_›).ne')
    exact hr θ (aeval_eq_zero_of_dvd_aeval_eq_zero h (by rwa [← eval_map_algebraMap]))
  · rw [ht,mul_comm]; exact Nat.mul_le_mul_left _ h2
omit [Finite F] [Fintype B] in
theorem fold_error {Zs:Finset F} {Ψ:F[X]} (hΨ:Ψ≠0) {m:ℕ} (hm:Ψ.natDegree≤m) :
    Pr (fun ζ:Zs => Ψ.eval ζ.1=0)≤m / (Finset.card Zs):=by
  rw [← Fintype.card_coe]
  refine PolyMultLevels.Pr_le_of_card (le_trans ?_ (((Multiset.toFinset_card_le _).trans (card_roots' Ψ)).trans hm))
  exact card_le_card_of_injOn Subtype.val (fun a ha => by simpa [hΨ] using ha) Subtype.val_injective.injOn
theorem fold_round {O Wit:Type} {Zs:Finset F} {π₀:Proto O} {ok:O→Prop} {h:O→F[X]}
    {y:O→W × I→F[X]} {Φ:O→F→B[X]→F} {Mu:O→F→W→B[X]} {d r₀ H e:ℕ} {εζ:ℝ≥0}
    {Rd:Vec B W→Option Wit} {Rel:Wit→Prop} (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (y o) (Φ o ζ) (Mu o ζ))
    (hh : ∀ o,(h o).natDegree≤H) (hy : ∀ o j,(y o j).natDegree≤e)
    (hε:((finrank B₀ B * r₀ + max H (e + d / μ):ℕ):ℝ) / (Finset.card Zs)≤εζ)
    (h0 : ∀ φ (hφ:IsFrac φ),nrm d φ≤r₀→(¬ ∃ w∈Rd φ,Rel w) →
      π₀.RBR fun o => ¬ ok o∨Psi σ hφ.1 (h o) (y o)≠0) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) Rd Rel (foldRound σ Zs π₀ εζ):=by
  intro φ hφ hn hw
  rw [foldRound,Proto.rbr_bind]
  refine (h0 φ hφ hn hw).mono fun o ho => ho.elim (fun ho => Proto.rbr_coin_of_forall fun ζ v' => Or.inl fun h => ho h.1)
    fun ho => ⟨_,(fold_error ho (Psi_deg σ hφ.1 hn (hh o) (hy o))).trans hε,fun ζ hζ v' => ?_⟩
  refine or_iff_not_imp_left.2 fun hc => ?_
  have:=fold_sound (hF o ζ ζ.2) hφ.1 hζ (not_not.1 hc).2
  rwa [Ideal.Quotient.mk_out] at this
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d s:ℕ} {x:ι→B} {U:ι→W→B}
  {S:Finset ι} {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {ψ:W→M} {v:M}
theorem interp_points (O:Finset W) (hS:Tr x S) (hc:(Finset.card S)≤d) (γ:M × (O→B) →ₗ[B] Fin s→B) :
    ∃ g,∀ p∈S,Agrees d x U O ψ v γ g p :=
  ⟨fun a => ⟨Lagrange.interpolate S x fun p => γ (word x U O ψ v p) a,mem_degreeLT.2
    ((Lagrange.degree_interpolate_lt _ hS).trans_le (by exact_mod_cast hc))⟩,
    fun p hp a => Lagrange.eval_interpolate_at_node _ hS hp⟩
theorem cost_le_fit (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) {φ:Vec B W} (h0:φ.1≠0)
    (hf : ∀ p∈S,Fits x U φ p):cost d x U ∅ ψ v S≤nrm d φ + ord B (defect ψ v φ):=by
  obtain ⟨G,g1,g2,g3,-⟩:=ord_spec (B:=B) (defect ψ v φ)
  have c:=cost_add (U:=U) (O := ∅) (ψ:=ψ) (v:=v) hM hS hd
  have:=VS_fin (U:=U) hS hd
  have:FiniteDimensional B (NS d x U ∅ ψ v S):=Submodule.finiteDimensional_of_le NS_le
  obtain ⟨m,hm⟩ : ∃ m,m=(Finset.card S) - d - (nrm d φ + ord B (defect ψ v φ)):=⟨_,rfl⟩
  let L:degreeLT B m →ₗ[B] NS d x U ∅ ψ v S:=LinearMap.codRestrict _
    ((LinearMap.toSpanSingleton B[X] _ (G • φ)).restrictScalars B ∘ₗ Submodule.subtype _) fun f => by
      show f.1 • G • φ∈_
      by_cases z:f.1=0
      · rw [z,zero_smul]; exact zero_mem _
      have:=(natDegree_lt_iff_degree_lt z).2 (mem_degreeLT.1 f.2)
      refine mem_NS.2 ⟨?_,by rw [map_smul,map_smul,g2,smul_zero],by simp⟩
      rw [← mul_smul]
      exact smul_mem_Lev (by have:=natDegree_mul_le (p:=f.1) (q:=G); omega) hf
  have inj:Function.Injective L:=(injective_iff_map_eq_zero _).2 fun f h => by
    have:f.1 * (G * φ.1)=0:=congrArg (fun a:NS d x U ∅ ψ v S => a.1.1) h
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_right (mul_ne_zero g1.ne_zero h0))
  have:=LinearMap.finrank_le_finrank_of_injective inj
  rw [(degreeLTEquiv B m).finrank_eq,finrank_fin_fun] at this
  omega
theorem pass_fit (hM:Gap B M 2) (hS:Tr x S) {φ:Vec B W} (h0:φ.1≠0) (hf : ∀ p∈S,Fits x U φ p)
    {m:ℕ} (hm:nrm d φ + ord B (defect ψ v φ)≤m) :
    1 / (Fintype.card B:ℝ) ^ (s * m) ≤
      Pr fun γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin s→B => ∃ g,∀ p∈S,Agrees d x U ∅ ψ v γ g p:=by
  have q:=Q_gt (B:=B)
  rcases le_total d (Finset.card S) with hd | hd
  · rw [PolyMultLevels.Pr_congr fun γ => agrees_iff hM hS hd γ,Pr_kills]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ q.le (Nat.mul_le_mul_left _ ((cost_le_fit hM hS hd h0 hf).trans hm)))
  · refine le_trans ?_ (PolyMultLevels.Pr_mono (E:=fun γ => ∀ a∈(⊥ : Submodule B _),γ a=0)
      fun γ _ => interp_points ∅ hS hd γ)
    rw [Pr_kills]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q.le (by simp))
lemma nrm_le_of {φ:Vec B W} {m:ℕ} (h1:φ.1.natDegree≤m) (h2 : ∀ i,(φ.2 i).natDegree≤d + m) :
    nrm d φ≤m:=PinProtocolCounts.nrm_le.2 ⟨h1,h2⟩
theorem false_claim (hM:Gap B M 2) (hS:Tr x S) {f:W→B[X]} (hf : ∀ i,(f i).natDegree≤d)
    (hU : ∀ p∈S,∀ i,U p i=(f i).eval (x p)) (v₀:M) :
    1 / (Fintype.card B:ℝ) ^ (s * ord B v₀)≤Pr fun γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin s→B =>
      ∃ g,∀ p∈S,Agrees d x U ∅ ψ (∑ i,f i • ψ i + v₀) γ g p:=by
  refine pass_fit (φ:=(1,f)) hM hS one_ne_zero (fun p hp i => by simp [hU p hp]) ?_
  have:=nrm_le_of (d:=d) (φ:=((1:B[X]),f)) (m:=0) (by simp) hf
  have e:defect ψ (∑ i,f i • ψ i + v₀) ((1:B[X]),f)=(-LinearMap.id:M →ₗ[B[X]] M) v₀:=by
    simp [defect_apply]
  have:=ord_map_le (B:=B) (-LinearMap.id:M →ₗ[B[X]] M) v₀
  rw [e]; omega
theorem pole (hM:Gap B M 2) (hS:Tr x S) {θ:B} {P:W→B[X]} (hP : ∀ i,(P i).natDegree≤d + 1)
    (hθ : ∀ p∈S,x p≠θ) (hU : ∀ p∈S,∀ i,U p i=(P i).eval (x p) / (x p - θ))
    (hv:(X - C θ:B[X]) • v = ∑ i,P i • ψ i) :
    1 / (Fintype.card B:ℝ) ^ s≤Pr fun γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin s→B =>
      ∃ g,∀ p∈S,Agrees d x U ∅ ψ v γ g p:=by
  have:=pass_fit (d:=d) (s:=s) (U:=U) (ψ:=ψ) (v:=v) (φ:=(X - C θ,P)) (m:=1) hM hS
    (X_sub_C_ne_zero θ) (fun p hp i => by
      have:=sub_ne_zero.2 (hθ p hp)
      simp only [hU p hp,eval_sub,eval_X,eval_C]; field_simp) (by
      rw [ord_eq_zero.2 (by rw [defect_apply,hv,sub_self])]
      exact nrm_le_of (by simp) hP)
  rwa [mul_one] at this
theorem honest_pass (hM:Gap B M 2) (hS:Tr x S) {f:W→B[X]} (hf : ∀ i,(f i).natDegree≤d)
    (hU : ∀ p∈S,∀ i,U p i=(f i).eval (x p)) (hv:v = ∑ i,f i • ψ i)
    (γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin s→B) : ∃ g,∀ p∈S,Agrees d x U ∅ ψ v γ g p:=by
  rcases le_total d (Finset.card S) with hd | hd
  swap
  · exact interp_points ∅ hS hd γ
  have:Module.Finite B M:=Module.Finite.of_finite
  have c:=cost_le_fit (U:=U) (ψ:=ψ) (v:=v) (φ:=(1,f)) hM hS hd one_ne_zero fun p hp i => by simp [hU p hp]
  have:=nrm_le_of (d:=d) (φ:=((1:B[X]),f)) (m:=0) (by simp) hf
  rw [ord_eq_zero.2 (by simp [defect_apply,hv])] at c
  have z:IS d x U ∅ ψ v S = ⊥ := Submodule.finrank_eq_zero.1 (by unfold cost at c; omega)
  exact (agrees_iff hM hS hd γ).2 fun a ha => by rw [z] at ha; simp [show a=0 from ha]
theorem long_list {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
    (hR:Gap B R 2) (ψ:W→R) {As:ℕ} (F:Finset (W→B[X])) (hF:Nat.card R < (Finset.card F))
    (h : ∀ f∈F,(∀ i,(f i).natDegree≤d) ∧ ∃ S,Tr x S∧(Finset.card S)=As ∧ ∀ p∈S,∀ i,U p i=(f i).eval (x p)) :
    ∃ v:R,∃ f₁∈F,∃ f₂∈F,f₁≠f₂ ∧ ∀ f∈({f₁,f₂}:Set (W→B[X])),Gap B M 2 → ∀ ψ':W→M,
      ∀ γ:(R × M) × ((∅ : Finset W)→B) →ₗ[B] Fin s→B,∃ g S,Tr x S∧(Finset.card S)=As ∧
        ∀ p∈S,Fits x U (1,f) p∧Agrees d x U ∅ (fun i => (ψ i,ψ' i)) (v,∑ i,f i • ψ' i) γ g p:=by
  have:=Fintype.ofFinite R
  obtain ⟨f₁,h1,f₂,h2,ne,e⟩:=exists_ne_map_eq_of_card_lt_of_maps_to (s:=F) (t:=(univ:Finset R))
    (by rwa [card_univ,← Nat.card_eq_fintype_card]) (f:=fun f => ∑ i,f i • ψ i) fun _ _ => mem_univ _
  refine ⟨∑ i,f₁ i • ψ i,f₁,h1,f₂,h2,ne,fun f hf hM ψ' γ => ?_⟩
  have k:f∈F ∧ ∑ i,f₁ i • ψ i = ∑ i,f i • ψ i:=by
    rcases hf with rfl | rfl
    exacts [⟨h1,rfl⟩,⟨h2,e⟩]
  obtain ⟨a,S,s1,s2,s3⟩:=h f k.1
  obtain ⟨g,hg⟩:=honest_pass (ψ:=fun i => (ψ i,ψ' i)) (v:=(∑ i,f₁ i • ψ i,∑ i,f i • ψ' i))
    (hR.prod hM) s1 a s3 (by rw [k.2]; ext <;> simp [Prod.fst_sum,Prod.snd_sum]) γ
  exact ⟨g,S,s1,s2,fun p hp => ⟨fun i => by simp [s3 p hp],hg p hp⟩⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]
  (x:ι→F) (v:ι→R→F) (κ:ℕ) (T:Finset ι) (m:ℕ)
noncomputable def Kp (F R:Type) [Field F] [Fintype R] [Algebra F K] (ξ:K):Submodule F[X] (PG F R) :=
  Kth F ξ 0 1
lemma mem_Kp {ξ:K} {π:PG F R}:π∈Kp F R ξ↔aeval ξ π.1=0:=by
  simp [Kp,mem_Kth,Fit,eq_comm]
noncomputable def Kev (F:Type) [Field F] [Algebra F K] (e:R→ℕ) (be:R→K) (ξ:K) :
    Submodule F[X] (PG F R):=Kp F R ξ ⊓ ⨅ t,Kth F ξ (fun i => if e i=t then be i else 0) 0
lemma mem_Kev {e:R→ℕ} {be:R→K} {ξ:K} {π:PG F R}:π∈Kev F e be ξ↔aeval ξ π.1=0 ∧
    ∀ t,∑ i,(if e i=t then be i else 0) * aeval ξ (π.2 i)=0:=by
  simp only [Kev,Submodule.mem_inf,mem_Kp,Submodule.mem_iInf,mem_Kth,Fit,zero_mul]
def Go (θ:ℕ) (N:Submodule F[X] (PG F R)):Prop := ∃ N'≤N,∃ i1 i2,i1≤ i2∧i2 < m ∧
  Lv x v κ T N' i1 = ⊥ ∧ ¬ Rk2 (Lv x v κ T N' i2)∧Rk2 (Lv x v κ T N' (i2 + 1)) ∧
  2 * m + θ≤dl x v κ T N' m + i1 + i2
def Ev (θ:ℕ) (N:Submodule F[X] (PG F R)) (e:ℕ) (ξ:J→K) (φ:J→R→K):Prop :=
  ∃ y,Rk2 (Lv x v κ T (KK N ξ φ y) m)∧dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + θ + 1≤3 * dl x v κ T (KK N ξ φ y) m + e
noncomputable def NF (N:Submodule F[X] (PG F R)) (ξ:K) (φ:R→K):=N ⊓ Kp F R ξ ⊓ Kth F ξ φ 0
noncomputable def rp (N:Submodule F[X] (PG F R)) (ξ:K) (φ:R→K):ℕ :=
  dl x v κ T (N ⊓ Kp F R ξ) m - dl x v κ T (NF N ξ φ) m
variable {x v κ T m} (hT:Tr x T) (hc:κ + m≤T.card)
include hT hc
lemma dl_mod {A B C E:Submodule F[X] (PG F R)} (h1:A≤C) (h2:B≤C) (h3:A ⊓ B≤E) :
    dl x v κ T A m + dl x v κ T B m≤dl x v κ T C m + dl x v κ T E m:=by
  have:=fun N => Lv_fin (v:=v) (N:=N) hT hc
  unfold dl
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact add_le_add (Submodule.finrank_mono (sup_le (Lv_mono le_rfl h1) (Lv_mono le_rfl h2)))
    (Submodule.finrank_mono fun _ a => ⟨a.1.1,h3 ⟨a.1.2,a.2.2⟩⟩)
lemma dl_mono {A B:Submodule F[X] (PG F R)} (h:A≤B):dl x v κ T A m≤dl x v κ T B m :=
  have:=Lv_fin (v:=v) (N:=B) hT hc
  Submodule.finrank_mono (Lv_mono le_rfl h)
lemma dl_Kp [FiniteDimensional F K] (A:Submodule F[X] (PG F R)) (ξ:K) :
    dl x v κ T A m≤dl x v κ T (A ⊓ Kp F R ξ) m + finrank F K:=by
  have:=fun N => Lv_fin (v:=v) (N:=N) hT hc
  let f:Lv x v κ T A m →ₗ[F] K:=(aeval ξ).toLinearMap ∘ₗ LinearMap.fst F _ _ ∘ₗ Submodule.subtype _
  have e:=LinearMap.finrank_range_add_finrank_ker f
  have k:LinearMap.ker f=(Lv x v κ T (A ⊓ Kp F R ξ) m).comap (Lv x v κ T A m).subtype :=
    Submodule.ext fun π => ⟨fun h => ⟨π.2.1,π.2.2,mem_Kp.2 h⟩,fun h => mem_Kp.1 h.2.2⟩
  rw [k,(Submodule.comapSubtypeEquivOfLe (Lv_mono le_rfl inf_le_left)).finrank_eq] at e
  have:=(LinearMap.range f).finrank_le
  unfold dl; lia
theorem ev_cases {θ e:ℕ} {N} {ξ:J→K} {φ:J→R→K} {y}
    (h1:Rk2 (Lv x v κ T (KK N ξ φ y) m)) (h2:dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e)
    (h3:2 * dl x v κ T N m + θ + 1≤3 * dl x v κ T (KK N ξ φ y) m + e) :
    EndEv x v κ T m N e ξ φ∨(Go x v κ T m θ N ∧ ∃ i,i < m∧Lv x v κ T (KK N ξ φ y) i = ⊥ ∧
      m + θ + 1≤dl x v κ T (KK N ξ φ y) m + i):=by
  obtain ⟨i1,i2,a1,a2,a3,a4,a5,a6⟩:=heights hT hc h1
  by_cases g:2 * m + θ≤dl x v κ T (KK N ξ φ y) m + i1 + i2
  · exact .inr ⟨⟨_,inf_le_left,i1,i2,a1,a2,a3,a5,a6,g⟩,i1,by omega,a3,by omega⟩
  · exact .inl ⟨y,i1 + 1,i2 + 1,by omega,a2,a4,a6,h2,by omega⟩
theorem step [FiniteDimensional F K] {θ:ℕ} (hθ:finrank F K≤θ) (N) (ξ0:K) (φ0:R→K) :
    ∃ N1,(N1=NF N ξ0 φ0 ∨ ∃ y,N1=N ⊓ Kth F ξ0 φ0 y) ∧ ∀ {l:ℕ} (ξ:Fin (l + 1)→K)
      (φ:Fin (l + 1)→R→K) (e:ℕ),ξ 0=ξ0→φ 0=φ0→Ev x v κ T m θ N e ξ φ →
      EndEv x v κ T m N e ξ φ∨(Go x v κ T m θ N ∧
        ((∃ e',e' + rp x v κ T m N ξ0 φ0=e ∧
            Ev x v κ T m θ N1 e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)) ∨
         (∃ e',e' + (rp x v κ T m N ξ0 φ0 + 1)=e ∧
            Ev x v κ T m θ (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)))):=by
  have mF : ∀ {π},π∈NF N ξ0 φ0↔π∈N∧aeval ξ0 π.1=0 ∧ ∑ i,φ0 i * aeval ξ0 (π.2 i)=0:=by
    simp [NF,mem_Kp,mem_Kth,Fit,and_assoc]
  have Fy : ∀ y,NF N ξ0 φ0≤N ⊓ Kth F ξ0 φ0 y:=fun y π h =>
    ⟨(mF.1 h).1,mem_Kth.2 (by rw [Fit,(mF.1 h).2.1,(mF.1 h).2.2,mul_zero])⟩
  have yp : ∀ y π,π∈N→Fit ξ0 φ0 y π→aeval ξ0 π.1=0→π∈NF N ξ0 φ0:=fun y π a b c =>
    mF.2 ⟨a,c,by rwa [Fit,c,mul_zero] at b⟩
  have m1 : ∀ y,_:=fun y => dl_mod (v:=v) hT hc (A:=N ⊓ Kth F ξ0 φ0 y) (B:=N ⊓ Kp F R ξ0)
    inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (mem_Kp.1 h.2.2)
  have m2 : ∀ y y',y≠y'→_:=fun y y' e => dl_mod (v:=v) hT hc (A:=N ⊓ Kth F ξ0 φ0 y)
    (B:=N ⊓ Kth F ξ0 φ0 y') inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (by
      have a:Fit ξ0 φ0 y π:=h.1.2
      have b:Fit ξ0 φ0 y' π:=h.2.2
      exact (mul_eq_mul_right_iff.1 (a.symm.trans b)).resolve_left e)
  have m3:=dl_mono (v:=v) hT hc (A:=NF N ξ0 φ0) (B:=N ⊓ Kp F R ξ0) inf_le_left
  have free : ∀ {l:ℕ} (ξ:Fin (l + 1)→K) (φ:Fin (l + 1)→R→K) (e χ i:ℕ) y,ξ 0=ξ0 →
      φ 0=φ0→dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e →
      2 * dl x v κ T N m + θ + 1≤3 * dl x v κ T (KK N ξ φ y) m + e→i < m →
      Lv x v κ T (KK N ξ φ y) i = ⊥ → m + θ + 1≤dl x v κ T (KK N ξ φ y) m + i →
      2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m≤dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m →
      χ + dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m≤dl x v κ T N m →
      ∃ e',e' + χ=e∧Ev x v κ T m θ (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j):=by
    rintro l ξ φ e χ i y rfl rfl h2 h3 i1 i2 i3 r1 r2
    set κ':=KK (NF N (ξ 0) (φ 0)) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) fun j => y (Fin.succ j)
    have k1:κ'≤KK N ξ φ y:=fun π h => mem_KK.2 ⟨(mF.1 (mem_KK.1 h).1).1,
      Fin.forall_fin_succ.2 ⟨(Fy _ (mem_KK.1 h).1).2,(mem_KK.1 h).2⟩⟩
    have k2:=dl_mod (v:=v) hT hc (A:=KK N ξ φ y) (E:=κ') (C:=N ⊓ Kth F (ξ 0) (φ 0) (y 0))
      (fun π h => ⟨(mem_KK.1 h).1,(mem_KK.1 h).2 0⟩) (Fy (y 0))
      fun π h => mem_KK.2 ⟨h.2,fun j => (mem_KK.1 h.1).2 _⟩
    have k3:=dl_mono (v:=v) hT hc (A:=κ') (B:=NF N (ξ 0) (φ 0)) inf_le_left
    have k4:=dl_Kp (v:=v) hT hc (N ⊓ Kth F (ξ 0) (φ 0) (y 0)) (ξ 0)
    have k5:=dl_mono (v:=v) hT hc (A:=N ⊓ Kth F (ξ 0) (φ 0) (y 0) ⊓ Kp F R (ξ 0))
      fun π h => yp _ π h.1.1 h.1.2 (mem_Kp.1 h.2)
    refine ⟨e - χ,by omega,fun j => y (Fin.succ j),by_contra fun n => ?_,?_,?_⟩
    · have:=dl_rank1 hT (le_bot_iff.1 (i2 ▸ Lv_mono le_rfl k1:Lv x v κ T κ' i ≤ ⊥)) hc n
      omega
    · show _≤dl x v κ T κ' m + _
      omega
    · show _≤3 * dl x v κ T κ' m + _
      omega
  by_cases rich : ∃ y,dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m < 2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 y) m
  · obtain ⟨y1,hy⟩:=rich
    refine ⟨_,.inr ⟨y1,rfl⟩,?_⟩
    rintro l ξ φ e e1 e2 ⟨y,h1,h2,h3⟩
    refine (ev_cases hT hc h1 h2 h3).imp_right fun ⟨g,i,i1,i2,i3⟩ => ⟨g,?_⟩
    have a:=m1 y1
    by_cases c:y 0=y1
    · have k:KK (N ⊓ Kth F ξ0 φ0 y1) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) (fun j => y (Fin.succ j)) =
          KK N ξ φ y:=by
        ext π
        simp only [mem_KK,Submodule.mem_inf,mem_Kth,Fin.forall_fin_succ,e1,e2,c,and_assoc]
      have k3:=dl_mono (v:=v) hT hc (k.ge.trans inf_le_left)
      refine .inl ⟨e - rp x v κ T m N ξ0 φ0,?_,fun j => y (Fin.succ j),?_⟩
      · unfold rp; omega
      · rw [k]; unfold rp; exact ⟨h1,by omega,by omega⟩
    · have b:=m2 _ _ c
      exact .inr (free ξ φ e _ i y e1 e2 h2 h3 i1 i2 i3 (by omega) (by unfold rp; omega))
  · push Not at rich
    refine ⟨_,.inl rfl,?_⟩
    rintro l ξ φ e e1 e2 ⟨y,h1,h2,h3⟩
    refine (ev_cases hT hc h1 h2 h3).imp_right fun ⟨g,i,i1,i2,i3⟩ => ⟨g,?_⟩
    have a:=m1 (y 0)
    exact .inl (free ξ φ e _ i y e1 e2 h2 h3 i1 i2 i3 (rich _) (by unfold rp; omega))
omit hT hc in
lemma Pr_subm [Fintype F] {V:Type} [AddCommGroup V] [Module F V] [Fintype V] (U:Submodule F V) :
    Pr (fun a => a∈U)=(1 / Fintype.card F:ℚ) ^ (finrank F V - finrank F U):=by
  classical
  have:Module.Finite F V:=Module.Finite.of_finite
  have h:=U.finrank_le
  have q:(0:ℚ) < Fintype.card F:=by exact_mod_cast Fintype.card_pos
  unfold Pr
  rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K:=F) (V:=V),
    show Fintype.card {a // a∈U}=_ from Module.card_eq_pow_finrank (K:=F) (V:=U),one_div,
    inv_pow,pow_sub₀ _ q.ne' h]
  push_cast
  field_simp
theorem step_mean [Fintype F] [Fintype K] {w:ℕ} {e:R→ℕ} {be:R→K} (he : ∀ i,e i < w)
    (N) (ξ:K) (h:dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * finrank F K≤dl x v κ T N m) :
    Ex (fun a:K => (1 / Fintype.card F:ℚ) ^ rp x v κ T m N ξ fun i => a ^ e i * be i) ≤
      ((w - 1:ℕ):ℚ) / Fintype.card K + 1 / Fintype.card K:=by
  classical
  have:Module.Finite F K:=Module.Finite.of_finite
  have:=fun N => Lv_fin (v:=v) (N:=N) hT hc
  set W:=Lv x v κ T (N ⊓ Kp F R ξ) m
  have:Finite W:=Module.finite_of_finite F
  have:Fintype W:=Fintype.ofFinite _
  have sub : ∀ A≤N ⊓ Kp F R ξ,Pr (fun π:W => π.1∈A) =
      (1 / Fintype.card F:ℚ) ^ (dl x v κ T (N ⊓ Kp F R ξ) m - dl x v κ T A m):=fun A hA => by
    have:=Pr_subm ((Lv x v κ T A m).comap W.subtype)
    rw [(Submodule.comapSubtypeEquivOfLe (Lv_mono le_rfl hA)).finrank_eq] at this
    refine Eq.trans ?_ this
    congr 1; funext π
    exact propext ⟨fun h => ⟨π.2.1,h⟩,fun h => h.2⟩
  have e1:Ex (fun a:K => (1 / Fintype.card F:ℚ) ^ rp x v κ T m N ξ fun i => a ^ e i * be i) =
      Pr (fun o:W × K => o.1.1∈NF N ξ fun i => o.2 ^ e i * be i):=by
    rw [← Pr_equiv (Equiv.prodComm K W),Pr_eq_Ex,Ex_prod]
    congr 1; funext a
    rw [rp,← sub (NF N ξ fun i => a ^ e i * be i) inf_le_left,Pr_eq_Ex]; rfl
  rw [e1,add_comm]
  refine (Pr_step (fun π:W => π.1∈N ⊓ Kev F e be ξ) _ (by positivity) fun π hπ => ?_).trans
    (add_le_add ?_ le_rfl)
  · refine le_trans (Pr_mono fun a ha => ?_) (Pr_pow (w:=w)
      (c:=fun t => ∑ i,(if e i=t then be i else 0) * aeval ξ (π.1.2 i)) fun z => hπ
        ⟨π.2.2.1,mem_Kev.2 ⟨mem_Kp.1 π.2.2.2,fun t => ?_⟩⟩)
    · have:Fit ξ (fun i => a ^ e i * be i) 0 π.1:=ha.2
      rw [Fit,zero_mul] at this
      simp only [mul_sum]
      rw [sum_comm]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) this
      rw [sum_eq_single ⟨e i,he i⟩ (fun t _ n => by rw [ite_eq_right fun c => n (Fin.ext c.symm)]; simp)
        (by simp)]
      simp [mul_assoc]
    · by_cases c:t < w
      · exact congrFun z ⟨t,c⟩
      · exact sum_eq_zero fun i _ => by rw [ite_eq_right (by have:=he i; lia),zero_mul]
  · rw [sub (N ⊓ Kev F e be ξ) (inf_le_inf_left _ inf_le_left),Module.card_eq_pow_finrank (K:=F) (V:=K)]
    push_cast
    rw [← one_div_pow]
    have:=dl_Kp (v:=v) hT hc N ξ
    have q:(1:ℚ)≤Fintype.card F:=by exact_mod_cast Fintype.card_pos
    exact pow_le_pow_of_le_one (by positivity) (by rwa [div_le_one (by positivity)]) (by lia)
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R K:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K] [Algebra F K]
  {κ m:ℕ} {T:Finset ι}
noncomputable def evK (ξ:K):PG K R →ₗ[K] K × (R→K) where
  toFun π:=(π.1.eval ξ,fun r => (π.2 r).eval ξ)
  map_add' a b:=by ext <;> simp
  map_smul' c a:=by ext <;> simp
def Ind {β:Type} (h:β→PG K R) (B:Finset β):Prop :=
  ∀ c:β→K[X],∑ b∈B,c b • h b=0 → ∀ b∈B,c b=0
lemma coef_div {ξ:K} {u:K[X]} {j:ℕ} (h : ∀ n,j≤n→((X - C ξ) * u).coeff n=0) :
    ∀ n,j≤n→u.coeff n=0 :=
  (degree_lt_iff_coeff_zero _ _).1 ((degree_le_mul_left u (X_sub_C_ne_zero ξ)).trans_lt
    (by rw [mul_comm]; exact (degree_lt_iff_coeff_zero _ _).2 h))
lemma bad_card {x:ι→K} {v:ι→R→K} (hT:Tr x T) (hc:κ + m≤T.card) {β:Type}
    {h:β→PG K R} {B:Finset β} (hB : ∀ b∈B,h b∈Vs x v κ T m) (hI:Ind h B) (S:Finset K)
    (hS : ∀ ξ∈S,(∀ s,x s≠ξ) ∧ ¬ LinearIndepOn K (fun b => evK ξ (h b)) B):S.card≤m:=by
  classical
  have : ∀ ξ:S,∃ (c:β→K) (u:Vs x v κ T m),(∃ b∈B,c b≠0) ∧
      (X - C ξ.1:K[X]) • u.1 = ∑ b∈B,C (c b) • h b:=fun ξ => by
    obtain ⟨c,h1,h2⟩:=not_linearIndepOn_finset_iff.1 (hS _ ξ.2).2
    simp only [← map_smul,← map_sum] at h1
    have hm : ∑ b∈B,c b • h b∈Vs x v κ T m:=sum_mem fun b hb => Submodule.smul_mem _ _ (hB b hb)
    have e : ∑ b∈B,C (c b) • h b = ∑ b∈B,c b • h b :=
      sum_congr rfl fun b _ => algebraMap_smul K[X] (c b) (h b)
    rw [← e] at h1 hm
    refine ⟨c,?_⟩
    generalize ∑ b∈B,C (c b) • h b=ν at h1 hm
    obtain ⟨p,hp⟩:=dvd_iff_isRoot.2 (congrArg Prod.fst h1:ν.1.eval ξ.1=0)
    choose g hg using fun r => dvd_iff_isRoot.2 (congrFun (congrArg Prod.snd h1) r:(ν.2 r).eval ξ.1=0)
    refine ⟨⟨(p,g),coef_div (hp ▸ hm.1),fun r => coef_div (hg r ▸ hm.2.1 r),fun s hs r => ?_⟩,h2,
      Prod.ext hp.symm (funext fun r => (hg r).symm)⟩
    have:=hm.2.2 s hs r
    rw [hp,hg,eval_mul,eval_mul,mul_assoc] at this
    exact mul_left_cancel₀ (by simpa [sub_eq_zero] using (hS _ ξ.2).1 s) this
  choose c u h1 h2 using this
  have:=(Vs_top (v:=v) hT hc).1
  have li:LinearIndependent K u:=Fintype.linearIndependent_iff.2 fun d hd ξ0 => by
    have hd' : ∑ ξ,C (d ξ) • (u ξ).1=0:=by
      have:=congrArg Subtype.val hd
      simp only [Submodule.coe_sum,Submodule.coe_smul] at this
      exact (sum_congr rfl fun ξ _ => algebraMap_smul K[X] (d ξ) (u ξ).1).trans this
    obtain ⟨b,hb,c0⟩:=h1 ξ0
    have z:=hI (fun b => ∑ ξ,C (d ξ) * (∏ ζ∈univ.erase ξ,(X - C ζ.1)) * C (c ξ b)) (by
      simp only [sum_smul]
      rw [sum_comm,← smul_zero (∏ ζ:S,(X - C ζ.1)),← hd',smul_sum]
      refine sum_congr rfl fun ξ _ => ?_
      simp only [mul_smul _ (C (c ξ _)),← smul_sum,← h2]
      rw [smul_smul,smul_smul,← mul_prod_erase _ _ (mem_univ ξ)]
      congr 1; ring) b hb
    have:=congrArg (eval ξ0.1) z
    simp only [eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,eval_zero] at this
    rw [sum_eq_single ξ0 (fun ξ _ e => by
      rw [prod_eq_zero (mem_erase.2 ⟨e.symm,mem_univ ξ0⟩) (sub_self _)]; simp) (by simp)] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right c0)).resolve_right
      (prod_ne_zero_iff.2 fun ζ hζ e => (mem_erase.1 hζ).1 (Subtype.ext (sub_eq_zero.1 e)).symm)
  simpa using li.fintype_card_le_finrank.trans (Vs_top hT hc).2
variable (e:R→ℕ) (be:R→K)
noncomputable def pack (g:R→F[X]):R→K[X]:=fun r =>
  ∑ i,C (if e i=e r then be i else 0) * (g i).map (algebraMap F K)
noncomputable def hat:PG F R →+ PG K R where
  toFun π:=(π.1.map (algebraMap F K),pack e be π.2)
  map_zero':=by ext <;> simp [pack]
  map_add' a b:=by
    refine Prod.ext (by simp) (funext fun r => ?_)
    simp [pack,mul_add,sum_add_distrib]
lemma hat_smul (f:F[X]) (π:PG F R):hat e be (f • π)=f.map (algebraMap F K) • hat e be π:=by
  refine Prod.ext (by simp [hat]) (funext fun r => ?_)
  simp [hat,pack,mul_sum,mul_left_comm]
lemma cross_hat (a b:PG F R):cross (hat e be a) (hat e be b)=pack e be (cross a b):=by
  funext r
  simp [hat,pack,cross,mul_sub,sum_mul,mul_assoc]
variable {e be}
lemma pack_inj (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1) {g:R→F[X]}
    (h:pack e be g=0):g=0:=by
  ext i n
  have:=congrArg (·.coeff n) (congrFun h i)
  simp only [pack,finsetSum_coeff,coeff_C_mul,coeff_map,Pi.zero_apply,coeff_zero,ite_mul,
    zero_mul,← sum_filter] at this
  refine Fintype.linearIndependent_iff.1 (hb (e i)) (fun l => (g l.1).coeff n) ?_ ⟨i,rfl⟩
  rw [sum_subtype (p:=fun l => e l=e i) _ (by simp)] at this
  rw [← this]
  exact sum_congr rfl fun l _ => by rw [Algebra.smul_def,mul_comm]
variable {x:ι→F} {v:ι→R→F}
lemma hat_mem {j} {a:PG F R} (ha:a∈Vs x v κ T j):hat e be a∈Vs (fun s => algebraMap F K (x s))
    (fun s r => ∑ i,(if e i=e r then be i else 0) * algebraMap F K (v s i)) κ T j:=by
  refine ⟨fun n h => by simp [hat,ha.1 n h],fun r n h => ?_,fun s hs r => ?_⟩
  · show (pack e be a.2 r).coeff n=0
    simp only [pack,finsetSum_coeff,coeff_C_mul,coeff_map,ha.2.1 _ n h,map_zero,mul_zero,
      sum_const_zero]
  · show (a.1.map _).eval _ * _=(pack e be a.2 r).eval _
    simp only [pack,eval_finsetSum,eval_mul,eval_C,eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval,← ha.2.2 s hs,map_mul,mul_sum,mul_left_comm]
lemma thick_of [Fintype K] (hT:Tr x T) (hc:κ + m≤T.card) {D:ℕ} (hD:2≤D)
    {N:Submodule F[X] (PG F R)} {B:Finset (PG F R)} (hB : ∀ b∈B,b∈Vs x v κ T m)
    (hI:Ind (hat e be) B) (P:Finset (ℕ × PG F R))
    (hP : ∀ p∈P,p.1 < D∧p.1≤m∧p.2∈B∧p.2∈Lv x v κ T N (m - p.1)) :
    ∃ f:K[X],f≠0∧f.natDegree≤m ∧ ∀ ξ,Gen F ξ D→f.eval ξ≠0 →
      dl x v κ T (N ⊓ Kev F e be ξ) m + P.card≤dl x v κ T N m:=by
  classical
  let S:=univ.filter fun ξ:K => (∀ s,algebraMap F K (x s)≠ξ) ∧
    ¬ LinearIndepOn K (fun b:PG F R => evK ξ (hat e be b)) B
  refine ⟨∏ ξ∈S,(X - C ξ),prod_ne_zero_iff.2 fun _ _ => X_sub_C_ne_zero _,?_,fun ξ hξ hf => ?_⟩
  · rw [natDegree_finsetProd_X_sub_C_eq_card]
    exact bad_card (fun a ha b hb z => hT ha hb ((algebraMap F K).injective z)) hc
      (fun b h => hat_mem (hB b h)) hI S fun ξ h => (mem_filter.1 h).2
  have l1:LinearIndepOn K (fun b:PG F R => evK ξ (hat e be b)) B:=by_contra fun h => hf (by
    rw [eval_prod]
    exact prod_eq_zero (mem_filter.2 ⟨mem_univ ξ,fun s => sub_ne_zero.1 (hξ.unit hD _).ne_zero,h⟩)
      (by simp))
  have l2:LinearIndependent F fun t:Fin D => ξ ^ (t:ℕ) :=
    Fintype.linearIndependent_iff.2 fun g hg t => by
      have z : ∑ t:Fin D,C (g t) * X ^ (t:ℕ)=0:=by_contra fun h =>
        (hξ _ h ((natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt g))).ne_zero
          (by simpa [Algebra.smul_def] using hg)
      simpa [Fin.val_inj] using congrArg (·.coeff t) z
  have sm : ∀ (f:F[X]) a,evK ξ (hat e be (f • a))=aeval ξ f • evK ξ (hat e be a):=fun f a => by
    rw [hat_smul]; ext <;> simp [evK]
  let ev:PG F R →ₗ[F] K × (R→K) :=
    { toFun:=fun a => evK ξ (hat e be a)
      map_add':=by simp
      map_smul':=fun c a => by
        rw [← algebraMap_smul F[X] c a,sm]; simp }
  have l3:=(linearIndependent_smul l2 l1).comp
    (fun p:P => ((⟨p.1.1,(hP _ p.2).1⟩,⟨p.1.2,(hP _ p.2).2.2.1⟩):Fin D × (B:Set (PG F R))))
    fun p q h => Subtype.ext (Prod.ext (congrArg (·.1.1) h) (congrArg (·.2.1) h))
  have:=fun N => Lv_fin (v:=v) (N:=N) hT hc
  have r1:=rank_null ev (Lv x v κ T N m)
  have r2:Fintype.card P≤finrank F ((Lv x v κ T N m).map ev):=by
    rw [← finrank_span_eq_card l3]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨p,rfl⟩
    obtain ⟨-,a,-,b⟩:=hP _ p.2
    have:=sh_memN b (Nat.sub_le m p.1.1)
    rw [Nat.sub_sub_self a] at this
    exact ⟨_,this,(sm (X ^ p.1.1) p.1.2).trans (by simp)⟩
  have r3:dl x v κ T (N ⊓ Kev F e be ξ) m ≤
      finrank F (Lv x v κ T N m ⊓ LinearMap.ker ev:Submodule F _) :=
    Submodule.finrank_mono fun a ha => ⟨⟨ha.1,ha.2.1⟩,by
      obtain ⟨k1,k2⟩:=mem_Kev.1 ha.2.2
      refine Prod.ext (by simpa [ev,evK,hat] using k1) (funext fun r => ?_)
      show (pack e be a.2 r).eval ξ=0
      simp only [pack,eval_finsetSum,eval_mul,eval_C,eval_map_algebraMap,k2]⟩
  rw [Fintype.card_coe] at r2
  unfold dl at *
  lia
lemma poly_dec {D:ℕ} (β:Basis (Fin D) F K) (c:K[X]) :
    ∃ d:Fin D→F[X],c = ∑ u,C (β u) * (d u).map (algebraMap F K):=by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,rfl⟩:=hp; obtain ⟨d',rfl⟩:=hq
    exact ⟨d + d',by simp [mul_add,sum_add_distrib]⟩
  | monomial n a =>
    refine ⟨fun u => monomial n (β.repr a u),?_⟩
    conv_lhs => rw [← β.sum_repr a]
    simp only [map_sum,map_monomial,C_mul_monomial,Algebra.smul_def,mul_comm (β _)]
lemma Ind_ext {β:Type} (h:β→PG K R) {B U:Finset β} (hU:B ⊆ U) (hI:Ind h B) :
    ∃ B',B ⊆ B'∧B' ⊆ U∧Ind h B' ∧
      ∀ a∈U,∃ δ≠(0:K[X]),∃ c:β→K[X],δ • h a = ∑ b∈B',c b • h b:=by
  classical
  obtain ⟨B',h1,h2⟩:=exists_max_image (U.powerset.filter fun B' => B ⊆ B'∧Ind h B') card
    ⟨B,mem_filter.2 ⟨mem_powerset.2 hU,Subset.rfl,hI⟩⟩
  obtain ⟨a1,a2,a3⟩:=mem_filter.1 h1
  have a1:=mem_powerset.1 a1
  refine ⟨B',a2,a1,a3,fun a ha => ?_⟩
  by_cases m:a∈B'
  · exact ⟨1,one_ne_zero,Pi.single a 1,by simp [Pi.single_apply,m]⟩
  by_contra! hn
  have:=h2 (insert a B') (mem_filter.2 ⟨mem_powerset.2 (insert_subset ha a1),
    a2.trans (subset_insert _ _),fun c hc => ?_⟩)
  · rw [card_insert_of_notMem m] at this; lia
  rw [sum_insert m] at hc
  have z:c a=0:=by_contra fun z => hn _ z (-c) (by
    simpa [sum_neg_distrib] using eq_neg_of_add_eq_zero_left hc)
  rw [z,zero_smul,zero_add] at hc
  exact forall_mem_insert _ _ _ |>.2 ⟨z,a3 c hc⟩
lemma level_le [FiniteDimensional F K] (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1)
    (hT:Tr x T) {l:ℕ} (hc:κ + (l + 1)≤T.card) {N:Submodule F[X] (PG F R)} {B:Finset (PG F R)}
    (hB : ∀ a∈Lv x v κ T N (l + 1),∃ δ≠(0:K[X]),∃ c:PG F R→K[X],
      δ • hat e be a = ∑ b∈B,c b • hat e be b) :
    dl x v κ T N (l + 1)≤dl x v κ T N l + finrank F K * B.card:=by
  classical
  rw [← dl_lead hT hc]
  set W:=LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)
  let w:=Module.finBasis F W
  choose a ha using fun k => (w k).2
  choose δ δ0 c hc using fun k => hB _ (a k).2
  choose d hd using fun k b => poly_dec (Module.finBasis F K) ((∏ k'∈univ.erase k,δ k') * c k b)
  have li:LinearIndependent F[X] fun k (p:Fin (finrank F K) × B) => d k p.2 p.1 :=
    Fintype.linearIndependent_iff.2 fun f hf => by
      have z:(∏ k,δ k) • hat e be (∑ k,f k • (a k).1)=0:=by
        have : ∀ k,(∏ k,δ k) • hat e be (f k • (a k).1) = ∑ b∈B,((f k).map (algebraMap F K) *
            ((∏ k'∈univ.erase k,δ k') * c k b)) • hat e be b:=fun k => by
          simp only [mul_smul,← smul_sum,← hc]
          rw [hat_smul,← prod_erase_mul _ _ (mem_univ k),smul_comm,mul_smul]
        rw [map_sum,smul_sum]
        simp only [this,hd]
        rw [sum_comm]
        refine sum_eq_zero fun b hb => ?_
        rw [← sum_smul]
        simp only [mul_sum]
        rw [sum_comm,sum_eq_zero,zero_smul]
        intro u _
        have:=congrArg (Polynomial.map (algebraMap F K)) (congrFun hf (u,⟨b,hb⟩))
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Polynomial.map_sum,Polynomial.map_mul,
          Pi.zero_apply,Polynomial.map_zero] at this
        simp only [mul_left_comm _ (C _),← mul_sum,this,mul_zero]
      have z:=(smul_eq_zero.1 z).resolve_left (prod_ne_zero_iff.2 fun k _ => δ0 k)
      have z : ∑ k,f k • (a k).1=0:=Prod.ext (Polynomial.map_eq_zero _ |>.1 (congrArg Prod.fst z))
        (pack_inj hb (congrArg Prod.snd z))
      by_contra! hn
      obtain ⟨k1,h1⟩:=hn
      obtain ⟨k0,h2,h3⟩:=exists_max_image (univ.filter fun k => f k≠0) (fun k => (f k).natDegree)
        ⟨k1,by simpa⟩
      have h4 : ∀ k,(f k).natDegree≤(f k0).natDegree:=fun k => by
        by_cases q:f k=0
        · simp [q]
        · exact h3 k (by simpa)
      have:=congrArg (lead κ ((f k0).natDegree + l)) z
      rw [map_sum,map_zero,sum_congr rfl fun k _ => lead_smul (a k).2.1 (h4 k)] at this
      refine leadingCoeff_ne_zero.2 (mem_filter.1 h2).2 (Fintype.linearIndependent_iff.1
        w.linearIndependent (fun k => (f k).coeff (f k0).natDegree) (Subtype.ext ?_) k0)
      simp only [Submodule.coe_sum,Submodule.coe_smul,← ha]
      exact this
  have:=li.fintype_card_le_finrank
  simp only [Fintype.card_fin,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_coe] at this
  lia
lemma level_le_trace [FiniteDimensional F K] (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1)
    (hT:Tr x T) {l:ℕ} (hc:κ + (l + 1)≤T.card) {N:Submodule F[X] (PG F R)} {B:Finset (PG F R)}
    (hB : ∀ a∈Lv x v κ T N (l + 1),∃ δ≠(0:K[X]),∃ c:PG F R→K[X],
      δ • hat e be a = ∑ b∈B,c b • hat e be b) {b0} (h0:b0∈B) (p0:b0.1≠0) :
    dl x v κ T N (l + 1) + finrank F K≤dl x v κ T N l + finrank F K * B.card + 1:=by
  classical
  rw [← dl_lead hT hc]
  set W:=LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)
  let w:=Module.finBasis F W
  choose a ha using fun k => (w k).2
  choose δ δ0 c hc using fun k => hB _ (a k).2
  choose d hd using fun k b => poly_dec (Module.finBasis F K) ((∏ k'∈univ.erase k,δ k') * c k b)
  have li:LinearIndependent F[X] fun k (p:Option (Fin (finrank F K) × B.erase b0)) =>
      p.elim (a k).1.1 fun p => d k p.2 p.1 :=
    Fintype.linearIndependent_iff.2 fun f hf => by
      have z:(∏ k,δ k) • hat e be (∑ k,f k • (a k).1)=(∑ k,(f k).map (algebraMap F K) *
          ∑ u,C (Module.finBasis F K u) * (d k b0 u).map (algebraMap F K)) • hat e be b0:=by
        have : ∀ k,(∏ k,δ k) • hat e be (f k • (a k).1) = ∑ b∈B,((f k).map (algebraMap F K) *
            ((∏ k'∈univ.erase k,δ k') * c k b)) • hat e be b:=fun k => by
          simp only [mul_smul,← smul_sum,← hc]
          rw [hat_smul,← prod_erase_mul _ _ (mem_univ k),smul_comm,mul_smul]
        rw [map_sum,smul_sum]
        simp only [this,hd]
        rw [sum_comm,← add_sum_erase _ _ h0,← sum_smul,add_eq_left]
        refine sum_eq_zero fun b hb => ?_
        rw [← sum_smul]
        simp only [mul_sum]
        rw [sum_comm,sum_eq_zero,zero_smul]
        intro u _
        have:=congrArg (Polynomial.map (algebraMap F K)) (congrFun hf (some (u,⟨b,hb⟩)))
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Polynomial.map_sum,Polynomial.map_mul,
          Pi.zero_apply,Polynomial.map_zero,Option.elim_some] at this
        simp only [mul_left_comm _ (C _),← mul_sum,this,mul_zero]
      have z1:(∑ k,f k • (a k).1).1=0:=by simpa [Prod.fst_sum] using congrFun hf none
      have z2:(∏ k,δ k) * ((∑ k,f k • (a k).1).1.map (algebraMap F K)) =
        _ * b0.1.map (algebraMap F K):=congrArg Prod.fst z
      rw [z1,Polynomial.map_zero,mul_zero] at z2
      rw [(mul_eq_zero.1 z2.symm).resolve_right (by simpa),zero_smul] at z
      have z:=(smul_eq_zero.1 z).resolve_left (prod_ne_zero_iff.2 fun k _ => δ0 k)
      have z : ∑ k,f k • (a k).1=0:=Prod.ext (Polynomial.map_eq_zero _ |>.1 (congrArg Prod.fst z))
        (pack_inj hb (congrArg Prod.snd z))
      by_contra! hn
      obtain ⟨k1,h1⟩:=hn
      obtain ⟨k0,h2,h3⟩:=exists_max_image (univ.filter fun k => f k≠0) (fun k => (f k).natDegree)
        ⟨k1,by simpa⟩
      have h4 : ∀ k,(f k).natDegree≤(f k0).natDegree:=fun k => by
        by_cases q:f k=0
        · simp [q]
        · exact h3 k (by simpa)
      have:=congrArg (lead κ ((f k0).natDegree + l)) z
      rw [map_sum,map_zero,sum_congr rfl fun k _ => lead_smul (a k).2.1 (h4 k)] at this
      refine leadingCoeff_ne_zero.2 (mem_filter.1 h2).2 (Fintype.linearIndependent_iff.1
        w.linearIndependent (fun k => (f k).coeff (f k0).natDegree) (Subtype.ext ?_) k0)
      simp only [Submodule.coe_sum,Submodule.coe_smul,← ha]
      exact this
  have:=li.fintype_card_le_finrank
  simp only [Fintype.card_fin,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_option] at this
  rw [← card_erase_add_one h0,mul_add]
  lia
theorem thick_pack [Fintype F] [Fintype K]
    (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1) (hT:Tr x T) (hc:κ + m≤T.card)
    {D θ:ℕ} (hK:finrank F K=D) (hD:2≤D) (hθ:2 * D * D≤θ + 2 * D)
    {N:Submodule F[X] (PG F R)} (h:Go x v κ T m θ N) :
    ∃ f:K[X],f≠0∧f.natDegree≤m ∧ ∀ ξ,Gen F ξ D→f.eval ξ≠0 →
      dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * D≤dl x v κ T N m:=by
  classical
  have:FiniteDimensional F K:=Module.Finite.of_finite
  obtain ⟨N',hN,i1,i2,a1,a2,a3,a4,a5,a6⟩:=h
  suffices ∃ (B:Finset (PG F R)) (P:Finset (ℕ × PG F R)),(∀ b∈B,b∈Vs x v κ T m) ∧
      Ind (hat e be) B∧2 * D≤P.card ∧
      ∀ p∈P,p.1 < D∧p.1≤m∧p.2∈B∧p.2∈Lv x v κ T N (m - p.1) by
    obtain ⟨B,P,b1,b2,b3,b4⟩:=this
    obtain ⟨f,c1,c2,c3⟩:=thick_of hT hc hD b1 b2 P b4
    exact ⟨f,c1,c2,fun ξ h1 h2 => le_trans (by omega) (c3 ξ h1 h2)⟩
  by_cases hh:i2 + D≤m
  · obtain ⟨a,ha,b,hb',z⟩:=a5
    have ab:a≠b:=by rintro rfl; exact z (by funext i; simp [cross])
    obtain ⟨r,hr⟩:=Function.ne_iff.1 fun q => z (pack_inj hb ((cross_hat e be a b).symm.trans q))
    refine ⟨{a,b},range D ×ˢ {a,b},?_,fun c hc => ?_,by simp [card_pair ab,mul_comm],fun p hp => ?_⟩
    · simpa using ⟨Vs_mono a2 ha.1,Vs_mono a2 hb'.1⟩
    · rw [sum_pair ab] at hc
      have e1:c a * (hat e be a).1 + c b * (hat e be b).1=0:=congrArg Prod.fst hc
      have e2:c a * (hat e be a).2 r + c b * (hat e be b).2 r=0:=congrFun (congrArg Prod.snd hc) r
      simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
      constructor <;> refine (mul_eq_zero.1 ?_).resolve_right hr <;> simp only [cross]
      · linear_combination (hat e be b).1 * e2 - (hat e be b).2 r * e1
      · linear_combination (hat e be a).2 r * e1 - (hat e be a).1 * e2
    · obtain ⟨p1,p2⟩:=mem_product.1 hp
      have:=mem_range.1 p1
      refine ⟨this,by omega,p2,Lv_mono (i:=i2 + 1) (by omega) hN ?_⟩
      rcases mem_insert.1 p2 with q | q
      · rwa [q]
      · rwa [mem_singleton.1 q]
  have key : ∀ n,m - D + n≤m → ∃ (B:Finset (PG F R)) (P:Finset (ℕ × PG F R)),
      (∀ b∈B,b∈Lv x v κ T N' (m - D + n))∧Ind (hat e be) B ∧
      (dl x v κ T N' (m - D + n)≤dl x v κ T N' (m - D) + D * P.card ∧
        (B = ∅ ∨ dl x v κ T N' (m - D + n) + D≤dl x v κ T N' (m - D) + D * P.card + 1)) ∧
      ∀ p∈P,m - (m - D + n)≤p.1∧p.1 < D∧p.1≤m∧p.2∈B∧p.2∈Lv x v κ T N (m - p.1):=by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅,∅,by simp,fun _ _ => by simp,by simp,by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨B,P,b1,b2,b3,b4⟩:=ih (by omega)
      have:=Lv_fin (v:=v) (N:=N') (κ:=κ) hT (j:=m - D + n + 1) (by omega)
      obtain ⟨B',c1,c2,c3,c4⟩:=Ind_ext (hat e be) (U:=fs (Lv x v κ T N' (m - D + n + 1)))
        (fun b h => mem_fs.2 (Lv_mono (by omega) le_rfl (b1 b h))) b2
      have l:=level_le hb hT (by omega) fun a h => c4 a (mem_fs.2 h)
      refine ⟨B',P∪{m - (m - D + n + 1)} ×ˢ B',fun b h => mem_fs.1 (c2 h),c3,?_,fun p hp => ?_⟩
      · rw [card_union_of_disjoint (disjoint_left.2 fun p h h' => by
          have:=(b4 p h).1
          have:=mem_singleton.1 (mem_product.1 h').1
          omega),card_product,card_singleton,one_mul,mul_add]
        rw [hK] at l
        refine ⟨l.trans (by omega),B'.eq_empty_or_nonempty.imp_right fun ⟨b0,h0⟩ => ?_⟩
        have l2:=level_le_trace hb hT (by omega) (fun a h => c4 a (mem_fs.2 h)) h0 fun z => by
          have z:=Vs_det hT (by omega) (mem_fs.1 (c2 h0)).1 z
          have:=c3 (fun b => if b=b0 then 1 else 0) (by simp [h0,z]) b0 h0
          simp at this
        rw [hK] at l2
        exact l2.trans (by omega)
      · rcases mem_union.1 hp with h | h
        · obtain ⟨q1,q2,q3,q4,q5⟩:=b4 p h
          exact ⟨by omega,q2,q3,c1 q4,q5⟩
        · obtain ⟨q1,q2⟩:=mem_product.1 h
          have:=mem_singleton.1 q1
          exact ⟨by omega,by omega,by omega,q2,Lv_mono (by omega) hN (mem_fs.1 (c2 q2))⟩
  obtain ⟨B,P,b1,b2,b3,b4⟩:=key (m - (m - D)) (by omega)
  rw [show m - D + (m - (m - D))=m by omega] at b1 b3
  refine ⟨B,P,fun b h => (b1 b h).1,b2,?_,fun p h => (b4 p h).2⟩
  have:=dl_rank1 hT a3 (j:=m - D) (by omega) fun q => a4 (q.mono (Lv_mono (by omega) le_rfl))
  have k:θ + 1 + D≤D * P.card:=by
    rcases b3.2 with rfl | q
    · obtain rfl:P = ∅ := eq_empty_of_forall_notMem fun p h => by simpa using (b4 p h).2.2.2.1
      have:=b3.1
      simp only [card_empty] at this; omega
    · omega
  by_contra! lt
  have:=Nat.mul_le_mul_left D (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ,mul_comm D (2 * D)] at this
  omega
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R K:Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Field K] [Algebra F K] [Fintype K]
  {x:ι→F} {v:ι→R→F} {κ:ℕ} {T:Finset ι} {m:ℕ}
def Sat (N:Submodule F[X] (PG F R)) (ξ:K):Prop := ∀ π,minpoly F ξ • π∈N→π∈N
lemma Sat.inf {N:Submodule F[X] (PG F R)} {ξ ξ0:K} (h:Sat N ξ) (hx:minpoly F ξ0≠minpoly F ξ)
    (φ y):Sat (N ⊓ Kth F ξ0 φ y) ξ:=fun π hπ => ⟨h π hπ.1,by
  have:Module.Finite F K:=Module.Finite.of_finite
  have u:aeval ξ0 (minpoly F ξ)≠0:=fun e => hx (minpoly.eq_of_irreducible_of_monic
    (minpoly.irreducible (.of_finite F _)) e (minpoly.monic (.of_finite F _))).symm
  have:Fit ξ0 φ y (minpoly F ξ • π):=hπ.2
  simp only [Fit,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,map_mul,Prod.smul_fst,
    mul_left_comm _ (aeval ξ0 (minpoly F ξ)),← mul_sum] at this
  exact mul_left_cancel₀ u this⟩
lemma coeff_div {M f:F[X]} (hM:M≠0) {D k:ℕ} (hD:D≤M.natDegree)
    (h : ∀ n,k≤n→(M * f).coeff n=0) (n:ℕ) (hn:k≤n + D):f.coeff n=0:=by
  by_cases f0:f=0
  · simp [f0]
  refine coeff_eq_zero_of_natDegree_lt (lt_of_not_ge fun e => mul_ne_zero hM f0
    (leadingCoeff_eq_zero.1 (h _ ?_)))
  rw [natDegree_mul hM f0]; omega
theorem thick_un (hT:Tr x T) (hc:κ + m≤T.card) {e:R→ℕ} {be:R→K} (he:Function.Injective e)
    (hb : ∀ i,be i≠0) {D:ℕ} (hD:2≤D) {ξ:K} (hξ:D≤(minpoly F ξ).natDegree) {N}
    (hS:Sat N ξ) (g:Go x v κ T m (2 * D - 2) N) :
    dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * D≤dl x v κ T N m:=by
  classical
  have:Module.Finite F K:=Module.Finite.of_finite
  obtain ⟨N',h0,i1,i2,a1,a2,a3,a4,a5,a6⟩:=g
  have s1:=dl_sub (v:=v) hT hc (Nat.sub_le m D) h0
  have s2:dl x v κ T N' (m - D) + 2 * D≤dl x v κ T N' m:=by
    by_cases c:i2 + D≤m
    · have:=dl_twos hT (l:=m - D) (a5.mono (Lv_mono (by omega) le_rfl)) D (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · have:=dl_rank1 hT a3 (j:=m - D) (by omega) fun r => a4 (r.mono (Lv_mono (by omega) le_rfl))
      omega
  have irr:=minpoly.irreducible (A:=F) (x:=ξ) (.of_finite F _)
  have s3:dl x v κ T (N ⊓ Kev F e be ξ) m≤dl x v κ T N (m - D):=by
    have:=Lv_fin (v:=v) (N:=N) (κ:=κ) hT (j:=m - D) (by omega)
    refine le_trans (Submodule.finrank_mono fun π h => ?_) (Submodule.finrank_map_le
      ((LinearMap.lsmul F[X] (PG F R) (minpoly F ξ)).restrictScalars F) _)
    obtain ⟨⟨v1,v2,v3⟩,n1,n2⟩:=h
    obtain ⟨k1,k2⟩:=mem_Kev.1 n2
    obtain ⟨p,hp⟩:=minpoly.dvd F ξ k1
    choose g hg using fun i => minpoly.dvd F ξ (p:=π.2 i) (by
      have:=k2 (e i)
      simp only [he.eq_iff,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at this
      exact (mul_eq_zero.1 this).resolve_left (hb i))
    have E:minpoly F ξ • (p,g)=π:=Prod.ext hp.symm (funext fun i => (hg i).symm)
    refine ⟨(p,g),⟨⟨fun n hn => coeff_div irr.ne_zero hξ (hp ▸ v1) n (by omega),
      fun i n hn => coeff_div irr.ne_zero hξ (hg i ▸ v2 i) n (by omega),fun s hs i => ?_⟩,
      hS _ (E ▸ n1)⟩,E⟩
    have u:(minpoly F ξ).eval (x s)≠0:=fun z => by
      have:(minpoly F ξ).natDegree=1:=natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr z)
      omega
    have:=v3 s hs i
    rw [hp,hg,eval_mul,eval_mul,mul_assoc] at this
    exact mul_left_cancel₀ u this
  omega
theorem strata_roots_ind (hT:Tr x T) (hc:T.card=κ + m) {w:ℕ} {e:R→ℕ} {be:R→K}
    (he : ∀ i,e i < w) (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1) {D θ δs:ℕ}
    (hK:finrank F K=D) (hD:2≤D) (hθ:D≤θ)
    (hs : ∀ (A:Finset K) N,(∀ ξ∈A,D≤(minpoly F ξ).natDegree∧Sat N ξ)→Go x v κ T m θ N →
      Pr (fun ξ:A => ¬ dl x v κ T (N ⊓ Kev F e be ξ.1) m + 2 * D≤dl x v κ T N m)≤δs / A.card) :
    ∀ (l:ℕ) (A:Fin l→Finset K) (N) (n:ℕ) (E:ℚ),
      (∀ j,∀ ξ∈A j,D≤(minpoly F ξ).natDegree∧Sat N ξ) →
      (∀ j j',j≠j' → ∀ ξ∈A j,∀ ξ'∈A j',minpoly F ξ≠minpoly F ξ') →
      (∀ δ δ':Fin l→ℕ,∑ j,δ' j≤m - 2→(∀ j,δ j=δ' j∨δ j=δs) →
        ∏ j,((δ j:ℚ) / (A j).card + (((w - 1:ℕ):ℚ) / Fintype.card K + 1 / Fintype.card K))≤E) →
      Pr (fun ω : ∀ j,A j × K => Ev x v κ T m θ N n (fun j => (ω j).1.1)
        fun j i => (ω j).2 ^ e i * be i)≤cS (Fintype.card F) l m * Fintype.card F ^ n * E:=by
  classical
  have:Module.Finite F K:=Module.Finite.of_finite
  have q1:(1:ℚ) < Fintype.card F:=by exact_mod_cast Fintype.one_lt_card
  have kp:(0:ℚ) < Fintype.card K:=by exact_mod_cast Fintype.card_pos
  set q:ℚ:=(Fintype.card F:ℚ) with hq
  have q2:0 < q - 1:=by linarith
  have t1:1 + 1 / q≤q / (q - 1):=by
    rw [le_div_iff₀ q2]; field_simp; nlinarith
  have t2:1≤q / (q - 1):=le_trans (le_add_of_nonneg_right (by positivity)) t1
  set c:ℚ:=((w - 1:ℕ):ℚ) / Fintype.card K + 1 / Fintype.card K with hcc
  have c0:0 < c:=by positivity
  clear_value c q
  intro l
  induction l with
  | zero =>
    intro A N n E _ _ hE
    have:=hE 0 0 (by simp) (by simp)
    refine (Pr_le_one _).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_
      (one_le_pow₀ q1.le)) (by simpa using this))
    unfold cS
    rw [← hq]
    exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ t2)
  | succ l ih =>
    intro A N n E hG hX hE
    have E0:0≤E:=le_trans (prod_nonneg fun _ _ => add_nonneg (by positivity) c0.le)
      (hE 0 0 (by simp) fun _ => .inl rfl)
    have hA:Pairwise fun j j' => Disjoint (A j) (A j'):=fun j j' h =>
      disjoint_left.2 fun ξ a b => hX j j' h ξ a ξ b rfl
    have p1:=pin_end_lemma (v:=v) hT hc N n (fun (ω : ∀ j,A j × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ e i * be i) hK hD (fun ω => sep_of (fun j => (hG j _ (ω j).1.2).1)
        fun j j' h => by_contra fun z => hX j j' z _ (ω j).1.2 _ (ω j').1.2 h) E0 fun b b0 hd => by
      obtain ⟨t,ht⟩:=pk_ne' he hb b0
      refine (prod_mom' (O:=fun j => A j × K)
        (fun j o => ∑ i,o.2 ^ e i * be i * aeval o.1.1 (b i)=0) (by positivity) _ fun j => ?_).trans
        (hE _ _ ((roots_sum A hA ht).trans (pk_deg _ _ hd t)) fun _ => .inl rfl)
      have:=node_two (e:=fun i => ((⟨e i,he i⟩:Fin w),i)) (be:=be) (b:=b) (A j) t
      rw [Pr_sub _ fun a => (pk _ be b t).eval a=0] at this
      rw [hcc,← add_assoc]
      exact add_le_add this le_rfl
    choose N1 n1 n2 using step (v:=v) hT hc.ge (hK.le.trans hθ) N
    set s0:ℚ:=δs / (A 0).card + c with hs0
    have s1:0 < s0:=by positivity
    have cs:0≤cS (Fintype.card F) l m:=by unfold cS; rw [← hq]; positivity
    rw [← hq] at p1
    refine (Pr_mono fun ω h => n2 _ _ _ _ n rfl rfl h).trans ((Pr_or p1 (show _ ≤
      cS (Fintype.card F) l m * q ^ n * (E / s0) * (1 + 1 / q) * s0 from ?_)).trans ?_)
    swap
    · rw [mul_right_comm _ _ s0,mul_assoc _ _ s0,div_mul_cancel₀ _ s1.ne',mul_right_comm _ E,
        mul_right_comm _ (q ^ n) (1 + 1 / q),← add_mul,← add_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) E0
      unfold cS
      rw [← hq]
      push_cast
      have u1:(q / (q - 1)) ^ 2≤(q / (q - 1)) ^ (l + 1 + 2):=pow_le_pow_right₀ t2 (by omega)
      have u2:(q / (q - 1)) ^ (l + 2) * (1 + 1 / q)≤(q / (q - 1)) ^ (l + 1 + 2):=by
        rw [show l + 1 + 2=l + 2 + 1 by omega,pow_succ _ (l + 2)]; gcongr
      have u3:=mul_le_mul_of_nonneg_left u1 (show (0:ℚ)≤1 + (m + 1).choose 2 by positivity)
      have u4:=mul_le_mul_of_nonneg_left u2
        (show (0:ℚ)≤(l + 1) * (1 + (m + 1).choose 2) by positivity)
      linarith
    by_cases g:Go x v κ T m θ N
    swap
    · rw [Pr_false fun _ h => g h.1]; positivity
    have rest : ∀ N' k,(∀ j:Fin l,∀ ξ∈A j.succ,Sat N' ξ) →
        Pr (fun ω : ∀ j:Fin l,A j.succ × K => ∃ n',n' + k=n∧Ev x v κ T m θ N' n'
          (fun j => (ω j).1.1) fun j i => (ω j).2 ^ e i * be i) ≤
        cS (Fintype.card F) l m * q ^ n * (E / s0) * (1 / q) ^ k:=fun N' k h => by
      by_cases hk:k≤n
      swap
      · rw [Pr_false fun _ ⟨_,a,_⟩ => by omega]; positivity
      obtain ⟨n',rfl⟩:=Nat.exists_eq_add_of_le hk
      refine (Pr_mono fun _ ⟨n'',a,b⟩ => (show n''=n' by omega) ▸ b).trans
        ((ih (fun j => A j.succ) N' n' (E / s0) (fun j ξ a => ⟨(hG _ ξ a).1,h j ξ a⟩)
          (fun j j' z => hX _ _ fun y => z (Fin.succ_injective _ y)) fun δ δ' a b => ?_).trans
          (le_of_eq ?_))
      · have:=hE (Fin.cons δs δ) (Fin.cons 0 δ') (by simpa [Fin.sum_univ_succ] using a)
          (Fin.forall_fin_succ.2 ⟨.inr rfl,b⟩)
        rw [Fin.prod_univ_succ] at this
        rw [le_div_iff₀' s1]; exact this
      · rw [one_div_pow,pow_add]; field_simp
    rw [← Pr_equiv (Fin.consEquiv fun j => A j × K),Pr_eq_Ex,Ex_prod]
    refine (Ex_mono (g:=fun o:A 0 × K => cS (Fintype.card F) l m * q ^ n * (E / s0) * (1 + 1 / q) *
      (1 / q) ^ rp x v κ T m N o.1.1 fun i => o.2 ^ e i * be i) fun o => ?_).trans ?_
    · have sat : ∀ (N':Submodule F[X] (PG F R)) φ y,(∀ j:Fin l,∀ ξ∈A j.succ,Sat N' ξ) →
          ∀ j:Fin l,∀ ξ∈A j.succ,Sat (N' ⊓ Kth F o.1.1 φ y) ξ:=fun N' φ y h j ξ a =>
        (h j ξ a).inf (hX _ _ (Fin.succ_ne_zero j).symm _ o.1.2 _ a) φ y
      have sN : ∀ j:Fin l,∀ ξ∈A j.succ,Sat N ξ:=fun j ξ a => (hG _ ξ a).2
      have sF : ∀ j:Fin l,∀ ξ∈A j.succ,Sat (NF N o.1.1 fun i => o.2 ^ e i * be i) ξ:=sat _ (fun i => o.2 ^ e i * be i) 0 (sat _ 0 1 sN)
      have s1 : ∀ j:Fin l,∀ ξ∈A j.succ,Sat (N1 o.1.1 fun i => o.2 ^ e i * be i) ξ:=by
        rcases n1 o.1.1 (fun i => o.2 ^ e i * be i) with h | ⟨y,h⟩ <;> rw [h]
        exacts [sF,sat _ _ _ sN]
      have:=Pr_or (rest _ (rp x v κ T m N o.1.1 fun i => o.2 ^ e i * be i) s1)
        (rest _ ((rp x v κ T m N o.1.1 fun i => o.2 ^ e i * be i) + 1) sF)
      refine (Pr_eq_Ex _).ge.trans ((Pr_mono fun ω h => ?_).trans (this.trans (le_of_eq (by ring))))
      simpa only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ] using h.2
    rw [Ex_mul,Ex_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (add_le_add (hs (A 0) N (hG 0) g) (Ex_const_le (Ω:=A 0) c0.le))
    rw [Pr_eq_Ex,← Ex_add]
    refine Ex_mono fun ξ => ?_
    by_cases h:dl x v κ T (N ⊓ Kev F e be ξ.1) m + 2 * D≤dl x v κ T N m
    · rw [ite_eq_right (not_not.2 h),zero_add,hcc,hq]
      exact step_mean hT hc.ge he N ξ.1 (by rwa [hK])
    · rw [ite_eq_left h]
      refine le_trans ((Ex_mono fun a => ?_).trans (Ex_const_le zero_le_one)) (le_add_of_nonneg_right c0.le)
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact q1.le)
lemma sep_places {p D:ℕ} (hK:finrank F K=D) (hD:2≤D) (A:Fin p→Finset K)
    (hN : ∀ j,0 < (A j).card) (hS : ∀ ξ:Fin p→K,(∀ j,ξ j∈A j)→Sep F ξ D) :
    (∀ j,∀ ξ∈A j,D≤(minpoly F ξ).natDegree) ∧
    ∀ j j',j≠j' → ∀ ξ∈A j,∀ ξ'∈A j',minpoly F ξ≠minpoly F ξ':=by
  classical
  have:Module.Finite F K:=Module.Finite.of_finite
  choose z hz using fun j => card_pos.1 (hN j)
  have up : ∀ (z:Fin p→K) j,(∀ j,z j∈A j) → ∀ ξ∈A j,∀ i,Function.update z j ξ i∈A i :=
    fun z j h ξ a i => by
      by_cases e:i=j
      · subst e; simpa using a
      · rw [Function.update_of_ne e]; exact h i
  refine ⟨fun j ξ a => ?_,fun j j' n ξ a ξ' a' e => ?_⟩
  · refine le_trans (Nat.le_mul_of_pos_right _ (card_pos.2 ⟨j,?_⟩))
      (hS _ (up z j hz ξ a) _ (minpoly.ne_zero (.of_finite F ξ)))
    simp
  · have h:=(hS _ (up _ j (up z j' hz ξ' a') ξ a) _ (minpoly.ne_zero (.of_finite F ξ))).trans
      ((minpoly.natDegree_le ξ).trans hK.le)
    have:=(Nat.mul_le_mul_left D (one_lt_card.2 ⟨j,by simp,j',by
      simp [Function.update_of_ne n.symm,e],n⟩)).trans h
    omega
lemma sp_ev (hT:Tr x T) (hc:T.card=κ + m) {J:Type} [Fintype J] {ξ:J→K} {φ:J→R→K}
    {ρ θ n:ℕ} (h1:ρ≤n) (h2:3 * ρ + θ + 1≤n + m) (h:SpT x v κ T m ρ ξ φ) :
    Ev x v κ T m θ ⊤ n ξ φ:=by
  obtain ⟨y,a,b⟩:=h
  have:=dl_le (v:=v) (N := ⊤) hT hc.ge
  exact ⟨y,a,by omega,by omega⟩
theorem strata_roots_unpacked (hT:Tr x T) (hc:T.card=κ + m) {w p D ρ X:ℕ} {e:R→ℕ} {be:R→K}
    (he : ∀ i,e i < w) (hi:Function.Injective e) (hb : ∀ i,be i≠0) (hK:finrank F K=D)
    (hD:2≤D) (hp:0 < p) (hw:0 < w) (A:Fin p→Finset K) (hN : ∀ j,0 < (A j).card)
    (hS : ∀ ξ:Fin p→K,(∀ j,ξ j∈A j)→Sep F ξ D) (h1:ρ≤X) (h2:3 * ρ + 2 * D≤X + m + 1) :
    Pr (fun ω : ∀ j,A j × K => SpT x v κ T m ρ (fun j => (ω j).1.1) fun j i => (ω j).2 ^ e i * be i) ≤
      cS (Fintype.card F) p m * Fintype.card F ^ X *
        Ecal (fun j => (A j).card) (m - 2) (w / Fintype.card K):=by
  obtain ⟨a,b⟩:=sep_places hK hD A hN hS
  refine (Pr_mono fun ω => sp_ev hT hc (θ:=2 * D - 2) h1 (by omega)).trans
    (strata_roots_ind hT hc he (fun t => ?_) (δs:=0) hK hD (by omega) (fun A N h g => ?_) p A ⊤ X _
      (fun j ξ h => ⟨a j ξ h,fun _ _ => trivial⟩) b fun δ δ' c d => ?_)
  · have:Subsingleton {l // e l=t}:=⟨fun a b => Subtype.ext (hi (a.2.trans b.2.symm))⟩
    exact linearIndependent_subsingleton_index_iff _ |>.2 fun l => hb _
  · rw [Pr_false fun ξ z => z (thick_un hT hc.ge hi hb hD (h _ ξ.2).1 (h _ ξ.2).2 g)]; simp
  · rw [← add_div,show ((w - 1:ℕ):ℚ) + 1=w by exact_mod_cast Nat.sub_add_cancel hw]
    exact prod_Ecal _ _ hN (by simpa) ((sum_le_sum fun j _ => by have:=d j; omega).trans c)
      (by positivity)
end SampledLists
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R J K:Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]
  (x:ι→F) (v:ι→R→F) (κ:ℕ) (T:Finset ι) (m:ℕ)
def GoThick (θ:ℕ) (N:Submodule F[X] (PG F R)):Prop := ∃ N'≤N,∃ i1 i2,i1≤ i2∧i2 < m ∧
  Lv x v κ T N' i1 = ⊥ ∧ ¬ Rk2 (Lv x v κ T N' i2)∧Rk2 (Lv x v κ T N' (i2 + 1)) ∧
  m + θ + 1≤dl x v κ T N' m + i1
def EvThick (θ ν:ℕ) (N:Submodule F[X] (PG F R)) (e:ℕ) (ξ:J→K) (φ:J→R→K):Prop :=
  ∃ y,Rk2 (Lv x v κ T (KK N ξ φ y) m)∧dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + ν ∧
    dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + θ + 1≤3 * dl x v κ T (KK N ξ φ y) m + e
def EndThick (θ ν:ℕ) (N:Submodule F[X] (PG F R)) (e:ℕ) (ξ:J→K) (φ:J→R→K):Prop :=
  ∃ y,Rk2 (Lv x v κ T (KK N ξ φ y) m)∧dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + ν ∧
    dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + θ + 1≤3 * dl x v κ T (KK N ξ φ y) m + e ∧
    ∃ i < m,Lv x v κ T (KK N ξ φ y) (i + 1) ≠ ⊥ ∧ dl x v κ T (KK N ξ φ y) m + i≤m + θ
variable {x v κ T m}
section
variable (hT:Tr x T) (hc:κ + m≤T.card)
include hT hc
theorem ev_cases2 {θ ν e:ℕ} {N} {ξ:J→K} {φ:J→R→K} {y}
    (h1:Rk2 (Lv x v κ T (KK N ξ φ y) m)) (h0:dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + ν)
    (h2:dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e)
    (h3:2 * dl x v κ T N m + θ + 1≤3 * dl x v κ T (KK N ξ φ y) m + e) :
    EndThick x v κ T m θ ν N e ξ φ∨(GoThick x v κ T m θ N ∧ ∃ i,i < m∧Lv x v κ T (KK N ξ φ y) i = ⊥ ∧
      m + θ + 1≤dl x v κ T (KK N ξ φ y) m + i):=by
  obtain ⟨i1,i2,a1,a2,a3,a4,a5,a6⟩:=heights hT hc h1
  by_cases g:m + θ + 1≤dl x v κ T (KK N ξ φ y) m + i1
  · exact .inr ⟨⟨_,inf_le_left,i1,i2,a1,a2,a3,a5,a6,g⟩,i1,by lia,a3,g⟩
  · exact .inl ⟨y,h1,h0,h2,h3,i1,by lia,a4,by lia⟩
theorem step_pin [FiniteDimensional F K] {θ:ℕ} (ν:ℕ) (hθ:finrank F K≤θ) (N) (ξ0:K) (φ0:R→K) :
    ∃ N1,(N1=NF N ξ0 φ0 ∨ ∃ y,N1=N ⊓ Kth F ξ0 φ0 y) ∧ ∀ {l:ℕ} (ξ:Fin (l + 1)→K)
      (φ:Fin (l + 1)→R→K) (e:ℕ),ξ 0=ξ0→φ 0=φ0→EvThick x v κ T m θ ν N e ξ φ →
      EndThick x v κ T m θ ν N e ξ φ∨(GoThick x v κ T m θ N ∧
        ((∃ e',e' + rp x v κ T m N ξ0 φ0=e ∧
            EvThick x v κ T m θ ν N1 e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)) ∨
         (∃ e',e' + (rp x v κ T m N ξ0 φ0 + 1)=e ∧
            EvThick x v κ T m θ ν (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j)))):=by
  have mF : ∀ {π},π∈NF N ξ0 φ0↔π∈N∧aeval ξ0 π.1=0 ∧ ∑ i,φ0 i * aeval ξ0 (π.2 i)=0:=by
    simp [NF,mem_Kp,mem_Kth,Fit,and_assoc]
  have Fy : ∀ y,NF N ξ0 φ0≤N ⊓ Kth F ξ0 φ0 y:=fun y π h =>
    ⟨(mF.1 h).1,mem_Kth.2 (by rw [Fit,(mF.1 h).2.1,(mF.1 h).2.2,mul_zero])⟩
  have yp : ∀ y π,π∈N→Fit ξ0 φ0 y π→aeval ξ0 π.1=0→π∈NF N ξ0 φ0:=fun y π a b c =>
    mF.2 ⟨a,c,by rwa [Fit,c,mul_zero] at b⟩
  have m1 : ∀ y,_:=fun y => dl_mod (v:=v) hT hc (A:=N ⊓ Kth F ξ0 φ0 y) (B:=N ⊓ Kp F R ξ0)
    inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (mem_Kp.1 h.2.2)
  have m2 : ∀ y y',y≠y'→_:=fun y y' e => dl_mod (v:=v) hT hc (A:=N ⊓ Kth F ξ0 φ0 y)
    (B:=N ⊓ Kth F ξ0 φ0 y') inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (by
      have a:Fit ξ0 φ0 y π:=h.1.2
      have b:Fit ξ0 φ0 y' π:=h.2.2
      exact (mul_eq_mul_right_iff.1 (a.symm.trans b)).resolve_left e)
  have m3:=dl_mono (v:=v) hT hc (A:=NF N ξ0 φ0) (B:=N ⊓ Kp F R ξ0) inf_le_left
  have free : ∀ {l:ℕ} (ξ:Fin (l + 1)→K) (φ:Fin (l + 1)→R→K) (e χ i:ℕ) y,ξ 0=ξ0 →
      φ 0=φ0→dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + ν→dl x v κ T N m≤dl x v κ T (KK N ξ φ y) m + e →
      2 * dl x v κ T N m + θ + 1≤3 * dl x v κ T (KK N ξ φ y) m + e→i < m →
      Lv x v κ T (KK N ξ φ y) i = ⊥ → m + θ + 1≤dl x v κ T (KK N ξ φ y) m + i →
      2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m≤dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m →
      χ + dl x v κ T (N ⊓ Kth F ξ0 φ0 (y 0)) m≤dl x v κ T N m →
      ∃ e',e' + χ=e∧EvThick x v κ T m θ ν (NF N ξ0 φ0) e' (fun j => ξ (Fin.succ j)) fun j => φ (Fin.succ j):=by
    rintro l ξ φ e χ i y rfl rfl h0 h2 h3 i1 i2 i3 r1 r2
    set κ':=KK (NF N (ξ 0) (φ 0)) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) fun j => y (Fin.succ j)
    have k1:κ'≤KK N ξ φ y:=fun π h => mem_KK.2 ⟨(mF.1 (mem_KK.1 h).1).1,
      Fin.forall_fin_succ.2 ⟨(Fy _ (mem_KK.1 h).1).2,(mem_KK.1 h).2⟩⟩
    have k2:=dl_mod (v:=v) hT hc (A:=KK N ξ φ y) (E:=κ') (C:=N ⊓ Kth F (ξ 0) (φ 0) (y 0))
      (fun π h => ⟨(mem_KK.1 h).1,(mem_KK.1 h).2 0⟩) (Fy (y 0))
      fun π h => mem_KK.2 ⟨h.2,fun j => (mem_KK.1 h.1).2 _⟩
    have k3:=dl_mono (v:=v) hT hc (A:=κ') (B:=NF N (ξ 0) (φ 0)) inf_le_left
    have k4:=dl_Kp (v:=v) hT hc (N ⊓ Kth F (ξ 0) (φ 0) (y 0)) (ξ 0)
    have k5:=dl_mono (v:=v) hT hc (A:=N ⊓ Kth F (ξ 0) (φ 0) (y 0) ⊓ Kp F R (ξ 0))
      fun π h => yp _ π h.1.1 h.1.2 (mem_Kp.1 h.2)
    refine ⟨e - χ,by lia,fun j => y (Fin.succ j),by_contra fun n => ?_,?_,?_,?_⟩
    · have:=dl_rank1 hT (le_bot_iff.1 (i2 ▸ Lv_mono le_rfl k1:Lv x v κ T κ' i ≤ ⊥)) hc n
      lia
    · show _≤dl x v κ T κ' m + _
      lia
    · show _≤dl x v κ T κ' m + _
      lia
    · show _≤3 * dl x v κ T κ' m + _
      lia
  by_cases rich : ∃ y,dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m < 2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 y) m
  · obtain ⟨y1,hy⟩:=rich
    refine ⟨_,.inr ⟨y1,rfl⟩,?_⟩
    rintro l ξ φ e e1 e2 ⟨y,h1,h0,h2,h3⟩
    refine (ev_cases2 hT hc h1 h0 h2 h3).imp_right fun ⟨g,i,i1,i2,i3⟩ => ⟨g,?_⟩
    have a:=m1 y1
    by_cases c:y 0=y1
    · have k:KK (N ⊓ Kth F ξ0 φ0 y1) (fun j => ξ (Fin.succ j)) (fun j => φ (Fin.succ j)) (fun j => y (Fin.succ j)) =
          KK N ξ φ y:=by
        ext π
        simp only [mem_KK,Submodule.mem_inf,mem_Kth,Fin.forall_fin_succ,e1,e2,c,and_assoc]
      have k3:=dl_mono (v:=v) hT hc (k.ge.trans inf_le_left)
      refine .inl ⟨e - rp x v κ T m N ξ0 φ0,?_,fun j => y (Fin.succ j),?_⟩
      · unfold rp; lia
      · rw [k]; unfold rp; exact ⟨h1,by lia,by lia,by lia⟩
    · have b:=m2 _ _ c
      exact .inr (free ξ φ e _ i y e1 e2 h0 h2 h3 i1 i2 i3 (by lia) (by unfold rp; lia))
  · push Not at rich
    refine ⟨_,.inl rfl,?_⟩
    rintro l ξ φ e e1 e2 ⟨y,h1,h0,h2,h3⟩
    refine (ev_cases2 hT hc h1 h0 h2 h3).imp_right fun ⟨g,i,i1,i2,i3⟩ => ⟨g,?_⟩
    have a:=m1 (y 0)
    exact .inl (free ξ φ e _ i y e1 e2 h0 h2 h3 i1 i2 i3 (rich _) (by unfold rp; lia))
end
variable [Fintype F] [Fintype K]
theorem thick_unpacked (hT:Tr x T) (hc:κ + m≤T.card) {e:R→ℕ} {be:R→K} (he:Function.Injective e)
    (hb : ∀ i,be i≠0) {D:ℕ} (hD:2≤D) {ξ:K} (hξ:D≤(minpoly F ξ).natDegree) {N}
    (hS:Sat N ξ) (g:GoThick x v κ T m (2 * D - 2) N) :
    dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * D≤dl x v κ T N m:=by
  classical
  have:Module.Finite F K:=Module.Finite.of_finite
  obtain ⟨N',h0,i1,i2,a1,a2,a3,a4,a5,a6⟩:=g
  have s1:=dl_sub (v:=v) hT hc (Nat.sub_le m D) h0
  have s2:dl x v κ T N' (m - D) + 2 * D≤dl x v κ T N' m:=by
    by_cases c:i2 + D≤m
    · have:=dl_twos hT (l:=m - D) (a5.mono (Lv_mono (by omega) le_rfl)) D (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · have:=dl_rank1 hT a3 (j:=m - D) (by omega) fun r => a4 (r.mono (Lv_mono (by omega) le_rfl))
      omega
  have irr:=minpoly.irreducible (A:=F) (x:=ξ) (.of_finite F _)
  have s3:dl x v κ T (N ⊓ Kev F e be ξ) m≤dl x v κ T N (m - D):=by
    have:=Lv_fin (v:=v) (N:=N) (κ:=κ) hT (j:=m - D) (by omega)
    refine le_trans (Submodule.finrank_mono fun π h => ?_) (Submodule.finrank_map_le
      ((LinearMap.lsmul F[X] (PG F R) (minpoly F ξ)).restrictScalars F) _)
    obtain ⟨⟨v1,v2,v3⟩,n1,n2⟩:=h
    obtain ⟨k1,k2⟩:=mem_Kev.1 n2
    obtain ⟨p,hp⟩:=minpoly.dvd F ξ k1
    choose g hg using fun i => minpoly.dvd F ξ (p:=π.2 i) (by
      have:=k2 (e i)
      simp only [he.eq_iff,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at this
      exact (mul_eq_zero.1 this).resolve_left (hb i))
    have E:minpoly F ξ • (p,g)=π:=Prod.ext hp.symm (funext fun i => (hg i).symm)
    refine ⟨(p,g),⟨⟨fun n hn => coeff_div irr.ne_zero hξ (hp ▸ v1) n (by omega),
      fun i n hn => coeff_div irr.ne_zero hξ (hg i ▸ v2 i) n (by omega),fun s hs i => ?_⟩,
      hS _ (E ▸ n1)⟩,E⟩
    have u:(minpoly F ξ).eval (x s)≠0:=fun z => by
      have:(minpoly F ξ).natDegree=1:=natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr z)
      omega
    have:=v3 s hs i
    rw [hp,hg,eval_mul,eval_mul,mul_assoc] at this
    exact mul_left_cancel₀ u this
  omega
theorem thick_packed {e:R→ℕ} {be:R→K}
    (hb : ∀ t,LinearIndependent F fun l:{l // e l=t} => be l.1) (hT:Tr x T) (hc:κ + m≤T.card)
    {D θ:ℕ} (hK:finrank F K=D) (hD:2≤D) (hθ:2 * D * D≤θ + 2 * D)
    {N:Submodule F[X] (PG F R)} (h:GoThick x v κ T m θ N) :
    ∃ f:K[X],f≠0∧f.natDegree≤m ∧ ∀ ξ,Gen F ξ D→f.eval ξ≠0 →
      dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * D≤dl x v κ T N m:=by
  classical
  have:FiniteDimensional F K:=Module.Finite.of_finite
  obtain ⟨N',hN,i1,i2,a1,a2,a3,a4,a5,a6⟩:=h
  suffices ∃ (B:Finset (PG F R)) (P:Finset (ℕ × PG F R)),(∀ b∈B,b∈Vs x v κ T m) ∧
      Ind (hat e be) B∧2 * D≤P.card ∧
      ∀ p∈P,p.1 < D∧p.1≤m∧p.2∈B∧p.2∈Lv x v κ T N (m - p.1) by
    obtain ⟨B,P,b1,b2,b3,b4⟩:=this
    obtain ⟨f,c1,c2,c3⟩:=thick_of hT hc hD b1 b2 P b4
    exact ⟨f,c1,c2,fun ξ h1 h2 => le_trans (by lia) (c3 ξ h1 h2)⟩
  by_cases hh:i2 + D≤m
  · obtain ⟨a,ha,b,hb',z⟩:=a5
    have ab:a≠b:=by rintro rfl; exact z (by funext i; simp [cross])
    obtain ⟨r,hr⟩:=Function.ne_iff.1 fun q => z (pack_inj hb ((cross_hat e be a b).symm.trans q))
    refine ⟨{a,b},range D ×ˢ {a,b},?_,fun c hc => ?_,by simp [card_pair ab,mul_comm],fun p hp => ?_⟩
    · simpa using ⟨Vs_mono a2 ha.1,Vs_mono a2 hb'.1⟩
    · rw [sum_pair ab] at hc
      have e1:c a * (hat e be a).1 + c b * (hat e be b).1=0:=congrArg Prod.fst hc
      have e2:c a * (hat e be a).2 r + c b * (hat e be b).2 r=0:=congrFun (congrArg Prod.snd hc) r
      simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
      constructor <;> refine (mul_eq_zero.1 ?_).resolve_right hr <;> simp only [cross]
      · linear_combination (hat e be b).1 * e2 - (hat e be b).2 r * e1
      · linear_combination (hat e be a).2 r * e1 - (hat e be a).1 * e2
    · obtain ⟨p1,p2⟩:=mem_product.1 hp
      have:=mem_range.1 p1
      refine ⟨this,by lia,p2,Lv_mono (i:=i2 + 1) (by lia) hN ?_⟩
      rcases mem_insert.1 p2 with q | q
      · rwa [q]
      · rwa [mem_singleton.1 q]
  have key : ∀ n,m - D + n≤m → ∃ (B:Finset (PG F R)) (P:Finset (ℕ × PG F R)),
      (∀ b∈B,b∈Lv x v κ T N' (m - D + n))∧Ind (hat e be) B ∧
      (dl x v κ T N' (m - D + n)≤dl x v κ T N' (m - D) + D * P.card ∧
        (B = ∅ ∨ dl x v κ T N' (m - D + n) + D≤dl x v κ T N' (m - D) + D * P.card + 1)) ∧
      ∀ p∈P,m - (m - D + n)≤p.1∧p.1 < D∧p.1≤m∧p.2∈B∧p.2∈Lv x v κ T N (m - p.1):=by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅,∅,by simp,fun _ _ => by simp,by simp,by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨B,P,b1,b2,b3,b4⟩:=ih (by lia)
      have:=Lv_fin (v:=v) (N:=N') (κ:=κ) hT (j:=m - D + n + 1) (by lia)
      obtain ⟨B',c1,c2,c3,c4⟩:=Ind_ext (hat e be) (U:=fs (Lv x v κ T N' (m - D + n + 1)))
        (fun b h => mem_fs.2 (Lv_mono (by lia) le_rfl (b1 b h))) b2
      have l:=level_le hb hT (by lia) fun a h => c4 a (mem_fs.2 h)
      refine ⟨B',P∪{m - (m - D + n + 1)} ×ˢ B',fun b h => mem_fs.1 (c2 h),c3,?_,fun p hp => ?_⟩
      · rw [card_union_of_disjoint (disjoint_left.2 fun p h h' => by
          have:=(b4 p h).1
          have:=mem_singleton.1 (mem_product.1 h').1
          lia),card_product,card_singleton,one_mul,mul_add]
        rw [hK] at l
        refine ⟨l.trans (by lia),B'.eq_empty_or_nonempty.imp_right fun ⟨b0,h0⟩ => ?_⟩
        have l2:=level_le_trace hb hT (by lia) (fun a h => c4 a (mem_fs.2 h)) h0 fun z => by
          have z:=Vs_det hT (by lia) (mem_fs.1 (c2 h0)).1 z
          have:=c3 (fun b => if b=b0 then 1 else 0) (by simp [h0,z]) b0 h0
          simp at this
        rw [hK] at l2
        exact l2.trans (by lia)
      · rcases mem_union.1 hp with h | h
        · obtain ⟨q1,q2,q3,q4,q5⟩:=b4 p h
          exact ⟨by lia,q2,q3,c1 q4,q5⟩
        · obtain ⟨q1,q2⟩:=mem_product.1 h
          have:=mem_singleton.1 q1
          exact ⟨by lia,by lia,by lia,q2,Lv_mono (by lia) hN (mem_fs.1 (c2 q2))⟩
  obtain ⟨B,P,b1,b2,b3,b4⟩:=key (m - (m - D)) (by lia)
  rw [show m - D + (m - (m - D))=m by lia] at b1 b3
  refine ⟨B,P,fun b h => (b1 b h).1,b2,?_,fun p h => (b4 p h).2⟩
  have:=dl_rank1 hT a3 (j:=m - D) (by lia) fun q => a4 (q.mono (Lv_mono (by lia) le_rfl))
  have k:θ + 1 + D≤D * P.card:=by
    rcases b3.2 with rfl | q
    · obtain rfl:P = ∅ := eq_empty_of_forall_notMem fun p h => by simpa using (b4 p h).2.2.2.1
      have:=b3.1
      simp only [card_empty] at this; lia
    · lia
  by_contra! lt
  have:=Nat.mul_le_mul_left D (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ,mul_comm D (2 * D)] at this
  lia
end SampledLists
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
variable {B K W ι:Type} [Field B] [Field K] [Algebra B K] [Fintype W] [Fintype ι]
  (d:ℕ) (x:ι→B) (U:ι→W→B)
noncomputable def Part (T:Finset ι) (N:Submodule B[X] (Vec B W)):Submodule B (Vec B W) :=
  VS d x U T ⊓ N.restrictScalars B
noncomputable def ht (j:ℕ) (𝒦:Submodule B (Vec B W)):ℕ:=j - sInf (nrm d '' {φ | φ∈𝒦∧φ≠0})
def Thick (κ:ℕ) (T:Finset ι) (N:Submodule B[X] (Vec B W)):Prop :=
  ∃ N',Part d x U T N'≤Part d x U T N∧ht d ((Finset.card T) - d) (Part d x U T N') + κ < finrank B (Part d x U T N')
noncomputable def Ups (a:W→ℕ) (lam:W→K) (ξ α:K):Vec B W →ₗ[B] K × K where
  toFun φ:=(aeval ξ φ.1,∑ i,α ^ a i * lam i * aeval ξ (φ.2 i))
  map_add' p q:=by simp [mul_add,sum_add_distrib]
  map_smul' c p:=by simp [smul_sum]
noncomputable def nuo (a:W→ℕ) (lam:W→K) (ξ α:K) (𝒲:Submodule B (Vec B W)):ℕ :=
  finrank B (𝒲.map (Ups a lam ξ α) ⊓ LinearMap.ker (LinearMap.fst B K K):Submodule B (K × K))
def cut (a:W→ℕ) (lam:W→K) (E:Finset (K × K)) (L:K × K→Submodule K (K × K)) :
    Submodule B[X] (Vec B W) where
  carrier:={φ | ∀ p∈E,Ups a lam p.1 p.2 φ∈L p}
  zero_mem':=fun p _ => by simp
  add_mem':=fun h h' p hp => by rw [map_add]; exact add_mem (h p hp) (h' p hp)
  smul_mem':=fun f φ h p hp => by
    convert (L p).smul_mem (aeval p.1 f) (h p hp) using 1
    simp [Ups,mul_sum,mul_left_comm]
def CutAt (E:Finset K) (N:Submodule B[X] (Vec B W)):Prop := ∀ φ,(∏ ζ∈E,minpoly B ζ) • φ∈N
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg)
variable {B:Type} [Field B] [Fintype B]
lemma Exs_mul {Ω:Type} [Fintype Ω] (c:ℝ) (f:Ω→ℝ):Ex (fun o => c * f o)=c * Ex f:=by
  unfold Ex; rw [← mul_sum,mul_div_assoc]
section
variable {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
lemma stable_smul {I:Submodule B R} (hI : ∀ a∈I,(X:B[X]) • a∈I) (f:B[X]) {u:R} (hu:u∈I) :
    f • u∈I:=by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul]; exact I.add_mem hp hq
  | monomial n a =>
    rw [← smul_X_eq_monomial,smul_assoc]
    refine I.smul_mem _ ?_
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ',mul_smul]; exact hI _ ih
lemma ord_le_finrank {I:Submodule B R} (hI : ∀ a∈I,(X:B[X]) • a∈I) {u:R} (hu:u∈I) :
    ord B u≤finrank B I:=by
  have:Module.Finite B R:=Module.Finite.of_finite
  have e:=degreeLTEquiv B (finrank B I + 1)
  have:FiniteDimensional B (degreeLT B (finrank B I + 1)):=e.symm.finiteDimensional
  let g:degreeLT B (finrank B I + 1) →ₗ[B] I:=LinearMap.codRestrict I
    ((LinearMap.toSpanSingleton B[X] R u).restrictScalars B ∘ₗ Submodule.subtype _)
    fun f => stable_smul hI f.1 hu
  obtain ⟨f,f1,f2⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
    (g.ker_ne_bot_of_finrank_lt (by rw [e.finrank_eq]; simp))
  have f0:f.1≠0:=fun z => f2 (Subtype.ext z)
  have:=ord_le f0 (congrArg Subtype.val (LinearMap.mem_ker.1 f1):f.1 • u=0)
  have:=(natDegree_lt_iff_degree_lt f0).2 (mem_degreeLT.1 f.2)
  lia
end
variable {W ι:Type} [Fintype W] [Fintype ι] {d:ℕ} {x:ι→B} {U:ι→W→B} {T:Finset ι} {j:ℕ}
  {N:Submodule B[X] (Vec B W)}
variable (d x U T N) in
noncomputable def LvN (l:ℕ):Submodule B (Vec B W):=SampledLists.Lv x U d T N l
lemma LvN_mono {l l':ℕ} (h:l≤l'):LvN d x U T N l≤LvN d x U T N l':=SampledLists.Lv_mono h le_rfl
lemma Lv_le {l:ℕ}:LvN d x U T N l≤Lev d x U T l:=fun _ h => by rw [Lev_eq]; exact h.1
lemma Part_eq (hc:(Finset.card T)=d + j):Part d x U T N=LvN d x U T N j:=by
  rw [Part,VS_eq hc,Lev_eq]; rfl
lemma X_Lv {l:ℕ} {a:Vec B W} (h:a∈LvN d x U T N l):(X:B[X]) • a∈LvN d x U T N (l + 1):=by
  have:=SampledLists.sh_memN h (Nat.le_succ l)
  rw [show l.succ - l=1 by lia] at this
  exact (show SampledLists.sh 1 a=(X:B[X]) • a by ext <;> simp [SampledLists.sh]) ▸ this
lemma mem_Lev_of_nrm {l l':ℕ} {φ:Vec B W} (h:φ∈Lev d x U T l) (hn:nrm d φ < l') :
    φ∈Lev d x U T l':=by
  obtain ⟨h1,h2⟩:=PinProtocolCounts.nrm_le.1 (le_refl (PinProtocolCounts.nrm d φ))
  rw [← nrm_eq] at h1 h2
  exact ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (by omega)),fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr (by have:=h2 i; omega)),
    h.2.2⟩
lemma nrm_lt (hT:Tr x T) (hc:d≤(Finset.card T)) {l:ℕ} {φ:Vec B W} (h:φ∈Lev d x U T l) (h0:φ≠0) :
    nrm d φ < l:=by
  rcases l with _ | l
  · exact absurd (Lev_det hT (j:=0) hc h (by simpa using h.1)) h0
  · exact Nat.lt_succ_of_le (SampledLists.Vs_nrm (Lev_eq (d:=d) (x:=x) (U:=U) T _ ▸ h))
lemma le_ht {𝒦:Submodule B (Vec B W)} (hK:𝒦≤Lev d x U T j) (h0:𝒦 ≠ ⊥) {η:ℕ} (h1:1≤η)
    (h:η≤ht d j 𝒦):η≤j ∧ ∃ φ∈𝒦,φ≠0∧φ∈Lev d x U T (j + 1 - η):=by
  obtain ⟨a,ha⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨φ,⟨p1,p2⟩,p3⟩:=Nat.sInf_mem (s:=nrm d '' {φ | φ∈𝒦∧φ≠0}) ⟨_,a,ha,rfl⟩
  unfold ht at h
  exact ⟨by omega,φ,p1,p2,mem_Lev_of_nrm (hK p1) (by omega)⟩
section
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  (ψ:W→M) (v:M)
lemma rank_defect (𝒲:Submodule B (Vec B W)) [FiniteDimensional B 𝒲] :
    finrank B (𝒲.map ((defect ψ v).restrictScalars B)) + finrank B (kerOn ψ v 𝒲)=finrank B 𝒲 :=
  SampledLists.rank_null ((defect ψ v).restrictScalars B) 𝒲
lemma end_cases (hT:Tr x T) (hc:(Finset.card T)=d + j) {l0 ν:ℕ} (hl:l0≤j) {a:Vec B W}
    (ha:a∈LvN d x U T N l0)
    (k:finrank B (LvN d x U T N j)≤finrank B (kerOn ψ v (LvN d x U T N j)) + ν) :
    (j - l0≤ν∧finrank B (LvN d x U T N l0) ≤
      finrank B (kerOn ψ v (LvN d x U T N l0)) + (ν - (j - l0))) ∨
    ∃ m∈range (ν + 1),∃ 𝒦≤LvN d x U T N j,kerOn ψ v (LvN d x U T N j)≤𝒦 ∧
      finrank B (LvN d x U T N j)≤finrank B 𝒦 + (ν - m) ∧
      ∀ b∈𝒦,ord B (a.1 • defect ψ v b - b.1 • defect ψ v a)≤m:=by
  have:Module.Finite B M:=Module.Finite.of_finite
  have fin : ∀ l≤j,FiniteDimensional B (LvN d x U T N l):=fun l h => SampledLists.Lv_fin hT (by lia)
  have:=fin j le_rfl
  have:=fin l0 hl
  set f:Vec B W →ₗ[B] M:=(defect ψ v).restrictScalars B
  set I:ℕ→Submodule B M:=fun l => (LvN d x U T N l).map f with hI
  have mono : ∀ {l l'},l≤l'→I l≤I l':=fun h => Submodule.map_mono (LvN_mono h)
  have r1:finrank B (I j) + _=_:=rank_defect ψ v (LvN d x U T N j)
  by_cases hs : ∃ l,l0≤l∧l < j ∧ ∀ u∈I l,(X:B[X]) • u∈I l
  · obtain ⟨l,l1,l2,l3⟩:=hs
    have r2:=Submodule.finrank_mono (mono l2.le)
    have kk:kerOn ψ v (LvN d x U T N j)≤LvN d x U T N j ⊓ (I l).comap f:=fun b hb =>
      ⟨hb.1,by
        show defect ψ v b∈I l
        rw [(mem_kerOn.1 hb).2]; exact zero_mem _⟩
    refine .inr ⟨finrank B (I l),mem_range.2 (by omega),_,inf_le_left,kk,?_,fun b hb => ?_⟩
    · have r3:=rank_defect ψ v (LvN d x U T N j ⊓ (I l).comap f)
      have r4:finrank B (I l)≤finrank B ((LvN d x U T N j ⊓ (I l).comap f).map f) :=
        Submodule.finrank_mono (by
          rintro _ ⟨b,hb,rfl⟩
          exact ⟨b,⟨LvN_mono l2.le hb,b,hb,rfl⟩,rfl⟩)
      have:FiniteDimensional B (kerOn ψ v (LvN d x U T N j ⊓ (I l).comap f)) :=
        Submodule.finiteDimensional_of_le inf_le_left
      have r5:finrank B (kerOn ψ v (LvN d x U T N j)) ≤
          finrank B (kerOn ψ v (LvN d x U T N j ⊓ (I l).comap f)) :=
        Submodule.finrank_mono fun b hb => ⟨kk hb,hb.2⟩
      change finrank B (Submodule.map f _) + _=_ at r3
      omega
    · exact ord_le_finrank l3 (sub_mem (stable_smul l3 _ hb.2)
        (stable_smul l3 _ ⟨a,LvN_mono l1 ha,rfl⟩))
  · have r2:finrank B (I l0) + _=_:=rank_defect ψ v (LvN d x U T N l0)
    have grow : ∀ t,l0 + t≤j→finrank B (I l0) + t≤finrank B (I (l0 + t)):=by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have:=ih (by lia)
        have:finrank B (I (l0 + t)) < finrank B (I (l0 + t + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (mono (Nat.le_succ _)) fun e =>
            hs ⟨l0 + t,by lia,by lia,by
              rintro _ ⟨b,hb,rfl⟩
              rw [e]
              exact ⟨_,X_Lv hb,(defect ψ v).map_smul _ _⟩⟩)
        rw [← add_assoc l0]; lia
    have:=grow (j - l0) (by lia)
    rw [show l0 + (j - l0)=j by lia] at this
    exact .inl ⟨by omega,by omega⟩
end
variable {Ω:Type} [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
  [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
lemma Col.pr_le {db:ℕ} {col:ℝ} (h:Col B ψ db (1 / Fintype.card B) col) (m:ℕ) (b:W→B[X]) (hb:b≠0)
    (hd : ∀ i,(b i).natDegree≤db) :
    Pr (fun o => ord B (∑ i,b i • ψ o i)≤m)≤Fintype.card B ^ m * col:=by
  have q:=Q_gt (B:=B)
  refine (Pr_le_Ex (f:=fun o => Fintype.card B ^ m * (1 / Fintype.card B) ^ ord B (∑ i,b i • ψ o i))
    (fun _ => by positivity) fun o e => ?_).trans ?_
  · rw [one_div_pow,mul_one_div,one_le_div (by positivity)]
    exact pow_le_pow_right₀ q.le e
  · rw [Exs_mul]
    exact mul_le_mul_of_nonneg_left (h.2 b hb hd) (by positivity)
theorem end_lev (hg : ∀ o,Gap B (R o) 2) (hT:Tr x T) (hc:(Finset.card T)=d + j) (N:Submodule B[X] (Vec B W))
    (ν:ℕ) {l0:ℕ} (hl:l0≤j) {col:ℝ} (h:Col B ψ (j - 2) (1 / Fintype.card B) col) :
    Pr (fun o => ∃ v:R o,
      finrank B (LvN d x U T N j)≤finrank B (kerOn (ψ o) v (LvN d x U T N j)) + ν ∧
      Rank2 (kerOn (ψ o) v (LvN d x U T N j))∧kerOn (ψ o) v (LvN d x U T N l0) ≠ ⊥) ≤
    (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 *
      Fintype.card B ^ max ν (2 * ν - (j - l0)) * col:=by
  have q:=Q_gt (B:=B)
  have q':(0:ℝ) < Fintype.card B - 1:=by linarith
  have c0:=h.1
  by_cases h0:LvN d x U T N l0 = ⊥
  · rw [Pr_false fun o ⟨v,_,_,e⟩ => e (by rw [kerOn,h0,bot_inf_eq])]; positivity
  obtain ⟨a,ha,a0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h0
  set Q:ℝ:=(Fintype.card B:ℝ) with hQ
  set X:=(Q / (Q - 1)) ^ 2 * Q ^ max ν (2 * ν - (j - l0)) * col with hX
  have t1:1≤Q / (Q - 1):=by rw [one_le_div q']; linarith
  have A:Pr (fun o => j - l0≤ν ∧ ∃ v:R o,Rank2 (kerOn (ψ o) v (LvN d x U T N j)) ∧
      finrank B (LvN d x U T N j)≤finrank B (kerOn (ψ o) v (LvN d x U T N j)) + ν ∧
      kerOn (ψ o) v (LvN d x U T N l0) ≠ ⊥ ∧ finrank B (LvN d x U T N l0) ≤
        finrank B (kerOn (ψ o) v (LvN d x U T N l0)) + (ν - (j - l0)))≤X:=by
    by_cases e:j - l0≤ν
    · refine (Pr_mono fun _ h => h.2).trans ((two_lists hg hT hc Lv_le (LvN_mono hl) ν _ c0
        (h.pr_zero (by positivity))).trans ?_)
      have:Q ^ (ν - (j - l0) + ν)≤Q ^ max ν (2 * ν - (j - l0)):=pow_le_pow_right₀ q.le (by lia)
      calc _=(Q / (Q - 1)) ^ 2 * Q ^ (ν - (j - l0) + ν) * col:=by rw [← hQ]; field_simp; ring
        _≤_:=by rw [hX]; gcongr
    · rw [Pr_false fun _ h => e h.1]; positivity
  have C:Pr (fun o => ∃ m∈range (ν + 1),∃ v:R o,∃ 𝒦≤LvN d x U T N j,Rank2 𝒦 ∧
      finrank B (LvN d x U T N j)≤finrank B 𝒦 + (ν - m) ∧
      ∀ b∈𝒦,ord B (a.1 • defect (ψ o) v b - b.1 • defect (ψ o) v a)≤m)≤(ν + 1) * X:=by
    refine union_le' (range (ν + 1)) _ (by positivity) (by simp) (fun m hm => ?_) fun _ h => h
    have hm:=mem_range.1 hm
    refine (one_list hg hT hc Lv_le (LvN_mono hl ha) a0 (ν - m) m (by positivity) (h.pr_le m)).trans ?_
    have:Q ^ (ν - m + m)≤Q ^ max ν (2 * ν - (j - l0)):=pow_le_pow_right₀ q.le (by lia)
    calc _=(Q / (Q - 1)) ^ 1 * Q ^ (ν - m + m) * col:=by rw [← hQ]; field_simp; ring
      _≤_:=by rw [hX]; gcongr; norm_num
  refine (Pr_mono ?_).trans ((PolyMultLevels.Pr_or_le _ _).trans ((add_le_add A C).trans (le_of_eq (by rw [hX]; ring))))
  rintro o ⟨v,k1,k2,k3⟩
  rcases end_cases (ψ o) v hT hc hl ha k1 with ⟨e1,e2⟩ | ⟨m,hm,𝒦,e1,e2,e3,e4⟩
  · exact .inl ⟨e1,v,k2,k1,k3,e2⟩
  · obtain ⟨p,hp,p',hp',e⟩:=k2
    exact .inr ⟨m,hm,v,𝒦,e1,⟨p,e2 hp,p',e2 hp',e⟩,e3,e4⟩
theorem end_lemma (hg : ∀ o,Gap B (R o) 2) (hT:Tr x T) (hc:(Finset.card T)=d + j) (N:Submodule B[X] (Vec B W))
    (ν:ℕ) {η:ℕ} (hη:1≤η) {col:ℝ} (h:Col B ψ (j - 2) (1 / Fintype.card B) col) :
    Pr (fun o => ∃ v:R o,
      finrank B (Part d x U T N)≤finrank B (kerOn (ψ o) v (Part d x U T N)) + ν ∧
      Rank2 (kerOn (ψ o) v (Part d x U T N))∧η≤ht d j (kerOn (ψ o) v (Part d x U T N))) ≤
    (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 *
      Fintype.card B ^ max ν (2 * ν + 1 - η) * col:=by
  have c0:=h.1
  rw [Part_eq hc]
  by_cases e:η≤j
  · have:=end_lev (U:=U) hg hT hc N ν (l0:=j + 1 - η) (by omega) h
    rw [show 2 * ν - (j - (j + 1 - η))=2 * ν + 1 - η by omega] at this
    refine (Pr_mono ?_).trans this
    rintro o ⟨v,k1,k2,k3⟩
    obtain ⟨-,φ,p1,p2,p3⟩:=le_ht (inf_le_left.trans Lv_le) k2.ne_bot hη k3
    rw [Lev_eq] at p3
    exact ⟨v,k1,k2,(Submodule.ne_bot_iff _).2 ⟨φ,⟨⟨p3,p1.1.2⟩,p1.2⟩,p2⟩⟩
  · rw [Pr_false fun o ⟨v,_,k2,k3⟩ => e (le_ht (inf_le_left.trans Lv_le) k2.ne_bot hη k3).1]
    positivity
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg IsGenerator)
section
variable {Ω α β:Type} [Fintype Ω] [Fintype α] [Fintype β]
lemma Exs_mono {f g:Ω→ℝ} (h : ∀ o,f o≤g o):Ex f≤Ex g:=by
  unfold Ex; gcongr with o; exact h o
lemma Exs_const_le {c:ℝ} (hc:0≤c):Ex (fun _:Ω => c)≤c:=by
  unfold Ex
  exact div_le_of_le_mul₀ (by positivity) hc (by simp [mul_comm])
lemma Exs_add (f g:Ω→ℝ):Ex (fun o => f o + g o)=Ex f + Ex g:=by
  unfold Ex; rw [sum_add_distrib,add_div]
lemma Prs_eq (p:Ω→Prop):Pr p=Ex fun o => if p o then 1 else 0:=PolyMultLevels.Pr_eq_sum p
lemma Exs_prod (f:α × β→ℝ):Ex f=Ex fun a => Ex fun b => f (a,b):=by
  unfold Ex
  rw [Fintype.sum_prod_type,← sum_div,Fintype.card_prod,div_div,Nat.cast_mul,mul_comm]
lemma Exs_equiv (e:α ≃ β) (f:β→ℝ):Ex (fun a => f (e a))=Ex f:=by
  unfold Ex; rw [Fintype.card_congr e,e.sum_comp]
lemma Exs_cons {l:ℕ} {O:Fin (l + 1)→Type} [∀ t,Fintype (O t)] (f:(∀ t,O t)→ℝ) :
    Ex f=Ex fun a:O 0 => Ex fun b : ∀ t:Fin l,O t.succ => f (Fin.cons a b):=by
  rw [← Exs_equiv (Fin.consEquiv O),Exs_prod]; rfl
lemma Exs_step (bad:α→Prop) (f:α × β→ℝ) {c:ℝ} (hc:0≤c) (h1 : ∀ o,f o≤1)
    (h : ∀ a,¬ bad a→Ex (fun b => f (a,b))≤c):Ex f≤Pr bad + c:=by
  rw [Exs_prod]
  refine le_trans ?_ (add_le_add le_rfl (Exs_const_le (Ω:=α) hc))
  rw [Prs_eq,← Exs_add]
  refine Exs_mono fun a => ?_
  split_ifs with e
  · exact ((Exs_mono fun b => h1 _).trans (Exs_const_le zero_le_one)).trans (by linarith)
  · simpa using h a e
end
lemma amgm_s {l:ℕ} (z:Fin l→ℝ) (hz : ∀ i,0≤z i) {c:ℝ} (h : ∑ i,z i≤c) : ∏ i,z i≤(c / l) ^ l:=by
  have key:=HPQ2Amgm.amgmExp z hz
  rw [Fintype.card_fin] at key
  refine key.trans ?_
  rcases Nat.eq_zero_or_pos l with rfl | hp
  · simp
  have hq:(0:ℝ) < l:=by exact_mod_cast hp
  apply pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => hz i) hq.le)
  exact div_le_div_of_nonneg_right h hq.le
lemma prod_Ecl {l:ℕ} (a r:Fin l→ℕ) (ha : ∀ t,0 < a t) {db:ℕ} (hr : ∑ t,r t≤db) {c:ℝ}
    (hc:0≤c) : ∏ t,((r t:ℝ) / a t + c)≤Ecl a db c:=by
  rw [prod_congr rfl (g:=fun t => (r t + c * a t) / a t) fun t _ => by
    have:=ha t; field_simp,prod_div_distrib]
  refine div_le_div_of_nonneg_right (amgm_s _ (fun _ => by positivity) ?_) (by positivity)
  rw [sum_add_distrib,← mul_sum]
  gcongr; exact_mod_cast hr
variable {B K W:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
lemma gen_deg {ξ:K} (h:IsGenerator B ξ):(minpoly B ξ).natDegree=finrank B K :=
  have:Module.Finite B K:=Module.Finite.of_finite
  (Field.primitive_element_iff_minpoly_natDegree_eq B ξ).1 h
lemma minp_ne (ξ:K):minpoly B ξ≠0 :=
  have:Module.Finite B K:=Module.Finite.of_finite
  minpoly.ne_zero_of_finite B ξ
lemma minp_root {ξ ζ:K} (h:aeval ζ (minpoly B ξ)=0):minpoly B ξ=minpoly B ζ :=
  have:Module.Finite B K:=Module.Finite.of_finite
  minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (.of_finite B _)) h (minpoly.monic (.of_finite B _))
lemma co_smul {l:ℕ} (ξ:Fin l→K) (f:B[X]) (u:AEval B (Fin l→K) ξ) (t:Fin l) :
    (AEval.of B (Fin l→K) ξ).symm (f • u) t=aeval (ξ t) f * (AEval.of B (Fin l→K) ξ).symm u t:=by
  rw [AEval.of_symm_smul,← aeval_pi_apply₂]; rfl
lemma co_zero {l:ℕ} {ξ:Fin l→K} {u:AEval B (Fin l→K) ξ} :
    u=0 ↔ ∀ t,(AEval.of B (Fin l→K) ξ).symm u t=0:=by
  rw [← (AEval.of B (Fin l→K) ξ).symm.map_eq_zero_iff,funext_iff]; rfl
lemma gap_pi {l c:ℕ} {ξ:Fin l→K} (h : ∀ t,c≤(minpoly B (ξ t)).natDegree) :
    Gap B (AEval B (Fin l→K) ξ) c :=
  gap_iff.2 fun G hG hd u hu => co_zero.2 fun t => by
    have:=co_zero.1 hu t
    rw [co_smul] at this
    exact (mul_eq_zero.1 this).resolve_left fun z =>
      absurd ((h t).trans (natDegree_le_of_dvd (minpoly.dvd B _ z) hG)) (by lia)
lemma Prs_sub (A:Finset K) (p:K→Prop):Pr (fun ξ:A => p ξ.1)=(#{a∈A | p a}:ℝ) / (Finset.card A):=by
  rw [Pr_cast,SampledLists.Pr_sub]; push_cast; congr
lemma Prs_root (A:Finset K) {f:K[X]} (f0:f≠0) {a:ℕ} (ha:f.natDegree≤a) :
    Pr (fun ξ:A => f.eval ξ.1=0)≤a / (Finset.card A):=by
  rw [Prs_sub A fun ξ => f.eval ξ=0]
  gcongr
  exact le_trans (by convert SampledLists.roots_le A f0) ha
def Hist (P:K[X]):(l:ℕ)→(Fin l→Finset K)→(Fin l→ℝ)→B[X]→Prop
  | 0,_,_,_ => True
  | l + 1,A,z,g => Pr (fun ξ:A 0 => P.eval ξ.1=0∨aeval ξ.1 g=0)≤z 0 ∧
      ∀ ξ∈A 0,Hist P l (fun t => A t.succ) (fun t => z t.succ) (g * minpoly B ξ)
theorem mom_ind {c:ℕ} (u:K→K→K) (P:K[X]) {δ ω:ℝ} (h0:0≤ω) (h1:ω≤1) (hδ:0≤δ)
    (hu : ∀ ξ,P.eval ξ≠0→Pr (fun α => u ξ α=0)≤δ) :
    ∀ (l:ℕ) (A:Fin l→Finset K) (z:Fin l→ℝ) (g:B[X]),
      (∀ t,∀ ξ∈A t,c≤(minpoly B ξ).natDegree)→(∀ t,0≤z t)→Hist P l A z g →
      ∀ m:(∀ t,A t × K)→ℕ,(∀ o,∃ G:B[X],G≠0∧G.natDegree≤m o ∧
        ∀ t,aeval (o t).1.1 (G * g) * u (o t).1.1 (o t).2=0) →
      Ex (fun o => ω ^ m o) ≤ ∏ t,(z t + (δ + ω ^ c)):=by
  intro l
  induction l with
  | zero =>
    intro A z g _ _ _ m _
    rw [Fin.prod_univ_zero]
    exact (Exs_mono fun o => pow_le_one₀ h0 h1).trans (Exs_const_le zero_le_one)
  | succ l ih =>
    intro A z g hA hz hH m hm
    have E0:0 ≤ ∏ t:Fin l,(z t.succ + (δ + ω ^ c)):=prod_nonneg fun t _ => by have:=hz t.succ; positivity
    rw [Exs_cons,Fin.prod_univ_succ,mul_comm]
    refine (Exs_mono (g:=fun o:A 0 × K => (∏ t:Fin l,(z t.succ + (δ + ω ^ c))) *
      if aeval o.1.1 g * u o.1.1 o.2=0 then 1 else ω ^ c) fun o => ?_).trans ?_
    · have ih':=ih (fun t => A t.succ) (fun t => z t.succ) (g * minpoly B o.1.1) (fun t => hA t.succ)
        (fun t => hz t.succ) (hH.2 _ o.1.2)
      split_ifs with e
      · rw [mul_one]
        refine ih' (fun o' => m (Fin.cons o o')) fun o' => ?_
        obtain ⟨G,g1,g2,g3⟩:=hm (Fin.cons o o')
        refine ⟨G,g1,g2,fun t => ?_⟩
        have:=g3 t.succ
        simp only [Fin.cons_succ,map_mul] at this ⊢
        linear_combination aeval (o' t).1.1 (minpoly B o.1.1) * this
      · have key : ∀ o' : ∀ t:Fin l,A t.succ × K,∃ G:B[X],G≠0∧G.natDegree + c≤m (Fin.cons o o') ∧
            ∀ t,aeval (o' t).1.1 (G * (g * minpoly B o.1.1)) * u (o' t).1.1 (o' t).2=0:=fun o' => by
          obtain ⟨G,g1,g2,g3⟩:=hm (Fin.cons o o')
          have:=g3 0
          simp only [Fin.cons_zero,map_mul,mul_assoc] at this
          obtain ⟨G',rfl⟩:=minpoly.dvd B _ ((mul_eq_zero.1 this).resolve_right e)
          have G0:=right_ne_zero_of_mul g1
          rw [natDegree_mul (minp_ne _) G0] at g2
          have:=hA 0 _ o.1.2
          refine ⟨G',G0,by lia,fun t => ?_⟩
          have:=g3 t.succ
          simp only [Fin.cons_succ,map_mul] at this ⊢
          linear_combination this
        have:=ih' (fun o' => m (Fin.cons o o') - c) fun o' => by
          obtain ⟨G,g1,g2,g3⟩:=key o'
          exact ⟨G,g1,by lia,g3⟩
        rw [mul_comm]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
        rw [← Exs_mul]
        congr 1; funext o'
        obtain ⟨G,-,g2,-⟩:=key o'
        rw [← pow_add]; congr 1; lia
    · rw [Exs_mul]
      refine mul_le_mul_of_nonneg_left ((Exs_step (fun ξ:A 0 => P.eval ξ.1=0∨aeval ξ.1 g=0) _
        (by positivity) (fun o => ?_) fun ξ hξ => ?_).trans (add_le_add hH.1 le_rfl)) E0
      · split_ifs
        exacts [le_rfl,pow_le_one₀ h0 h1]
      · rw [not_or] at hξ
        refine le_trans ?_ (add_le_add (hu ξ hξ.1) (Exs_const_le (Ω:=K) (by positivity)))
        rw [Prs_eq,← Exs_add]
        refine Exs_mono fun a => ?_
        have:0≤ω ^ c:=by positivity
        by_cases e:u ξ a=0 <;> simp [e,hξ.2,this]
lemma hist_cl (P:K[X]) : ∀ (l:ℕ) (A:Fin l→Finset K) (g:B[X]),
    (∀ t t',t≠t' → ∀ ξ∈A t,∀ ξ'∈A t',minpoly B ξ≠minpoly B ξ') →
    (∀ t,∀ ξ∈A t,aeval ξ g≠0)→Hist P l A (fun t => (#{a∈A t | P.eval a=0}:ℕ) / #(A t)) g
  | 0,_,_,_,_ => trivial
  | l + 1,A,g,h1,h2 => ⟨(Pr_mono fun ξ h => h.resolve_right (h2 0 _ ξ.2)).trans
      (le_of_eq (by convert Prs_sub (A 0) fun a => P.eval a=0)),
    fun ξ hξ => hist_cl P l _ _ (fun t t' e => h1 _ _ fun z => e (Fin.succ_injective _ z)) fun t ζ hζ => by
      rw [map_mul]
      exact mul_ne_zero (h2 _ _ hζ) fun z => h1 0 t.succ (Fin.succ_ne_zero t).symm _ hξ _ hζ (minp_root z)⟩
lemma hist_one {P:K[X]} (hP:P≠0) {db c:ℕ} (hd:P.natDegree≤db) (hK:finrank B K=c) {a:ℕ} :
    ∀ (l:ℕ) (A:Fin l→Finset K) (g:B[X]) (h:ℕ),(∀ t,#(A t)=a)→g≠0→g.natDegree≤c * h →
    Hist P l A (fun t => ((db + c * (h + t):ℕ):ℝ) / a) g
  | 0,_,_,_,_,_,_ => trivial
  | l + 1,A,g,h,h1,h2,h3 => by
    have:Module.Finite B K:=Module.Finite.of_finite
    refine ⟨(Pr_mono fun ξ e => ?_).trans ((Prs_root (A 0) (f:=P * g.map (algebraMap B K))
      (mul_ne_zero hP (by simpa)) (natDegree_mul_le.trans (add_le_add hd (natDegree_map_le.trans h3)))).trans
        (le_of_eq (by simp [h1]))),fun ξ hξ => ?_⟩
    · simpa [eval_map_algebraMap] using e
    · convert hist_one hP hd hK l (fun t => A t.succ) (g * minpoly B ξ) (h + 1) (fun t => h1 _)
        (mul_ne_zero h2 (minp_ne _)) (natDegree_mul_le.trans (by
          have:=minpoly.natDegree_le (A:=B) ξ
          rw [mul_add]; lia)) using 4
      simp only [Fin.val_succ]; ring
noncomputable def rawPsi (B:Type) [Field B] [Algebra B K] (e:W→ℕ) (be:W→K) {l:ℕ}
    (A:Fin l→Finset K) (o : ∀ t,A t × K) (i:W):AEval B (Fin l→K) fun t => (o t).1.1 :=
  AEval.of B (Fin l→K) _ fun t => be i * (o t).2 ^ e i
variable {w:ℕ} {e:W→ℕ} {be:W→K}
lemma co_sum {l:ℕ} (A:Fin l→Finset K) (o : ∀ t,A t × K) (b:W→B[X]) (t:Fin l) :
    (AEval.of B (Fin l→K) _).symm (∑ i,b i • rawPsi B e be A o i) t =
      ∑ i,(o t).2 ^ e i * be i * aeval (o t).1.1 (b i):=by
  rw [map_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [co_smul,rawPsi,LinearEquiv.symm_apply_apply]; ring
theorem col_raw (he : ∀ i,e i < w) (hb : ∀ t,LinearIndependent B fun i:{i // e i=t} => be i.1)
    {c l db:ℕ} {A:Fin l→Finset K} (hA : ∀ t,∀ ξ∈A t,c≤(minpoly B ξ).natDegree) {ω E:ℝ}
    (h0:0≤ω) (h1:ω≤1) (hE:0≤E)
    (h : ∀ P:K[X],P≠0→P.natDegree≤db → ∃ z:Fin l→ℝ,(∀ t,0≤z t)∧Hist P l A z (1:B[X]) ∧
      ∏ t,(z t + ((w - 1:ℕ) / Fintype.card K + ω ^ c))≤E):Col B (rawPsi B e be A) db ω E:=by
  refine ⟨hE,fun b b0 hd => ?_⟩
  obtain ⟨t,ht⟩:=SampledLists.pk_ne' he hb b0
  obtain ⟨z,z0,z1,z2⟩:=h _ ht (SampledLists.pk_deg _ _ hd t)
  refine (mom_ind (fun ξ α => ∑ i,α ^ e i * be i * aeval ξ (b i)) _ h0 h1 (by positivity) (fun ξ hξ => ?_)
    l A z 1 hA z0 z1 _ fun o => ?_).trans z2
  · have:=SampledLists.Pr_pow (c:=fun t => (SampledLists.pk (fun i => ((⟨e i,he i⟩:Fin w),i)) be b t).eval ξ)
      fun z => hξ (congrFun z t)
    simp only [← SampledLists.pk_eval] at this
    rw [Pr_cast]; exact ((Rat.cast_le (K:=ℝ)).2 this).trans (le_of_eq (by push_cast; rfl))
  · obtain ⟨G,g1,g2,g3,-⟩:=ord_spec (B:=B) (∑ i,b i • rawPsi B e be A o i)
    refine ⟨G,g1.ne_zero,g3.le,fun t => ?_⟩
    have:=co_zero.1 g2 t
    rwa [co_smul,co_sum,← mul_one G] at this
theorem col_cl (he : ∀ i,e i < w) (hb : ∀ t,LinearIndependent B fun i:{i // e i=t} => be i.1)
    {c l db:ℕ} {A:Fin l→Finset K} (hA : ∀ t,∀ ξ∈A t,c≤(minpoly B ξ).natDegree)
    (hX : ∀ t t',t≠t' → ∀ ξ∈A t,∀ ξ'∈A t',minpoly B ξ≠minpoly B ξ') {ω E:ℝ}
    (h0:0≤ω) (h1:ω≤1) (h : ∀ r:Fin l→ℕ,∑ t,r t≤db →
      ∏ t,((r t:ℝ) / #(A t) + ((w - 1:ℕ) / Fintype.card K + ω ^ c))≤E) :
    Col B (rawPsi B e be A) db ω E :=
  col_raw he hb hA h0 h1 (le_trans (prod_nonneg fun _ _ => by positivity) (h 0 (by simp))) fun P P0 hP =>
    ⟨_,fun _ => by positivity,hist_cl P l A 1 hX (by simp),h _ (le_trans (by
      convert SampledLists.roots_sum A (fun t t' z => disjoint_left.2 fun ξ a b => hX t t' z ξ a ξ b rfl) P0) hP)⟩
theorem col_one (he : ∀ i,e i < w) (hb : ∀ t,LinearIndependent B fun i:{i // e i=t} => be i.1)
    {c l db a:ℕ} (hK:finrank B K=c) {A:Fin l→Finset K}
    (hA : ∀ t,∀ ξ∈A t,c≤(minpoly B ξ).natDegree) (ha : ∀ t,#(A t)=a) {ω:ℝ}
    (h0:0≤ω) (h1:ω≤1) :
    Col B (rawPsi B e be A) db ω (Eone l c a db ((w - 1:ℕ) / Fintype.card K + ω ^ c)) :=
  col_raw he hb hA h0 h1 (prod_nonneg fun _ _ => by positivity) fun P P0 hP =>
    ⟨_,fun _ => by positivity,hist_one P0 hP hK l A 1 0 ha one_ne_zero (by simp),le_of_eq (by
      rw [Eone,prod_range]; simp)⟩
variable {ℓ w':ℕ} (𝒮:Short B K W ℓ w')
lemma Short.deg (l) (ξ) (h:ξ∈𝒮.A l):finrank B K≤(minpoly B ξ).natDegree:=(gen_deg (𝒮.gen l ξ h)).ge
theorem Short.gap (o:𝒮.Coins):Gap B (𝒮.Mod o) (finrank B K):=gap_pi fun l => 𝒮.deg l _ (o l).1.2
theorem Short.col_classes (h:𝒮.Classes) (db:ℕ) {ω:ℝ} (h0:0≤ω) (h1:ω≤1) :
    Col B 𝒮.psi db ω (Ecl (fun l => #(𝒮.A l)) db ((w' - 1:ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  col_cl 𝒮.lt 𝒮.ind 𝒮.deg h h0 h1 fun r hr => prod_Ecl _ r (fun l => card_pos.2 (𝒮.ne l)) hr (by positivity)
theorem Short.col_one {a:ℕ} (h : ∀ l,#(𝒮.A l)=a) (db:ℕ) {ω:ℝ} (h0:0≤ω) (h1:ω≤1) :
    Col B 𝒮.psi db ω (Eone ℓ (finrank B K) a db ((w' - 1:ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  ProjQuotientTest.col_one 𝒮.lt 𝒮.ind rfl 𝒮.deg h h0 h1
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg IsGenerator)
open SampledLists (dl KK Kev Kth Kp NF rp GoThick EvThick EndThick Sat)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d:ℕ} {x:ι→B} {U:ι→W→B} {T:Finset ι} {j w:ℕ} {e:W→ℕ} {be:W→K}
lemma ker_raw {l:ℕ} (A:Fin l→Finset K) (o : ∀ t,A t × K) (v) (N:Submodule B[X] (Vec B W)) (m:ℕ) :
    kerOn (rawPsi B e be A o) v (LvN d x U T N m)=LvN d x U T (KK N (fun t => (o t).1.1)
      (fun t i => (o t).2 ^ e i * be i) ((AEval.of B (Fin l→K) _).symm v)) m:=by
  ext φ
  have:defect (rawPsi B e be A o) v φ=0 ↔ ∀ t,PinProtocolCounts.Fit (o t).1.1 (fun i => (o t).2 ^ e i * be i)
      ((AEval.of B (Fin l→K) _).symm v t) φ:=by
    rw [co_zero,defect_apply]
    refine forall_congr' fun t => ?_
    rw [map_sub,Pi.sub_apply,co_sum,co_smul,sub_eq_zero,PinProtocolCounts.Fit,mul_comm (aeval _ φ.1)]
  rw [mem_kerOn,this]
  exact ⟨fun h => ⟨h.1.1,SampledLists.mem_KK.2 ⟨h.1.2,h.2⟩⟩,
    fun h => ⟨⟨h.1,(SampledLists.mem_KK.1 h.2).1⟩,(SampledLists.mem_KK.1 h.2).2⟩⟩
lemma LvN_rank (N:Submodule B[X] (Vec B W)) (l:ℕ):finrank B (LvN d x U T N l)=dl x U d T N l:=rfl
lemma end_raw (hT:Tr x T) (hc:(Finset.card T)=d + j) {l:ℕ} {A:Fin l→Finset K}
    (hA : ∀ t,∀ ξ∈A t,2≤(minpoly B ξ).natDegree) (θ ν n:ℕ) (N:Submodule B[X] (Vec B W)) {E:ℝ}
    (h:Col B (rawPsi B e be A) (j - 2) (1 / Fintype.card B) E) :
    Pr (fun o : ∀ t,A t × K => EndThick x U d T j θ ν N n (fun t => (o t).1.1) fun t i => (o t).2 ^ e i * be i) ≤
      (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 * Fintype.card B ^ n * E:=by
  have q:=Q_gt (B:=B)
  have E0:=h.1
  have hD:dl x U d T N j≤j:=SampledLists.dl_le hT hc.ge
  obtain ⟨ν',hν⟩ : ∃ ν',ν'=min ν (min n ((n + dl x U d T N j - (θ + 1)) / 3)):=⟨_,rfl⟩
  refine (Pr_mono ?_).trans ((end_lev (U:=U) (fun o => gap_pi fun t => hA t _ (o t).1.2) hT hc N ν'
    (l0:=min j (j + 1 + ν' + θ - dl x U d T N j)) (min_le_left _ _) h).trans ?_)
  · rintro o ⟨y,h1,h0,h2,h3,i,i1,i2,i3⟩
    refine ⟨AEval.of B _ _ y,?_⟩
    simp only [ker_raw,LinearEquiv.symm_apply_apply]
    refine ⟨?_,(rank2_iff hT hc.ge Lv_le).2 h1,fun z => i2 (le_bot_iff.1 (z ▸ LvN_mono (by lia)))⟩
    rw [ker_raw,LinearEquiv.symm_apply_apply,LvN_rank,LvN_rank]
    lia
  · have:(ν':ℝ)≤ν:=by exact_mod_cast (by lia:ν'≤ν)
    have:=pow_le_pow_right₀ q.le
      (show max ν' (2 * ν' - (j - min j (j + 1 + ν' + θ - dl x U d T N j)))≤n by lia)
    gcongr
variable (d x U T j e be) in
def Ch (θ:ℕ):(l:ℕ)→(Fin l→Finset K)→Submodule B[X] (Vec B W)→ℝ→Prop
  | 0,_,_,E => 1≤E
  | l + 1,A,N,E => Col B (rawPsi B e be A) (j - 2) (1 / Fintype.card B) E ∧
      ∃ s E':ℝ,0≤E'∧s * E'≤E∧(GoThick x U d T j θ N→Ex (fun o:A 0 × K =>
        (1 / Fintype.card B:ℝ) ^ rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i)≤s) ∧
      ∀ ξ∈A 0,∀ N',(∀ ζ:K,minpoly B ξ≠minpoly B ζ→Sat N ζ→Sat N' ζ) →
        Ch θ l (fun t => A t.succ) N' E'
theorem chain (hT:Tr x T) (hc:(Finset.card T)=d + j) {θ:ℕ} (hθ:finrank B K≤θ) (ν:ℕ) :
    ∀ (l:ℕ) (A:Fin l→Finset K) (N:Submodule B[X] (Vec B W)) (n:ℕ) (E:ℝ),
      (∀ t,∀ ξ∈A t,2≤(minpoly B ξ).natDegree)→Ch d x U T j e be θ l A N E →
      Pr (fun o : ∀ t,A t × K => EvThick x U d T j θ ν N n (fun t => (o t).1.1) fun t i => (o t).2 ^ e i * be i) ≤
        (l + 1) * (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ (l + 2) * Fintype.card B ^ n * E:=by
  have:Module.Finite B K:=Module.Finite.of_finite
  have q1:=Q_gt (B:=B)
  obtain ⟨q,hq⟩ : ∃ q:ℝ,q=Fintype.card B:=⟨_,rfl⟩
  rw [← hq] at q1 ⊢
  have q2:0 < q - 1:=by linarith
  have t1:1 + 1 / q≤q / (q - 1):=by
    rw [le_div_iff₀ q2]; field_simp; nlinarith
  have t2:1≤q / (q - 1):=le_trans (le_add_of_nonneg_right (by positivity)) t1
  have n0:(0:ℝ)≤ν:=by positivity
  intro l
  induction l with
  | zero =>
    intro A N n E _ hE
    exact (PolyMultLevels.Pr_le_one _).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp; linarith) (one_le_pow₀ t2)) (one_le_pow₀ q1.le)) hE)
  | succ l ih =>
    rintro A N n E hA ⟨hcol,s,E',E0,hs,hgo,hch⟩
    have E1:=hcol.1
    have p1:=end_raw (U:=U) hT hc hA θ ν n N hcol
    rw [← hq] at p1 hgo
    choose N1 n1 n2 using SampledLists.step_pin (v:=U) hT hc.ge ν hθ N
    obtain ⟨cS,hcS⟩ : ∃ cS:ℝ,cS=(l + 1) * (ν + 2) * (q / (q - 1)) ^ (l + 2):=⟨_,rfl⟩
    rw [← hcS] at ih
    have cs:0≤cS:=by rw [hcS]; positivity
    refine (Pr_mono fun o h => n2 _ _ _ _ n rfl rfl h).trans ((PolyMultLevels.Pr_or_le _ _).trans ((add_le_add p1
      (show _≤cS * (1 + 1 / q) * q ^ n * E from ?_)).trans ?_))
    swap
    · rw [← add_mul,← add_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) E1
      push_cast
      have u1:(q / (q - 1)) ^ 2≤(q / (q - 1)) ^ (l + 1 + 2):=pow_le_pow_right₀ t2 (by lia)
      have u2:(q / (q - 1)) ^ (l + 2) * (1 + 1 / q)≤(q / (q - 1)) ^ (l + 1 + 2):=by
        rw [show l + 1 + 2=l + 2 + 1 by lia,pow_succ _ (l + 2)]; gcongr
      have u3:=mul_le_mul_of_nonneg_left u1 (show (0:ℝ)≤ν + 2 by positivity)
      have u4:=mul_le_mul_of_nonneg_left u2 (show (0:ℝ)≤(l + 1) * (ν + 2) by positivity)
      rw [hcS]
      linarith
    by_cases g:GoThick x U d T j θ N
    swap
    · rw [Pr_false fun _ h => g h.1]; positivity
    have rest : ∀ N' k,Ch d x U T j e be θ l (fun t => A t.succ) N' E' →
        Pr (fun o : ∀ t:Fin l,A t.succ × K => ∃ n',n' + k=n∧EvThick x U d T j θ ν N' n'
          (fun t => (o t).1.1) fun t i => (o t).2 ^ e i * be i)≤cS * q ^ n * E' * (1 / q) ^ k:=fun N' k h => by
      by_cases hk:k≤n
      swap
      · rw [Pr_false fun _ ⟨_,a,_⟩ => by lia]; positivity
      obtain ⟨n',rfl⟩:=Nat.exists_eq_add_of_le hk
      refine (Pr_mono fun _ ⟨n'',a,b⟩ => (show n''=n' by lia) ▸ b).trans
        ((ih (fun t => A t.succ) N' n' E' (fun t => hA t.succ) h).trans (le_of_eq ?_))
      rw [one_div_pow,pow_add]; field_simp
    rw [Prs_eq,Exs_cons]
    refine (Exs_mono (g:=fun o:A 0 × K => cS * (1 + 1 / q) * q ^ n * E' *
      (1 / q) ^ rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) fun o => ?_).trans ?_
    · have sF : ∀ ζ:K,minpoly B o.1.1≠minpoly B ζ→Sat N ζ →
          Sat (NF N o.1.1 fun i => o.2 ^ e i * be i) ζ:=fun ζ a b => (b.inf a 0 1).inf a _ 0
      have s1 : ∀ ζ:K,minpoly B o.1.1≠minpoly B ζ→Sat N ζ →
          Sat (N1 o.1.1 fun i => o.2 ^ e i * be i) ζ:=by
        rcases n1 o.1.1 (fun i => o.2 ^ e i * be i) with h | ⟨y,h⟩ <;> rw [h]
        exacts [sF,fun ζ a b => b.inf a _ _]
      have:=add_le_add (rest _ (rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) (hch _ o.1.2 _ s1))
        (rest _ ((rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) + 1) (hch _ o.1.2 _ sF))
      refine (Prs_eq _).ge.trans ((Pr_mono fun o' h => ?_).trans ((PolyMultLevels.Pr_or_le _ _).trans
        (this.trans (le_of_eq (by ring)))))
      simpa only [Fin.cons_zero,Fin.cons_succ] using h.2
    · rw [Exs_mul,mul_assoc _ E']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left (hgo g) E0).trans (by rwa [mul_comm])
lemma c0_eq (hw:0 < w):((w - 1:ℕ):ℝ) / Fintype.card K + (1 / Fintype.card B) ^ finrank B K =
    w / Fintype.card K:=by
  have:Module.Finite B K:=Module.Finite.of_finite
  rw [one_div_pow,← Nat.cast_pow,← Module.card_eq_pow_finrank,← add_div,Nat.cast_pred hw]; simp
lemma mean_thick (hT:Tr x T) (hc:(Finset.card T)=d + j) (hw:0 < w) (he : ∀ i,e i < w) {N:Submodule B[X] (Vec B W)}
    {ξ:K} (h:dl x U d T (N ⊓ Kev B e be ξ) j + 2 * finrank B K≤dl x U d T N j) :
    Ex (fun a:K => (1 / Fintype.card B:ℝ) ^ rp x U d T j N ξ fun i => a ^ e i * be i)≤w / Fintype.card K:=by
  have h1:=SampledLists.step_mean hT hc.ge he N ξ h
  have h2:=Ex_cast fun a:K => (1 / Fintype.card B:ℚ) ^ rp x U d T j N ξ fun i => a ^ e i * be i
  push_cast at h2
  rw [h2]
  refine ((Rat.cast_le (K:=ℝ)).2 h1).trans ?_
  push_cast
  rw [← add_div,Nat.cast_pred hw]; simp
variable (d x U T j e be) in
def Good (θ δs:ℕ):Prop := ∀ N,GoThick x U d T j θ N → ∃ f:K[X],f≠0∧f.natDegree≤δs ∧
  ∀ ξ,finrank B K≤(minpoly B ξ).natDegree→f.eval ξ≠0→Sat N ξ →
    dl x U d T (N ⊓ Kev B e be ξ) j + 2 * finrank B K≤dl x U d T N j
lemma dp_gen {ξ:K} {c:ℕ} (h:c≤(minpoly B ξ).natDegree):PinProtocolCounts.Gen B ξ c:=fun G hG hd =>
  Ne.isUnit fun z => absurd (h.trans (natDegree_le_of_dvd (minpoly.dvd B _ z) hG)) (by lia)
lemma kappa_pk {c:ℕ} (h:2≤c):2 * c * c≤2 * c ^ 2 - 2 * c + 2 * c∧c≤2 * c ^ 2 - 2 * c:=by
  have:2 * c≤c ^ 2:=by nlinarith
  have:2 * c * c=2 * c ^ 2:=by ring
  lia
variable (hT:Tr x T) (hc:(Finset.card T)=d + j) (h2:2≤finrank B K)
  (hb : ∀ t,LinearIndependent B fun i:{i // e i=t} => be i.1)
include hT hc h2 hb
lemma good_un (hi:Function.Injective e) (δs:ℕ):Good d x U T j e be (2 * finrank B K - 2) δs:=by
  intro N g
  have hb' : ∀ i,be i≠0:=fun i => LinearIndependent.ne_zero (⟨i,rfl⟩:{i' // e i'=e i}) (hb (e i))
  exact ⟨1,one_ne_zero,by simp,fun ξ h _ s => SampledLists.thick_unpacked hT hc.ge hi hb' h2 h s g⟩
lemma good_pk:Good d x U T j e be (2 * finrank B K ^ 2 - 2 * finrank B K) j:=fun N g => by
  obtain ⟨f,f1,f2,f3⟩:=SampledLists.thick_packed hb hT hc.ge rfl h2 (kappa_pk h2).1 g
  exact ⟨f,f1,f2,fun ξ h z _ => f3 ξ (dp_gen h) z⟩
variable (hw:0 < w) (he : ∀ i,e i < w) {θ δs:ℕ} (hg:Good d x U T j e be θ δs)
include hw he hg
lemma step_le {A:Finset K} {N:Submodule B[X] (Vec B W)} {g:B[X]} (g0:g≠0) {a:ℕ} (ha:g.natDegree≤a)
    (hA : ∀ ξ∈A,finrank B K≤(minpoly B ξ).natDegree∧(aeval ξ g≠0→Sat N ξ)) (go:GoThick x U d T j θ N) :
    Ex (fun o:A × K => (1 / Fintype.card B:ℝ) ^ rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) ≤
      (δs + a:ℕ) / (Finset.card A) + w / Fintype.card K:=by
  have q:=Q_gt (B:=B)
  obtain ⟨f,f1,f2,f3⟩:=hg N go
  refine le_trans ?_ (add_le_add (Prs_root A (f:=f * g.map (algebraMap B K)) (mul_ne_zero f1 (by simpa))
    (natDegree_mul_le.trans (add_le_add f2 (natDegree_map_le.trans ha)))) le_rfl)
  refine Exs_step _ _ (by positivity) (fun o => ?_) fun ξ h => ?_
  · exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact q.le)
  rw [eval_mul,eval_map_algebraMap,mul_eq_zero,not_or] at h
  have:=mean_thick hT hc hw he (f3 _ (hA _ ξ.2).1 h.1 ((hA _ ξ.2).2 h.2))
  dsimp only
  exact this
lemma ch_cl : ∀ (l:ℕ) (A:Fin l→Finset K) (N:Submodule B[X] (Vec B W)) (E:ℝ),
    (∀ t,∀ ξ∈A t,finrank B K≤(minpoly B ξ).natDegree∧Sat N ξ) →
    (∀ t t',t≠t' → ∀ ξ∈A t,∀ ξ'∈A t',minpoly B ξ≠minpoly B ξ') →
    (∀ r r':Fin l→ℕ,∑ t,r' t≤j - 2→(∀ t,r t=r' t∨r t=δs) →
      ∏ t,((r t:ℝ) / #(A t) + w / Fintype.card K)≤E)→Ch d x U T j e be θ l A N E:=by
  have q:=Q_gt (B:=B)
  have kp:(0:ℝ) < Fintype.card K:=by exact_mod_cast Fintype.card_pos
  intro l
  induction l with
  | zero => exact fun A N E _ _ hE => by simpa [Ch] using hE 0 0 (by simp) (by simp)
  | succ l ih =>
    intro A N E hA hX hE
    have hcol:Col B (rawPsi B e be A) (j - 2) (1 / Fintype.card B) E :=
      col_cl he hb (fun t ξ h => (hA t ξ h).1) hX (by positivity)
        (by rw [div_le_one (by positivity)]; exact q.le) fun r hr => by
          rw [c0_eq hw]; exact hE r r hr fun _ => .inl rfl
    have s1:(0:ℝ) < δs / #(A 0) + w / Fintype.card K:=by positivity
    refine ⟨hcol,_,E / (δs / #(A 0) + w / Fintype.card K),div_nonneg hcol.1 s1.le,
      (mul_div_cancel₀ _ s1.ne').le,fun go => step_le hT hc h2 hb hw he hg (a:=0) one_ne_zero (by simp)
        (fun ξ h => ⟨(hA 0 ξ h).1,fun _ => (hA 0 ξ h).2⟩) go,fun ξ hξ N' hN =>
      ih _ _ _ (fun t ζ h => ⟨(hA _ ζ h).1,hN ζ (hX 0 _ (Fin.succ_ne_zero t).symm _ hξ _ h) (hA _ ζ h).2⟩)
        (fun t t' z => hX _ _ fun y => z (Fin.succ_injective _ y)) fun r r' a b => ?_⟩
    have:=hE (Fin.cons δs r) (Fin.cons 0 r') (by simpa [Fin.sum_univ_succ] using a)
      (Fin.forall_fin_succ.2 ⟨.inr rfl,b⟩)
    rw [Fin.prod_univ_succ] at this
    rw [le_div_iff₀' s1]; exact this
lemma ch_one (hj:j - 2≤δs) {a:ℕ} : ∀ (l:ℕ) (A:Fin l→Finset K) (N:Submodule B[X] (Vec B W))
    (g:B[X]) (h:ℕ),(∀ t,#(A t)=a)→(∀ t,∀ ξ∈A t,finrank B K≤(minpoly B ξ).natDegree) →
    g≠0→g.natDegree≤finrank B K * h→(∀ ζ:K,aeval ζ g≠0→Sat N ζ) →
    Ch d x U T j e be θ l A N
      (∏ t∈range l,(((δs + finrank B K * (h + t):ℕ):ℝ) / a + w / Fintype.card K)):=by
  have:Module.Finite B K:=Module.Finite.of_finite
  have q:=Q_gt (B:=B)
  intro l
  induction l with
  | zero => exact fun A N g h _ _ _ _ _ => by simp [Ch]
  | succ l ih =>
    intro A N g h ha hA g0 g1 hS
    have hcol:=col_one (db:=j - 2) he hb rfl hA ha (ω:=1 / Fintype.card B) (by positivity)
      (by rw [div_le_one (by positivity)]; exact q.le)
    rw [c0_eq hw] at hcol
    refine ⟨⟨prod_nonneg fun _ _ => by positivity,fun b b0 hd => (hcol.2 b b0 hd).trans ?_⟩,_,_,
      prod_nonneg fun _ _ => by positivity,?_,fun go => step_le hT hc h2 hb hw he hg g0 g1
        (fun ξ k => ⟨hA 0 ξ k,hS ξ⟩) go,fun ξ hξ N' hN =>
      ih _ N' (g * minpoly B ξ) (h + 1) (fun t => ha _) (fun t => hA _) (mul_ne_zero g0 (minp_ne _))
        (natDegree_mul_le.trans (by
          have:=minpoly.natDegree_le (A:=B) ξ
          rw [mul_add]; lia)) fun ζ z => ?_⟩
    · unfold Eone
      gcongr with t
      lia
    · rw [prod_range_succ',mul_comm,ha]
      simp only [add_assoc,add_comm 1,add_zero,le_refl]
    · rw [map_mul,mul_ne_zero_iff] at z
      exact hN ζ (fun y => z.2 (y ▸ minpoly.aeval B ζ)) (hS ζ z.1)
omit hT hc hb hw he hg in
theorem sp_of_ch (hθ:finrank B K≤θ) {l:ℕ} {A:Fin l→Finset K}
    (hA : ∀ t,∀ ξ∈A t,finrank B K≤(minpoly B ξ).natDegree) {E:ℝ} (E0:0≤E)
    (h : ∀ T,Tr x T→(Finset.card T)=d + j→Ch d x U T j e be θ l A ⊤ E) (ν:ℕ) :
    Sp d x U (rawPsi B e be A) j ν (spFine (Fintype.card B) l θ j ν E):=by
  have q:=Q_gt (B:=B)
  have q2:(0:ℝ) < Fintype.card B - 1:=by linarith
  refine ⟨by unfold spFine; positivity,fun T hT hc => (Pr_mono ?_).trans
    (chain hT hc hθ ν l A ⊤ _ E (fun t ξ k => h2.trans (hA t ξ k)) (h T hT hc))⟩
  rintro o ⟨v,k1,k2⟩
  have e1:VS d x U T=LvN d x U T ⊤ j:=by
    rw [← Part_eq (N := ⊤) hc,Part,Submodule.restrictScalars_top,inf_top_eq]
  have r:=VS_rank (U:=U) hT (show d≤(Finset.card T) by lia)
  rw [e1] at r
  rw [e1,ker_raw] at k1 k2
  rw [LvN_rank] at r
  rw [LvN_rank,LvN_rank] at k1
  exact ⟨_,(rank2_iff hT hc.ge Lv_le).1 k2,k1,by lia,by lia⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex rep)
noncomputable instance {B:Type} [Field B] [Fintype B] (e:ℕ):Fintype (degreeLT B e) :=
  Fintype.ofEquiv _ (degreeLTEquiv B e).toEquiv.symm
section
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  (d:ℕ) (x:ι→B) (U:ι→W→B)
def Agrees1 (ξ:K) (ψ:W→K) (v γ₀:K) (g₁:B[X]) (p:ι):Prop :=
  g₁.eval (x p)=(rep B ξ (γ₀ * ((∑ i,U p i • ψ i - v) / (algebraMap B K (x p) - ξ)))).coeff (finrank B K - 1)
noncomputable def Lam (z:W→B[X]) (z₀:B[X]):Submodule B[X] (Vec B W):=LinearMap.ker (defect z z₀)
variable (B) in
noncomputable def Lam1 (ξ:K) (ψ:W→K) (v γ₀:K) (g₁:B[X]):Submodule B[X] (Vec B W) :=
  Lam (fun i => rep B ξ (γ₀ * ψ i)) (g₁ * minpoly B ξ + rep B ξ (γ₀ * v))
def JJ (ξ:K) (ψ:W→K) (v:K) (Pl:Submodule B[X] (Vec B W)) (T:Finset ι) (γ₀:K):Prop :=
  ∃ g₁∈degreeLT B d,Pl≤Lam1 B ξ ψ v γ₀ g₁ ∧ ∀ p∈T,Agrees1 x U ξ ψ v γ₀ g₁ p
def Below (j:ℕ) (a:Vec B W):Prop:=(X ^ d * a.1:B[X]).degree < (j:WithBot ℕ) ∧ ∀ i,(a.2 i).degree < j
def IsPlane (lam:ℕ) (Pl:Submodule B[X] (Vec B W)):Prop :=
  ∃ (a a':Vec B W) (N N':ℕ),Pl=Submodule.span B[X] {a,a'}∧N + N'=lam + d∧(a.1≠0∨a'.1≠0) ∧
    (∀ (f f':B[X]) (j:ℕ),Below d j (f • a + f' • a') ↔
      (X ^ N * f:B[X]).degree < (j:WithBot ℕ)∧(X ^ N' * f':B[X]).degree < (j:WithBot ℕ)) ∧
    ∀ (f:B[X]) c,f≠0→f • c∈Pl→c∈Pl
def Meets {e:ℕ} (Pl:Submodule B[X] (Vec B W)) (z:W→degreeLT B e):Prop :=
  ∃ z₀∈degreeLT B (d + e),Pl≤Lam (fun i => (z i).1) z₀
def NamesStaggered (𝒜:Finset K) (As r r₀ c' e':ℕ) (ε₁ εγ₁ εγ₂:ℝ):Prop :=
  Pr (fun o:𝒜 × (W→K) => ¬ ∀ v:K,Pr (fun γ₀:K => ¬ ∀ g₁:degreeLT B d,
    ∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
    ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' c'→finrank B R'≤e' → ∀ (ψ':W→R') (v':R'),
      Pr (fun γ₂:(AEval B K o.1.1 × R') × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B =>
        ¬ ∀ (g₂:Fin 1→degreeLT B d) (S:Finset ι),Tr x S→(Finset.card S)=As →
          (∀ p∈S,Agrees1 x U o.1.1 o.2 v γ₀ g₁ p ∧
            Agrees d x U ∅ (fun i => (AEval.of B K _ (o.2 i),ψ' i)) (AEval.of B K _ v,v') γ₂ g₂ p) →
          ∃ φ∈φs,(nrm d φ≤r₀∧nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r)∧defect ψ' v' φ=0 ∧
            NS d x U ∅ (fun i => (AEval.of B K o.1.1 (o.2 i),ψ' i)) (AEval.of B K _ v,v') S ≠ ⊥ ∧
            ∀ χ∈NS d x U ∅ (fun i => (AEval.of B K o.1.1 (o.2 i),ψ' i)) (AEval.of B K _ v,v') S,
              ∃ f:B[X],χ=f • φ)≤εγ₂)≤εγ₁)≤ε₁
end
noncomputable def mx {α:Type} (s:Finset α) (f:α→ℝ):ℝ:=s.fold max 0 f
structure Cls where
  (i i' ub lam:ℕ)
  (ts ts':Finset (ℕ × ℕ))
  (y₀ y₁:ℕ)
  mode:Fin 4
def Cls.Has (κ:Cls) (t t':ℕ × ℕ) (lam y:ℕ):Prop :=
  t∈κ.ts∧t'∈κ.ts'∧lam=κ.lam∧κ.y₀≤y∧y≤κ.y₁
def Cls.j (κ:Cls):ℕ:=2 * κ.lam + 1 - κ.i
def Cls.j' (κ:Cls) (d:ℕ):ℕ:=d + 1 + 2 * κ.i' - κ.lam - κ.j
structure Sorted (d As r:ℕ) (low:Finset (ℕ × ℕ)) (cls:Finset Cls):Prop where
  low_sub : ∀ t∈low,t.1 + t.2≤r∧d + 1 + 2 * t.1 + t.2≤As
  ts : ∀ κ∈cls,∀ t∈κ.ts,t∈low∧κ.i≤t.1
  ts' : ∀ κ∈cls,∀ t∈κ.ts',t∈low∧t.1≤κ.i'∧t.2≤κ.ub
  y₀ : ∀ κ∈cls,κ.y₀≤d + 1
  j : ∀ κ∈cls,κ.mode≤1→κ.j + κ.ub + κ.y₁≤As
  j' : ∀ κ∈cls,κ.mode=1→κ.j + κ.j' d + κ.ub≤As
  cover : ∀ t∈low,∀ t'∈low,∀ lam y,t.1≤lam→t'.1≤lam→y + lam≤d + t.1 + t'.1 →
    ∃ κ∈cls,κ.Has t t' lam y∨κ.Has t' t lam y
variable (Q n d As r e:ℕ) (ε' ε'':ℝ) (low:Finset (ℕ × ℕ))
noncomputable def ws (s:ℕ) (t:ℕ × ℕ):ℝ:=n.choose t.2 / Q ^ (s * (t.1 + t.2))
noncomputable def vv (t:ℕ × ℕ):ℝ:=min 1 (ws Q n 1 t / ε')
noncomputable def FF (ts:Finset (ℕ × ℕ)) (y:ℕ):ℝ := ∑ t∈ts,
  vv Q n ε' t * (n.choose (d + 1 + 2 * t.1 - y) / (As - t.2 - y).choose (d + 1 + 2 * t.1 - y))
noncomputable def m1 (κ:Cls):ℝ :=
  FF Q n d As ε' κ.ts 0 * (n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j)
noncomputable def m2 (κ:Cls):ℝ:=2 * m1 Q n d As ε' κ * mx κ.ts' (vv Q n ε') *
  (n.choose (κ.j' d) / (As - κ.ub - κ.j).choose (κ.j' d))
noncomputable def m3 (κ:Cls) (y:ℕ):ℝ :=
  2 * n.choose y * FF Q n d As ε' κ.ts y * FF Q n d As ε' κ.ts' y
noncomputable def PP (cls:Finset Cls):ℝ := ∑ κ∈cls,1 / Q ^ (e + min κ.lam e) *
  ![m1 Q n d As ε' κ,m2 Q n d As ε' κ,m3 Q n d As ε' κ 0,m3 Q n d As ε' κ κ.y₀] κ.mode
noncomputable def CC:ℝ := ∑ t∈types r \ low,
  ws Q n 2 t * (n.choose (d + 1 + 2 * t.1 - e) / (As - t.2).choose (d + 1 + 2 * t.1 - e))
noncomputable def p2 (a:ℕ):ℝ:=(d + 2 * r:ℕ) / a + 1 / Q ^ e
noncomputable def p3 (a:ℕ):ℝ:=((2 * d + 3 * (r + 1):ℕ) / a + 1 / Q ^ e) / Q ^ e
noncomputable def term1 (ρ₁:ℕ) (es:ℝ):ℝ :=
  (Q / (Q - 1)) ^ 2 / (es * Q ^ e) * ∑ ν∈costs d As r with ν < ρ₁,bb n d As (ν + 2)
noncomputable def term2 (a ρ₁:ℕ) (es:ℝ):ℝ:=2 * (Q / (Q - 1)) ^ 3 * p3 Q d r e a / es ^ 2 *
  ∑ ν'∈costs d As r,∑ ν∈Icc ρ₁ ν',bb n d As (ν + 2) * bb n d As (ν' + 2) / Q ^ ν'
noncomputable def term3 (a:ℕ) (es:ℝ):ℝ :=
  p3 Q d r e a / es ^ 3 * (∑ t∈types r \ low,LL Q n d As t.1 t.2 * ws Q n 2 t) ^ 3
noncomputable def term4 (a ν₀ ρ₂:ℕ) (es:ℝ):ℝ:=p2 Q d r e a / es ^ 2 * (n.choose As *
  ∑ ν∈Ico ν₀ ρ₂,max 1 ((Q ^ (2 * ν + 2 - (As - d)) - 1) / (Q - 1):ℝ) / Q ^ (ν + (As - d))) ^ 2
noncomputable def epsStaggered (cls:Finset Cls) (a ρ₁ ν₀ ρ₂:ℕ):ℝ :=
  term1 Q n d As r e ρ₁ (ε' * ε'') + term2 Q n d As r e a ρ₁ (ε' * ε'') + term3 Q n d As r e low a (ε' * ε'') +
    term4 Q n d As r e a ν₀ ρ₂ (ε' * ε'') + PP Q n d As e ε' cls / ε''
noncomputable def epsStaggeredA (ρ₁ ν₀ ρ₂:ℕ):ℝ :=
  1 / Q ^ e + ws Q n 1 (0,ρ₁) + ws Q n 1 (0,ν₀) +
    ∑ u∈range (r + 1),mx {t∈types r \ low | t.2=u} (ws Q n 1) + 5 * ε'' +
    (bb n d As (r + 1) / Q ^ (2 * (r + 1)) + (if ρ₂≤r then n.choose As / Q ^ (ρ₂ + (As - d)) else 0:ℝ) +
      CC Q n d As r e low) / ε'
noncomputable def epsStaggeredB (r₀ c':ℕ):ℝ:=3 * ε' + mx (types r \ low) (ws Q n 1) + 1 / Q ^ min (r₀ + 1) c'
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Proto)
variable {B K W ι Out St Or:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
  [Fintype ι] {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
noncomputable def openingStaggered (d:ℕ) (x:ι→B) (U:ι→W→B) (E:Ends W R') (π:Proto Out) (εγ₂:ℝ≥0)
    (ξ:K) (ψ:W→K) (v γ₀:K) (g₁:degreeLT B d) (st:St):Proto (State B W ι St) :=
  π.bind fun o' =>
  .coin εγ₂ ((AEval B K ξ × R' o') × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B) fun γ₂ =>
  .send (Fin 1→degreeLT B d) fun g₂ =>
  .done ⟨st,E.ok o',x,
    {p | Agrees1 x U ξ ψ v γ₀ g₁ p ∧
      Agrees d x U ∅ (fun i => (AEval.of B K ξ (ψ i),E.ψ o' i)) (AEval.of B K ξ v,E.v o') γ₂ g₂ p},
    NS d x U ∅ (fun i => (AEval.of B K ξ (ψ i),E.ψ o' i)) (AEval.of B K ξ v,E.v o')⟩
noncomputable def commitStaggered (d:ℕ) (x:Or→ι→B) (U:Or→ι→W→B) (𝒜:Finset K) (E:Ends W R')
    (π:𝒜 × (W→K)→K→K→degreeLT B d→St→Proto Out) (ε₁ εγ₁ εγ₂:ℝ≥0):Proto (State B W ι St) :=
  .send Or fun a =>
  .coin ε₁ (𝒜 × (W→K)) fun o =>
  .send K fun v =>
  .coin εγ₁ K fun γ₀ =>
  .send (degreeLT B d × St) fun m =>
  openingStaggered d (x a) (U a) E (π o v γ₀ m.1 m.2) εγ₂ o.1.1 o.2 v γ₀ m.1 m.2
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Proto)
variable {B K W Ω Out St:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype Ω]
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)] (Dom:Finset B) (Qs:Type) [Fintype Qs]
noncomputable def clearM (d s:ℕ) (O:Finset W) (ψ : ∀ o,W→R o) (E:Ends W R')
    (γO:Out→(O→B) →ₗ[B] Fin s→B) (π : ∀ o,R o→St→Proto Out) (ε₁ εγ εq:ℝ≥0) :
    Proto (((Dom→W→B)→State B W Dom St) × Qs) :=
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  (π o m.1 m.2).bind fun o' =>
  .coin εγ (R o × R' o' →ₗ[B] Fin s→B) fun γ =>
  .send (Fin s→degreeLT B d) fun g =>
  .coin εq Qs fun q => .done (fun U => ⟨m.2,E.ok o',Subtype.val,
    {p | Agrees d Subtype.val U O (fun i => (ψ o i,E.ψ o' i)) (m.1,E.v o') (γ.coprod (γO o')) g p},
    NS d Subtype.val U ∅ (fun i => (ψ o i,E.ψ o' i)) (m.1,E.v o')⟩,q)
noncomputable def clearStaggered (d:ℕ) (𝒜:Finset K) (E:Ends W R')
    (π:𝒜 × (W→K)→K→K→degreeLT B d→St→Proto Out) (ε₁ εγ₁ εγ₂ εq:ℝ≥0) :
    Proto (((Dom→W→B)→State B W Dom St) × Qs) :=
  .coin ε₁ (𝒜 × (W→K)) fun o =>
  .send K fun v =>
  .coin εγ₁ K fun γ₀ =>
  .send (degreeLT B d × St) fun m =>
  (π o v γ₀ m.1 m.2).bind fun o' =>
  .coin εγ₂ ((AEval B K o.1.1 × R' o') × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B) fun γ₂ =>
  .send (Fin 1→degreeLT B d) fun g₂ =>
  .coin εq Qs fun q => .done (fun U => ⟨m.2,E.ok o',Subtype.val,
    {p | Agrees1 Subtype.val U o.1.1 o.2 v γ₀ m.1 p∧Agrees d Subtype.val U ∅
      (fun i => (AEval.of B K o.1.1 (o.2 i),E.ψ o' i)) (AEval.of B K o.1.1 v,E.v o') γ₂ g₂ p},
    NS d Subtype.val U ∅ (fun i => (AEval.of B K o.1.1 (o.2 i),E.ψ o' i)) (AEval.of B K o.1.1 v,E.v o')⟩,q)
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false IsGenerator)
lemma ch_j {n a m:ℕ} (h:m + 1≤a):n.choose (m + 1) * a.choose m≤n * (n.choose m * a.choose (m + 1)):=by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.add_one_pos m)
  calc _=n.choose (m + 1) * (m + 1) * a.choose m:=by ring
    _=(n - m) * (n.choose m * (a.choose m * 1)):=by rw [Nat.choose_succ_right_eq]; ring
    _≤n * (n.choose m * (a.choose m * (a - m))):=by gcongr <;> omega
    _=_:=by rw [← Nat.choose_succ_right_eq]; ring
lemma ch_u {n k A:ℕ} (hA:A≤n) : ∀ u,k + u≤A→A.choose k≤n ^ u * (A - u).choose k
  | 0,_ => by simp
  | u + 1,h => by
    refine (ch_u hA u (by omega)).trans ?_
    rw [pow_succ,mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have:=Nat.choose_mul_succ_eq (A - (u + 1)) k
    rw [show A - (u + 1) + 1=A - u by omega] at this
    calc _≤(A - u).choose k * (A - u - k):=Nat.le_mul_of_pos_right _ (by omega)
      _≤_:=by rw [← this,mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
lemma ch_i {n k a:ℕ} : ∀ i,k + i≤a →
    (n.choose (k + i) / a.choose (k + i):ℝ)≤n ^ i * (n.choose k / a.choose k)
  | 0,_ => by simp
  | i + 1,h => by
    have h1:(0:ℝ) < a.choose (k + i):=by exact_mod_cast Nat.choose_pos (by omega)
    have h2:(0:ℝ) < a.choose (k + i + 1):=by exact_mod_cast Nat.choose_pos (by omega)
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ch_i i (by omega)) (by positivity))
    rw [← add_assoc,← mul_div_assoc,div_le_div_iff₀ h2 h1,mul_assoc]
    exact_mod_cast ch_j (by omega)
lemma LL_le {Q n d As i u j:ℕ} (h1:i < j) (h2:j≤2 * i + 1) (h3:d + j + u≤As) :
    LL Q n d As i u≤Lj Q n d As i u j :=
  csInf_le ((Set.finite_Ioc _ _).image _).bddBelow ⟨j,⟨h1,by omega⟩,rfl⟩
lemma w0_two {Q n:ℕ} (h4:4≤Q) (hn:n≤Q):w0 Q n 2≤1.2841:=by
  have h4:(4:ℝ)≤Q:=by exact_mod_cast h4
  have hn:(n:ℝ)≤Q:=by exact_mod_cast hn
  refine (Real.exp_le_exp.2 (show (n:ℝ) / Q ^ 2≤1 / 4 by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)).trans ?_
  refine le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num) ?_
  rw [← Real.exp_nat_mul]
  norm_num
  linarith [Real.exp_one_lt_d9]
theorem Lstar_le {Q n d As r:ℕ} (h4:4≤Q) (hn:n≤Q) (hAn:As≤n) (hA:d + 1 + r≤As) {cap:ℝ}
    (hc:0≤cap) :
    ∑ t∈types r,Lw Q n d 2 As cap t≤7 * (r + 1) * (n.choose (d + 1) / As.choose (d + 1)):=by
  have hQ:(4:ℝ)≤Q:=by exact_mod_cast h4
  have hn':(n:ℝ)≤Q:=by exact_mod_cast hn
  have w:=w0_two h4 hn
  have w':0 < w0 Q n 2:=Real.exp_pos _
  set c:ℝ:=n.choose (d + 1) / As.choose (d + 1)
  have c0:0≤c:=by positivity
  have key : ∀ t∈types r,Lw Q n d 2 As cap t≤2 * 1.2841 * c * (1 ^ t.2 / t.2.factorial):=by
    rintro ⟨i,u⟩ ht
    have ht:i + u≤r:=(mem_filter.1 ht).2
    have h1:(0:ℝ) < (As - u).choose (d + 1):=by exact_mod_cast Nat.choose_pos (by omega)
    have h2:(0:ℝ) < As.choose (d + 1):=by exact_mod_cast Nat.choose_pos (by omega)
    have a1:(n.choose (d + 1) / (As - u).choose (d + 1):ℝ)≤Q ^ u * c:=by
      rw [← mul_div_assoc,div_le_div_iff₀ h1 h2,mul_right_comm,mul_comm]
      gcongr
      exact_mod_cast ch_u (hAn.trans hn) u (by omega)
    have a2:((Q:ℝ) ^ (i + 1) - 1) / (Q - 1)≤2 * Q ^ i:=by
      rw [div_le_iff₀ (by linarith),pow_succ]
      nlinarith [pow_pos (show (0:ℝ) < Q by linarith) i]
    have a3:LL Q n d As i u≤2 * Q ^ i * (Q ^ i * (Q ^ u * c)):=by
      refine (LL_le (j:=i + 1) (by omega) (by omega) (by omega)).trans ?_
      rw [Lj,show 2 * i + 2 - (i + 1)=i + 1 by omega,show d + (i + 1)=d + 1 + i by omega]
      refine mul_le_mul a2 ((ch_i i (by omega)).trans ?_) (by positivity) (by positivity)
      gcongr
    refine (mul_le_mul a3 (min_le_right _ _) (le_min hc (wt_nonneg ..)) (by positivity)).trans ?_
    calc _≤2 * (Q:ℝ) ^ i * (Q ^ i * (Q ^ u * c)) * (1.2841 * Q ^ u / u.factorial / Q ^ (2 * (i + u))):=by
          unfold wt; gcongr
      _=_:=by field_simp; ring
  refine (sum_le_sum key).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => by positivity).trans ?_)
  rw [sum_product]
  simp only [← mul_sum]
  rw [sum_const,card_range,nsmul_eq_mul]
  have e:=(Real.sum_le_exp_of_nonneg zero_le_one (r + 1)).trans Real.exp_one_lt_d9.le
  push_cast
  calc _≤2 * 1.2841 * c * ((r + 1) * 2.7182818286):=by gcongr
    _≤_:=by nlinarith [mul_nonneg c0 (show (0:ℝ)≤r + 1 by positivity)]
lemma ch_half {n a:ℕ} : ∀ b,a≤b→2 * b≤n→n.choose a≤n.choose b:=fun b h => by
  induction h with
  | refl => exact fun _ => le_rfl
  | step _ ih => exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
theorem epsLong_closed {Q n d As r a e:ℕ} (hn:n≤Q) (hAn:2 * As≤n) (hA:d + 1 + r < As) {ε:ℝ}
    (hε:0 < ε) (a0:0 < a) (ha:a≤Q ^ e) (h0:0 ≤ ∑ t∈types r,Lw Q n d 2 As ε t) :
    epsLong Q n d 2 As r ε ε a (1 / Q ^ e) ≤
      (d + 1 + 2 * r) / a * (7 * (r + 1) / ε * (n.choose (d + 1) / As.choose (d + 1))) ^ 2 +
        2 * (r + 1) * bb n d As (r + 2) / (ε * Q ^ e):=by
  have h4:4≤Q:=by omega
  have hQ:(4:ℝ)≤Q:=by exact_mod_cast h4
  refine add_le_add ?_ ?_
  · rw [mul_comm,← div_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity) (by positivity)
    · have:(1:ℝ) / Q ^ e≤1 / a:=one_div_le_one_div_of_le (by exact_mod_cast a0) (by exact_mod_cast ha)
      push_cast
      rw [show ((d:ℝ) + 1 + 2 * r) / a=(d + 2 * r) / a + 1 / a by ring]
      linarith
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (Lstar_le h4 hn (by omega) hA.le hε.le) hε.le
  · have b0:0≤bb n d As (r + 2):=by unfold bb; positivity
    have h1 : ∑ ν∈costs d As r,(Q:ℝ) ^ (2 * ν) / Q ^ (2 * ν) * bb n d As (ν + 2) ≤
        (r + 1) * bb n d As (r + 2):=by
      refine (sum_le_card_nsmul _ _ (bb n d As (r + 2)) fun ν hν => ?_).trans ?_
      · have:=mem_range.1 (mem_filter.1 hν).1
        rw [div_self (by positivity),one_mul,bb,bb]
        refine div_le_div₀ (by positivity) ?_ ?_ ?_
        · exact_mod_cast ch_half _ (by omega) (by omega)
        · exact_mod_cast Nat.choose_pos (by omega)
        · exact_mod_cast Nat.choose_le_choose _ (by omega)
      · rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans (card_range _).le
    have h2:((Q:ℝ) / (Q - 1)) ^ 2≤2:=by
      rw [div_pow,div_le_iff₀ (pow_pos (by linarith) _)]; nlinarith
    calc _≤1 / Q ^ e / ε * 2 * ((r + 1) * bb n d As (r + 2)):=by
          refine mul_le_mul (by gcongr) h1 (sum_nonneg fun _ _ => by unfold bb; positivity) (by positivity)
      _=_:=by ring
variable {B W:Type} [Field B] [Fintype W] {A:Type} [CommRing A] [Algebra B A]
lemma defect_alg (θ:A) (ψ:W→A) (v:A) (φ:Vec B W) :
    defect (fun i => AEval.of B A θ (ψ i)) (AEval.of B A θ v) φ =
      AEval.of B A θ (∑ i,aeval θ (φ.2 i) * ψ i - aeval θ φ.1 * v):=by
  rw [map_sub,map_sum]; rfl
lemma quo_alg [Finite A] {θ:A} (h:Gap B (AEval B A θ) 2) (ψ:W→A) (v:A) (a:B) (u:W→B) :
    quo (fun i => AEval.of B A θ (ψ i)) (AEval.of B A θ v) a u =
      AEval.of B A θ ((∑ i,u i • ψ i - v) * Ring.inverse (algebraMap B A a - θ)):=by
  have e : ∀ y:A,(C a - X:B[X]) • AEval.of B A θ y=AEval.of B A θ ((algebraMap B A a - θ) * y) :=
    fun y => by rw [← AEval.of_aeval_smul]; simp
  have hu:IsUnit (algebraMap B A a - θ):=by
    refine IsUnit.of_mul_eq_one ((AEval.of B A θ).symm (inv (C a - X:B[X]) (AEval.of B A θ 1)))
      ((AEval.of B A θ).injective ?_)
    rw [← e,LinearEquiv.apply_symm_apply,smul_inv (h.lin' a)]
  rw [quo,← inv_smul (h.lin' a) (AEval.of B A θ (_ * _)),e,mul_left_comm,Ring.mul_inverse_cancel _ hu,
    mul_one,defect_alg]
  simp [Algebra.smul_def]
lemma quo_pair {R R':Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
    [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'] (h:Gap B R 2)
    (h':Gap B R' 2) (ψ:W→R) (v:R) (ψ':W→R') (v':R') (a:B) (u:W→B) :
    quo (fun i => (ψ i,ψ' i)) (v,v') a u=(quo ψ v a u,quo ψ' v' a u):=by
  rw [quo,defect_pair,← inv_smul ((h.prod h').lin' a) (quo ψ v a u,quo ψ' v' a u),Prod.smul_mk,quo,quo,
    smul_inv (h.lin' a),smul_inv (h'.lin' a)]
lemma gap_adjoin {M:B[X]} {c:ℕ} (h : ∀ p:B[X],Irreducible p→p∣M→c≤p.natDegree) :
    Gap B (AEval B (AdjoinRoot M) (AdjoinRoot.root M)) c:=fun p hp hd => h p hp (hd.trans (minpoly.dvd B _ (by
  ext v
  rw [aeval_lsmul]
  obtain ⟨y,rfl⟩:=(AEval.of B _ _).surjective v
  rw [← AEval.of_aeval_smul]
  simp)))
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Split IsGenerator LastRound)
attribute [-instance] DivisionSemiring.to_moduleIsTorsionFree in
lemma coprime_charpoly {B₀ V:Type} [Field B₀] [AddCommGroup V] [Module B₀ V] [FiniteDimensional B₀ V]
    (T:End B₀ V) {M₀:B₀[X]} (h:IsUnit (aeval T M₀)):IsCoprime T.charpoly M₀:=by
  refine isCoprime_of_irreducible_dvd (fun h => T.charpoly_monic.ne_zero h.1) fun q hq h1 h2 => ?_
  have:=Fact.mk hq
  have r : ∀ p,q∣p→(p.map (algebraMap B₀ (AdjoinRoot q))).eval (AdjoinRoot.root q)=0:=fun p hp => by
    rw [eval_map_algebraMap,AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]; exact hp
  obtain ⟨w,hw⟩:=((End.hasEigenvalue_iff_isRoot_charpoly (T.baseChange (AdjoinRoot q)) (AdjoinRoot.root q)).2
    (by rw [LinearMap.charpoly_baseChange]; exact r _ h1)).exists_hasEigenvector
  have e:=End.aeval_apply_of_hasEigenvector (p:=M₀.map (algebraMap B₀ (AdjoinRoot q))) hw
  rw [r _ h2,zero_smul,aeval_map_algebraMap] at e
  have u:=h.map (End.baseChangeHom B₀ (AdjoinRoot q) V)
  rw [← aeval_algHom_apply] at u
  exact hw.2 ((injective_iff_map_eq_zero _).1 ((End.isUnit_iff _).1 u).1 w e)
variable {B₀ B F I W:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype I] [Fintype W] {μ:ℕ} {σ:Split B₀ B I μ}
theorem read_part {φ:Vec B W} (hD:φ.1.Monic) {H:ℕ} {h:F[X]} (hh:h.degree < H) {y:W × I→F}
    (e:Psi σ hD h (fun j => C (y j))=0) :
    h=PolyMultLevels.fold y fun j => (Ptil σ hD j /ₘ Delta σ hD) %ₘ X ^ H:=by
  have m:=(Delta_spec σ hD).1
  have:=congrArg (modByMonicHom (X ^ H:F[X]) ∘ₗ divByMonicHom ((Delta σ hD).map (algebraMap B₀ F)))
    (sub_eq_zero.1 e)
  simp only [← smul_eq_C_mul,map_sum,map_smul] at this
  simp only [LinearMap.comp_apply,divByMonicHom_apply,modByMonicHom_apply] at this
  rw [mul_comm,mul_divByMonic_cancel_left _ (m.map _),
    (modByMonic_eq_self_iff (monic_X_pow H)).2 (by rwa [degree_X_pow])] at this
  simp only [PolyMultLevels.fold,map_modByMonic _ (monic_X_pow H),map_divByMonic _ m,Polynomial.map_pow,map_X,
    ← smul_eq_C_mul]
  exact this
theorem Delta_coprime {D:B[X]} (hD:D.Monic) {r₀:ℕ} (hr:D.natDegree≤r₀) {M₀:B₀[X]}
    (hM : ∀ p,Irreducible p→p∣aeval σ.sg M₀→ r₀ < p.natDegree):IsCoprime (Delta σ hD) M₀:=by
  have:=(AdjoinRoot.powerBasis hD.ne_zero).finite
  have:Module.Finite B₀ (AdjoinRoot D):=Module.Finite.trans B _
  refine coprime_charpoly _ ?_
  obtain ⟨a,b,e⟩:IsCoprime D (aeval σ.sg M₀):=isCoprime_of_irreducible_dvd (fun h => hD.ne_zero h.1)
    fun p hp h1 h2 => absurd ((hM p hp h2).trans_le (natDegree_le_of_dvd h1 hD.ne_zero)) (by omega)
  rw [aeval_algHom_apply]
  refine IsUnit.map _ (IsUnit.of_mul_eq_one_right (AdjoinRoot.mk D b) ?_)
  have k:aeval (AdjoinRoot.mk D σ.sg) M₀=AdjoinRoot.mk D (aeval σ.sg M₀) :=
    aeval_algHom_apply ((AdjoinRoot.mkₐ D).restrictScalars B₀) σ.sg _
  simpa [k] using congrArg (AdjoinRoot.mk D) e
theorem read_mod {φ:Vec B W} (hD:φ.1.Monic) {M₀:B₀[X]} (hc:IsCoprime (Delta σ hD) M₀) {h:F[X]}
    {y:W × I→F[X]} (e:Psi σ hD h y=0) {f:W × I→B₀[X]}
    (hf : ∀ j,AdjoinRoot.mk M₀ (f j) = .mk M₀ (Ptil σ hD j) * Ring.inverse (.mk M₀ (Delta σ hD))) :
    M₀.map (algebraMap B₀ F)∣h - ∑ j,y j * (f j).map (algebraMap B₀ F):=by
  have u:IsUnit (AdjoinRoot.mk M₀ (Delta σ hD)):=by
    obtain ⟨a,b,e⟩:=hc
    exact IsUnit.of_mul_eq_one_right (AdjoinRoot.mk M₀ a) (by simpa using congrArg (AdjoinRoot.mk M₀) e)
  refine (hc.map (mapRingHom (algebraMap B₀ F))).symm.dvd_of_dvd_mul_right ?_
  rw [coe_mapRingHom,sub_mul,sub_eq_zero.1 e,sum_mul,← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  rw [mul_assoc,← mul_sub,← Polynomial.map_mul,← Polynomial.map_sub]
  refine (Polynomial.map_dvd _ (AdjoinRoot.mk_eq_mk.1 ?_)).mul_left _
  rw [map_mul,hf,mul_assoc,Ring.inverse_mul_cancel _ u,mul_one]
section
variable [Fintype B] [Finite F] {O:Type} {Zs:Finset F} {π₀:Proto O} {ok:O→Prop} {h:O→F[X]}
  {Φ:O→F→B[X]→F} {Mu:O→F→W→B[X]} {d r₀ H e:ℕ} {εζ:ℝ≥0}
theorem sound_part {y:O→W × I→F} {Rel:(W × I→B₀[X])→Prop} (hk:d + 1=μ * H)
    (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (fun j => C (y o j)) (Φ o ζ) (Mu o ζ)) (hh : ∀ o,(h o).degree < H)
    (hε:((finrank B₀ B * r₀ + (H - 1):ℕ):ℝ) / (Finset.card Zs)≤εζ)
    (h0 : ∀ f:W × I→B₀[X],(∀ j,(f j).degree < H) → ¬ Rel f→π₀.RBR fun o => ok o→h o≠PolyMultLevels.fold (y o) f) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readPart σ H) Rel (foldRound σ Zs π₀ εζ):=by
  have:d / μ < H:=Nat.div_lt_of_lt_mul (by omega)
  refine fold_round (e:=0) hF (fun o => PolyMultLevels.natDegree_le_pred (hh o)) (fun o j => (natDegree_C _).le)
    (by rwa [max_eq_left (by omega)]) fun φ hφ _ hw => (h0 _ (fun j => ?_) fun h => hw ⟨_,dif_pos hφ.1,h⟩).mono
      fun o ho => or_iff_not_imp_left.2 fun hc e => ho (not_not.1 hc) (read_part hφ.1 (hh o) e)
  exact degree_X_pow (R:=B₀) H ▸ degree_modByMonic_lt _ (monic_X_pow H)
theorem sound_mod {y:O→W × I→F[X]} {M₀:B₀[X]} {Rel:(W × I→AdjoinRoot M₀)→Prop}
    (hM : ∀ p,Irreducible p→p∣aeval σ.sg M₀→ r₀ < p.natDegree)
    (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (y o) (Φ o ζ) (Mu o ζ)) (hh : ∀ o,(h o).natDegree≤H)
    (hy : ∀ o j,(y o j).natDegree≤e) (hε:((finrank B₀ B * r₀ + max H (e + d / μ):ℕ):ℝ) / (Finset.card Zs)≤εζ)
    (h0 : ∀ f:W × I→B₀[X],¬ Rel (fun j => .mk M₀ (f j))→π₀.RBR fun o => ok o →
      ¬ M₀.map (algebraMap B₀ F)∣h o - ∑ j,y o j * (f j).map (algebraMap B₀ F)) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readMod σ M₀) Rel (foldRound σ Zs π₀ εζ):=by
  refine fold_round hF hh hy hε fun φ hφ hn hw => ?_
  choose f hf using fun j => AdjoinRoot.mk_surjective
    (AdjoinRoot.mk M₀ (Ptil σ hφ.1 j) * Ring.inverse (.mk M₀ (Delta σ hφ.1)))
  exact (h0 f fun h => hw ⟨_,dif_pos hφ.1,funext hf ▸ h⟩).mono fun o ho => or_iff_not_imp_left.2
    fun hc e => ho (not_not.1 hc) (read_mod hφ.1 (Delta_coprime hφ.1 (PinProtocolCounts.nrm_le.1 hn).1 hM) e hf)
theorem fold_complete {y:O→W × I→F[X]} (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (y o) (Φ o ζ) (Mu o ζ))
    {f:W→B[X]} (h0:π₀.Complete fun o => ok o ∧
      h o = ∑ j,y o j * (σ.cmp (f j.1) j.2).map (algebraMap B₀ F)) :
    (foldRound σ Zs π₀ εζ).Complete fun t => (foldEnds σ Zs ok h Φ Mu).ok t ∧
      ∑ i,f i • (foldEnds σ Zs ok h Φ Mu).ψ t i=(foldEnds σ Zs ok h Φ Mu).v t:=by
  refine (Proto.complete_bind _ _).2 (h0.mono fun o ho ζ =>
    ⟨Ideal.Quotient.mk _ (∑ i,Mu o ζ i * f i),⟨ho.1,?_⟩,?_⟩)
  · have:=(hF o ζ ζ.2).real.apply_asm fun j => σ.cmp (f j.1) j.2
    simp only [σ.asm_cmp,PolyMultLevels.fold_eval] at this
    refine ((hF o ζ ζ.2).congr (Ideal.Quotient.mk_out _)).trans (this.trans ?_)
    simp only [ho.2,eval_finsetSum,eval_mul,eval_map_algebraMap]
  · show _=Ideal.Quotient.mk _ _
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_comm]; rfl
end
theorem folding_product {ζ:F} {y:W × I→F[X]} {f:W→B₀[X]} {y'':I→F}
    (h : ∀ i u,(y (i,u)).eval ζ=aeval ζ (f i) * y'' u) :
    Folding σ ζ y (fun p => ∑ u,y'' u * aeval ζ (σ.cmp p u)) fun i => aeval σ.sg (f i):=by
  choose l hl using σ.cmp_eq
  have s : ∀ (q:B₀[X]) p,∑ u,y'' u * aeval ζ (σ.cmp (aeval σ.sg q * p) u) =
      aeval ζ q * ∑ u,y'' u * aeval ζ (σ.cmp p u):=fun q p => by
    simp only [hl,σ.lamOf_semi,map_mul,mul_sum,mul_left_comm]
  refine ⟨fun p p' => by simp only [hl,σ.lamOf_add,map_add,mul_add,sum_add_distrib],s,fun i u => ?_⟩
  have:(σ.b u:B[X])=σ.asm (Pi.single u 1):=by
    rw [Split.asm,sum_eq_single u (fun v _ hv => by simp [hv]) (by simp)]; simp
  rw [s,h,this,σ.cmp_asm,sum_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
  simp
theorem folding_exists [Finite F] {ζ:F} (hζ:IsGenerator B₀ ζ) (y:W × I→F[X]) :
    ∃ Φ Mu,Folding σ ζ y Φ Mu:=by
  have:Module.Finite B₀ F := .of_finite
  obtain ⟨τ,hτ⟩:=exists_ne (0:Module.Dual B₀ B)
  obtain ⟨bs,hb⟩:=PolyMultLevels.exists_dual σ hτ
  have:=PolyMultLevels.realises_dual σ hζ hb fun j => (y j).eval ζ
  exact ⟨fun p => aeval ζ (σ.lam τ p),σ.multiplier bs (fun j => (y j).eval ζ) ζ,this.add,this.semi,this.weight⟩
theorem no_root [Fintype F] [Algebra B F] [IsScalarTower B₀ B F] [Algebra (ZMod 2) F] {σ₁:B[X]}
    (hσ:σ.sg=σ₁ ^ 2 + σ₁) {ζ:F} (hζ:Algebra.trace (ZMod 2) F ζ=1) (θ:F) :
    aeval θ (aeval σ.sg (minpoly B₀ ζ))≠0:=fun h => by
  have:Finite B₀:=Finite.of_injective _ (algebraMap B₀ F).injective
  have h1:aeval (aeval θ σ.sg) (minpoly B₀ ζ)=0 :=
    (aeval_algHom_apply ((aeval θ).restrictScalars B₀) σ.sg _).trans h
  obtain ⟨g,hg⟩:=minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic ζ) h1
  have t:=Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) (g (aeval θ σ₁))
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,ZMod.card] at t
  rw [← hg,hσ,map_add,map_pow,map_add,map_pow,map_add] at hζ
  dsimp only at t
  rw [t,CharTwo.add_self_eq_zero] at hζ
  exact zero_ne_one hζ
theorem fold_mod {R':Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
    {ζ:F} {y:W × I→F[X]} {ψ':W→R'} (Φ:R' →+ F)
    (semi : ∀ (f:B₀[X]) m,Φ (aeval σ.sg f • m)=aeval ζ f * Φ m)
    (wt : ∀ i u,Φ ((σ.b u:B[X]) • ψ' i)=(y (i,u)).eval ζ) (f:W × I→B₀[X]) :
    Φ (∑ i,(σ.asm fun u => f (i,u)) • ψ' i)=(∑ j,y j * (f j).map (algebraMap B₀ F)).eval ζ:=by
  simp only [Split.asm,sum_smul,map_sum,eval_finsetSum,eval_mul,eval_map_algebraMap,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by rw [mul_comm,mul_smul,semi,wt,mul_comm]
section Commitment
variable {B F W:Type} [Field B] [Fintype B] [Field F] [Algebra B F] [Finite F] [Fintype W]
  {μ H:ℕ} [NeZero μ] {Zs:Finset F}
lemma open_smul (ζ:F) (f:B[X]) (m:OpenMod B μ ζ) :
    (AEval.of B _ _).symm (aeval (monomials B μ).sg f • m)=aeval ζ f • (AEval.of B _ _).symm m:=by
  rw [AEval.of_symm_smul,← aeval_algHom_apply,show (monomials B μ).sg=X ^ μ from rfl,map_pow,aeval_X,
    root_X_pow_sub_C_pow,← AdjoinRoot.algebraMap_eq,aeval_algebraMap_apply,algebraMap_smul]
theorem open_gap {ζ:F} (hζ:IsGenerator B ζ):Gap B (OpenMod B μ ζ) (finrank B F):=fun p hp h =>
  Nat.le_of_dvd hp.natDegree_pos (fold_dvd (σ:=monomials B μ) (L:=F) (by simp) hζ hp (h.trans
    (minpoly.dvd _ _ (LinearMap.ext fun v => by
      rw [aeval_lsmul]
      exact (AEval.of B _ _).symm.injective (by rw [open_smul,minpoly.aeval]; simp)))))
lemma open_eval (ζ χ:F) (y:W→F) (f:W × Fin μ→B[X]) :
    (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C ζ (NeZero.ne μ)) ((AEval.of B _ _).symm
      (∑ i,((monomials B μ).asm fun u => f (i,u)) • (AEval.of B _ _ (AdjoinRoot.of _ (y i)):OpenMod B μ ζ)))).eval χ =
    (PolyMultLevels.fold (fun j:W × Fin μ => y j.1 * χ ^ (j.2:ℕ)) f).eval ζ:=by
  refine fold_mod (σ:=monomials B μ) (y:=fun j => C (y j.1 * χ ^ (j.2:ℕ)))
    ((leval χ ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow_sub_C ζ (NeZero.ne μ))).toAddMonoidHom.comp
      (AEval.of B _ _).symm.toLinearMap.toAddMonoidHom) (fun f m => ?_) (fun i u => ?_) f
  · simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,LinearEquiv.coe_coe,open_smul,map_smul,
      smul_eq_mul]
  · have:((monomials B μ).b u:B[X])=X ^ (u:ℕ):=by simp [monomials]
    simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,LinearEquiv.coe_coe,AEval.of_symm_smul,
      LinearEquiv.symm_apply_apply,this,map_pow,aeval_X,smul_eq_mul,LinearMap.comp_apply]
    rw [← AdjoinRoot.mk_X,← AdjoinRoot.mk_C,← map_pow,← map_mul,AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff (monic_X_pow_sub_C ζ (NeZero.ne μ))).2 (by
        rw [degree_X_pow_sub_C (NeZero.pos μ),mul_comm]
        exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast u.2))]
    show eval χ _=_
    rw [eval_mul,eval_pow,eval_X,eval_C,eval_C,mul_comm]
omit [Fintype B] [Finite F] in
lemma open_claim (χ:F) (y:W→F) (f:W × Fin μ→B[X]) :
    (PolyMultLevels.fold (fun j:W × Fin μ => y j.1 * χ ^ (j.2:ℕ)) f).eval (χ ^ μ) =
      ∑ i,y i * aeval χ (∑ u:Fin μ,X ^ (u:ℕ) * (f (i,u)).comp (X ^ μ)):=by
  simp [PolyMultLevels.fold_eval,Fintype.sum_prod_type,mul_sum,mul_assoc,aeval_comp]
theorem open_sound {d r₀:ℕ} (hk:d + 1=μ * H) (st:Claim F W) :
    SoundFF d r₀ (openEnds B μ H Zs) (readPart (monomials B μ) H) (Opens H st) (openRound B μ H Zs r₀ st):=by
  intro φ hφ hn hw h
  obtain ⟨y,χ,z⟩:=st
  have hh:=mem_degreeLT.1 h.2
  by_cases e:Psi (monomials B μ) hφ.1 h.1 (fun j => C (y j.1 * χ ^ (j.2:ℕ)))=0
  · refine Proto.rbr_coin_of_forall fun ζ v' => Or.inl fun hc => hw ⟨_,dif_pos hφ.1,fun j => ?_,?_⟩
    · exact degree_X_pow (R:=B) H ▸ degree_modByMonic_lt _ (monic_X_pow H)
    · have h1:h.1.eval (χ ^ μ)=z:=hc.1
      rw [read_part hφ.1 hh e,open_claim] at h1
      exact h1
  · have:d / μ < H:=Nat.div_lt_of_lt_mul (by omega)
    refine ⟨_,(fold_error e (m:=H - 1 + r₀) ((Psi_deg _ hφ.1 hn (PolyMultLevels.natDegree_le_pred hh) (e:=0)
      fun j => (natDegree_C _).le).trans (by rw [finrank_self]; omega))).trans (by
      rw [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast]),fun ζ hζ v' => ?_⟩
    refine or_iff_not_imp_left.2 fun hc e' => hζ ?_
    obtain ⟨D',hD'⟩:=(Delta_spec (monomials B μ) hφ.1).2.2
    have a : ∀ i,((monomials B μ).asm fun u => Ptil (monomials B μ) hφ.1 (i,u))=D' * φ.2 i:=fun i => by
      refine ((monomials B μ).asm_cmp (aeval (monomials B μ).sg (Delta (monomials B μ) hφ.1) * φ.2 i /ₘ φ.1)).trans ?_
      rw [hD',mul_assoc,mul_divByMonic_cancel_left _ hφ.1]
    have b:=open_eval ζ.1 χ y (Ptil (monomials B μ) hφ.1)
    have c : ∑ i,φ.2 i • (AEval.of B _ _ (AdjoinRoot.of _ (y i)):OpenMod B μ ζ.1)=φ.1 • v':=sub_eq_zero.1 e'
    simp only [a,mul_smul,← smul_sum,c] at b
    rw [← mul_smul,mul_comm,← hD',open_smul,map_smul,eval_smul,(not_not.1 hc).2] at b
    rw [Psi,eval_sub,eval_mul,eval_map_algebraMap,mul_comm]
    exact sub_eq_zero.2 b
theorem open_complete {r₀:ℕ} {st:Claim F W} {f:W × Fin μ→B[X]} (hf:Opens H st f) :
    (openRound B μ H Zs r₀ st).Complete fun t => (openEnds B μ H Zs).ok t ∧
      ∑ i,((monomials B μ).asm fun u => f (i,u)) • (openEnds B μ H Zs).ψ t i=(openEnds B μ H Zs).v t:=by
  obtain ⟨y,χ,z⟩:=st
  exact ⟨⟨PolyMultLevels.fold (fun j:W × Fin μ => y j.1 * χ ^ (j.2:ℕ)) f,mem_degreeLT.2 (PolyMultLevels.fold_deg _ hf.1)⟩,fun ζ =>
    ⟨_,⟨(open_claim χ y f).trans hf.2,open_eval ζ.1 χ y f⟩,rfl⟩⟩
end Commitment
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg IsGenerator)
open SampledLists (dl KK Kev Kth Kp NF rp GoThick EvThick EndThick Sat)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d:ℕ} {x:ι→B} {U:ι→W→B} {T:Finset ι} {j:ℕ} {N:Submodule B[X] (Vec B W)}
lemma least_level (hT:Tr x T) (hc:(Finset.card T)=d + j) :
    ∃ i,ht d j (LvN d x U T N j)=j - i∧i≤j∧LvN d x U T N i = ⊥ := by
  have hi:sInf (nrm d '' {φ | φ∈LvN d x U T N j∧φ≠0})≤j:=by
    rcases Set.eq_empty_or_nonempty (nrm d '' {φ | φ∈LvN d x U T N j∧φ≠0}) with h | h
    · simp [h]
    · obtain ⟨φ,⟨p1,p2⟩,p3⟩:=Nat.sInf_mem h
      exact p3 ▸ (nrm_lt hT (by omega) (Lv_le p1) p2).le
  refine ⟨_,rfl,hi,(Submodule.eq_bot_iff _).2 fun φ h => by_contra fun z => ?_⟩
  exact absurd (nrm_lt hT (by omega) (Lv_le h) z) (not_lt.2 (Nat.sInf_le ⟨φ,⟨LvN_mono hi h,z⟩,rfl⟩))
theorem rank1_le_ht (hT:Tr x T) (hc:(Finset.card T)=d + j) {𝒦:Submodule B (Vec B W)} (hK:𝒦≤Part d x U T N)
    (h : ¬ Rank2 𝒦):finrank B 𝒦≤ht d j (Part d x U T N):=by
  rw [Part_eq hc] at *
  by_cases z:𝒦 = ⊥
  · rw [z,finrank_bot]; exact Nat.zero_le _
  obtain ⟨a,ha,a0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨i,i1,i2,i3⟩:=least_level (U:=U) (N:=N) hT hc
  let Ca:Submodule B[X] (Vec B W) :=
    { carrier:={b | PinProtocolCounts.cross a b=0}
      zero_mem':=by funext i; simp [PinProtocolCounts.cross]
      add_mem':=fun {b b'} hb hb' => (map_add (SampledLists.crL a) b b').trans (by
        show PinProtocolCounts.cross a b + PinProtocolCounts.cross a b'=0
        rw [show PinProtocolCounts.cross a b=0 from hb,show PinProtocolCounts.cross a b'=0 from hb',add_zero])
      smul_mem':=fun c b hb => funext fun i => by
        have:a.2 i * b.1 - b.2 i * a.1=0:=congrFun hb i
        show a.2 i * (c * b.1) - c * b.2 i * a.1=0
        linear_combination c * this }
  have:=SampledLists.dl_rank1 (v:=U) (N:=N ⊓ Ca) hT (le_bot_iff.1 ((SampledLists.Lv_mono le_rfl inf_le_left).trans i3.le)) hc.ge
    fun r => by
      obtain ⟨b,hb,e⟩:=SampledLists.ex_cross r fun y => a0 (Lev_det hT hc.ge (Lv_le (hK ha)) y)
      exact e hb.2.2
  have fin:=SampledLists.Lv_fin (v:=U) (N:=N ⊓ Ca) hT hc.ge
  exact i1 ▸ le_trans (Submodule.finrank_mono (t:=SampledLists.Lv x U d T (N ⊓ Ca) j) fun b hb =>
    ⟨(hK hb).1,(hK hb).2,by_contra fun y => h ⟨a,ha,b,hb,indep_of_cross y⟩⟩) this
lemma Thick.go (hT:Tr x T) (hc:(Finset.card T)=d + j) {κ:ℕ} (h:Thick d x U κ T N):GoThick x U d T j κ N:=by
  obtain ⟨N',h1,h2⟩:=h
  have e:Part d x U T N'=Part d x U T (N' ⊓ N) :=
    le_antisymm (fun a ha => ⟨ha.1,ha.2,(h1 ha).2⟩) fun a ha => ⟨ha.1,ha.2.1⟩
  rw [e,hc,Nat.add_sub_cancel_left] at h2
  have r:Rank2 (Part d x U T (N' ⊓ N)):=by_contra fun z => by
    have:=rank1_le_ht hT hc le_rfl z
    omega
  rw [Part_eq hc] at h2 r
  obtain ⟨i,i1,i2,i3⟩:=least_level (U:=U) (N:=N' ⊓ N) hT hc
  obtain ⟨a,b,a1,a2,a3,a4,a5,a6⟩:=SampledLists.heights hT hc.ge ((rank2_iff hT hc.ge Lv_le).1 r)
  have:i≤a:=by_contra fun z => a4 (le_bot_iff.1 (i3 ▸ LvN_mono (by omega)))
  refine ⟨_,inf_le_right,a,b,a1,a2,a3,a5,a6,?_⟩
  rw [LvN_rank] at h2
  omega
lemma nuo_eq (hT:Tr x T) (hc:(Finset.card T)=d + j) (a:W→ℕ) (lam:W→K) (ξ α:K) :
    nuo a lam ξ α (Part d x U T N)=rp x U d T j N ξ fun i => α ^ a i * lam i:=by
  have fin:FiniteDimensional B (LvN d x U T (N ⊓ Kp B W ξ) j):=SampledLists.Lv_fin hT hc.ge
  have r:=SampledLists.rank_null (Ups a lam ξ α) (LvN d x U T (N ⊓ Kp B W ξ) j)
  have e1:(LvN d x U T N j).map (Ups a lam ξ α) ⊓ LinearMap.ker (LinearMap.fst B K K) =
      (LvN d x U T (N ⊓ Kp B W ξ) j).map (Ups a lam ξ α):=le_antisymm
    (by rintro _ ⟨⟨φ,h,rfl⟩,k⟩; exact ⟨φ,⟨h.1,h.2,SampledLists.mem_Kp.2 k⟩,rfl⟩)
    (by rintro _ ⟨φ,h,rfl⟩; exact ⟨⟨φ,⟨h.1,h.2.1⟩,rfl⟩,SampledLists.mem_Kp.1 h.2.2⟩)
  have e2:LvN d x U T (N ⊓ Kp B W ξ) j ⊓ LinearMap.ker (Ups a lam ξ α) =
      LvN d x U T (NF N ξ fun i => α ^ a i * lam i) j:=le_antisymm
    (fun φ h => ⟨h.1.1,h.1.2,SampledLists.mem_Kth.2 (by
      rw [PinProtocolCounts.Fit,zero_mul]; exact congrArg Prod.snd (LinearMap.mem_ker.1 h.2))⟩)
    fun φ h => ⟨⟨h.1,h.2.1⟩,Prod.ext (SampledLists.mem_Kp.1 h.2.1.2) (by
      have:=SampledLists.mem_Kth.1 h.2.2
      rwa [PinProtocolCounts.Fit,zero_mul] at this)⟩
  rw [e2] at r
  rw [nuo,Part_eq hc,e1]
  exact Nat.eq_sub_of_add_eq r
lemma CutAt.sat {E:Finset K} (h:CutAt E N) {ξ:K} (hξ : ∀ ζ∈E,minpoly B ζ≠minpoly B ξ) :
    Sat N ξ:=fun φ hφ => by
  have:Module.Finite B K:=Module.Finite.of_finite
  obtain ⟨a,b,e⟩:IsCoprime (minpoly B ξ) (∏ ζ∈E,minpoly B ζ) :=
    (minpoly.irreducible (.of_finite B _)).coprime_iff_not_dvd.2 fun z => by
      have:=minpoly.dvd_iff.1 z
      rw [map_prod,prod_eq_zero_iff] at this
      obtain ⟨ζ,z1,z2⟩:=this
      exact hξ ζ z1 (minp_root z2)
  rw [← one_smul B[X] φ,← e,add_smul,mul_smul,mul_smul]
  exact N.add_mem (N.smul_mem _ hφ) (N.smul_mem _ (h φ))
theorem bvec_all {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
    (ψ:W→M) (v:M) (hT:Tr x T) (hc:(Finset.card T)=d + j) {φ₁ φ₂:Vec B W} (h₁:φ₁∈VS d x U T)
    (h₂:φ₂∈VS d x U T) (h:LinearIndependent B[X] ![φ₁,φ₂]) :
    (∀ i,Z x T * bvec x T φ₁ φ₂ i=φ₁.1 * φ₂.2 i - φ₂.1 * φ₁.2 i)∧bvec x T φ₁ φ₂≠0 ∧
      2≤j∧(∀ i,(bvec x T φ₁ φ₂ i).natDegree≤j - 2) ∧
      Z x T • ∑ i,bvec x T φ₁ φ₂ i • ψ i=φ₁.1 • defect ψ v φ₂ - φ₂.1 • defect ψ v φ₁:=by
  have fin:=VS_fin (U:=U) hT (show d≤(Finset.card T) by omega)
  have r:=VS_rank (U:=U) hT (show d≤(Finset.card T) by omega)
  have l:LinearIndependent B ![(⟨φ₁,h₁⟩:VS d x U T),⟨φ₂,h₂⟩]:=by
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t e
    have:=h (C s) (C t) (by
      rw [C_eq_algebraMap,C_eq_algebraMap,algebraMap_smul,algebraMap_smul]; exact congrArg Subtype.val e)
    simpa using this
  have:=l.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [VS_eq hc] at h₁ h₂
  exact ⟨Z_bvec hT h₁ h₂,bvec_ne hT h₁ h₂ (cross_of_indep (Lev_det hT hc.ge h₁) h),by omega,bvec_deg hc h₁ h₂,
    bvec_defect ψ v hT h₁ h₂⟩
theorem fixed_list' (hT:Tr x T) (hc:(Finset.card T)=d + j) {𝒲:Submodule B (Vec B W)} (hW:𝒲≤VS d x U T)
    {φ₁:Vec B W} (h₁:φ₁∈𝒲) (h0:φ₁≠0) (ν:ℕ) : ∃ L:Finset (W→B[X]),
    ((Finset.card L):ℝ)≤Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ J≤𝒲,Rank2 J→finrank B 𝒲≤finrank B J + ν →
      ∃ φ₂∈J,LinearIndependent B[X] ![φ₁,φ₂]∧bvec x T φ₁ φ₂∈L:=by
  obtain ⟨L,l1,l2⟩:=fixed_list hT hc (hW.trans (VS_eq hc).le) h₁ h0 ν
  refine ⟨L,l1,fun J a b c => ?_⟩
  obtain ⟨φ,p1,p2,p3⟩:=l2 J a b c
  exact ⟨φ,p1,indep_of_cross p2,p3⟩
theorem Short.defect_eq {ℓ w':ℕ} (𝒮:Short B K W ℓ w') (o:𝒮.Coins) (v:Fin ℓ→K) (φ:Vec B W) :
    defect (𝒮.psi o) (AEval.of B _ _ v) φ=AEval.of B _ _ fun l =>
      ∑ i,(o l).2 ^ 𝒮.a i * 𝒮.lam i * aeval (o l).1.1 (φ.2 i) - aeval (o l).1.1 φ.1 * v l:=by
  rw [← LinearEquiv.symm_apply_eq]
  funext l
  rw [defect_apply,map_sub,Pi.sub_apply,co_smul,LinearEquiv.symm_apply_apply]
  exact congrArg (· - _) (co_sum 𝒮.A o φ.2 l)
lemma cut_at (a:W→ℕ) (lam:W→K) (E:Finset (K × K)) (L:K × K→Submodule K (K × K)) :
    CutAt (E.image Prod.fst) (cut (B:=B) a lam E L):=fun φ p hp => by
  have:aeval p.1 (∏ ζ∈E.image Prod.fst,minpoly B ζ)=0:=by
    rw [map_prod]; exact prod_eq_zero (mem_image_of_mem _ hp) (minpoly.aeval B _)
  convert (L p).zero_mem using 1
  simp [Ups,this,-map_prod]
variable {ℓ w':ℕ} (𝒮:Short B K W ℓ w') (h2:2≤finrank B K) (hw:0 < w')
include h2 hw
theorem step_unpacked (hT:Tr x T) (hc:(Finset.card T)=d + j) (hu:𝒮.Unpacked)
    (h:Thick d x U (2 * finrank B K - 2) T N) {E:Finset K} (hE:CutAt E N) {ξ:K} (hξ:IsGenerator B ξ)
    (hf : ∀ ζ∈E,minpoly B ζ≠minpoly B ξ) :
    Ex (fun α:K => (1 / Fintype.card B:ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T N))≤w' / Fintype.card K:=by
  simp only [nuo_eq hT hc]
  exact mean_thick hT hc hw 𝒮.lt (SampledLists.thick_unpacked hT hc.ge hu
    (fun i => LinearIndependent.ne_zero (⟨i,rfl⟩:{i' // 𝒮.a i'=𝒮.a i}) (𝒮.ind (𝒮.a i))) h2
    (gen_deg hξ).ge (hE.sat hf) (h.go hT hc))
theorem step_packed (hT:Tr x T) (hc:(Finset.card T)=d + j)
    (h:Thick d x U (2 * finrank B K ^ 2 - 2 * finrank B K) T N) : ∃ Bad:Finset K,(Finset.card Bad)≤j ∧
    ∀ ξ∉Bad,IsGenerator B ξ→Ex (fun α:K =>
      (1 / Fintype.card B:ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T N))≤w' / Fintype.card K:=by
  obtain ⟨f,f1,f2,f3⟩:=SampledLists.thick_packed 𝒮.ind hT hc.ge rfl h2 (kappa_pk h2).1 (h.go hT hc)
  refine ⟨f.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' f).trans f2),fun ξ h1 hξ => ?_⟩
  simp only [nuo_eq hT hc]
  exact mean_thick hT hc hw 𝒮.lt (f3 ξ (dp_gen (gen_deg hξ).ge) fun z => h1 (by simp [f1,z]))
theorem spFine_classes_unpacked (hcl:𝒮.Classes) (hu:𝒮.Unpacked) (ν:ℕ):Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν
      (Ecl (fun l => #(𝒮.A l)) (j - 2) (w' / Fintype.card K))) :=
  sp_of_ch h2 (by omega) 𝒮.deg (by unfold Ecl; positivity) (fun T hT hc =>
    ch_cl hT hc h2 𝒮.ind hw 𝒮.lt (good_un hT hc h2 𝒮.ind hu 0) _ _ _ _
      (fun t ξ h => ⟨𝒮.deg t ξ h,fun _ _ => trivial⟩) hcl fun r r' a b =>
      prod_Ecl _ r (fun l => card_pos.2 (𝒮.ne l))
        ((sum_le_sum fun t _ => by have:=b t; omega).trans a) (by positivity)) ν
theorem spFine_classes_packed (hcl:𝒮.Classes) (ν:ℕ):Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Epk (fun l => #(𝒮.A l)) j (w' / Fintype.card K))) :=
  sp_of_ch h2 (kappa_pk h2).2 𝒮.deg (prod_nonneg fun _ _ => by positivity) (fun T hT hc =>
    ch_cl hT hc h2 𝒮.ind hw 𝒮.lt (good_pk hT hc h2 𝒮.ind) _ _ _ _
      (fun t ξ h => ⟨𝒮.deg t ξ h,fun _ _ => trivial⟩) hcl fun r r' a b => by
        dsimp only
        gcongr with t
        have:=single_le_sum (f:=r') (fun _ _ => Nat.zero_le _) (mem_univ t)
        have:=b t
        omega) ν
lemma spFine_one {a θ:ℕ} (ha : ∀ l,#(𝒮.A l)=a) (hθ:finrank B K≤θ)
    (hg : ∀ T,Tr x T→(Finset.card T)=d + j→Good d x U T j 𝒮.a 𝒮.lam θ j) (ν:ℕ):Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ θ j ν (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) :=
  sp_of_ch h2 hθ 𝒮.deg (prod_nonneg fun _ _ => by positivity) (fun T hT hc => by
    simpa only [zero_add] using ch_one hT hc h2 𝒮.ind hw 𝒮.lt (hg T hT hc) (Nat.sub_le _ _) ℓ 𝒮.A ⊤ 1 0 ha
      𝒮.deg one_ne_zero (by simp) fun _ _ _ _ => trivial) ν
theorem spFine_one_unpacked {a:ℕ} (ha : ∀ l,#(𝒮.A l)=a) (hu:𝒮.Unpacked) (ν:ℕ):Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) :=
  spFine_one 𝒮 h2 hw ha (by omega) (fun _ hT hc => good_un hT hc h2 𝒮.ind hu j) ν
theorem spFine_one_packed {a:ℕ} (ha : ∀ l,#(𝒮.A l)=a) (ν:ℕ):Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) :=
  spFine_one 𝒮 h2 hw ha (kappa_pk h2).2 (fun _ hT hc => good_pk hT hc h2 𝒮.ind) ν
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto IsGenerator LastRound stratified Points)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {x:ι→B} {U:ι→W→B}
namespace Row
section
variable {ρ:Row} (h:ρ.Holds) (hQ:Fintype.card B=ρ.Q) (hn:Fintype.card ι≤ρ.n) (O:Finset W)
  (hK:finrank B K=ρ.c) {ℓ w':ℕ} (𝒮:Short B K W ℓ w')
include hQ hK in
lemma cardK:(Fintype.card K:ℝ)=ρ.Q ^ ρ.c:=by
  rw [Module.card_eq_pow_finrank (K:=B) (V:=K),hQ,hK,Nat.cast_pow]
include h hQ hn hK
theorem classes {tot prod:ℕ} (hl:ρ.law = .classes ℓ w' tot prod) (hc:𝒮.Classes)
    (h1 : ∑ l,#(𝒮.A l)≤tot) (h2:prod ≤ ∏ l,#(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=by
  have f:=h.1
  have c2:=f.hc
  refine general h hQ hn O (hK ▸ 𝒮.gap) (fun db => ?_) (fun ν => ?_) ((hl ▸ h.2.1 :) _ h1 h2)
  · simpa only [cardK hQ hK,hK,ω] using 𝒮.col_classes hc db (omega_nonneg (f.h1.trans_le f.h3)) f.hω
  · simpa only [cardK hQ hK,hK,hQ,zero_pow (show ρ.c≠0 by omega),add_zero] using
      sp_one (fun o => (𝒮.gap o).mono (by omega)) (𝒮.col_classes hc (ρ.j ν - 2) le_rfl zero_le_one) ν
theorem unpacked {tot prod:ℕ} (hl:ρ.law = .unpacked ℓ w' tot prod) (hw:0 < w') (hc:𝒮.Classes)
    (hu:𝒮.Unpacked) (h1 : ∑ l,#(𝒮.A l)≤tot) (h2:prod ≤ ∏ l,#(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=by
  have f:=h.1
  refine general h hQ hn O (hK ▸ 𝒮.gap) (fun db => ?_) (fun ν => ?_) ((hl ▸ h.2.1 :) _ h1 h2)
  · simpa only [cardK hQ hK,hK,ω] using 𝒮.col_classes hc db (omega_nonneg (f.h1.trans_le f.h3)) f.hω
  · simpa only [cardK hQ hK,hK,hQ] using spFine_classes_unpacked 𝒮 (hK ▸ f.hc) hw hc hu ν
theorem one {a₀ a:ℕ} (hl:ρ.law = .one ℓ w' a₀) (hw:0 < w') (ha : ∀ l,#(𝒮.A l)=a) (h1:a₀≤a) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=by
  have f:=h.1
  refine general h hQ hn O (hK ▸ 𝒮.gap) (fun db => ?_) (fun ν => ?_) ((hl ▸ h.2.1 :) _ h1)
  · simpa only [cardK hQ hK,hK,ω] using 𝒮.col_one ha db (omega_nonneg (f.h1.trans_le f.h3)) f.hω
  · simpa only [cardK hQ hK,hK,hQ] using spFine_one_packed 𝒮 (hK ▸ f.hc) hw ha ν
end
variable {ρ:Row} (h:ρ.Holds) {Dom:Finset B} {t:ℕ}
include h
theorem independent (hp:ρ.pts = .independent (Finset.card Dom) t) :
    LastRound (fun x:Fin t→Dom => Set.range x) (ρ.A - 1) (dy ρ.tq):=fun T hT => by
  refine le_trans ?_ (hp ▸ h.2.2.2 :)
  have e:Pr (fun x:Fin t→Dom => Set.range x ⊆ T) = ∏ _q:Fin t,Pr (fun x:Dom => x∈T):=by
    rw [← PolyMultLevels.Pr_pi]
    convert PolyMultLevels.Pr_congr (α:=Fin t→Dom) fun x => ?_
    simp [Set.range_subset_iff]
  rw [e,prod_const,card_univ,Fintype.card_fin]
  refine pow_le_pow_left₀ (PolyMultLevels.Pr_nonneg _) ?_ _
  simpa using PolyMultLevels.Pr_le_of_card (E:=fun x:Dom => x∈T) (n:=ρ.A - 1)
    ((card_le_card fun x hx => by simpa using hx).trans hT)
theorem refused {X:Type} [Fintype X] (hp:ρ.pts = .independent ((Finset.card Dom) + Fintype.card X) t)
    (hA:ρ.A - 1 < (Finset.card Dom)) :
    LastRound (fun x:Fin t→Dom ⊕ X => {p | ∃ q,x q = .inl p∨(x q).isRight}) (ρ.A - 1) (dy ρ.tq) :=
  fun T hT => by
  refine le_trans ?_ (hp ▸ h.2.2.2 :)
  obtain ⟨p₀,hp₀⟩ : ∃ p,p∉T:=by
    by_contra hc
    have:T=univ:=eq_univ_iff_forall.2 fun p => by_contra fun hp => hc ⟨p,hp⟩
    rw [this,card_univ,Fintype.card_coe] at hT
    omega
  have e:Pr (fun x:Fin t→Dom ⊕ X => ∀ q,x q∈T.map .inl) =
      ∏ _q:Fin t,Pr (fun y:Dom ⊕ X => y∈T.map .inl):=by
    rw [← PolyMultLevels.Pr_pi]
    convert PolyMultLevels.Pr_congr (α:=Fin t→Dom ⊕ X) fun x => Iff.rfl
  refine (PolyMultLevels.Pr_mono (F:=fun x:Fin t→Dom ⊕ X => ∀ q,x q∈T.map .inl) fun x hx q => ?_).trans ?_
  · cases hq:x q with
    | inl p => exact mem_map.2 ⟨p,hx ⟨q,.inl hq⟩,rfl⟩
    | inr y => exact absurd (hx ⟨q,.inr (by simp [hq])⟩) hp₀
  rw [e,prod_const,card_univ,Fintype.card_fin]
  refine pow_le_pow_left₀ (PolyMultLevels.Pr_nonneg _) ?_ _
  simpa using PolyMultLevels.Pr_le_of_card (E:=fun y:Dom ⊕ X => y∈T.map .inl) (n:=ρ.A - 1)
    ((card_le_card (t:=T.map .inl) fun y hy => by simpa using hy).trans ((card_map _).trans_le hT))
theorem distinct (hp:ρ.pts = .distinct (Finset.card Dom) t) :
    LastRound (fun x:powersetCard t (univ:Finset Dom) => (x.1:Set Dom)) (ρ.A - 1) (dy ρ.tq) :=
  fun T hT => (PolyMultLevels.lastRound_distinct t _ T hT).trans (hp ▸ h.2.2.2 :)
theorem strata {l:List (ℕ × ℕ)} (hp:ρ.pts = .strata l) (str:Fin t→Finset Dom)
    (hd:Pairwise fun q q' => Disjoint (str q) (str q')) (ht:t=(l.map (·.2)).sum)
    (hs : ∏ q,#(str q)=(l.map fun p => p.1 ^ p.2).prod) :
    LastRound (stratified str) (ρ.A - 1) (dy ρ.tq):=fun T hT => by
  refine (PolyMultLevels.lastRound_strata str hd _ T hT).trans (le_trans (le_of_eq ?_) (hp ▸ h.2.2.2 :))
  rw [Points.q,← ht,← hs,Nat.cast_prod]
end Row
lemma gen_of_deg {ξ:K} (h:(minpoly B ξ).natDegree=finrank B K):IsGenerator B ξ :=
  IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank (.of_finite B ξ),IntermediateField.finrank_top',h])
theorem packing (w':ℕ) : ∃ lam:Fin w' × Fin (finrank B K)→K,
    ∀ t,LinearIndependent B fun i:{i:Fin w' × Fin (finrank B K) // (i.1:ℕ)=t} => lam i.1 :=
  ⟨fun i => finBasis B K i.2,fun t => (finBasis B K).linearIndependent.comp _ fun a b e =>
    Subtype.ext (Prod.ext (Fin.ext (a.2.trans b.2.symm)) e)⟩
variable {ℓ w':ℕ} {a:W→ℕ} (ha : ∀ i,a i < w') {lam:W→K}
  (hl : ∀ t,LinearIndependent B fun i:{i // a i=t} => lam i.1)
include ha hl
theorem one_exists : ∃ 𝒮:Short B K W ℓ w',𝒮.a=a∧𝒮.lam=lam ∧ ∃ m,(∀ l,#(𝒮.A l)=m) ∧
    Fintype.card B ^ finrank B K≤m + 2 * Fintype.card B ^ (finrank B K / 2):=by
  have:Module.Finite B K := .of_finite
  obtain ⟨ξ,hξ⟩:=Field.exists_primitive_element B K
  exact ⟨⟨fun _ => {ξ | IsGenerator B ξ},fun _ _ h => (mem_filter.1 h).2,
    fun _ => ⟨ξ,mem_filter.2 ⟨mem_univ _,hξ⟩⟩,a,ha,lam,hl⟩,rfl,rfl,_,fun _ => rfl,gen_card⟩
theorem classes_exist [CharP B 2] {c:ℕ} (hK:finrank B K=2 ^ c) (m:Fin ℓ→ℕ) (h0 : ∀ l,0 < m l)
    (hm : ∑ l,m l < Fintype.card B) : ∃ 𝒮:Short B K W ℓ w',𝒮.a=a∧𝒮.lam=lam∧𝒮.Classes ∧
      ∀ l,#(𝒮.A l)=m l * (Fintype.card K / Fintype.card B):=by
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le (α:=Σ l,Fin (m l)) (β:={b:B // b≠0})
    (by simp; omega)
  let Cs:Fin ℓ→Finset B:=fun l => univ.image fun i:Fin (m l) => (e ⟨l,i⟩).1
  have nz : ∀ l ξ,ξ∈SampledLists.tcl K (Cs l)→Algebra.trace B K ξ≠0:=fun l ξ h => by
    obtain ⟨i,-,hi⟩:=mem_image.1 (SampledLists.mem_tcl.1 h)
    exact hi ▸ (e ⟨l,i⟩).2
  refine ⟨⟨fun l => SampledLists.tcl K (Cs l),fun l ξ h => gen_of_deg (hK ▸ (SampledLists.full_of_trace hK (nz l ξ h)).1),
    fun l => card_pos.1 (SampledLists.tcl_pos ⟨_,mem_image_of_mem _ (mem_univ ⟨0,h0 l⟩)⟩),a,ha,lam,hl⟩,rfl,rfl,
    fun l l' hne ξ h ξ' h' eq => hne ?_,fun l => (SampledLists.tcl_card _).trans ?_⟩
  · obtain ⟨i,-,hi⟩:=mem_image.1 (SampledLists.mem_tcl.1 h)
    obtain ⟨i',-,hi'⟩:=mem_image.1 (SampledLists.mem_tcl.1 h')
    rw [(SampledLists.full_of_trace hK (nz l ξ h)).2,eq,← (SampledLists.full_of_trace hK (nz l' ξ' h')).2,← hi'] at hi
    exact congrArg Sigma.fst (e.injective (Subtype.ext hi))
  · rw [card_image_of_injective _ fun i i' h => by simpa using e.injective (Subtype.ext h)]
    simp
omit ha hl
section
variable {F Ω Qs:Type} [Field F] [Algebra B F] [Fintype F] [Fintype Ω] [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
  {d s As r r₀ μ H:ℕ} [NeZero μ] {Zs:Finset F} {ε₁ εγ εq:ℝ≥0} {pts:Qs→Set Dom}
theorem pcs_sound (hk:d + 1=μ * H) (hZ : ∀ ζ∈Zs,IsGenerator B ζ)
    (h1 : ∀ U:Dom→W→B,Names d Subtype.val U ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq:LastRound pts (As - 1) εq):(pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Knowledge (Opens H) :=
  compiled_knowledge_form h1 (fun o' => open_gap (hZ _ o'.1.2.2)) (fun _ _ => open_sound hk) hq
theorem pcs_binding {O:Finset W} {ε₁:ℝ} (hk:d + 1=μ * H) (hZ : ∀ ζ∈Zs,IsGenerator B ζ)
    (h1:Names d x U ψ s As r r₀ (finrank B F) O ε₁ εγ) (hq:LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v:R o,∃ f:W × Fin μ→B[X],∀ st:Claim F W,
      ((opening d s O x U ψ (openEnds B μ H Zs) (openRound B μ H Zs r₀ st) εγ v st).bind
        (points As (readPart (monomials B μ) H) εq pts)).RBR
        fun out => out.accept→ out.extracted=some f∧Opens H st f)≤ε₁:=by
  refine (PolyMultLevels.Pr_mono fun o => mt fun ho v => ?_).trans (compiled_fixed (π:=fun _ _ => openRound B μ H Zs r₀) h1
    (fun o' => open_gap (hZ _ o'.1.2.2)) (fun _ _ => open_sound hk) hq)
  obtain ⟨w₀,h⟩:=ho v
  refine ⟨w₀.getD 0,fun st => (h st).mono fun out h2 h3 => ?_⟩
  obtain ⟨h4,w,rfl,h5⟩:=h2 h3
  exact ⟨h4,h5⟩
theorem pcs_complete (hk:d + 1=μ * H) (hZ : ∀ ζ∈Zs,IsGenerator B ζ) (hF:2≤finrank B F)
    (hg : ∀ o,Gap B (R o) 2) {st:Claim F W} {f:W × Fin μ→B[X]} (hf:Opens H st f) :
    (pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Complete fun o => o.st=st∧o.accept :=
  compiled_complete (f:=fun i => (monomials B μ).asm fun u => f (i,u)) hg
    (fun o' => (open_gap (hZ _ o'.1.2.2)).mono hF) (fun i => hk ▸ (monomials B μ).asm_deg fun u => hf.1 _)
    (fun i hi => absurd hi (notMem_empty i)) rfl (fun q b _ => ⟨b,rfl⟩) fun _ => open_complete hf
theorem pcs_total:(pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Total (ε₁ + (H - 1 + r₀:ℕ) / (Finset.card Zs) + εγ + εq):=by
  have:(0:ℝ)≤(H - 1 + r₀:ℕ) / (Finset.card Zs):=by positivity
  have e:((((H - 1 + r₀:ℕ) / (Finset.card Zs):ℝ≥0)):ℝ)=(H - 1 + r₀:ℕ) / (Finset.card Zs):=by
    rw [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast]
  have:=εγ.2; have:=εq.2
  have a:(0:ℝ)≤εγ:=εγ.2
  have b:(0:ℝ)≤εq:=εq.2
  refine fun U => ⟨by linarith,fun o m h => ⟨by linarith,fun ζ v => ⟨by linarith,fun γ g =>
    ⟨by linarith,fun q => show (0:ℝ)≤_ by linarith⟩⟩⟩⟩
lemma zeta_le (hB:Fintype.card B=2 ^ 32) (hF:finrank B F=4) :
    ((23 - 1 + 3:ℕ):ℝ) / #{ζ:F | IsGenerator B ζ}≤1 / 2 ^ 123:=by
  have g:=gen_card (B:=B) (K:=F)
  rw [hB,hF] at g
  have:(25 * 2 ^ 123:ℝ) ≤ #{ζ:F | IsGenerator B ζ}:=by exact_mod_cast (by omega)
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by norm_num) this) (by positivity)]
  push_cast; linarith
variable (hB:Fintype.card B=2 ^ 32) (hF:finrank B F=4) (hn:(Finset.card Dom)=230685)
include hB hF hn
lemma example_of {ψ : ∀ o,Fin 211→R o} (hg : ∀ o,Gap B (R o) 2)
    (h1 : ∀ U:Dom→Fin 211→B,Names 413 Subtype.val U ψ 1 729 174 3 4 ∅ (dy (1,128)) (dy (1,125))) :
    Example (F:=F) (Dom:=Dom) ψ:=by
  have hZ : ∀ ζ∈({ζ | IsGenerator B ζ}:Finset F),IsGenerator B ζ:=fun ζ h => (mem_filter.1 h).2
  have k:=pcs_sound (μ:=18) (H:=23) (ε₁:=1 / 2 ^ 128) (εγ:=1 / 2 ^ 125) (εq:=1 / 2 ^ 108) rfl hZ
    (fun U => hF ▸ (h1 U).mono (by norm_num [dy]) (by norm_num [dy])) fun T hT =>
      (Row.independent (Row.sound_all group0_ok _ List.mem_cons_self) (t:=13) (hn ▸ rfl) T hT).trans (by norm_num [dy])
  refine ⟨k,zeta_le hB hF,fun P => (Proto.failure_le k pcs_total P).trans ?_,
    fun st f hf => pcs_complete rfl hZ (by omega) hg hf⟩
  have:=zeta_le hB hF
  push_cast at this ⊢
  linarith [show (1:ℝ) / 2 ^ 128 + 1 / 2 ^ 123 + 1 / 2 ^ 125 + 1 / 2 ^ 108≤1 / 2 ^ 107 by norm_num]
theorem example_short (hK:finrank B K=4) (𝒮:Short B K (Fin 211) 73 211) (hc:𝒮.Classes) (hu:𝒮.Unpacked)
    (hs : ∀ l,#(𝒮.A l)=58040098 * 2 ^ 96):Example (F:=F) (Dom:=Dom) 𝒮.psi :=
  example_of hB hF hn (fun o => (𝒮.gap o).mono (by omega)) fun U =>
    Row.unpacked (Row.sound_all group0_ok _ List.mem_cons_self) hB (by simp [hn]) ∅ hK 𝒮 rfl (by norm_num) hc hu
      (by simp only [hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,le_refl])
      (by simp only [hs,prod_const,card_univ,Fintype.card_fin,le_refl])
theorem example_long (hK:finrank B K=354):Example (F:=F) (Dom:=Dom)
    (R:=fun o:({ξ | IsGenerator B ξ}:Finset K) × K => AEval B K o.1.1)
    fun o (i:Fin 211) => AEval.of B K o.1.1 (o.2 ^ (i:ℕ)):=by
  refine example_of hB hF hn (fun o => (gap_field (mem_filter.1 o.1.2).2).mono (by omega)) fun U => ?_
  obtain ⟨f,h1,h2,-⟩:=Row.sound_all group0_ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have g:=gen_card (B:=B) (K:=K)
  refine (long_sample (n:=230685) (r:=174) (s:=1) ∅ (by simp [hn]) f.hA f.hc' (by omega) (fun ξ h => (mem_filter.1 h).2) (by positivity)
    delta_pow f.h1 f.h2).mono ?_ (hB ▸ h2)
  rw [Module.card_eq_pow_finrank (K:=B) (V:=K),Nat.cast_pow]
  rw [hB,hK] at g ⊢
  exact le_trans (le_add_of_nonneg_right (by positivity)) (h1.2 _ g)
end
theorem example_exists : ∃ (B K:Type) (_:Field B) (_:Fintype B) (_:Field K) (_:Fintype K)
    (_:Algebra B K) (Dom:Finset B) (𝒮:Short B K (Fin 211) 73 211),Fintype.card B=2 ^ 32 ∧
      finrank B K=4∧(Finset.card Dom)=230685∧Nonempty 𝒮.Coins∧𝒮.Classes∧𝒮.Unpacked ∧
      (∀ l,#(𝒮.A l)=58040098 * 2 ^ 96)∧Example (F:=K) (Dom:=Dom) 𝒮.psi:=by
  have:=Fintype.ofFinite (GaloisField 2 32)
  have:=Fintype.ofFinite (FiniteField.Extension (GaloisField 2 32) 2 4)
  have hB:Fintype.card (GaloisField 2 32)=2 ^ 32:=by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 32 (by norm_num)]
  have hK:=FiniteField.finrank_extension (GaloisField 2 32) 2 4
  obtain ⟨Dom,-,hn⟩:=exists_subset_card_eq (s:=(univ:Finset (GaloisField 2 32))) (n:=230685)
    (by rw [card_univ,hB]; norm_num)
  obtain ⟨𝒮,h1,-,h2,h3⟩:=classes_exist (B:=GaloisField 2 32) (K:=FiniteField.Extension (GaloisField 2 32) 2 4)
    (ℓ:=73) (a:=fun i:Fin 211 => i) (fun i => i.2) (lam:=fun _ => 1) (fun t =>
      have:Subsingleton {i:Fin 211 // (i:ℕ)=t}:=⟨fun a b => Subtype.ext (Fin.ext (a.2.trans b.2.symm))⟩
      (linearIndependent_subsingleton_index_iff _).2 fun _ => one_ne_zero) (c:=2) hK (fun _ => 58040098)
    (fun _ => by norm_num) (by rw [hB]; simp)
  have hu:𝒮.Unpacked:=by rw [Short.Unpacked,h1]; exact Fin.val_injective
  have hs : ∀ l,#(𝒮.A l)=58040098 * 2 ^ 96:=fun l => by
    rw [h3,Module.card_eq_pow_finrank (K:=GaloisField 2 32),hK,hB]
    norm_num
  exact ⟨_,_,_,_,_,_,_,Dom,𝒮,hB,hK,hn,⟨fun l => (⟨_,(𝒮.ne l).choose_spec⟩,0)⟩,h2,hu,hs,
    example_short hB hK hn hK 𝒮 h2 hu hs⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Outcome IsGenerator LastRound)
section
variable {B W ι Ω Out St Wit Qs:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
  {d s As:ℕ} {O:Finset W} {ψ : ∀ o,W→R o} {E:Ends W R'} {εγ εq:ℝ≥0} {Rd:Vec B W→Option Wit}
  {pts:Qs→Set Dom}
theorem opening_complete {x:ι→B} {o:Ω} (hg:Gap B (R o) 2) (hg' : ∀ o',Gap B (R' o') 2) {f:W→B[X]}
    (hf : ∀ i,(f i).degree < (d + 1:ℕ)) (hO : ∀ i∈O,(f i).degree < d) (hx : ∀ q,∀ b∈pts q,∃ p,x p=b)
    (st:St) {π:Proto Out} (hπ:π.Complete fun o' => E.ok o' ∧ ∑ i,f i • E.ψ o' i=E.v o') :
    ((opening d s O x (fun p i => (f i).eval (x p)) ψ E π εγ (∑ i,f i • ψ o i) st).bind
      (points As Rd εq pts)).Complete fun out => out.accept:=by
  refine (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2 (hπ.mono fun o' h γ => ?_))
  obtain ⟨g,hg⟩:=honest_all (hg.prod (hg' o')) x hf hO (ψ:=fun i => (ψ o i,E.ψ o' i))
    (v:=(∑ i,f i • ψ o i,E.v o')) (by
      rw [defect_apply,one_smul,sub_eq_zero,← h.2]
      ext <;> simp [Prod.fst_sum,Prod.snd_sum]) γ
  refine ⟨g,fun q => ⟨h.1,fun b hb => ?_⟩⟩
  obtain ⟨p,hp⟩:=hx q b hb
  exact ⟨p,mem_univ _,mem_filter.2 ⟨mem_univ _,hg p⟩,hp⟩
end
def Small {Out:Type}:Proto Out→Prop
  | .done _ => True
  | .send _ next => ∀ m,Small (next m)
  | @Proto.coin _ ε Ch _ next => ε < 1∧Nonempty Ch ∧ ∀ c,Small (next c)
lemma runs_meet {Out:Type} {g g':Out→Prop} {π:Proto Out} (h:Small π) (a:π.RBR g) (b:π.Complete g') :
    ∃ o,g o∧g' o:=by
  induction π with
  | done o => exact ⟨o,a,b⟩
  | send _ _ ih => obtain ⟨m,b⟩:=b; exact ih m (h m) (a m) b
  | coin ε Ch _ ih =>
    obtain ⟨h1,h2,h3⟩:=h
    obtain ⟨bad,a1,a2⟩:=a
    obtain ⟨c,hc⟩ : ∃ c,¬ bad c:=by
      by_contra k
      rw [PolyMultLevels.Pr_congr (F:=fun _ => True) fun a => iff_true_intro (not_not.1 (not_exists.1 k a))] at a1
      simp [Pr] at a1
      exact absurd h1 (not_lt.2 a1)
    exact ih c (h3 c) (a2 c hc) (b c)
variable {B F W Ω Qs:Type} [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype F] [Fintype W] [Fintype Ω]
  [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
  {d s As r r₀ μ H:ℕ} [NeZero μ] {Zs:Finset F} {εγ εq:ℝ≥0} {pts:Qs→Set Dom}
noncomputable def rows (μ:ℕ) [NeZero μ] (f:W × Fin μ→B[X]) (i:W):B[X]:=(monomials B μ).asm fun u => f (i,u)
noncomputable abbrev honestOpen (H:ℕ) (Zs:Finset F) (d s As r₀:ℕ) (ψ : ∀ o,W→R o) (εγ εq:ℝ≥0)
    (pts:Qs→Set Dom) (f:W × Fin μ→B[X]) (o:Ω) (st:Claim F W) :=
  (opening d s ∅ Subtype.val (fun (p:Dom) i => (rows μ f i).eval p.1) ψ (openEnds B μ H Zs)
    (openRound B μ H Zs r₀ st) εγ (∑ i,rows μ f i • ψ o i) st).bind (points As (readPart (monomials B μ) H) εq pts)
theorem commit_once (hk:d + 1=μ * H) (hZ : ∀ ζ∈Zs,IsGenerator B ζ) (hF:2≤finrank B F)
    (hg : ∀ o,Gap B (R o) 2) {f:W × Fin μ→B[X]} (o:Ω) (st:Claim F W) (hf:Opens H st f) :
    (honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).Complete fun out => out.accept:=by
  refine (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2 ((open_complete hf).mono fun o' h γ => ?_))
  obtain ⟨g,hg⟩:=honest_all (d:=d) (O := ∅) (f:=rows μ f) ((hg o).prod ((open_gap (hZ _ o'.1.2.2)).mono hF))
    (Subtype.val:Dom→B) (fun i => hk ▸ (monomials B μ).asm_deg fun u => hf.1 _) (by simp)
    (ψ:=fun i => (ψ o i,(openEnds B μ H Zs).ψ o' i))
    (v:=(∑ i,rows μ f i • ψ o i,(openEnds B μ H Zs).v o')) (by
      rw [defect_apply,one_smul,sub_eq_zero,← h.2]
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,rows]) γ
  exact ⟨g,fun q => ⟨h.1,fun b _ => ⟨b,mem_univ _,mem_filter.2 ⟨mem_univ _,hg b⟩,rfl⟩⟩⟩
theorem bound_is_committed (hk:d + 1=μ * H) (hZ : ∀ ζ∈Zs,IsGenerator B ζ) (hF:2≤finrank B F)
    (hg : ∀ o,Gap B (R o) 2) {ε₁:ℝ} {f:W × Fin μ→B[X]}
    (h1:Names d Subtype.val (fun (p:Dom) i => (rows μ f i).eval p.1) ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq:LastRound pts (As - 1) εq) [Nonempty Qs] (hZ0:H - 1 + r₀ < (Finset.card Zs)) (hγ:εγ < 1) (hq1:εq < 1) :
    Pr (fun o => ¬ ∃ f',(∀ st,(honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).RBR
      fun out => out.accept→ out.extracted=some f'∧Opens H st f') ∧
      ∀ st:Claim F W,Opens H st f→Opens H st f')≤ε₁:=by
  refine (PolyMultLevels.Pr_mono fun o => mt fun ho => ?_).trans (pcs_binding hk hZ h1 hq)
  obtain ⟨f',h⟩:=ho (∑ i,rows μ f i • ψ o i)
  refine ⟨f',h,fun st hf => ?_⟩
  obtain ⟨out,a,b⟩:=runs_meet (π:=honestOpen H Zs d s As r₀ ψ εγ εq pts f o st) (fun _ =>
    ⟨(div_lt_one (by exact_mod_cast (show 0 < (Finset.card Zs) by omega))).2 (by exact_mod_cast hZ0),
      (card_pos.1 (show 0 < (Finset.card Zs) by omega)).to_subtype,fun _ _ => ⟨hγ,⟨0⟩,fun _ _ => ⟨hq1,‹_›,fun _ => trivial⟩⟩⟩)
    (h st) (commit_once hk hZ hF hg o st hf)
  exact (a b).2
theorem example_binding {K:Type} [Field K] [Algebra B K] [Fintype K] (hB:Fintype.card B=2 ^ 32)
    (hF:finrank B F=4) (hn:(Finset.card Dom)=230685) (hK:finrank B K=4) (𝒮:Short B K (Fin 211) 73 211)
    (hc:𝒮.Classes) (hu:𝒮.Unpacked) (hs : ∀ l,#(𝒮.A l)=58040098 * 2 ^ 96) (f:Fin 211 × Fin 18→B[X]) :
    Pr (fun o => ¬ ∃ f',(∀ st,(honestOpen 23 ({ζ:F | IsGenerator B ζ}:Finset F) 413 1 729 3 𝒮.psi (1 / 2 ^ 125)
      (1 / 2 ^ 108) (fun x:Fin 13→Dom => Set.range x) f o st).RBR
      fun out => out.accept→ out.extracted=some f'∧Opens 23 st f') ∧
      ∀ st:Claim F (Fin 211),Opens 23 st f→Opens 23 st f')≤1 / 2 ^ 128:=by
  have:Nonempty Dom:=(card_pos.1 (by omega)).to_subtype
  have g:=gen_card (B:=B) (K:=F)
  rw [hB,hF] at g
  refine bound_is_committed (r:=174) rfl (fun ζ h => (mem_filter.1 h).2) (by omega)
    (fun o => (𝒮.gap o).mono (by omega)) (hF ▸ (Row.unpacked (Row.sound_all group0_ok _ List.mem_cons_self) hB
      (by simp [hn]) ∅ hK 𝒮 rfl (by norm_num) hc hu
      (by simp only [hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,le_refl])
      (by simp only [hs,prod_const,card_univ,Fintype.card_fin,le_refl])).mono (by norm_num [dy]) (by norm_num [dy]))
    (fun T hT => (Row.independent (Row.sound_all group0_ok _ List.mem_cons_self) (t:=13) (hn ▸ rfl) T hT).trans
      (by norm_num [dy])) (show 23 - 1 + 3 < #{ξ:F | IsGenerator B ξ} by omega) (by norm_num) (by norm_num)
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound Split IsGenerator)
variable {B K W ι Out St Or Wit Qs:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
  [Fintype ι] [Fintype Qs] {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)]
  [∀ o,Module B[X] (R' o)] [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)] {Dom:Finset B}
  {d As r r₀ c' e':ℕ} {x:Or→ι→B} {U:Or→ι→W→B} {𝒜:Finset K} {E:Ends W R'}
  {π:𝒜 × (W→K)→K→K→degreeLT B d→St→Proto Out} {ε₁ εγ₁ εγ₂ εq:ℝ≥0}
  {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom}
section
variable (h1 : ∀ a,NamesStaggered d (x a) (U a) 𝒜 As r r₀ c' e' ε₁ εγ₁ εγ₂) (hgap : ∀ o',Gap B (R' o') c')
  (hdim : ∀ o',finrank B (R' o')≤e') (hπ : ∀ o v γ₀ g₁ st,SoundFF d r₀ E Rd (Rel st) (π o v γ₀ g₁ st))
include h1 hgap hdim hπ
lemma commitStaggered_named:(commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).RBR fun p => ∃ φs,p.Named As φs Rd Rel:=by
  refine fun a => ⟨_,h1 a,fun o ho v => ⟨_,not_not.1 ho v,fun γ₀ hγ m => ?_⟩⟩
  obtain ⟨φs,hc,hφ⟩:=not_not.1 hγ m.1
  refine (Proto.rbr_bind _ _).2 ?_
  have key:(π o v γ₀ m.1 m.2).RBR fun o' => ∀ φ∈φs,nrm d φ≤r₀→E.ok o' →
      defect (E.ψ o') (E.v o') φ=0 → ∃ w∈Rd φ,Rel m.2 w:=by
    by_cases h : ∃ φ∈φs,nrm d φ≤r₀ ∧ ¬ ∃ w∈Rd φ,Rel m.2 w
    · obtain ⟨φ,h2,h3,h4⟩:=h
      refine (hπ o v γ₀ m.1 m.2 φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl:φ=φ':=Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ,h2,h3,h4⟩) _
  refine key.mono fun o' ho' => ⟨_,hφ (R' o') (hgap o') (hdim o') (E.ψ o') (E.v o'),fun γ hγ g =>
    ⟨φs,fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ,h4,h8,h9,h5,h6⟩:=not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ,h4,(hc φ h4).1,ho' φ h4 h8.1 hok h9,h5,h6⟩
theorem staggered_columns (hq:LastRound pts (As - 1) εq) :
    (commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).RBR fun p => p.Columns As Rd Rel εq pts :=
  (commitStaggered_named h1 hgap hdim hπ).mono fun _ ⟨_,h⟩ => h.columns hq
theorem staggered_knowledge (hq:LastRound pts (As - 1) εq) :
    ((commitStaggered d x U 𝒜 E π ε₁ εγ₁ εγ₂).bind (points As Rd εq pts)).Knowledge Rel :=
  (Proto.rbr_bind _ _).2 ((commitStaggered_named h1 hgap hdim hπ).mono fun _ ⟨_,h⟩ => (h.last hq).mono
    fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2)
end
theorem fold_dim {B₀ F I:Type} [Field B₀] [Field F] [Algebra B₀ B] [Algebra B₀ F] [Finite F] [Fintype I] {μ:ℕ}
    (σ:Split B₀ B I μ) (ζ:F):finrank B (FoldMod σ ζ)≤finrank B₀ F * μ:=by
  have:Module.Finite B₀ F := .of_finite
  have:=(AdjoinRoot.powerBasis (σ.aeval_ne (minpoly.ne_zero (IsIntegral.of_finite B₀ ζ)))).finrank
  refine (le_of_eq this).trans ?_
  rw [AdjoinRoot.powerBasis_dim,PolyMultLevels.natDegree_aeval,σ.deg]
  exact Nat.mul_le_mul_right _ (minpoly.natDegree_le ζ)
end ProjQuotientTest
end
section
namespace ProjQuotientTest
open PolyMultLevels (Prog Log Query)
variable {Col Lab Ctr Str Inp:Type}
def runX (tag:Inp→Query Col Lab Str) (H:Inp ⊕ Lab × Ctr→Lab) :
    Prog (Inp ⊕ Lab × Ctr) Lab→Log Col Lab (Ctr→Lab) Str→Log Col Lab (Ctr→Lab) Str
  | .stop,log => log
  | .ask (.inl x) next,log =>
      runX tag H (next (H (.inl x))) ((tag x,H (.inl x),fun c => H (.inr (H (.inl x),c))) :: log)
  | .ask (.inr p) next,log => runX tag H (next (H (.inr p))) log
end ProjQuotientTest
end
section
open Finset Function
open scoped Classical NNReal
namespace ProjQuotientTest
section
open PolyMultLevels
variable {Tr Str Col Lab Ctr Pos Inp:Type} [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited Col] {ε:ℝ}
  {path:Pos→List Bool} {G:(Pos→Col)→Tr→Prop} {start:Node Tr Str (Lab × (Ctr→Lab))}
  {tag:Inp→Query Col Lab Str}
lemma Pr_swap {A Ω:Type} [Fintype A] [Fintype Ω] (E:Ω→Prop) (f:Ω→A) (σ:A × Ω→A × Ω)
    (h:Injective σ):Pr E≤Pr fun c => E (σ c).2:=by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact (Pr_false fun H => isEmptyElim (f H)).trans_le (Pr_nonneg _)
  refine le_of_eq (Eq.trans ?_ (Pr_equiv (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 h))
    fun c => E c.2).symm)
  have:(Fintype.card A:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_prod]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ this]
def glue:(Inp→Lab) × (Lab→Ctr→Lab) ≃ (Inp ⊕ Lab × Ctr→Lab) where
  toFun w:=Sum.elim w.1 fun p => w.2 p.1 p.2
  invFun H:=(fun x => H (.inl x),fun l c => H (.inr (l,c)))
  left_inv _:=rfl
  right_inv H:=funext fun y => by cases y <;> rfl
lemma upd1 {Ext:Type} [Fintype Ext] (E:(Inp→Lab) × (Lab→Ext)→Prop) (x:Inp):Pr E ≤
    Pr fun c:(Lab × Ext) × (Inp→Lab) × (Lab→Ext) => E (update c.2.1 x c.1.1,update c.2.2 c.1.1 c.1.2) :=
  Pr_swap E (fun w => (w.1 x,w.2 (w.1 x))) (fun c => ((c.2.1 x,c.2.2 c.1.1),
    (update c.2.1 x c.1.1,update c.2.2 c.1.1 c.1.2))) (LeftInverse.injective (g:=fun c =>
      ((c.2.1 x,c.2.2 (c.2.1 x)),(update c.2.1 x c.1.1,update c.2.2 (c.2.1 x) c.1.2))) fun c => by simp)
lemma upd2 {Ext:Type} [Fintype Ext] (E:(Inp→Lab) × (Lab→Ext)→Prop) (l:Lab):Pr E ≤
    Pr fun c:Ext × (Inp→Lab) × (Lab→Ext) => E (c.2.1,update c.2.2 l c.1) :=
  Pr_swap E (fun w => w.2 l) (fun c => (c.2.2 l,(c.2.1,update c.2.2 l c.1))) (Involutive.injective fun c => by simp)
lemma run_safeX (hε:0≤ε) (hg:start.1.Ground ε start.2) (hG : ∀ U,start.1.RBR (G U))
    (adv:Prog (Inp ⊕ Lab × Ctr) Lab) : ∀ (n m:ℕ) (log:Log Col Lab (Ctr→Lab) Str) (seen:List Lab)
      (fix:(Inp→Lab) × (Lab→Ctr→Lab)→(Inp→Lab) × (Lab→Ctr→Lab)),adv.Bound n →
      log.length + seen.length≤m→Safe start path G log →
      (∀ x,(∀ w,(fix w).1 x=w.1 x) ∨ ∃ a,(tag x,a)∈log ∧ ∀ w,(fix w).1 x=a.1∧(fix w).2 a.1=a.2) →
      (∀ l,(∀ w,(fix w).2 l=w.2 l) ∨ ∃ e,(l∈seen ∨ ∃ q,(q,l,e)∈log) ∧ ∀ w,(fix w).2 l=e) →
      Pr (fun w => ¬ Safe start path G (runX tag (glue (fix w)) adv log)) ≤
        n * ε + (n * m + n ^ 2 / 2) * (3 / Fintype.card Lab):=by
  have hu:(0:ℝ)≤3 / Fintype.card Lab:=by positivity
  induction adv with
  | stop => exact fun n m log _ fix _ _ h _ _ => (Pr_false fun _ => not_not.2 h).trans_le (by positivity)
  | ask y next ih =>
    rintro (_ | n) m log seen fix hb hm h hf hl
    · exact hb.elim
    have h0:(0:ℝ)≤m * (3 / Fintype.card Lab):=by positivity
    have step:n * ε + (n * (m + 1:ℕ) + n ^ 2 / 2) * (3 / Fintype.card Lab) + (ε + m * (3 / Fintype.card Lab)) ≤
        (n + 1:ℕ) * ε + ((n + 1:ℕ) * m + (n + 1:ℕ) ^ 2 / 2) * (3 / Fintype.card Lab):=by
      push_cast; nlinarith
    rcases y with x | ⟨l,c⟩
    · have run : ∀ w a,(fix w).1 x=a.1→(fix w).2 a.1=a.2→ runX tag (glue (fix w)) (.ask (.inl x) next) log =
          runX tag (glue (fix w)) (next a.1) ((tag x,a) :: log):=fun w a e1 e2 => by
        show runX tag _ (next ((fix w).1 x)) ((tag x,(fix w).1 x,(fix w).2 ((fix w).1 x)) :: log)=_
        rw [e1,e2]
      rcases hf x with hx | ⟨a,ha,hx⟩
      · refine (upd1 _ x).trans
          ((Pr_prod_le (Bad:=fun a => ¬ Safe start path G ((tag x,a) :: log)∨a.1∈seen)
          (q:=n * ε + (n * (m + 1:ℕ) + n ^ 2 / 2) * (3 / Fintype.card Lab)) zero_le_one (by positivity)
          (fun _ _ => Pr_le_one _) fun a ha => ?_).trans ?_)
        · rw [not_or,not_not] at ha
          have e1 : ∀ w:(Inp→Lab) × (Lab→Ctr→Lab),(fix (update w.1 x a.1,update w.2 a.1 a.2)).1 x=a.1 :=
            fun w => by simp [hx]
          have e2 : ∀ w:(Inp→Lab) × (Lab→Ctr→Lab),(fix (update w.1 x a.1,update w.2 a.1 a.2)).2 a.1=a.2 :=
            fun w => by
              rcases hl a.1 with k | ⟨e,k | ⟨q,k⟩,k'⟩
              · simp [k]
              · exact (ha.2 k).elim
              · rw [k']
                exact congrArg (·.2.2) (ha.1.1 _ (List.mem_cons_of_mem _ k) _ List.mem_cons_self rfl)
          simp only [fun w => run _ a (e1 w) (e2 w)]
          refine ih a.1 n _ _ seen (fun w => fix (update w.1 x a.1,update w.2 a.1 a.2)) (hb a.1)
            (by rw [List.length_cons]; omega) ha.1 (fun y => ?_) fun l => ?_
          · rcases hf y with hy | ⟨b,hb,hy⟩
            · by_cases e:y=x
              · exact Or.inr ⟨a,e ▸ List.mem_cons_self,fun w => ⟨e ▸ e1 w,e2 w⟩⟩
              · exact Or.inl fun H => by simp [hy,e]
            · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,fun H => hy _⟩
          · rcases hl l with hy | ⟨b,hb,hy⟩
            · by_cases e:l=a.1
              · exact Or.inr ⟨a.2,.inr ⟨tag x,by rw [e]; exact List.mem_cons_self⟩,fun w => e ▸ e2 w⟩
              · exact Or.inl fun H => by simp [hy,e]
            · exact Or.inr ⟨b,hb.imp_right fun ⟨q,k⟩ => ⟨q,List.mem_cons_of_mem _ k⟩,fun H => hy _⟩
        · have k1:=h.fresh hε hg hG (tag x)
          have k2:Pr (fun a:Lab × (Ctr→Lab) => a.1∈seen)≤seen.length * (3 / Fintype.card Lab):=by
            refine (Pr_fst fun l => l∈seen).trans ?_
            rw [mul_div_assoc',mul_comm]
            exact_mod_cast Pr_le_of_card (n:=3 * seen.length) ((card_le_card fun l hl => by
              simpa using hl).trans ((List.toFinset_card_le seen).trans (by omega)))
          have k3:=Pr_or_le (fun a => ¬ Safe start path G ((tag x,a) :: log)) fun a => a.1∈seen
          have k4:=mul_le_mul_of_nonneg_right (show (log.length + seen.length:ℝ)≤m by exact_mod_cast hm) hu
          linarith
      · simp only [fun w => run w a (hx w).1 (hx w).2]
        exact (ih a.1 n (m + 1) _ seen fix (hb a.1) (by rw [List.length_cons]; omega) (h.again ha)
          (fun y => (hf y).imp_right fun ⟨b,hb,hy⟩ => ⟨b,List.mem_cons_of_mem _ hb,hy⟩)
          fun l => (hl l).imp_right fun ⟨b,hb,hy⟩ =>
            ⟨b,hb.imp_right fun ⟨q,k⟩ => ⟨q,List.mem_cons_of_mem _ k⟩,hy⟩).trans (by linarith)
    · have run : ∀ w e,(fix w).2 l=e→ runX tag (glue (fix w)) (.ask (.inr (l,c)) next) log =
          runX tag (glue (fix w)) (next (e c)) log:=fun w a e1 => e1 ▸ rfl
      rcases hl l with hx | ⟨a,ha,hx⟩
      · refine (upd2 _ l).trans ((Pr_prod_le'
          (q:=n * ε + (n * (m + 1:ℕ) + n ^ 2 / 2) * (3 / Fintype.card Lab)) (by positivity)
          fun a => ?_).trans (by linarith))
        have e2 : ∀ w:(Inp→Lab) × (Lab→Ctr→Lab),(fix (w.1,update w.2 l a)).2 l=a:=fun w => by simp [hx]
        simp only [fun w => run _ a (e2 w)]
        refine ih (a c) n _ _ (l :: seen) (fun w => fix (w.1,update w.2 l a)) (hb _)
          (by rw [List.length_cons]; omega) h (fun y => (hf y).imp (fun k w => k _) fun ⟨b,hb,hy⟩ =>
            ⟨b,hb,fun w => hy _⟩) fun l' => ?_
        rcases hl l' with hy | ⟨b,hb,hy⟩
        · by_cases e:l'=l
          · exact Or.inr ⟨a,.inl (e ▸ List.mem_cons_self),fun w => e ▸ e2 w⟩
          · exact Or.inl fun H => by simp [hy,e]
        · exact Or.inr ⟨b,hb.imp_left (List.mem_cons_of_mem _),fun H => hy _⟩
      · simp only [fun w => run w a (hx w)]
        exact (ih (a c) n (m + 1) _ seen fix (hb _) (by omega) h hf hl).trans (by linarith)
theorem oracle_knowledgeX {reads:Tr→Set Pos} {acc:Tr→(Pos→Col)→Prop}
    {good:(Pos→Col)→Tr→Prop} (hε:0≤ε) (hg:start.1.Ground ε start.2)
    (loc : ∀ tr U U',(∀ x∈reads tr,U x=U' x)→acc tr U→acc tr U')
    (h : ∀ U,start.1.RBR fun tr => acc tr U→good U tr) {n:ℕ} {adv:Prog (Inp ⊕ Lab × Ctr) Lab}
    (hb:adv.Bound n) :
    Pr (fun H:Inp ⊕ Lab × Ctr→Lab => ∃ root tr,Accepts (runX tag H adv []) start path reads acc root tr ∧
      ¬ good (descent (runX tag H adv []) path root) tr)≤n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=by
  have:=run_safeX (path:=path) (tag:=tag) hε hg h adv n 0 [] [] id hb le_rfl ⟨by simp [Distinct],
    fun _ _ _ _ hc => by simpa [targets] using chain_root hc⟩ (fun _ => Or.inl fun _ => rfl)
    fun _ => Or.inl fun _ => rfl
  rw [← Pr_equiv glue]
  refine le_trans ?_ (this.trans_eq (by simp; ring))
  apply Pr_mono
  rintro H ⟨root,tr,⟨⟨i,l,h1⟩,cols,h2,h3⟩,hn⟩ ⟨hu,hc⟩
  refine hn (hc _ _ _ _ h1 (loc tr _ _ (fun x hx => ?_) h3))
  have : ∃ c,Path (runX tag (glue H) adv []) 0 root (path x) c:=⟨_,h2 x hx⟩
  rw [id,descent,dite_eq_left this]
  exact path_unique hu (h2 x hx) this.choose_spec rfl
end
open Polynomial Module
open PolyMultLevels (Pr Proto Query Prog Accepts descent)
variable {B W Ω Out St Wit Qs:Type} [Field B] [Fintype B] [Fintype W] [Fintype Ω] [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
  {d s As:ℕ} {O:Finset W} {ψ : ∀ o,W→R o} {E:Ends W R'} {π : ∀ o,R o→St→Proto Out}
  {ε₁ εγ εq:ℝ≥0} {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom}
theorem compiled_knowledge_oracleX {Lab Ctr Str Inp:Type} [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B]
    (h:((commit d s O (fun _:Dom→W→B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε:ℝ}
    (fmt:(clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × (Ctr→Lab))) (hε:Proto.Ground ε _ fmt)
    (path:Dom→List Bool) (tag:Inp→Query (W→B) Lab Str) {n:ℕ} {adv:Prog (Inp ⊕ Lab × Ctr) Lab}
    (hn:adv.Bound n) :
    Pr (fun H:Inp ⊕ Lab × Ctr→Lab =>
      let log:=runX tag H adv []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w∈(state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w)≤n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=by
  refine oracle_knowledgeX (start:=⟨_,fmt⟩) (good:=fun U tr =>
    ∃ w∈(state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).extract As Rd,Rel tr.st w) ?_ hε ?_ ?_ hn
  · obtain ⟨⟨γ,h,-⟩,-⟩:=hε
    exact le_trans (by positivity) h
  · refine fun tr U U' e ha => ⟨ha.1,fun a hx => ?_⟩
    obtain ⟨c,c1,c2,c3⟩:=ha.2 a hx
    obtain rfl:c=a:=Subtype.ext c3
    have c4:=(mem_filter.1 c2).2
    refine ⟨c,c1,mem_filter.2 ⟨mem_univ _,?_⟩,rfl⟩
    simpa only [Agrees,word,e c hx] using c4
  · intro U
    obtain ⟨bad,b1,b2⟩:=h U
    refine ⟨bad,b1,fun o ho m => (Proto.rbr_bind _ _).2 ?_⟩
    have:=(Proto.rbr_bind (π o m.1 m.2) _).1 ((Proto.rbr_bind _ _).1 (b2 o ho m))
    exact this
end ProjQuotientTest
end
section
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
section
variable {F ι R K:Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K] [Algebra F K]
def satu (P:Submodule F[X] (PG F R)):Submodule F (PG F R) where
  carrier:={c | ∃ f:F[X],f≠0∧f • c∈P}
  zero_mem':=⟨1,one_ne_zero,by simp⟩
  add_mem':=fun ⟨f,a,b⟩ ⟨g,c,d⟩ => ⟨f * g,mul_ne_zero a c,by
    rw [smul_add]
    exact add_mem (by rw [mul_comm,mul_smul]; exact P.smul_mem _ b) (by rw [mul_smul]; exact P.smul_mem _ d)⟩
  smul_mem':=fun s _ ⟨f,a,b⟩ => ⟨f,a,by rw [smul_comm]; exact P.smul_of_tower_mem s b⟩
noncomputable def det3 (a b c:PG F R) (i k:R):F[X] :=
  c.1 * (a.2 i * b.2 k - a.2 k * b.2 i) - c.2 k * cross a b i + c.2 i * cross a b k
noncomputable def evx (F R:Type) [Field F] [Algebra F K] (ξ:K):PG F R →ₗ[F] K × (R→K) where
  toFun π:=(aeval ξ π.1,fun i => aeval ξ (π.2 i))
  map_add' a b:=by ext <;> simp
  map_smul' c a:=by ext <;> simp
lemma evx_smul (ξ:K) (f:F[X]) (a:PG F R):evx F R ξ (f • a)=aeval ξ f • evx F R ξ a:=by
  ext <;> simp [evx]
def Lw (κ j:ℕ):Submodule F (PG F R) where
  carrier:={a | (∀ n,j≤n + κ→a.1.coeff n=0) ∧ ∀ i n,j≤n→(a.2 i).coeff n=0}
  zero_mem':=by simp
  add_mem':=fun ha hb => ⟨fun n h => by simp [ha.1 n h,hb.1 n h],fun i n h => by simp [ha.2 i n h,hb.2 i n h]⟩
  smul_mem':=fun c a ha => ⟨fun n h => by simp [ha.1 n h],fun i n h => by simp [ha.2 i n h]⟩
structure PB (κ ω:ℕ) (e1 e2:PG F R) (N1 N2:ℕ):Prop where
  sum:N1 + N2=ω + κ
  m1:e1∈Lw κ (N1 + 1)
  m2:e2∈Lw κ (N2 + 1)
  pd : ∀ (c1 c2:F[X]) j,c1 • e1 + c2 • e2∈Lw κ j →
    (∀ n,j≤n + N1→c1.coeff n=0) ∧ ∀ n,j≤n + N2→c2.coeff n=0
  sat:satu (Submodule.span F[X] {e1,e2})≤(Submodule.span F[X] {e1,e2}).restrictScalars F
  p:e1.1≠0∨e2.1≠0
def IsPl (κ ω:ℕ) (P:Submodule F[X] (PG F R)):Prop :=
  ∃ e1 e2 N1 N2,PB κ ω e1 e2 N1 N2∧P=Submodule.span F[X] {e1,e2}
def OnP (x:ι→F) (v:ι→R→F) (P:Submodule F[X] (PG F R)) (s:ι):Prop :=
  ∃ a∈P,a.1.eval (x s)=1 ∧ ∀ i,(a.2 i).eval (x s)=v s i
variable [Fintype K]
lemma evx_zero {ξ:K} {a:PG F R} (h:evx F R ξ a=0) : ∃ u,minpoly F ξ • u=a:=by
  obtain ⟨p,hp⟩:=minpoly.dvd F ξ (p:=a.1) (congrArg Prod.fst h)
  choose g hg using fun i => minpoly.dvd F ξ (p:=a.2 i) (congrFun (congrArg Prod.snd h) i)
  exact ⟨(p,g),Prod.ext hp.symm (funext fun i => (hg i).symm)⟩
end
end SampledLists
open Polynomial Finset Module Submodule
namespace SampledLists
open PinProtocolCounts
variable {F ι R:Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {κ ω j N N1 N2:ℕ} {a e1 e2 π π':PG F R} {P P':Submodule F[X] (PG F R)} {x:ι→F} {v:ι→R→F}
noncomputable def emb (κ:ℕ) (a:PG F R):Option R→F[X]:=fun o => o.elim (X ^ κ * a.1) a.2
lemma emb_smul (f:F[X]) (o):emb κ (f • a) o=f * emb κ a o:=by cases o <;> simp [emb,mul_left_comm]
lemma xp_iff {f:F[X]}:(∀ n,j≤n→(X ^ N * f).coeff n=0) ↔ ∀ n,j≤n + N→f.coeff n=0 :=
  ⟨fun h n e => by simpa using h _ e,fun h n e => by
    rw [coeff_X_pow_mul']; split_ifs with c; exacts [h _ (by omega),rfl]⟩
lemma mem_Lw:a∈Lw κ j ↔ ∀ o n,j≤n→(emb κ a o).coeff n=0 :=
  (and_congr_left' xp_iff.symm).trans (Option.forall (p:=fun o => ∀ n,j≤n→(emb κ a o).coeff n=0)).symm
noncomputable def ld (κ j:ℕ):PG F R →ₗ[F] Option R→F where
  toFun a o:=(emb κ a o).coeff j
  map_add' a b:=by funext o; cases o <;> simp [emb,mul_add]
  map_smul' c a:=by funext o; cases o <;> simp [emb]
lemma Lw_mono {i} (h:i≤j):(Lw κ i:Submodule F (PG F R))≤Lw κ j:=fun _ a =>
  ⟨fun n e => a.1 n (by omega),fun r n e => a.2 r n (by omega)⟩
lemma ld_zero (h:a∈Lw κ (j + 1)) (e:ld κ j a=0):a∈Lw κ j:=mem_Lw.2 fun o n c =>
  c.eq_or_lt.elim (fun z => z ▸ congrFun e o) (mem_Lw.1 h o n)
lemma ld_of (h:a∈Lw κ j) {n} (e:j≤n):ld κ n a=0:=funext fun o => mem_Lw.1 h o n e
lemma Lw_zero (h:a∈Lw κ 0):a=0 :=
  Prod.ext (Polynomial.ext fun n => h.1 n (Nat.zero_le _)) (funext fun i => Polynomial.ext fun n => h.2 i n n.zero_le)
lemma Lw_nrm (a:PG F R):a∈Lw κ (κ + nrm κ a + 1) :=
  have:=nrm_le.1 (le_refl (nrm κ a))
  ⟨fun n e => coeff_eq_zero_of_natDegree_lt (by omega),
    fun i n e => coeff_eq_zero_of_natDegree_lt (by have:=this.2 i; omega)⟩
lemma deg_lt {f:F[X]} (f0:f≠0) (h : ∀ n,j≤n + N→f.coeff n=0):f.natDegree + N < j :=
  lt_of_not_ge fun e => f0 (leadingCoeff_eq_zero.1 (h _ e))
lemma emb_deg (h:a∈Lw κ (N + 1)) (o):(emb κ a o).natDegree≤N :=
  natDegree_le_iff_coeff_eq_zero.2 (mem_Lw.1 h o)
lemma Lw_smul (h:a∈Lw κ (N + 1)) {f:F[X]} (hf : ∀ n,j≤n + N→f.coeff n=0):f • a∈Lw κ j:=by
  by_cases f0:f=0
  · simp [f0]
  refine mem_Lw.2 fun o n e => ?_
  have:=deg_lt f0 hf; have:=emb_deg h o
  rw [emb_smul]; exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
lemma ld_smul (h:a∈Lw κ (N + 1)) {f:F[X]} (hf : ∀ n,j + 1≤n + N→f.coeff n=0) :
    ld κ j (f • a)=(X ^ N * f).coeff j • ld κ N a:=by
  by_cases f0:f=0
  · simp [f0]
  have:=deg_lt f0 hf
  obtain ⟨k,rfl⟩ : ∃ k,j=k + N:=⟨j - N,by omega⟩
  funext o
  show (emb κ (f • a) o).coeff _=_
  rw [emb_smul,coeff_X_pow_mul]
  exact coeff_mul_add_eq_of_natDegree_le (by omega) (emb_deg h o)
lemma xp_c {s:F} (h:N≤j∨s=0):(∀ n,j + 1≤n + N→(C s * X ^ (j - N)).coeff n=0) ∧
    (X ^ N * (C s * X ^ (j - N))).coeff j=s:=by
  rcases h with h | rfl
  · exact ⟨fun n e => by rw [coeff_C_mul_X_pow,ite_eq_right (by omega)],
      by rw [coeff_X_pow_mul',ite_eq_left h]; simp⟩
  · simp
lemma pd_of (m1:e1∈Lw κ (N1 + 1)) (m2:e2∈Lw κ (N2 + 1))
    (h : ∀ s t:F,s • ld κ N1 e1 + t • ld κ N2 e2=0→s=0∧t=0) (c1 c2:F[X]) (j)
    (e:c1 • e1 + c2 • e2∈Lw κ j) :
    (∀ n,j≤n + N1→c1.coeff n=0) ∧ ∀ n,j≤n + N2→c2.coeff n=0:=by
  rw [← xp_iff,← xp_iff]
  obtain ⟨M,hM⟩ : ∃ M,M=max (X ^ N1 * c1).natDegree (X ^ N2 * c2).natDegree:=⟨_,rfl⟩
  by_cases c:j≤M
  swap
  · exact ⟨fun n _ => coeff_eq_zero_of_natDegree_lt (by omega),fun n _ => coeff_eq_zero_of_natDegree_lt (by omega)⟩
  have:=ld_of e c
  rw [map_add,ld_smul m1 (xp_iff.1 fun n _ => coeff_eq_zero_of_natDegree_lt (by omega)),
    ld_smul m2 (xp_iff.1 fun n _ => coeff_eq_zero_of_natDegree_lt (by omega))] at this
  obtain ⟨s,t⟩:=h _ _ this
  generalize X ^ N1 * c1=u at *
  generalize X ^ N2 * c2=w at *
  have a:M=u.natDegree→u=0:=fun z => leadingCoeff_eq_zero.1 (by rwa [z] at s)
  have b:M=w.natDegree→w=0:=fun z => leadingCoeff_eq_zero.1 (by rwa [z] at t)
  rcases le_total u.natDegree w.natDegree with k | k
  · obtain rfl:=b (by omega)
    obtain rfl:=a (by simp at hM; omega)
    simp
  · obtain rfl:=a (by omega)
    obtain rfl:=b (by simp at hM; omega)
    simp
noncomputable def satX (P:Submodule F[X] (PG F R)):Submodule F[X] (PG F R) where
  carrier:=satu P
  zero_mem':=(satu P).zero_mem
  add_mem':=(satu P).add_mem
  smul_mem':=fun s _ ⟨f,a,b⟩ => ⟨f,a,by rw [smul_comm]; exact P.smul_mem s b⟩
lemma le_satX:P≤satX P:=fun _ h => ⟨1,one_ne_zero,by simpa⟩
lemma satX_le (h:P≤satX P'):satX P≤satX P':=fun _ ⟨f,a,b⟩ =>
  let ⟨g,c,d⟩:=h b; ⟨g * f,mul_ne_zero c a,by rwa [mul_smul]⟩
lemma sp1:e1∈span F[X] {e1,e2}:=subset_span (by simp)
lemma sp2:e2∈span F[X] {e1,e2}:=subset_span (by simp)
lemma pair_le (h1:e1∈P) (h2:e2∈P):span F[X] {e1,e2}≤P :=
  span_le.2 (by rintro _ (rfl | rfl) <;> assumption)
lemma sat_swap (ind : ∀ c1 c2:F[X],c1 • e1 + c2 • e2=0→c1=0∧c2=0)
    (h1:e1∈satX (span F[X] {π,π'})) (h2:e2∈satX (span F[X] {π,π'})) :
    span F[X] {π,π'}≤satX (span F[X] {e1,e2}):=by
  obtain ⟨f1,z1,h1⟩:=h1
  obtain ⟨f2,z2,h2⟩:=h2
  obtain ⟨a,b,h1⟩:=mem_span_pair.1 h1
  obtain ⟨c,d,h2⟩:=mem_span_pair.1 h2
  have k1:(d * f1) • e1 + (-b * f2) • e2=(a * d - b * c) • π:=by
    rw [mul_smul,mul_smul,← h1,← h2]; module
  have k2:(-c * f1) • e1 + (a * f2) • e2=(a * d - b * c) • π':=by
    rw [mul_smul,mul_smul,← h1,← h2]; module
  have d0:a * d - b * c≠0:=fun z => by
    rw [z,zero_smul] at k1 k2
    have p:=(mul_eq_zero.1 (ind _ _ k1).2).resolve_right z2
    have q:=(mul_eq_zero.1 (ind _ _ k2).2).resolve_right z2
    exact z1 (ind f1 0 (by rw [← h1,q,neg_eq_zero.1 p]; simp)).1
  exact pair_le ⟨_,d0,mem_span_pair.2 ⟨_,_,k1⟩⟩ ⟨_,d0,mem_span_pair.2 ⟨_,_,k2⟩⟩
lemma ind_of (pd : ∀ (c1 c2:F[X]) j,c1 • e1 + c2 • e2∈Lw κ j →
    (∀ n,j≤n + N1→c1.coeff n=0) ∧ ∀ n,j≤n + N2→c2.coeff n=0) (c1 c2:F[X])
    (h:c1 • e1 + c2 • e2=0):c1=0∧c2=0 :=
  (pd c1 c2 0 (h ▸ zero_mem _)).imp (fun a => Polynomial.ext fun n => a n (Nat.zero_le _))
    fun a => Polynomial.ext fun n => a n (Nat.zero_le _)
theorem pl_ex (p0:π.1≠0) (cr:cross π π'≠0) : ∃ ω P,IsPl κ ω P∧π∈P∧π'∈P ∧
    ∀ a∈P,a∈satu (span F[X] {π,π'}):=by
  classical
  set S:=satX (span F[X] {π,π'})
  have mn : ∀ Q:PG F R→Prop,(∃ a,Q a) → ∃ e N,Q e∧e∈Lw κ (N + 1) ∧
      ∀ a j,Q a→a∈Lw κ (j + 1)→N≤j:=fun Q ⟨a,h⟩ =>
    have ex : ∃ N,∃ e,Q e∧e∈Lw κ (N + 1):=⟨_,a,h,Lw_nrm a⟩
    let ⟨e,b,c⟩:=Nat.find_spec ex
    ⟨e,_,b,c,fun a _ p q => Nat.find_min' ex ⟨a,p,q⟩⟩
  obtain ⟨e1,N1,⟨s1,z1⟩,m1,l1⟩:=mn (fun a => a∈S∧a≠0) ⟨π,le_satX sp1,fun e => p0 (by simp [e])⟩
  obtain ⟨e2,N2,⟨s2,z2⟩,m2,l2⟩:=mn (fun a => a∈S∧a∉satX (span F[X] {e1})) (by
    by_contra! n
    obtain ⟨f,f0,h⟩:=n π (le_satX sp1)
    obtain ⟨g,g0,h'⟩:=n π' (le_satX sp2)
    obtain ⟨c,h⟩:=mem_span_singleton.1 h
    obtain ⟨d,h'⟩:=mem_span_singleton.1 h'
    refine cr (funext fun i => mul_left_cancel₀ (mul_ne_zero f0 g0) ?_)
    have a1:c * e1.1=f * π.1:=congrArg Prod.fst h
    have a2:c * e1.2 i=f * π.2 i:=congrFun (congrArg Prod.snd h) i
    have a3:d * e1.1=g * π'.1:=congrArg Prod.fst h'
    have a4:d * e1.2 i=g * π'.2 i:=congrFun (congrArg Prod.snd h') i
    simp only [cross,Pi.zero_apply]
    linear_combination (g * π'.2 i) * a1 - (g * π'.1) * a2 - (c * e1.2 i) * a3 + (c * e1.1) * a4)
  have o:N1≤N2:=l1 _ _ ⟨s2,fun e => z2 (e ▸ zero_mem _)⟩ m2
  have low : ∀ {Q:PG F R→Prop} {N a},(∀ a j,Q a→a∈Lw κ (j + 1)→N≤j)→Q a→a∈Lw κ N→a=0:=by
    intro Q N a l p q
    rcases N with _ | N
    · exact Lw_zero q
    · exact absurd (l a N p q) (by omega)
  have pd:=pd_of m1 m2 fun s t e => by
    have t0:t=0:=by
      by_contra t0
      have u:=xp_c (s:=s) (.inl o)
      have w:=xp_c (s:=t) (.inl (le_refl N2))
      have n:(C s * X ^ (N2 - N1)) • e1 + (C t * X ^ (N2 - N2)) • e2∉satX (span F[X] {e1}):=fun k =>
        z2 (satX_le le_rfl ⟨C t * X ^ (N2 - N2),by simpa,(Submodule.add_mem_iff_right _
          (smul_mem _ _ (le_satX (mem_span_singleton_self _)))).1 k⟩)
      exact n (low l2 ⟨add_mem (S.smul_mem _ s1) (S.smul_mem _ s2),n⟩ (ld_zero (add_mem (Lw_smul m1 u.1)
        (Lw_smul m2 w.1)) (by rw [map_add,ld_smul m1 u.1,ld_smul m2 w.1,u.2,w.2,e])) ▸ zero_mem _)
    rw [t0,zero_smul,add_zero,smul_eq_zero] at e
    exact ⟨e.resolve_right fun z => z1 (low l1 ⟨s1,z1⟩ (ld_zero m1 z)),t0⟩
  have sat : ∀ j,∀ a∈satX (span F[X] {e1,e2}),a∈Lw κ j→a∈span F[X] {e1,e2}:=by
    intro j
    induction j with
    | zero => exact fun a _ h => Lw_zero h ▸ zero_mem _
    | succ j ih =>
      intro a ha h
      by_cases a0:a=0
      · exact a0 ▸ zero_mem _
      have aS:a∈S:=satX_le (pair_le s1 s2) ha
      obtain ⟨f,f0,k⟩:=id ha
      obtain ⟨c1,c2,k⟩:=mem_span_pair.1 k
      have hf : ∀ n,f.natDegree + j + 1≤n + j→f.coeff n=0:=fun n e =>
        coeff_eq_zero_of_natDegree_lt (by omega)
      obtain ⟨b1,b2⟩:=pd c1 c2 _ (k ▸ Lw_smul h hf)
      have e:=congrArg (ld κ (f.natDegree + j)) k
      rw [map_add,ld_smul m1 b1,ld_smul m2 b2,ld_smul h hf,coeff_X_pow_mul] at e
      have u:=xp_c (s:=(X ^ N1 * c1).coeff (f.natDegree + j)) (.inl (l1 _ _ ⟨aS,a0⟩ h))
      have w:=xp_c (s:=(X ^ N2 * c2).coeff (f.natDegree + j)) (N:=N2) (j:=j) (by
        by_cases z:c2=0
        · simp [z]
        refine .inl (l2 _ _ ⟨aS,fun n => z2 (satX_le le_rfl ⟨c2,z,?_⟩)⟩ h)
        exact (Submodule.add_mem_iff_right _ (smul_mem _ c1 (le_satX (mem_span_singleton_self _)))).1 (k ▸ smul_mem _ f n))
      have m:=add_mem (smul_mem _ (C ((X ^ N1 * c1).coeff (f.natDegree + j)) * X ^ (j - N1)) sp1)
        (smul_mem (span F[X] {e1,e2}) (C ((X ^ N2 * c2).coeff (f.natDegree + j)) * X ^ (j - N2)) sp2)
      have:=ih _ (sub_mem (smul_of_tower_mem _ (f.coeff f.natDegree) ha) (le_satX m))
        (ld_zero (sub_mem (smul_mem _ _ h) (add_mem (Lw_smul m1 u.1) (Lw_smul m2 w.1))) (by
          rw [map_sub,map_add,ld_smul m1 u.1,ld_smul m2 w.1,u.2,w.2,map_smul,e,sub_self]))
      have:=smul_of_tower_mem _ (f.coeff f.natDegree)⁻¹ (add_mem this m)
      rwa [sub_add_cancel,inv_smul_smul₀ (show f.coeff f.natDegree≠0 from leadingCoeff_ne_zero.2 f0)] at this
  have sw:=fun a h => sat _ a (sat_swap (ind_of pd) s1 s2 h) (Lw_nrm a)
  have p:e1.1≠0∨e2.1≠0:=by
    obtain ⟨c,d,h⟩:=mem_span_pair.1 (sw π sp1)
    by_contra! n
    exact p0 (by rw [← h]; simp [n])
  have:κ≤N1 + N2:=p.elim (fun h => by have:=deg_lt h m1.1; omega) fun h => by have:=deg_lt h m2.1; omega
  exact ⟨N1 + N2 - κ,_,⟨e1,e2,N1,N2,⟨by omega,m1,m2,pd,fun a h => sat _ a h (Lw_nrm a),p⟩,rfl⟩,
    sw π sp1,sw π' sp2,pair_le s1 s2⟩
lemma PB.symm (B:PB κ ω e1 e2 N1 N2):PB κ ω e2 e1 N2 N1 :=
  ⟨by have:=B.sum; omega,B.m2,B.m1,fun c1 c2 j h => (B.pd c2 c1 j (by rwa [add_comm])).symm,
    by rw [Set.pair_comm]; exact B.sat,B.p.symm⟩
lemma PB.dvd (B:PB κ ω e1 e2 N1 N2) {M c1 c2:F[X]} (M0:M≠0) (h:M • a=c1 • e1 + c2 • e2) :
    M∣c1∧M∣c2:=by
  obtain ⟨d1,d2,rfl⟩:=mem_span_pair.1 (B.sat ⟨M,M0,mem_span_pair.2 ⟨_,_,h.symm⟩⟩)
  have:=ind_of B.pd (c1 - M * d1) (c2 - M * d2) (by rw [← sub_eq_zero.2 h.symm]; module)
  exact ⟨⟨_,sub_eq_zero.1 this.1⟩,_,sub_eq_zero.1 this.2⟩
theorem PB.ev {K:Type} [Field K] [Algebra F K] [Fintype K] (B:PB κ ω e1 e2 N1 N2) {ξ:K} (c1 c2:F[X])
    (h:evx F R ξ (c1 • e1 + c2 • e2)=0):aeval ξ c1=0∧aeval ξ c2=0:=by
  have:Module.Finite F K:=Module.Finite.of_finite
  obtain ⟨u,e⟩:=evx_zero h
  obtain ⟨⟨d1,rfl⟩,d2,rfl⟩:=B.dvd (minpoly.ne_zero (.of_finite F ξ)) e
  simp
lemma fit_p (r:Red π) {s} (h:s∈Ag x v π):π.1.eval (x s)≠0:=fun z => by
  obtain ⟨-,a,b,e⟩:=r
  have:=congrArg (eval (x s)) e
  simp [eval_finsetSum,← mem_Ag.1 h,z] at this
lemma card_le_deg {S:Finset ι} (hS:Tr x S) {f:F[X]} (f0:f≠0) (h : ∀ s∈S,f.eval (x s)=0) :
    S.card≤f.natDegree:=(Z_deg (x:=x)).ge.trans (natDegree_le_of_dvd (Z_dvd hS h) f0)
theorem common_points_le (H:IsPl κ ω P) (h:π∈P) (h':π'∈P) (r:Red π) (_:Red π') (cr:cross π π'≠0)
    {S:Finset ι} (hS:Tr x S) (s1:S ⊆ Ag x v π) (s2:S ⊆ Ag x v π') :
    S.card + ω≤κ + nrm κ π + nrm κ π':=by
  obtain ⟨e1,e2,N1,N2,B,rfl⟩:=H
  obtain ⟨c1,c2,e⟩:=mem_span_pair.1 h
  obtain ⟨d1,d2,e'⟩:=mem_span_pair.1 h'
  obtain ⟨a1,a2⟩:=B.pd _ _ _ (e ▸ Lw_nrm π)
  obtain ⟨b1,b2⟩:=B.pd _ _ _ (e' ▸ Lw_nrm π')
  rw [e] at a1 a2
  rw [e'] at b1 b2
  have k0:c1 * d2 - c2 * d1≠0:=fun z => cr (funext fun i => by
    rw [← e,← e']
    simp only [cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply]
    linear_combination (e1.2 i * e2.1 - e2.2 i * e1.1) * z)
  have k1:=card_le_deg hS k0 fun s hs => by
    have:=B.ev (ξ:=x s) (π'.1 * c1 - π.1 * d1) (π'.1 * c2 - π.1 * d2) (by
      rw [show _ + _=π'.1 • π - π.1 • π' by
        generalize π.1=p,π'.1=p'; rw [← e,← e']; module]
      ext i <;> simp [evx,← mem_Ag.1 (s1 hs),← mem_Ag.1 (s2 hs)] <;> ring)
    simp only [coe_aeval_eq_eval,eval_sub,eval_mul] at this ⊢
    refine mul_left_cancel₀ (fit_p r (s1 hs)) ?_
    linear_combination (c2.eval (x s)) * this.1 - (c1.eval (x s)) * this.2
  have k2 : ∀ {f g:F[X]} {i j M M':ℕ},(∀ n,i + 1≤n + M→f.coeff n=0)→(∀ n,j + 1≤n + M'→g.coeff n=0) →
      ∀ n,i + j + 1≤n + (M + M')→(f * g).coeff n=0:=fun {f g _ _ _ _} p q n c => by
    by_cases f0:f=0; · simp [f0]
    by_cases g0:g=0; · simp [g0]
    have:=deg_lt f0 p; have:=deg_lt g0 q
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have:=deg_lt (j:=κ + nrm κ π + (κ + nrm κ π') + 1) (N:=N1 + N2) k0 fun n c => by rw [coeff_sub,k2 a1 b2 n c,k2 a2 b1 n (by omega),sub_zero]
  have:=B.sum
  omega
lemma det3_ne {b c:PG F R} (p0:a.1≠0) (ab:cross a b≠0) (h:c∉satu (span F[X] {a,b})) :
    ∃ i k,det3 a b c i k≠0:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.1 ab
  by_contra! z
  refine h ⟨a.1 * cross a b i,mul_ne_zero p0 hi,mem_span_pair.2
    ⟨cross a b i * c.1 - cross a c i * b.1,a.1 * cross a c i,Prod.ext ?_ (funext fun k => ?_)⟩⟩
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]; ring
  · have:=z i k
    simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cross,det3] at this ⊢
    linear_combination a.1 * this
lemma det3_deg {b c:PG F R} {N3:ℕ} (h1:a∈Lw κ (N1 + 1)) (h2:b∈Lw κ (N2 + 1)) (h3:c∈Lw κ (N3 + 1))
    {i k} (h:det3 a b c i k≠0):(det3 a b c i k).natDegree + κ≤N1 + N2 + N3:=by
  have t : ∀ o1 o2 o3,(emb κ a o1 * emb κ b o2 * emb κ c o3).natDegree≤N1 + N2 + N3:=fun _ _ _ =>
    natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add (emb_deg h1 _) (emb_deg h2 _)))
      (emb_deg h3 _))
  have s:=fun {f g:F[X]} (p:f.natDegree≤N1 + N2 + N3) (q:g.natDegree≤N1 + N2 + N3) =>
    (natDegree_sub_le f g).trans (max_le p q)
  rw [← natDegree_X_pow_mul _ h]
  convert s (s (s (t (some i) (some k) none) (t (some k) (some i) none)) (s (t (some i) none (some k))
    (t none (some i) (some k)))) (s (t none (some k) (some i)) (t (some k) none (some i))) using 2
  simp only [emb,det3,cross,Option.elim]; ring
lemma IsPl.basis (H:IsPl κ ω P) (h:π∈P) (r:Red π) : ∃ ν,P=span F[X] {π,ν}∧satX P≤P ∧
    (∀ c1 c2:F[X],c1 • π + c2 • ν=0→c1=0∧c2=0) ∧ ∃ c b:F[X],c≠0 ∧ ∃ N,
      c • ν + b • π∈Lw κ (N + 1)∧N + nrm κ π≤c.natDegree + ω:=by
  obtain ⟨e1,e2,N1,N2,B,rfl⟩:=H
  obtain ⟨c1,c2,e⟩:=mem_span_pair.1 h
  wlog k:c1≠0∧κ + nrm κ π≤c1.natDegree + N1 generalizing e1 e2 N1 N2 c1 c2
  · rw [Set.pair_comm] at h ⊢
    refine this e2 e1 N2 N1 B.symm h c2 c1 (by rwa [add_comm]) (by_contra fun k' => ?_)
    have z : ∀ {c:F[X]} {N},¬ (c≠0∧κ + nrm κ π≤c.natDegree + N) →
        ∀ n,κ + nrm κ π≤n + N→c.coeff n=0:=fun {c _} p n q => by
      by_cases c0:c=0; · simp [c0]
      exact coeff_eq_zero_of_natDegree_lt (by have:=not_and.1 p c0; omega)
    have m:π∈Lw κ (κ + nrm κ π):=e.subst (motive:=fun a => a∈Lw κ (κ + nrm κ π))
      (add_mem (Lw_smul B.m1 (z k)) (Lw_smul B.m2 (z k')))
    have:=deg_lt r.1.ne_zero m.1
    have:nrm κ π≤nrm κ π - 1:=nrm_le.2 ⟨by omega,fun i =>
      natDegree_le_iff_coeff_eq_zero.2 fun n c => m.2 i n (by omega)⟩
    omega
  obtain ⟨s,t,bz⟩ : ∃ s t,c1 * s + c2 * t=1:=by
    obtain ⟨-,a,b,z⟩:=r
    refine ⟨a * e1.1 + ∑ i,b i * e1.2 i,a * e2.1 + ∑ i,b i * e2.2 i,?_⟩
    rw [← z,← e]
    simp [mul_add,sum_add_distrib,mul_sum,mul_left_comm]; ring
  have E1:s • π + (-c2) • ((-t) • e1 + s • e2)=e1:=by
    rw [← e]; linear_combination (norm:=module) bz • e1
  have E2:t • π + c1 • ((-t) • e1 + s • e2)=e2:=by
    rw [← e]; linear_combination (norm:=module) bz • e2
  refine ⟨(-t) • e1 + s • e2,le_antisymm (pair_le (mem_span_pair.2 ⟨_,_,E1⟩) (mem_span_pair.2 ⟨_,_,E2⟩))
    (pair_le h (mem_span_pair.2 ⟨_,_,rfl⟩)),B.sat,fun f g z => ?_,c1,t,k.1,N2,
    by rw [add_comm (c1 • _),E2]; exact B.m2,by have:=B.sum; omega⟩
  obtain ⟨p,q⟩:=ind_of B.pd (f * c1 - g * t) (f * c2 + g * s) (by rw [← z,← e]; module)
  exact ⟨by linear_combination s * p + t * q - f * bz,by linear_combination c1 * q - c2 * p - g * bz⟩
theorem plane_eq_of_points (H:IsPl κ ω P) (H':IsPl κ ω P') (h:π∈P) (h':π∈P') (r:Red π) {S:Finset ι} (hS:Tr x S)
    (on : ∀ s∈S,s∉Ag x v π∧OnP x v P s∧OnP x v P' s) (hc:2 * ω < S.card + nrm κ π):P=P':=by
  suffices ∀ {P P':Submodule F[X] (PG F R)},IsPl κ ω P→IsPl κ ω P'→π∈P→π∈P' →
      (∀ s∈S,s∉Ag x v π∧OnP x v P s∧OnP x v P' s)→P'≤P from
    le_antisymm (this H' H h' h fun s a => ⟨(on s a).1,(on s a).2.symm⟩) (this H H' h h' on)
  intro P P' H H' h h' on
  obtain ⟨ν,rfl,st,ind,c,b,c0,N,m,d⟩:=H.basis h r
  obtain ⟨ν',rfl,-,-,c',b',c0',N',m',d'⟩:=H'.basis h' r
  refine pair_le h (st (by_contra fun n => ?_))
  obtain ⟨i,k,z⟩:=det3_ne r.1.ne_zero (fun z => r.1.ne_zero (ind (-ν.1) π.1 (Prod.ext (by simp [mul_comm])
    (funext fun i => by
      have:=congrFun z i
      simp only [cross,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        Prod.snd_zero] at this ⊢
      linear_combination -this))).2) n
  have lin : ∀ c b c' b':F[X],det3 π (c • ν + b • π) (c' • ν' + b' • π) i k=c * c' * det3 π ν ν' i k :=
    fun _ _ _ _ => by simp [det3,cross]; ring
  have k1:=det3_deg (Lw_nrm π) m m' (i:=i) (k:=k) (by rw [lin]; exact mul_ne_zero (mul_ne_zero c0 c0') z)
  rw [lin,natDegree_mul (mul_ne_zero c0 c0') z,natDegree_mul c0 c0'] at k1
  have k2:=card_le_deg hS z fun s hs => by
    obtain ⟨o,⟨a,a0,a1,a2⟩,a',b0,b1,b2⟩:=on s hs
    have w : ∀ {ν a:PG F R},a∈span F[X] {π,ν}→a.1.eval (x s)=1→(∀ i,(a.2 i).eval (x s)=v s i) →
        ∃ c b:F[X],c • ν + b • π=a∧c.eval (x s)≠0:=fun p q t => by
      obtain ⟨b,c,rfl⟩:=mem_span_pair.1 p
      refine ⟨c,b,add_comm _ _,fun z => o (mem_Ag.2 fun i => ?_)⟩
      have t:=t i
      simp [z] at q t
      linear_combination (π.2 i).eval (x s) * q - π.1.eval (x s) * t
    obtain ⟨f,g,e,f0⟩:=w a0 a1 a2
    obtain ⟨f',g',e',f0'⟩:=w b0 b1 b2
    have:=congrArg (eval (x s)) (lin f g f' g')
    rw [e,e',eval_mul,eval_mul] at this
    refine (mul_eq_zero.1 (this.symm.trans ?_)).resolve_left (mul_ne_zero f0 f0')
    simp only [det3,cross,eval_add,eval_sub,eval_mul,a1,a2,b1,b2]; ring
  omega
theorem norm_le_plane_degree (H:IsPl κ ω P) (h:π∈P) (r:Red π) {E:Finset ι} (_:Tr x E) (hE:E ⊆ Ag x v π) {m:ℕ}
    (hc:E.card=κ + m) (hm:nrm κ π≤m) (one : ∀ a∈P,a∈Vs x v κ E m→cross π a=0) :
    nrm κ π≤ω:=by
  obtain ⟨ν,rfl,-,ind,c,b,c0,N,l,d⟩:=H.basis h r
  by_contra n
  have e:c • ((Z x E * b / c) • π + Z x E • ν)=Z x E • (c • ν + b • π) - (Z x E * b % c) • π:=by
    linear_combination (norm:=module) EuclideanDomain.div_add_mod (Z x E * b) c • π
  have w:c • ((Z x E * b / c) • π + Z x E • ν)∈Lw κ (κ + m + c.natDegree):=by
    rw [e]
    refine sub_mem (Lw_smul l fun n p => coeff_eq_zero_of_natDegree_lt (by rw [Z_deg]; omega))
      (Lw_smul (Lw_nrm π) fun n p => coeff_eq_zero_of_degree_lt ((degree_mod_lt _ c0).trans_le
        (degree_le_natDegree.trans (by exact_mod_cast (by omega:c.natDegree≤n)))))
  have w':(Z x E * b / c) • π + Z x E • ν∈Lw κ (κ + m):=mem_Lw.2 fun o n p =>
    coeff_div c0 le_rfl (fun n p => emb_smul (κ:=κ) c o ▸ mem_Lw.1 w o n p) n (by omega)
  have z:=one _ (mem_span_pair.2 ⟨_,_,rfl⟩) ⟨fun n p => w'.1 n (by omega),w'.2,fun s hs i => by
    have:(Z x E).eval (x s)=0:=by rw [Z,eval_prod]; exact prod_eq_zero hs (by simp)
    simp [this,← mem_Ag.1 (hE hs),mul_assoc]⟩
  refine r.1.ne_zero (ind (-ν.1) π.1 (Prod.ext (by simp [mul_comm]) (funext fun i =>
    mul_left_cancel₀ (Z_monic (x:=x) (S:=E)).ne_zero ?_))).2
  have:=congrFun z i
  simp only [cross,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.zero_apply,Prod.snd_zero] at this ⊢
  linear_combination -this
end SampledLists
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono)
open PinProtocolCounts (Ag)
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι]
  {d n As r:ℕ} {x:ι→B} {U:ι→W→B}
lemma packS {α:Type} (hn:Fintype.card ι≤n) (P:Finset α) (G:α→Finset ι→Prop) {o j:ℕ} (hj:j≤o)
    {m:ℝ} (m0:0≤m) (h1 : ∀ a∈P,∃ S:Finset ι,(Finset.card S)=o ∧ ∀ T ⊆ S,G a T)
    (h2 : ∀ T,(Finset.card T)=j → ∀ P' ⊆ P,(∀ a∈P',G a T)→((Finset.card P'):ℝ)≤m):((Finset.card P):ℝ)≤n.choose j / o.choose j * m:=by
  have c:(0:ℝ) < o.choose j:=by exact_mod_cast Nat.choose_pos hj
  rw [div_mul_eq_mul_div,le_div_iff₀ c]
  calc ((Finset.card P):ℝ) * o.choose j = ∑ _a∈P,(o.choose j:ℝ):=by simp
    _ ≤ ∑ a∈P,∑ T∈powersetCard j (univ:Finset ι),if G a T then (1:ℝ) else 0:=by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨S,rfl,h⟩:=h1 a ha
        rw [sum_boole,← card_powersetCard,Nat.cast_le]
        exact card_le_card fun T hT => mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,(mem_powersetCard.1 hT).2⟩,
          h T (mem_powersetCard.1 hT).1⟩
    _ ≤ ∑ _T∈powersetCard j (univ:Finset ι),m:=by
        rw [sum_comm]
        exact sum_le_sum fun T hT => by rw [sum_boole]; exact h2 T (mem_powersetCard.1 hT).2 _ (filter_subset _ _) fun a h => (mem_filter.1 h).2
    _≤_:=by
        rw [sum_const,card_powersetCard,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ hn) m0
lemma exTr (E:Finset ι) {o:ℕ} (h:o ≤ #(E.image x)) : ∃ S ⊆ E,Tr x S∧(Finset.card S)=o:=by
  obtain ⟨T,h1,h2⟩:=exists_subset_card_eq h
  obtain ⟨S,h3,h4,h5⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=x) (↑E) T
    (fun a ha => by simpa using h1 ha)
  exact ⟨S,by exact_mod_cast h3,h4,by rw [← card_image_of_injOn h4,h5,h2]⟩
lemma count1 (hn:Fintype.card ι≤n) (P:Finset (Vec B W)) {Y:Finset ι} (hY:Tr x Y) {u j:ℕ}
    (hj:j + u + (Finset.card Y)≤As) (h1 : ∀ φ∈P,Y ⊆ Ag x U φ∧miss x U As φ≤u)
    (h2 : ∀ φ∈P,∀ φ'∈P,∀ S,Tr x S→(Finset.card S)=j + (Finset.card Y)→S ⊆ Ag x U φ→S ⊆ Ag x U φ'→φ=φ') :
    ((Finset.card P):ℝ)≤n.choose j / (As - u - (Finset.card Y)).choose j:=by
  refine (packS hn P (fun φ T => Tr x (T∪Y) ∧ #(T∪Y)=(Finset.card T) + (Finset.card Y)∧T∪Y ⊆ Ag x U φ) (by omega) zero_le_one
    (fun φ hφ => ?_) fun T hT P' p1 p2 => ?_).trans_eq (mul_one _)
  · obtain ⟨a,b⟩:=h1 φ hφ
    rw [miss_eq,PinProtocolCounts.uu] at b
    have k : #((Ag x U φ).image x) ≤ #(({p∈Ag x U φ | x p∉Y.image x}).image x) + (Finset.card Y) :=
      (card_le_card (fun c hc => by
        obtain ⟨p,hp,rfl⟩:=mem_image.1 hc
        by_cases h:x p∈Y.image x
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hp,h⟩)))).trans
        ((card_union_le _ (Y.image x)).trans (Nat.add_le_add_left card_image_le _))
    obtain ⟨S,s1,s2,s3⟩:=exTr (x:=x) {p∈Ag x U φ | x p∉Y.image x} (o:=As - u - (Finset.card Y)) (by omega)
    refine ⟨S,s3,fun T hT => ?_⟩
    have nx : ∀ p∈T,∀ q∈Y,x p≠x q:=fun p hp q hq e =>
      (mem_filter.1 (s1 (hT hp))).2 (e ▸ mem_image_of_mem _ hq)
    have dj:Disjoint T Y:=disjoint_left.2 fun p hp hq => nx p hp p hq rfl
    refine ⟨?_,card_union_of_disjoint dj,union_subset (fun p hp => (mem_filter.1 (s1 (hT hp))).1) a⟩
    rw [Tr,coe_union,Set.injOn_union (disjoint_coe.2 dj)]
    exact ⟨Set.InjOn.mono (coe_subset.2 hT) s2,hY,nx⟩
  · exact_mod_cast card_le_one.2 fun φ a φ' a' => by
      obtain ⟨a2,a3,a4⟩:=p2 _ a
      exact h2 φ (p1 a) φ' (p1 a') _ a2 (hT ▸ a3) a4 (p2 _ a').2.2
lemma vv_nn {Q:ℕ} {ε':ℝ} (h:0 < ε') (t:ℕ × ℕ):0≤vv Q n ε' t :=
  le_min zero_le_one (by unfold ws; positivity)
lemma FF_nn {Q:ℕ} {ε':ℝ} (h:0 < ε') (ts:Finset (ℕ × ℕ)) (y:ℕ):0≤FF Q n d As ε' ts y :=
  sum_nonneg fun t _ => mul_nonneg (vv_nn h t) (by positivity)
lemma cand_red {φ:Vec B W} (h:φ∈cands d x U As r):PinProtocolCounts.Red φ:=isFrac_iff.1 (mem_cands.1 h).1
lemma Fsum (hn:Fintype.card ι≤n) {Q:ℕ} {ε':ℝ} (h1:0 < ε') {ts:Finset (ℕ × ℕ)}
    (ht : ∀ t∈ts,d + 1 + 2 * t.1 + t.2≤As) {Y:Finset ι} (hY:Tr x Y) (hy:(Finset.card Y)≤d + 1) :
    ∑ φ∈cands d x U As r,(if (nrm d φ,miss x U As φ)∈ts∧Y ⊆ Ag x U φ then
      vv Q n ε' (nrm d φ,miss x U As φ) else 0)≤FF Q n d As ε' ts (Finset.card Y):=by
  rw [← sum_filter,← sum_fiberwise_of_maps_to (g:=fun φ => (nrm d φ,miss x U As φ)) (t:=ts)
    fun φ h => (mem_filter.1 h).2.1]
  refine sum_le_sum fun t hts => ?_
  rw [sum_congr rfl (g:=fun _ => vv Q n ε' t) fun φ h => by rw [(mem_filter.1 h).2],sum_const,nsmul_eq_mul,
    mul_comm]
  have:=ht t hts
  refine mul_le_mul_of_nonneg_left (count1 (U:=U) hn _ hY (by omega) (fun φ h => ?_) fun φ h φ' h' S s1 s2 s3 s4 => ?_)
    (vv_nn h1 t)
  · simp only [mem_filter] at h
    exact ⟨h.1.2.2,(congrArg Prod.snd h.2).le⟩
  · simp only [mem_filter] at h h'
    exact PinProtocolCounts.red_det (κ:=d) (N:=t.1) s1 (by omega) (congrArg Prod.fst h.2).le (congrArg Prod.fst h'.2).le s3 s4
      (cand_red h.1.1) (cand_red h'.1.1)
noncomputable def pl (φ φ':Vec B W):Submodule B[X] (Vec B W):=SampledLists.satX (Submodule.span B[X] {φ,φ'})
lemma pl_eq {lam:ℕ} {P:Submodule B[X] (Vec B W)} (H:SampledLists.IsPl d lam P) {φ φ':Vec B W} (h:φ∈P)
    (h':φ'∈P) (a:PinProtocolCounts.Red φ) (a':PinProtocolCounts.Red φ') (ne:φ≠φ'):pl φ φ'=P:=by
  obtain ⟨ν,e,s,-⟩:=H.basis h a
  refine le_antisymm ((SampledLists.satX_le ((SampledLists.pair_le h h').trans SampledLists.le_satX)).trans s) ?_
  rw [e] at h' ⊢
  exact SampledLists.sat_swap (LinearIndependent.pair_iff.1 (indep_of_cross fun c => ne (PinProtocolCounts.red_eq a a' c)))
    (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX h')
lemma onP {P:Submodule B[X] (Vec B W)} {φ:Vec B W} (h:φ∈P) (a:PinProtocolCounts.Red φ) {s:ι} (hs:s∈Ag x U φ) :
    SampledLists.OnP x U P s:=by
  have:=a.ne hs
  refine ⟨C (φ.1.eval (x s))⁻¹ • φ,P.smul_mem _ h,by simp [this],fun i => ?_⟩
  simp [← PinProtocolCounts.mem_Ag.1 hs i,this]
variable (d x U As) in
def Mt (low:Finset (ℕ × ℕ)) (κ:Cls) (φ φ':Vec B W):Prop :=
  φ≠φ'∧(nrm d φ,miss x U As φ)∈low∧κ.Has (nrm d φ,miss x U As φ) (nrm d φ',miss x U As φ') κ.lam
    #((Ag x U φ∩Ag x U φ').image x)∧SampledLists.IsPl d κ.lam (pl φ φ')
variable {low:Finset (ℕ × ℕ)} {cls:Finset Cls} (hs:Sorted d As r low cls) (hn:Fintype.card ι≤n)
  {κ:Cls} (hκ:κ∈cls) {φ:Vec B W}
include hs hκ
lemma Mt.off {φ':Vec B W} (h:Mt d As x U low κ φ φ') :
    ∃ S:Finset ι,(Finset.card S)=As - κ.ub - κ.y₁ ∧ ∀ T ⊆ S,Tr x T ∧ ∀ s∈T,s∉Ag x U φ∧s∈Ag x U φ':=by
  obtain ⟨-,-,⟨-,a,-,-,b⟩,-⟩:=h
  have c:miss x U As φ'≤κ.ub:=(hs.ts' κ hκ _ a).2.2
  rw [miss_eq,PinProtocolCounts.uu] at c
  have k : #((Ag x U φ').image x) ≤ #((Ag x U φ' \ Ag x U φ).image x) + #((Ag x U φ∩Ag x U φ').image x):=by
    refine le_trans (le_of_eq ?_) (card_union_le _ _)
    rw [← image_union,inter_comm,sdiff_union_inter]
  obtain ⟨S,s1,s2,s3⟩:=exTr (x:=x) (Ag x U φ' \ Ag x U φ) (o:=As - κ.ub - κ.y₁) (by omega)
  exact ⟨S,s3,fun T hT => ⟨Set.InjOn.mono (coe_subset.2 hT) s2,fun s h => (mem_sdiff.1 (s1 (hT h))).symm⟩⟩
include hn
lemma cnt_planes (hφ:φ∈cands d x U As r) (hm:κ.mode≤1) :
    (#(({φ'∈cands d x U As r | Mt d As x U low κ φ φ'}).image (pl φ)):ℝ) ≤
      n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j:=by
  have:=hs.j κ hκ hm
  refine (packS hn _ (fun P T => Tr x T ∧ ∀ s∈T,s∉Ag x U φ∧SampledLists.OnP x U P s) (by omega) zero_le_one
    (fun P hP => ?_) fun T hT P' p1 p2 => ?_).trans_eq (mul_one _)
  · obtain ⟨φ',h,rfl⟩:=mem_image.1 hP
    obtain ⟨S,s1,s2⟩:=(mem_filter.1 h).2.off hs hκ
    exact ⟨S,s1,fun T hT => ⟨(s2 T hT).1,fun s e => ⟨((s2 T hT).2 s e).1,
      onP (SampledLists.le_satX SampledLists.sp2) (cand_red (mem_filter.1 h).1) ((s2 T hT).2 s e).2⟩⟩⟩
  · exact_mod_cast card_le_one.2 fun P a P'' a' => by
      obtain ⟨a2,a3⟩:=p2 _ a
      obtain ⟨-,b3⟩:=p2 _ a'
      obtain ⟨φ',h,rfl⟩:=mem_image.1 (p1 a)
      obtain ⟨φ'',h',rfl⟩:=mem_image.1 (p1 a')
      have i:κ.i≤PinProtocolCounts.nrm d φ:=(hs.ts κ hκ _ (mem_filter.1 h).2.2.2.1.1).2
      exact SampledLists.plane_eq_of_points (mem_filter.1 h).2.2.2.2 (mem_filter.1 h').2.2.2.2 (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX SampledLists.sp1)
        (cand_red hφ) a2 (fun s e => ⟨(a3 s e).1,(a3 s e).2,(b3 s e).2⟩) (by rw [hT,Cls.j]; omega)
lemma cnt_partners (hφ:φ∈cands d x U As r) (hm:κ.mode=1) :
    (#{φ'∈cands d x U As r | Mt d As x U low κ φ φ'}:ℝ)≤n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j *
      (n.choose (κ.j' d) / (As - κ.ub - κ.j).choose (κ.j' d)):=by
  have:=hs.j κ hκ hm.le
  have:=hs.j' κ hκ hm
  refine packS hn _ (fun φ' T => Tr x T ∧ ∀ s∈T,s∉Ag x U φ∧s∈Ag x U φ') (by omega) (by positivity)
    (fun φ' h => (mem_filter.1 h).2.off hs hκ) fun T hT P' p1 p2 => ?_
  by_cases t:Tr x T
  · rw [← hT]
    refine count1 (U:=U) hn _ t (by omega) (fun a h => ?_) fun a h b h' S s1 s2 s3 s4 => ?_
    · replace h:=And.intro (mem_filter.1 (p1 h)) (p2 _ h)
      exact ⟨fun s e => (h.2.2 s e).2,(hs.ts' κ hκ _ h.1.2.2.2.1.2.1).2.2⟩
    · replace h:=And.intro (mem_filter.1 (p1 h)) (p2 _ h)
      replace h':=And.intro (mem_filter.1 (p1 h')) (p2 _ h')
      have i:κ.i≤PinProtocolCounts.nrm d φ:=(hs.ts κ hκ _ h.1.2.2.2.1.1).2
      have ia:PinProtocolCounts.nrm d a≤κ.i':=(hs.ts' κ hκ _ h.1.2.2.2.1.2.1).2.1
      have ib:PinProtocolCounts.nrm d b≤κ.i':=(hs.ts' κ hκ _ h'.1.2.2.2.1.2.1).2.1
      have e:=SampledLists.plane_eq_of_points h.1.2.2.2.2 h'.1.2.2.2.2 (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX SampledLists.sp1) (cand_red hφ) t
        (fun s e => ⟨(h.2.2 s e).1,onP (SampledLists.le_satX SampledLists.sp2) (cand_red h.1.1) (h.2.2 s e).2,
          onP (SampledLists.le_satX SampledLists.sp2) (cand_red h'.1.1) (h'.2.2 s e).2⟩) (by rw [hT,Cls.j]; omega)
      by_contra ne
      have:=SampledLists.common_points_le h.1.2.2.2.2 (SampledLists.le_satX SampledLists.sp2) (e ▸ SampledLists.le_satX SampledLists.sp2) (cand_red h.1.1) (cand_red h'.1.1)
        (fun c => ne (PinProtocolCounts.red_eq (cand_red h.1.1) (cand_red h'.1.1) c)) s1 s3 s4
      rw [s2,hT,Cls.j'] at this
      omega
  · rw [eq_empty_of_forall_notMem fun a h => t (p2 a h).1]; simp only [card_empty,Nat.cast_zero]; positivity
variable {Q:ℕ} {ε':ℝ} (h1:0 < ε')
include h1
lemma first_sum {f:Vec B W→ℝ} {c:ℝ} (c0:0≤c) (h : ∀ φ∈cands d x U As r,f φ≤c)
    (h0 : ∀ φ,(¬ ∃ φ',Mt d As x U low κ φ φ')→f φ=0) :
    ∑ φ∈cands d x U As r,vv Q n ε' (nrm d φ,miss x U As φ) * f φ≤FF Q n d As ε' κ.ts 0 * c:=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Fsum (r:=r) (x:=x) (U:=U) hn h1 (Y := ∅)
    (fun t ht => (hs.low_sub t (hs.ts κ hκ t ht).1).2) (by simp [Tr]) (by simp)) c0)
  rw [sum_mul]
  refine sum_le_sum fun φ hφ => ?_
  split_ifs with k
  · exact mul_le_mul_of_nonneg_left (h φ hφ) (vv_nn h1 _)
  · rw [h0 φ fun ⟨φ',m⟩ => k ⟨m.2.2.1.1,empty_subset _⟩]; simp
lemma sum_m2 (hm:κ.mode=1) : ∑ φ∈cands d x U As r,∑ φ'∈cands d x U As r,(if Mt d As x U low κ φ φ' then
    2 * (vv Q n ε' (nrm d φ,miss x U As φ) * vv Q n ε' (nrm d φ',miss x U As φ')) else 0) ≤
    m2 Q n d As ε' κ:=by
  have m0:0≤mx κ.ts' (vv Q n ε'):=(le_fold_max _).2 (Or.inl le_rfl)
  refine le_trans (le_of_eq ?_) ((first_sum hs hn hκ h1 (Q:=Q) (x:=x) (U:=U) (f:=fun φ => ∑ φ'∈cands d x U As r with
    Mt d As x U low κ φ φ',2 * vv Q n ε' (nrm d φ',miss x U As φ')) (c:=n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j *
      (n.choose (κ.j' d) / (As - κ.ub - κ.j).choose (κ.j' d)) * (2 * mx κ.ts' (vv Q n ε')))
    (by positivity) (fun φ hφ => ?_) fun φ h => ?_).trans_eq (by rw [m2,m1]; ring))
  · refine sum_congr rfl fun φ _ => ?_
    rw [← sum_filter,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · refine (sum_le_card_nsmul _ _ (2 * mx κ.ts' (vv Q n ε')) fun φ' h => ?_).trans ?_
    · obtain ⟨-,-,⟨-,b,-⟩,-⟩:=(mem_filter.1 h).2
      exact mul_le_mul_of_nonneg_left ((le_fold_max _).2 (Or.inr ⟨_,b,le_rfl⟩)) zero_le_two
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (cnt_partners hs hn hκ hφ hm) (by positivity)
  · exact sum_eq_zero fun φ' e => (h ⟨φ',(mem_filter.1 e).2⟩).elim
lemma sum_m3 {y:ℕ} (hy:y≤κ.y₀) : ∑ φ∈cands d x U As r,∑ φ'∈cands d x U As r,
    (if Mt d As x U low κ φ φ' then
      2 * (vv Q n ε' (nrm d φ,miss x U As φ) * vv Q n ε' (nrm d φ',miss x U As φ')) else 0) ≤
    m3 Q n d As ε' κ y:=by
  have y0:=hs.y₀ κ hκ
  let g:Finset (ℕ × ℕ)→Finset ι→Vec B W→ℝ:=fun ts Y φ =>
    if (nrm d φ,miss x U As φ)∈ts∧Y ⊆ Ag x U φ then vv Q n ε' (nrm d φ,miss x U As φ) else 0
  have g0 : ∀ ts Y φ,0≤g ts Y φ:=fun ts Y φ => by
    simp only [g]; split_ifs; exacts [vv_nn h1 _,le_rfl]
  calc _ ≤ ∑ φ∈cands d x U As r,∑ φ'∈cands d x U As r,∑ Y∈powersetCard y (univ:Finset ι) with Tr x Y,
        2 * (g κ.ts Y φ * g κ.ts' Y φ'):=by
        refine sum_le_sum fun φ _ => sum_le_sum fun φ' _ => ?_
        have nn : ∀ Y,0≤2 * (g κ.ts Y φ * g κ.ts' Y φ'):=fun Y =>
          mul_nonneg zero_le_two (mul_nonneg (g0 _ _ _) (g0 _ _ _))
        split_ifs with k
        · obtain ⟨-,a,⟨b1,b2,-,b4,-⟩,-⟩:=k
          obtain ⟨Y,s1,s2,s3⟩:=exTr (x:=x) _ (hy.trans b4)
          refine le_trans (le_of_eq ?_) (single_le_sum (fun Y _ => nn Y)
            (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ Y,s3⟩,s2⟩))
          simp only [g]
          rw [if_pos ⟨b1,s1.trans inter_subset_left⟩,
            if_pos ⟨b2,s1.trans inter_subset_right⟩]
        · exact sum_nonneg fun Y _ => nn Y
    _ = ∑ Y∈powersetCard y (univ:Finset ι) with Tr x Y,2 * ((∑ φ∈cands d x U As r,
        g κ.ts Y φ) * ∑ φ'∈cands d x U As r,g κ.ts' Y φ'):=by
        simp only [sum_mul_sum]
        simp only [mul_sum]
        exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _≤_:=by
        refine (sum_le_card_nsmul _ _ (2 * (FF Q n d As ε' κ.ts y *
          FF Q n d As ε' κ.ts' y)) fun Y h => ?_).trans ?_
        · obtain ⟨a,b⟩:=mem_filter.1 h
          obtain rfl:=(mem_powersetCard.1 a).2
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (Fsum hn h1 (fun t ht => (hs.low_sub t (hs.ts κ hκ t ht).1).2) b (by omega))
            (Fsum hn h1 (fun t ht => ?_) b (by omega)) (sum_nonneg fun _ _ => g0 _ _ _) (FF_nn h1 _ _)) zero_le_two
          exact (hs.low_sub _ (hs.ts' κ hκ _ ht).1).2
        · have c:(#{Y∈powersetCard y (univ:Finset ι) | Tr x Y}:ℝ)≤n.choose y:=by
            exact_mod_cast (card_filter_le _ _).trans (by
              rw [card_powersetCard,card_univ]; exact Nat.choose_le_choose _ hn)
          have:=FF_nn (Q:=Q) (n:=n) (d:=d) (As:=As) h1
          rw [nsmul_eq_mul,m3]
          refine (mul_le_mul_of_nonneg_right c (mul_nonneg zero_le_two (mul_nonneg (this _ _) (this _ _)))).trans_eq ?_
          ring
omit hκ in
theorem ups_of {Ω:Type} [Fintype Ω] (Kp:Submodule B[X] (Vec B W)→Ω→Prop) {e:ℕ}
    (hp : ∀ lam P,SampledLists.IsPl d lam P→Pr (Kp P)≤1 / (Q:ℝ) ^ (e + min lam e)) :
    Pr (fun z => ¬ ∀ L ⊆ cands d x U As r,(∀ φ∈L,(nrm d φ,miss x U As φ)∈low) →
      (∀ φ∈L,∀ φ'∈L,φ≠φ' → ∃ lam Pl,SampledLists.IsPl d lam Pl∧φ∈Pl∧φ'∈Pl∧nrm d φ≤lam ∧
        nrm d φ'≤lam∧Kp Pl z) →
      ∃ φs:Option (Vec B W),(∀ φ∈φs,φ∈L) ∧
        ∑ φ∈L with φ∉φs,ws Q n 1 (nrm d φ,miss x U As φ)≤2 * ε')≤PP Q n d As e ε' cls:=by
  set Cd:=cands d x U As r
  let v:Vec B W→ℝ:=fun φ => vv Q n ε' (nrm d φ,miss x U As φ)
  have v0 : ∀ φ,0≤v φ:=fun φ => vv_nn h1 _
  let Ev:Cls→Vec B W→Vec B W→Ω→Prop:=fun κ φ φ' z => Mt d As x U low κ φ φ'∧Kp (pl φ φ') z
  let I:Prop→ℝ:=fun p => if p then 1 else 0
  have I0 : ∀ p,0≤I p:=fun p => by simp only [I]; split_ifs <;> norm_num
  have I1 : ∀ {p:Prop},p→I p=1:=fun h => if_pos h
  have EI : ∀ E:Ω→Prop,Ex (fun z => I (E z))=Pr E:=fun E => (PolyMultLevels.Pr_eq_sum E).symm
  let A:Cls→Ω→ℝ:=fun κ z => ∑ φ∈Cd,v φ * I (κ.mode=0 ∧ ∃ φ'∈Cd,Ev κ φ φ' z)
  let C:Cls→Ω→ℝ:=fun κ z => ∑ φ∈Cd,∑ φ'∈Cd,2 * (v φ * v φ') * I (κ.mode≠0∧Ev κ φ φ' z)
  have A0 : ∀ κ z,0≤A κ z:=fun κ z => sum_nonneg fun _ _ => mul_nonneg (v0 _) (I0 _)
  have C0 : ∀ κ z,0≤C κ z:=fun κ z => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (v0 _) (v0 _))) (I0 _)
  refine (Pr_mono (F:=fun z => 1 ≤ ∑ κ∈cls,A κ z + ∑ κ∈cls,C κ z) fun z => not_imp_comm.1
    fun hz L hL lo pr => ?_).trans ((markov (fun z => add_nonneg (sum_nonneg fun κ _ => A0 κ z)
      (sum_nonneg fun κ _ => C0 κ z)) one_pos).trans ?_)
  · have a0:0 ≤ ∑ κ∈cls,A κ z:=sum_nonneg fun κ _ => A0 κ z
    have c0:0 ≤ ∑ κ∈cls,C κ z:=sum_nonneg fun κ _ => C0 κ z
    rw [not_le] at hz
    let Fl:Vec B W→Prop:=fun φ => ∃ κ∈cls,κ.mode=0 ∧ ∃ φ'∈Cd,Ev κ φ φ' z
    have small : ∀ s:Finset (Vec B W),∑ φ∈s,v φ < 1 → ∑ φ∈s,ws Q n 1 (nrm d φ,miss x U As φ)≤ε':=by
      intro s h
      rw [sum_congr rfl (f:=v) (g:=fun φ => ws Q n 1 (nrm d φ,miss x U As φ) / ε') fun φ hφ =>
        (min_choice _ _).resolve_left ((single_le_sum (fun φ _ => v0 φ) hφ).trans_lt h).ne,← sum_div,
        div_lt_one h1] at h
      exact h.le
    have f1 : ∑ φ∈L with Fl φ,v φ ≤ ∑ κ∈cls,A κ z:=by
      rw [sum_comm]
      refine le_trans (sum_le_sum fun φ h => ?_) (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hL)
        fun φ _ _ => sum_nonneg fun _ _ => mul_nonneg (v0 _) (I0 _))
      obtain ⟨κ,k1,k2⟩:=(mem_filter.1 h).2
      exact le_trans (by rw [I1 k2,mul_one]) (single_le_sum (fun _ _ => mul_nonneg (v0 φ) (I0 _)) k1)
    let g:Vec B W→Vec B W→ℝ:=fun a b => ∑ κ∈cls,v a * v b * I (κ.mode≠0∧Ev κ a b z)
    have g0 : ∀ a b,0≤g a b:=fun a b => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (v0 _) (v0 _)) (I0 _)
    have g1 : ∀ a∈L,¬ Fl a → ∀ b∈L,∀ κ∈cls,Ev κ a b z→v a * v b≤g a b:=fun a _ na b hb κ k1 k2 =>
      le_trans (by rw [I1 ⟨fun h => na ⟨κ,k1,h,b,hL hb,k2⟩,k2⟩,mul_one])
        (single_le_sum (fun _ _ => mul_nonneg (mul_nonneg (v0 a) (v0 b)) (I0 _)) k1)
    have f2 : ∑ a∈L with ¬ Fl a,∑ b∈({a∈L | ¬ Fl a}).erase a,v a * v b ≤ ∑ κ∈cls,C κ z :=
      calc _ ≤ ∑ a∈Cd,∑ b∈Cd,(g a b + g b a):=by
            refine le_trans (sum_le_sum fun a ha => le_trans (sum_le_sum fun b hb => ?_)
              (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans ((filter_subset _ _).trans hL))
                fun b _ _ => add_nonneg (g0 _ _) (g0 _ _)))
              (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hL)
                fun a _ _ => sum_nonneg fun b _ => add_nonneg (g0 _ _) (g0 _ _))
            obtain ⟨a1,a2⟩:=mem_filter.1 ha
            obtain ⟨ne,hb⟩:=mem_erase.1 hb
            obtain ⟨b1,b2⟩:=mem_filter.1 hb
            obtain ⟨lam,P,p1,p2,p3,p4,p5,p6⟩:=pr a a1 b b1 ne.symm
            have ra:=cand_red (hL a1)
            have rb:=cand_red (hL b1)
            obtain ⟨S,s1,s2,s3⟩:=exTr (x:=x) (Ag x U a∩Ag x U b) le_rfl
            have:=SampledLists.common_points_le p1 p2 p3 ra rb (fun c => ne.symm (PinProtocolCounts.red_eq ra rb c)) s2 (s1.trans inter_subset_left)
              (s1.trans inter_subset_right)
            obtain ⟨κ,k1,k2 | k2⟩:=hs.cover _ (lo a a1) _ (lo b b1) lam _ p4 p5 (s3 ▸ this)
            · obtain rfl:=k2.2.2.1
              have e:=pl_eq p1 p2 p3 ra rb ne.symm
              exact le_add_of_le_of_nonneg (g1 a a1 a2 b b1 κ k1 ⟨⟨ne.symm,lo a a1,k2,e ▸ p1⟩,e ▸ p6⟩) (g0 _ _)
            · obtain rfl:=k2.2.2.1
              have e:=pl_eq p1 p3 p2 rb ra ne
              rw [inter_comm] at k2
              rw [mul_comm]
              exact le_add_of_nonneg_of_le (g0 _ _) (g1 b b1 b2 a a1 κ k1 ⟨⟨ne,lo b b1,k2,e ▸ p1⟩,e ▸ p6⟩)
        _=_:=by
            simp only [sum_add_distrib]
            rw [sum_comm (f:=fun a b => g b a),← two_mul]
            simp only [g,C,mul_sum,mul_assoc]
            exact ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm)
    obtain ⟨o,o1,o2⟩:=heaviest {a∈L | ¬ Fl a} v v0 one_pos (by linarith)
    refine ⟨o,fun a h => (mem_filter.1 (o1 a h)).1,?_⟩
    rw [← sum_filter_add_sum_filter_not _ Fl,two_mul]
    refine add_le_add (small _ (lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (filter_subset _ _)) fun φ _ _ => v0 φ) (by linarith))) (small _ ?_)
    rwa [filter_comm]
  · rw [div_one,PP]
    simp only [← sum_add_distrib]
    rw [Ex_sum]
    refine sum_le_sum fun κ hκ => ?_
    have p0:(0:ℝ)≤1 / (Q:ℝ) ^ (e + min κ.lam e):=by positivity
    by_cases hm:κ.mode=0
    · have : ∀ z,C κ z=0:=fun z => by simp [C,I,hm]
      simp only [this,add_zero,A,Ex_sum,Ex_mul,EI,hm,true_and]
      refine (first_sum hs hn hκ h1 (c:=n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j *
        (1 / (Q:ℝ) ^ (e + min κ.lam e))) (by positivity) (fun φ hφ => ?_) fun φ h => ?_).trans_eq ?_
      · refine union_le' _ Kp p0 (cnt_planes hs hn hκ hφ (by simp [hm])) (fun P hP => ?_)
          fun z ⟨φ',a,b,c⟩ => ⟨_,mem_image_of_mem _ (mem_filter.2 ⟨a,b⟩),c⟩
        obtain ⟨φ',h,rfl⟩:=mem_image.1 hP
        exact hp _ _ (mem_filter.1 h).2.2.2.2
      · exact PolyMultLevels.Pr_false fun z ⟨φ',_,b,_⟩ => h ⟨φ',b⟩
      · simp only [Matrix.cons_val_zero,m1]; ring
    · have : ∀ z,A κ z=0:=fun z => by simp [A,I,hm]
      simp only [this,zero_add,C,Ex_sum,Ex_mul,EI]
      calc _≤1 / (Q:ℝ) ^ (e + min κ.lam e) * ∑ φ∈Cd,∑ φ'∈Cd,
            (if Mt d As x U low κ φ φ' then 2 * (v φ * v φ') else 0):=by
            simp only [mul_sum]
            refine sum_le_sum fun φ _ => sum_le_sum fun φ' _ => ?_
            split_ifs with k
            · rw [mul_comm]
              exact mul_le_mul_of_nonneg_right ((Pr_mono fun z h => h.2.2).trans (hp _ _ k.2.2.2))
                (mul_nonneg zero_le_two (mul_nonneg (v0 _) (v0 _)))
            · rw [PolyMultLevels.Pr_false fun z h => k h.2.1]; simp
        _≤_:=by
            refine mul_le_mul_of_nonneg_left ?_ p0
            have:κ.mode=1∨κ.mode=2∨κ.mode=3:=by omega
            rcases this with k | k | k <;> rw [k]
            exacts [sum_m2 hs hn hκ h1 k,sum_m3 hs hn hκ h1 (Nat.zero_le _),sum_m3 hs hn hκ h1 le_rfl]
end ProjQuotientTest
end
section
open Polynomial Finset
open scoped Classical
namespace ProjQuotientTest
noncomputable def gens (B K:Type) [Field B] [Field K] [Algebra B K] [Fintype K]:Finset K :=
  {ξ | IntermediateField.adjoin B {ξ} = ⊤}
variable {B K W:Type} [Field B] [Field K] [Algebra B K] [Fintype W] {Dom:Finset B} (k:ℕ)
  (U:Dom→W→B) (ξ:K) (ψ:W→K) (v:K) {M:B[X]} (ψ':W→AdjoinRoot M) (v':AdjoinRoot M)
def Solves (S:Finset Dom) (D:B[X]) (P:W→B[X]):Prop :=
  D.degree < ((Finset.card S) - (k - 1):ℕ)∧(∀ i,(P i).degree < (Finset.card S))∧(∀ x∈S,∀ i,D.eval x.1 * U x i=(P i).eval x.1) ∧
    ∑ i,ψ i * aeval ξ (P i)=aeval ξ D * v ∧ ∑ i,ψ' i * .mk M (P i) = .mk M D * v'
def Finds (As r c':ℕ) (φs:Option (B[X] × (W→B[X]))) (γ:K × AdjoinRoot M →ₗ[B] Fin 2→B):Prop :=
  ∀ (g:Fin 2→B[X]) (S:Finset Dom),(∀ a,(g a).degree < (k - 1:ℕ))→(Finset.card S)=As →
    (∀ x∈S,∀ a,(g a).eval x.1=γ ((∑ i,U x i • ψ i - v) / (algebraMap B K x - ξ),
      (∑ i,U x i • ψ' i - v') * Ring.inverse (.of M x - .root M)) a) →
    ∃ D P,φs=some (D,P)∧IsFrac (D,P) ∧
      (∃ D₁ P₁,D₁≠0∧Solves k U ξ ψ v ψ' v' S D₁ P₁) ∧
      (∀ D₁ P₁,Solves k U ξ ψ v ψ' v' S D₁ P₁ → ∃ f,D₁=f * D ∧ ∀ i,P₁ i=f * P i) ∧
      As - r ≤ #{x∈S | D.eval x.1≠0 ∧ ∀ i,U x i=(P i).eval x.1 / D.eval x.1} ∧
      D.degree < c'∧(∀ i,(P i).degree < (k - 1 + c':ℕ)) ∧ ∑ i,ψ' i * .mk M (P i) = .mk M D * v'
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false IsGenerator)
variable {B K W:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] {Dom:Finset B}
lemma solves_iff {d:ℕ} {U:Dom→W→B} {ξ:K} {ψ:W→K} {v:K} {M:B[X]} [Finite (AdjoinRoot M)]
    {ψ':W→AdjoinRoot M} {v':AdjoinRoot M} {S:Finset Dom} (hd:d≤(Finset.card S)) {φ:Vec B W} :
    φ∈NS d Subtype.val U ∅ (fun i => (AEval.of B K ξ (ψ i),AEval.of B _ (AdjoinRoot.root M) (ψ' i)))
      (AEval.of B K ξ v,AEval.of B _ (AdjoinRoot.root M) v') S ↔
      Solves (d + 1) U ξ ψ v ψ' v' S φ.1 φ.2:=by
  rw [mem_NS,VS,mem_Lev,defect_pair,defect_alg,defect_alg,Prod.mk_eq_zero,LinearEquiv.map_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff,sub_eq_zero,sub_eq_zero,show d + ((Finset.card S) - d)=(Finset.card S) by omega]
  simp only [Solves,AdjoinRoot.aeval_eq,mul_comm (ψ _),mul_comm (ψ' _),notMem_empty,false_imp_iff,
    implies_true,and_true,and_assoc,Nat.add_sub_cancel]
  rfl
theorem main_thm (U:Dom→W→B) {k r As c':ℕ} {ε:ℝ} (hn:2 * As≤(Finset.card Dom)) (hA:k + r < As) (hk:2≤k)
    (hc:2≤c') (hr:1≤r) (he:r < finrank B K) (hε:0 < ε) :
    Pr (fun o:gens B K × (W→K) => ¬ ∀ v:K,∃ φs,∀ (M:B[X]) [Finite (AdjoinRoot M)],
      (∀ p,Irreducible p→p∣M→c'≤p.natDegree) → ∀ ψ' v',
      Pr (fun γ:K × AdjoinRoot M →ₗ[B] Fin 2→B => ¬ Finds k U o.1.1 o.2 v ψ' v' As r c' φs γ) ≤
        bb (Finset.card Dom) (k - 1) As (r + 1) / Fintype.card B ^ (2 * r + 2) + 2 * ε + 1.3 / Fintype.card B ^ (2 * c')) ≤
      (k + 2 * r) / #(gens B K) * (7 * (r + 1) / ε * (((Finset.card Dom)).choose k / As.choose k)) ^ 2 +
        2 * (r + 1) * bb (Finset.card Dom) (k - 1) As (r + 2) / (ε * Fintype.card B ^ finrank B K):=by
  obtain ⟨d,rfl⟩ : ∃ d,k=d + 1:=⟨k - 1,by omega⟩
  have hQ:=card_le_univ Dom
  have hK:Fintype.card K=Fintype.card B ^ finrank B K:=Module.card_eq_pow_finrank
  have hg : ∀ ξ∈gens B K,IsGenerator B ξ:=fun ξ h => (mem_filter.1 h).2
  have a0:0 < #(gens B K):=by
    obtain ⟨ξ,h⟩:=Field.exists_primitive_element_of_finite_top B K
    exact card_pos.2 ⟨ξ,mem_filter.2 ⟨mem_univ _,h⟩⟩
  have T:=long_sample (x:=(Subtype.val:Dom→B)) (U:=U) (d:=d) (n:=(Finset.card Dom)) (s:=2) (As:=As) (r:=r)
    (r₀:=c' - 1) (ψ:=fun y:W→K => y) ∅ (by simp) hA.le hc (by omega) hg (by positivity) delta_unif hε hε
  rw [hK,Nat.cast_pow] at T
  refine le_trans (Pr_mono fun o => mt fun h v => ?_) (T.trans ((epsLong_closed hQ hn hA hε a0
    (hK ▸ card_le_univ _) (sum_nonneg fun t ht => mul_nonneg (LL_nonneg (by
      have:=(mem_filter.1 ht).2; omega)) (le_min hε.le (wt_nonneg ..)))).trans_eq (by simp)))
  obtain ⟨φs,h1,h2⟩:=h (AEval.of B K _ v)
  refine ⟨φs,fun M _ hM ψ' v' => ?_⟩
  have g1:=(gap_field (hg _ o.1.2)).mono (show 2≤finrank B K by omega)
  have g2:=gap_adjoin hM
  let L:(K × AdjoinRoot M) ≃ₗ[B] (AEval B K o.1.1 × AEval B (AdjoinRoot M) (AdjoinRoot.root M)) ×
      ((∅ : Finset W)→B):=((AEval.of B K o.1.1).prodCongr (AEval.of B _ _)).trans LinearEquiv.prodUnique.symm
  have h3:=h2 _ g2 (fun i => AEval.of B _ _ (ψ' i)) (AEval.of B _ _ v')
  rw [← PolyMultLevels.Pr_equiv (L.arrowCongr (LinearEquiv.refl B (Fin 2→B))).toEquiv] at h3
  refine le_trans (Pr_mono fun γ => mt fun h g S s0 s1 s2 => ?_) (h3.trans ?_)
  · obtain ⟨⟨D,P⟩,f1,⟨f2,f3⟩,f4,f5,f6⟩:=h (fun a => ⟨g a,mem_degreeLT.2 (s0 a)⟩) S
      Subtype.val_injective.injOn s1 fun p hp a => by
        refine (s2 p hp a).trans ?_
        rw [word,quo_pair g1 (g2.mono hc),quo_alg g1,quo_alg (g2.mono hc),Ring.inverse_eq_inv',div_eq_mul_inv]
        rfl
    have hd:d≤(Finset.card S):=by omega
    obtain ⟨n1,n2⟩:=(PinProtocolCounts.nrm_le (κ:=d) (π:=(D,P))).1 f2
    refine ⟨D,P,f1,(h1 _ f1).1,?_,fun D₁ P₁ h => ?_,?_,(PolyMultLevels.deg_lt_iff _ _).2 (.inr (by simp only at n1; omega)),
      fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr (by have:=n2 i; simp only at this; omega)),?_⟩
    · obtain ⟨χ,c1,c2⟩:=(Submodule.ne_bot_iff _).1 f5
      exact ⟨χ.1,χ.2,fun e => c2 (Lev_det Subtype.val_injective.injOn (by omega) (NS_le c1) e),
        (solves_iff hd).1 c1⟩
    · obtain ⟨f,e⟩:=f6 (D₁,P₁) ((solves_iff hd).2 h)
      exact ⟨f,congrArg Prod.fst e,congrFun (congrArg Prod.snd e)⟩
    · have hc : #{p∈S | Fits Subtype.val U (D,P) p} + #{p∈S | ¬ Fits Subtype.val U (D,P) p}=(Finset.card S) :=
        card_filter_add_card_filter_not _
      refine le_trans (show _ ≤ #{p∈S | Fits Subtype.val U (D,P) p} by omega) (card_le_card fun p hp => ?_)
      obtain ⟨p1,p2⟩:=mem_filter.1 hp
      have hD:D.eval p.1≠0:=(isFrac_iff.1 (h1 _ f1).1).ne (v:=U) (PinProtocolCounts.mem_Ag.2 p2)
      exact mem_filter.2 ⟨p1,hD,fun i => eq_div_of_mul_eq hD ((mul_comm _ _).trans (p2 i))⟩
    · rw [defect_alg,LinearEquiv.map_eq_zero_iff,sub_eq_zero] at f4
      simpa only [AdjoinRoot.aeval_eq,mul_comm (ψ' _)] using f4
  · have:=w0_two (show 4≤Fintype.card B by omega) hQ
    rw [epsG,show min (c' - 1 + 1) c'=c' by omega,add_assoc _ ε ε,← two_mul]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right (this.trans (by norm_num)) (by positivity))
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Query Prog Accepts descent)
section
variable {B K W Ω Out St Wit Qs Lab Ctr Str Inp:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K]
  [Fintype W] [Fintype Ω] [Fintype Qs] [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)] {d s As n:ℕ} {E:Ends W R'} {ε₁ εγ εγ₂ εq:ℝ≥0} {ε:ℝ}
  {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom} (path:Dom→List Bool)
  (tag:Inp→Query (W→B) Lab Str) {adv:Prog (Inp ⊕ Lab × Ctr) Lab} (hn:adv.Bound n)
include hn
lemma oracle_state {π:Proto (((Dom→W→B)→State B W Dom St) × Qs)} (fmt:π.Format Str (Lab × (Ctr→Lab)))
    (h0:0≤ε) (hε:Proto.Ground ε _ fmt)
    (h : ∀ U,π.RBR fun tr => (∃ U',(∀ x∈pts tr.2,U' x=U x)∧(tr.1 U').accepts univ (pts tr.2)) →
      ∃ w∈(tr.1 U).extract As Rd,Rel (tr.1 U).st w) :
    Pr (fun H:Inp ⊕ Lab × Ctr→Lab =>
      let log:=runX tag H adv []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w∈(tr.1 (descent log path root)).extract As Rd,Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  (PolyMultLevels.Pr_mono fun H ⟨root,tr,⟨a,c,b1,b2⟩,e⟩ => ⟨root,tr,⟨a,c,b1,c,fun _ _ => rfl,b2⟩,e⟩).trans
    (oracle_knowledgeX (start:=⟨π,fmt⟩) (path:=path) (tag:=tag) (reads:=fun tr => pts tr.2)
      (acc:=fun tr U => ∃ U',(∀ x∈pts tr.2,U' x=U x)∧(tr.1 U').accepts univ (pts tr.2))
      (good:=fun U tr => ∃ w∈(tr.1 U).extract As Rd,Rel (tr.1 U).st w) h0 hε
      (fun tr U U' e k => k.imp fun V k => ⟨fun x hx => (k.1 x hx).trans (e x hx),k.2⟩) h hn)
theorem oracleM {O:Finset W} {ψ : ∀ o,W→R o} {γO:Out→(O→B) →ₗ[B] Fin s→B}
    {π : ∀ o,R o→St→Proto Out}
    (h:((commitM d s O (fun _:Dom→W→B => Subtype.val) id ψ E γO π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel)
    (fmt:(clearM Dom Qs d s O ψ E γO π ε₁ εγ εq).Format Str (Lab × (Ctr→Lab))) (hε:Proto.Ground ε _ fmt) :
    Pr (fun H:Inp ⊕ Lab × Ctr→Lab =>
      let log:=runX tag H adv []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w∈(tr.1 (descent log path root)).extract As Rd,Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=by
  refine oracle_state path tag hn fmt ?_ hε fun U => ?_
  · obtain ⟨⟨γ,h,-⟩,-⟩:=hε
    exact le_trans (by positivity) h
  obtain ⟨bad,b1,b2⟩:=h U
  refine ⟨bad,b1,fun o ho m => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind (π o m.1 m.2) _).1
    ((Proto.rbr_bind _ _).1 (b2 o ho m))).mono fun o' ⟨b,c1,c2⟩ => ⟨b,c1,fun γ hγ g => (c2 γ hγ g).imp
      fun _ k => ⟨k.1,fun q hq ⟨V,e,ha⟩ => k.2 q hq ⟨ha.1,fun a hx => ?_⟩⟩⟩)⟩
  obtain ⟨c,c1,c2,c3⟩:=ha.2 a hx
  obtain rfl:c=a:=Subtype.ext c3
  have c4:=(mem_filter.1 c2).2
  refine ⟨c,c1,mem_filter.2 ⟨mem_univ _,?_⟩,rfl⟩
  simpa only [Agrees,word,e c hx,id] using c4
theorem oracleStaggered {𝒜:Finset K} {π:𝒜 × (W→K)→K→K→degreeLT B d→St→Proto Out}
    (h:((commitStaggered d (fun _:Dom→W→B => Subtype.val) id 𝒜 E π ε₁ εγ εγ₂).bind
      (points As Rd εq pts)).Knowledge Rel)
    (fmt:(clearStaggered Dom Qs d 𝒜 E π ε₁ εγ εγ₂ εq).Format Str (Lab × (Ctr→Lab))) (hε:Proto.Ground ε _ fmt) :
    Pr (fun H:Inp ⊕ Lab × Ctr→Lab =>
      let log:=runX tag H adv []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w∈(tr.1 (descent log path root)).extract As Rd,Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=by
  refine oracle_state path tag hn fmt ?_ hε fun U => ?_
  · obtain ⟨⟨γ,h,-⟩,-⟩:=hε
    exact le_trans (by positivity) h
  obtain ⟨bad,b1,b2⟩:=h U
  refine ⟨bad,b1,fun o ho v => (b2 o ho v).imp fun _ b3 => ⟨b3.1,fun γ₀ h0 m => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind (π o v γ₀ m.1 m.2) _).1 ((Proto.rbr_bind _ _).1 (b3.2 γ₀ h0 m))).mono fun o' ⟨b,c1,c2⟩ =>
      ⟨b,c1,fun γ hγ g => (c2 γ hγ g).imp fun _ k => ⟨k.1,fun q hq ⟨V,e,ha⟩ => k.2 q hq ⟨ha.1,fun a hx => ?_⟩⟩⟩)⟩⟩
  obtain ⟨c,c1,c2,c3⟩:=ha.2 a hx
  obtain rfl:c=a:=Subtype.ext c3
  have c4:=(mem_filter.1 c2).2
  refine ⟨c,c1,mem_filter.2 ⟨mem_univ _,?_⟩,rfl⟩
  simpa only [Agrees,Agrees1,word,e c hx,id] using c4
end
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
lemma convex_drop (c:ℕ→ℤ) (h : ∀ t,2 * c (t + 1)≤c t + c (t + 2)) {e T:ℕ} (hT:e≤T) (h0:c T≤0) :
    c e≤0∨c e + e≤c 0:=by
  by_cases a : ∀ t < e,c (t + 1) < c t
  · refine .inr ?_
    clear hT
    induction e with
    | zero => simp
    | succ e ih => have:=ih fun t ht => a t (by omega); have:=a e (by omega); push_cast; omega
  · push Not at a
    obtain ⟨t,t1,t2⟩:=a
    have up : ∀ k,c (t + k)≤c (t + k + 1):=fun k => by
      induction k with
      | zero => exact t2
      | succ k ih => have:=h (t + k); show c (t + k + 1)≤c (t + k + 2); omega
    have : ∀ k,c e≤c (e + k):=fun k => by
      induction k with
      | zero => rfl
      | succ k ih => have:=up (e + k - t); rw [show t + (e + k - t)=e + k by omega] at this; exact ih.trans this
    have:=this (T - e)
    rw [show e + (T - e)=T by omega] at this
    exact .inl (this.trans h0)
section
variable {A O:Type} [CommRing A] [IsPrincipalIdealRing A] [Fintype O]
lemma bez_one {p:O→A} (h : ∀ g,(∀ o,g∣p o)→g∣1) : ∃ u:O→A,∑ o,u o * p o=1 :=
  Ideal.mem_span_range_iff_exists_fun.1 ((Submodule.IsPrincipal.mem_iff_generator_dvd _).2
    (h _ fun o => (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 (Ideal.subset_span ⟨o,rfl⟩)))
lemma bez_two {p q:O→A} (h : ∀ g,(∀ o,g∣p o)→g∣1) (h' : ∀ g k,(∀ o,g∣q o - k * p o)→g∣1)
    (a b:A) : ∃ u:O→A,∑ o,u o * p o=a ∧ ∑ o,u o * q o=b:=by
  obtain ⟨u,hu⟩:=bez_one h
  obtain ⟨u',hu'⟩:=bez_one fun g => h' g (∑ o,u o * q o)
  simp only [mul_sub,sum_sub_distrib,mul_left_comm _ (∑ o,u o * q o),← mul_sum] at hu'
  refine ⟨fun o => a * u o + (b - a * ∑ o,u o * q o) * (u' o - (∑ o,u' o * p o) * u o),?_,?_⟩ <;>
    simp only [add_mul,sub_mul (u' _),mul_assoc,sum_add_distrib,← mul_sum,sum_sub_distrib]
  · rw [hu]; ring
  · linear_combination (b - a * ∑ o,u o * q o) * hu'
end
variable {B W:Type} [Field B] [Fintype B] [Fintype W] {d:ℕ}
lemma below_iff {j:ℕ} {a:Vec B W}:Below d j a↔a∈SampledLists.Lw d j:=by
  simp only [Below,degree_lt_iff_coeff_zero,SampledLists.xp_iff]; rfl
theorem isPlane_iff {lam:ℕ} {Pl:Submodule B[X] (Vec B W)}:IsPlane d lam Pl↔SampledLists.IsPl d lam Pl:=by
  simp only [IsPlane,below_iff,degree_lt_iff_coeff_zero,SampledLists.xp_iff]
  constructor
  · rintro ⟨a,a',N,N',rfl,h1,h2,h3,h4⟩
    refine ⟨a,a',N,N',⟨h1,?_,?_,fun f f' j => (h3 f f' j).1,fun c ⟨f,f0,hf⟩ => h4 f c f0 hf,h2⟩,rfl⟩
    · simpa using (h3 1 0 (N + 1)).2 ⟨fun n e => by rw [coeff_one,ite_eq_right (by omega)],by simp⟩
    · simpa using (h3 0 1 (N' + 1)).2 ⟨by simp,fun n e => by rw [coeff_one,ite_eq_right (by omega)]⟩
  · rintro ⟨a,a',N,N',h,rfl⟩
    exact ⟨a,a',N,N',rfl,h.sum,h.p,fun f f' j => ⟨h.pd f f' j,
      fun k => add_mem (SampledLists.Lw_smul h.m1 k.1) (SampledLists.Lw_smul h.m2 k.2)⟩,fun f c f0 hf => h.sat ⟨f,f0,hf⟩⟩
lemma deg_X_mul {f:B[X]} {n:ℕ}:degree (X * f) < (n + 1:ℕ)↔f.degree < n:=by
  simp only [degree_lt_iff_coeff_zero]
  refine ⟨fun h m hm => by simpa using h (m + 1) (by omega),fun h m hm => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ k,m=k + 1:=⟨m - 1,by omega⟩
  simpa using h m (by omega)
lemma rank_degLT (n:ℕ):finrank B (degreeLT B n)=n:=by
  rw [(degreeLTEquiv B n).finrank_eq,finrank_fin_fun]
variable (B W d) in
noncomputable def zIncl (t:ℕ):degreeLT B (d + t) × (W→degreeLT B t) →ₗ[B] Vec B W :=
  (Submodule.subtype _).prodMap (LinearMap.compLeft (Submodule.subtype _) W)
lemma zIncl_inj (t:ℕ):Function.Injective (zIncl B W d t):=fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (funext fun i => Subtype.ext (congrFun (congrArg Prod.snd h) i))
lemma mem_zIncl {t:ℕ} {z:Vec B W}:z∈LinearMap.range (zIncl B W d t) ↔
    z.1.degree < (d + t:ℕ) ∧ ∀ i,(z.2 i).degree < t :=
  ⟨by rintro ⟨y,rfl⟩; exact ⟨mem_degreeLT.1 y.1.2,fun i => mem_degreeLT.1 (y.2 i).2⟩,
    fun h => ⟨(⟨z.1,mem_degreeLT.2 h.1⟩,fun i => ⟨z.2 i,mem_degreeLT.2 (h.2 i)⟩),rfl⟩⟩
lemma rank_pi (t:ℕ):finrank B (W→degreeLT B t)=Fintype.card W * t:=by
  have:Module.Finite B (degreeLT B t):=Module.Finite.of_finite
  rw [finrank_pi_fintype]; simp [rank_degLT]
variable {lam N1 N2:ℕ} {e1 e2:Vec B W}
lemma lead_indep (h:SampledLists.PB d lam e1 e2 N1 N2) {s t:B} (e:s • SampledLists.ld d N1 e1 + t • SampledLists.ld d N2 e2=0) :
    s=0∧t=0:=by
  obtain ⟨a1,a2⟩:=SampledLists.xp_c (j:=N1 + N2) (N:=N1) (s:=s) (.inl (by omega))
  obtain ⟨b1,b2⟩:=SampledLists.xp_c (j:=N1 + N2) (N:=N2) (s:=t) (.inl (by omega))
  have:=h.pd _ _ _ (SampledLists.ld_zero (add_mem (SampledLists.Lw_smul h.m1 a1) (SampledLists.Lw_smul h.m2 b1)) (by
    rw [map_add,SampledLists.ld_smul h.m1 a1,SampledLists.ld_smul h.m2 b1,a2,b2,e]))
  exact ⟨a2 ▸ SampledLists.xp_iff.2 this.1 _ le_rfl,b2 ▸ SampledLists.xp_iff.2 this.2 _ le_rfl⟩
lemma phi_apply (z:Vec B W):defect (fun i => (e1.2 i,e2.2 i)) (e1.1,e2.1) z =
    (∑ i,z.2 i * e1.2 i - z.1 * e1.1,∑ i,z.2 i * e2.2 i - z.1 * e2.1):=by
  rw [defect_apply]; ext1 <;> simp [Prod.fst_sum,Prod.snd_sum]
lemma phi_onto (h:SampledLists.PB d lam e1 e2 N1 N2) (y:B[X] × B[X]) :
    ∃ z:Vec B W,defect (fun i => (e1.2 i,e2.2 i)) (e1.1,e2.1) z=y:=by
  have key : ∀ g c1 c2:B[X],(∀ o:Option W,g∣c1 * o.elim e1.1 e1.2 + c2 * o.elim e2.1 e2.2) →
      g∣c1∧g∣c2:=fun g c1 c2 k => by
    choose a ha using k
    have e:g • ((a none,fun i => a (some i)):Vec B W)=c1 • e1 + c2 • e2 :=
      Prod.ext (ha none).symm (funext fun i => (ha (some i)).symm)
    by_cases g0:g=0
    · rw [g0,zero_smul] at e
      simpa [g0] using SampledLists.ind_of h.pd c1 c2 e.symm
    · exact h.dvd g0 e
  obtain ⟨u,u1,u2⟩:=bez_two (p:=fun o:Option W => o.elim e1.1 e1.2) (q:=fun o => o.elim e2.1 e2.2)
    (fun g k => (key g 1 0 fun o => by simpa using k o).1)
    (fun g c k => (key g (-c) 1 fun o => by convert k o using 1; ring).2) y.1 y.2
  refine ⟨(-u none,fun i => u (some i)),?_⟩
  rw [Fintype.sum_option] at u1 u2
  rw [phi_apply]
  ext1
  · simpa [add_comm] using u1
  · simpa [add_comm] using u2
lemma lower_one {a:Vec B W} {N t:ℕ} (ha:a∈SampledLists.Lw d (N + 1)) {u:Option W→B} {y:B[X]}
    (hy:y.degree < (t + 1 + N:ℕ)) (hu : ∑ o,u o * SampledLists.ld d N a o=y.coeff (t + N)) :
    degree (y - (∑ i,X ^ t * C (u (some i)) * a.2 i - X ^ t * (-C (u none) * X ^ d) * a.1)) < (t + N:ℕ):=by
  have e : ∑ i,X ^ t * C (u (some i)) * a.2 i - X ^ t * (-C (u none) * X ^ d) * a.1 =
      X ^ t * ∑ o,C (u o) * SampledLists.emb d a o:=by
    rw [Fintype.sum_option,mul_add,mul_sum]
    simp only [SampledLists.emb,Option.elim,mul_assoc]; ring
  rw [e]
  rw [degree_lt_iff_coeff_zero] at hy ⊢
  intro m hm
  obtain ⟨k,rfl⟩ : ∃ k,m=k + t:=⟨m - t,by omega⟩
  rw [coeff_sub,coeff_X_pow_mul,finsetSum_coeff]
  simp only [coeff_C_mul]
  rcases (show k=N∨N + 1≤k by omega) with rfl | c
  · rw [add_comm,← hu]; exact sub_self _
  · rw [hy _ (by omega),sum_eq_zero fun o _ => by rw [SampledLists.mem_Lw.1 ha o k c,mul_zero],sub_self]
lemma phi_big (h:SampledLists.PB d lam e1 e2 N1 N2) (e:ℕ) : ∃ T,e≤T ∧
    (degreeLT B (T + N1)).prod (degreeLT B (T + N2))≤(LinearMap.range (zIncl B W d T)).map
      ((defect (fun i => (e1.2 i,e2.2 i)) (e1.1,e2.1)).restrictScalars B):=by
  choose z hz using phi_onto h
  obtain ⟨T0,hT0⟩:=Finite.exists_le fun y:degreeLT B (0 + N1) × degreeLT B (0 + N2) =>
    (z (y.1,y.2)).1.natDegree + ∑ i,((z (y.1,y.2)).2 i).natDegree + 1
  refine ⟨T0 + e,by omega,?_⟩
  suffices ∀ t≤T0 + e,(degreeLT B (t + N1)).prod (degreeLT B (t + N2))≤(LinearMap.range
    (zIncl B W d (T0 + e))).map ((defect (fun i => (e1.2 i,e2.2 i)) (e1.1,e2.1)).restrictScalars B) from
    this _ le_rfl
  intro t
  induction t with
  | zero =>
    intro _ y hy
    have:(z y).1.natDegree + ∑ i,((z y).2 i).natDegree + 1≤T0:=hT0 (⟨y.1,hy.1⟩,⟨y.2,hy.2⟩)
    refine ⟨z y,mem_zIncl.2 ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (by omega)),fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr ?_)⟩,hz y⟩
    have:=single_le_sum (f:=fun i => ((z y).2 i).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  | succ t ih =>
    intro ht y hy
    obtain ⟨u,u1,u2⟩:=bez_two (p:=SampledLists.ld d N1 e1) (q:=SampledLists.ld d N2 e2)
      (fun g k => (Ne.isUnit fun g0 => one_ne_zero (lead_indep h (s:=1) (t:=0)
        (funext fun o => by simpa [g0] using k o)).1).dvd)
      (fun g c k => (Ne.isUnit fun g0 => one_ne_zero (lead_indep h (s := -c) (t:=1) (funext fun o => by
        have:=k o
        rw [g0,zero_dvd_iff] at this
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
        linear_combination this)).2).dvd) (y.1.coeff (t + N1)) (y.2.coeff (t + N2))
    let w:Vec B W:=(X ^ t * (-C (u none) * X ^ d),fun i => X ^ t * C (u (some i)))
    have hw:w∈LinearMap.range (zIncl B W d (T0 + e)):=mem_zIncl.2
      ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (lt_of_le_of_lt (b:=t + d) (by dsimp only [w]; compute_degree) (by omega))),
        fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr (lt_of_le_of_lt (b:=t) (by dsimp only [w]; compute_degree) (by omega)))⟩
    have:=ih (by omega) (x:=y - defect (fun i => (e1.2 i,e2.2 i)) (e1.1,e2.1) w) (by
      rw [phi_apply]
      exact ⟨mem_degreeLT.2 (lower_one h.m1 (mem_degreeLT.1 hy.1) u1),
        mem_degreeLT.2 (lower_one h.m2 (mem_degreeLT.1 hy.2) u2)⟩)
    simpa using add_mem this (Submodule.mem_map_of_mem hw)
theorem meets_le {lam e:ℕ} {Pl:Submodule B[X] (Vec B W)} (h:SampledLists.IsPl d lam Pl) :
    Pr (Meets d (e:=e) Pl)≤1 / (Fintype.card B:ℝ) ^ (e + min lam e):=by
  obtain ⟨e1,e2,N1,N2,h,rfl⟩:=h
  have fin : ∀ t,Module.Finite B (degreeLT B t):=fun t => Module.Finite.of_finite
  obtain ⟨Φ,hΦ⟩ : ∃ Φ:Vec B W →ₗ[B[X]] B[X] × B[X],Φ=defect (fun i => (e1.2 i,e2.2 i)) (e1.1,e2.1) :=
    ⟨_,rfl⟩
  obtain ⟨S,hS⟩ : ∃ S:ℕ→Submodule B (Vec B W),
    ∀ t,S t=LinearMap.range (zIncl B W d t) ⊓ LinearMap.ker (Φ.restrictScalars B):=⟨_,fun _ => rfl⟩
  have mS : ∀ {t z},z∈S t↔(z.1.degree < (d + t:ℕ) ∧ ∀ i,(z.2 i).degree < t)∧Φ z=0:=by
    intro t z; rw [hS,← mem_zIncl]; rfl
  have fS : ∀ t,FiniteDimensional B (S t):=fun t => by rw [hS]; infer_instance
  set mX:Vec B W →ₗ[B] Vec B W:=Algebra.lsmul B B (Vec B W) (X:B[X]) with hX
  have inj:Function.Injective mX:=(injective_iff_map_eq_zero _).2 fun u k =>
    (smul_eq_zero.1 k).resolve_left X_ne_zero
  have mXS : ∀ {t z},mX z∈S (t + 1)↔z∈S t:=by
    intro t z
    rw [mS,mS,show Φ (mX z)=(X:B[X]) • Φ z from Φ.map_smul _ _,smul_eq_zero,or_iff_right X_ne_zero,
      ← deg_X_mul (n:=d + t),forall_congr' fun i => (deg_X_mul (f:=z.2 i) (n:=t)).symm]
    rfl
  have conv : ∀ t,2 * finrank B (S (t + 1))≤finrank B (S t) + finrank B (S (t + 2)):=fun t => by
    have r1:=Submodule.finrank_sup_add_finrank_inf_eq (S (t + 1)) ((S (t + 1)).map mX)
    have r2:=(Submodule.equivMapOfInjective _ inj (S (t + 1))).finrank_eq
    have r3:finrank B (S (t + 1) ⊓ (S (t + 1)).map mX:Submodule B _)≤finrank B (S t) :=
      le_trans (Submodule.finrank_mono (by rintro _ ⟨h1,a,-,rfl⟩; exact ⟨a,mXS.1 h1,rfl⟩))
        (Submodule.finrank_map_le mX (S t))
    have r4:finrank B (S (t + 1) ⊔ (S (t + 1)).map mX:Submodule B _)≤finrank B (S (t + 2)) :=
      Submodule.finrank_mono (sup_le (fun z hz => mS.2 ⟨⟨PolyMultLevels.deg_lt_mono (mS.1 hz).1.1 (by omega),
        fun i => PolyMultLevels.deg_lt_mono ((mS.1 hz).1.2 i) (by omega)⟩,(mS.1 hz).2⟩)
        (by rintro _ ⟨a,ha,rfl⟩; exact mXS.2 ha))
    omega
  have s0:finrank B (S 0)=0:=Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun z hz => by
    obtain ⟨⟨-,a⟩,b⟩:=mS.1 hz
    have a:z.2=0:=funext fun i => by simpa using a i
    rw [hΦ,phi_apply,a] at b
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_sub,Prod.mk_eq_zero,neg_eq_zero,mul_eq_zero] at b
    exact Prod.ext (h.p.elim b.1.resolve_right b.2.resolve_right) a)
  obtain ⟨T,T1,T2⟩:=phi_big h e
  have r1:=SampledLists.rank_null (Φ.restrictScalars B) (LinearMap.range (zIncl B W d T))
  rw [← hS,LinearMap.finrank_range_of_inj (zIncl_inj T),finrank_prod,rank_pi,rank_degLT] at r1
  have r2:=Submodule.finrank_mono T2
  rw [← hΦ,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,rank_degLT,rank_degLT] at r2
  have r3:=h.sum
  have key:=convex_drop (fun t => finrank B (S t) + t + lam - (Fintype.card W * t:ℕ))
    (fun t => by have:=conv t; push_cast; nlinarith) T1 (by omega)
  simp only [s0,mul_zero] at key
  have q:=Q_gt (B:=B)
  let U':=((S e).comap (zIncl B W d e)).map (LinearMap.snd B _ _)
  have r4:finrank B U'≤finrank B (S e):=(Submodule.finrank_map_le _ _).trans
    ((Submodule.equivMapOfInjective _ (zIncl_inj e) _).finrank_eq.le.trans
      (Submodule.finrank_mono (Submodule.map_comap_le _ _)))
  refine (PolyMultLevels.Pr_mono (F:=fun z => z∈U') ?_).trans ?_
  · rintro z ⟨z₀,h0,hz⟩
    refine ⟨(⟨z₀,h0⟩,z),mS.2 ⟨mem_zIncl.1 ⟨_,rfl⟩,?_⟩,rfl⟩
    have a : ∑ i,e1.2 i * (z i).1 - e1.1 * z₀=0:=hz SampledLists.sp1
    have b : ∑ i,e2.2 i * (z i).1 - e2.1 * z₀=0:=hz SampledLists.sp2
    rw [hΦ,phi_apply]
    simp only [mul_comm (e1.2 _),mul_comm (e2.2 _),mul_comm e1.1,mul_comm e2.1] at a b
    exact Prod.ext a b
  · rw [Pr_cast,SampledLists.Pr_subm,rank_pi]
    push_cast
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q.le (by omega))
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace SampledLists
open PinProtocolCounts
variable {F R K:Type} [Field F] [Fintype F] [Fintype R] [Field K] [Algebra F K]
lemma det_li {a b c:PG F R} {i k} {ξ:K} (d:aeval ξ (det3 a b c i k)≠0) :
    LinearIndependent K fun t => evx F R ξ (![c,b,a] t) :=
  Fintype.linearIndependent_iff.2 fun s e => by
    have e1:=congrArg Prod.fst e
    have e2:=congrFun (congrArg Prod.snd e) i
    have e3:=congrFun (congrArg Prod.snd e) k
    simp [Fin.sum_univ_three,evx] at e1 e2 e3
    simp only [det3,cross,map_add,map_sub,map_mul] at d
    intro t
    refine (mul_eq_zero.1 ?_).resolve_right d
    fin_cases t
    · show s 0 * _=0
      linear_combination (aeval ξ (a.2 i) * aeval ξ (b.2 k) - aeval ξ (a.2 k) * aeval ξ (b.2 i)) * e1 +
        (aeval ξ (a.2 k) * aeval ξ b.1 - aeval ξ (b.2 k) * aeval ξ a.1) * e2 -
        (aeval ξ (a.2 i) * aeval ξ b.1 - aeval ξ (b.2 i) * aeval ξ a.1) * e3
    · show s 1 * _=0
      linear_combination (aeval ξ (c.2 i) * aeval ξ (a.2 k) - aeval ξ (c.2 k) * aeval ξ (a.2 i)) * e1 +
        (aeval ξ (c.2 k) * aeval ξ a.1 - aeval ξ (a.2 k) * aeval ξ c.1) * e2 -
        (aeval ξ (c.2 i) * aeval ξ a.1 - aeval ξ (a.2 i) * aeval ξ c.1) * e3
    · show s 2 * _=0
      linear_combination (aeval ξ (b.2 i) * aeval ξ (c.2 k) - aeval ξ (b.2 k) * aeval ξ (c.2 i)) * e1 +
        (aeval ξ (b.2 k) * aeval ξ c.1 - aeval ξ (c.2 k) * aeval ξ b.1) * e2 -
        (aeval ξ (b.2 i) * aeval ξ c.1 - aeval ξ (c.2 i) * aeval ξ b.1) * e3
end SampledLists
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false)
open SampledLists (evx satX satu det3)
open PinProtocolCounts (Fit cross)
lemma nest {α:Type} (H:Finset α) {f g:α→ℝ} (hf : ∀ a,0≤f a) (hg : ∀ a,0≤g a) (P:α→Prop)
    [DecidablePred P] {e m:ℝ} (hm:0≤m) (h1:e ≤ ∑ a∈H with P a,f a) (h2 : ∀ a∈H,P a→m≤g a) :
    e * m ≤ ∑ a∈H,f a * g a :=
  calc e * m≤(∑ a∈H with P a,f a) * m:=by gcongr
    _ ≤ ∑ a∈H with P a,f a * g a:=by
      rw [sum_mul]
      exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h2 a (mem_filter.1 ha).1 (mem_filter.1 ha).2) (hf a)
    _≤_:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => mul_nonneg (hf a) (hg a)
lemma ind_nonneg (p:Prop) [Decidable p]:(0:ℝ)≤ if p then 1 else 0:=by split_ifs <;> norm_num
lemma Ex_ind {Ω:Type} [Fintype Ω] (p:Ω→Prop) [DecidablePred p] :
    Ex (fun o => if p o then 1 else 0)=Pr p:=by rw [PolyMultLevels.Pr_eq_sum,Ex]; congr!
lemma pack_count {α ι:Type} [Fintype ι] (F:Finset α) (S:α→Finset ι) {m j:ℕ} (hm : ∀ a∈F,m ≤ #(S a))
    (h : ∀ a∈F,∀ b∈F,a≠b → #(S a∩S b) < j):(Finset.card F) * m.choose j≤(Fintype.card ι).choose j:=by
  have:=card_le_card (show F.biUnion (fun a => powersetCard j (S a)) ⊆ powersetCard j univ from
    biUnion_subset.2 fun a _ => powersetCard_mono (subset_univ _))
  rw [card_biUnion fun a ha b hb e => disjoint_left.2 fun T h1 h2 => by
    have:=card_le_card (subset_inter (mem_powersetCard.1 h1).1 (mem_powersetCard.1 h2).1)
    have:=h a ha b hb e
    have:=(mem_powersetCard.1 h1).2
    omega,card_powersetCard,card_univ] at this
  refine le_trans ?_ this
  rw [← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun a ha => by rw [card_powersetCard]; exact Nat.choose_le_choose _ (hm a ha)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n As r:ℕ} {x:ι→B} {U:ι→W→B} {𝒜:Finset K}
lemma dfit {ξ v:K} {ψ:W→K} {φ:Vec B W} :
    defect (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) φ=0↔Fit ξ ψ v φ:=by
  rw [defect_alg,LinearEquiv.map_eq_zero_iff,sub_eq_zero,Fit]
  simp only [mul_comm]
lemma card_K:(Fintype.card K:ℝ)=Fintype.card B ^ finrank B K:=by
  have:Module.Finite B K:=Module.Finite.of_finite
  exact_mod_cast Module.card_eq_pow_finrank
lemma Pr_fit {m:ℕ} {y:Fin (m + 1)→K × (W→K)} (h:LinearIndependent K y) :
    Pr (fun ψ:W→K => ∃ v,∀ t,∑ i,ψ i * (y t).2 i=v * (y t).1)≤1 / (Fintype.card K:ℝ) ^ m:=by
  let L:K × (W→K) →ₗ[K] Fin (m + 1)→K :=
    { toFun:=fun p t => ∑ i,p.2 i * (y t).2 i - p.1 * (y t).1
      map_add':=fun a b => by funext t; simp [add_mul,sum_add_distrib]; ring
      map_smul':=fun c a => by funext t; simp [mul_sub,mul_sum,mul_assoc] }
  have onto:LinearMap.range L = ⊤ := by
    by_contra z
    obtain ⟨f,f0,hf⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 z)
    have k : ∀ p,∑ t,L p t • f (fun j => if t=j then 1 else 0)=0:=fun p =>
      (LinearMap.pi_apply_eq_sum_univ f (L p)).symm.trans (hf ⟨p,rfl⟩)
    have:=Fintype.linearIndependent_iff.1 h (fun t => f fun j => if t=j then 1 else 0) (Prod.ext
      (by simpa [L,Prod.fst_sum,mul_comm] using k (-1,0)) (funext fun i => by
        simpa [L,Prod.snd_sum,mul_comm,Pi.single_apply] using k (0,Pi.single i 1)))
    exact f0 (LinearMap.ext fun u => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [this])
  have r1:=LinearMap.finrank_range_add_finrank_ker L
  rw [onto,finrank_top,finrank_fin_fun,finrank_prod,finrank_self] at r1
  have r2:=Submodule.finrank_map_le (LinearMap.snd K K (W→K)) (LinearMap.ker L)
  have q:=Q_gt (B:=K)
  refine (Pr_mono (F:=fun ψ => ψ∈(LinearMap.ker L).map (LinearMap.snd K K (W→K)))
    fun ψ ⟨v,hv⟩ => ⟨(v,ψ),funext fun t => sub_eq_zero.2 (hv t),rfl⟩).trans ?_
  rw [Pr_cast,SampledLists.Pr_subm]
  push_cast
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q.le (by omega))
lemma p3_nonneg (Q d r e a:ℕ):0≤p3 Q d r e a:=by unfold p3; positivity
theorem three_det {a b c:Vec B W} {f:B[X]} (f0:f≠0) (hf:f.natDegree≤2 * d + 3 * (r + 1))
    (h : ∀ ξ:K,aeval ξ f≠0→LinearIndependent K ![evx B W ξ a,evx B W ξ b] → ∃ y:Fin 3→K × (W→K),
      LinearIndependent K y ∧ ∀ ψ v,Fit ξ ψ v a→Fit ξ ψ v b→Fit ξ ψ v c →
        ∃ v',∀ t,∑ i,ψ i * (y t).2 i=v' * (y t).1) :
    Pr (fun o:𝒜 × (W→K) => LinearIndependent K ![evx B W o.1.1 a,evx B W o.1.1 b] ∧
      ∃ v,Fit o.1.1 o.2 v a∧Fit o.1.1 o.2 v b∧Fit o.1.1 o.2 v c) ≤
      p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜):=by
  refine (PolyMultLevels.Pr_prod_le (Bad:=fun ξ:𝒜 => aeval ξ.1 f=0) (p:=1 / (Fintype.card K:ℝ) ^ 1)
    (q:=1 / (Fintype.card K:ℝ) ^ 2) (by positivity) (by positivity) (fun ξ _ => ?_) fun ξ z => ?_).trans ?_
  · by_cases i:LinearIndependent K ![evx B W ξ.1 a,evx B W ξ.1 b]
    · exact (Pr_mono fun ψ ⟨_,v,h1,h2,_⟩ => ⟨v,Fin.forall_fin_two.2 ⟨h1,h2⟩⟩).trans (Pr_fit i)
    · rw [Pr_false fun _ h => i h.1]; positivity
  · by_cases i:LinearIndependent K ![evx B W ξ.1 a,evx B W ξ.1 b]
    · obtain ⟨y,y1,y2⟩:=h ξ z i
      exact (Pr_mono fun ψ ⟨_,v,h1,h2,h3⟩ => y2 ψ v h1 h2 h3).trans (Pr_fit y1)
    · rw [Pr_false fun _ h => i h.1]; positivity
  · have:=Pr_root 𝒜 f0 hf
    rw [p3,← card_K,add_div,pow_one,div_div 1,← sq,mul_one_div]
    gcongr
lemma det_data {a b c:Vec B W} (ha:nrm d a≤r + 1) (hb:nrm d b≤r + 1) (hc:nrm d c≤r + 1)
    (a0:a.1≠0) (ab:cross a b≠0) (h:c∉satu (Submodule.span B[X] {a,b})) : ∃ f:B[X],f≠0 ∧
    f.natDegree≤2 * d + 3 * (r + 1) ∧ ∀ ξ:K,aeval ξ f≠0 → ∃ y:Fin 3→K × (W→K),
      LinearIndependent K y ∧ ∀ ψ v,Fit ξ ψ v a→Fit ξ ψ v b→Fit ξ ψ v c →
        ∃ v',∀ t,∑ i,ψ i * (y t).2 i=v' * (y t).1:=by
  obtain ⟨i,k,z⟩:=SampledLists.det3_ne a0 ab h
  have:=SampledLists.det3_deg (κ:=d) (SampledLists.Lw_nrm a) (SampledLists.Lw_nrm b) (SampledLists.Lw_nrm c) z
  rw [nrm_eq] at ha hb hc
  refine ⟨_,z,by omega,fun ξ e => ⟨_,SampledLists.det_li e,fun ψ v h1 h2 h3 => ⟨v,fun t => ?_⟩⟩⟩
  fin_cases t
  exacts [h3,h2,h1]
theorem three {a b c:Vec B W} (ha:nrm d a≤r + 1) (hb:nrm d b≤r + 1) (hc:nrm d c≤r + 1)
    (a0:a.1≠0) (ab:cross a b≠0) (h:c∉satu (Submodule.span B[X] {a,b})) :
    Pr (fun o:𝒜 × (W→K) => LinearIndependent K ![evx B W o.1.1 a,evx B W o.1.1 b] ∧
      ∃ v,Fit o.1.1 o.2 v a∧Fit o.1.1 o.2 v b∧Fit o.1.1 o.2 v c) ≤
      p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜):=by
  obtain ⟨f,f0,f1,f2⟩:=det_data (K:=K) ha hb hc a0 ab h
  exact three_det f0 f1 fun ξ z _ => f2 ξ z
lemma ind_at {ξ:K} {a b:Vec B W} {i:W} (h:aeval ξ (cross a b i)≠0) :
    LinearIndependent K ![evx B W ξ a,evx B W ξ b]:=by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e1:s * aeval ξ a.1 + t * aeval ξ b.1=0:=congrArg Prod.fst e
  have e2:s * aeval ξ (a.2 i) + t * aeval ξ (b.2 i)=0:=congrFun (congrArg Prod.snd e) i
  simp only [cross,map_sub,map_mul] at h
  exact ⟨(mul_eq_zero.1 (by linear_combination aeval ξ b.1 * e2 - aeval ξ (b.2 i) * e1)).resolve_right h,
    (mul_eq_zero.1 (by linear_combination aeval ξ (a.2 i) * e1 - aeval ξ a.1 * e2)).resolve_right h⟩
lemma sat_kill {ξ v:K} {ψ:W→K} {a b c:Vec B W} (h:LinearIndependent K ![evx B W ξ a,evx B W ξ b])
    (ha:Fit ξ ψ v a) (hb:Fit ξ ψ v b) (hc:c∈satu (Submodule.span B[X] {a,b})):Fit ξ ψ v c:=by
  have:Module.Finite B K:=Module.Finite.of_finite
  obtain ⟨f,f0,hf⟩:=hc
  induction hn:f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  by_cases z:aeval ξ f=0
  · obtain ⟨s,t,e⟩:=Submodule.mem_span_pair.1 hf
    have:=congrArg (evx B W ξ) e
    rw [map_add,SampledLists.evx_smul,SampledLists.evx_smul,SampledLists.evx_smul,z,zero_smul] at this
    obtain ⟨s0,t0⟩:=LinearIndependent.pair_iff.1 h _ _ this
    obtain ⟨f,rfl⟩:=minpoly.dvd B ξ z
    obtain ⟨s,rfl⟩:=minpoly.dvd B ξ s0
    obtain ⟨t,rfl⟩:=minpoly.dvd B ξ t0
    have m0:=left_ne_zero_of_mul f0
    have:=minpoly.natDegree_pos (A:=B) (x:=ξ) (.of_finite B _)
    rw [natDegree_mul m0 (right_ne_zero_of_mul f0)] at hn
    rw [mul_smul,mul_smul,mul_smul,← smul_add] at e
    exact ih _ (by omega) f (right_ne_zero_of_mul f0)
      (Submodule.mem_span_pair.2 ⟨s,t,smul_right_injective _ m0 e⟩) rfl
  · have:Fit ξ ψ v (f • c):=SampledLists.pair_le (P:=SampledLists.Kth B ξ ψ v) ha hb hf
    simp only [Fit,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,map_mul,Prod.smul_fst,
      mul_left_comm _ (aeval ξ f),← mul_sum] at this
    exact mul_left_cancel₀ z this
lemma Z_at {ξ:K} (hξ:IsGenerator B ξ) (he:1 < finrank B K) (S:Finset ι):aeval ξ (Z x S)≠0:=by
  rw [Z,map_prod]
  exact prod_ne_zero_iff.2 fun p _ z => absurd (gen_root hξ (X_sub_C_ne_zero _) z) (by simpa using he)
lemma cong_pts {ξ:K} (hξ:IsGenerator B ξ) (he:1 < finrank B K) {S:Finset ι} (hS:Tr x S) {f:B[X]}
    (f0:f≠0) (h1:aeval ξ f=0) (h2 : ∀ p∈S,f.eval (x p)=0):(Finset.card S) + finrank B K≤f.natDegree:=by
  obtain ⟨g,rfl⟩:=PinProtocolCounts.Z_dvd hS h2
  rw [map_mul] at h1
  have:=gen_root hξ (right_ne_zero_of_mul f0) ((mul_eq_zero.1 h1).resolve_left (Z_at hξ he S))
  rw [natDegree_mul (left_ne_zero_of_mul f0) (right_ne_zero_of_mul f0),PinProtocolCounts.Z_deg]
  omega
lemma sat_pair {a b φ φ':Vec B W} (h:φ∈satX (Submodule.span B[X] {a,b}))
    (h':φ'∈satX (Submodule.span B[X] {a,b})) (e:cross φ φ'≠0) :
    satX (Submodule.span B[X] {a,b})≤satX (Submodule.span B[X] {φ,φ'}) :=
  SampledLists.satX_le (SampledLists.sat_swap (LinearIndependent.pair_iff.1 (indep_of_cross e)) h h')
lemma ws_nonneg (Q n s:ℕ) (t:ℕ × ℕ):0≤ws Q n s t:=by unfold ws; positivity
lemma class_le (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (he:max r 1 < finrank B K) {ξ:K}
    (hξ:IsGenerator B ξ) (low:Finset (ℕ × ℕ)) {a:Vec B W} (ha:a∈cands d x U As r)
    (F:Finset (Vec B W)) (hF : ∀ b∈F,b∈cands d x U As r∧(nrm d b,miss x U As b)∉low ∧
      ∀ i,aeval ξ (cross a b i)=0) :
    ∑ b∈F,ws (Fintype.card B) n 2 (nrm d b,miss x U As b)≤CC (Fintype.card B) n d As r (finrank B K) low:=by
  rw [max_lt_iff] at he
  have a0:aeval ξ a.1≠0:=fun z => by
    have:=gen_root hξ (mem_cands.1 ha).1.1.ne_zero z
    have:=(mem_cands.1 ha).2
    have:a.1.natDegree≤nrm d a:=le_max_left _ _
    omega
  have tr : ∀ b:Vec B W,∃ S,Tr x S∧(∀ p∈S,Fits x U b p)∧As - miss x U As b≤(Finset.card S):=fun b => by
    obtain ⟨T,h1,h2,h3⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=x)
      (({p | Fits x U b p}:Finset ι):Set ι) (({p | Fits x U b p}:Finset ι).image x)
      (by rw [coe_image]; exact Set.surjOn_image _ _)
    refine ⟨T,h2,fun p hp => (mem_filter.1 (h1 hp)).2,?_⟩
    rw [miss,← h3,card_image_of_injOn h2]; omega
  choose S s1 s2 s3 using tr
  rw [← sum_fiberwise_of_maps_to (t:=types r \ low) (g:=fun b => (nrm d b,miss x U As b)) fun b hb => by
    have:=(mem_cands.1 (hF b hb).1).2
    exact mem_sdiff.2 ⟨by simp only [types,mem_filter,mem_product,mem_range]; omega,(hF b hb).2.1⟩]
  refine sum_le_sum fun t ht => ?_
  have t1:t.1 + t.2≤r:=(mem_filter.1 (mem_sdiff.1 ht).1).2
  rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2],sum_const,nsmul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (ws_nonneg _ _ _ _)
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  have:=pack_count {b∈F | (nrm d b,miss x U As b)=t} S (m:=As - t.2) (j:=d + 1 + 2 * t.1 - finrank B K)
    (fun b hb => by rw [← (mem_filter.1 hb).2]; exact s3 b) fun b hb c hc ne => by
      obtain ⟨b1,b2⟩:=mem_filter.1 hb
      obtain ⟨c1,c2⟩:=mem_filter.1 hc
      obtain ⟨i,hi⟩:=Function.ne_iff.1 fun z => ne (PinProtocolCounts.red_eq (isFrac_iff.1 (mem_cands.1 (hF b b1).1).1)
        (isFrac_iff.1 (mem_cands.1 (hF c c1).1).1) z)
      have:=PinProtocolCounts.cross_deg (κ:=d) (N:=t.1) (congrArg Prod.fst b2).le (congrArg Prod.fst c2).le i
      have:=cong_pts hξ he.2 (S:=S b∩S c) (PinProtocolCounts.Tr.mono (s1 b) inter_subset_left) hi (by
        have e1:=(hF b b1).2.2 i
        have e2:=(hF c c1).2.2 i
        simp only [cross,map_sub,map_mul] at e1 e2 ⊢
        refine mul_left_cancel₀ a0 ?_
        linear_combination aeval ξ b.1 * e2 - aeval ξ c.1 * e1) fun p hp => by
        simp only [cross,eval_sub,eval_mul,← s2 b p (mem_inter.1 hp).1 i,← s2 c p (mem_inter.1 hp).2 i]; ring
      omega
  exact_mod_cast this.trans (Nat.choose_le_choose _ hn)
theorem highs (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (he:max r 1 < finrank B K)
    (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) (low:Finset (ℕ × ℕ)) {es:ℝ} (hes:0 < es) :
    Pr (fun o:𝒜 × (W→K) => ¬ ∀ v:K,∃ P₁:Submodule B[X] (Vec B W),
      (∀ φ∈P₁,∀ φ'∈P₁,PinProtocolCounts.cross φ φ'≠0→P₁≤SampledLists.satX (Submodule.span B[X] {φ,φ'})) ∧
      ∑ φ∈cands d x U As r with (nrm d φ,miss x U As φ)∉low ∧
          defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) φ=0∧φ∉P₁,
        ws (Fintype.card B) n 2 (nrm d φ,miss x U As φ)≤es + CC (Fintype.card B) n d As r (finrank B K) low) ≤
      term3 (Fintype.card B) n d As r (finrank B K) low (Finset.card 𝒜) es:=by
  obtain ⟨f,hf⟩ : ∃ f:Vec B W→ℝ,∀ φ,f φ=ws (Fintype.card B) n 2 (nrm d φ,miss x U As φ) :=
    ⟨_,fun _ => rfl⟩
  have f0 : ∀ φ,0≤f φ:=fun φ => hf φ ▸ ws_nonneg _ _ _ _
  obtain ⟨H,hH⟩ : ∃ H,H={φ∈cands d x U As r | (nrm d φ,miss x U As φ)∉low}:=⟨_,rfl⟩
  have mH : ∀ {φ},φ∈H→φ∈cands d x U As r∧(nrm d φ,miss x U As φ)∉low:=fun h => mem_filter.1 (hH ▸ h)
  let ev:Vec B W→Vec B W→Vec B W→𝒜 × (W→K)→Prop:=fun a b c o =>
    (cross a b≠0∧c∉satu (Submodule.span B[X] {a,b})) ∧
      LinearIndependent K ![evx B W o.1.1 a,evx B W o.1.1 b] ∧
      ∃ v,Fit o.1.1 o.2 v a∧Fit o.1.1 o.2 v b∧Fit o.1.1 o.2 v c
  have g3 : ∀ a b o,0 ≤ ∑ c∈H,f c * if ev a b c o then 1 else 0:=fun a b o =>
    sum_nonneg fun c _ => mul_nonneg (f0 c) (ind_nonneg _)
  have g2 : ∀ a o,0 ≤ ∑ b∈H,f b * ∑ c∈H,f c * if ev a b c o then 1 else 0:=fun a o =>
    sum_nonneg fun b _ => mul_nonneg (f0 b) (g3 a b o)
  have C0:0≤CC (Fintype.card B) n d As r (finrank B K) low :=
    sum_nonneg fun t _ => mul_nonneg (ws_nonneg _ _ _ _) (by positivity)
  refine (Pr_mono fun o ho => ?_).trans ((markov (f:=fun o => ∑ a∈H,f a * ∑ b∈H,f b *
    ∑ c∈H,f c * if ev a b c o then 1 else 0) (fun o => sum_nonneg fun a _ => mul_nonneg (f0 a) (g2 a o))
    (c:=es * (es * (es * 1))) (by positivity)).trans ?_)
  · obtain ⟨v,hv⟩:=not_forall.1 ho
    have big : ∀ P₁:Submodule B[X] (Vec B W),
        (∀ φ∈P₁,∀ φ'∈P₁,cross φ φ'≠0→P₁≤satX (Submodule.span B[X] {φ,φ'})) →
        es + CC (Fintype.card B) n d As r (finrank B K) low ≤ ∑ φ∈H with Fit o.1.1 o.2 v φ∧φ∉P₁,f φ :=
      fun P₁ h => by
        have:=not_le.1 fun z => hv ⟨P₁,h,z⟩
        simp only [dfit,← hf] at this
        rw [hH,filter_filter]
        convert this.le
    have b0:=big ⊥ fun _ _ _ _ _ => bot_le
    refine nest H f0 (fun a => g2 a o) _ (by positivity) (le_trans (by linarith) b0) fun a ha pa => ?_
    refine nest H f0 (fun b => g3 a b o) (fun b => (Fit o.1.1 o.2 v b∧b∉(⊥ : Submodule B[X] _)) ∧
      ¬ ∀ i,aeval o.1.1 (cross a b i)=0) (by positivity) ?_ fun b hb pb => ?_
    · have c1:=class_le hn hA he (h𝒜 _ o.1.2) low (mH ha).1
        {b∈{φ∈H | Fit o.1.1 o.2 v φ∧φ∉(⊥ : Submodule B[X] _)} | ∀ i,aeval o.1.1 (cross a b i)=0}
        fun b hb => ⟨(mH (mem_filter.1 (mem_filter.1 hb).1).1).1,(mH (mem_filter.1 (mem_filter.1 hb).1).1).2,
          (mem_filter.1 hb).2⟩
      simp only [← hf] at c1
      rw [← sum_filter_add_sum_filter_not _ fun b => ∀ i,aeval o.1.1 (cross a b i)=0] at b0
      rw [← filter_filter]
      linarith
    · obtain ⟨i,hi⟩:=not_forall.1 pb.2
      refine nest H f0 (fun c => ind_nonneg _) _ zero_le_one (le_trans (by linarith)
        (big (satX (Submodule.span B[X] {a,b})) fun φ h φ' h' e => sat_pair h h' e)) fun c hc pc => ?_
      rw [ite_eq_left ⟨⟨fun z => hi (by rw [z]; simp),pc.2⟩,ind_at hi,v,pa.1,pb.1.1,pc.1⟩]
  · have p0:=p3_nonneg (Fintype.card B) d r (finrank B K) (Finset.card 𝒜)
    have nr : ∀ a∈H,nrm d a≤r + 1:=fun a h => by have:=(mem_cands.1 (mH h).1).2; omega
    have pe : ∀ a∈H,∀ b∈H,∀ c∈H,Pr (ev a b c)≤p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜) :=
      fun a ha b hb c hc => by
        by_cases z:cross a b≠0∧c∉satu (Submodule.span B[X] {a,b})
        · exact (Pr_mono fun _ h => h.2).trans
            (three (nr a ha) (nr b hb) (nr c hc) (mem_cands.1 (mH ha).1).1.1.ne_zero z.1 z.2)
        · rw [Pr_false fun _ h => z h.1]; exact p0
    have tot : ∑ a∈H,f a ≤ ∑ t∈types r \ low,LL (Fintype.card B) n d As t.1 t.2 * ws (Fintype.card B) n 2 t:=by
      have:=sum_types (x:=x) (U:=U) hn hA (fun t => if t∉low then ws (Fintype.card B) n 2 t else 0)
        fun t _ => by split_ifs; exacts [le_rfl,ws_nonneg _ _ _ _]
      simp only [mul_ite,mul_zero,← sum_filter,← hf] at this
      rw [hH,sdiff_eq_filter]
      convert this
    have t0:0 ≤ ∑ a∈H,f a:=sum_nonneg fun a _ => f0 a
    simp only [Ex_sum,Ex_mul]
    rw [term3,div_mul_eq_mul_div,show es * (es * (es * 1))=es ^ 3 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ a∈H,f a * ∑ b∈H,f b * ∑ c∈H,f c * Ex (fun o => if ev a b c o then 1 else 0)
        ≤ ∑ a∈H,f a * ∑ b∈H,f b * ∑ c∈H,f c * p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜) :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
            (sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ((Ex_ind _).le.trans (pe a ha b hb c hc)) (f0 c)) (f0 b)) (f0 a)
      _=p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜) * (∑ a∈H,f a) ^ 3:=by simp only [← sum_mul]; ring
      _≤_:=by gcongr
end ProjQuotientTest
end
section
open Polynomial Finset Module
namespace ProjQuotientTest
variable {B V:Type} [Field B] [AddCommGroup V] [Module B V] [Module B[X] V] [IsScalarTower B B[X] V]
  (tf : ∀ (f:B[X]) (u:V),f • u=0→f=0∨u=0)
def Tor (B:Type) [Field B] [Module B[X] V] (a:V):Submodule B[X] V where
  carrier:={b | ∃ s:B[X],s≠0 ∧ ∃ t:B[X],s • b=t • a}
  zero_mem':=⟨1,one_ne_zero,0,by simp⟩
  add_mem':=by
    rintro b b' ⟨s,s0,t,e⟩ ⟨s',s0',t',e'⟩
    exact ⟨s * s',mul_ne_zero s0 s0',s' * t + s * t',by
      rw [smul_add,add_smul,mul_smul s s' b',e',mul_comm s s',mul_smul s' s b,e,mul_smul,mul_smul]⟩
  smul_mem':=by
    rintro c b ⟨s,s0,t,e⟩
    exact ⟨s,s0,c * t,by rw [smul_comm,e,mul_smul]⟩
include tf
lemma stable_bot {I:Submodule B V} [FiniteDimensional B I] (hI:I.map (Algebra.lsmul B B V (X:B[X]))≤I) :
    I = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
  have st : ∀ f:B[X],f • u∈I:=fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul]; exact I.add_mem hp hq
    | monomial n a =>
      rw [← smul_X_eq_monomial,smul_assoc]
      refine I.smul_mem _ ?_
      induction n with
      | zero => simpa using hu
      | succ n ih => rw [pow_succ',mul_smul]; exact hI ⟨_,ih,rfl⟩
  have e:=degreeLTEquiv B (finrank B I + 1)
  have:FiniteDimensional B (degreeLT B (finrank B I + 1)):=e.symm.finiteDimensional
  let g:degreeLT B (finrank B I + 1) →ₗ[B] I:=LinearMap.codRestrict I
    ((LinearMap.toSpanSingleton B[X] V u).restrictScalars B ∘ₗ Submodule.subtype _) fun f => st f.1
  obtain ⟨f,f1,f2⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
    (g.ker_ne_bot_of_finrank_lt (by rw [e.finrank_eq]; simp))
  exact (tf f.1 u (congrArg Subtype.val (LinearMap.mem_ker.1 f1))).resolve_left fun z => f2 (Subtype.ext z)
lemma slow_growth : ∀ (n:ℕ) (𝒦:Submodule B V) [FiniteDimensional B 𝒦],finrank B 𝒦=n →
    finrank B (𝒦 ⊔ 𝒦.map (Algebra.lsmul B B V (X:B[X])):Submodule B V)≤n + 1 →
    ∃ a,𝒦≤(Tor B a).restrictScalars B:=by
  set mX:V →ₗ[B] V:=Algebra.lsmul B B V (X:B[X]) with hX
  have inj:Function.Injective mX:=(injective_iff_map_eq_zero _).2 fun u h => (tf X u h).resolve_left X_ne_zero
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro 𝒦 _ hn h
  set 𝒦':=𝒦 ⊓ 𝒦.comap mX with hK
  have l1:𝒦'≤𝒦:=inf_le_left
  have l2:𝒦'.map mX≤𝒦:=Submodule.map_le_iff_le_comap.2 inf_le_right
  have:=Submodule.finiteDimensional_of_le l1
  have r1:=Submodule.finrank_sup_add_finrank_inf_eq 𝒦 (𝒦.map mX)
  have r2:finrank B (𝒦.map mX)=finrank B 𝒦:=(Submodule.equivMapOfInjective _ inj _).finrank_eq.symm
  have r3:finrank B (𝒦 ⊓ 𝒦.map mX:Submodule B V)≤finrank B 𝒦' :=
    le_trans (Submodule.finrank_mono (by rintro _ ⟨h1,a,h2,rfl⟩; exact ⟨a,⟨h2,h1⟩,rfl⟩))
      (Submodule.finrank_map_le mX 𝒦')
  by_cases st:𝒦'.map mX≤𝒦'
  · rw [stable_bot tf st,finrank_bot] at r3
    obtain ⟨a,ha⟩:=finrank_le_one_iff.1 (show finrank B 𝒦≤1 by omega)
    refine ⟨a,fun b hb => ?_⟩
    obtain ⟨c,hc⟩:=ha ⟨b,hb⟩
    exact ⟨1,one_ne_zero,C c,by rw [one_smul,C_eq_algebraMap,algebraMap_smul]; exact (congrArg Subtype.val hc).symm⟩
  · have r4:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left:𝒦'≤𝒦' ⊔ 𝒦'.map mX)
      fun z => st (le_sup_right.trans z.ge))
    have r5:=Submodule.finrank_mono (sup_le l1 l2)
    obtain ⟨a,ha⟩:=ih _ (by omega) 𝒦' rfl (by omega)
    refine ⟨a,(Submodule.eq_of_le_of_finrank_le (sup_le l1 l2) (by omega)).ge.trans (sup_le ha ?_)⟩
    rintro _ ⟨b,hb,rfl⟩
    exact (Tor B a).smul_mem X (ha hb)
omit tf in
theorem grow_two {W:Type} [Fintype W] (𝒦:Submodule B (Vec B W)) [FiniteDimensional B 𝒦] (h:Rank2 𝒦) :
    finrank B 𝒦 + 2 ≤
      finrank B (𝒦 ⊔ 𝒦.map (Algebra.lsmul B B (Vec B W) (X:B[X])):Submodule B (Vec B W)):=by
  by_contra hn
  obtain ⟨a,ha⟩:=slow_growth (fun f u => smul_eq_zero.1) _ 𝒦 rfl (by omega)
  obtain ⟨b,hb,b',hb',e⟩:=h
  obtain ⟨s,s0,t,e1⟩:=ha hb
  obtain ⟨s',s0',t',e2⟩:=ha hb'
  rw [LinearIndependent.pair_iff] at e
  have:=(e (t' * s) (-(t * s')) (by
    rw [neg_smul,mul_smul,mul_smul,e1,e2,smul_comm,add_neg_cancel])).1
  have t0:=(mul_eq_zero.1 this).resolve_right s0
  exact s0' (e 0 s' (by rw [e2,t0]; simp)).2
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound)
section
variable {B W ι Ω Out St Wit Or Qs:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
  {d s As r r₀ c':ℕ} {O:Finset W} {ψ : ∀ o,W→R o} {E:Ends W R'} {π : ∀ o,R o→St→Proto Out}
  {ε₁ εγ εq:ℝ≥0} {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom}
lemma Pr_sub (good:Ω→Prop) (F:{o // good o}→Prop):Pr (fun o => ∃ h:good o,F ⟨o,h⟩)≤Pr F:=by
  rcases isEmpty_or_nonempty {o // good o} with h | h
  · exact (PolyMultLevels.Pr_false fun o ⟨a,_⟩ => h.elim ⟨o,a⟩).trans_le (PolyMultLevels.Pr_nonneg _)
  unfold Pr
  refine div_le_div₀ (by positivity) (Nat.cast_le.2 (card_le_card_of_surjOn Subtype.val fun o ho => ?_))
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_subtype_le _)
  obtain ⟨a,b⟩ : ∃ h:good o,F ⟨o,h⟩:=by simpa using ho
  exact ⟨⟨o,a⟩,by simpa using b,rfl⟩
theorem compiled_knowledge_rej {x:Or→ι→B} {U:Or→ι→W→B} (good:Ω→Prop)
    (h1 : ∀ a,Names (R:=fun o:{o // good o} => R o.1) d (x a) (U a) (fun o => ψ o.1) s As r r₀ c' O ε₁ εγ)
    (rej : ∀ o,¬ good o → ∀ v st,(π o v st).RBR fun o' => ¬ E.ok o') (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel:=by
  refine (Proto.rbr_bind _ _).2 (Proto.RBR.mono (good:=fun p => ∃ φs,p.Named As φs Rd Rel)
    (fun _ ⟨_,h⟩ => (h.last hq).mono fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2) fun a => ?_)
  have k:=(Pr_sub good _).trans (named (R:=fun o:{o // good o} => R o.1) (E:=E) (Rd:=Rd) (Rel:=Rel)
    (π:=fun o => π o.1) (h1 a) hgap fun o => hπ o.1)
  refine ⟨_,k,fun o ho m => ?_⟩
  by_cases g:good o
  · obtain ⟨φs,h⟩:=not_not.1 (not_exists.1 ho g) m.1
    exact (h m.2).mono fun p hp => ⟨φs,hp.2⟩
  · exact (Proto.rbr_bind _ _).2 ((rej o g m.1 m.2).mono fun o' h =>
      Proto.rbr_coin_of_forall fun γ => by exact fun g => ⟨none,fun k => (h k).elim⟩)
theorem same_coin {x:ι→B} {U:ι→W→B} {ε₁ εγ:ℝ} (h:NamesM d x U ψ s As r r₀ c' O ε₁ εγ)
    {Γ:Type} [Fintype Γ] (γO:Γ→(O→B) →ₗ[B] Fin s→B) :
    Pr (fun o => ¬ ∀ v:R o,∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
      ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
        Gap B R' c' → ∀ (ψ':W→R') (v':R'),
        Pr (fun γ:Γ × (R o × R' →ₗ[B] Fin s→B) => ¬ ∀ (g:Fin s→degreeLT B d) (S:Finset ι),Tr x S →
          (Finset.card S)=As→(∀ p∈S,Agrees d x U O (fun i => (ψ o i,ψ' i)) (v,v') (γ.2.coprod (γO γ.1)) g p) →
          ∃ φ∈φs,(nrm d φ≤r₀∧nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r)∧defect ψ' v' φ=0 ∧
            NS d x U ∅ (fun i => (ψ o i,ψ' i)) (v,v') S ≠ ⊥ ∧
            ∀ χ∈NS d x U ∅ (fun i => (ψ o i,ψ' i)) (v,v') S,∃ f:B[X],χ=f • φ)≤εγ)≤ε₁ :=
  (PolyMultLevels.Pr_mono fun o => mt fun h v => (h v).imp fun φs h => ⟨h.1,fun R' _ _ _ _ _ g ψ' v' =>
    PolyMultLevels.Pr_prod_le' ((PolyMultLevels.Pr_nonneg _).trans (h.2 R' g ψ' v' 0)) fun a => h.2 R' g ψ' v' (γO a)⟩).trans h
end
theorem cells_ex {d As r:ℕ} {low:Finset (ℕ × ℕ)} (h : ∀ t∈low,t.1 + t.2≤r∧d + 1 + 2 * t.1 + t.2≤As) :
    ∃ cls,Sorted d As r low cls:=by
  refine ⟨(range (d + 2 * r + 1)).image fun l => (⟨0,r,r,l,low,low,0,d + 2 * r,2⟩:Cls),h,?_,?_,?_,?_,
    ?_,?_⟩
  all_goals try (intro κ hκ; obtain ⟨l,-,rfl⟩:=mem_image.1 hκ)
  · intro t ht; exact ⟨ht,Nat.zero_le _⟩
  · intro t ht; have:=h t ht; exact ⟨ht,by dsimp; omega,by dsimp; omega⟩
  · simp
  · intro c; dsimp at c; exact absurd c (by decide)
  · intro c; dsimp at c; exact absurd c (by decide)
  · intro t ht t' ht' lam y _ _ c
    have:=h t ht; have:=h t' ht'
    exact ⟨_,mem_image.2 ⟨lam,mem_range.2 (by omega),rfl⟩,.inl ⟨ht,ht',rfl,Nat.zero_le _,by dsimp; omega⟩⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le IsGenerator)
lemma Pr_good {Ω:Type} [Fintype Ω] (good E:Ω→Prop) :
    Pr (fun o => good o∧E o)≤Pr (fun o:{o // good o} => E o.1):=by
  rcases isEmpty_or_nonempty {o // good o} with h0 | h0
  · rw [Pr_false fun o h => h0.elim ⟨o,h.1⟩]; exact PolyMultLevels.Pr_nonneg _
  unfold Pr
  have h : #{o | good o∧E o} = #{o:{o // good o} | E o.1} :=
    (card_bij (fun o _ => o.1) (fun o h => by simpa using ⟨o.2,by simpa using h⟩) (fun _ _ _ _ => Subtype.ext)
      fun o h => ⟨⟨o,(mem_filter.1 h).2.1⟩,by simpa using (mem_filter.1 h).2.2,rfl⟩).symm
  refine div_le_div₀ (by positivity) (le_of_eq ?_) (by exact_mod_cast Fintype.card_pos) ?_
  · norm_cast; convert h
  · exact_mod_cast Fintype.card_subtype_le _
lemma Pr_good' {Ω:Type} [Fintype Ω] (good E:Ω→Prop) {a:ℝ} (h:Pr (fun o:{o // good o} => E o.1)≤a) :
    Pr E≤a + Pr fun o => ¬ good o :=
  (Pr_mono fun o h => (em (good o)).imp_left fun g => ⟨g,h⟩).trans
    ((Pr_or_le _ _).trans (add_le_add ((Pr_good good _).trans h) le_rfl))
variable {B W ι Ω:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω] {d s As r r₀ c':ℕ}
  {x:ι→B} {U:ι→W→B} {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)]
  [∀ o,Module B[X] (R o)] [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
theorem Names.of_good (good:Ω→Prop) {O:Finset W} {a b:ℝ}
    (h:Names (R:=fun o:{o // good o} => R o.1) d x U (fun o => ψ o.1) s As r r₀ c' O a b) :
    Names d x U ψ s As r r₀ c' O (a + Pr fun o => ¬ good o) b:=by
  unfold Names NamesFit at *
  exact Pr_good' good _ h
omit [Fintype B] in
theorem honest {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
    (hM:Gap B M 2) {O:Finset W} {ψ:W→M} {f:W→B[X]} (hf : ∀ i,(f i).degree < (d + 1:ℕ))
    (hO : ∀ i∈O,(f i).degree < d) (γ:M × (O→B) →ₗ[B] Fin s→B) :
    ∃ g,∀ p,Agrees d x (fun p i => (f i).eval (x p)) O ψ (∑ i,f i • ψ i) γ g p:=by
  have key : ∀ (l:M →ₗ[B] B) (m:M) (n:ℕ) (f:B[X]),f.degree < (n + 1:ℕ) →
      ∃ g:degreeLT B n,∀ a:B,g.1.eval a=l (inv (C a - X) ((C (f.eval a) - f) • m)):=by
    intro l m n
    induction n with
    | zero =>
      intro f hf
      refine ⟨0,fun a => ?_⟩
      rw [eq_C_of_degree_le_zero (p:=f) (Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using hf))]
      simp
    | succ n ih =>
      intro f hf
      have h1:f.divX.degree < (n + 1:ℕ):=by
        rw [degree_lt_iff_coeff_zero] at hf ⊢
        exact fun m hm => by rw [coeff_divX]; exact hf _ (by omega)
      obtain ⟨g,hg⟩:=ih f.divX h1
      refine ⟨⟨X * g.1 + C (l (f.divX • m)),mem_degreeLT.2 (PolyMultLevels.deg_add_lt (PolyMultLevels.deg_mul_lt natDegree_X_le
        (mem_degreeLT.1 g.2) le_rfl) (degree_C_le.trans_lt (by exact_mod_cast n.succ_pos)))⟩,fun a => ?_⟩
      have e:C (f.eval a) - f=C a * (C (f.divX.eval a) - f.divX) + (C a - X) * f.divX:=by
        conv_lhs => rw [← X_mul_divX_add f]
        simp only [eval_add,eval_mul,eval_X,eval_C,map_add,map_mul]
        ring
      have e2 : ∀ y:M,(C a:B[X]) • y=a • y:=fun y => algebraMap_smul B[X] a y
      rw [e,add_smul,mul_smul,mul_smul,map_add,inv_smul (hM.lin' a),LinearMap.map_smul,e2,map_add,
        LinearMap.map_smul,← hg]
      simp
  choose g hg using fun a i => key (LinearMap.proj a ∘ₗ γ ∘ₗ LinearMap.inl B M (O→B)) (ψ i) d (f i) (hf i)
  refine ⟨fun a => ∑ i,g a i + ∑ i:O,γ (0,Pi.single i 1) a • ⟨f i,mem_degreeLT.2 (hO i i.2)⟩,fun p a => ?_⟩
  have e:word x (fun p i => (f i).eval (x p)) O ψ (∑ i,f i • ψ i) p =
      ∑ i,(inv (C (x p) - X) ((C ((f i).eval (x p)) - f i) • ψ i),0) +
        ∑ i:O,(f i).eval (x p) • (0,Pi.single i 1):=by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [word,quo,defect_apply,one_smul,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,smul_zero,
        sum_const_zero,add_zero,← map_sum,sub_smul,sum_sub_distrib]
    · simp [word,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [e,map_add,map_sum,map_sum]
  simp only [LinearMap.map_smul]
  simp [eval_finsetSum,hg,mul_comm]
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false)
open SampledLists (evx satX satu det3)
open PinProtocolCounts (Fit cross)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n As r:ℕ} {x:ι→B} {U:ι→W→B} {𝒜:Finset K}
lemma meet_lift {V:Type} [AddCommGroup V] [Module B V] (𝒲:Submodule B V) [FiniteDimensional B 𝒲] (ν:ℕ)
    (E:Submodule B V) : ∃ L:Finset V,((Finset.card L):ℝ)≤Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ 𝒦≤𝒲,finrank B 𝒲≤finrank B 𝒦 + ν → ¬ 𝒦≤E → ∃ b∈L,b∈𝒲∧b∉E ∧ ∃ k∈𝒦,b - k∈E:=by
  obtain ⟨L,l1,l2⟩:=meet E.mkQ 𝒲 ν
  refine ⟨L.image (Function.invFunOn E.mkQ 𝒲),le_trans (by exact_mod_cast card_image_le) l1,
    fun 𝒦 k1 k2 k3 => ?_⟩
  obtain ⟨a,a1,a2⟩:=SetLike.not_le_iff_exists.1 k3
  obtain ⟨k,b1,b2,b3⟩:=l2 𝒦 k1 k2 ⟨a,a1,by simpa using a2⟩
  have e:=Function.invFunOn_apply_eq (f:=E.mkQ) (s:=𝒲) (k1 b1)
  exact ⟨_,mem_image_of_mem _ b3,Function.invFunOn_apply_mem (k1 b1),
    fun z => b2 (e.symm.trans (by simpa using z)),k,b1,(Submodule.Quotient.eq E).1 e⟩
variable (d x U) in
def RankTwoItem (ξ:K) (ψ:W→K) (v:K) (ν:ℕ) (T:Finset ι):Prop:=Tr x T ∧
  cost d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) T=ν ∧
  Rank2 (NS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) T)
variable (d x U) in
noncomputable def planeOf (ξ:K) (ψ:W→K) (v:K) (T:Finset ι):Submodule B[X] (Vec B W) :=
  satX (Submodule.span B[X] (NS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) T:Set (Vec B W)))
lemma pair_planes (he:max r 1 < finrank B K) (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) {ν ν':ℕ} (h1:ν≤r)
    (h2:ν'≤r) {T T':Finset ι} (c1:(Finset.card T)=d + (ν + 2)) (c2:(Finset.card T')=d + (ν' + 2)) :
    Pr (fun o:𝒜 × (W→K) => ∃ v,RankTwoItem d x U o.1.1 o.2 v ν T∧RankTwoItem d x U o.1.1 o.2 v ν' T' ∧
      planeOf d x U o.1.1 o.2 v T≠planeOf d x U o.1.1 o.2 v T') ≤
    (Fintype.card B / (Fintype.card B - 1)) ^ 3 * p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜) *
      Fintype.card B ^ (2 * ν + ν'):=by
  have q:=Q_gt (B:=B)
  have q':(0:ℝ) < Fintype.card B - 1:=by linarith
  have p0:=p3_nonneg (Fintype.card B) d r (finrank B K) (Finset.card 𝒜)
  by_cases tr:Tr x T∧Tr x T'
  swap
  · rw [Pr_false fun _ ⟨_,a,b,_⟩ => tr ⟨a.1,b.1⟩]; positivity
  obtain ⟨hT,hT'⟩:=tr
  rw [max_lt_iff] at he
  have f1:=VS_fin (d:=d) (U:=U) hT (by omega)
  have f2:=VS_fin (d:=d) (U:=U) hT' (by omega)
  choose L l1 l2 using meet_lift (VS d x U T) ν
  choose L' l1' l2' using meet_lift (VS d x U T') ν'
  let ev:Vec B W→Vec B W→Vec B W→𝒜 × (W→K)→Prop:=fun a b c o =>
    ((nrm d a≤r + 1∧nrm d b≤r + 1∧nrm d c≤r + 1)∧a.1≠0∧cross a b≠0 ∧
      c∉satu (Submodule.span B[X] {a,b}))∧LinearIndependent K ![evx B W o.1.1 a,evx B W o.1.1 b] ∧
      ∃ v,Fit o.1.1 o.2 v a∧Fit o.1.1 o.2 v b∧Fit o.1.1 o.2 v c
  have pe : ∀ a b c,Pr (ev a b c)≤p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜):=fun a b c => by
    by_cases z:(nrm d a≤r + 1∧nrm d b≤r + 1∧nrm d c≤r + 1)∧a.1≠0∧cross a b≠0 ∧
      c∉satu (Submodule.span B[X] {a,b})
    · exact (Pr_mono fun _ h => h.2).trans (three z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2)
    · rw [Pr_false fun _ h => z h.1]; exact p0
  have u3:=fun a b => union_le' (L' (satu (Submodule.span B[X] {a,b}))) (ev a b) p0 (l1' _)
    (fun c _ => pe a b c) fun _ h => h
  have u2:=fun a => union_le' (L (Submodule.span B {a})) _ (by positivity) (l1 _) (fun b _ => u3 a b) fun _ h => h
  refine (union_le' (L ⊥) _ (by positivity) (l1 _) (fun a _ => u2 a) ?_).trans (le_of_eq (by field_simp; ring))
  rintro o ⟨v,⟨-,k1,k2⟩,⟨-,k1',k2'⟩,ne⟩
  have hξ:=h𝒜 _ o.1.2
  have gap:Gap B (AEval B K o.1.1) 2:=(gap_field hξ).mono he.2
  have r1:=cost_add (d:=d) (U:=U) (O := ∅) (ψ:=fun i => AEval.of B K o.1.1 (o.2 i))
    (v:=AEval.of B K o.1.1 v) gap hT (by omega)
  have r2:=cost_add (d:=d) (U:=U) (O := ∅) (ψ:=fun i => AEval.of B K o.1.1 (o.2 i))
    (v:=AEval.of B K o.1.1 v) gap hT' (by omega)
  have r3:=VS_rank (d:=d) (U:=U) hT (by omega)
  have r4:=VS_rank (d:=d) (U:=U) hT' (by omega)
  have fit : ∀ {S a},a∈NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) S →
      Fit o.1.1 o.2 v a:=fun h => dfit.1 (mem_NS.1 h).2.1
  have fJ := @fit T
  have fJ' := @fit T'
  have le1:NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T≤VS d x U T:=NS_le
  have le2:NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T'≤VS d x U T':=NS_le
  unfold planeOf at ne
  clear fit
  generalize NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T=J at *
  generalize NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T'=J' at *
  have:=Submodule.finiteDimensional_of_le le1
  obtain ⟨a,a1,a2,a3,a',a4,a5⟩:=l2 ⊥ J le1 (by omega) fun z => k2.ne_bot (le_bot_iff.1 z)
  obtain rfl:a=a':=sub_eq_zero.1 a5
  have a0:a≠0:=a3
  have s1:=finrank_span_singleton (K:=B) a0
  obtain ⟨b,b1,b2,b3,k,b4,b5⟩:=l2 (Submodule.span B {a}) J le1 (by omega) fun z => by
    have:=Submodule.finrank_mono z
    omega
  have aJ:Submodule.span B {a}≤J:=(Submodule.span_singleton_le_iff_mem _ _).2 a4
  have bJ:b∈J:=by simpa using J.add_mem (aJ b5) b4
  have eJ:Submodule.span B {a} ⊔ Submodule.span B {b}=J :=
    Submodule.eq_of_le_of_finrank_le (sup_le aJ ((Submodule.span_singleton_le_iff_mem _ _).2 bJ)) (by
      have:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (le_sup_left:Submodule.span B {a}≤Submodule.span B {a} ⊔ Submodule.span B {b})
        fun z => b3 (z.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
      omega)
  have inJ : ∀ E:Submodule B (Vec B W),a∈E→b∈E→J≤E:=fun E p1 p2 => eJ.ge.trans
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 p1) ((Submodule.span_singleton_le_iff_mem _ _).2 p2))
  rw [VS_eq c1] at a2 b2
  have aD:a.1≠0:=fun z => a0 (Lev_det hT c1.ge a2 z)
  have ab:cross a b≠0:=fun z => by
    obtain ⟨c,hc,e⟩:=SampledLists.ex_cross ((rank2_iff hT c1.ge (le1.trans (VS_eq c1).le)).1 k2) aD
    exact e (inJ (LinearMap.ker (SampledLists.crL a)) (funext fun i => sub_self _) z hc)
  have ind:LinearIndependent K ![evx B W o.1.1 a,evx B W o.1.1 b]:=by
    obtain ⟨i,hi⟩:=Function.ne_iff.1 (bvec_ne hT a2 b2 ab)
    refine ind_at (i:=i) fun z => ?_
    have e:=congrArg (aeval o.1.1) (Z_bvec hT a2 b2 i)
    simp only [cross,map_sub,map_mul] at z e
    have:=gen_root hξ hi ((mul_eq_zero.1 (e.trans (by linear_combination -z))).resolve_left (Z_at hξ he.2 T))
    have:=bvec_deg c1 a2 b2 i
    omega
  obtain ⟨c,c3,c4,c5,k',c6,c7⟩:=l2' (satu (Submodule.span B[X] {a,b})) J' le2 (by omega) fun z => ne (by
    obtain ⟨p,hp,p',hp',e⟩:=(rank2_iff hT' c2.ge (le2.trans (VS_eq c2).le)).1 k2'
    refine le_antisymm ((SampledLists.satX_le (Submodule.span_le.2 (inJ (satu _) (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX SampledLists.sp2)))).trans
      ((sat_pair (z hp) (z hp') e).trans (SampledLists.satX_le ((SampledLists.pair_le (Submodule.subset_span hp)
        (Submodule.subset_span hp')).trans SampledLists.le_satX)))) ((SampledLists.satX_le (Submodule.span_le.2 z)).trans
      (SampledLists.satX_le ((SampledLists.pair_le (Submodule.subset_span a4) (Submodule.subset_span bJ)).trans SampledLists.le_satX))))
  rw [VS_eq c2] at c4
  rw [Lev_eq] at a2 b2 c4
  refine ⟨a,a1,b,b1,c,c3,⟨⟨(SampledLists.Vs_nrm a2).trans (by omega),(SampledLists.Vs_nrm b2).trans (by omega),
    (SampledLists.Vs_nrm c4).trans (by omega)⟩,aD,ab,c5⟩,ind,v,fJ a4,fJ bJ,?_⟩
  have:=(SampledLists.Kth B o.1.1 o.2 v).add_mem (sat_kill ind (fJ a4) (fJ bJ) c7) (fJ' c6)
  rwa [sub_add_cancel] at this
lemma sym_sum (s:Finset ℕ) (g:ℕ→ℝ) (hg : ∀ a,0≤g a) {q:ℝ} (hq:0 < q) :
    ∑ a∈s,∑ b∈s,g a * g b / q ^ max a b≤2 * ∑ b∈s,∑ a∈s with a≤b,g a * g b / q ^ b:=by
  simp only [sum_filter]
  rw [two_mul]
  nth_rewrite 1 [sum_comm (f:=fun b a => if a≤b then g a * g b / q ^ b else 0)]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have:=hg a
  have:=hg b
  rcases le_total a b with h | h
  · rw [max_eq_right h,ite_eq_left h]
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  · rw [max_eq_left h,ite_eq_left h,mul_comm (g b)]
    exact le_add_of_nonneg_left (by split_ifs <;> positivity)
theorem planes (hn:Fintype.card ι≤n) (he:max r 1 < finrank B K) (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) (ρ₁:ℕ)
    {es:ℝ} (hes:0 < es) :
    Pr (fun o:𝒜 × (W→K) => ¬ ∀ v:K,∃ P₀:Submodule B[X] (Vec B W),
      ∑ ν∈costs d As r with ρ₁≤ν,1 / ((Fintype.card B:ℝ) ^ (2 * ν) * (As - ν - 2).choose d) *
        #{T∈powersetCard (d + (ν + 2)) (univ:Finset ι) | Tr x T ∧
          cost d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) T=ν ∧
          Rank2 (NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) T) ∧
          SampledLists.satX (Submodule.span B[X]
            (NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) T:Set (Vec B W)))≠P₀}≤es) ≤
      term2 (Fintype.card B) n d As r (finrank B K) (Finset.card 𝒜) ρ₁ es:=by
  have q:=Q_gt (B:=B)
  have q':(0:ℝ) < Fintype.card B - 1:=by linarith
  have p0:=p3_nonneg (Fintype.card B) d r (finrank B K) (Finset.card 𝒜)
  obtain ⟨f,hf⟩ : ∃ f:ℕ→ℝ,∀ ν,f ν=1 / ((Fintype.card B:ℝ) ^ (2 * ν) * (As - ν - 2).choose d) :=
    ⟨_,fun _ => rfl⟩
  have f0 : ∀ ν,0≤f ν:=fun ν => by rw [hf]; positivity
  obtain ⟨s,hs⟩ : ∃ s,s={ν∈costs d As r | ρ₁≤ν}:=⟨_,rfl⟩
  have ms : ∀ {ν},ν∈s→ν≤r∧ρ₁≤ν:=fun h => by
    simp only [hs,costs,mem_filter,mem_range] at h; omega
  obtain ⟨H,hH⟩ : ∃ H,H=s.sigma fun ν => powersetCard (d + (ν + 2)) (univ:Finset ι):=⟨_,rfl⟩
  let ev:(Σ _:ℕ,Finset ι)→(Σ _:ℕ,Finset ι)→𝒜 × (W→K)→Prop:=fun a b o =>
    ∃ v,RankTwoItem d x U o.1.1 o.2 v a.1 a.2∧RankTwoItem d x U o.1.1 o.2 v b.1 b.2 ∧
      planeOf d x U o.1.1 o.2 v a.2≠planeOf d x U o.1.1 o.2 v b.2
  have g2 : ∀ a o,0 ≤ ∑ b∈H,f b.1 * if ev a b o then 1 else 0:=fun a o =>
    sum_nonneg fun c _ => mul_nonneg (f0 _) (ind_nonneg _)
  refine (Pr_mono fun o ho => ?_).trans ((markov (f:=fun o => ∑ a∈H,f a.1 * ∑ b∈H,f b.1 *
    if ev a b o then 1 else 0) (fun o => sum_nonneg fun a _ => mul_nonneg (f0 _) (g2 a o))
    (c:=es * (es * 1)) (by positivity)).trans ?_)
  · obtain ⟨v,hv⟩:=not_forall.1 ho
    have big : ∀ P₀,es ≤ ∑ a∈H with RankTwoItem d x U o.1.1 o.2 v a.1 a.2∧planeOf d x U o.1.1 o.2 v a.2≠P₀,
        f a.1:=fun P₀ => by
      refine (not_le.1 fun z => hv ⟨P₀,z⟩).le.trans (le_of_eq ?_)
      rw [← hs,sum_filter,hH,sum_sigma]
      refine sum_congr rfl fun ν _ => ?_
      dsimp only
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,hf]
      congr 3
      ext T
      simp only [mem_filter,RankTwoItem,planeOf,and_assoc]
    refine nest H (fun a => f0 _) (fun a => g2 a o) _ (by positivity) (big ⊥) fun a ha pa => ?_
    refine nest H (fun a => f0 _) (fun b => ind_nonneg _) _ zero_le_one (big (planeOf d x U o.1.1 o.2 v a.2)) fun b hb pb => ?_
    rw [ite_eq_left ⟨v,pa.1,pb.1,pb.2.symm⟩]
  · obtain ⟨c3,h3⟩ : ∃ c3:ℝ,c3=(Fintype.card B / (Fintype.card B - 1)) ^ 3 *
      p3 (Fintype.card B) d r (finrank B K) (Finset.card 𝒜):=⟨_,rfl⟩
    have c0:0≤c3:=by rw [h3]; positivity
    have pe : ∀ a∈H,∀ b∈H,Pr (ev a b)≤c3 * (Fintype.card B ^ (2 * a.1) * Fintype.card B ^ (2 * b.1) /
        Fintype.card B ^ max a.1 b.1):=fun a ha b hb => by
      rw [hH,mem_sigma,mem_powersetCard] at ha hb
      rw [← pow_add,← pow_sub₀ _ (by positivity) (by omega) |>.trans (div_eq_mul_inv _ _).symm,h3]
      rcases le_total a.1 b.1 with h | h
      · rw [show 2 * a.1 + 2 * b.1 - max a.1 b.1=2 * a.1 + b.1 by omega]
        exact pair_planes he h𝒜 (ms ha.1).1 (ms hb.1).1 ha.2.2 hb.2.2
      · rw [show 2 * a.1 + 2 * b.1 - max a.1 b.1=2 * b.1 + a.1 by omega]
        exact (Pr_mono fun o ⟨v,p1,p2,p3⟩ => ⟨v,p2,p1,p3.symm⟩).trans
          (pair_planes he h𝒜 (ms hb.1).1 (ms ha.1).1 hb.2.2 ha.2.2)
    have b0 : ∀ ν,0≤bb n d As (ν + 2):=fun ν => by unfold bb; positivity
    have key : ∀ ν,((Fintype.card ι).choose (d + (ν + 2)):ℝ) * f ν * Fintype.card B ^ (2 * ν) ≤
        bb n d As (ν + 2):=fun ν => by
      have:((Fintype.card ι).choose (d + (ν + 2)):ℝ)≤n.choose (d + (ν + 2)):=by
        exact_mod_cast Nat.choose_le_choose _ hn
      rw [hf,bb,Nat.sub_sub,mul_assoc,one_div,mul_inv,mul_right_comm,inv_mul_cancel₀ (by positivity),
        one_mul,div_eq_mul_inv]
      gcongr
    simp only [Ex_sum,Ex_mul]
    rw [term2,div_mul_eq_mul_div,show es * (es * 1)=es ^ 2 by ring,mul_assoc 2,← h3]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ a∈H,f a.1 * ∑ b∈H,f b.1 * Ex (fun o => if ev a b o then 1 else 0)
        ≤ ∑ a∈H,f a.1 * ∑ b∈H,f b.1 * (c3 * (Fintype.card B ^ (2 * a.1) * Fintype.card B ^ (2 * b.1) /
          Fintype.card B ^ max a.1 b.1)) :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (sum_le_sum fun b hb =>
            mul_le_mul_of_nonneg_left ((Ex_ind _).le.trans (pe a ha b hb)) (f0 _)) (f0 _)
      _=c3 * ∑ a∈s,∑ b∈s,((Fintype.card ι).choose (d + (a + 2)) * f a * Fintype.card B ^ (2 * a)) *
          ((Fintype.card ι).choose (d + (b + 2)) * f b * Fintype.card B ^ (2 * b)) / Fintype.card B ^ max a b:=by
        simp only [hH,sum_sigma,sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _≤c3 * ∑ a∈s,∑ b∈s,bb n d As (a + 2) * bb n d As (b + 2) / Fintype.card B ^ max a b:=by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) c0
        have:=f0 b
        exact div_le_div_of_nonneg_right (mul_le_mul (key a) (key b) (by positivity) (b0 a)) (by positivity)
      _≤_:=by
        rw [mul_comm 2,mul_assoc]
        refine mul_le_mul_of_nonneg_left ((sym_sum s _ b0 (by positivity)).trans ?_) c0
        have t0 : ∀ a b,0≤bb n d As (a + 2) * bb n d As (b + 2) / (Fintype.card B:ℝ) ^ b:=fun a b =>
          div_nonneg (mul_nonneg (b0 a) (b0 b)) (by positivity)
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun b _ => sum_le_sum_of_subset_of_nonneg
          (fun a ha => mem_Icc.2 ⟨(ms (mem_filter.1 ha).1).2,(mem_filter.1 ha).2⟩) fun a _ _ => t0 a b).trans
          (sum_le_sum_of_subset_of_nonneg (hs ▸ filter_subset _ _) fun b _ _ => sum_nonneg fun a _ => t0 a b))
          zero_le_two
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator rep rep_spec rep_unique Pr_mono Pr_false)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n:ℕ} {x:ι→B} {U:ι→W→B} {ξ v γ₀:K} {ψ:W→K} {g₁:B[X]} {S T:Finset ι}
noncomputable def repL (hξ:IsGenerator B ξ):K →ₗ[B] B[X] where
  toFun:=rep B ξ
  map_add' a b:=by
    rw [← rep_unique hξ (PolyMultLevels.deg_add_lt (rep_spec hξ a).1 (rep_spec hξ b).1),map_add,(rep_spec hξ a).2,
      (rep_spec hξ b).2]
  map_smul' c a:=by
    rw [RingHom.id_apply,← rep_unique hξ ((degree_smul_le c _).trans_lt (rep_spec hξ a).1),map_smul,
      (rep_spec hξ a).2]
lemma rep_eq (hξ:IsGenerator B ξ):rep B ξ=repL hξ:=rfl
lemma min_deg (hξ:IsGenerator B ξ):(minpoly B ξ).natDegree=finrank B K :=
  (Field.primitive_element_iff_minpoly_natDegree_eq B ξ).1 hξ
lemma sub_ne (hξ:IsGenerator B ξ) (he:2≤finrank B K) (a:B):algebraMap B K a - ξ≠0:=fun h => by
  have:=gen_root hξ (X_sub_C_ne_zero a) (by simp [sub_eq_zero.1 h])
  rw [natDegree_X_sub_C] at this; omega
lemma mem_Lam {z:W→B[X]} {z₀:B[X]} {φ:Vec B W}:φ∈Lam z z₀ ↔ ∑ i,φ.2 i * z i=φ.1 * z₀ :=
  sub_eq_zero
lemma Lam_sat {z:W→B[X]} {z₀:B[X]} {P:Submodule B[X] (Vec B W)} (h:P≤Lam z z₀) :
    SampledLists.satX P≤Lam z z₀:=fun c ⟨f,f0,hf⟩ => by
  have:=h hf
  rw [Lam,LinearMap.mem_ker,map_smul] at this
  exact (smul_eq_zero.1 this).resolve_left f0
lemma aeval_Lam (hξ:IsGenerator B ξ) (φ:Vec B W) :
    aeval ξ (∑ i,φ.2 i * rep B ξ (γ₀ * ψ i) - φ.1 * (g₁ * minpoly B ξ + rep B ξ (γ₀ * v))) =
      γ₀ * (∑ i,aeval ξ (φ.2 i) * ψ i - aeval ξ φ.1 * v):=by
  simp only [map_sub,map_sum,map_mul,map_add,(rep_spec hξ _).2,minpoly.aeval,mul_sub,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring
lemma Lam1_kill (hξ:IsGenerator B ξ) (h0:γ₀≠0) {φ:Vec B W} (h:φ∈Lam1 B ξ ψ v γ₀ g₁) :
    defect (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) φ=0:=by
  have:=aeval_Lam (γ₀:=γ₀) (ψ:=ψ) (v:=v) (g₁:=g₁) hξ φ
  rw [sub_eq_zero.2 (mem_Lam.1 h),map_zero] at this
  rw [defect_alg,(mul_eq_zero.1 this.symm).resolve_left h0,map_zero]
variable (hξ:IsGenerator B ξ) (he:2≤finrank B K)
include hξ he
lemma agrees1_iff {p:ι}:Agrees1 x U ξ ψ v γ₀ g₁ p ↔
    ∑ i,U p i * (rep B ξ (γ₀ * ψ i)).eval (x p)=(g₁ * minpoly B ξ + rep B ξ (γ₀ * v)).eval (x p):=by
  set q:=γ₀ * ((∑ i,U p i • ψ i - v) / (algebraMap B K (x p) - ξ))
  have hM:=minpoly.monic (IsIntegral.of_finite B ξ)
  obtain ⟨f1,f2⟩:=rep_spec hξ q
  have h1:((C (x p) - X) * rep B ξ q + C ((rep B ξ q).coeff (finrank B K - 1)) * minpoly B ξ:B[X]).degree <
      (finrank B K:WithBot ℕ):=by
    rw [degree_lt_iff_coeff_zero] at f1 ⊢
    intro m hm
    obtain ⟨m,rfl⟩ : ∃ k,m=k + 1:=⟨m - 1,by omega⟩
    rw [sub_mul,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul,f1 _ hm]
    rcases hm.eq_or_lt with e | e
    · rw [← e,show (minpoly B ξ).coeff (finrank B K)=1 from min_deg hξ ▸ hM.coeff_natDegree,e]; simp
    · rw [f1 m (by omega),coeff_eq_zero_of_natDegree_lt (p:=minpoly B ξ) (by rw [min_deg hξ]; omega)]; simp
  have h2:=rep_unique hξ h1
  have h3:(algebraMap B K (x p) - ξ) * q = ∑ i,U p i • (γ₀ * ψ i) - γ₀ * v:=by
    rw [mul_left_comm,mul_div_cancel₀ _ (sub_ne hξ he _)]
    simp [mul_sub,mul_sum]
  simp only [map_add,map_mul,map_sub,aeval_C,aeval_X,f2,minpoly.aeval,mul_zero,add_zero] at h2
  rw [h3,rep_eq hξ,map_sub,map_sum] at h2
  have h4:=congrArg (eval (x p)) h2
  simp only [map_smul,eval_sub,eval_finsetSum,eval_smul,smul_eq_mul,eval_add,eval_mul,eval_C,eval_X,
    sub_self,zero_mul,zero_add,← rep_eq hξ] at h4
  have h5:(minpoly B ξ).eval (x p)≠0:=fun e => by
    have:=degree_eq_one_of_irreducible_of_root (minpoly.irreducible (IsIntegral.of_finite B ξ)) e
    have:=natDegree_eq_of_degree_eq_some (n:=1) this
    rw [min_deg hξ] at this; omega
  rw [Agrees1,eval_add,eval_mul,← sub_eq_iff_eq_add,h4,mul_left_inj' h5,eq_comm]
theorem NS_Lam (hS:Tr x S) (hd:d≤(Finset.card S)) (hg:g₁∈degreeLT B d) (h : ∀ p∈S,Agrees1 x U ξ ψ v γ₀ g₁ p)
    {φ:Vec B W} (hφ:φ∈NS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S) :
    φ∈Lam1 B ξ ψ v γ₀ g₁:=by
  obtain ⟨h1,h2,-⟩:=mem_NS.1 hφ
  have a:=aeval_Lam (γ₀:=γ₀) (ψ:=ψ) (v:=v) (g₁:=g₁) hξ φ
  rw [defect_alg,LinearEquiv.map_eq_zero_iff] at h2
  rw [h2,mul_zero] at a
  set F := ∑ i,φ.2 i * rep B ξ (γ₀ * ψ i) - φ.1 * (g₁ * minpoly B ξ + rep B ξ (γ₀ * v)) with hF
  have dF:F.degree < ((Finset.card S) + finrank B K:ℕ):=by
    refine PolyMultLevels.deg_sub_lt (PolyMultLevels.deg_sum_lt _ fun i _ => PolyMultLevels.deg_mul_lt (PolyMultLevels.natDegree_le_pred (h1.2.1 i))
      (rep_spec hξ _).1 (by omega)) (PolyMultLevels.deg_mul_lt (n:=d + finrank B K) (PolyMultLevels.natDegree_le_pred h1.1)
        (PolyMultLevels.deg_add_lt ?_ (PolyMultLevels.deg_lt_mono (rep_spec hξ _).1 (by omega))) (by omega))
    rw [mul_comm]; exact PolyMultLevels.deg_mul_lt (min_deg hξ).le (mem_degreeLT.1 hg) le_rfl
  obtain ⟨F₁,e⟩:Z x S∣F:=PinProtocolCounts.Z_dvd hS fun p hp => by
    rw [hF,eval_sub,eval_mul,← (agrees1_iff hξ he).1 (h p hp),eval_finsetSum,mul_sum,sub_eq_zero]
    exact sum_congr rfl fun i _ => by rw [eval_mul,← h1.2.2 p hp i,mul_assoc]
  show F=0
  by_contra h0
  have F0:F₁≠0:=by rintro rfl; simp [e] at h0
  have z:aeval ξ (Z x S)≠0:=by
    rw [Z,map_prod]
    exact prod_ne_zero_iff.2 fun p _ e => sub_ne hξ he (x p) (by rw [← neg_sub,neg_eq_zero]; simpa using e)
  rw [e,map_mul] at a
  have:=gen_root hξ F0 ((mul_eq_zero.1 a).resolve_left z)
  have:=((PolyMultLevels.deg_lt_iff _ _).1 dF).resolve_left h0
  rw [e,Z_eq,natDegree_mul PinProtocolCounts.Z_monic.ne_zero F0,PinProtocolCounts.Z_deg] at this
  omega
theorem Lam_agrees {φ:Vec B W} (hφ:IsFrac φ) (h:φ∈Lam1 B ξ ψ v γ₀ g₁) {p:ι} (hp:Fits x U φ p) :
    Agrees1 x U ξ ψ v γ₀ g₁ p:=by
  have hD:φ.1.eval (x p)≠0:=(isFrac_iff.1 hφ).ne (v:=U) (PinProtocolCounts.mem_Ag.2 hp)
  refine (agrees1_iff hξ he).2 (mul_left_cancel₀ hD ?_)
  rw [← eval_mul,← mem_Lam.1 h,eval_finsetSum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [eval_mul,← hp i,mul_assoc]
omit he in
noncomputable def gam1 (W:Type):K →ₗ[B] (AEval B K ξ × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B) :=
  LinearMap.mk₂ B (fun γ₀ y _ => (repL hξ (γ₀ * (AEval.of B K ξ).symm y.1)).coeff (finrank B K - 1))
    (fun _ _ _ => by funext; simp [add_mul]) (fun _ _ _ => by funext; simp)
    (fun _ _ _ => by funext; simp [mul_add]) (fun _ _ _ => by funext; simp)
lemma gam1_bij:Function.Bijective (gam1 hξ W):=by
  have:Function.Injective (gam1 hξ W):=(injective_iff_map_eq_zero _).2 fun γ h => by_contra fun h0 => by
    have:=congrFun (LinearMap.congr_fun h (AEval.of B K ξ (γ⁻¹ * aeval ξ (X ^ (finrank B K - 1):B[X])),0)) 0
    rw [gam1,LinearMap.mk₂_apply,LinearEquiv.symm_apply_apply,mul_inv_cancel_left₀ h0,← rep_eq,
      rep_unique hξ (by rw [degree_X_pow]; exact_mod_cast by omega)] at this
    simp at this
  refine ⟨this,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 this⟩
  rw [finrank_linearMap,finrank_prod,← (AEval.of B K ξ).finrank_eq]; simp
lemma Pr_gam1 (E:(AEval B K ξ × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B)→Prop) :
    Pr (fun γ₀ => E (gam1 hξ W γ₀))=Pr E:=PolyMultLevels.Pr_equiv (Equiv.ofBijective _ (gam1_bij hξ he)) E
lemma kills1_iff (hS:Tr x S) (hd:d≤(Finset.card S)):(∃ g₁∈degreeLT B d,∀ p∈S,Agrees1 x U ξ ψ v γ₀ g₁ p) ↔
    ∀ a∈IS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S,gam1 hξ W γ₀ a=0:=by
  have hg:=(gap_field hξ).mono he
  have e : ∀ (g:Fin 1→degreeLT B d) p,Agrees d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v)
      (gam1 hξ W γ₀) g p↔Agrees1 x U ξ ψ v γ₀ (g 0) p:=fun g p => by
    rw [Agrees,Fin.forall_fin_one,word,quo_alg hg,Ring.inverse_eq_inv',← div_eq_mul_inv]
    rfl
  rw [← agrees_iff hg hS hd]
  exact ⟨fun ⟨g,a,b⟩ => ⟨fun _ => ⟨g,a⟩,fun p hp => (e _ p).2 (b p hp)⟩,
    fun ⟨g,b⟩ => ⟨g 0,(g 0).2,fun p hp => (e _ p).1 (b p hp)⟩⟩
lemma Pr_pass1 (hS:Tr x S) (hd:d≤(Finset.card S)) {ν:ℕ}
    (h:ν≤cost d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S) :
    Pr (fun γ₀ => ∃ g₁∈degreeLT B d,∀ p∈S,Agrees1 x U ξ ψ v γ₀ g₁ p)≤1 / (Fintype.card B:ℝ) ^ ν:=by
  rw [PolyMultLevels.Pr_congr fun _ => kills1_iff hξ he hS hd,Pr_gam1 hξ he fun γ => ∀ a∈_,γ a=0]
  simpa using Pr_kills_le (s:=1) h
omit he in
noncomputable def JS (d:ℕ) (x:ι→B) (U:ι→W→B) (ψ:W→K) (v:K) (Pl:Submodule B[X] (Vec B W))
    (T:Finset ι):Submodule B K where
  carrier:={γ₀ | JJ d x U ξ ψ v Pl T γ₀}
  zero_mem':=⟨0,zero_mem _,fun φ _ => mem_Lam.2 (by simp [rep_eq hξ]),fun p _ => by simp [Agrees1,rep_eq hξ]⟩
  add_mem':=fun ⟨g,a,b,c⟩ ⟨g',a',b',c'⟩ => ⟨g + g',add_mem a a',fun φ h => mem_Lam.2 (by
    have h1:=mem_Lam.1 (b h)
    have h2:=mem_Lam.1 (b' h)
    simp only [rep_eq hξ,add_mul,map_add,mul_add,sum_add_distrib] at h1 h2 ⊢
    linear_combination h1 + h2),fun p hp => by
    have h1:=c p hp
    have h2:=c' p hp
    simp only [Agrees1,rep_eq hξ,add_mul,map_add,eval_add,coeff_add] at h1 h2 ⊢
    rw [h1,h2]⟩
  smul_mem':=fun t _ ⟨g,a,b,c⟩ => ⟨t • g,Submodule.smul_mem _ _ a,fun φ h => mem_Lam.2 (by
    have h1:=mem_Lam.1 (b h)
    simp only [rep_eq hξ,smul_mul_assoc,map_smul,mul_smul_comm,← smul_sum,← smul_add] at h1 ⊢
    rw [h1]),fun p hp => by
    have h1:=c p hp
    simp only [Agrees1,rep_eq hξ,smul_mul_assoc,map_smul,eval_smul,Polynomial.coeff_smul] at h1 ⊢
    rw [h1]⟩
omit hξ he
lemma g1_unique {Pl:Submodule B[X] (Vec B W)} (h0 : ∃ a∈Pl,a.1≠0) {g g':B[X]}
    (h:Pl≤Lam1 B ξ ψ v γ₀ g) (h':Pl≤Lam1 B ξ ψ v γ₀ g'):g=g':=by
  obtain ⟨a,ha,a0⟩:=h0
  exact mul_right_cancel₀ (minpoly.ne_zero (IsIntegral.of_finite B ξ)) (add_right_cancel
    (mul_left_cancel₀ a0 ((mem_Lam.1 (h ha)).symm.trans (mem_Lam.1 (h' ha)))))
lemma Pr_sub_iff (V:Submodule B K) (ν:ℕ) :
    Pr (· ∈ V)≤1 / (Fintype.card B:ℝ) ^ ν↔finrank B V + ν≤finrank B K:=by
  have hQ:=Q_gt (B:=B)
  have:=V.finrank_le
  rw [Pr_cast,SampledLists.Pr_subm]
  push_cast
  rw [one_div_pow,one_div_le_one_div (by positivity) (by positivity),pow_le_pow_iff_right₀ hQ]
  omega
lemma greedy_sub (J:Finset ι→Submodule B K) (anti : ∀ S T,S ⊆ T→J T≤J S)
    (h : ∀ T',(∀ p∈T,J T'≤J (insert p T'))→J T'≤J T) :
    ∀ ν,finrank B (J T) + ν≤finrank B K → ∃ T' ⊆ T,(Finset.card T')≤ν∧finrank B (J T') + ν≤finrank B K
  | 0,_ => ⟨∅,empty_subset _,le_rfl,(J ∅).finrank_le⟩
  | ν + 1,hν => by
    obtain ⟨T',a,b,c⟩:=greedy_sub J anti h ν (by omega)
    by_cases e : ∀ p∈T,J T'≤J (insert p T')
    · exact ⟨T',a,by omega,by have:=Submodule.finrank_mono (h T' e); omega⟩
    · push Not at e
      obtain ⟨p,hp,e⟩:=e
      have:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (anti _ _ (subset_insert p T')) e)
      exact ⟨insert p T',insert_subset hp a,(card_insert_le _ _).trans (by omega),by omega⟩
theorem unionStaggered (hξ:IsGenerator B ξ) (hn:Fintype.card ι≤n) {Pl:Submodule B[X] (Vec B W)}
    (h0 : ∃ a∈Pl,a.1≠0) (ν:ℕ) :
    Pr (fun γ₀ => ∃ T,ν≤(Finset.card T)∧Pr (JJ d x U ξ ψ v Pl T)≤1 / (Fintype.card B:ℝ) ^ ν ∧
      JJ d x U ξ ψ v Pl T γ₀)≤ws (Fintype.card B) n 1 (0,ν):=by
  have anti : ∀ S T,S ⊆ T→JS hξ d x U ψ v Pl T≤JS hξ d x U ψ v Pl S :=
    fun S T h _ ⟨g,a,b,c⟩ => ⟨g,a,b,fun p hp => c p (h hp)⟩
  refine (union_le' {T∈powersetCard ν univ | Pr (JJ d x U ξ ψ v Pl T)≤1 / (Fintype.card B:ℝ) ^ ν}
    (JJ d x U ξ ψ v Pl) (N:=n.choose ν) (by positivity) ?_ (fun T h => (mem_filter.1 h).2) ?_).trans
    (le_of_eq (by simp [ws,div_eq_mul_inv]))
  · exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
  · rintro γ₀ ⟨T,t1,t2,t3⟩
    obtain ⟨T',a,b,c⟩:=greedy_sub (T:=T) _ anti (fun T' h γ ⟨g,a,b,c⟩ => ⟨g,a,b,fun p hp => by
      obtain ⟨g',-,b',c'⟩:=h p hp ⟨g,a,b,c⟩
      exact g1_unique h0 b' b ▸ c' p (mem_insert_self _ _)⟩) ν ((Pr_sub_iff (JS hξ d x U ψ v Pl T) ν).1 t2)
    obtain ⟨T'',s1,s2,s3⟩:=exists_subsuperset_card_eq a b t1
    exact ⟨T'',mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,s3⟩,(Pr_mono (anti _ _ s1)).trans
      ((Pr_sub_iff (JS hξ d x U ψ v Pl T') ν).2 c)⟩,anti _ _ s2 t3⟩
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false)
open PinProtocolCounts (cross)
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r:ℕ} {x:ι→B}
  {U:ι→W→B} {S:Finset ι} {φ:Vec B W}
lemma mult_of_smul (hφ:IsFrac φ) {χ:Vec B W} {g f:B[X]} (g0:g≠0) (e:g • χ=f • φ) :
    ∃ f':B[X],χ=f' • φ:=by
  have e1:g * χ.1=f * φ.1:=congrArg Prod.fst e
  have e2 : ∀ i,g * χ.2 i=f * φ.2 i:=fun i => congrFun (congrArg Prod.snd e) i
  obtain ⟨-,a,b,h⟩:=isFrac_iff.1 hφ
  obtain ⟨k,rfl⟩:g∣f:=by
    rw [← mul_one f,← h,mul_add,mul_sum]
    exact dvd_add ⟨a * χ.1,by linear_combination -a * e1⟩
      (dvd_sum fun i _ => ⟨b i * χ.2 i,by linear_combination -b i * e2 i⟩)
  exact ⟨k,smul_right_injective _ g0 (e.trans (mul_smul _ _ _))⟩
lemma Z_smul_mem {E:Finset ι} {f:B[X]} {j:ℕ} (h:f.natDegree + (Finset.card E) + nrm d φ < j)
    (hS : ∀ p∈S,p∉E→Fits x U φ p):(f * Z x E) • φ∈Lev d x U S j:=by
  have h1:(f * Z x E) • φ∈Lev d x U ∅ j :=
    smul_mem_Lev ((Nat.add_le_add_right natDegree_mul_le _).trans_lt (by rwa [Z_eq,PinProtocolCounts.Z_deg])) (by simp)
  refine ⟨h1.1,h1.2.1,fun p hp i => ?_⟩
  by_cases e:p∈E
  · simp [Z_eq,PinProtocolCounts.Z_root e]
  · simp [mul_assoc,hS p hp e i]
section
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {ψ:W→M} {v:M}
lemma kinds0 (hM:Gap B M 2) (hA:d + 1 + r≤As) (hS:Tr x S) (hc:(Finset.card S)=As) :
    r + 1≤cost d x U ∅ ψ v S∨(cost d x U ∅ ψ v S∈costs d As r∧Rank2 (NS d x U ∅ ψ v S)) ∨
    cost d x U ∅ ψ v S≤r ∧ ∃ φ∈cands d x U As r,Wh d x U ∅ ψ v As φ S:=by
  subst hc
  refine (le_or_gt _ _).imp_right fun h => ?_
  have hd:d≤(Finset.card S):=by omega
  have:=VS_fin (U:=U) hS hd
  have:FiniteDimensional B (NS d x U ∅ ψ v S):=Submodule.finiteDimensional_of_le NS_le
  have h1:=cost_add (U:=U) (O := ∅) (ψ:=ψ) (v:=v) hM hS hd
  refine (em _).imp (fun h2 => ⟨?_,h2⟩) fun h2 => ?_
  · have:=h2.two_le
    exact mem_filter.2 ⟨mem_range.2 h,by omega⟩
  · have h0:NS d x U ∅ ψ v S ≠ ⊥ := fun e => by rw [e,finrank_bot] at h1; omega
    obtain ⟨φ,f1,f2⟩:=whole_frac hS hd NS_le h0 h2
    have h3:=(whole_cost hM hS hd f1 h0 f2).1
    have h4:=miss_le (U:=U) hS φ
    exact ⟨by omega,φ,mem_cands.2 ⟨f1,by omega⟩,hS,rfl,h0,f2⟩
lemma Wh.shrink (hM:Gap B M 2) (hφ:IsFrac φ) (h:Wh d x U ∅ ψ v As φ S) (hd:d≤As) {T:Finset ι}
    (hT:T ⊆ {p∈S | ¬ Fits x U φ p}) :
    ∃ S' ⊆ S,d≤(Finset.card S')∧Wh d x U ∅ ψ v (Finset.card S') φ S'∧{p∈S' | ¬ Fits x U φ p}=T:=by
  obtain ⟨h1,rfl,h3,h4⟩:=h
  obtain ⟨c1,c2⟩:=whole_cost hM h1 hd hφ h3 h4
  obtain ⟨G,g1,g2,g3,-⟩:=ord_spec (B:=B) (defect ψ v φ)
  have hc : #{p∈S | Fits x U φ p} + #{p∈S | ¬ Fits x U φ p}=(Finset.card S):=card_filter_add_card_filter_not _
  have hu : #({p∈S | Fits x U φ p}∪T) = #{p∈S | Fits x U φ p} + (Finset.card T) :=
    card_union_of_disjoint (disjoint_left.2 fun p a b => (mem_filter.1 (hT b)).2 (mem_filter.1 a).2)
  have s:{p∈S | Fits x U φ p}∪T ⊆ S:=union_subset (filter_subset _ _) (hT.trans (filter_subset _ _))
  refine ⟨_,s,by omega,⟨PinProtocolCounts.Tr.mono h1 s,rfl,(Submodule.ne_bot_iff _).2 ⟨(G * Z x T) • φ,mem_NS.2
    ⟨Z_smul_mem (by omega) fun p hp e => (mem_filter.1 ((mem_union.1 hp).resolve_right e)).2,
      by rw [map_smul,mul_comm,mul_smul,g2,smul_zero],by simp⟩,
    smul_ne_zero (mul_ne_zero g1.ne_zero PinProtocolCounts.Z_monic.ne_zero) fun e => hφ.1.ne_zero (congrArg Prod.fst e)⟩,
    fun χ hχ => ?_⟩,?_⟩
  · obtain ⟨f,e⟩:=h4 _ (NS_up hM h1 s (by omega) hχ)
    exact mult_of_smul hφ PinProtocolCounts.Z_monic.ne_zero e
  · ext p
    simp only [mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_left fun a => h.2 a.2,fun h => ⟨.inr h,(mem_filter.1 (hT h)).2⟩⟩
def EvItem (d:ℕ) (x:ι→B) (U:ι→W→B) (ψ:W→M) (v:M) (φ:Vec B W) (T:Finset ι)
    (γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B):Prop :=
  ∃ S,(d≤(Finset.card S)∧Wh d x U ∅ ψ v (Finset.card S) φ S∧{p∈S | ¬ Fits x U φ p}=T) ∧ ∀ a∈IS d x U ∅ ψ v S,γ a=0
lemma Pr_EvItem (hM:Gap B M 2) (hφ:IsFrac φ) (T:Finset ι) {ν:ℕ}
    (hν:ν≤nrm d φ + (Finset.card T) + ord B (defect ψ v φ)) :
    Pr (EvItem d x U ψ v φ T)≤1 / (Fintype.card B:ℝ) ^ ν:=by
  by_cases h : ∃ S,d≤(Finset.card S)∧Wh d x U ∅ ψ v (Finset.card S) φ S∧{p∈S | ¬ Fits x U φ p}=T
  · obtain ⟨S₀,a0,⟨a1,-,a3,a4⟩,rfl⟩:=h
    exact (Pr_mono fun γ ⟨S,⟨b0,⟨b1,_,b3,b4⟩,b5⟩,b6⟩ a ha => b6 a (whole_image hM b1 b0 hφ b3 b4
      a1 a0 (fun p hp hf => filter_subset _ _ (b5 ▸ mem_filter.2 ⟨hp,hf⟩)) ha)).trans
      ((Pr_kills_le (s:=1) (hν.trans (whole_cost hM a1 a0 hφ a3 a4).1)).trans_eq (by rw [one_mul]))
  · rw [Pr_false fun γ ⟨S,h1,_⟩ => h ⟨S,h1⟩]
    positivity
lemma Wh.evWhole (hM:Gap B M 2) (hφ:IsFrac φ) (h:Wh d x U ∅ ψ v As φ S) (hd:d≤As) {T:Finset ι}
    (hT:T ⊆ {p∈S | ¬ Fits x U φ p}) {γ} (k : ∀ a∈IS d x U ∅ ψ v S,γ a=0):EvItem d x U ψ v φ T γ :=
  let ⟨S',a,b⟩:=h.shrink hM hφ hd hT
  ⟨S',b,fun y hy => k y (IS_mono hM h.1 a b.1 hy)⟩
lemma Pr_EGap (hM:Gap B M 2) (hn:Fintype.card ι≤n) (hφ:IsFrac φ) (u:ℕ) :
    Pr (fun γ => ∃ T∈powersetCard u univ,EvItem d x U ψ v φ T γ)≤ws (Fintype.card B) n 1 (nrm d φ,u) :=
  (union_le' _ _ (N:=n.choose u) (by positivity)
    (by exact_mod_cast (card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
    (fun T hT => Pr_EvItem hM hφ T (ν:=nrm d φ + u) (by have:=(mem_powersetCard.1 hT).2; omega))
    fun _ h => h).trans (le_of_eq (by simp [ws,div_eq_mul_inv]))
lemma cost_exact (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) (h0:φ.1≠0) (h:defect ψ v φ=0) :
    cost d x U ∅ ψ v S≤nrm d φ + #{p∈S | ¬ Fits x U φ p}:=by
  obtain ⟨E,hE⟩ : ∃ E,{p∈S | ¬ Fits x U φ p}=E:=⟨_,rfl⟩
  have:=VS_fin (U:=U) hS hd
  have:FiniteDimensional B (NS d x U ∅ ψ v S):=Submodule.finiteDimensional_of_le NS_le
  have h1:=cost_add (U:=U) (O := ∅) (ψ:=ψ) (v:=v) hM hS hd
  have ne:Z x E • φ≠0:=smul_ne_zero PinProtocolCounts.Z_monic.ne_zero fun e => h0 (congrArg Prod.fst e)
  have le : ∀ f∈degreeLT B ((Finset.card S) - d - (Finset.card E) - nrm d φ),f • Z x E • φ∈NS d x U ∅ ψ v S:=fun f hf => by
    rcases (PolyMultLevels.deg_lt_iff _ _).1 (mem_degreeLT.1 hf) with rfl | hf
    · rw [zero_smul]; exact zero_mem _
    · rw [← mul_smul]
      exact mem_NS.2 ⟨Z_smul_mem (by omega) fun p hp e => by_contra fun c => e (hE ▸ mem_filter.2 ⟨hp,c⟩),
        by rw [map_smul,h,smul_zero],by simp⟩
  have h2:=LinearMap.finrank_le_finrank_of_injective
    (f:=((LinearMap.toSpanSingleton B[X] (Vec B W) (Z x E • φ)).restrictScalars B).restrict le)
    fun a b e => Subtype.ext (smul_left_injective B[X] ne (congrArg Subtype.val e))
  rw [(degreeLTEquiv B _).finrank_eq,finrank_fin_fun] at h2
  rw [hE]
  omega
variable {R':Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
  {ψ':W→R'} {v':R'}
lemma NS_pair:NS d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') S =
    NS d x U ∅ ψ v S ⊓ LinearMap.ker ((defect ψ' v').restrictScalars B):=by
  ext φ
  simp [mem_NS,defect_pair,and_assoc]
lemma cost_pair (hM:Gap B M 2) (hR:Gap B R' 2) (hS:Tr x S) (hd:d≤(Finset.card S)) :
    cost d x U ∅ ψ v S≤cost d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') S ∧
      cost d x U ∅ (fun i => (ψ i,ψ' i)) (v,v') S≤cost d x U ∅ ψ v S + finrank B R':=by
  have:=VS_fin (U:=U) hS hd
  have:FiniteDimensional B (NS d x U ∅ ψ v S):=Submodule.finiteDimensional_of_le NS_le
  have:Module.Finite B R':=Module.Finite.of_finite
  have h1:=cost_add (U:=U) (O := ∅) (ψ:=ψ) (v:=v) hM hS hd
  have h2:=cost_add (U:=U) (O := ∅) (ψ:=fun i => (ψ i,ψ' i)) (v:=(v,v')) (hM.prod hR) hS hd
  have h3:=SampledLists.rank_null ((defect ψ' v').restrictScalars B) (NS d x U ∅ ψ v S)
  have h4:=((NS d x U ∅ ψ v S).map ((defect ψ' v').restrictScalars B)).finrank_le
  rw [NS_pair] at h2
  omega
end
lemma one_cls {α:Type} (I:Finset α) (f:α→ℝ) (hf : ∀ a,0≤f a) (g:α→ℝ) {e:ℝ} (he:0 < e)
    (h : ∑ a∈I,f a * g a < e ^ 2) : ∑ a∈I,f a < e ∨ ∃ a∈I,g a < e:=by
  by_contra c
  push Not at c
  have:=sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (c.2 a ha) (hf a)
  rw [← sum_mul] at this
  nlinarith [c.1]
lemma full_count (hS:Tr x S) {ν:ℕ} (hν:d + ν < (Finset.card S)) (P:Finset (Vec B W))
    (hP : ∀ φ∈P,IsFrac φ∧nrm d φ + #{p∈S | ¬ Fits x U φ p}=ν) :
    ((Finset.card P):ℝ)≤max 1 (((Fintype.card B:ℝ) ^ (2 * ν + 2 - ((Finset.card S) - d)) - 1) / (Fintype.card B - 1)):=by
  have hQ:=Q_gt (B:=B)
  by_cases h:(Finset.card P)≤1
  · exact le_max_of_le_left (by exact_mod_cast h)
  have mem : ∀ φ∈P,∀ c:B,(C c * Z x {p∈S | ¬ Fits x U φ p}) • φ∈Lev d x U S (ν + 1):=fun φ h c =>
    Z_smul_mem (by have:=(hP φ h).2; rw [natDegree_C]; omega) fun p hp e =>
      by_contra fun c => e (mem_filter.2 ⟨hp,c⟩)
  have nz : ∀ (c:B) E,c≠0→C c * Z x E≠0:=fun c E h => mul_ne_zero (C_ne_zero.2 h) PinProtocolCounts.Z_monic.ne_zero
  obtain ⟨a,ha,b,hb,ab⟩:=one_lt_card.1 (not_le.1 h)
  have:=Lev_fin (U:=U) (j:=ν + 1) hS hν
  have h1:=SampledLists.Vs_dim (m:=(Finset.card S) - d) (j:=ν + 1) hS (by omega) (by omega) (Lev_eq (d:=d) (x:=x) (U:=U) S _ ▸ mem a ha 1)
    (Lev_eq (d:=d) (x:=x) (U:=U) S _ ▸ mem b hb 1) (by
      rw [cross_smul]
      exact smul_ne_zero (mul_ne_zero (nz _ _ one_ne_zero) (nz _ _ one_ne_zero)) fun e =>
        ab (PinProtocolCounts.red_eq (isFrac_iff.1 (hP a ha).1) (isFrac_iff.1 (hP b hb).1) e))
  rw [← Lev_eq] at h1
  replace h1:finrank B (Lev d x U S (ν + 1)) + ((Finset.card S) - d)≤2 * (ν + 1):=h1
  have h2:=card_le_card_of_injOn (s:=(univ.erase (0:B)) ×ˢ P) (t:=(SampledLists.fs (Lev d x U S (ν + 1))).erase 0)
    (fun y => (C y.1 * Z x {p∈S | ¬ Fits x U y.2 p}) • y.2) (fun y hy => by
      obtain ⟨y1,y2⟩:=mem_product.1 hy
      exact mem_erase.2 ⟨smul_ne_zero (nz _ _ (mem_erase.1 y1).1) fun e => (hP _ y2).1.1.ne_zero
        (congrArg Prod.fst e),SampledLists.mem_fs.2 (mem _ y2 _)⟩) (by
      rintro ⟨c,φ⟩ hy ⟨c',φ'⟩ hy' e
      obtain ⟨y1,y2⟩:=mem_product.1 hy
      obtain rfl:φ=φ':=frac_unique (hP _ y2).1 (hP _ (mem_product.1 hy').2).1 (nz _ _ (mem_erase.1 y1).1) e
      have:=smul_left_injective _ (fun e => (hP _ y2).1.1.ne_zero (congrArg Prod.fst e):φ≠0) e
      exact Prod.ext (C_injective (mul_right_cancel₀ PinProtocolCounts.Z_monic.ne_zero this)) rfl)
  rw [card_product,card_erase_of_mem (mem_univ _),card_erase_of_mem (SampledLists.mem_fs.2 (zero_mem _)),SampledLists.card_fs,
    card_univ] at h2
  refine le_max_of_le_right ((le_div_iff₀' (by linarith)).2 ?_)
  have h3:=Nat.pow_le_pow_right (Fintype.card_pos (α:=B))
    (show finrank B (Lev d x U S (ν + 1))≤2 * ν + 2 - ((Finset.card S) - d) by omega)
  have h4:1≤Fintype.card B:=Fintype.card_pos
  have h5:=h2.trans (Nat.sub_le_sub_right h3 1)
  have h6:1≤Fintype.card B ^ (2 * ν + 2 - ((Finset.card S) - d)):=Nat.one_le_pow _ _ h4
  exact_mod_cast h5
variable {K:Type} [Field K] [Algebra B K] [Fintype K] {𝒜:Finset K}
theorem fulls (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (he:max r 1 < finrank B K)
    (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) (ν₀:ℕ) {ρ₂:ℕ} (h2:ρ₂≤r + 1) {es:ℝ} (hes:0 < es) :
    Pr (fun o:𝒜 × (W→K) => ¬ ∀ v:K,∃ φ₀:Vec B W,
      ∑ ν∈Ico ν₀ ρ₂,1 / (Fintype.card B:ℝ) ^ (ν + (As - d)) *
        #{S:Finset ι | cost d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) S=ν ∧
          ∃ φ≠φ₀,IsFrac φ∧Wh d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) As φ S}≤es) ≤
      term4 (Fintype.card B) n d As r (finrank B K) (Finset.card 𝒜) ν₀ ρ₂ es:=by
  have hQ:=Q_gt (B:=B)
  let nu:Finset ι × Vec B W→ℕ:=fun a => nrm d a.2 + #{p∈a.1 | ¬ Fits x U a.2 p}
  let I:={a∈{S∈powersetCard As (univ:Finset ι) | Tr x S} ×ˢ cands d x U As r | nu a∈Ico ν₀ ρ₂}
  let f:Finset ι × Vec B W→ℝ:=fun a => 1 / (Fintype.card B:ℝ) ^ (nu a + (As - d))
  have f0 : ∀ a,0≤f a:=fun a => by positivity
  have fib : ∀ J ⊆ I,∑ a∈J,f a = ∑ ν∈Ico ν₀ ρ₂,1 / (Fintype.card B:ℝ) ^ (ν + (As - d)) *
      #{a∈J | nu a=ν}:=fun J hJ => by
    rw [← sum_fiberwise_of_maps_to (g:=nu) fun a h => (mem_filter.1 (hJ h)).2]
    refine sum_congr rfl fun ν _ => ?_
    rw [sum_congr rfl (g:=fun _ => 1 / (Fintype.card B:ℝ) ^ (ν + (As - d))) fun a h => by
      rw [← (mem_filter.1 h).2],sum_const,nsmul_eq_mul,mul_comm]
  have tot : ∑ a∈I,f a≤n.choose As * ∑ ν∈Ico ν₀ ρ₂,max 1 (((Fintype.card B:ℝ) ^ (2 * ν + 2 - (As - d)) - 1) /
      (Fintype.card B - 1)) / Fintype.card B ^ (ν + (As - d)):=by
    rw [fib I Subset.rfl,mul_sum]
    refine sum_le_sum fun ν hν => ?_
    have:=(mem_Ico.1 hν).2
    rw [one_div_mul_eq_div,← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_trans (Nat.cast_le.2 (card_le_card (filter_subset_filter _
      (filter_subset _ _)))) ?_) (by positivity)
    rw [card_filter,sum_product,Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ fun S hS => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn)))
      (by positivity)))
    obtain ⟨s1,s2⟩:=mem_filter.1 hS
    obtain rfl:=(mem_powersetCard.1 s1).2
    rw [← card_filter]
    exact full_count s2 (by omega) _ fun φ h => ⟨(mem_cands.1 (mem_filter.1 h).1).1,(mem_filter.1 h).2⟩
  have memI : ∀ a,a∈I↔(Finset.card a.1)=As∧Tr x a.1∧Cand d x U As r a.2∧nu a∈Ico ν₀ ρ₂:=fun a => by
    simp only [I,mem_filter,mem_product,mem_powersetCard,mem_cands,subset_univ,true_and,and_assoc]
  have hnu : ∀ S φ,nu (S,φ)=nrm d φ + #{p∈S | ¬ Fits x U φ p}:=fun _ _ => rfl
  clear_value I f nu
  have hK:Fintype.card K=Fintype.card B ^ finrank B K:=Module.card_eq_pow_finrank
  have col:=col_long (B:=B) (𝒜:=𝒜) (ψ:=fun y:W→K => y) (db:=d + 2 * r) (by positivity) (by positivity)
    delta_unif fun g hg hd => Pr_root 𝒜 hg hd
  rw [hK,Nat.cast_pow] at col
  have mk:=markov (f:=fun o:𝒜 × (W→K) =>
    ∑ a∈I,f a * ∑ b∈I with b.2≠a.2,f b * 0 ^ ord B (∑ i,cross a.2 b.2 i • AEval.of B K o.1.1 (o.2 i)))
    (fun o => sum_nonneg fun a _ => mul_nonneg (f0 a) (sum_nonneg fun b _ => mul_nonneg (f0 b) (pow_nonneg le_rfl _)))
    (pow_pos hes 2)
  refine le_trans (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_) (mk.trans ?_)
  · obtain ⟨J,hJ⟩ : ∃ J:Finset (Finset ι × Vec B W),∀ a,a∈J↔a∈I ∧
        defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) a.2=0:=⟨_,fun _ => mem_filter⟩
    have JI:J ⊆ I:=fun a h => ((hJ a).1 h).1
    have hg:=gap_field (h𝒜 _ o.1.2)
    have lt : ∑ a∈J,f a * ∑ b∈J with b.2≠a.2,f b < es ^ 2:=by
      refine lt_of_le_of_lt (le_trans (sum_le_sum fun a ha => ?_) (sum_le_sum_of_subset_of_nonneg JI
        fun a _ _ => mul_nonneg (f0 a) (sum_nonneg fun b _ => mul_nonneg (f0 b) (pow_nonneg le_rfl _)))) (not_le.1 ho)
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun b hb => ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ JI) fun b _ _ => mul_nonneg (f0 b) (pow_nonneg le_rfl _))) (f0 a)
      rw [cross_defect _ (AEval.of B K o.1.1 v),((hJ a).1 ha).2,((hJ b).1 (mem_filter.1 hb).1).2,smul_zero,
        smul_zero,add_zero,ord_eq_zero.2 rfl,pow_zero,mul_one]
    have key : ∃ φ₀,∑ b∈J with b.2≠φ₀,f b≤es:=by
      rcases one_cls J f f0 _ hes lt with h | ⟨a,-,h⟩
      · exact ⟨0,(sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => f0 a).trans h.le⟩
      · exact ⟨_,h.le⟩
    obtain ⟨φ₀,h⟩:=key
    refine ⟨φ₀,le_trans ?_ h⟩
    rw [fib _ ((filter_subset _ _).trans JI)]
    refine sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card_of_surjOn Prod.fst
      fun S hS => ?_)) (by positivity)
    obtain ⟨c,φ,ne,a0,a1,rfl,a3,a4⟩:=(mem_filter.1 hS).2
    have:=(mem_Ico.1 hν).2
    have c1:=(whole_cost (hg.mono (by omega)) a1 (by omega) a0 a3 a4).1
    have c2:defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) φ=0 :=
      by_contra fun e => by have:=hg.le_ord e; omega
    have c3:=cost_exact (d:=d) (U:=U) (hg.mono (by omega)) a1 (by omega) a0.1.ne_zero c2
    have c4:=miss_le (U:=U) a1 φ
    have c5:nu (S,φ)=ν:=by rw [hnu]; omega
    exact ⟨(S,φ),mem_filter.2 ⟨mem_filter.2 ⟨(hJ _).2 ⟨(memI _).2 ⟨rfl,a1,⟨a0,by
      show nrm d φ + miss x U (Finset.card S) φ≤r; omega⟩,c5 ▸ hν⟩,c2⟩,ne⟩,c5⟩,rfl⟩
  · simp only [Ex_sum,Ex_mul]
    rw [term4,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun a _ => f0 a) tot 2) col.1)) (by positivity)
    rw [sq,mul_left_comm,sum_mul]
    refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (f0 a)
    rw [mul_comm,sum_mul]
    refine (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (f0 b)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => mul_nonneg (f0 b) col.1)
    have ca:=((memI _).1 ha).2.2.1
    have cb:=((memI _).1 (mem_filter.1 hb).1).2.2.1
    exact col.2 _ (fun e => (mem_filter.1 hb).2 (PinProtocolCounts.red_eq (isFrac_iff.1 ca.1) (isFrac_iff.1 cb.1) e).symm)
      (PinProtocolCounts.cross_deg (le_of_add_le_left ca.2) (le_of_add_le_left cb.2))
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false Pr_or_le Pr_count rep rep_spec)
open PinProtocolCounts (cross)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  (d:ℕ) (x:ι→B) (U:ι→W→B) (ξ:K) (ψ:W→K) (v:K) (As r ρ₁ ν₀ ρ₂:ℕ) (low:Finset (ℕ × ℕ))
  (P₀ P₁:Submodule B[X] (Vec B W)) (φ₀:Vec B W)
local notation "ψ₀" => fun i => AEval.of B K ξ (ψ i)
local notation "v₀" => AEval.of B K ξ v
local notation "QQ" => (Fintype.card B:ℝ)
lemma Pr_or {Ω:Type} [Fintype Ω] {E F:Ω→Prop} {a b:ℝ} (h:Pr E≤a) (h':Pr F≤b) :
    Pr (fun o => E o∨F o)≤a + b:=(Pr_or_le _ _).trans (add_le_add h h')
lemma Ex_add {Ω:Type} [Fintype Ω] (f g:Ω→ℝ):Ex (fun o => f o + g o)=Ex f + Ex g:=by
  simp only [Ex,sum_add_distrib,add_div]
lemma le_mx {α:Type} {s:Finset α} (f:α→ℝ) {a:α} (h:a∈s):f a≤mx s f :=
  (le_fold_max _).2 (.inr ⟨a,h,le_rfl⟩)
lemma mx_nonneg {α:Type} (s:Finset α) (f:α→ℝ):0≤mx s f:=(le_fold_max _).2 (.inl le_rfl)
def Pass (T:Finset ι) (γ₀:K):Prop := ∃ g₁∈degreeLT B d,∀ p∈T,Agrees1 x U ξ ψ v γ₀ g₁ p
noncomputable def cnt (Ts:Finset (Finset ι)) (γ₀:K):ℝ := #{T∈Ts | Pass d x U ξ ψ v T γ₀}
noncomputable def I1:Finset (Finset ι) :=
  {T∈powersetCard (d + (r + 1)) univ | Tr x T∧r + 1≤cost d x U ∅ ψ₀ v₀ T}
noncomputable def I2 (ν:ℕ):Finset (Finset ι) :=
  {T∈powersetCard (d + (ν + 2)) univ | Tr x T∧cost d x U ∅ ψ₀ v₀ T=ν∧Rank2 (NS d x U ∅ ψ₀ v₀ T)}
noncomputable def I2' (ν:ℕ):Finset (Finset ι) :=
  {T∈powersetCard (d + (ν + 2)) univ | Tr x T∧cost d x U ∅ ψ₀ v₀ T=ν∧Rank2 (NS d x U ∅ ψ₀ v₀ T) ∧
    SampledLists.satX (Submodule.span B[X] (NS d x U ∅ ψ₀ v₀ T:Set (Vec B W)))≠P₀}
noncomputable def I3 (ν:ℕ):Finset (Finset ι) :=
  {S | cost d x U ∅ ψ₀ v₀ S=ν ∧ ∃ φ≠φ₀,IsFrac φ∧Wh d x U ∅ ψ₀ v₀ As φ S}
noncomputable def I3':Finset (Finset ι) :=
  {S∈powersetCard As univ | Tr x S∧ρ₂≤cost d x U ∅ ψ₀ v₀ S∧ρ₂≤r}
noncomputable def HH:Finset (Vec B W) :=
  {φ∈cands d x U As r | (nrm d φ,miss x U As φ)∉low∧defect ψ₀ v₀ φ=0∧φ∉P₁}
variable {ξ} in
noncomputable def I4 (hξ:IsGenerator B ξ) (φ:Vec B W) (γ₀:K):Finset (Finset ι) :=
  {T∈powersetCard (miss x U As φ) univ | EvItem d x U ψ₀ v₀ φ T (gam1 hξ W γ₀)}
variable {ξ} in
noncomputable def mass (hξ:IsGenerator B ξ) (γ₀:K):ℝ :=
  1 / (QQ ^ (r + 1) * (As - (r + 1)).choose d) * cnt d x U ξ ψ v (I1 d x U ξ ψ v r) γ₀ +
  (∑ ν∈costs d As r with ν < ρ₁,1 / (QQ ^ ν * (As - ν - 2).choose d) * cnt d x U ξ ψ v (I2 d x U ξ ψ v ν) γ₀ +
  (∑ ν∈costs d As r with ρ₁≤ν,1 / (QQ ^ ν * (As - ν - 2).choose d) * cnt d x U ξ ψ v (I2' d x U ξ ψ v P₀ ν) γ₀ +
  (∑ ν∈Ico ν₀ ρ₂,1 / (QQ ^ (As - d) * (1:ℕ)) * cnt d x U ξ ψ v (I3 d x U ξ ψ v As φ₀ ν) γ₀ +
  (1 / (QQ ^ (As - d) * (1:ℕ)) * cnt d x U ξ ψ v (I3' d x U ξ ψ v As r ρ₂) γ₀ +
  ∑ φ∈HH d x U ξ ψ v As r low P₁,1 / QQ ^ (nrm d φ + miss x U As φ) * #(I4 d x U ψ v As hξ φ γ₀)))))
def BPass (Pl:Submodule B[X] (Vec B W)) (ν:ℕ) (γ₀:K):Prop:=(∃ a∈Pl,a.1≠0) ∧
  ∃ T,ν≤(Finset.card T)∧Pr (JJ d x U ξ ψ v Pl T)≤1 / QQ ^ ν∧JJ d x U ξ ψ v Pl T γ₀
def BH (γ₀:K):Prop := ∃ u∈range (r + 1),∃ T∈powersetCard u (univ:Finset ι),
  (∃ i,(i,u)∈types r \ low∧Pr (JJ d x U ξ ψ v P₁ T)≤1 / QQ ^ (i + u))∧JJ d x U ξ ψ v P₁ T γ₀
variable {d x U ξ ψ v As r ρ₁ ν₀ ρ₂ low P₀ P₁ φ₀} {n:ℕ} (hξ:IsGenerator B ξ)
lemma card_pow (hn:Fintype.card ι≤n) (m:ℕ) (p:Finset ι→Prop) {_:DecidablePred p} :
    (#{T∈powersetCard m univ | p T}:ℝ)≤n.choose m:=by
  exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
lemma Pr_BH (hn:Fintype.card ι≤n) (hr:r≤n):Pr (BH d x U ξ ψ v r low P₁) ≤
    ∑ u∈range (r + 1),mx {t∈types r \ low | t.2=u} (ws (Fintype.card B) n 1):=by
  refine union_le _ _ (fun u hu => ?_) fun _ h => h
  have c0:(0:ℝ) < n.choose u:=by exact_mod_cast Nat.choose_pos (by have:=mem_range.1 hu; omega)
  have m0:=mx_nonneg {t∈types r \ low | t.2=u} (ws (Fintype.card B) n 1)
  refine (union_le' _ _ (N:=n.choose u) (div_nonneg m0 c0.le)
    (by exact_mod_cast (card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn)) (fun T _ => ?_)
    fun _ h => h).trans (le_of_eq (mul_div_cancel₀ _ c0.ne'))
  by_cases h : ∃ i,(i,u)∈types r \ low∧Pr (JJ d x U ξ ψ v P₁ T)≤1 / QQ ^ (i + u)
  · obtain ⟨i,a,b⟩:=h
    refine (Pr_mono fun _ h => h.2).trans (b.trans ((le_div_iff₀ c0).2 (le_trans (le_of_eq ?_)
      (le_mx _ (mem_filter.2 ⟨a,rfl⟩)))))
    simp [ws,div_eq_inv_mul]
  · rw [Pr_false fun _ a => h a.1]; exact div_nonneg m0 c0.le
include hξ
lemma Pr_BPass (hn:Fintype.card ι≤n) (Pl:Submodule B[X] (Vec B W)) (ν:ℕ) :
    Pr (BPass d x U ξ ψ v Pl ν)≤ws (Fintype.card B) n 1 (0,ν):=by
  by_cases h : ∃ a∈Pl,a.1≠0
  · exact (Pr_mono fun _ h => h.2).trans (unionStaggered hξ hn h ν)
  · rw [Pr_false fun _ a => h a.1]; unfold ws; positivity
lemma Ex_cnt (he:2≤finrank B K) {Ts:Finset (Finset ι)} {ν:ℕ}
    (h : ∀ T∈Ts,Tr x T∧d≤(Finset.card T)∧ν≤cost d x U ∅ ψ₀ v₀ T) {a:ℝ} (ha:0≤a) :
    a * Ex (cnt d x U ξ ψ v Ts)≤a / QQ ^ ν * (Finset.card Ts):=by
  refine (mul_le_mul_of_nonneg_left ((Ex_card Ts _).trans_le (sum_le_card_nsmul _ _ _ fun T hT =>
    Pr_pass1 hξ he (h T hT).1 (h T hT).2.1 (h T hT).2.2)) ha).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring
lemma Ex_mass (hn:Fintype.card ι≤n) (he:2≤finrank B K) (hA:d≤As) {es C:ℝ}
    (hS0 : ∑ ν∈costs d As r with ν < ρ₁,1 / (QQ ^ (2 * ν) * (As - ν - 2).choose d) *
      #(spSet d x U ψ₀ (ν + 2) ν)≤es)
    (hP0 : ∑ ν∈costs d As r with ρ₁≤ν,1 / (QQ ^ (2 * ν) * (As - ν - 2).choose d) *
      #(I2' d x U ξ ψ v P₀ ν)≤es)
    (hB : ∑ ν∈Ico ν₀ ρ₂,1 / QQ ^ (ν + (As - d)) * #(I3 d x U ξ ψ v As φ₀ ν)≤es)
    (hH : ∑ φ∈HH d x U ξ ψ v As r low P₁,ws (Fintype.card B) n 2 (nrm d φ,miss x U As φ)≤es + C) :
    Ex (mass d x U ψ v As r ρ₁ ν₀ ρ₂ low P₀ P₁ φ₀ hξ)≤bb n d As (r + 1) / QQ ^ (2 * (r + 1)) + (es + (es + (es +
      ((if ρ₂≤r then n.choose As / QQ ^ (ρ₂ + (As - d)) else 0) + (es + C))))):=by
  have hg:=(gap_field hξ).mono he
  unfold mass
  simp only [Ex_add,Ex_sum,Ex_mul]
  refine add_le_add ?_ (add_le_add (le_trans (sum_le_sum fun ν _ => ?_) hS0) (add_le_add (le_trans (sum_le_sum
    fun ν _ => ?_) hP0) (add_le_add (le_trans (sum_le_sum fun ν _ => ?_) hB) (add_le_add ?_
      (le_trans (sum_le_sum fun φ hφ => ?_) hH)))))
  · refine (Ex_cnt hξ he (fun T h => let ⟨a,b⟩:=mem_filter.1 h
      ⟨b.1,by have:=(mem_powersetCard.1 a).2; omega,b.2⟩) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (card_pow hn _ _) (by positivity)).trans (le_of_eq ?_))
    rw [bb]; ring
  · refine (Ex_cnt hξ he (fun T h => let ⟨a,b⟩:=mem_filter.1 h
      ⟨b.1,by have:=(mem_powersetCard.1 a).2; omega,b.2.1.ge⟩) (by positivity)).trans
      (mul_le_mul (le_of_eq (by ring)) (Nat.cast_le.2 (card_le_card fun T h => ?_)) (by positivity) (by positivity))
    obtain ⟨a,b1,b2,b3⟩:=mem_filter.1 h
    have c:=(mem_powersetCard.1 a).2
    have e:NS d x U ∅ ψ₀ v₀ T=kerOn ψ₀ v₀ (VS d x U T):=by simp [NS]
    have:=cost_add (d:=d) (U:=U) (O := ∅) (ψ:=ψ₀) (v:=v₀) hg b1 (by omega)
    exact mem_filter.2 ⟨mem_filter.2 ⟨a,b1⟩,v₀,by rw [VS_rank b1 (by omega),← e]; omega,e ▸ b3⟩
  · exact (Ex_cnt hξ he (fun T h => let ⟨a,b⟩:=mem_filter.1 h
      ⟨b.1,by have:=(mem_powersetCard.1 a).2; omega,b.2.1.ge⟩) (by positivity)).trans (le_of_eq (by rw [I2']; ring))
  · exact (Ex_cnt hξ he (fun T h => let ⟨a,_,_,_,b⟩:=(mem_filter.1 h).2
      ⟨b.1,b.2.1 ▸ hA,a.ge⟩) (by positivity)).trans (le_of_eq (by rw [I3]; push_cast; ring))
  · refine (Ex_cnt hξ he (fun T h => let ⟨a,b⟩:=mem_filter.1 h
      ⟨b.1,(mem_powersetCard.1 a).2 ▸ hA,b.2.1⟩) (by positivity)).trans ?_
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left (card_pow hn _ _) (by positivity)).trans (le_of_eq (by push_cast; ring))
    · rw [filter_false_of_mem fun _ _ a => h a.2.2]; simp
  · refine (mul_le_mul_of_nonneg_left ((Ex_card _ fun T γ₀ => EvItem d x U ψ₀ v₀ φ T (gam1 hξ W γ₀)).trans_le
      ((sum_le_card_nsmul _ _ (1 / QQ ^ (nrm d φ + miss x U As φ)) fun T hT => ?_).trans
        ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_powersetCard _ _).trans_le
          (Nat.choose_le_choose _ hn))) (by positivity))))) (by positivity)).trans (le_of_eq ?_)
    · rw [Pr_gam1 hξ he]
      exact Pr_EvItem hg (mem_cands.1 (mem_filter.1 hφ).1).1 T (by have:=(mem_powersetCard.1 hT).2; omega)
    · rw [ws]; ring
omit hξ in
lemma Pr_cnt {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
    (ψ₂:W→M) (v₂:M) (Ts:Finset (Finset ι)) (ν:ℕ) {c:ℕ} (hc:0 < c) (γ₀:K) :
    Pr (fun γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B => ∃ G ⊆ Ts,c≤(Finset.card G) ∧ ∀ T∈G,Pass d x U ξ ψ v T γ₀ ∧
      ν≤cost d x U ∅ ψ₂ v₂ T ∧ ∀ a∈IS d x U ∅ ψ₂ v₂ T,γ a=0)≤1 / (QQ ^ ν * c) * cnt d x U ξ ψ v Ts γ₀:=by
  refine (Pr_count {T∈Ts | Pass d x U ξ ψ v T γ₀} (fun T γ => ν≤cost d x U ∅ ψ₂ v₂ T ∧
    ∀ a∈IS d x U ∅ ψ₂ v₂ T,γ a=0) hc fun γ ⟨G,a,b,e⟩ => b.trans (card_le_card fun T h =>
      by simp only [mem_filter]; exact ⟨⟨a h,(e T h).1⟩,(e T h).2⟩)).trans
    ((div_le_div_of_nonneg_right (sum_le_card_nsmul _ _ (1 / QQ ^ ν) fun T _ => ?_) (by positivity)).trans
      (le_of_eq (by rw [nsmul_eq_mul,cnt]; ring)))
  by_cases h:ν≤cost d x U ∅ ψ₂ v₂ T
  · exact (Pr_mono fun _ h => h.2).trans (by simpa using Pr_kills_le (s:=1) h)
  · rw [Pr_false fun _ a => h a.1]; positivity
variable (he:2≤finrank B K) {γ₀:K} {g₁:B[X]} (hg₁:g₁∈degreeLT B d) {φ φ':Vec B W} {S:Finset ι}
include he hg₁
lemma alive_Lam (hA:d≤As) (h:Wh d x U ∅ ψ₀ v₀ As φ S) (a : ∀ p∈S,Agrees1 x U ξ ψ v γ₀ g₁ p) :
    φ∈Lam1 B ξ ψ v γ₀ g₁:=by
  obtain ⟨χ,c1,c2⟩:=(Submodule.ne_bot_iff _).1 h.2.2.1
  obtain ⟨f,rfl⟩:=h.2.2.2 χ c1
  exact Lam_sat le_rfl ⟨f,by rintro rfl; simp at c2,NS_Lam hξ he h.1 (h.2.1 ▸ hA) hg₁ a c1⟩
omit hg₁ in
lemma norm_le_deg (hA:d≤As) (h0:γ₀≠0) (hφ:IsFrac φ) (h:Wh d x U ∅ ψ₀ v₀ As φ S) {lam:ℕ}
    {Pl:Submodule B[X] (Vec B W)} (hP:SampledLists.IsPl d lam Pl) (m:φ∈Pl) (le:Pl≤Lam1 B ξ ψ v γ₀ g₁) :
    nrm d φ≤lam:=by
  have hg:=(gap_field hξ).mono he
  obtain ⟨E,-,e1,e2,e3⟩:=h.shrink hg hφ hA (empty_subset _)
  obtain ⟨c1,c2⟩:=whole_cost hg e2.1 e1 hφ e2.2.2.1 e2.2.2.2
  refine SampledLists.norm_le_plane_degree (v:=U) (m:=(Finset.card E) - d) hP m (isFrac_iff.1 hφ) e2.1 (fun p hp => PinProtocolCounts.mem_Ag.2 (by_contra fun c =>
    notMem_empty p (e3 ▸ mem_filter.2 ⟨hp,c⟩))) (by omega) (by rw [← nrm_eq]; omega) fun a ha hv => ?_
  obtain ⟨f,rfl⟩:=e2.2.2.2 a (mem_NS.2 ⟨by rw [VS,Lev_eq]; exact hv,Lam1_kill hξ h0 (le ha),by simp⟩)
  funext i
  simp [cross]; ring
omit hg₁ in
lemma Pr_JJ (hA:d≤As) (hφ:IsFrac φ) (h:Wh d x U ∅ ψ₀ v₀ As φ S) {T:Finset ι}
    (hT:T ⊆ {p∈S | ¬ Fits x U φ p}) (m:φ∈P₁):Pr (JJ d x U ξ ψ v P₁ T)≤1 / QQ ^ (nrm d φ + (Finset.card T)):=by
  have hg:=(gap_field hξ).mono he
  obtain ⟨E,-,e1,e2,rfl⟩:=h.shrink hg hφ hA hT
  refine (Pr_mono fun γ ⟨g,a,b,c⟩ => ⟨g,a,fun p hp => ?_⟩).trans (Pr_pass1 hξ he e2.1 e1
    (le_of_add_le_left (whole_cost hg e2.1 e1 hφ e2.2.2.1 e2.2.2.2).1))
  by_cases f:Fits x U φ p
  · exact Lam_agrees hξ he hφ (b m) f
  · exact c p (mem_filter.2 ⟨hp,f⟩)
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr)
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι]
  {d n As r:ℕ} {x:ι→B} {U:ι→W→B}
theorem ups (hn:Fintype.card ι≤n) {low:Finset (ℕ × ℕ)} {cls:Finset Cls} (hs:Sorted d As r low cls)
    (e:ℕ) {ε':ℝ} (h1:0 < ε') :
    Pr (fun z:W→degreeLT B e => ¬ ∀ L ⊆ cands d x U As r,(∀ φ∈L,(nrm d φ,miss x U As φ)∈low) →
      (∀ φ∈L,∀ φ'∈L,φ≠φ' → ∃ lam Pl,SampledLists.IsPl d lam Pl∧φ∈Pl∧φ'∈Pl∧nrm d φ≤lam ∧
        nrm d φ'≤lam∧Meets d Pl z) →
      ∃ φs:Option (Vec B W),(∀ φ∈φs,φ∈L) ∧
        ∑ φ∈L with φ∉φs,ws (Fintype.card B) n 1 (nrm d φ,miss x U As φ)≤2 * ε') ≤
      PP (Fintype.card B) n d As e ε' cls :=
  ups_of hs hn h1 (Meets d (e:=e)) fun _ _ => meets_le
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false Pr_or_le Pr_count rep rep_spec)
open PinProtocolCounts (cross)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n:ℕ} {x:ι→B} {U:ι→W→B} {ξ:K} {ψ:W→K} {v:K} {As r ρ₁ ν₀ ρ₂ r₀ c' e':ℕ}
  {low:Finset (ℕ × ℕ)} {P₀ P₁:Submodule B[X] (Vec B W)} {φ₀:Vec B W} {ε' ε'':ℝ}
local notation "ψ₀" => fun i => AEval.of B K ξ (ψ i)
local notation "v₀" => AEval.of B K ξ v
local notation "QQ" => (Fintype.card B:ℝ)
def UpsOK (d:ℕ) (x:ι→B) (U:ι→W→B) (n As r:ℕ) (low:Finset (ℕ × ℕ)) (ε':ℝ) {e:ℕ}
    (z:W→degreeLT B e):Prop :=
  ∀ L ⊆ cands d x U As r,(∀ φ∈L,(nrm d φ,miss x U As φ)∈low) →
    (∀ φ∈L,∀ φ'∈L,φ≠φ' → ∃ lam Pl,SampledLists.IsPl d lam Pl∧φ∈Pl∧φ'∈Pl∧nrm d φ≤lam ∧
      nrm d φ'≤lam∧Meets d Pl z) →
    ∃ φs:Option (Vec B W),(∀ φ∈φs,φ∈L) ∧
      ∑ φ∈L with φ∉φs,ws (Fintype.card B) n 1 (nrm d φ,miss x U As φ)≤2 * ε'
noncomputable def zz (hξ:IsGenerator B ξ) (ψ:W→K) (γ₀:K) (i:W):degreeLT B (finrank B K) :=
  ⟨rep B ξ (γ₀ * ψ i),mem_degreeLT.2 (rep_spec hξ _).1⟩
theorem after_g1 (hξ:IsGenerator B ξ) (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As)
    (he:max r 1 < finrank B K) (hc':2≤c') (hν:ν₀≤As - d - e')
    (hP₁ : ∀ φ∈P₁,∀ φ'∈P₁,cross φ φ'≠0→P₁≤SampledLists.satX (Submodule.span B[X] {φ,φ'}))
    {γ₀:K} (h0:γ₀≠0) (hU:UpsOK d x U n As r low ε' (zz hξ ψ γ₀)) (b0 : ¬ BPass d x U ξ ψ v P₀ ρ₁ γ₀)
    (b1 : ¬ BPass d x U ξ ψ v (Submodule.span B[X] {φ₀}) ν₀ γ₀) (b2 : ¬ BH d x U ξ ψ v r low P₁ γ₀)
    (b3:mass d x U ψ v As r ρ₁ ν₀ ρ₂ low P₀ P₁ φ₀ hξ γ₀≤ε') (g₁:degreeLT B d) :
    ∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
    ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' c'→finrank B R'≤e' → ∀ (ψ':W→R') (v':R'),
      Pr (fun γ₂:(AEval B K ξ × R') × ((∅ : Finset W)→B) →ₗ[B] Fin 1→B =>
        ¬ ∀ (g₂:Fin 1→degreeLT B d) (S:Finset ι),Tr x S→(Finset.card S)=As →
          (∀ p∈S,Agrees1 x U ξ ψ v γ₀ g₁ p ∧
            Agrees d x U ∅ (fun i => (AEval.of B K _ (ψ i),ψ' i)) (AEval.of B K _ v,v') γ₂ g₂ p) →
          ∃ φ∈φs,(nrm d φ≤r₀∧nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r)∧defect ψ' v' φ=0 ∧
            NS d x U ∅ (fun i => (AEval.of B K ξ (ψ i),ψ' i)) (AEval.of B K _ v,v') S ≠ ⊥ ∧
            ∀ χ∈NS d x U ∅ (fun i => (AEval.of B K ξ (ψ i),ψ' i)) (AEval.of B K _ v,v') S,
              ∃ f:B[X],χ=f • φ)≤epsStaggeredB (Fintype.card B) n r ε' low r₀ c':=by
  have he2:2≤finrank B K:=by omega
  have hd:d≤As:=by omega
  have hg:=gap_field hξ
  have hg2:=hg.mono he2
  let Al:Vec B W→Prop:=fun φ => ∃ S,Wh d x U ∅ ψ₀ v₀ As φ S ∧ ∀ p∈S,Agrees1 x U ξ ψ v γ₀ g₁ p
  have lam : ∀ φ,Al φ→φ∈Lam1 B ξ ψ v γ₀ g₁:=fun φ ⟨S,a,b⟩ => alive_Lam hξ he2 g₁.2 hd a b
  have two : ∀ φ φ',Al φ→Al φ'→SampledLists.satX (Submodule.span B[X] {φ,φ'})≤Lam1 B ξ ψ v γ₀ g₁ :=
    fun φ φ' a b => Lam_sat (SampledLists.pair_le (lam φ a) (lam φ' b))
  have cr : ∀ φ∈cands d x U As r,∀ φ'∈cands d x U As r,φ≠φ'→cross φ φ'≠0:=fun φ a φ' b ne e =>
    ne (PinProtocolCounts.red_eq (isFrac_iff.1 (mem_cands.1 a).1) (isFrac_iff.1 (mem_cands.1 b).1) e)
  have ty : ∀ φ∈cands d x U As r,(nrm d φ,miss x U As φ)∈types r:=fun φ h => by
    have:=(mem_cands.1 h).2
    simp only [types,mem_filter,mem_product,mem_range]; omega
  have sub : ∀ φ S,Tr x S→(Finset.card S)=As → ∃ T ⊆ {p∈S | ¬ Fits x U φ p},(Finset.card T)=miss x U As φ :=
    fun φ S a b => exists_subset_card_eq (b ▸ miss_le a φ)
  obtain ⟨φs,a1,a2⟩:=hU {φ∈cands d x U As r | (nrm d φ,miss x U As φ)∈low∧Al φ} (filter_subset _ _)
    (fun φ h => (mem_filter.1 h).2.1) fun φ h φ' h' ne => by
      obtain ⟨c,-,al⟩:=mem_filter.1 h
      obtain ⟨c',-,al'⟩:=mem_filter.1 h'
      obtain ⟨lm,Pl,p1,p2,p3,p4⟩:=SampledLists.pl_ex (κ:=d) (mem_cands.1 c).1.1.ne_zero (cr φ c φ' c' ne)
      have le:Pl≤Lam1 B ξ ψ v γ₀ g₁:=fun a ha => two φ φ' al al' (p4 a ha)
      refine ⟨lm,Pl,p1,p2,p3,norm_le_deg hξ he2 hd h0 (mem_cands.1 c).1 al.choose_spec.1 p1 p2 le,
        norm_le_deg hξ he2 hd h0 (mem_cands.1 c').1 al'.choose_spec.1 p1 p3 le,_,mem_degreeLT.2
          (PolyMultLevels.deg_add_lt ?_ (PolyMultLevels.deg_lt_mono (rep_spec hξ _).1 (by omega))),le⟩
      rw [mul_comm]; exact PolyMultLevels.deg_mul_lt (min_deg hξ).le (mem_degreeLT.1 g₁.2) le_rfl
  have a3 : #{φ∈cands d x U As r | (nrm d φ,miss x U As φ)∉low∧φ∈P₁∧Al φ}≤1 :=
    card_le_one.2 fun φ h φ' h' => by_contra fun ne => by
      obtain ⟨c,l,m,S,w,ag⟩:=mem_filter.1 h
      obtain ⟨c',-,m',al'⟩:=mem_filter.1 h'
      obtain ⟨T,t1,t2⟩:=sub φ S w.1 w.2.1
      exact b2 ⟨_,mem_range.2 (by have:=(mem_cands.1 c).2; omega),T,mem_powersetCard.2 ⟨subset_univ _,t2⟩,
        ⟨nrm d φ,mem_sdiff.2 ⟨ty φ c,l⟩,t2 ▸ Pr_JJ hξ he2 hd (mem_cands.1 c).1 w t1 m⟩,g₁,g₁.2,
        (hP₁ φ m φ' m' (cr φ c φ' c' ne)).trans (two φ φ' ⟨S,w,ag⟩ al'),fun p hp => ag p (filter_subset _ _ (t1 hp))⟩
  refine ⟨φs,fun φ h => mem_cands.1 (mem_filter.1 (a1 φ h)).1,fun R' _ _ _ _ _ hR hR' ψ' v' => ?_⟩
  have hR2:=hR.mono hc'
  have hM:=hg2.prod hR2
  set ψ₂:W→AEval B K ξ × R':=fun i => (AEval.of B K ξ (ψ i),ψ' i)
  set v₂:AEval B K ξ × R':=(AEval.of B K ξ v,v')
  have ch : ∀ ν∈costs d As r,0 < (As - ν - 2).choose d:=fun ν h =>
    Nat.choose_pos (by have:=(mem_filter.1 h).2; omega)
  have k1:=Pr_cnt (d:=d) (x:=x) (U:=U) (ξ:=ξ) (ψ:=ψ) (v:=v) ψ₂ v₂ (I1 d x U ξ ψ v r) (r + 1)
    (Nat.choose_pos (show d≤As - (r + 1) by omega)) γ₀
  have k2:=union_le {ν∈costs d As r | ν < ρ₁} _ (fun ν h => Pr_cnt (d:=d) (x:=x) (U:=U) (ξ:=ξ) (ψ:=ψ)
    (v:=v) ψ₂ v₂ (I2 d x U ξ ψ v ν) ν (ch ν (mem_filter.1 h).1) γ₀) fun _ h => h
  have k2':=union_le {ν∈costs d As r | ρ₁≤ν} _ (fun ν h => Pr_cnt (d:=d) (x:=x) (U:=U) (ξ:=ξ) (ψ:=ψ)
    (v:=v) ψ₂ v₂ (I2' d x U ξ ψ v P₀ ν) ν (ch ν (mem_filter.1 h).1) γ₀) fun _ h => h
  have k3:=union_le (Ico ν₀ ρ₂) _ (fun ν h => Pr_cnt (d:=d) (x:=x) (U:=U) (ξ:=ξ) (ψ:=ψ)
    (v:=v) ψ₂ v₂ (I3 d x U ξ ψ v As φ₀ ν) (As - d) one_pos γ₀) fun _ h => h
  have k3':=Pr_cnt (d:=d) (x:=x) (U:=U) (ξ:=ξ) (ψ:=ψ) (v:=v) ψ₂ v₂ (I3' d x U ξ ψ v As r ρ₂) (As - d)
    one_pos γ₀
  have k4:=union_le (HH d x U ξ ψ v As r low P₁) (fun φ γ => ∃ T∈I4 d x U ψ v As hξ φ γ₀,EvItem d x U ψ₂ v₂ φ T γ)
    (fun φ h => (union_le' _ _ (by positivity) le_rfl (fun T hT => Pr_EvItem (ν:=nrm d φ + miss x U As φ) hM
      (mem_cands.1 (mem_filter.1 h).1).1 T (by have:=(mem_powersetCard.1 (mem_filter.1 hT).1).2; omega))
      fun _ h => h).trans_eq (mul_comm _ _)) fun _ h => h
  have k5:=(union_le _ _ (fun φ h => Pr_EGap (x:=x) (U:=U) (ψ:=ψ₂) (v:=v₂) hM hn
    (mem_cands.1 (mem_filter.1 (mem_filter.1 h).1).1).1 (miss x U As φ)) fun _ h => h).trans a2
  have k6:=union_le' {φ∈cands d x U As r | (nrm d φ,miss x U As φ)∉low∧φ∈P₁∧Al φ} _ (N:=1)
    (mx_nonneg _ _) (by exact_mod_cast a3) (fun φ h => (Pr_EGap (x:=x) (U:=U) (ψ:=ψ₂) (v:=v₂) hM hn
      (mem_cands.1 (mem_filter.1 h).1).1 (miss x U As φ)).trans (le_mx (ws (Fintype.card B) n 1)
        (mem_sdiff.2 ⟨ty φ (mem_filter.1 h).1,(mem_filter.1 h).2.1⟩))) fun _ h => h
  have k7:Pr (fun γ => ∃ φ∈φs,¬ (nrm d φ≤r₀∧defect ψ' v' φ=0)∧EvItem d x U ψ₂ v₂ φ ∅ γ) ≤
      1 / QQ ^ min (r₀ + 1) c':=by
    by_cases h : ∃ φ∈φs,¬ (nrm d φ≤r₀∧defect ψ' v' φ=0)
    swap
    · rw [Pr_false fun γ ⟨φ,b1,b2,_⟩ => h ⟨φ,b1,b2⟩]; positivity
    obtain ⟨φ,rfl,b2⟩:=h
    refine (Pr_mono ?_).trans (Pr_EvItem (d:=d) (x:=x) (U:=U) (ψ:=ψ₂) (v:=v₂) hM
      (mem_cands.1 (mem_filter.1 (a1 φ rfl)).1).1 ∅ ?_)
    · rintro γ ⟨φ',⟨⟩,-,b⟩; exact b
    by_cases e:defect ψ' v' φ=0
    · have : ¬ nrm d φ≤r₀:=fun h => b2 ⟨h,e⟩
      omega
    · have h5:=ord_map_le (LinearMap.snd B[X] (AEval B K ξ) R') (defect ψ₂ v₂ φ)
      have:=(hR.le_ord e).trans (by rw [defect_pair] at h5 ⊢; exact h5 :
        ord B (defect ψ' v' φ)≤ord B (defect ψ₂ v₂ φ))
      omega
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g₂ S s1 s2 s3 => ?_).trans ((Pr_or (Pr_or (Pr_or
    ((Pr_or k1 (Pr_or k2 (Pr_or k2' (Pr_or k3 (Pr_or k3' k4))))).trans b3) k5) k6) k7).trans
    (le_of_eq (by rw [epsStaggeredB]; ring)))
  simp only [not_or] at hγ
  obtain ⟨⟨⟨⟨n1,n2,n2',n3,n3',n4⟩,n5⟩,n6⟩,n7⟩:=hγ
  subst s2
  have kl:=(agrees_iff hM s1 hd γ).1 ⟨g₂,fun p hp => (s3 p hp).2⟩
  have ps : ∀ T ⊆ S,Pass d x U ξ ψ v T γ₀:=fun T h => ⟨g₁,g₁.2,fun p hp => (s3 p (h hp)).1⟩
  have all : ∀ T ⊆ S,d≤(Finset.card T) → ∀ ν≤cost d x U ∅ ψ₀ v₀ T,Pass d x U ξ ψ v T γ₀∧ν≤cost d x U ∅ ψ₂ v₂ T ∧
      ∀ a∈IS d x U ∅ ψ₂ v₂ T,γ a=0:=fun T h hT ν c => ⟨ps T h,
    c.trans (cost_pair hg2 hR2 (PinProtocolCounts.Tr.mono s1 h) hT).1,fun a ha => kl a (IS_mono hM s1 h hT ha)⟩
  have j9 : ∀ Pl≤Lam1 B ξ ψ v γ₀ g₁,(∃ a∈Pl,a.1≠0) → ∀ T ⊆ S,d≤(Finset.card T) → ∀ ν≤cost d x U ∅ ψ₀ v₀ T,
      BPass d x U ξ ψ v Pl ν γ₀:=fun Pl le ne T h hT ν c => ⟨ne,T,by
      have:=cost_add (U:=U) (O := ∅) (ψ:=ψ₀) (v:=v₀) hg2 (PinProtocolCounts.Tr.mono s1 h) hT; omega,
    (Pr_mono fun _ ⟨g,a,_,b⟩ => ⟨g,a,b⟩).trans (Pr_pass1 hξ he2 (PinProtocolCounts.Tr.mono s1 h) hT c),
    g₁,g₁.2,le,fun p hp => (s3 p (h hp)).1⟩
  rcases kinds0 (U:=U) (ψ:=ψ₀) (v:=v₀) hg2 hA s1 rfl with h | ⟨h,h'⟩ | ⟨h,φ,c,w⟩
  · refine (n1 ⟨_,fun T hT => ?_,cost_count hg2 s1 h (by omega),fun T hT => ?_⟩).elim <;>
      obtain ⟨a,b,c⟩:=mem_filter.1 hT <;> obtain ⟨a,a'⟩:=mem_powersetCard.1 a
    · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,a'⟩,PinProtocolCounts.Tr.mono s1 a,c⟩
    · exact all T a b _ c
  · have hc:=(mem_filter.1 h).2
    have cn:=split_count hg2 s1 rfl h' le_rfl hc
    rw [← Nat.choose_symm (by omega),show (Finset.card S) - cost d x U ∅ ψ₀ v₀ S - 2 -
      ((Finset.card S) - d - (cost d x U ∅ ψ₀ v₀ S + 2))=d by omega] at cn
    by_cases l:cost d x U ∅ ψ₀ v₀ S < ρ₁
    · refine (n2 ⟨_,mem_filter.2 ⟨h,l⟩,_,fun T hT => ?_,cn,fun T hT => ?_⟩).elim <;>
        obtain ⟨a,b,c⟩:=mem_filter.1 hT <;> obtain ⟨a,a'⟩:=mem_powersetCard.1 a
      · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,a'⟩,PinProtocolCounts.Tr.mono s1 a,c⟩
      · exact all T a b _ c.1.ge
    · refine (n2' ⟨_,mem_filter.2 ⟨h,not_lt.1 l⟩,_,fun T hT => ?_,cn,fun T hT => ?_⟩).elim <;>
        obtain ⟨a,b,c⟩:=mem_filter.1 hT <;> obtain ⟨a,a'⟩:=mem_powersetCard.1 a
      · refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,a'⟩,PinProtocolCounts.Tr.mono s1 a,c.1,c.2,fun e => b0 ?_⟩
        obtain ⟨y,y1,y2⟩:=(Submodule.ne_bot_iff _).1 c.2.ne_bot
        exact e ▸ j9 _ (Lam_sat (Submodule.span_le.2 fun _ => NS_Lam hξ he2 (PinProtocolCounts.Tr.mono s1 a) b g₁.2
          fun p hp => (s3 p (a hp)).1)) ⟨y,SampledLists.le_satX (Submodule.subset_span y1),fun e =>
            y2 (Lev_det (PinProtocolCounts.Tr.mono s1 a) (by omega) (NS_le y1) e)⟩ T a b _ (by omega)
      · exact all T a b _ c.1.ge
  have fr:=(mem_cands.1 c).1
  have al:Al φ:=⟨S,w,fun p hp => (s3 p hp).1⟩
  by_cases hN:NS d x U ∅ ψ₂ v₂ S = ⊥
  · have c1:=cost_add (U:=U) (O := ∅) (ψ:=ψ₂) (v:=v₂) hM s1 hd
    have c2:cost d x U ∅ ψ₂ v₂ S≤cost d x U ∅ ψ₀ v₀ S + finrank B R':=(cost_pair hg2 hR2 s1 hd).2
    rw [hN,finrank_bot] at c1
    have one : ∀ T∈({S}:Finset _),Pass d x U ξ ψ v T γ₀∧(Finset.card S) - d≤cost d x U ∅ ψ₂ v₂ T ∧
        ∀ a∈IS d x U ∅ ψ₂ v₂ T,γ a=0:=fun T hT => by
      obtain rfl:=mem_singleton.1 hT
      exact ⟨ps T Subset.rfl,by omega,kl⟩
    by_cases l:ρ₂≤cost d x U ∅ ψ₀ v₀ S
    · exact (n3' ⟨{S},singleton_subset_iff.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,rfl⟩,s1,l,
        l.trans h⟩),le_rfl,one⟩).elim
    by_cases e:φ=φ₀
    · exact (b1 (e ▸ j9 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (lam φ al))
        ⟨φ,Submodule.mem_span_singleton_self _,fr.1.ne_zero⟩ S Subset.rfl hd _ (by omega))).elim
    · exact (n3 ⟨_,mem_Ico.2 ⟨by omega,not_le.1 l⟩,{S},singleton_subset_iff.2 (mem_filter.2
        ⟨mem_univ _,rfl,φ,e,fr,w⟩),le_rfl,one⟩).elim
  have w2:Wh d x U ∅ ψ₂ v₂ (Finset.card S) φ S:=⟨s1,rfl,hN,fun χ hχ => w.2.2.2 χ ((NS_pair.le hχ).1)⟩
  obtain ⟨T,t1,t2⟩:=sub φ S s1 rfl
  have t3:=mem_powersetCard.2 ⟨subset_univ T,t2⟩
  have ev:=w2.evWhole hM fr hd t1 kl
  by_cases l:(nrm d φ,miss x U (Finset.card S) φ)∈low
  · have m:φ∈φs:=by_contra fun m => n5 ⟨φ,mem_filter.2 ⟨mem_filter.2 ⟨c,l,al⟩,m⟩,T,t3,ev⟩
    obtain ⟨f4,f5⟩:=not_not.1 fun h => n7 ⟨φ,m,h,w2.evWhole hM fr hd (empty_subset _) kl⟩
    exact ⟨φ,m,⟨f4,(le_of_add_le_left (whole_cost hg2 s1 hd fr w.2.2.1 w.2.2.2).1).trans h⟩,f5,w2.2.2⟩
  by_cases m:φ∈P₁
  · exact (n6 ⟨φ,mem_filter.2 ⟨c,l,m,al⟩,T,t3,ev⟩).elim
  · exact (n4 ⟨φ,mem_filter.2 ⟨c,l,Lam1_kill hξ h0 (lam φ al),m⟩,T,mem_filter.2 ⟨t3,w.evWhole hg2 fr hd t1
      ((kills1_iff hξ he2 s1 hd).1 (ps S Subset.rfl))⟩,ev⟩).elim
lemma zz_bij (hξ:IsGenerator B ξ) {γ₀:K} (h0:γ₀≠0):Function.Bijective fun ψ:W→K => zz hξ ψ γ₀ :=
  ⟨fun a b e => funext fun i => mul_left_cancel₀ h0 (by
      rw [← (rep_spec hξ (γ₀ * a i)).2,← (rep_spec hξ (γ₀ * b i)).2]
      exact congrArg (fun y:degreeLT B _ => aeval ξ y.1) (congrFun e i)),
    fun z => ⟨fun i => γ₀⁻¹ * aeval ξ (z i).1,funext fun i => Subtype.ext (by
      simp only [zz,mul_inv_cancel_left₀ h0]
      exact PolyMultLevels.rep_unique hξ (mem_degreeLT.1 (z i).2))⟩⟩
variable {𝒜:Finset K}
lemma bad_ups (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) (E:(W→degreeLT B (finrank B K))→Prop) (h2:0 < ε'') :
    Pr (fun o:𝒜 × (W→K) => ε''≤Pr fun γ₀ => γ₀≠0∧E (zz (h𝒜 _ o.1.2) o.2 γ₀))≤Pr E / ε'':=by
  refine (markov (fun _ => PolyMultLevels.Pr_nonneg _) h2).trans (div_le_div_of_nonneg_right ?_ h2.le)
  refine (PolyMultLevels.Pr_prod fun y:(𝒜 × (W→K)) × K => y.2≠0∧E (zz (h𝒜 _ y.1.1.2) y.1.2 y.2)).symm.trans_le ?_
  rw [← PolyMultLevels.Pr_equiv (Equiv.prodComm _ _)]
  refine PolyMultLevels.Pr_prod_le' (PolyMultLevels.Pr_nonneg _) fun γ₀ => PolyMultLevels.Pr_prod_le' (PolyMultLevels.Pr_nonneg _) fun a => ?_
  by_cases h0:γ₀=0
  · exact (Pr_false fun _ h => h.1 h0).trans_le (PolyMultLevels.Pr_nonneg _)
  · exact (Pr_mono fun _ h => h.2).trans_eq (PolyMultLevels.Pr_equiv (Equiv.ofBijective _ (zz_bij (h𝒜 _ a.2) h0)) E)
lemma bad_low (hn:Fintype.card ι≤n) (he:max r 1 < finrank B K) (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) {es:ℝ}
    (hes:0 < es):Pr (fun o:𝒜 × (W→K) => es ≤ ∑ ν∈costs d As r with ν < ρ₁,
      1 / (QQ ^ (2 * ν) * (As - ν - 2).choose d) * #(spSet d x U (fun i => AEval.of B K o.1.1 (o.2 i)) (ν + 2) ν)) ≤
      term1 (Fintype.card B) n d As r (finrank B K) ρ₁ es:=by
  refine (markov (fun o => sum_nonneg fun _ _ => by positivity) hes).trans ?_
  simp only [Ex_sum,Ex_mul,sum_div,term1,mul_sum]
  refine sum_le_sum fun ν hν => ?_
  have sp:=sp_one (d:=d) (x:=x) (U:=U) (j:=ν + 2) (fun o:𝒜 × (W→K) => (gap_field (h𝒜 _ o.1.2)).mono
    (show 2≤finrank B K by omega)) (col_long (ψ:=fun y:W→K => y) (by positivity) le_rfl delta_unif
      fun f hf hd => (Pr_false fun ξ e => by
        have:=gen_root (h𝒜 _ ξ.2) hf e
        have:=mem_range.1 (mem_filter.1 (mem_filter.1 hν).1).1
        omega).le) ν
  have:Ex (fun o:𝒜 × (W→K) => (#(spSet d x U (fun i => AEval.of B K o.1.1 (o.2 i)) (ν + 2) ν):ℝ)) ≤
      n.choose (d + (ν + 2)) * sp1 (Fintype.card B) ν (0 + 1 / Fintype.card K):=by
    refine le_trans (le_of_eq ?_) ((Ex_card {T∈powersetCard (d + (ν + 2)) univ | Tr x T} _).trans_le
      ((sum_le_card_nsmul _ _ _ fun T hT => sp.2 T (mem_filter.1 hT).2
        (mem_powersetCard.1 (mem_filter.1 hT).1).2).trans ?_))
    · rfl
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_pow hn _ _) sp.1
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hes.le).trans (le_of_eq ?_)
  have hQ:=Q_gt (B:=B)
  rw [sp1,bb,Nat.sub_sub,Module.card_eq_pow_finrank (K:=B) (V:=K),Nat.cast_pow]
  generalize ((As - (ν + 2)).choose d:ℝ)=c
  generalize QQ - 1=y
  field_simp
  ring
theorem staggered_test {cls:Finset Cls} (hn:Fintype.card ι≤n) (hr:r≤n) (hA:d + 1 + r≤As)
    (he:max r 1 < finrank B K) (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) (hc':2≤c') (h2:ρ₂≤r + 1)
    (hν:ν₀≤As - d - e') (hs:Sorted d As r low cls) (e1:0 < ε') (e2:0 < ε'') :
    NamesStaggered d x U 𝒜 As r r₀ c' e' (epsStaggered (Fintype.card B) n d As r (finrank B K) ε' ε'' low cls (Finset.card 𝒜) ρ₁ ν₀ ρ₂)
      (epsStaggeredA (Fintype.card B) n d As r (finrank B K) ε' ε'' low ρ₁ ν₀ ρ₂)
      (epsStaggeredB (Fintype.card B) n r ε' low r₀ c'):=by
  have es:=mul_pos e1 e2
  refine (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_).trans (Pr_or (Pr_or (Pr_or (Pr_or
    (bad_low (x:=x) (U:=U) hn he h𝒜 es) (planes (x:=x) (U:=U) hn he h𝒜 ρ₁ es))
    (highs (x:=x) (U:=U) hn hA he h𝒜 low es)) (fulls (x:=x) (U:=U) hn hA he h𝒜 ν₀ h2 es))
    ((bad_ups h𝒜 (fun z => ¬ UpsOK d x U n As r low ε' z) e2).trans
      (div_le_div_of_nonneg_right (ups hn hs _ e1) e2.le)))
  rw [not_or,not_or,not_or,not_or,not_not,not_not,not_not,not_le,not_le] at ho
  obtain ⟨⟨⟨⟨o1,o2⟩,o3⟩,o4⟩,o5⟩:=ho
  obtain ⟨P₀,p0⟩:=o2 v
  obtain ⟨P₁,p1,p2⟩:=o3 v
  obtain ⟨φ₀,p3⟩:=o4 v
  have hξ:=h𝒜 _ o.1.2
  have k0:Pr (fun γ₀:K => γ₀=0)≤1 / QQ ^ finrank B K:=(PolyMultLevels.Pr_le_of_card (n:=1) (card_le_one.2
    fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)).trans_eq
      (by rw [Module.card_eq_pow_finrank (K:=B) (V:=K)]; simp)
  have k5:=(markov (fun γ₀ => by unfold mass cnt; positivity) e1).trans (div_le_div_of_nonneg_right
    (Ex_mass hξ hn (by omega) (by omega) o1.le p0 p3 p2) e1.le)
  refine (Pr_mono fun γ₀ => not_imp_comm.1 fun h => ?_).trans ((Pr_or (Pr_or (Pr_or (Pr_or (Pr_or k0
    (Pr_BPass (d:=d) (x:=x) (U:=U) (ψ:=o.2) (v:=v) hξ hn P₀ ρ₁))
    (Pr_BPass (d:=d) (x:=x) (U:=U) (ψ:=o.2) (v:=v) hξ hn (Submodule.span B[X] {φ₀}) ν₀))
    (Pr_BH (d:=d) (x:=x) (U:=U) (ξ:=o.1.1) (ψ:=o.2) (v:=v) (low:=low) (P₁:=P₁) hn hr)) o5.le)
    k5).trans (le_of_eq ?_))
  · simp only [not_or] at h
    obtain ⟨⟨⟨⟨⟨n0,n1⟩,n2⟩,n3⟩,n4⟩,n5⟩:=h
    exact after_g1 hξ hn hA he hc' hν p1 n0 (by_contra fun c => n4 ⟨n0,c⟩) n1 n2 n3 (not_le.1 n5).le
  · rw [epsStaggeredA]
    generalize (if ρ₂≤r then (n.choose As:ℝ) / QQ ^ (ρ₂ + (As - d)) else 0)=y
    generalize bb n d As (r + 1) / QQ ^ (2 * (r + 1))=y'
    generalize 1 / QQ ^ finrank B K=y''
    field_simp
    ring
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr IsGenerator Pr_mono Proto LastRound)
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n:ℕ} {x:ι→B} {U:ι→W→B} {ξ v:K} {ψ:W→K} {Pl:Submodule B[X] (Vec B W)}
lemma JS_step (hξ:IsGenerator B ξ) (T:Finset ι) (p:ι) :
    finrank B (JS hξ d x U ψ v Pl T)≤finrank B (JS hξ d x U ψ v Pl (insert p T)) + 1:=by
  have:Module.Finite B K := .of_finite
  by_cases h:JS hξ d x U ψ v Pl T≤JS hξ d x U ψ v Pl (insert p T)
  · exact (Submodule.finrank_mono h).trans (Nat.le_succ _)
  obtain ⟨a,⟨g,a1,a2,a3⟩,na⟩:=SetLike.not_le_iff_exists.1 h
  have ne : ¬ Agrees1 x U ξ ψ v a g p:=fun e => na ⟨g,a1,a2,forall_mem_insert _ _ _ |>.2 ⟨e,a3⟩⟩
  have le:JS hξ d x U ψ v Pl T≤JS hξ d x U ψ v Pl (insert p T) ⊔ B ∙ a:=fun b ⟨g',b1,b2,b3⟩ => by
    let δ:=fun (a:K) (g:B[X]) => g.eval (x p) -
      (repL hξ (a * ((∑ i,U p i • ψ i - v) / (algebraMap B K (x p) - ξ)))).coeff (finrank B K - 1)
    have d0:δ a g≠0:=sub_ne_zero.2 ne
    obtain ⟨t,ht⟩ : ∃ t:B,δ b g'=t * δ a g:=⟨_,(div_mul_cancel₀ _ d0).symm⟩
    refine Submodule.mem_sup.2 ⟨b - t • a,⟨g' - t • g,sub_mem b1 (Submodule.smul_mem _ _ a1),fun φ h =>
      mem_Lam.2 ?_,forall_mem_insert _ _ _ |>.2 ⟨?_,fun q hq => ?_⟩⟩,t • a,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a),sub_add_cancel _ _⟩
    · have h1:=mem_Lam.1 (a2 h)
      have h2:=mem_Lam.1 (b2 h)
      simp only [rep_eq hξ,sub_mul,smul_mul_assoc,map_sub,map_smul,mul_sub,sum_sub_distrib,mul_smul_comm,
        ← smul_sum] at h1 h2 ⊢
      rw [h1,h2]
      simp only [smul_eq_C_mul]; ring
    · simp only [Agrees1,δ,rep_eq hξ,sub_mul,smul_mul_assoc,map_sub,map_smul,eval_sub,eval_smul,coeff_sub,
        Polynomial.coeff_smul,smul_eq_mul] at ht ⊢
      linear_combination ht
    · have h1:=a3 q hq
      have h2:=b3 q hq
      simp only [Agrees1,rep_eq hξ,sub_mul,smul_mul_assoc,map_sub,map_smul,eval_sub,eval_smul,coeff_sub,
        Polynomial.coeff_smul] at h1 h2 ⊢
      rw [h1,h2]
  exact (Submodule.finrank_mono le).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left ((finrank_span_le_card _).trans (by simp)) _))
lemma choose_up {n a:ℕ} : ∀ b,a≤b→2 * b≤n→n.choose a≤n.choose b:=fun b h => by
  induction h with
  | refl => exact fun _ => le_rfl
  | step _ ih => exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
lemma greedy_sub' {T:Finset ι} (J:Finset ι→Submodule B K) (anti : ∀ S T,S ⊆ T→J T≤J S)
    (h : ∀ T',(∀ p∈T,J T'≤J (insert p T'))→J T'≤J T) :
    ∀ ν,finrank B (J T) + ν≤finrank B (J ∅) → ∃ T' ⊆ T,(Finset.card T')≤ν∧finrank B (J T') + ν≤finrank B (J ∅)
  | 0,_ => ⟨∅,empty_subset _,le_rfl,le_rfl⟩
  | ν + 1,hν => by
    obtain ⟨T',a,b,c⟩:=greedy_sub' J anti h ν (by omega)
    by_cases e : ∀ p∈T,J T'≤J (insert p T')
    · exact ⟨T',a,by omega,by have:=Submodule.finrank_mono (h T' e); omega⟩
    · push Not at e
      obtain ⟨p,hp,e⟩:=e
      have:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (anti _ _ (subset_insert p T')) e)
      exact ⟨insert p T',insert_subset hp a,(card_insert_le _ _).trans (by omega),by omega⟩
theorem unionStaggered' (hξ:IsGenerator B ξ) (hn:Fintype.card ι≤n) (h0 : ∃ a∈Pl,a.1≠0) {ν:ℕ} (hν:2 * ν≤n) :
    Pr (fun γ₀ => ∃ T,finrank B (JS hξ d x U ψ v Pl T) + ν≤finrank B K∧γ₀∈JS hξ d x U ψ v Pl T) ≤
      ws (Fintype.card B) n 1 (0,ν):=by
  have anti : ∀ S T,S ⊆ T→JS hξ d x U ψ v Pl T≤JS hξ d x U ψ v Pl S :=
    fun S T h _ ⟨g,a,b,c⟩ => ⟨g,a,b,fun p hp => c p (h hp)⟩
  have low : ∀ T,finrank B (JS hξ d x U ψ v Pl ∅)≤finrank B (JS hξ d x U ψ v Pl T) + (Finset.card T):=fun T => by
    induction T using Finset.induction_on with
    | empty => rfl
    | insert p T hp ih => have:=JS_step (d:=d) (x:=x) (U:=U) (ψ:=ψ) (v:=v) (Pl:=Pl) hξ T p
                          rw [card_insert_of_notMem hp]; omega
  have top:=(JS hξ d x U ψ v Pl ∅).finrank_le
  refine (union_le' {T∈powersetCard (finrank B (JS hξ d x U ψ v Pl ∅) + ν - finrank B K) univ |
    finrank B (JS hξ d x U ψ v Pl T) + ν≤finrank B K} (fun T γ => γ∈JS hξ d x U ψ v Pl T) (N:=n.choose ν)
    (by positivity) ?_ (fun T h => (Pr_sub_iff _ ν).2 (mem_filter.1 h).2) ?_).trans
    (le_of_eq (by simp [ws,div_eq_mul_inv]))
  · exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le ((Nat.choose_le_choose _ hn).trans
      (choose_up _ (by omega) hν)))
  · rintro γ₀ ⟨T,t2,t3⟩
    have:=Submodule.finrank_mono (anti ∅ T (empty_subset _))
    obtain ⟨T',a,b,c⟩:=greedy_sub' (T:=T) _ anti (fun T' h γ ⟨g,a,b,c⟩ => ⟨g,a,b,fun p hp => by
      obtain ⟨g',-,b',c'⟩:=h p hp ⟨g,a,b,c⟩
      exact g1_unique h0 b' b ▸ c' p (mem_insert_self _ _)⟩)
      (finrank B (JS hξ d x U ψ v Pl ∅) + ν - finrank B K) (by omega)
    have:=low T'
    exact ⟨T',mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,by omega⟩,by omega⟩,anti _ _ a t3⟩
variable {As r r₀ c' e':ℕ} {𝒜:Finset K}
lemma NamesStaggered.mono {a b c a' b' c'':ℝ} (h:NamesStaggered d x U 𝒜 As r r₀ c' e' a b c) (ha:a≤a') (hb:b≤b')
    (hc:c≤c''):NamesStaggered d x U 𝒜 As r r₀ c' e' a' b' c'' :=
  ((Pr_mono fun o => mt fun h v => ((Pr_mono fun γ => mt fun h g => (h g).imp fun φs h =>
    ⟨h.1,fun R' _ _ _ _ _ g e ψ' v' => (h.2 R' g e ψ' v').trans hc⟩).trans (h v)).trans hb).trans h).trans ha
lemma Pr_univ {Ψ:Type} [Fintype Ψ] (𝒜:Finset K) (E:{ξ // ξ∈(univ:Finset K)} × Ψ→Prop) :
    Pr E≤Pr (fun o:𝒜 × Ψ => E (⟨o.1.1,mem_univ _⟩,o.2)) + (Finset.card 𝒜ᶜ) / Fintype.card K :=
  (PolyMultLevels.Pr_equiv ((Equiv.subtypeUnivEquiv mem_univ).symm.prodCongr (Equiv.refl Ψ)) E).ge.trans (Pr_restrict 𝒜 _)
lemma NamesStaggered.field {a b c:ℝ} (h:NamesStaggered d x U ({ξ | IsGenerator B ξ}:Finset K) As r r₀ c' e' a b c) :
    NamesStaggered d x U (univ:Finset K) As r r₀ c' e'
      (a + 2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K) b c:=by
  refine (Pr_univ {ξ:K | IsGenerator B ξ} _).trans (add_le_add h ?_)
  rw [compl_filter,Module.card_eq_pow_finrank (K:=B) (V:=K),Nat.cast_pow]
  gcongr
  exact_mod_cast nongen_card
theorem honest_name {R R':Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
    [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'] (hR:Gap B R 2)
    (hR':Gap B R' 2) {ψ:W→R} {ψ':W→R'} {f:W→B[X]} (hf : ∀ i,(f i).degree < (d + 1:ℕ))
    {S:Finset ι} (hS:Tr x S) (hd:d < (Finset.card S)) {s m:ℕ} {φs:Option (Vec B W)} (hφ : ∀ φ∈φs,IsFrac φ)
    (h:Pr (fun γ:(R × R') × ((∅ : Finset W)→B) →ₗ[B] Fin s→B => ¬ Found d x (fun p i => (f i).eval (x p))
      (Finset.card S) m r₀ ∅ ψ (∑ i,f i • ψ i) ψ' (∑ i,f i • ψ' i) φs γ) < 1):φs=some (1,f):=by
  obtain ⟨γ,hγ⟩ : ∃ γ:(R × R') × ((∅ : Finset W)→B) →ₗ[B] Fin s→B,Found d x (fun p i => (f i).eval (x p))
      (Finset.card S) m r₀ ∅ ψ (∑ i,f i • ψ i) ψ' (∑ i,f i • ψ' i) φs γ:=by
    by_contra c
    rw [PolyMultLevels.Pr_congr (F:=fun _ => True) fun γ => iff_true_intro (not_exists.1 c γ)] at h
    simp [Pr] at h
  have e:defect (fun i => (ψ i,ψ' i)) (∑ i,f i • ψ i,∑ i,f i • ψ' i) ((1,f):Vec B W)=0:=by
    rw [defect_apply,one_smul,sub_eq_zero]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  obtain ⟨g,hg⟩:=honest_all (hR.prod hR') x hf (O := ∅) (by simp) e γ
  obtain ⟨φ,a,-,-,-,b⟩:=hγ g S hS rfl fun p _ => hg p
  obtain ⟨t,ht⟩:=b (1,f) (mem_NS.2 ⟨⟨by simpa using hd,fun i => PolyMultLevels.deg_lt_mono (hf i) (by omega),
    fun p _ i => by simp⟩,e,by simp⟩)
  rw [Option.mem_def.1 a,frac_unique (φ:=(1,f)) ⟨monic_one,fun g h _ => isUnit_of_dvd_one h⟩ (hφ φ a)
    one_ne_zero ((one_smul _ _).trans ht)]
variable {Out St Or Wit Qs:Type} [Fintype Qs] {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)]
  [∀ o,Module B[X] (R' o)] [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)] {Dom:Finset B} {E:Ends W R'}
  {π:𝒜 × (W→K)→K→K→degreeLT B d→St→Proto Out} {ε₁ εγ₁ εγ₂ εq:ℝ≥0}
  {Rd:Vec B W→Option Wit} {pts:Qs→Set Dom}
theorem staggered_complete (h𝒜 : ∀ ξ∈𝒜,PolyMultLevels.IsGenerator B ξ) (he:2≤finrank B K)
    (hg' : ∀ o',Gap B (R' o') 2) {x:ι→B} {f:W→B[X]} (hf : ∀ i,(f i).degree < (d + 1:ℕ))
    (hx : ∀ q,∀ b∈pts q,∃ p,x p=b) (o:𝒜 × (W→K)) (γ₀:K) :
    ∃ g₁:degreeLT B d,∀ (st:St) (π:Proto Out),
      (π.Complete fun o' => E.ok o' ∧ ∑ i,f i • E.ψ o' i=E.v o') →
      ((openingStaggered d x (fun p i => (f i).eval (x p)) E π εγ₂ o.1.1 o.2 (∑ i,aeval o.1.1 (f i) * o.2 i) γ₀ g₁ st).bind
        (points As Rd εq pts)).Complete fun out => out.accept:=by
  have hξ:=h𝒜 _ o.1.2
  have hg:=(gap_field hξ).mono he
  obtain ⟨g₁,h1⟩:=honest (x:=x) hg (O := ∅) (ψ:=fun i => AEval.of B K _ (o.2 i)) hf (by simp) (gam1 hξ W γ₀)
  refine ⟨g₁ 0,fun st π hπ => (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2 (hπ.mono fun o' h γ => ?_))⟩
  obtain ⟨g,h2⟩:=honest_all (hg.prod (hg' o')) x hf (O := ∅) (by simp)
    (ψ:=fun i => (AEval.of B K _ (o.2 i),E.ψ o' i))
    (v:=(AEval.of B K _ (∑ i,aeval o.1.1 (f i) * o.2 i),E.v o')) (by
      rw [defect_apply,one_smul,sub_eq_zero,← h.2,← sum_field]
      ext <;> simp [Prod.fst_sum,Prod.snd_sum]) γ
  refine ⟨g,fun q => ⟨h.1,fun b hb => ?_⟩⟩
  obtain ⟨p,hp⟩:=hx q b hb
  refine ⟨p,mem_univ _,mem_filter.2 ⟨mem_univ _,?_,h2 p⟩,hp⟩
  have:=h1 p
  rw [sum_field,Agrees,Fin.forall_fin_one,word,quo_alg hg,Ring.inverse_eq_inv',← div_eq_mul_inv] at this
  exact this
theorem staggered_fixed {x:ι→B} {U:ι→W→B} {a b:ℝ} {Rel:St→Wit→Prop}
    (h1:NamesStaggered d x U 𝒜 As r r₀ c' e' a b εγ₂) (hgap : ∀ o',Gap B (R' o') c') (hdim : ∀ o',finrank B (R' o')≤e')
    (hπ : ∀ o v γ₀ g₁ st,SoundFF d r₀ E Rd (Rel st) (π o v γ₀ g₁ st)) (hq:LastRound pts (As - 1) εq) :
    Pr (fun o:𝒜 × (W→K) => ¬ ∀ v:K,Pr (fun γ₀:K => ¬ ∀ g₁:degreeLT B d,∃ w₀:Option Wit,∀ st,
      ((openingStaggered d x U E (π o v γ₀ g₁ st) εγ₂ o.1.1 o.2 v γ₀ g₁ st).bind (points As Rd εq pts)).RBR
        fun out => out.accept→ out.extracted=w₀ ∧ ∃ w∈w₀,Rel st w)≤b)≤a:=by
  refine (Pr_mono fun o => mt fun ho v => (Pr_mono fun γ₀ => mt fun hγ g₁ => ?_).trans (ho v)).trans h1
  obtain ⟨φs,hc,hφ⟩:=hγ g₁
  refine ⟨φs.bind Rd,fun st => (Proto.rbr_bind _ _).2 (Proto.RBR.mono (good:=fun p => p.st=st∧p.Named As φs Rd Rel)
    (fun p hp => (hp.2.last hq).mono fun out h2 h3 => ⟨(h2.2 h3).1,(h2.2 h3).1 ▸ hp.1 ▸ (h2.2 h3).2⟩) ?_)⟩
  rw [openingStaggered,Proto.rbr_bind]
  have key:(π o v γ₀ g₁ st).RBR fun o' => ∀ φ∈φs,nrm d φ≤r₀→E.ok o' →
      defect (E.ψ o') (E.v o') φ=0 → ∃ w∈Rd φ,Rel st w:=by
    by_cases h : ∃ φ∈φs,nrm d φ≤r₀ ∧ ¬ ∃ w∈Rd φ,Rel st w
    · obtain ⟨φ,h2,h3,h4⟩:=h
      refine (hπ o v γ₀ g₁ st φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl:φ=φ':=Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ,h2,h3,h4⟩) _
  refine key.mono fun o' ho' => ⟨_,hφ (R' o') (hgap o') (hdim o') (E.ψ o') (E.v o'),fun γ hγ g =>
    ⟨rfl,fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ,h4,h8,h9,h5,h6⟩:=not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ,h4,(hc φ h4).1,ho' φ h4 h8.1 hok h9,h5,h6⟩
set_option exponentiation.threshold 20000 in
set_option maxRecDepth 100000 in
theorem main_numbers {a:ℕ} (h:(2 ^ 32) ^ 242≤a + 2 * (2 ^ 32) ^ (242 / 2)) :
    bb 230685 (414 - 1) 729 (70 + 1) / ((2 ^ 32:ℕ):ℝ) ^ (2 * 70 + 2) + 2 * (1 / 2 ^ 130) +
      1.3 / ((2 ^ 32:ℕ):ℝ) ^ (2 * 4)≤1 / 2 ^ 128 ∧
    ((414:ℕ) + 2 * (70:ℕ)) / a * (7 * ((70:ℕ) + 1) / (1 / 2 ^ 130) * (Nat.choose 230685 414 / Nat.choose 729 414)) ^ 2 +
      2 * ((70:ℕ) + 1) * bb 230685 (414 - 1) 729 (70 + 2) / (1 / 2 ^ 130 * ((2 ^ 32:ℕ):ℝ) ^ 242)≤(1 / 2 ^ 128:ℝ):=by
  have k : ∀ a b c e t:ℕ,PolyMultLevels.ch a b≤2 ^ t * PolyMultLevels.ch c e→(a.choose b / c.choose e:ℝ)≤2 ^ t:=fun a b c e t h => by
    rw [PolyMultLevels.ch_eq,PolyMultLevels.ch_eq] at h
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by exact_mod_cast h)
  have k1:bb 230685 (414 - 1) 729 (70 + 1)≤2 ^ 4380:=k 230685 484 658 413 _ (by decide +kernel)
  have k2:bb 230685 (414 - 1) 729 (70 + 2)≤2 ^ 4400:=k 230685 485 657 413 _ (by decide +kernel)
  have k3:=k 230685 414 729 414 3655 (by decide +kernel)
  have k4:(2 ^ 7743:ℝ)≤a:=by
    have:2 ^ 7743 + 2 * (2 ^ 32) ^ (242 / 2)≤(2 ^ 32) ^ 242:=by decide +kernel
    exact_mod_cast Nat.le_of_add_le_add_right (this.trans h)
  generalize bb 230685 (414 - 1) 729 (70 + 1)=y at *
  generalize bb 230685 (414 - 1) 729 (70 + 2)=y' at *
  have z0:(0:ℝ)≤Nat.choose 230685 414 / Nat.choose 729 414:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  generalize (Nat.choose 230685 414 / Nat.choose 729 414:ℝ)=z at *
  constructor
  · calc _≤(2 ^ 4380 / ((2 ^ 32:ℕ):ℝ) ^ (2 * 70 + 2) + 2 * (1 / 2 ^ 130) +
        1.3 / ((2 ^ 32:ℕ):ℝ) ^ (2 * 4):ℝ):=by gcongr
      _≤_:=by norm_num
  · calc _≤(((414:ℕ) + 2 * (70:ℕ)) / 2 ^ 7743 * (7 * ((70:ℕ) + 1) / (1 / 2 ^ 130) * 2 ^ 3655) ^ 2 +
        2 * ((70:ℕ) + 1) * 2 ^ 4400 / (1 / 2 ^ 130 * ((2 ^ 32:ℕ):ℝ) ^ 242):ℝ):=by gcongr
      _≤_:=by norm_num
theorem main_ex (Dom:Finset B) (U:Dom→W→B) (hB:Fintype.card B=2 ^ 32) (hn:(Finset.card Dom)=230685)
    (hK:finrank B K=242) :
    Pr (fun o:gens B K × (W→K) => ¬ ∀ v:K,∃ φs,∀ (M:B[X]) [Finite (AdjoinRoot M)],
      (∀ p,Irreducible p→p∣M→4≤p.natDegree) → ∀ ψ' v',
      Pr (fun γ:K × AdjoinRoot M →ₗ[B] Fin 2→B => ¬ Finds 414 U o.1.1 o.2 v ψ' v' 729 70 4 φs γ) ≤
        1 / 2 ^ 128)≤1 / 2 ^ 128:=by
  have g:Fintype.card B ^ finrank B K ≤ #(gens B K) + 2 * Fintype.card B ^ (finrank B K / 2):=by
    convert gen_card (B:=B) (K:=K)
    ext; simp [gens,IsGenerator]
  have m:=main_thm (K:=K) U (k:=414) (r:=70) (As:=729) (c':=4) (ε:=1 / 2 ^ 130) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by positivity)
  rw [hB,hK] at g
  rw [hB,hK,hn] at m
  refine ((Pr_mono fun o => mt fun h v => (h v).imp fun _ h => ?_).trans m).trans (main_numbers g).2
  intro M _ a b c
  exact (h M a b c).trans (main_numbers g).1
end ProjQuotientTest
end
section
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)
section
variable {B K W:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
theorem main_theorem (Dom:Finset B) (U:Dom→W→B) {k r As c':ℕ} {ε:ℝ} (hn:2 * As≤(Finset.card Dom))
    (hk:2≤k) (hc:2≤c') (hε:0 < ε) (hr:1≤r) (hA:k + r < As) (he:r < finrank B K) :
    Pr (fun o:gens B K × (W→K) => ¬ ∀ v:K,∃ φs,∀ (M:B[X]) [Finite (AdjoinRoot M)],
      (∀ p,Irreducible p→p∣M→c'≤p.natDegree) → ∀ ψ' v',
      Pr (fun γ:K × AdjoinRoot M →ₗ[B] Fin 2→B => ¬ Finds k U o.1.1 o.2 v ψ' v' As r c' φs γ) ≤
        bb (Finset.card Dom) (k - 1) As (r + 1) / Fintype.card B ^ (2 * r + 2) + 2 * ε + 1.3 / Fintype.card B ^ (2 * c')) ≤
      (k + 2 * r) / #(gens B K) * (7 * (r + 1) / ε * (((Finset.card Dom)).choose k / As.choose k)) ^ 2 +
        2 * (r + 1) * bb (Finset.card Dom) (k - 1) As (r + 2) / (ε * Fintype.card B ^ finrank B K) :=
  main_thm U hn hA hk hc hr he hε
theorem quotient_finite {M:B[X]} (hM:M.Monic):Finite (AdjoinRoot M) :=
  have:=(AdjoinRoot.powerBasis hM.ne_zero).finite
  Module.finite_of_finite B
end
section
variable {B W:Type} [Field B] [Fintype W]
  {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
  {R':Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
theorem gap_invertible {c:ℕ} (hc:2≤c) (h:Gap B R c) (a:B) (v:R) :
    (C a - X:B[X]) • inv (C a - X:B[X]) v=v∧inv (C a - X:B[X]) ((C a - X:B[X]) • v)=v :=
  ⟨smul_inv ((h.mono hc).lin' a) v,inv_smul ((h.mono hc).lin' a) v⟩
theorem order_facts {c:ℕ} (h:Gap B R c) (f f':B[X]) (v v':R) :
    ord B (0:R)=0∧(v≠0→c≤ord B v)∧ord B (f • v + f' • v')≤ord B v + ord B v' :=
  ⟨ord_eq_zero.2 rfl,h.le_ord,ord_comb_le ..⟩
theorem two_claims (h:Gap B R 2) (h':Gap B R' 2) (ψ:W→R) (v:R) (ψ':W→R') (v':R') :
    Gap B (R × R') 2∧(∀ φ,defect (fun i => (ψ i,ψ' i)) (v,v') φ=(defect (B:=B) ψ v φ,defect ψ' v' φ)) ∧
      ∀ (a:B) u,quo (fun i => (ψ i,ψ' i)) (v,v') a u=(quo ψ v a u,quo ψ' v' a u) :=
  ⟨h.prod h',defect_pair,quo_pair h h' ψ v ψ' v'⟩
theorem field_claim {K:Type} [Field K] [Algebra B K] [Fintype K] (he:2≤finrank B K) {ξ:K}
    (h:IsGenerator B ξ) (ψ:W→K) (v:K):Gap B (AEval B K ξ) (finrank B K) ∧
    (∀ f:W→B[X],∑ i,f i • AEval.of B K ξ (ψ i)=AEval.of B K ξ (∑ i,aeval ξ (f i) * ψ i)) ∧
    ∀ (a:B) u,quo (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) a u =
      AEval.of B K ξ ((∑ i,u i • ψ i - v) / (algebraMap B K a - ξ)) :=
  ⟨gap_field h,sum_field ξ ψ,fun a u => by
    rw [quo_alg ((gap_field h).mono he),Ring.inverse_eq_inv',div_eq_mul_inv]⟩
theorem honest_passes {ι:Type} [Fintype ι] {d s:ℕ} (x:ι→B) (h:Gap B R 2) (O:Finset W) (ψ:W→R)
    {f:W→B[X]} (hf : ∀ i,(f i).degree < (d + 1:ℕ)) (hO : ∀ i∈O,(f i).degree < d)
    (γ:R × (O→B) →ₗ[B] Fin s→B) :
    ∃ g,∀ p,Agrees d x (fun p i => (f i).eval (x p)) O ψ (∑ i,f i • ψ i) γ g p:=honest h hf hO γ
end
section
variable {B K W:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
theorem long_sample_names [Nonempty W] (Dom:Finset B) (U:Dom→W→B) {k s r r₀ As c':ℕ} {ε' ε'' δ:ℝ}
    (hk:2≤k) (hA:k + r≤As) (hc':2≤c') (h1:0 < ε') (h2:0 < ε'') (he:max r 1 < finrank B K)
    (𝒜:Finset K) (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ) {Ψ:Type} [Fintype Ψ] (ψ:Ψ→W→K)
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) :
    Names (R:=fun o:𝒜 × Ψ => AEval B K o.1.1) (k - 1) Subtype.val U (fun o i => AEval.of B K _ (ψ o.2 i))
      s As r r₀ c' ∅ (epsLong (Fintype.card B) (Finset.card Dom) (k - 1) s As r ε' ε'' (Finset.card 𝒜) δ)
      (epsG (Fintype.card B) (Finset.card Dom) (k - 1) s As r r₀ c' ε' ε'') :=
  long_sample ∅ (by simp) (by omega) hc' he h𝒜 ((PolyMultLevels.Pr_nonneg _).trans (hδ 1 one_ne_zero)) hδ h1 h2
theorem long_sample_columns {ι:Type} [Fintype ι] (x:ι→B) (U:ι→W→B) (O:Finset W)
    {n d s r r₀ As c':ℕ} {ε' ε'' δ:ℝ} (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc':2≤c')
    (h1:0 < ε') (h2:0 < ε'') (he:max r 1 < finrank B K) (𝒜:Finset K) (h𝒜 : ∀ ξ∈𝒜,IsGenerator B ξ)
    {Ψ:Type} [Fintype Ψ] (ψ:Ψ→W→K) (h0:0≤δ)
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) :
    Names (R:=fun o:𝒜 × Ψ => AEval B K o.1.1) d x U (fun o i => AEval.of B K _ (ψ o.2 i))
      s As r r₀ c' O (epsLong (Fintype.card B) n d s As r ε' ε'' (Finset.card 𝒜) δ)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') :=
  long_sample O hn hA hc' he h𝒜 h0 hδ h1 h2
theorem delta_values {w:ℕ} :
    (∀ b:W→K,b≠0→Pr (fun ψ:W→K => ∑ i,b i * ψ i=0)≤1 / Fintype.card K) ∧
    ∀ b:Fin w→K,b≠0→Pr (fun α:K => ∑ i,b i * α ^ (i:ℕ)=0)≤(w - 1:ℕ) / Fintype.card K :=
  ⟨delta_unif,delta_pow⟩
theorem closed_form {Q n d As r:ℕ} (h4:4≤n) (hn:n≤Q) (hAn:As≤n) (hA:d + 1 + r≤As) {ε':ℝ}
    (h:0 < ε') :
    ∑ t∈types r,Lw Q n d 2 As ε' t≤7 * (r + 1) * (n.choose (d + 1) / As.choose (d + 1)) :=
  Lstar_le (h4.trans hn) hn hAn hA h.le
end
section
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d j:ℕ} {x:ι→B} {U:ι→W→B}
  {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  (O:Finset W) (ψ:W→M) (v:M) {S T:Finset ι}
theorem agree_space_dim (hM:Gap B M 2) (hS:Tr x S) (hj:(Finset.card S)=d + j) :
    Set.BijOn Prod.fst (VS d x U S:Set (Vec B W)) (degreeLT B j) ∧
      cost d x U O ψ v S + finrank B (NS d x U O ψ v S)=j :=
  (show (Finset.card S) - d=j by omega) ▸ ⟨VS_bij hS (by omega),cost_add hM hS (by omega)⟩
theorem agree_space_kernel (hM:Gap B M 2) (hS:Tr x S) (hj:(Finset.card S)=d + j) (s:ℕ) :
    (∀ γ:M × (O→B) →ₗ[B] Fin s→B,
      (∃ g,∀ p∈S,Agrees d x U O ψ v γ g p) ↔ ∀ a∈IS d x U O ψ v S,γ a=0) ∧
    Pr (fun γ:M × (O→B) →ₗ[B] Fin s→B => ∀ a∈IS d x U O ψ v S,γ a=0) =
      1 / (Fintype.card B:ℝ) ^ (s * cost d x U O ψ v S) :=
  ⟨agrees_iff hM hS (by omega),Pr_kills _ s⟩
theorem agree_space_mono (hM:Gap B M 2) (hS:Tr x S) (h:T ⊆ S) (hj:(Finset.card T)=d + j) :
    (∀ φ∈VS d x U T,Z x (S \ T) • φ∈VS d x U S) ∧
    (∀ φ∈NS d x U O ψ v T,Z x (S \ T) • φ∈NS d x U O ψ v S)∧IS d x U O ψ v T≤IS d x U O ψ v S :=
  ⟨fun _ => VS_up hS h (by omega),fun _ => NS_up hM hS h (by omega),IS_mono hM hS h (by omega)⟩
theorem agree_space_cost (hM:Gap B M 2) (hS:Tr x S) {ν:ℕ} (hν:ν≤cost d x U O ψ v S) {S₀:Finset ι}
    (h:S₀ ⊆ S) (hd:(Finset.card S₀)=d) : ∃ T ⊆ S,S₀ ⊆ T∧(Finset.card T)=d + ν∧cost d x U O ψ v T=ν :=
  cost_base hM hS h hd hν
theorem deletionProperty (Good:Finset ι→Prop) {As l:ℕ} (hA:(Finset.card S)=As) (hS:Good S)
    (up : ∀ T T',T ⊆ T'→T' ⊆ S→Good T→Good T')
    (ex : ∀ E ⊆ S,Good E → ∀ S₀ ⊆ E,(Finset.card S₀)=d → ∃ T ⊆ E,S₀ ⊆ T∧(Finset.card T)≤d + l∧Good T)
    (h1:l≤j) (h2:d + j≤As) :
    (As - l).choose (As - d - j) ≤ #{T∈powersetCard (d + j) S | Good T} :=
  hA ▸ deletion Good hS up ex h1 (hA ▸ h2)
theorem rank_two_count {n As r i u:ℕ} (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (h:i + u≤r)
    (P:Finset (Vec B W)) (hP : ∀ φ∈P,IsFrac φ∧nrm d φ=i∧miss x U As φ=u) :
    ((Finset.card P):ℝ)≤LL (Fintype.card B) n d As i u :=
  cand_count hn (by omega) P fun φ h => ⟨(hP φ h).1,(hP φ h).2.1.le,(hP φ h).2.2.le⟩
theorem whole_has_fraction (hS:Tr x S) (hj:(Finset.card S)=d + j) (h0:NS d x U O ψ v S ≠ ⊥)
    (h1 : ¬ Rank2 (NS d x U O ψ v S)) : ∃ φ,IsFrac φ ∧ ∀ χ∈NS d x U O ψ v S,∃ f:B[X],χ=f • φ :=
  whole_frac hS (by omega) NS_le h0 h1
theorem whole_sets (hM:Gap B M 2) {φ:Vec B W} (hφ:IsFrac φ) (hS:Tr x S) (hd:d≤(Finset.card S))
    (h0:NS d x U O ψ v S ≠ ⊥) (h : ∀ χ∈NS d x U O ψ v S,∃ f:B[X],χ=f • φ) :
    nrm d φ + #{p∈S | ¬ Fits x U φ p} + ord B (defect ψ v φ)≤cost d x U O ψ v S ∧
    ∀ S',Tr x S'→d≤(Finset.card S')→NS d x U O ψ v S' ≠ ⊥ → (∀ χ∈NS d x U O ψ v S',∃ f:B[X],χ=f • φ) →
      {p∈S' | ¬ Fits x U φ p}={p∈S | ¬ Fits x U φ p}→IS d x U O ψ v S'=IS d x U O ψ v S :=
  ⟨(whole_cost hM hS hd hφ h0 h).1,fun _ a b c e f => le_antisymm
    (whole_image hM hS hd hφ h0 h a b fun _ p q => filter_subset _ _ (f ▸ mem_filter.2 ⟨p,q⟩))
    (whole_image hM a b hφ c e hS hd fun _ p q => filter_subset _ _ (f ▸ mem_filter.2 ⟨p,q⟩))⟩
theorem split_sets (hM:Gap B M 2) (hS:Tr x S) {ν:ℕ} (c:cost d x U O ψ v S=ν)
    (r:Rank2 (NS d x U O ψ v S)) (h1:ν + 2≤j) (h2:d + j≤(Finset.card S)) :
    ((Finset.card S) - ν - 2).choose ((Finset.card S) - d - j) ≤ #{T∈powersetCard (d + j) S |
      d≤(Finset.card T)∧cost d x U O ψ v T=ν∧Rank2 (NS d x U O ψ v T)}:=split_count hM hS c r h1 h2
end
section
variable {B W ι Ω:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  (x:ι→B) (U:ι→W→B) (O:Finset W) (ψ : ∀ o,W→R o) {n d s r r₀ As c c':ℕ}
theorem general_sample_names_form {ε' ε'' cap ω:ℝ} {col sp:ℕ→ℝ} {j:ℕ→ℕ} (hn:Fintype.card ι≤n)
    (hnQ:n≤Fintype.card B ^ s) (hA:d + 1 + r≤As) (hc:2≤c) (hc':2≤c') (hgap : ∀ o,Gap B (R o) c)
    (h1:0 < ε') (h2:0 < ε'') (h3:ε'≤cap) (h4:cap≤w0 (Fintype.card B) n s)
    (hω:(ω=omega (Fintype.card B) n s c cap∧ω≤1)∨(ω=0∧r < c))
    (hcol : ∀ db,Col B ψ db ω (col db))
    (hsp : ∀ ν∈costs d As r,ν + 2≤j ν∧d + j ν≤As∧Sp d x U ψ (j ν) ν (sp ν)) :
    Names d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') :=
  general_sample_names O hn hA hc hc' hgap h1 h2 h3 (hω.elim (fun h => h.1 ▸ omega_nonneg (h1.trans_le h3)) fun h => h.1.ge)
    (hω.elim And.right fun h => h.1.trans_le zero_le_one)
    (hω.elim (fun h => .inr ⟨hnQ,h4,h.1 ▸ (omega_spec Fintype.card_pos (by omega) (h1.trans_le h3)).ge⟩)
      fun h => .inl h.2) (fun _ _ _ _ => hcol _) hsp
theorem general_sample_sp (hgap : ∀ o,Gap B (R o) 2) {j:ℕ} {col:ℝ} (h:Col B ψ (j - 2) 0 col) (ν:ℕ) :
    Sp d x U ψ j ν (sp1 (Fintype.card B) ν col):=sp_one hgap h ν
theorem general_sample_fit {ε₁ εγ:ℝ} (h:Names d x U ψ s As r r₀ c' O ε₁ εγ) (hn:Fintype.card ι≤n)
    (hA:d + 1 + r≤As) (hc':2≤c') (hgap : ∀ o,Gap B (R o) 2) :
    NamesFit d x U ψ s As r r₀ r₀ c' O ε₁ (εγ + wt (Fintype.card B) n s 0 (r₀ + 1)):=h.fit hn hA hc' hgap
theorem other_samples (good:Ω→Prop) {ε₁ εγ:ℝ}
    (h:Names (R:=fun o:{o // good o} => R o.1) d x U (fun o => ψ o.1) s As r r₀ c' O ε₁ εγ) :
    Names d x U ψ s As r r₀ c' O (ε₁ + Pr fun o => ¬ good o) εγ:=h.of_good good
end
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)
section
variable {B K W ι Ω:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  [Fintype Ω] {d j:ℕ} {x:ι→B} {U:ι→W→B} {T:Finset ι}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {ψ : ∀ o,W→R o}
theorem rank_two_grow (J:Submodule B (Vec B W)) [FiniteDimensional B J] (h:Rank2 J) :
    finrank B J + 2 ≤
      finrank B (J ⊔ J.map (Algebra.lsmul B B (Vec B W) (X:B[X])):Submodule B (Vec B W)):=grow_two J h
theorem rank_two_quotient {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
    (ψ:W→M) (v:M) (hT:Tr x T) (hc:(Finset.card T)=d + j) {φ₁ φ₂:Vec B W} (h₁:φ₁∈VS d x U T)
    (h₂:φ₂∈VS d x U T) (h:LinearIndependent B[X] ![φ₁,φ₂]) :
    (∀ i,Z x T * bvec x T φ₁ φ₂ i=φ₁.1 * φ₂.2 i - φ₂.1 * φ₁.2 i)∧bvec x T φ₁ φ₂≠0 ∧
      2≤j∧(∀ i,(bvec x T φ₁ φ₂ i).natDegree≤j - 2) ∧
      Z x T • ∑ i,bvec x T φ₁ φ₂ i • ψ i=φ₁.1 • defect ψ v φ₂ - φ₂.1 • defect ψ v φ₁ :=
  bvec_all ψ v hT hc h₁ h₂ h
theorem rank_two_list (hT:Tr x T) (hc:(Finset.card T)=d + j) {𝒲:Submodule B (Vec B W)} (hW:𝒲≤VS d x U T)
    {φ₁:Vec B W} (h₁:φ₁∈𝒲) (h0:φ₁≠0) (ν:ℕ) : ∃ L:Finset (W→B[X]),
    ((Finset.card L):ℝ)≤Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ J≤𝒲,Rank2 J→finrank B 𝒲≤finrank B J + ν →
      ∃ φ₂∈J,LinearIndependent B[X] ![φ₁,φ₂]∧bvec x T φ₁ φ₂∈L:=fixed_list' hT hc hW h₁ h0 ν
theorem rank_one_le_height (hT:Tr x T) (hc:(Finset.card T)=d + j) {N:Submodule B[X] (Vec B W)}
    {J:Submodule B (Vec B W)} (hJ:J≤Part d x U T N) (h : ¬ Rank2 J) :
    finrank B J≤ht d j (Part d x U T N):=rank1_le_ht hT hc hJ h
theorem end_bound (hg : ∀ o,Gap B (R o) 2) (hT:Tr x T) (hc:(Finset.card T)=d + j) (N:Submodule B[X] (Vec B W))
    (ν:ℕ) {η:ℕ} (hη:1≤η) {col:ℝ} (h:Col B ψ (j - 2) (1 / Fintype.card B) col) :
    Pr (fun o => ∃ v:R o,
      finrank B (Part d x U T N)≤finrank B (kerOn (ψ o) v (Part d x U T N)) + ν ∧
      Rank2 (kerOn (ψ o) v (Part d x U T N))∧η≤ht d j (kerOn (ψ o) v (Part d x U T N))) ≤
    (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 *
      Fintype.card B ^ max ν (2 * ν + 1 - η) * col:=end_lemma hg hT hc N ν hη h
variable {ℓ w':ℕ} (𝒮:Short B K W ℓ w')
theorem short_gap (o:𝒮.Coins):Gap B (𝒮.Mod o) (finrank B K):=𝒮.gap o
theorem short_defect (o:𝒮.Coins) (v:Fin ℓ→K) (φ:Vec B W) :
    defect (𝒮.psi o) (AEval.of B _ _ v) φ=AEval.of B _ _ fun l =>
      ∑ i,(o l).2 ^ 𝒮.a i * 𝒮.lam i * aeval (o l).1.1 (φ.2 i) - aeval (o l).1.1 φ.1 * v l:=𝒮.defect_eq o v φ
theorem column_bound_classes (h:𝒮.Classes) (db:ℕ) {ω:ℝ} (h0:0≤ω) (h1:ω≤1) :
    Col B 𝒮.psi db ω (Ecl (fun l => #(𝒮.A l)) db ((w' - 1:ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  𝒮.col_classes h db h0 h1
theorem column_bound_one_set {a:ℕ} (h : ∀ l,#(𝒮.A l)=a) (db:ℕ) {ω:ℝ} (h0:0≤ω) (h1:ω≤1) :
    Col B 𝒮.psi db ω (Eone ℓ (finrank B K) a db ((w' - 1:ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  𝒮.col_one h db h0 h1
variable (h2:2≤finrank B K) (hw:0 < w')
include h2 hw
theorem gen_step_unpacked (hT:Tr x T) (hc:(Finset.card T)=d + j) (hu:𝒮.Unpacked) (E:Finset (K × K))
    (L:K × K→Submodule K (K × K)) (h:Thick d x U (2 * finrank B K - 2) T (cut 𝒮.a 𝒮.lam E L))
    {ξ:K} (hξ:IsGenerator B ξ) (hf : ∀ p∈E,minpoly B p.1≠minpoly B ξ) :
    Ex (fun α:K => (1 / Fintype.card B:ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T (cut 𝒮.a 𝒮.lam E L))) ≤
      w' / Fintype.card K :=
  step_unpacked 𝒮 h2 hw hT hc hu h (cut_at _ _ E L) hξ (forall_mem_image.2 hf)
theorem gen_step_packed (hT:Tr x T) (hc:(Finset.card T)=d + j) {N:Submodule B[X] (Vec B W)}
    (h:Thick d x U (2 * finrank B K ^ 2 - 2 * finrank B K) T N) : ∃ Bad:Finset K,(Finset.card Bad)≤j ∧
    ∀ ξ∉Bad,IsGenerator B ξ→Ex (fun α:K =>
      (1 / Fintype.card B:ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T N))≤w' / Fintype.card K :=
  step_packed 𝒮 h2 hw hT hc h
theorem spread_classes_unpacked (hcl:𝒮.Classes) (hu:𝒮.Unpacked) (ν:ℕ):Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν
      (Ecl (fun l => #(𝒮.A l)) (j - 2) (w' / Fintype.card K))):=spFine_classes_unpacked 𝒮 h2 hw hcl hu ν
theorem spread_classes_packed (hcl:𝒮.Classes) (ν:ℕ):Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Epk (fun l => #(𝒮.A l)) j (w' / Fintype.card K))):=spFine_classes_packed 𝒮 h2 hw hcl ν
theorem spread_one_set_unpacked {a:ℕ} (ha : ∀ l,#(𝒮.A l)=a) (hu:𝒮.Unpacked) (ν:ℕ) :
    Sp d x U 𝒮.psi j ν (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν
      (Eone ℓ (finrank B K) a j (w' / Fintype.card K))):=spFine_one_unpacked 𝒮 h2 hw ha hu ν
theorem spread_one_set_packed {a:ℕ} (ha : ∀ l,#(𝒮.A l)=a) (ν:ℕ) :
    Sp d x U 𝒮.psi j ν (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Eone ℓ (finrank B K) a j (w' / Fintype.card K))):=spFine_one_packed 𝒮 h2 hw ha ν
end
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Split IsGenerator LastRound Query Prog Accepts descent)
section
variable {B K W:Type} [Field B] [Field K] [Algebra B K] [Finite K] [Fintype W] {M:K[X]} (hM:M.Monic)
theorem trace_functionals {τ:K →ₗ[B] B} (hτ:τ≠0) :
    (∀ γ₀,∃ L:AdjoinRoot M →ₗ[B] B,∀ v,L v=τ (top hM (γ₀ * v))) ∧
    ∀ L:AdjoinRoot M →ₗ[B] B,∃! γ₀,∀ v,L v=τ (top hM (γ₀ * v)):=functionals hM hτ
theorem trace_residue {a:B} (ha:M.eval (algebraMap B K a)≠0) (ψ:W→AdjoinRoot M)
    (v γ₀:AdjoinRoot M) (u:W→B) :
    let of:=AEval.of B (AdjoinRoot M) (AdjoinRoot.root M)
    let rep:=fun z => (AdjoinRoot.modByMonicHom hM z).eval (algebraMap B K a)
    top hM (γ₀ * of.symm (quo (fun i => of (ψ i)) (of v) a u)) =
      (∑ i,rep (γ₀ * ψ i) * algebraMap B K (u i) - rep (γ₀ * v)) / M.eval (algebraMap B K a) :=
  residue hM ha ψ v γ₀ u
end
section
variable {B W ι Ω Out St Wit Or Qs:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
  {d s As r r₀ c':ℕ} {O:Finset W} {ψ : ∀ o,W→R o} {E:Ends W R'} {π : ∀ o,R o→St→Proto Out}
  {ε₁ εγ εq:ℝ≥0} {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom}
theorem compiled_knowledge {x:Or→ι→B} {U:Or→ι→W→B}
    (h1 : ∀ a,Names d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel :=
  compiled_knowledge_form h1 hgap hπ hq
theorem compiled_extractor {x:Or→ι→B} {U:Or→ι→W→B}
    (h1 : ∀ a,Names d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    (commit d s O x U ψ E π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts:=compiled_rbr h1 hgap hπ hq
theorem compiled_fixed_form {x:ι→B} {U:ι→W→B} {ε₁:ℝ}
    (h1:Names d x U ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v:R o,∃ w₀:Option Wit,∀ st,
      ((opening d s O x U ψ E (π o v st) εγ v st).bind (points As Rd εq pts)).RBR
        fun out => out.accept→ out.extracted=w₀ ∧ ∃ w∈w₀,Rel st w)≤ε₁:=compiled_fixed h1 hgap hπ hq
theorem compiled_complete_form {x:ι→B} {o:Ω} (hg:Gap B (R o) 2) (hg' : ∀ o',Gap B (R' o') 2) {f:W→B[X]}
    (hf : ∀ i,(f i).degree < (d + 1:ℕ)) (hO : ∀ i∈O,(f i).degree < d) (hx : ∀ q,∀ b∈pts q,∃ p,x p=b)
    (st:St) {π:Proto Out} (hπ:π.Complete fun o' => E.ok o' ∧ ∑ i,f i • E.ψ o' i=E.v o') :
    ((opening d s O x (fun p i => (f i).eval (x p)) ψ E π εγ (∑ i,f i • ψ o i) st).bind
      (points As Rd εq pts)).Complete fun out => out.accept:=opening_complete hg hg' hf hO hx st hπ
theorem compiled_noninteractive {Lab Ext Str Inp:Type} [Fintype Lab] [Fintype Ext] [Fintype Inp] [Inhabited B]
    (h:((commit d s O (fun _:Dom→W→B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε:ℝ}
    (fmt:(clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × Ext)) (hε:Proto.Ground ε _ fmt)
    (path:Dom→List Bool) (tag:Inp→Query (W→B) Lab Str) {n:ℕ} {adv:Prog Inp (Lab × Ext)}
    (hn:adv.Bound n) :
    Pr (fun H:Inp→Lab × Ext =>
      let log:=adv.run tag H []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w∈(state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w)≤n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=compiled_knowledge_oracle h fmt hε path tag hn
theorem compiled_expanded {Lab Ctr Str Inp:Type} [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B]
    (h:((commit d s O (fun _:Dom→W→B => Subtype.val) id ψ E π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel) {ε:ℝ}
    (fmt:(clear B d s O R' π ε₁ εγ εq Qs).Format Str (Lab × (Ctr→Lab))) (hε:Proto.Ground ε _ fmt)
    (path:Dom→List Bool) (tag:Inp→Query (W→B) Lab Str) {n:ℕ} {adv:Prog (Inp ⊕ Lab × Ctr) Lab}
    (hn:adv.Bound n) :
    Pr (fun H:Inp ⊕ Lab × Ctr→Lab =>
      let log:=runX tag H adv []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.q)
          (fun tr U => (state Subtype.val U ψ E tr.v tr.st tr.γ tr.g).accepts univ (pts tr.q)) root tr ∧
        ¬ ∃ w∈(state Subtype.val (descent log path root) ψ E tr.v tr.st tr.γ tr.g).extract As Rd,
          Rel tr.st w)≤n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=compiled_knowledge_oracleX h fmt hε path tag hn
variable {F:Type} [Field F] [Algebra B F] [Fintype F] {μ H:ℕ} [NeZero μ] {Zs:Finset F}
  (hk:d + 1=μ * H) (hZ : ∀ ζ∈Zs,IsGenerator B ζ)
include hk hZ
theorem commitment_sound (h1 : ∀ U:Dom→W→B,Names d Subtype.val U ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq:LastRound pts (As - 1) εq):(pcs μ H Zs d s As r₀ ψ ε₁ εγ εq pts).Knowledge (Opens H) :=
  pcs_sound hk hZ h1 hq
theorem commitment_binding {x:ι→B} {U:ι→W→B} {ε₁:ℝ}
    (h1:Names d x U ψ s As r r₀ (finrank B F) O ε₁ εγ) (hq:LastRound pts (As - 1) εq) :
    Pr (fun o => ¬ ∀ v:R o,∃ f:W × Fin μ→B[X],∀ st:Claim F W,
      ((opening d s O x U ψ (openEnds B μ H Zs) (openRound B μ H Zs r₀ st) εγ v st).bind
        (points As (readPart (monomials B μ) H) εq pts)).RBR
        fun out => out.accept→ out.extracted=some f∧Opens H st f)≤ε₁:=pcs_binding hk hZ h1 hq
theorem commitment_complete (hF:2≤finrank B F) (hg : ∀ o,Gap B (R o) 2) {f:W × Fin μ→B[X]} (o:Ω)
    (st:Claim F W) (hf:Opens H st f) :
    (honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).Complete fun out => out.accept:=commit_once hk hZ hF hg o st hf
theorem commitment_committed (hF:2≤finrank B F) (hg : ∀ o,Gap B (R o) 2) {ε₁:ℝ} {f:W × Fin μ→B[X]}
    (h1:Names d Subtype.val (fun (p:Dom) i => (rows μ f i).eval p.1) ψ s As r r₀ (finrank B F) ∅ ε₁ εγ)
    (hq:LastRound pts (As - 1) εq) [Nonempty Qs] (hZ0:H - 1 + r₀ < (Finset.card Zs)) (hγ:εγ < 1) (hq1:εq < 1) :
    Pr (fun o => ¬ ∃ f',(∀ st,(honestOpen H Zs d s As r₀ ψ εγ εq pts f o st).RBR
      fun out => out.accept→ out.extracted=some f'∧Opens H st f') ∧
      ∀ st:Claim F W,Opens H st f→Opens H st f')≤ε₁:=bound_is_committed hk hZ hF hg h1 hq hZ0 hγ hq1
end
section
variable {B₀ B F L I W:Type} [Field B₀] [Field B] [Field F] [Field L] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype B] [Fintype F] [Finite L] [Algebra B L] [Algebra F L] [Fintype I] [Fintype W]
  {μ d r₀ H e:ℕ} {σ:Split B₀ B I μ} {ζ:F}
theorem fold_components {φ:Vec B W} (hD:φ.1.Monic) (h:nrm d φ≤r₀) :
    φ.1∣aeval σ.sg (Delta σ hD) ∧ ∀ j,(Ptil σ hD j).natDegree≤d / μ + finrank B₀ B * r₀ :=
  ⟨(Delta_spec σ hD).2.2,Ptil_deg σ hD h⟩
theorem fold_defined {y:W × I→F[X]} {Φ:B[X]→F} {Mu:W→B[X]} (hF:Folding σ ζ y Φ Mu) {g g':B[X]}
    (h:(Ideal.Quotient.mk _ g:FoldMod σ ζ)=Ideal.Quotient.mk _ g'):Φ g=Φ g':=hF.congr h
theorem fold_product {y:W × I→F[X]} {f:W→B₀[X]} {y'':I→F}
    (h : ∀ i u,(y (i,u)).eval ζ=aeval ζ (f i) * y'' u) :
    Folding σ ζ y (fun p => ∑ u,y'' u * aeval ζ (σ.cmp p u)) fun i => aeval σ.sg (f i):=folding_product h
theorem fold_exists (hζ:IsGenerator B₀ ζ) (y:W × I→F[X]) : ∃ Φ Mu,Folding σ ζ y Φ Mu :=
  folding_exists hζ y
theorem block_fold_gap (hL:Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ:IsGenerator B₀ ζ) :
    Gap B (FoldMod σ ζ) (finrank B L):=fold_gap hL hζ
theorem block_fold_defect {y:W × I→F[X]} {Φ:B[X]→F} {Mu:W→B[X]} (hF:Folding σ ζ y Φ Mu) {φ:Vec B W}
    (hD:φ.1.Monic) {h:F[X]} (hΨ:(Psi σ hD h y).eval ζ≠0) {g:B[X]} (hg:Φ g=h.eval ζ) :
    defect (R:=FoldMod σ ζ) (fun i => Ideal.Quotient.mk _ (Mu i)) (Ideal.Quotient.mk _ g) φ≠0 :=
  fold_sound hF hD hΨ hg
theorem block_fold_error {φ:Vec B W} (hD:φ.1.Monic) (hn:nrm d φ≤r₀) {h:F[X]} {y:W × I→F[X]}
    (hy : ∀ j,(y j).natDegree≤e) (hΨ:Psi σ hD h y≠0) (Zs:Finset F) :
    Pr (fun ζ:Zs => (Psi σ hD h y).eval ζ.1=0) ≤
      (finrank B₀ B * r₀ + max h.natDegree (e + d / μ):ℕ) / (Finset.card Zs) :=
  fold_error hΨ (Psi_deg σ hD hn le_rfl hy)
theorem block_fold_gap_double (hL:Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ:IsGenerator B₀ ζ)
    (hr : ∀ θ:L,aeval θ (aeval σ.sg (minpoly B₀ ζ))≠0):Gap B (FoldMod σ ζ) (2 * finrank B L) :=
  fold_gap_two hL hζ hr
theorem block_fold_gap_trace [Algebra B F] [IsScalarTower B₀ B F] [Algebra (ZMod 2) F] {σ₁:B[X]}
    (hσ:σ.sg=σ₁ ^ 2 + σ₁) (hζ:IsGenerator B₀ ζ) (ht:Algebra.trace (ZMod 2) F ζ=1) :
    Gap B (FoldMod σ ζ) (2 * finrank B F):=fold_gap_two (by simp) hζ (no_root hσ ht)
theorem reading_coprime {D:B[X]} (hD:D.Monic) (hr:D.natDegree≤r₀) {M₀:B₀[X]}
    (hM : ∀ p,Irreducible p→p∣aeval σ.sg M₀→ r₀ < p.natDegree):IsCoprime (Delta σ hD) M₀ :=
  Delta_coprime hD hr hM
variable {O Wit:Type} {Zs:Finset F} {π₀:Proto O} {ok:O→Prop} {h:O→F[X]}
  {Φ:O→F→B[X]→F} {Mu:O→F→W→B[X]} {εζ:ℝ≥0}
theorem block_fold_round {y:O→W × I→F[X]} {Rd:Vec B W→Option Wit} {Rel:Wit→Prop}
    (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (y o) (Φ o ζ) (Mu o ζ)) (hh : ∀ o,(h o).natDegree≤H)
    (hy : ∀ o j,(y o j).natDegree≤e) (hε:((finrank B₀ B * r₀ + max H (e + d / μ):ℕ):ℝ) / (Finset.card Zs)≤εζ)
    (h0 : ∀ φ (hφ:IsFrac φ),nrm d φ≤r₀→(¬ ∃ w∈Rd φ,Rel w) →
      π₀.RBR fun o => ¬ ok o∨Psi σ hφ.1 (h o) (y o)≠0) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) Rd Rel (foldRound σ Zs π₀ εζ):=fold_round hF hh hy hε h0
theorem reading_part {y:O→W × I→F} {Rel:(W × I→B₀[X])→Prop} (hk:d + 1=μ * H)
    (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (fun j => C (y o j)) (Φ o ζ) (Mu o ζ)) (hh : ∀ o,(h o).degree < H)
    (hε:((finrank B₀ B * r₀ + (H - 1):ℕ):ℝ) / (Finset.card Zs)≤εζ)
    (h0 : ∀ f:W × I→B₀[X],(∀ j,(f j).degree < H) → ¬ Rel f →
      π₀.RBR fun o => ok o→h o≠PolyMultLevels.fold (y o) f) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readPart σ H) Rel (foldRound σ Zs π₀ εζ) :=
  sound_part hk hF hh hε h0
theorem reading_modulus {y:O→W × I→F[X]} {M₀:B₀[X]} {Rel:(W × I→AdjoinRoot M₀)→Prop}
    (hM : ∀ p,Irreducible p→p∣aeval σ.sg M₀→ r₀ < p.natDegree)
    (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (y o) (Φ o ζ) (Mu o ζ)) (hh : ∀ o,(h o).natDegree≤H)
    (hy : ∀ o j,(y o j).natDegree≤e) (hε:((finrank B₀ B * r₀ + max H (e + d / μ):ℕ):ℝ) / (Finset.card Zs)≤εζ)
    (h0 : ∀ f:W × I→B₀[X],¬ Rel (fun j => .mk M₀ (f j))→π₀.RBR fun o => ok o →
      ¬ M₀.map (algebraMap B₀ F)∣h o - ∑ j,y o j * (f j).map (algebraMap B₀ F)) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readMod σ M₀) Rel (foldRound σ Zs π₀ εζ) :=
  sound_mod hM hF hh hy hε h0
theorem block_fold_complete {y:O→W × I→F[X]} (hF : ∀ o,∀ ζ∈Zs,Folding σ ζ (y o) (Φ o ζ) (Mu o ζ))
    {f:W→B[X]} (h0:π₀.Complete fun o => ok o ∧
      h o = ∑ j,y o j * (σ.cmp (f j.1) j.2).map (algebraMap B₀ F)) :
    (foldRound σ Zs π₀ εζ).Complete fun t => (foldEnds σ Zs ok h Φ Mu).ok t ∧
      ∑ i,f i • (foldEnds σ Zs ok h Φ Mu).ψ t i=(foldEnds σ Zs ok h Φ Mu).v t:=fold_complete hF h0
end
section Rows
variable {B K W ι:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {x:ι→B} {U:ι→W→B}
theorem non_generators : #{ξ:K | ¬ IsGenerator B ξ}≤2 * Fintype.card B ^ (finrank B K / 2):=nongen_card
theorem long_sample_field_form {Ψ:Type} [Fintype Ψ] {ψ:Ψ→W→K} {δ ε' ε'':ℝ} {d n s As r r₀ c':ℕ}
    (O:Finset W) (hn:Fintype.card ι≤n) (hA:d + 1 + r≤As) (hc':2≤c') (he:max r 1 < finrank B K)
    (h0:0≤δ) (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤δ) (h1:0 < ε')
    (h2:0 < ε'') :
    Names (R:=fun o:K × Ψ => AEval B K o.1) d x U (fun o i => AEval.of B K o.1 (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #{ξ:K | IsGenerator B ξ} δ +
        2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε''):=long_sample_field O hn hA hc' he h0 hδ h1 h2
section
variable {ρ:Row} (h:ρ.Holds) (hQ:Fintype.card B=ρ.Q) (hn:Fintype.card ι≤ρ.n) (O:Finset W)
  (hK:finrank B K=ρ.c)
include h hQ hn hK
theorem row_long {c₀:ℕ} (hl:ρ.law = .long c₀) {Ψ:Type} [Fintype Ψ] {ψ:Ψ→W→K}
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤c₀ / Fintype.card K) :
    Names (R:=fun o:K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=Row.long h hQ hn O hl hK hδ
variable {ℓ w':ℕ} (𝒮:Short B K W ℓ w')
theorem row_classes {tot prod:ℕ} (hl:ρ.law = .classes ℓ w' tot prod) (hc:𝒮.Classes)
    (h1 : ∑ l,#(𝒮.A l)≤tot) (h2:prod ≤ ∏ l,#(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=Row.classes h hQ hn O hK 𝒮 hl hc h1 h2
theorem row_unpacked {tot prod:ℕ} (hl:ρ.law = .unpacked ℓ w' tot prod) (hw:0 < w') (hc:𝒮.Classes)
    (hu:𝒮.Unpacked) (h1 : ∑ l,#(𝒮.A l)≤tot) (h2:prod ≤ ∏ l,#(𝒮.A l)) :
    Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) :=
  Row.unpacked h hQ hn O hK 𝒮 hl hw hc hu h1 h2
theorem row_one_set {a₀ a:ℕ} (hl:ρ.law = .one ℓ w' a₀) (hw:0 < w') (ha : ∀ l,#(𝒮.A l)=a)
    (h1:a₀≤a):Names ρ.d x U 𝒮.psi ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) :=
  Row.one h hQ hn O hK 𝒮 hl hw ha h1
end
theorem row_points {ρ:Row} (h:ρ.Holds) {Dom:Finset B} {t:ℕ} :
    (ρ.pts = .independent (Finset.card Dom) t→LastRound (fun x:Fin t→Dom => Set.range x) (ρ.A - 1) (dy ρ.tq)) ∧
    (ρ.pts = .distinct (Finset.card Dom) t →
      LastRound (fun x:powersetCard t (univ:Finset Dom) => (x.1:Set Dom)) (ρ.A - 1) (dy ρ.tq)) ∧
    ∀ l (str:Fin t→Finset Dom),ρ.pts = .strata l→(Pairwise fun q q' => Disjoint (str q) (str q')) →
      t=(l.map (·.2)).sum → ∏ q,#(str q)=(l.map fun p => p.1 ^ p.2).prod →
      LastRound (PolyMultLevels.stratified str) (ρ.A - 1) (dy ρ.tq) :=
  ⟨Row.independent h,Row.distinct h,fun _ str hp => Row.strata h hp str⟩
theorem row_points_refused {ρ:Row} (h:ρ.Holds) {Dom:Finset B} {t:ℕ} {X:Type} [Fintype X]
    (hp:ρ.pts = .independent ((Finset.card Dom) + Fintype.card X) t) (hA:ρ.A - 1 < (Finset.card Dom)) :
    LastRound (fun x:Fin t→Dom ⊕ X => {p | ∃ q,x q = .inl p∨(x q).isRight}) (ρ.A - 1) (dy ρ.tq) :=
  Row.refused h hp hA
theorem packing_exists (w':ℕ) : ∃ lam:Fin w' × Fin (finrank B K)→K,
    ∀ t,LinearIndependent B fun i:{i:Fin w' × Fin (finrank B K) // (i.1:ℕ)=t} => lam i.1:=packing w'
section
variable {ℓ w':ℕ} {a:W→ℕ} (ha : ∀ i,a i < w') {lam:W→K}
  (hl : ∀ t,LinearIndependent B fun i:{i // a i=t} => lam i.1)
include ha hl
theorem one_set_exists : ∃ 𝒮:Short B K W ℓ w',𝒮.a=a∧𝒮.lam=lam ∧ ∃ m,(∀ l,#(𝒮.A l)=m) ∧
    Fintype.card B ^ finrank B K≤m + 2 * Fintype.card B ^ (finrank B K / 2):=one_exists ha hl
theorem classes_exists [CharP B 2] {c:ℕ} (hK:finrank B K=2 ^ c) (m:Fin ℓ→ℕ) (h0 : ∀ l,0 < m l)
    (hm : ∑ l,m l < Fintype.card B) : ∃ 𝒮:Short B K W ℓ w',𝒮.a=a∧𝒮.lam=lam∧𝒮.Classes ∧
      ∀ l,#(𝒮.A l)=m l * (Fintype.card K / Fintype.card B):=classes_exist ha hl hK m h0 hm
end
variable {F:Type} [Field F] [Algebra B F] [Fintype F] {Dom:Finset B}
theorem running_example_short (hB:Fintype.card B=2 ^ 32) (hF:finrank B F=4) (hn:(Finset.card Dom)=230685)
    (hK:finrank B K=4) (𝒮:Short B K (Fin 211) 73 211) (hc:𝒮.Classes) (hu:𝒮.Unpacked)
    (hs : ∀ l,#(𝒮.A l)=58040098 * 2 ^ 96):Example (F:=F) (Dom:=Dom) 𝒮.psi :=
  example_short hB hF hn hK 𝒮 hc hu hs
theorem running_example_binding (hB:Fintype.card B=2 ^ 32)
    (hF:finrank B F=4) (hn:(Finset.card Dom)=230685) (hK:finrank B K=4) (𝒮:Short B K (Fin 211) 73 211)
    (hc:𝒮.Classes) (hu:𝒮.Unpacked) (hs : ∀ l,#(𝒮.A l)=58040098 * 2 ^ 96) (f:Fin 211 × Fin 18→B[X]) :
    Pr (fun o => ¬ ∃ f',(∀ st,(honestOpen 23 ({ζ:F | IsGenerator B ζ}:Finset F) 413 1 729 3 𝒮.psi (1 / 2 ^ 125)
      (1 / 2 ^ 108) (fun x:Fin 13→Dom => Set.range x) f o st).RBR
      fun out => out.accept→ out.extracted=some f'∧Opens 23 st f') ∧
      ∀ st:Claim F (Fin 211),Opens 23 st f→Opens 23 st f')≤1 / 2 ^ 128 :=
  example_binding hB hF hn hK 𝒮 hc hu hs f
theorem running_example_long (hB:Fintype.card B=2 ^ 32) (hF:finrank B F=4) (hn:(Finset.card Dom)=230685)
    (hK:finrank B K=354):Example (F:=F) (Dom:=Dom)
      (R:=fun o:({ξ | IsGenerator B ξ}:Finset K) × K => AEval B K o.1.1)
      fun o (i:Fin 211) => AEval.of B K o.1.1 (o.2 ^ (i:ℕ)):=example_long hB hF hn hK
theorem running_example_exists : ∃ (B K:Type) (_:Field B) (_:Fintype B) (_:Field K) (_:Fintype K)
    (_:Algebra B K) (Dom:Finset B) (𝒮:Short B K (Fin 211) 73 211),Fintype.card B=2 ^ 32 ∧
      finrank B K=4∧(Finset.card Dom)=230685∧Nonempty 𝒮.Coins∧𝒮.Classes∧𝒮.Unpacked ∧
      (∀ l,#(𝒮.A l)=58040098 * 2 ^ 96)∧Example (F:=K) (Dom:=Dom) 𝒮.psi:=example_exists
end Rows
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
section
variable {B W ι:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d s:ℕ} {x:ι→B} {U:ι→W→B}
  {S:Finset ι} {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {ψ:W→M} {v:M}
theorem tight_points (O:Finset W) (hS:Tr x S) (hc:(Finset.card S)≤d) (γ:M × (O→B) →ₗ[B] Fin s→B) :
    ∃ g,∀ p∈S,Agrees d x U O ψ v γ g p:=interp_points O hS hc γ
theorem tight_cost (hM:Gap B M 2) (hS:Tr x S) (hd:d≤(Finset.card S)) {φ:Vec B W} (h0:φ.1≠0)
    (hf : ∀ p∈S,Fits x U φ p):cost d x U ∅ ψ v S≤nrm d φ + ord B (defect ψ v φ) :=
  cost_le_fit hM hS hd h0 hf
theorem tight_false_claim (hM:Gap B M 2) (hS:Tr x S) {f:W→B[X]} (hf : ∀ i,(f i).natDegree≤d)
    (hU : ∀ p∈S,∀ i,U p i=(f i).eval (x p)) (v₀:M) :
    1 / (Fintype.card B:ℝ) ^ (s * ord B v₀)≤Pr fun γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin s→B =>
      ∃ g,∀ p∈S,Agrees d x U ∅ ψ (∑ i,f i • ψ i + v₀) γ g p:=false_claim hM hS hf hU v₀
theorem tight_pole (hM:Gap B M 2) (hS:Tr x S) {θ:B} {P:W→B[X]} (hP : ∀ i,(P i).natDegree≤d + 1)
    (hθ : ∀ p∈S,x p≠θ) (hU : ∀ p∈S,∀ i,U p i=(P i).eval (x p) / (x p - θ))
    (hv:(X - C θ:B[X]) • v = ∑ i,P i • ψ i) :
    1 / (Fintype.card B:ℝ) ^ s≤Pr fun γ:M × ((∅ : Finset W)→B) →ₗ[B] Fin s→B =>
      ∃ g,∀ p∈S,Agrees d x U ∅ ψ v γ g p:=pole hM hS hP hθ hU hv
theorem tight_length {R:Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    [Finite R] (hR:Gap B R 2) (ψ:W→R) {As:ℕ} (F:Finset (W→B[X])) (hF:Nat.card R < (Finset.card F))
    (h : ∀ f∈F,(∀ i,(f i).natDegree≤d) ∧ ∃ S,Tr x S∧(Finset.card S)=As ∧ ∀ p∈S,∀ i,U p i=(f i).eval (x p)) :
    ∃ v:R,∃ f₁∈F,∃ f₂∈F,f₁≠f₂ ∧ ∀ f∈({f₁,f₂}:Set (W→B[X])),Gap B M 2 → ∀ ψ':W→M,
      ∀ γ:(R × M) × ((∅ : Finset W)→B) →ₗ[B] Fin s→B,∃ g S,Tr x S∧(Finset.card S)=As ∧
        ∀ p∈S,Fits x U (1,f) p∧Agrees d x U ∅ (fun i => (ψ i,ψ' i)) (v,∑ i,f i • ψ' i) γ g p :=
  long_list hR ψ F hF h
end
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr IsGenerator Proto LastRound)
section
variable {B K W ι Ω:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  [Fintype Ω] {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)] {n d s r r₀ As c c':ℕ}
theorem main_theorem_example (Dom:Finset B) (U:Dom→W→B) (hB:Fintype.card B=2 ^ 32)
    (hn:(Finset.card Dom)=230685) (hK:finrank B K=242) :
    Pr (fun o:gens B K × (W→K) => ¬ ∀ v:K,∃ φs,∀ (M:B[X]) [Finite (AdjoinRoot M)],
      (∀ p,Irreducible p→p∣M→4≤p.natDegree) → ∀ ψ' v',
      Pr (fun γ:K × AdjoinRoot M →ₗ[B] Fin 2→B => ¬ Finds 414 U o.1.1 o.2 v ψ' v' 729 70 4 φs γ) ≤
        1 / 2 ^ 128)≤1 / 2 ^ 128:=main_ex Dom U hB hn hK
theorem honest_is_named {R R':Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    [Finite R] [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
    (hR:Gap B R 2) (hR':Gap B R' 2) {x:ι→B} {ψ:W→R} {ψ':W→R'} {f:W→B[X]}
    (hf : ∀ i,(f i).degree < (d + 1:ℕ)) {S:Finset ι} (hS:Tr x S) (hd:d < (Finset.card S)) {φs:Option (Vec B W)}
    (hφ : ∀ φ∈φs,IsFrac φ)
    (h:Pr (fun γ:(R × R') × ((∅ : Finset W)→B) →ₗ[B] Fin s→B => ¬ Found d x (fun p i => (f i).eval (x p))
      (Finset.card S) r r₀ ∅ ψ (∑ i,f i • ψ i) ψ' (∑ i,f i • ψ' i) φs γ) < 1):φs=some (1,f) :=
  honest_name hR hR' hf hS hd hφ h
theorem general_sample_names_masked_form (x:ι→B) (U:ι→W→B) (O:Finset W) (ψ : ∀ o,W→R o) {ε' ε'' cap ω:ℝ}
    {col sp:ℕ→ℝ} {j:ℕ→ℕ} (hn:Fintype.card ι≤n)
    (hnQ:n≤Fintype.card B ^ s) (hA:d + 1 + r≤As) (hc:2≤c) (hc':2≤c') (hgap : ∀ o,Gap B (R o) c)
    (h1:0 < ε') (h2:0 < ε'') (h3:ε'≤cap) (h4:cap≤w0 (Fintype.card B) n s)
    (hω:(ω=omega (Fintype.card B) n s c cap∧ω≤1)∨(ω=0∧r < c))
    (hcol : ∀ db,Col B ψ db ω (col db))
    (hsp : ∀ ν∈costs d As r,ν + 2≤j ν∧d + j ν≤As∧Sp d x U ψ (j ν) ν (sp ν)) :
    NamesM d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') :=
  general_sample_names_masked O hn hA hc hc' hgap h1 h2 h3 (hω.elim (fun h => h.1 ▸ omega_nonneg (h1.trans_le h3)) fun h => h.1.ge)
    (hω.elim And.right fun h => h.1.trans_le zero_le_one)
    (hω.elim (fun h => .inr ⟨hnQ,h4,h.1 ▸ (omega_spec Fintype.card_pos (by omega) (h1.trans_le h3)).ge⟩)
      fun h => .inl h.2) (fun _ _ _ _ => hcol _) hsp
theorem row_long_masks {x:ι→B} {U:ι→W→B} {ρ:Row} (h:ρ.Holds) (hQ:Fintype.card B=ρ.Q)
    (hn:Fintype.card ι≤ρ.n) (O:Finset W) (hK:finrank B K=ρ.c) {c₀:ℕ} (hl:ρ.law = .long c₀)
    {Ψ:Type} [Fintype Ψ] {ψ:Ψ→W→K}
    (hδ : ∀ b:W→K,b≠0→Pr (fun y => ∑ i,b i * ψ y i=0)≤c₀ / Fintype.card K) :
    NamesM (R:=fun o:K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ):=Row.longM h hQ hn O hl hK hδ
theorem compiled_knowledge_masked_form {Out St Wit Or Qs:Type} [Fintype Qs] {Dom:Finset B}
    {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
    [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)] {O:Finset W} {ψ : ∀ o,W→R o} {E:Ends W R'}
    {π : ∀ o,R o→St→Proto Out} {ε₁ εγ εq:ℝ≥0} {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop}
    {pts:Qs→Set Dom} {x:Or→ι→B} {U:Or→ι→W→B} (γO:Out→(O→B) →ₗ[B] Fin s→B)
    (h1 : ∀ a,NamesM d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    ((commitM d s O x U ψ E γO π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel ∧
      (commitM d s O x U ψ E γO π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts:=compiled_knowledge_masked γO h1 hgap hπ hq
end
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Query Prog Accepts descent)
section
variable {B K W Ω Out St Wit Qs Lab Ctr Str Inp:Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K]
  [Fintype W] [Fintype Ω] [Fintype Qs] [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)] {d s As n:ℕ} {E:Ends W R'} {ε₁ εγ εγ₂ εq:ℝ≥0} {ε:ℝ}
  {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom} (path:Dom→List Bool)
  (tag:Inp→Query (W→B) Lab Str) {adv:Prog (Inp ⊕ Lab × Ctr) Lab} (hn:adv.Bound n)
include hn
theorem compiled_masked_noninteractive {O:Finset W} {ψ : ∀ o,W→R o} {γO:Out→(O→B) →ₗ[B] Fin s→B}
    {π : ∀ o,R o→St→Proto Out}
    (h:((commitM d s O (fun _:Dom→W→B => Subtype.val) id ψ E γO π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel)
    (fmt:(clearM Dom Qs d s O ψ E γO π ε₁ εγ εq).Format Str (Lab × (Ctr→Lab))) (hε:Proto.Ground ε _ fmt) :
    Pr (fun H:Inp ⊕ Lab × Ctr→Lab =>
      let log:=runX tag H adv []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w∈(tr.1 (descent log path root)).extract As Rd,Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=oracleM path tag hn h fmt hε
end
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound)
section
variable {B W ι Ω Out St Wit Or Qs:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom:Finset B}
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  {R':Out→Type} [∀ o,AddCommGroup (R' o)] [∀ o,Module B (R' o)] [∀ o,Module B[X] (R' o)]
  [∀ o,IsScalarTower B B[X] (R' o)] [∀ o,Finite (R' o)]
  {d s As r r₀ c':ℕ} {O:Finset W} {ψ : ∀ o,W→R o} {E:Ends W R'} {π : ∀ o,R o→St→Proto Out}
  {ε₁ εγ εq:ℝ≥0} {Rd:Vec B W→Option Wit} {Rel:St→Wit→Prop} {pts:Qs→Set Dom}
theorem compiled_rejecting {x:Or→ι→B} {U:Or→ι→W→B} (good:Ω→Prop)
    (h1 : ∀ a,Names (R:=fun o:{o // good o} => R o.1) d (x a) (U a) (fun o => ψ o.1) s As r r₀ c' O ε₁ εγ)
    (rej : ∀ o,¬ good o → ∀ v st,(π o v st).RBR fun o' => ¬ E.ok o') (hgap : ∀ o',Gap B (R' o') c')
    (hπ : ∀ o v st,SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq:LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel:=compiled_knowledge_rej good h1 rej hgap hπ hq
theorem masks_same_coin {x:ι→B} {U:ι→W→B} {ε₁ εγ:ℝ} (h:NamesM d x U ψ s As r r₀ c' O ε₁ εγ)
    {Γ:Type} [Fintype Γ] (γO:Γ→(O→B) →ₗ[B] Fin s→B) :
    Pr (fun o => ¬ ∀ v:R o,∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
      ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
        Gap B R' c' → ∀ (ψ':W→R') (v':R'),
        Pr (fun γ:Γ × (R o × R' →ₗ[B] Fin s→B) => ¬ ∀ (g:Fin s→degreeLT B d) (S:Finset ι),Tr x S →
          (Finset.card S)=As→(∀ p∈S,Agrees d x U O (fun i => (ψ o i,ψ' i)) (v,v') (γ.2.coprod (γO γ.1)) g p) →
          ∃ φ∈φs,(nrm d φ≤r₀∧nrm d φ + #{p∈S | ¬ Fits x U φ p}≤r)∧defect ψ' v' φ=0 ∧
            NS d x U ∅ (fun i => (ψ o i,ψ' i)) (v,v') S ≠ ⊥ ∧
            ∀ χ∈NS d x U ∅ (fun i => (ψ o i,ψ' i)) (v,v') S,∃ f:B[X],χ=f • φ)≤εγ)≤ε₁:=same_coin h γO
end
end ProjQuotientTest
end
end
