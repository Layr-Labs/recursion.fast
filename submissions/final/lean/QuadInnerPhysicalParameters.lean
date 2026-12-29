import QuadECSectionRestrict
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import QuadECNormalize
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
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
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas
import QuadTaskMarkHistory

-- QuadECSectionBoxes.lean
section
section SourceQuadECSectionField
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Descent
open Polynomial
variable {K:Type} [Field K] [IsAlgClosed K]
theorem missing [Fintype H] [CharP H 2] : ∃ c:H,∀ x:H,x^2+x≠c:=by
  by_contra! h
  let f:H→H:=fun x => x^2+x
  have hi:=((Fintype.bijective_iff_surjective_and_card f).mpr ⟨h,rfl⟩).1
  exact zero_ne_one (hi (show f 0=f 1 by simp [f,twice]))
theorem quadratic [Fintype H] [CharP H 2] [Algebra H K] :
    ∃ B:IntermediateField H K,FiniteDimensional H B∧Module.finrank H B=2:=by
  obtain ⟨c,hc⟩:=missing (H:=H)
  let p:H[X]:=X^2 + (X-C c)
  have hh:(X-C c).natDegree < (X^2:H[X]).natDegree:=by simp
  have hm:p.Monic:=(monic_X_pow 2).add_of_left (degree_lt_degree hh)
  have hd:p.natDegree=2:=by unfold p; rw [natDegree_add_eq_left_of_natDegree_lt hh]; simp
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_aeval_eq_zero K p
    (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hi:IsIntegral H x:=⟨p,hm,hx⟩
  have hn:x∉(algebraMap H K).range:=by
    rintro ⟨y,rfl⟩
    apply hc y
    apply (algebraMap H K).injective
    simpa only [p,_root_.map_add,_root_.map_sub,_root_.map_pow,aeval_X,aeval_C,
      ← add_sub_assoc,sub_eq_zero] using hx
  have hb:=natDegree_le_of_dvd (minpoly.dvd H x hx) hm.ne_zero
  refine ⟨IntermediateField.adjoin H {x},IntermediateField.adjoin.finiteDimensional hi,?_⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact le_antisymm (hb.trans_eq hd) ((minpoly.two_le_natDegree_iff hi).mpr hn)
theorem square [Fintype H] [CharP H 2] (j:H →+* K) :
    ∃ (E:Type) (_:Field E) (_:Fintype E) (_:CharP E 2)
        (i:H →+* E) (e:E →+* K),e.comp i=j ∧
      Fintype.card E=Fintype.card H * Fintype.card H:=by
  let:Algebra H K:=j.toAlgebra
  obtain ⟨B,hb,hd⟩:=quadratic (H:=H) (K:=K)
  let:Finite B:=Module.finite_of_finite H
  let:Fintype B:=Fintype.ofFinite B
  let i:=algebraMap H B
  let e:=algebraMap B K
  refine ⟨B,inferInstance,inferInstance,CharP.of_ringHom_of_ne_zero i 2 (by decide),i,e,?_,?_⟩
  · ext x
    rfl
  · rw [Module.card_fintype (Module.finBasis H B),Fintype.card_fin,hd,pow_two]
variable [Fintype H] [CharP H 2]
theorem enlarge (j:H →+* K) (hq:Fintype.card H=2^32) [Algebra H K]
    [Algebra.IsAlgebraic H K] (hj:j=algebraMap H K) (S:Finset (Tuple K k)) :
    ∃ (E:Type) (_:Field E) (_:Fintype E) (_:CharP E 2)
      (i:H →+* E) (e:E →+* K) (n:Nat),e.comp i=j∧available e S ∧
        Fintype.card E=2^n * 2^n∧57≤n∧32∣n:=by
  subst j
  let f:=fun z : ↥S × Variable k => z.1.val z.2.1 z.2.2
  let B:=IntermediateField.adjoin H (Set.range f)
  let:FiniteDimensional H B:=IntermediateField.finiteDimensional_adjoin
    (S:=Set.range f) (fun _ _ => Algebra.IsAlgebraic.isIntegral.isIntegral _)
  let:Finite B:=Module.finite_of_finite H
  let:Fintype B:=Fintype.ofFinite B
  let i₀:=algebraMap H B
  let e₀:=algebraMap B K
  let:CharP B 2:=CharP.of_ringHom_of_ne_zero i₀ 2 (by decide)
  obtain ⟨E₁,f₁,t₁,c₁,i₁,e₁,h₁,hs₁⟩:=square e₀
  obtain ⟨E₂,f₂,t₂,c₂,i₂,e₂,h₂,hs₂⟩:=square e₁
  let d:=Module.finrank H B
  have hd:0 < d:=Module.finrank_pos
  have hm (x:B):e₂ (i₂ (i₁ x))=e₀ x:=by
    rw [← RingHom.comp_apply,h₂,← RingHom.comp_apply,h₁]
  refine ⟨E₂,f₂,t₂,c₂,i₂.comp (i₁.comp i₀),e₂,32*d*2,?_,?_,?_,by omega,?_⟩
  · exact RingHom.ext fun x => hm (i₀ x)
  · intro x hx
    have hmem (l:Fin k) (r:Fin 65536):x l r∈B :=
      IntermediateField.subset_adjoin H (Set.range f) ⟨(⟨x,hx⟩,l,r),rfl⟩
    exact ⟨fun l r => i₂ (i₁ ⟨x l r,hmem l r⟩),funext fun l => funext fun r =>
      hm ⟨x l r,hmem l r⟩⟩
  · rw [hs₂,hs₁,Module.card_fintype (Module.finBasis H B),Fintype.card_fin,hq,pow_mul,
      pow_mul (2:Nat) 32 d,pow_two]
  · exact dvd_mul_of_dvd_left (dvd_mul_right 32 d) 2
end Descent
end SectionCuts
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECSectionField
section SourceQuadECWeierstrass
namespace Quad.Tasks.OuterSetup.Geometry.EC.Binary
open WeierstrassCurve Affine
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E:Type} [Field E]
def model (b:E):WeierstrassCurve.Affine E:=⟨1,0,0,0,b⟩
abbrev Group (b:E):=(model b).Point
def abscissa {b:E}:Group b→E
  | .zero => 0
  | .some x _ _ => x
def ordinate {b:E}:Group b→E
  | .zero => 0
  | .some _ y _ => y
abbrev finiteGroup [Fintype E] (b:E):Fintype (Group b) :=
  Fintype.ofEquiv (Option {p:E × E // (model b).Nonsingular p.1 p.2})
    (nonsingularPointEquiv (model b)).symm
theorem equation (b x y:E):(model b).Equation x y↔onCurve b x y:=by
  simp [equation_iff,model,onCurve]
variable [CharP E 2]
theorem regular (b x y:E) (hb:b≠0) (h:onCurve b x y) :
    (model b).Nonsingular x y:=by
  rw [nonsingular_iff',equation]
  refine ⟨h,?_⟩
  by_cases hx:x=0
  · subst x
    have hy:y≠0:=by
      intro he
      rw [he] at h
      exact hb (by simpa [onCurve] using h.symm)
    exact Or.inl (by simpa [model] using hy)
  · exact Or.inr (by simpa [model,twice_zero] using hx)
theorem neg_y (b x y:E):(model b).negY x y=y+x:=by
  simp [negY,model,CharTwo.sub_eq_add,CharTwo.neg_eq]
theorem sum_x (b x t l:E):(model b).addX x t l=l^2 + l + x + t:=by
  simp [addX,model,CharTwo.sub_eq_add]
def coordinates (b:E):Curve (Group b) b where
  x:=abscissa
  y:=ordinate
  curve:=by
    rintro (_|⟨x,y,h⟩) ha
    · exact False.elim (ha rfl)
    · exact (equation _ _ _).mp h.1
  inj:=by
    rintro (_|⟨x,y,h⟩) (_|⟨t,z,g⟩) ha hb hx hy
    · exact False.elim (ha rfl)
    · exact False.elim (ha rfl)
    · exact False.elim (hb rfl)
    · change x=t at hx
      change y=z at hy
      subst t; subst z; rfl
  neg:=by
    rintro (_|⟨x,y,h⟩) ha
    · exact False.elim (ha rfl)
    · rw [Point.neg_some]
      exact ⟨rfl,neg_y b x y⟩
  add:=by
    rintro (_|⟨x,y,h⟩) (_|⟨t,z,g⟩) ha hb hx
    · exact False.elim (ha rfl)
    · exact False.elim (ha rfl)
    · exact False.elim (hb rfl)
    · change x≠t at hx
      rw [Point.add_of_X_ne hx,abscissa,slope_of_X_ne hx,sum_x]
      simp only [chord,abscissa,ordinate,CharTwo.sub_eq_add]
theorem coordinates_complete {b:E} (hb:b≠0):(coordinates b).complete:=by
  intro x y h
  have hn:=regular b x y hb h
  exact ⟨.some x y hn,Point.some_ne_zero hn,rfl,rfl⟩
theorem coordinates_tangent (b:E):(coordinates b).tangent:=by
  rintro (_|⟨x,y,h⟩) ha hx
  · exact False.elim (ha rfl)
  change x≠0 at hx
  have hy:y≠(model b).negY x y:=by
    rw [neg_y]
    exact fun he => hx (add_left_cancel (he.symm.trans (add_zero _).symm))
  have h₃:(3:E)=1:=by rw [show (3:E)=2+1 by norm_num,twice_zero,zero_add]
  have hl:(model b).slope x x y y=(x^2+y)/x:=by
    rw [slope_of_Y_ne rfl hy,neg_y,CharTwo.sub_eq_add y,← add_assoc,twice,zero_add]
    simp [model,CharTwo.sub_eq_add,h₃]
  rw [Point.add_self_of_Y_ne hy]
  change x^2 * (model b).addX x x _=x^4 + b
  rw [sum_x,hl,add_assoc _ x x,twice,add_zero]
  exact tangent_eq ((equation _ _ _).mp h.1) hx
end
end Quad.Tasks.OuterSetup.Geometry.EC.Binary
end SourceQuadECWeierstrass
section SourceQuadECEmbedding
namespace Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H E G A:Type} [Field H] [Field E] [AddCommGroup G] [AddCommGroup A]
variable {β:H} {P:G} {T:A}
namespace Curve
variable (D:Curve G β) (e:H →+* E) (C:Curve A (e β))
theorem order_transfer (h:FullOrder P) (ht:D.tangent) (ht':C.tangent)
    (hn:T≠0) (he:C.x T=e (D.x P)):FullOrder T:=by
  have hh (n:Nat) (hn':n≤31) :
      (2^n:Nat) • T≠0∧C.x ((2^n:Nat) • T)=e (D.x ((2^n:Nat) • P)):=by
    induction n with
    | zero =>
      rw [pow_zero,one_smul,one_smul]
      exact ⟨hn,he⟩
    | succ n ih =>
      obtain ⟨ha,hx⟩:=ih (by omega)
      have h₁:(2^(n+1):Nat) • P≠0 :=
        h.finite (by positivity) ((Nat.pow_le_pow_right (by decide:0 < 2) hn').trans_lt (by decide))
      rw [pow_succ,mul_nsmul,two_smul] at h₁
      have h₂:(2^n:Nat) • P≠0:=fun hz => h₁ (by rw [hz,zero_add])
      have h₃:D.x ((2^n:Nat) • P)≠0:=fun hz => h₁ (D.double_zero _ h₂ hz)
      have h₄:C.x ((2^n:Nat) • T)≠0:=by rw [hx]; exact (map_ne_zero e).mpr h₃
      rw [pow_succ,mul_nsmul,mul_nsmul,two_smul,two_smul]
      refine ⟨fun hz => h₄ (C.torsion _ ha hz),?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 h₄)
      rw [ht' _ ha h₄,hx,← map_pow,← map_pow,← map_add,← map_mul,ht _ h₂ h₃]
  obtain ⟨hs,hx⟩:=hh 31 (by decide)
  have h₀:D.x ((2^31:Nat) • P)=0:=by
    apply D.torsion _ h.half
    rw [← add_nsmul]
    exact h.full
  rw [h₀,map_zero] at hx
  have hz:=C.double_zero _ hs hx
  rw [← add_nsmul] at hz
  exact ⟨hz,hs⟩
theorem extend_point [CharP E 2] (h:FullOrder P) (ht:D.tangent) (hb:β≠0) :
    ∃ T:Binary.Group (e β),FullOrder T ∧
      (Binary.coordinates (e β)).x T=e (D.x P) ∧
      (Binary.coordinates (e β)).y T=e (D.y P):=by
  have hc:onCurve (e β) (e (D.x P)) (e (D.y P)):=by
    unfold onCurve
    rw [← map_pow,← map_mul,← map_add,← map_pow,← map_add]
    exact congrArg e (D.curve _ h.ne_zero)
  obtain ⟨T,hn,hx,hy⟩:=Binary.coordinates_complete ((map_ne_zero e).mpr hb) _ _ hc
  exact ⟨T,D.order_transfer e _ h ht (Binary.coordinates_tangent _) hn hx,hx,hy⟩
theorem extend_group [Fintype H] [CharP E 2] [Fintype E]
    (h:FullOrder P) (ht:D.tangent) (hb:β≠0) (hH:Fintype.card H=2^32)
    {n:Nat} (hn:57≤n) (hd:32∣n) (hE:Fintype.card E=2^n * 2^n) :
    ∃ (A:Type) (_:AddCommGroup A) (_:Fintype A) (C:Curve A (e β)) (T:A),
      FullOrder T∧C.tangent∧C.x T=e (D.x P)∧2^57≤Fintype.card A:=by
  let:=Binary.finiteGroup (e β)
  obtain ⟨T,hT,hx,_⟩:=D.extend_point e h ht hb
  exact ⟨_,inferInstance,inferInstance,Binary.coordinates _,T,hT,Binary.coordinates_tangent _,hx,
    (Binary.coordinates _).card_lower (Binary.coordinates_complete ((map_ne_zero e).mpr hb))
      hn hE (fixed_beta hH e β hd)⟩
end Curve
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECEmbedding
section SourceQuadECSectionAffine
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
open Descent Growth
variable {K G:Type} [Field K] [CharP K 2] [IsAlgClosed K]
def Charts (j:H →+* K) (k:Nat):Prop :=
  ∃ (A:Type) (_:Fintype A) (D:Data A) (L:Components k j D),
    ∀ c,(∃ x∈L.U c,LinearIndependent K x) ∧
      ∃ (a:Axis k) (t:Fin (D.dim c)→Variable k),dense (L.U c) (D.dim c) a t
def Affine (H:Type) [Field H] [CharP H 2]:Prop :=
  ∀ k,2≤k→k≤38→Charts (algebraMap H (AlgebraicClosure H)) k
variable [Fintype H] [DecidableEq H] [CharP H 2]
variable [AddCommGroup G] {β:H} {P:OuterEnd.Domain H} {p:G}
variable (C:Curve G β) (ho:FullOrder p) (ht:C.tangent) (hb:β≠0)
variable (hq:Fintype.card H=2^32) (hs : ∀ j,P.point j=C.x (site j • p))
include ho ht hb hq hs in
theorem sections_of_charts [Algebra H K] [Algebra.IsAlgebraic H K]
    (hk:k≤38) (hp:0 < k) (ha:Charts (algebraMap H K) k)
    (B:BasisRows H k) (f:Row→State) :
    ∃ (E A:Type) (_:Field E) (_:Fintype E) (i:H →+* E)
      (Q:OuterEnd.Domain E) (W:Series Q hk) (D:Data A),
        W.zeroBound∧Nonempty (Sections P B f i W D):=by
  let j:=algebraMap H K
  obtain ⟨A,fa,D,L,hl⟩:=ha
  have hm (c:A):meets (ground j k) (L.U c) (D.dim c):=by
    obtain ⟨hx,a,t,h⟩:=hl c
    exact projective _ _ h hx
  obtain ⟨S,hS⟩:=simultaneous L _ hm
  obtain ⟨E,fE,tE,cE,i,e,n,he,hs',hE,hn,hd⟩:=enlarge j hq rfl S
  obtain ⟨V,fV,tV,R,q,hr,ht',hx,hV⟩:=C.extend_group i ho ht hb hq hn hd hE
  have htransfer:=C.transfer ho i R hr ht ht' hx
  have hv (u:Row):(Domain.extend P i).point u=R.x (site u • q):=by
    change i (P.point u)=_
    rw [hs,htransfer (site u) (by unfold site; omega) (by unfold site; omega)]
  let O:=C.orbit ho hs
  let O':=R.orbit hr hv
  have hg:compatible e (O'.series hk hp) (ground j k) :=
    series_compatible i O O' rfl htransfer hk hp e j he
  obtain ⟨M,hM⟩:=hS i e he hs' (O'.series hk hp) rfl hg
  exact ⟨E,A,fE,tE,i,Domain.extend P i,O'.series hk hp,D,R.zero_bound hr hv hV hk hp,
    M.sections P B f (Domain.value P i) _ hp (fun _ => rfl) hM⟩
include ho ht hb hq hs in
theorem hasSections_of_affine (ha:Affine H):hasSections P:=by
  intro k h₂ hk B f _ _
  exact sections_of_charts (K:=AlgebraicClosure H) C ho ht hb hq hs hk (by omega) (ha k h₂ hk) B f
include ho ht hb hq hs in
theorem estimate_of_affine (ha:Affine H):estimate P :=
  estimate_of_sections hq (hasSections_of_affine C ho ht hb hq hs ha)
end SectionCuts
end
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECSectionAffine
section SourceQuadECSectionBinomial
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
def vol (d n:Nat):=(n+d).choose d
def edge (d n:Nat):=if d=0 then 0 else vol (d-1) n
theorem vol_pos (d n:Nat):0 < vol d n:=Nat.choose_pos (by omega)
theorem vol_mono {a b:Nat} (h:a≤b) (n:Nat):vol a n≤vol b n:=by
  unfold vol
  rw [← Nat.choose_symm (by omega:a≤n+a),← Nat.choose_symm (by omega:b≤n+b),
    Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact Nat.choose_le_choose _ (by omega)
theorem edge_mono {a b n m:Nat} (h:a≤b) (h':n≤m):edge a n≤edge b m:=by
  unfold edge
  split
  · exact Nat.zero_le _
  rw [ite_eq_right (show b≠0 by omega)]
  exact (vol_mono (by omega:a-1≤b-1) n).trans
    (Nat.choose_le_choose _ (Nat.add_le_add_right h' _))
theorem next (d n:Nat):vol d (n+1)=vol d n + edge d (n+1):=by
  cases d with
  | zero => simp [vol,edge]
  | succ d =>
    simp only [edge,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,vol]
    rw [show n+1+d.succ=(n+d+1).succ by omega,Nat.choose_succ_succ,add_comm,
      show n+1+d=n+d+1 by omega]
    rfl
theorem shifted (d n w:Nat) :
    vol d n≤vol d (n-w) + w * edge d n:=by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.succ_mul]
    by_cases hw:w < n
    · have he:n-w=(n-(w+1))+1:=by omega
      rw [he,next] at ih
      have:=edge_mono (le_refl d) (by omega:n-(w+1)+1≤n)
      omega
    · rw [show n-(w+1)=n-w by omega]
      omega
theorem product (d n:Nat):vol d n * d=edge d n * (n+d):=by
  cases d with
  | zero => simp [edge]
  | succ d =>
    simp only [edge,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,vol]
    rw [Nat.choose_succ_right_eq,show n+d.succ=n+d+1 by omega]
    exact (Nat.choose_mul_succ_eq _ _).symm
theorem negligible (d n c:Nat) (hn:c*d < n):c*edge d n < vol d n:=by
  by_cases hd:d=0
  · subst d
    simpa only [edge,ite_true,mul_zero] using vol_pos 0 n
  apply Nat.lt_of_mul_lt_mul_right (a:=d)
  rw [product,mul_right_comm]
  have hp:0 < edge d n:=by rw [edge,ite_eq_right hd]; exact vol_pos _ _
  rw [mul_comm (edge d n)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hp
theorem compare_leading {a b d n c:Nat} (hn:c*d < n)
    (h:a * vol d n≤b * vol d n + c * edge d n):a≤b:=by
  by_contra! ha
  have he:=Nat.mul_le_mul_right (vol d n) ha
  rw [Nat.succ_mul] at he
  have:=negligible d n c hn
  omega
structure Profile where
  cells:Type
  [finite:Fintype cells]
  dim:cells→Nat
  cost:cells→Nat
attribute [instance] Profile.finite
namespace Profile
variable (P:Profile)
def size (n:Nat) := ∑ z:P.cells,vol (P.dim z) (n-P.cost z)
def weight := ∑ z:P.cells,P.cost z
def degree (d:Nat) := ∑ z:P.cells,if P.dim z=d then 1 else 0
def represents (H:Nat→Nat) (d:Nat) :=
  (∀ z,P.dim z≤d) ∧ ∀ n≥P.weight,H n=P.size n
theorem lower (d n s:Nat) :
    P.degree d * vol d n≤P.size (n-s) + (Fintype.card P.cells * s + P.weight) * edge d n:=by
  have he:Fintype.card P.cells * s + P.weight = ∑ z:P.cells,(s + P.cost z):=by
    rw [weight,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  rw [he,degree,size,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  split
  · rename_i hz
    rw [hz,one_mul,Nat.sub_sub]
    exact shifted _ _ _
  · rw [zero_mul]
    exact Nat.zero_le _
theorem upper {d:Nat} (hd : ∀ z,P.dim z≤d+1) (n e:Nat) :
    P.size n≤P.size (n-e) + P.degree (d+1) * e * vol d n +
      Fintype.card P.cells * e * edge d n:=by
  rw [size,size,degree,sum_mul,sum_mul,← sum_add_distrib,
    show Fintype.card P.cells * e = ∑ _:P.cells,e by rw [sum_const,card_univ,smul_eq_mul],
    sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have h:=shifted (P.dim z) (n-P.cost z) e
  rw [show n - e - P.cost z=n-P.cost z-e by omega]
  split
  · rename_i hz
    rw [one_mul]
    have ht:edge (P.dim z) (n-P.cost z)≤vol d n:=by
      have:=edge_mono (hd z) (show n-P.cost z≤n by omega)
      simpa only [edge,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] using this
    have:=Nat.mul_le_mul_left e ht
    omega
  · have hh:P.dim z≤d:=by have:=hd z; omega
    have ht:=Nat.mul_le_mul_left e (edge_mono hh (show n-P.cost z≤n by omega))
    rw [zero_mul,zero_mul,add_zero]
    omega
end Profile
end
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionBinomial
section SourceQuadECSectionLeading
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Profile
variable {I:Type} [Fintype I] {P:Profile} {Q:I→Profile}
variable {F:Nat→Nat} {G:I→Nat→Nat} {d:Nat}
theorem positive (h:P.represents F 0) (hf : ∀ n,0 < F n):1≤P.degree 0:=by
  have ht:=hf P.weight
  have he (z):P.dim z=0:=Nat.eq_zero_of_le_zero (h.1 z)
  rw [h.2 _ le_rfl] at ht
  change 0 < P.degree 0
  simpa only [size,degree,he,vol,ite_true,Nat.choose_zero_right] using ht
theorem bezout (hp:P.represents F (d+1)) (hq : ∀ i,(Q i).represents (G i) d)
    (s e:Nat) (h : ∀ n,s≤n→e≤n→(∑ i,G i (n-s)) + F (n-e)≤F n) :
    ∑ i,(Q i).degree d≤e * P.degree (d+1):=by
  let shift := ∑ i,(Fintype.card (Q i).cells * s + (Q i).weight)
  let err:=Fintype.card P.cells * e + shift
  let W := ∑ i,(Q i).weight
  let n:=err * d + e + s + P.weight + W + 1
  have h₁:s≤n:=by unfold n; omega
  have h₂:e≤n:=by unfold n; omega
  have h₃:P.weight≤n-e:=by unfold n; omega
  have h₄ (i:I):(Q i).weight≤n-s:=by
    have ht:(Q i).weight≤W:=single_le_sum (f:=fun a => (Q a).weight) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold n
    omega
  have hl:(∑ i,(Q i).degree d) * vol d n≤(∑ i,G i (n-s)) + shift * edge d n:=by
    unfold shift
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [(hq i).2 _ (h₄ i)]
    exact (Q i).lower _ _ _
  have hu:=P.upper hp.1 n e
  rw [← hp.2 _ (h₃.trans (Nat.sub_le n e)),← hp.2 _ h₃,mul_comm (P.degree (d+1))] at hu
  have hz:=h n h₁ h₂
  apply compare_leading (d:=d) (n:=n) (c:=err) (by unfold n; omega)
  unfold err
  rw [add_mul]
  omega
end Profile
end
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionLeading
section SourceQuadECSectionBoxes
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Boxes
variable {I:Type} [Fintype I]
abbrev Simplex (I:Type) [Fintype I] (n:Nat):={x:I→Nat // ∑ i,x i≤n}
def slack (I:Type) [Fintype I] (n:Nat) :
    Simplex I n ≃ {x:Option I→Nat // ∑ i,x i=n} where
  toFun x:=⟨fun i => i.elim (n - ∑ j,x.val j) x.val,by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel x.property⟩
  invFun y:=⟨fun i => y.val (some i),by
    have h:=y.property
    rw [Fintype.sum_option] at h
    change (∑ i,y.val (some i))≤n
    omega⟩
  left_inv _:=rfl
  right_inv y:=by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have h:=y.property
      rw [Fintype.sum_option] at h
      change n - (∑ i,y.val (some i))=y.val none
      omega
    | some => rfl
def simplexEquiv (I:Type) [Fintype I] (n:Nat) :
    Simplex I n ≃ Sym (Option I) n :=
  (slack I n).trans (Sym.equivNatSumOfFintype _ _).symm
theorem simplex_finite (I:Type) [Fintype I] (n:Nat):Finite (Simplex I n) :=
  Finite.of_equiv _ (simplexEquiv I n).symm
theorem simplex_card (I:Type) [Fintype I] (n:Nat) :
    Nat.card (Simplex I n)=vol (Fintype.card I) n:=by
  rw [Nat.card_congr (simplexEquiv I n),Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,
    Fintype.card_option,show Fintype.card I + 1+n-1=n+Fintype.card I by omega,
    Nat.choose_symm_add,vol]
variable {m:Nat}
abbrev Box (I:Type) (m:Nat):=I→Fin (m+1)
def clip (m:Nat) (x:I→Nat):Box I m :=
  fun i => ⟨min (x i) m,Nat.lt_succ_of_le (min_le_right _ _)⟩
def corner (z:Box I m):=fun i => (z i).val
def threshold (A:Set (I→Nat)) (m:Nat) :=
  ∀ x,x∈A↔corner (clip m x)∈A
theorem threshold_exists (A:Set (I→Nat)) (ha:IsLowerSet A) :
    ∃ m,threshold A m:=by
  let T:={z | Minimal (fun x => x∈Aᶜ) z}
  have ant:IsAntichain (· ≤ ·) T:=by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  have ht:=ant.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE T)
  let m := ∑ y∈ht.toFinset,∑ i,y i
  refine ⟨m,fun x => ⟨fun hx => ha (show corner (clip m x)≤x from
    fun i => min_le_left _ _) hx,?_⟩⟩
  intro hc
  by_contra hn
  obtain ⟨y,hy,hm⟩:=(Set.isPWO_of_wellQuasiOrderedLE Aᶜ).exists_le_minimal
    (show x∈Aᶜ from hn)
  apply hm.1
  apply ha _ hc
  intro i
  have h₁:y i ≤ ∑ j,y j:=single_le_sum (f:=y) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have h₂:(∑ j,y j)≤m:=single_le_sum (f:=fun z => ∑ j,z j)
    (fun _ _ => Nat.zero_le _) (ht.mem_toFinset.mpr hm)
  exact le_min (hy i) (h₁.trans h₂)
abbrev Active (z:Box I m):={i // (z i).val=m}
def cost (z:Box I m) := ∑ i,(z i).val
def inflate (z:Box I m) (u:Active z→Nat):I→Nat :=
  fun i => (z i).val + if h:(z i).val=m then u ⟨i,h⟩ else 0
omit [Fintype I] in
theorem inflate_active (z:Box I m) (u:Active z→Nat) (i:Active z) :
    inflate z u i.val=m + u i:=by
  rw [inflate,dite_eq_left i.property]
  exact congrArg (· + u i) i.property
omit [Fintype I] in
theorem clip_inflate (z:Box I m) (u:Active z→Nat):clip m (inflate z u)=z:=by
  funext i
  apply Fin.ext
  by_cases h:(z i).val=m
  · simp [clip,inflate,h]
  · simp [clip,inflate,h,min_eq_left (Nat.le_of_lt_succ (z i).isLt)]
omit [Fintype I] in
theorem inflate_injective (z:Box I m):Function.Injective (inflate z):=by
  intro u v h
  funext i
  have he:=congrFun h i.val
  rw [inflate_active,inflate_active] at he
  exact Nat.add_left_cancel he
theorem inflate_sum (z:Box I m) (u:Active z→Nat) :
    (∑ i,inflate z u i)=cost z + ∑ i,u i:=by
  let f:=fun i => if h:(z i).val=m then u ⟨i,h⟩ else 0
  change (∑ i,((z i).val + f i))=_
  rw [sum_add_distrib,← Fintype.sum_subtype_add_sum_subtype (fun i => (z i).val=m) f]
  have he (i:Active z):f i.val=u i:=dite_eq_left i.property
  have hz (i:{i // ¬ (z i).val=m}):f i.val=0:=dite_eq_right i.property
  simp only [he,hz,sum_const_zero,add_zero,cost]
omit [Fintype I] in
theorem exists_inflate (x:I→Nat) :
    ∃ u,inflate (clip m x) u=x:=by
  refine ⟨fun i => x i.val - m,?_⟩
  funext i
  unfold inflate
  split <;> simp only [clip] at * <;> omega
end Boxes
end
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionBoxes
end

-- QuadECSectionPositive.lean
section
section SourceQuadECSectionTiling
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionTiling
section SourceQuadECBases
namespace Quad.Tasks.OuterSetup.Geometry.EC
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
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECBases
section SourceQuadPurityDimension
namespace Quad.Purity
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
end Quad.Purity
end SourceQuadPurityDimension
section SourceQuadECIndependent
namespace Quad.Tasks.OuterSetup.Geometry.EC
open Cardinal MvPolynomial
open scoped Classical
noncomputable section
theorem dimension_and_trdeg (K R:Type) [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [Algebra.FiniteType K R] :
    ∃ d:Nat,ringKrullDim R=d∧Algebra.trdeg K R=d:=by
  obtain ⟨s,f,hi,ht⟩:=exists_integral_inj_algHom_of_fg K R
  exact ⟨s,Quad.Purity.dimension_of_finite f hi ht,normalized_trdeg f hi ht⟩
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
end Quad.Tasks.OuterSetup.Geometry.EC
end SourceQuadECIndependent
section SourceQuadECSectionStandard
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionStandard
section SourceQuadECSectionBasis
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionBasis
section SourceQuadECSectionPositive
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionPositive
end

-- QuadECPrimeDegree.lean
section
section SourceQuadPurity
namespace Quad.Purity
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
end Quad.Purity
end SourceQuadPurity
section SourceQuadECSectionSeparate
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionSeparate
section SourceQuadECSectionRelations
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionRelations
section SourceQuadECSectionCard
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionCard
section SourceQuadECOpenPoints
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
end SourceQuadECOpenPoints
section SourceQuadECDense
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
end SourceQuadECDense
section SourceQuadECPrimeDegree
noncomputable section
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
def PrimeDegree (K:Type) [Field K] (k:Nat):Prop :=
  ∃ degree:Ideal (Equation K k)→Nat,degree ⊥ = 1 ∧
    (∀ P,P.IsPrime→1≤degree P) ∧
    (∀ (P:Ideal (Equation K k)),P.IsPrime → ∀ f:Equation K k,f∉P →
      ∀ S:Finset (Ideal (Equation K k)),
      (∀ Q∈S,Q∈(P ⊔ Ideal.span {f}).minimalPrimes) →
      ∑ Q∈S,degree Q≤f.totalDegree * degree P)
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
end
end SourceQuadECPrimeDegree
end

-- QuadECPhysical.lean
section
section SourceQuadECSectionPrime
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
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
  have hd:=Quad.Purity.purity P f hf Q hq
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.Hilbert
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
theorem prime_degree (K:Type) [Field K] (k:Nat):PrimeDegree K k:=by
  let E:=Fintype.equivFin (Variable k)
  let:LinearOrder (Variable k):=LinearOrder.lift' E E.injective
  refine ⟨Hilbert.degree,Hilbert.degree_bot,?_,?_⟩
  · intro P hp
    exact Hilbert.degree_pos P
  · intro P hp f hf S hs
    exact Hilbert.prime_bound P f hf S hs
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
end SourceQuadECSectionPrime
section SourceQuadECPrimeChart
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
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
  have h:=Quad.Purity.purity P.val f hf Q.val hQ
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
end SourceQuadECPrimeChart
section SourceQuadECPrimeFamily
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.PrimeChart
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.PrimeChart
end SourceQuadECPrimeFamily
section SourceQuadECPrimeCut
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.PrimeChart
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
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts.PrimeChart
end SourceQuadECPrimeCut
section SourceQuadECAffine
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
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
    (h : ∀ k:Nat,2≤k→k≤38→PrimeDegree (AlgebraicClosure H) k):Affine H:=by
  intro k h₂ hk
  exact charts_of_prime_degree _ (by omega) (h k h₂ hk)
end
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
end SourceQuadECAffine
section SourceQuadInnerPhysicalField
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC Binary Polynomial Function
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
def polynomial:(ZMod 2)[X]:=X^64 + X^4 + X^3 + X + 1
theorem polynomial_degree:polynomial.natDegree=64:=by
  have ha:((X:(ZMod 2)[X])^64+X^4).natDegree=64 :=
    (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow,natDegree_X_pow]; decide)).trans
      (natDegree_X_pow _)
  have hb:((X:(ZMod 2)[X])^64+X^4+X^3).natDegree=64 :=
    (natDegree_add_eq_left_of_natDegree_lt (by rw [ha,natDegree_X_pow]; decide)).trans ha
  have hc:((X:(ZMod 2)[X])^64+X^4+X^3+X).natDegree=64 :=
    (natDegree_add_eq_left_of_natDegree_lt (by rw [hb,natDegree_X]; decide)).trans hb
  exact (natDegree_add_eq_left_of_natDegree_lt (p:=X^64+X^4+X^3+X) (q:=(1:(ZMod 2)[X]))
    (by rw [hc,natDegree_one]; decide)).trans hc
private theorem factor_exists : ∃ f:(ZMod 2)[X],f.Monic∧Irreducible f∧f∣polynomial :=
  polynomial.exists_monic_irreducible_factor
    (polynomial.not_isUnit_of_natDegree_pos (by rw [polynomial_degree]; decide))
def factor:=Classical.choose factor_exists
theorem factor_monic:factor.Monic:=(Classical.choose_spec factor_exists).1
theorem factor_irreducible:Irreducible factor:=(Classical.choose_spec factor_exists).2.1
theorem factor_dvd:factor∣polynomial:=(Classical.choose_spec factor_exists).2.2
instance:Fact (Irreducible factor):=⟨factor_irreducible⟩
abbrev K:=AdjoinRoot factor
def x:K:=AdjoinRoot.root factor
instance:CharP K 2 where
  cast_eq_zero_iff a:=by
    rw [← map_natCast (AdjoinRoot.of factor) a,← map_zero (AdjoinRoot.of factor),
      (AdjoinRoot.of factor).injective.eq_iff]
    exact CharP.cast_eq_zero_iff (ZMod 2) 2 a
def basis:=AdjoinRoot.powerBasis factor_monic.ne_zero
instance:Fintype K:=Fintype.ofEquiv (Fin basis.dim→ZMod 2) basis.basis.equivFun.symm.toEquiv
theorem cardinal:Fintype.card K=2^factor.natDegree:=by
  rw [Fintype.card_congr basis.basis.equivFun.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rfl
theorem modulus_zero:word x modulus=0:=by
  have he:AdjoinRoot.mk factor polynomial=0:=AdjoinRoot.mk_eq_zero.mpr factor_dvd
  rw [word_modulus]
  simpa only [polynomial,map_add,map_one,_root_.map_pow,AdjoinRoot.mk_X,x] using he
private def prefixEnd (n a:Nat) (ts:List Nat):Nat :=
  (ts.take n).getLast?.getD a

private theorem powers_prefix (n a b:Nat) (ts:List Nat) (h:powers a b ts=true) :
    powers a (prefixEnd n a ts) (ts.take n)=true := by
  induction n generalizing a ts with
  | zero => simp [prefixEnd, powers]
  | succ n ih =>
    cases ts with
    | nil => simp [prefixEnd,powers]
    | cons t ts =>
      rw [powers,Bool.and_eq_true] at h
      rw [List.take_succ_cons,powers,Bool.and_eq_true]
      refine ⟨h.1, ?_⟩
      have e : prefixEnd (n+1) a (t::ts) = prefixEnd n t ts := by
        unfold prefixEnd
        rw [List.take_succ_cons]
        cases ts.take n <;> rfl
      rw [e]
      exact ih t ts h.2

private theorem half_word : x^(2^32)=word x 0x5c62236777028505 := by
  have ht:=powers_sound modulus_zero 2 0x5c62236777028505 (basisPowers.take 32)
    (powers_prefix 32 2 2 basisPowers basis_powers)
  rw [show word x 2=x by simpa [word_one] using word_shift x 1] at ht
  exact ht

theorem half_ne:x^(2^32)≠x:=by
  have h:=half_word
  intro he
  have hn:=word_mul modulus_zero 64 (0x5c62236777028505 ^^^ 2)
    0x53cad161bf5a89c7 (by decide)
  rw [show product 64 (0x5c62236777028505 ^^^ 2) 0x53cad161bf5a89c7=1 by decide +kernel,
    word_one,word_xor,← h,he,show word x 2=x by simpa [word_one] using word_shift x 1,
    twice,zero_mul] at hn
  exact one_ne_zero hn
theorem factor_degree:factor.natDegree=64:=by
  let sq:K→K:=fun u => u^2
  have hs (j:Nat):sq^[j] x=x^(2^j):=by
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply',ih,pow_succ,pow_mul]
  have ht:IsPeriodicPt sq 64 x:=(hs 64).trans (basis_fixed modulus_zero)
  have hp:IsPeriodicPt sq factor.natDegree x :=
    (hs _).trans (by rw [← cardinal]; exact fermat x)
  obtain ⟨j,hj,hj'⟩:=(Nat.dvd_prime_pow (by decide:Nat.Prime 2) (m:=6)).mp ht.minimalPeriod_dvd
  have he:j=6:=by
    by_contra h
    have hh:minimalPeriod sq x∣32:=by rw [hj']; exact pow_dvd_pow 2 (by omega:j≤5)
    exact half_ne ((hs 32).symm.trans (isPeriodicPt_iff_minimalPeriod_dvd.mpr hh))
  have hd:=hp.minimalPeriod_dvd
  rw [hj',he] at hd
  have h0:polynomial≠0:=fun h => by have:=polynomial_degree; rw [h,natDegree_zero] at this; contradiction
  have hu:=(natDegree_le_of_dvd factor_dvd h0).trans_eq polynomial_degree
  have hp:0 < factor.natDegree:=Nat.pos_of_ne_zero (fun h => by
    have h1:1 < Fintype.card K:=Fintype.one_lt_card
    rw [cardinal,h,pow_zero] at h1
    exact (lt_irrefl _ h1))
  have hl:=Nat.le_of_dvd hp hd
  exact le_antisymm hu hl
theorem card:Fintype.card K=2^64:=by rw [cardinal,factor_degree]
theorem word_sum (d a:Nat) (ha:a < 2^d) :
    word x a = ∑ i:Fin d,if a.testBit i.val then x^i.val else 0:=by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at ha
    simp [show a=0 by omega,word_zero]
  | succ d ih =>
    have h:a >>> 1 < 2^d:=by
      rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at ha
    rw [word_step,ih _ h,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,Nat.testBit_shiftRight,pow_succ',mul_ite,mul_zero,
      Nat.add_comm 1]
def bits (n:Fin (2^64)) (i:Fin basis.dim):ZMod 2 :=
  if n.val.testBit i.val then 1 else 0
theorem expand (n:Fin (2^64)):basis.basis.equivFun.symm (bits n)=word x n.val:=by
  rw [Module.Basis.equivFun_symm_apply,word_sum basis.dim _ (by
    rw [basis,AdjoinRoot.powerBasis_dim,factor_degree]; exact n.isLt)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [PowerBasis.basis_eq_pow,bits]
  split
  · rw [one_smul]; rfl
  rw [zero_smul]
theorem word_injective:Injective (fun a:Fin (2^64) => word x a.val):=by
  intro u v h
  have hbits:bits u=bits v :=
    basis.basis.equivFun.symm.injective ((expand u).trans (h.trans (expand v).symm))
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i < basis.dim
  · have he:=congrFun hbits ⟨i,hi⟩
    simp only [bits] at he
    cases hu:u.val.testBit i <;> cases hv:v.val.testBit i <;> simp_all
  have hu:u.val < 2^i:=u.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by
    rw [basis,AdjoinRoot.powerBasis_dim,factor_degree] at hi; omega))
  have hv:v.val < 2^i:=v.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by
    rw [basis,AdjoinRoot.powerBasis_dim,factor_degree] at hi; omega))
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hv]
def val:Fin (2^64) ≃ K:=Equiv.ofBijective _ <|
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨word_injective,
    (Fintype.card_fin _).trans card.symm⟩
theorem val_word (a:Fin (2^64)):val a=word x a.val:=rfl
end
end Quad.Tasks.Inner.Physical
end SourceQuadInnerPhysicalField
section SourceQuadECPhysical
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def beta:K:=Binary.word x Binary.beta
abbrev Group:=Binary.Group beta
def curve:Curve Group beta:=Binary.coordinates beta
theorem beta_ne:beta≠0:=Binary.nonsingular modulus_zero
theorem complete:curve.complete:=Binary.coordinates_complete beta_ne
theorem tangent:curve.tangent:=Binary.coordinates_tangent beta
def base:Group:=(Binary.exists_public modulus_zero curve tangent complete).choose
theorem order:FullOrder base :=
  (Binary.exists_public modulus_zero curve tangent complete).choose_spec.1
theorem baseX:curve.x base=Binary.word x Binary.pointX :=
  (Binary.exists_public modulus_zero curve tangent complete).choose_spec.2.1
theorem baseY:curve.y base=Binary.word x Binary.pointY :=
  (Binary.exists_public modulus_zero curve tangent complete).choose_spec.2.2
variable {H:Type} [Field H] [Fintype H] [CharP H 2]
variable (e:H →+* K) (hH:Fintype.card H=2^32)
omit [CharP H 2] in
include hH in
theorem descends (a:K) (h:a^(2^32)=a) : ∃ b,e b=a :=
  fixed_preimage e a (by rwa [hH])
def groundBeta (hH:Fintype.card H=2^32) :=
  (descends e hH beta (Binary.beta_fixed modulus_zero)).choose
omit [CharP H 2] in
theorem groundBeta_eq:e (groundBeta e hH)=beta :=
  (descends e hH beta (Binary.beta_fixed modulus_zero)).choose_spec
omit [CharP H 2] in
theorem groundBeta_ne:groundBeta e hH≠0 :=
  (map_ne_zero e).mp ((groundBeta_eq e hH).symm ▸ beta_ne)
abbrev GroundGroup (hH:Fintype.card H=2^32):=Binary.Group (groundBeta e hH)
def groundCurve (hH:Fintype.card H=2^32):Curve (GroundGroup e hH) (groundBeta e hH) :=
  Binary.coordinates _
theorem groundTangent:(groundCurve e hH).tangent:=Binary.coordinates_tangent _
theorem groundComplete:(groundCurve e hH).complete:=Binary.coordinates_complete (groundBeta_ne e hH)
theorem descends_base :
    ∃ P:GroundGroup e hH,P≠0∧e ((groundCurve e hH).x P)=curve.x base ∧
      e ((groundCurve e hH).y P)=curve.y base:=by
  obtain ⟨a,ha⟩:=descends e hH _ (Binary.pointX_fixed modulus_zero)
  obtain ⟨b,hb⟩:=descends e hH _ (Binary.pointY_fixed modulus_zero)
  have h:onCurve (groundBeta e hH) a b:=by
    apply e.injective
    rw [map_add,map_pow,map_mul,map_add,map_pow,groundBeta_eq,ha,hb]
    exact Binary.on_public_curve modulus_zero
  obtain ⟨P,hp,hu,hv⟩:=groundComplete e hH a b h
  exact ⟨P,hp,by rw [hu,ha,baseX],by rw [hv,hb,baseY]⟩
def groundBase (hH:Fintype.card H=2^32):=(descends_base e hH).choose
theorem groundX:e ((groundCurve e hH).x (groundBase e hH))=curve.x base :=
  (descends_base e hH).choose_spec.2.1
theorem groundY:e ((groundCurve e hH).y (groundBase e hH))=curve.y base :=
  (descends_base e hH).choose_spec.2.2
theorem groundOrder:FullOrder (groundBase e hH):=by
  have hx:=groundX e hH
  have ht:=groundTangent e hH
  have hn:groundBase e hH≠0:=(descends_base e hH).choose_spec.1
  have hb:=groundBeta_eq e hH
  have he : ∀ a,a≠0→(groundCurve e hH).x a≠0 →
      (groundCurve e hH).x a ^ 2 * (groundCurve e hH).x (a+a) =
        (groundCurve e hH).x a ^ 4 + groundBeta e hH:=ht
  have hp : ∀ a,a≠0→curve.x a≠0→curve.x a ^ 2 * curve.x (a+a) =
      curve.x a ^ 4 + e (groundBeta e hH):=by
    rw [hb]
    exact tangent
  have hi (n:Nat) (hn':n≤31) :
      (2^n:Nat) • groundBase e hH≠0 ∧
      e ((groundCurve e hH).x ((2^n:Nat) • groundBase e hH))=curve.x ((2^n:Nat) • base):=by
    induction n with
    | zero => simpa using And.intro hn hx
    | succ n ih =>
      obtain ⟨ha,hu⟩:=ih (by omega)
      have h₁:(2^(n+1):Nat) • base≠0:=order.finite (by positivity)
        ((Nat.pow_le_pow_right (by decide:0 < 2) hn').trans_lt (by decide))
      rw [pow_succ,mul_nsmul,two_smul] at h₁
      have h₂:(2^n:Nat) • base≠0:=fun hz => h₁ (by rw [hz,zero_add])
      have h₃:curve.x ((2^n:Nat) • base)≠0:=fun hz => h₁ (curve.double_zero _ h₂ hz)
      have h₄:(groundCurve e hH).x ((2^n:Nat) • groundBase e hH)≠0 :=
        (map_ne_zero e).mp (by rwa [hu])
      rw [pow_succ,mul_nsmul,mul_nsmul,two_smul,two_smul]
      refine ⟨fun hz => h₄ ((groundCurve e hH).torsion _ ha hz),?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 h₃)
      rw [hp _ h₂ h₃,← hu,← map_pow,← map_mul,he _ ha h₄,map_add,map_pow]
  obtain ⟨hs,hy⟩:=hi 31 (by decide)
  have h₀:curve.x ((2^31:Nat) • base)=0:=by
    apply curve.torsion _ order.half
    rw [← add_nsmul]
    exact order.full
  rw [h₀,map_eq_zero] at hy
  have hz:=(groundCurve e hH).double_zero _ hs hy
  rw [← add_nsmul] at hz
  exact ⟨hz,hs⟩
def outer (hH:Fintype.card H=2^32) (p:(Fin 65536→H) →ₗ[H] Polynomial H)
    (hi:Function.Injective p) (hd : ∀ a,(p a).natDegree < 65536):OuterEnd.Domain H :=
  (groundCurve e hH).domain (groundOrder e hH) p hi hd
theorem outer_point (p:(Fin 65536→H) →ₗ[H] Polynomial H)
    (hi:Function.Injective p) (hd : ∀ a,(p a).natDegree < 65536)
    (j:Fin 2097152):e ((outer e hH p hi hd).point j)=curve.x (site j • base):=by
  have hC : ∀ a,a≠0→ onCurve (e (groundBeta e hH)) (curve.x a) (curve.y a):=by
    rw [groundBeta_eq]
    exact curve.curve
  let C:Curve Group (e (groundBeta e hH)):={ curve with curve:=hC }
  have ht:C.tangent:=by
    intro a ha hn
    change curve.x a ^ 2 * curve.x (a+a)=curve.x a ^ 4 + e (groundBeta e hH)
    rw [groundBeta_eq]
    exact tangent a ha hn
  exact ((groundCurve e hH).transfer (groundOrder e hH) e C order
    (groundTangent e hH) ht (groundX e hH).symm (site j) (by unfold site; omega)
    (by unfold site; omega)).symm
end
end Quad.Tasks.Inner.Physical
end SourceQuadECPhysical
end

-- QuadInnerPhysicalParameters.lean
section
section SourceQuadECSectionPhysical
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry
open Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] [CharP H 2]
variable (e:H →+* K) (hH:Fintype.card H=2^32)
variable (p:(Fin 65536→H) →ₗ[H] Polynomial H)
variable (hi:Function.Injective p) (hd : ∀ a,(p a).natDegree < 65536)
theorem outer_sections (ha:SectionCuts.Affine H):hasSections (outer e hH p hi hd) :=
  @SectionCuts.hasSections_of_affine H _ (GroundGroup e hH) _ _ _
    (@WeierstrassCurve.Affine.Point.instAddCommGroup H _ (Binary.model (groundBeta e hH))
      (fun a b => Classical.propDecidable (a=b))) _ _ _ (groundCurve e hH) (groundOrder e hH)
    (groundTangent e hH) (groundBeta_ne e hH) hH (fun _ => rfl) ha
theorem outer_incidence (ha:SectionCuts.Affine H):estimate (outer e hH p hi hd) :=
  estimate_of_sections hH (outer_sections e hH p hi hd ha)
end
end Quad.Tasks.Inner.Physical
end SourceQuadECSectionPhysical
section SourceQuadECSectionDone
namespace Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
theorem affine (H:Type) [Field H] [CharP H 2] [Fintype H]:Affine H :=
  affine_of_prime_degree (fun k _ _ => prime_degree (AlgebraicClosure H) k)
end Quad.Tasks.OuterSetup.Geometry.EC.SectionCuts
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry
open Quad.Tasks.OuterSetup.Geometry.EC
variable {H:Type} [Field H] [Fintype H] [DecidableEq H] [CharP H 2]
variable (e:H →+* K) (hH:Fintype.card H=2^32)
variable (p:(Fin 65536→H) →ₗ[H] Polynomial H)
variable (hi:Function.Injective p) (hd : ∀ a,(p a).natDegree < 65536)
theorem outer_sections_checked:hasSections (outer e hH p hi hd) :=
  outer_sections e hH p hi hd (SectionCuts.affine H)
theorem outer_incidence_checked:estimate (outer e hH p hi hd) :=
  outer_incidence e hH p hi hd (SectionCuts.affine H)
end Quad.Tasks.Inner.Physical
end SourceQuadECSectionDone
section SourceQuadInnerPhysicalSubfield
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC Binary Polynomial Function
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
theorem val_xor (a b:UInt64) :
    val (a ^^^ b).toFin=val a.toFin + val b.toFin:=by
  rw [val_word,val_word,val_word,UInt64.toFin_val,UInt64.toFin_val,UInt64.toFin_val,
    UInt64.toNat_xor,word_xor]
def lanes:UInt64 ↪ K where
  toFun u:=val u.toFin
  inj':=fun _ _ h => UInt64.toFin_inj.mp (val.injective h)
theorem lanes_additive (a b:UInt64):lanes (a ^^^ b)=lanes a + lanes b :=
  val_xor a b
def fixed:Subfield K where
  carrier:={y | y^(2^32)=y}
  one_mem':=one_pow _
  mul_mem':=fun {a b} ha hb => (mul_pow a b _).trans (congrArg₂ (· * ·) ha hb)
  zero_mem':=zero_pow (by decide)
  add_mem':=fun {a b} ha hb => (power_add 32 a b).trans (congrArg₂ (· + ·) ha hb)
  neg_mem':=fun {a} ha => by
    have he : -a=a:=neg_eq_of_add_eq_zero_left (twice a)
    rw [he]
    exact ha
  inv_mem':=fun a ha => (inv_pow a _).trans (congrArg Inv.inv ha)
abbrev H := ↥fixed
def embed:H →+* K:=fixed.subtype
instance:CharP H 2 where
  cast_eq_zero_iff a:=by
    rw [← embed.injective.eq_iff,map_natCast,map_zero]
    exact CharP.cast_eq_zero_iff K 2 a
instance:Fintype H:=Fintype.ofFinite H
def generator:K:=x^(2^32) * x
theorem generator_fixed:generator^(2^32)=generator:=by
  rw [generator,mul_pow,← pow_mul,show (2:Nat)^32*2^32=2^64 by decide,basis_fixed modulus_zero,mul_comm]
theorem generator_word:generator=word x 0xb8c446ceee050a0a:=by
  have he:=half_word
  rw [generator,he,mul_comm,← word_shift]
private def generatorPowers:List Nat :=
  [0xe59371a0b19f7702,0x58ac9a23d208ac45,0xfcc2ab3699fc7c7d,0x4136253abfe763cc,
   0xf54e22c979ae21e7,0x13ebf348686a228f,0xf300ef40372f695,0x7026204520f47a1,
   0x10c30038cc7945b1,0x4b576536101134c1,0xb7b6abc7d8bb26c6,0xe781f39faea42189,
   0x5995840c03709c07,0xadd8cfad80e0077e,0xeb6c39c77714be65,0xfa3da6034886597]
theorem generator_half:generator^(2^16)≠generator:=by
  have h:=powers_sound modulus_zero 0xb8c446ceee050a0a 0xfa3da6034886597
    generatorPowers (by decide +kernel)
  rw [generator_word]
  intro he
  have ht:(⟨0xfa3da6034886597,by decide⟩:Fin (2^64))=⟨0xb8c446ceee050a0a,by decide⟩ :=
    word_injective (h.symm.trans he)
  exact (by decide:(⟨0xfa3da6034886597,by decide⟩:Fin (2^64))≠⟨0xb8c446ceee050a0a,by decide⟩) ht
private def conjugate (i:Fin 32):=generator^(2^i.val)
private theorem conjugate_inj:Injective conjugate:=by
  let sq:K→K:=fun u => u^2
  have hs (j:Nat):sq^[j] generator=generator^(2^j):=by
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply',ih,pow_succ,pow_mul]
  have ht:IsPeriodicPt sq 32 generator:=(hs _).trans generator_fixed
  obtain ⟨j,hj,hj'⟩:=(Nat.dvd_prime_pow (by decide:Nat.Prime 2) (m:=5)).mp ht.minimalPeriod_dvd
  have he:j=5:=by
    by_contra h
    have hh:minimalPeriod sq generator∣16:=by rw [hj']; exact pow_dvd_pow 2 (by omega:j≤4)
    exact generator_half ((hs 16).symm.trans (isPeriodicPt_iff_minimalPeriod_dvd.mpr hh))
  rw [he] at hj'
  intro i j h
  apply Fin.ext
  apply (iterate_eq_iterate_iff_of_lt_minimalPeriod
    (i.isLt.trans_eq hj'.symm) (j.isLt.trans_eq hj'.symm)).mp
  rwa [hs,hs]
private def bitsPoly:Nat→Nat→K[X]
  | 0,_ => 0
  | k+1,a => (if a.testBit 0 then (1:K[X]) else 0) + X * bitsPoly k (a >>> 1)
private theorem bits_deg (d a:Nat):(bitsPoly (d+1) a).natDegree≤d:=by
  induction d generalizing a with
  | zero => cases h:a.testBit 0 <;> simp [bitsPoly,h]
  | succ d ih =>
    rw [bitsPoly]
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · split <;> simp
    rw [natDegree_X]
    have:=ih (a >>> 1)
    omega
private theorem bits_eval {d a:Nat} (ha:a < 2^d) (i:Nat) :
    eval (generator^(2^i)) (bitsPoly d a)=(word generator a)^(2^i):=by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at ha
    simp [bitsPoly,show a=0 by omega,word_zero]
  | succ d ih =>
    have h:a >>> 1 < 2^d:=by
      rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at ha
    rw [bitsPoly,eval_add,eval_mul,eval_X,ih h,word_step generator a,power_add,mul_pow]
    split <;> simp
private theorem bits_zero {d a:Nat} (ha:a < 2^d) (h:bitsPoly d a=0):a=0:=by
  induction d generalizing a with
  | zero => rw [pow_zero] at ha; omega
  | succ d ih =>
    have ht:a >>> 1 < 2^d:=by
      rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at ha
    rw [bitsPoly] at h
    cases hc:a.testBit 0 with
    | true =>
      have he:=congrArg (Polynomial.eval (0:K)) h
      simp [hc] at he
    | false =>
      have he:bitsPoly d (a >>> 1)=0:=by simpa [hc] using h
      simpa [hc,ih ht he] using (Nat.bit_testBit_zero_shiftRight_one a).symm
theorem lift_injective:Injective (fun a:Fin (2^32) => word generator a.val):=by
  intro a b h
  change word generator a.val=word generator b.val at h
  have hl:=Nat.xor_lt_two_pow a.isLt b.isLt
  have he:word generator (a.val ^^^ b.val)=0:=by
    rw [word_xor,h,twice]
  have hz:bitsPoly 32 (a.val ^^^ b.val)=0:=by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ conjugate_inj (fun i => ?_) ?_
    · unfold conjugate
      rw [bits_eval hl,he,zero_pow (by positivity)]
    rw [Fintype.card_fin]
    exact (bits_deg 31 _).trans_lt (by decide)
  have hh:=bits_zero hl hz
  apply Fin.ext
  simpa [Nat.xor_assoc] using congrArg (· ^^^ b.val) hh
private theorem word_fixed (a:Nat):(word generator a)^(2^32)=word generator a:=by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha:a=0
    · rw [ha,word_zero,zero_pow (by decide)]
    have hs:a >>> 1 < a:=by rw [Nat.shiftRight_eq_div_pow,pow_one]; omega
    rw [word_step generator a,power_add,mul_pow,generator_fixed,ih _ hs]
    split <;> simp
private def lifted (a:Fin (2^32)):H:=⟨word generator a.val,word_fixed _⟩
private theorem lifted_inj:Injective lifted :=
  fun _ _ h => lift_injective (congrArg embed h)
theorem cardH:Fintype.card H=2^32:=by
  refine le_antisymm ?_ ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ lifted_inj))
  by_contra! h
  apply X_pow_sub_X_ne_zero (R:=K) (by decide:1 < 2^32)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ embed.injective (fun i => ?_) ?_
  · rw [eval_sub,eval_pow,eval_X,sub_eq_zero]
    exact i.property
  rwa [natDegree_X_pow_sub_X (by decide)]
def lift:Fin (2^32) ≃ H:=Equiv.ofBijective _ <|
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨lifted_inj,(Fintype.card_fin _).trans cardH.symm⟩
theorem lift_word (a:Fin (2^32)):embed (lift a)=word generator a.val:=rfl
end
end Quad.Tasks.Inner.Physical
end SourceQuadInnerPhysicalSubfield
section SourceQuadInnerPhysicalPolynomial
namespace Quad.Tasks.Inner.Physical.FFT
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {E:Type} [Field E] {k:Nat}
def pair (a:E) (u v:Fin k→E):E[X] :=
  ∑ i:Fin k,X^(k-1-i.val) * (X+C a)^(2*i.val) *
    (C (u i)*(X+C a) + C (v i)*X)
theorem pair_add (a:E) (u v p q:Fin k→E) :
    pair a (u+p) (v+q)=pair a u v + pair a p q:=by
  rw [pair,pair,pair,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.add_apply,Pi.add_apply,map_add,map_add]; ring
theorem pair_smul (a r:E) (u v:Fin k→E) :
    pair a (r • u) (r • v)=r • pair a u v:=by
  rw [pair,pair,smul_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,C_mul,C_mul,smul_eq_C_mul]
    ring
theorem pair_degree (a:E) (u v:Fin k→E) (hk:0 < k) :
    (pair a u v).natDegree < k*2:=by
  apply Nat.lt_of_le_pred (by omega)
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  have hs:(X+C a).natDegree≤1:=by
    exact (natDegree_add_le _ _).trans (by simp)
  have hc:(C (u i)*(X+C a) + C (v i)*X).natDegree≤1 :=
    (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hs))
      (natDegree_mul_le.trans (by simp)))
  refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add le_rfl (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hs)))) hc).trans ?_)
  rw [natDegree_X_pow,Nat.pred_eq_sub_one]
  have:=i.isLt
  omega
private theorem pair_step (a:E) (u v:Fin (k+1)→E) :
    pair a u v=X^k * (C (u 0)*(X+C a) + C (v 0)*X) +
      (X+C a)^2 * pair a (fun i:Fin k => u i.succ) (fun i => v i.succ):=by
  rw [pair,Fin.sum_univ_succ,pair,Finset.mul_sum]
  simp only [Fin.val_zero,Nat.sub_zero,Nat.add_sub_cancel,Nat.mul_zero,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ,show k-(i.val+1)=k-1-i.val by omega,Nat.mul_succ,pow_add]
  ring
theorem pair_zero {a:E} (ha:a≠0) {u v:Fin k→E}
    (h:pair a u v=0):u=0∧v=0:=by
  induction k with
  | zero => exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ k ih =>
    let t:=X+C a
    let p:=pair a (fun i:Fin k => u i.succ) (fun i => v i.succ)
    have hn:t≠0:=fun he => ha (by
      have:=congrArg (Polynomial.eval (0:E)) he
      simpa [t] using this)
    have hna:=neg_ne_zero.mpr ha
    rw [pair_step] at h
    have hv:v 0=0:=by
      have he:=congrArg (Polynomial.eval (-a)) h
      simpa [hna,ha] using he
    have h₁:X^k*C (u 0) + t*p=0:=by
      apply (mul_left_cancel₀ hn)
      rw [mul_zero]
      rw [hv,map_zero,zero_mul,add_zero] at h
      calc
        _=X^k*(C (u 0)*t)+t^2*p:=by ring
        _=0:=h
    have hu:u 0=0:=by
      have he:=congrArg (Polynomial.eval (-a)) h₁
      simpa [t,hna] using he
    rw [hu,map_zero,mul_zero,zero_add] at h₁
    obtain ⟨hu',hv'⟩:=ih ((mul_eq_zero.mp h₁).resolve_left hn)
    constructor
    · funext i
      exact Fin.cases hu (fun j => congrFun hu' j) i
    funext i
    exact Fin.cases hv (fun j => congrFun hv' j) i
def combine (a:E) (k:Nat) (p q:E[X]):E[X] :=
  pair a (fun i:Fin k => p.coeff i.val) (fun i => q.coeff i.val)
theorem combine_add (a:E) (k:Nat) (p q r s:E[X]) :
    combine a k (p+r) (q+s)=combine a k p q + combine a k r s:=by
  simp only [combine,coeff_add]
  exact pair_add _ _ _ _ _
theorem combine_smul (a r:E) (k:Nat) (p q:E[X]) :
    combine a k (r • p) (r • q)=r • combine a k p q:=by
  simp only [combine,AddMonoidAlgebra.coeff_smul_apply]
  exact pair_smul _ _ _ _
theorem combine_zero {a:E} (ha:a≠0) {p q:E[X]}
    (hp:p.natDegree < k) (hq:q.natDegree < k)
    (h:combine a k p q=0):p=0∧q=0:=by
  obtain ⟨hu,hv⟩:=pair_zero ha h
  have hz (f:E[X]) (hf:f.natDegree < k)
      (hc:(fun i:Fin k => f.coeff i.val)=0):f=0:=by
    ext i
    rw [coeff_zero]
    by_cases hi:i < k
    · exact congrFun hc ⟨i,hi⟩
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨hz _ hp hu,hz _ hq hv⟩
def fold (a z:E):=(z+a)^2/z
private theorem eval_sum {p:E[X]} (hp:p.natDegree < k) (z:E) :
    (∑ i:Fin k,p.coeff i.val * z^i.val)=p.eval z:=by
  have he:=congrArg (Polynomial.eval z) (p.as_sum_range_C_mul_X_pow' hp)
  rw [Fin.sum_univ_eq_sum_range (fun t => p.coeff t * z^t)]
  simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using he.symm
theorem eval_combine {p q:E[X]} (hp:p.natDegree < k) (hq:q.natDegree < k)
    {a z:E} (hz:z≠0) :
    (combine a k p q).eval z=z^(k-1) *
      ((z+a)*p.eval (fold a z) + z*q.eval (fold a z)):=by
  rw [combine,pair,eval_finsetSum,← eval_sum hp,← eval_sum hq,mul_sum,mul_sum,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval_mul,eval_pow,eval_X,eval_add,eval_C,fold,div_pow,← pow_mul]
  have hc:z^(k-1)=z^(k-1-i.val) * z^i.val:=by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hc]
  field_simp
end
end Quad.Tasks.Inner.Physical.FFT
end SourceQuadInnerPhysicalPolynomial
section SourceQuadInnerPhysicalTransform
namespace Quad.Tasks.Inner.Physical.FFT
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2700000
variable {E:Type} [Field E]
abbrev VectorAt (E:Type) (d:Nat):=Fin (2^d)→E
def left {d:Nat} (v:VectorAt E (d+1)):VectorAt E d :=
  fun i => v ⟨i.val,by rw [pow_succ]; omega⟩
def right {d:Nat} (v:VectorAt E (d+1)):VectorAt E d :=
  fun i => v ⟨2^d + i.val,by rw [pow_succ]; omega⟩
theorem halves_zero {d:Nat} {v:VectorAt E (d+1)} (hu:left v=0) (hv:right v=0) :
    v=0:=by
  funext i
  by_cases hi:i.val < 2^d
  · exact congrFun hu ⟨i.val,hi⟩
  have hi':=i.isLt.trans_eq (pow_succ 2 d)
  have h:i=⟨2^d+(i.val-2^d),by exact lt_of_lt_of_eq (by omega) (pow_succ 2 d).symm⟩:=Fin.ext (by simp; omega)
  exact (congrArg v h).trans (congrFun hv ⟨i.val-2^d,by omega⟩)
def numerator (s:Nat→E):(d:Nat)→VectorAt E d →ₗ[E] E[X]
  | 0 =>
    { toFun:=fun v => C (v 0)
      map_add':=fun _ _ => map_add _ _ _
      map_smul':=fun r v => by
        rw [Pi.smul_apply,smul_eq_mul,C_mul,RingHom.id_apply,smul_eq_C_mul] }
  | d+1 =>
    let p:=numerator s d
    { toFun:=fun v => combine (s d) (2^d) (p (left v)) (p (right v))
      map_add':=fun v w => by
        rw [show left (v+w)=left v + left w from rfl,show right (v+w)=right v + right w from rfl,
          map_add,map_add,combine_add]
      map_smul':=fun r v => by
        rw [show left (r • v)=r • left v from rfl,show right (r • v)=r • right v from rfl,
          map_smul,map_smul,combine_smul,RingHom.id_apply] }
theorem numerator_degree (s:Nat→E) (d:Nat) (v:VectorAt E d) :
    (numerator s d v).natDegree < 2^d:=by
  cases d with
  | zero => simp [numerator]
  | succ d =>
    change (combine (s d) (2^d) (numerator s d (left v)) (numerator s d (right v))).natDegree < _
    rw [pow_succ]
    exact pair_degree _ _ _ (by positivity)
theorem numerator_inj (s:Nat→E) (d:Nat) (hs : ∀ j < d,s j≠0) :
    Function.Injective (numerator s d):=by
  induction d with
  | zero =>
    intro v w h
    change C (v 0)=C (w 0) at h
    have hz:=C_injective h
    exact funext fun i => by
      have h0:i=0:=Fin.ext (show i.val=0 by have h:i.val < 1:=i.isLt; omega)
      rw [h0]; exact hz
  | succ d ih =>
    have hi:=ih (fun j hj => hs j (by omega))
    intro v w h
    have hh:numerator s (d+1) (v-w)=0:=by rw [map_sub,h,sub_self]
    obtain ⟨hl,hr⟩:=combine_zero (hs d (by omega))
      (numerator_degree s d (left (v-w))) (numerator_degree s d (right (v-w))) hh
    exact sub_eq_zero.mp (halves_zero
      (hi (hl.trans (map_zero _).symm)) (hi (hr.trans (map_zero _).symm)))
def transform (s:Nat→E):(d:Nat)→VectorAt E d→E→E
  | 0,v,_ => v 0
  | d+1,v,z =>
    let w:=fold (s d) z
    transform s d (left v) w + z/(z+s d) * transform s d (right v) w
def scale (s:Nat→E):Nat→E→E
  | 0,_ => 1
  | d+1,z => scale s d (fold (s d) z) / (z^(2^d-1)*(z+s d))
def Regular (s:Nat→E):Nat→E→Prop
  | 0,_ => True
  | d+1,z => z≠0∧z+s d≠0∧Regular s d (fold (s d) z)
theorem scale_ne {s:Nat→E} {d:Nat} {z:E} (h:Regular s d z) :
    scale s d z≠0:=by
  induction d generalizing z with
  | zero => exact one_ne_zero
  | succ d ih =>
    rw [Regular] at h
    exact div_ne_zero (ih h.2.2) (mul_ne_zero (pow_ne_zero _ h.1) h.2.1)
theorem transform_eq {s:Nat→E} {d:Nat} {z:E} (h:Regular s d z)
    (v:VectorAt E d):transform s d v z=scale s d z * (numerator s d v).eval z:=by
  induction d generalizing z with
  | zero => simp [transform,scale,numerator]
  | succ d ih =>
    rw [Regular] at h
    have hz:=h.1
    have ha:=h.2.1
    rw [transform,scale,ih h.2.2,ih h.2.2]
    have he:numerator s (d+1) v =
        combine (s d) (2^d) (numerator s d (left v)) (numerator s d (right v)):=rfl
    rw [he,eval_combine (numerator_degree _ _ _) (numerator_degree _ _ _) hz]
    field_simp
end
end Quad.Tasks.Inner.Physical.FFT
end SourceQuadInnerPhysicalTransform
section SourceQuadInnerPhysicalDomain
namespace Quad.Tasks.Inner.Physical.FFT
open Quad.Tasks.OuterSetup.Geometry.EC
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
variable {G E:Type} [AddCommGroup G] [Field E] {P:G} {b:E}
def shifts (b:E) (d j:Nat):=b^(2^(31-d+j))
theorem shift_ne (hb:b≠0) (d j:Nat):shifts b d j≠0:=pow_ne_zero _ hb
theorem shift_root (hb:b^(2^32)=b) {d j q:Nat} (hd:d≤30) (he:q+(j+1)=d) :
    shifts b d j ^ (2^(q+2))=b:=by
  rw [shifts,← pow_mul,← pow_add,show 31-d+j+(q+2)=32 by omega,hb]
theorem odd_order (h:FullOrder P) (i:Nat):FullOrder ((1+2*i) • P) where
  full:=by rw [← mul_nsmul,mul_comm,mul_nsmul,h.full,smul_zero]
  half:=by
    rw [← mul_nsmul,show (1+2*i)*2147483648=2147483648 + 4294967296*i by ring,
      add_nsmul,mul_nsmul]
    change (2147483648:Nat) • P + i • ((4294967296:Nat) • P)≠0
    rw [h.full,smul_zero,add_zero]
    exact h.half
theorem power_point (h:FullOrder P) {j:Nat} (hj:j≤31):(2^j:Nat) • P≠0 :=
  h.finite (by positivity) ((Nat.pow_le_pow_right (by decide:0 < 2) hj).trans_lt (by decide))
variable (D:Curve G b)
theorem power_ne (h:FullOrder P) {j:Nat} (hj:j≤30) :
    D.x ((2^j:Nat) • P)≠0:=by
  intro hz
  have he:=D.double_zero _ (power_point h (show j≤31 by omega)) hz
  rw [← add_nsmul,← mul_two,← pow_succ] at he
  exact power_point h (show j+1≤31 by omega) he
variable [CharP E 2]
theorem fold_power (ht:D.tangent) (h:FullOrder P) {q:Nat} (hq:q≤30)
    {a z:E} (hz:z^(2^q)=D.x ((2^q:Nat) • P)) (ha:a^(2^(q+2))=b) :
    fold a z ^ (2^(q+1))=D.x ((2^(q+1):Nat) • P):=by
  have hn:=power_ne D h hq
  have hh:=ht _ (power_point h (by omega:q≤31)) hn
  have h₁:z^(2^(q+1))=D.x ((2^q:Nat) • P)^2:=by rw [pow_succ,pow_mul,hz]
  have h₂:z^(2^(q+2))=D.x ((2^q:Nat) • P)^4:=by
    rw [pow_add,pow_mul,hz]; rfl
  have h₃:(2^(q+1):Nat) • P=(2^q:Nat) • P + (2^q:Nat) • P:=by
    rw [pow_succ,mul_nsmul,two_smul]
  rw [fold,div_pow,h₁,← pow_mul,← pow_succ',power_add,h₂,ha,h₃,div_eq_iff (pow_ne_zero _ hn)]
  exact hh.symm.trans (mul_comm _ _)
theorem regular (ht:D.tangent) (h:FullOrder P) (hb:b^(2^32)=b)
    {d:Nat} (hd:d≤30):Regular (shifts b d) d (D.x P):=by
  suffices ∀ r q:Nat,∀ z:E,q+r=d→z^(2^q)=D.x ((2^q:Nat) • P) →
      Regular (shifts b d) r z by
    exact this d 0 _ (by omega) (by simp)
  intro r
  induction r with
  | zero => intro q z _ _; trivial
  | succ j ih =>
    intro q z he hz
    have hp:=fold_power D ht h (by omega:q≤30) hz (shift_root hb hd he)
    have hn:=power_ne D h (by omega:q≤30)
    have hn':=power_ne D h (by omega:q+1≤30)
    refine ⟨?_,?_,ih (q+1) _ (by omega) hp⟩
    · intro ht
      apply hn
      rw [← hz,ht,zero_pow (by positivity)]
    intro ha
    apply hn'
    rw [← hp,fold,ha,zero_pow (by decide),zero_div,zero_pow (by positivity)]
end
end Quad.Tasks.Inner.Physical.FFT
end SourceQuadInnerPhysicalDomain
section SourceQuadInnerPhysicalParameters
namespace Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC FFT
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
def middleSites:Fin (2^20) ↪ OuterSetup.Row where
  toFun i:=⟨2*i.val,by omega⟩
  inj':=by intro i j h; have he:2*i.val=2*j.val:=congrArg Fin.val h; omega
def lastSites:Fin (2^16) ↪ OuterSetup.Row where
  toFun i:=⟨32*i.val,by omega⟩
  inj':=by intro i j h; have he:32*i.val=32*j.val:=congrArg Fin.val h; omega
theorem sample_order {G:Type} [AddCommGroup G] {P:G} (h:FullOrder P)
    (j:OuterSetup.Row):FullOrder (site j • P):=by
  rw [site,show 2048*j.val=2*(1024*j.val) by omega]
  exact odd_order h _
def evaluation:OuterSetup.Row ↪ K:=⟨_,curve.sample_inj order⟩
theorem regular_at {d:Nat} (hd:d≤30) (j:OuterSetup.Row) :
    Regular (shifts beta d) d (evaluation j) :=
  regular curve tangent (sample_order order j) (Binary.beta_fixed modulus_zero) hd
def parent {a:Nat} (r:Fin a ↪ OuterSetup.Row) (d:Nat) (hd:d≤30) :
    Parent K a (2^d) where
  point:=r.trans evaluation
  poly:=FFT.numerator (shifts beta d) d
  inj:=numerator_inj _ _ (fun i _ => shift_ne beta_ne d i)
  deg:=numerator_degree _ _
  scale j:=FFT.scale (shifts beta d) d (evaluation (r j))
  nz j:=scale_ne (regular_at hd (r j))
theorem parent_value {a:Nat} (r:Fin a ↪ OuterSetup.Row) (d:Nat) (hd:d≤30)
    (v:VectorAt K d) (j:Fin a) :
    (parent r d hd).read j v=transform (shifts beta d) d v (evaluation (r j)) :=
  (transform_eq (regular_at hd _) _).symm
def parameters:Parameters K where
  val:=val
  middle:=parent middleSites 12 (by decide)
  last:=parent lastSites 8 (by decide)
theorem middle_point (j:Fin (2^20)) :
    parameters.middle.point j=curve.x ((1+4096*j.val) • base):=by
  change curve.x ((1+2048*(2*j.val)) • base)=_
  rw [show 2048*(2*j.val)=4096*j.val by omega]
theorem last_point (j:Fin (2^16)) :
    parameters.last.point j=curve.x ((1+65536*j.val) • base):=by
  change curve.x ((1+2048*(32*j.val)) • base)=_
  rw [show 2048*(32*j.val)=65536*j.val by omega]
theorem middle_value (v:Fin 4096→K) (j:Fin (2^20)) :
    parameters.middle.read j v =
      transform (shifts beta 12) 12 v (curve.x ((1+4096*j.val) • base)):=by
  rw [← middle_point]
  exact parent_value middleSites 12 (by decide) v j
theorem last_value (v:Fin 256→K) (j:Fin (2^16)) :
    parameters.last.read j v =
      transform (shifts beta 8) 8 v (curve.x ((1+65536*j.val) • base)):=by
  rw [← last_point]
  exact parent_value lastSites 8 (by decide) v j
def first:OuterEnd.Domain H :=
  outer embed cardH (FFT.numerator (shifts (groundBeta embed cardH) 16) 16)
    (numerator_inj _ _ (fun i _ => shift_ne (groundBeta_ne embed cardH) _ i))
    (numerator_degree (shifts (groundBeta embed cardH) 16) 16)
theorem first_point (j:OuterSetup.Row):embed (first.point j)=curve.x (site j • base) :=
  outer_point embed cardH (FFT.numerator (shifts (groundBeta embed cardH) 16) 16)
    (numerator_inj _ _ (fun i _ => shift_ne (groundBeta_ne embed cardH) _ i))
    (numerator_degree (shifts (groundBeta embed cardH) 16) 16) j
theorem first_regular (j:OuterSetup.Row) :
    Regular (shifts (groundBeta embed cardH) 16) 16 (first.point j) :=
  by
    let _:DecidableEq H:=Classical.typeDecidableEq _
    have hh:(groundBeta embed cardH)^(2^32)=groundBeta embed cardH:=by
      rw [← cardH]; exact fermat _
    exact FFT.regular (groundCurve embed cardH) (groundTangent embed cardH)
      (sample_order (groundOrder embed cardH) j) hh (by decide:16≤30)
def weight (j:OuterSetup.Row):Hˣ :=
  Units.mk0 _ (scale_ne (first_regular j))
theorem first_value (v:OuterSetup.Scalar H) (j:OuterSetup.Row) :
    (weight j:H) * Quad.Window.value first v j =
      transform (shifts (groundBeta embed cardH) 16) 16 v (first.point j) :=
  (transform_eq (first_regular j) v).symm
end
end Quad.Tasks.Inner.Physical
end SourceQuadInnerPhysicalParameters
end
