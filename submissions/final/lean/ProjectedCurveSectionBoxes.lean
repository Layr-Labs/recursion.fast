import ProjectedCurveSectionRestrict
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import ProjectedCurveNormalize
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
section SourceQuadECSectionField
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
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
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionField
section SourceQuadECWeierstrass
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.Binary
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
end Lvm6.ProjectedCode.Width25.Geometry.EC.Binary
end SourceQuadECWeierstrass
section SourceQuadECEmbedding
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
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
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECEmbedding
section SourceQuadECSectionAffine
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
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
  ∀ k,2≤k→k≤24→Charts (algebraMap H (AlgebraicClosure H)) k
variable [Fintype H] [DecidableEq H] [CharP H 2]
variable [AddCommGroup G] {β:H} {P:OuterEnd.Domain H} {p:G}
variable (C:Curve G β) (ho:FullOrder p) (ht:C.tangent) (hb:β≠0)
variable (hq:Fintype.card H=2^32) (hs : ∀ j,P.point j=C.x (site j • p))
include ho ht hb hq hs in
theorem sections_of_charts [Algebra H K] [Algebra.IsAlgebraic H K]
    (hk:k≤24) (hp:0 < k) (ha:Charts (algebraMap H K) k)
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
theorem estimate_of_affine (ha:Affine H):estimate (OuterEnd.entry P) :=
  estimate_of_sections hq (hasSections_of_affine C ho ht hb hq hs ha)
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionAffine
section SourceQuadECSectionBinomial
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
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
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionBinomial
section SourceQuadECSectionLeading
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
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
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionLeading
section SourceQuadECSectionBoxes
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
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
end Lvm6.ProjectedCode.Width25.Geometry.EC.SectionCuts.Hilbert
end SourceQuadECSectionBoxes
