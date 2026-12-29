import HPQ2Basics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.TotallySplit
attribute [local instance high] Module.Flat.self
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
attribute [local instance high] kfix_normal_of_finite
section
open Polynomial Finset Matrix
open scoped Classical
namespace PolyMultLevels
noncomputable def Pr {α:Type} [Fintype α] (E:α→Prop):ℝ := #{a | E a} / Fintype.card α
noncomputable def Ex {α:Type} [Fintype α] (f:α→ℝ):ℝ:=(∑ a,f a) / Fintype.card α
variable {B K E:Type} [Field B] [Field K] [Field E] [Algebra B K] [Algebra B E]
variable {Dom:Finset B} {W M:Type} [Fintype W] {s e:ℕ}
noncomputable def ev (P:E[X]) (x:Dom):E:=P.eval (algebraMap B E x)
def Fits (d:ℕ) (S:Finset Dom) (V:M→Dom→E):Prop :=
  ∃ P:M→E[X],∀ c,(P c).degree < d ∧ ∀ x∈S,V c x=ev (P c) x
noncomputable def agree (U₀:Fin s→M→Dom→K) (U:W→M→Dom→B) (z:Fin s→W→K[X])
    (g:Fin s→M→K[X]):Finset Dom :=
  {x | ∀ a c,ev (g a c) x=U₀ a c x + ∑ i,ev (z a i) x * algebraMap B K (U i c x)}
def ForAllResponses (N As:ℕ) (U₀:Fin s→M→Dom→K) (U:W→M→Dom→B)
    (z:Fin s→W→K[X]) (Concl:Finset Dom→Prop):Prop :=
  ∀ g:Fin s→M→K[X],(∀ a c,(g a c).degree < N) →
    ∀ S ⊆ agree U₀ U z g,As≤(Finset.card S)→Concl S
structure Frac (k r:ℕ) (S:Finset Dom) (V:M→Dom→E) (D:E[X]) (P:M→E[X]):Prop where
  ne:D≠0
  degD:D.natDegree≤r
  degP : ∀ c,(P c).degree < (k + r:ℕ)
  eq : ∀ c,∀ x∈S,ev D x * V c x=ev (P c) x
def Denom (k r:ℕ) (S:Finset Dom) (V:M→Dom→E) (D:E[X]):Prop := ∃ P,Frac k r S V D P
def EachDenom (E:Type) [Field E] [Algebra B E] (k r:ℕ) (U:W→M→Dom→B) (S:Finset Dom) :
    Prop := ∀ a:W→E,∃ D:E[X],Denom k r S (fun c x => ∑ i,a i * algebraMap B E (U i c x)) D
def CommonDenom (k r:ℕ) (U:W→M→Dom→B) (S:Finset Dom):Prop :=
  ∃ D:B[X],∀ i,Denom k r S (U i) D
def UniqueFrac (k r:ℕ) (U:W→M→Dom→B) (S:Finset Dom):Prop :=
  ∀ (D D':B[X]) (P P':W→M→B[X]),(∀ i,Frac k r S (U i) D (P i)) →
    (∀ i,Frac k r S (U i) D' (P' i)) → ∀ i c,D * P' i c=D' * P i c
def Consistent (N:ℕ) (U₀:Dom→K) (U:W→Dom→B) (z:W→K[X]) (S:Finset Dom):Prop :=
  ∃ g:K[X],g.degree < N ∧ ∀ x∈S,ev g x=U₀ x + ∑ i,ev (z i) x * algebraMap B K (U i x)
def Basic (E:Type) [Field E] [Algebra B E] (k r As:ℕ) (U₀:Dom→K) (U:W→Dom→B)
    (z:W→K[X]) (hyp:Prop):Prop :=
  ∀ g:K[X],g.degree < (k + r:ℕ) → ∀ S:Finset Dom,As≤(Finset.card S) →
    (∀ x∈S,ev g x=U₀ x + ∑ i,ev (z i) x * algebraMap B K (U i x)) →
    (∀ l:W→E,∃ D P:E[X],D≠0∧D.natDegree≤r∧P.degree < (k + r:ℕ) ∧
      ∀ x∈S,ev D x * ∑ i,l i * algebraMap B E (U i x)=ev P x) ∧
    (hyp → ∃ D P,Frac k r S U D P ∧ ∀ D' P',Frac k r S U D' P' → ∀ i,D * P' i=D' * P i)
def IsBasis (Xb:Fin e→K[X]):Prop:=LinearIndependent K Xb ∧ ∀ j,(Xb j).degree < e
def IsLagrange (Xb:Fin e→K[X]):Prop :=
  ∃ node:Fin e→K,node.Injective ∧ ∀ j,Xb j=Lagrange.basis univ node j
noncomputable def grp (Xb:Fin e→K[X]) {Γ:Type} (cls:Fin e→Γ) (γ:Γ):Submodule K K[X] :=
  Submodule.span K (Xb '' {j | cls j=γ})
noncomputable def act {R:Type} (L:Matrix R (W × Fin e) B) (ψ:W→E[X]) (x:R):E :=
  ∑ p,L x p • (ψ p.1).coeff p.2
/-- `L` has spread `ν`: `L ψ_1, …, L ψ_ν` are independent, `ψ_ι ∈ 𝒳_(g ι)^W`, and at most `κ d_γ` of
them are taken from group `γ`. -/
def HasSpread (Xb:Fin e→K[X]) {Γ:Type} (cls:Fin e→Γ) (κ:ℕ) {R:Type}
    (L:Matrix R (W × Fin e) B) (ν:ℕ):Prop :=
  ∃ (ψ:Fin ν→W→K[X]) (g:Fin ν→Γ),(∀ ι i,ψ ι i∈grp Xb cls (g ι)) ∧
    (∀ γ,#{ι | g ι=γ}≤κ * #{j | cls j=γ})∧LinearIndependent K fun ι => act L (ψ ι)
def SpreadBound (B:Type) [Field B] [Algebra B K] {Ch:Type} [Fintype Ch]
    (z:Ch→Fin s→W→K[X]) (Xb:Fin e→K[X]) {Γ:Type} (cls:Fin e→Γ) (κ ν:ℕ) (p:ℝ) :
    Prop :=
  0≤p ∧ ∀ (R:ℕ) (L:Matrix (Fin R) (W × Fin e) B),HasSpread Xb cls κ L ν →
    ∀ v:Fin s→Fin R→K,Pr (fun χ => ∀ a,act L (z χ a)=v a)≤p
def IsCoprimeSplitting (Xb:Fin e→K[X]) {Γ:Type} [Fintype Γ] (cls:Fin e→Γ):Prop :=
  ∃ Z:Γ→K[X],(∀ γ γ',γ≠γ'→IsCoprime (Z γ) (Z γ')) ∧ ∀ γ,(Z γ).natDegree = #{j | cls j=γ} ∧
    ∀ p,p∈grp Xb cls γ ↔ ∃ q:K[X],q.degree < #{j | cls j=γ}∧p=(∏ γ'∈univ.erase γ,Z γ') * q
def Nested (Xb:Fin e→K[X]) {Cls:Type} (cls:Fin e→Cls):Prop :=
  ∀ J:Finset (Fin e),(∀ j∈J,∀ j',cls j=cls j'→j'∈J) →
    ∃ Z:K[X],Z.natDegree + (Finset.card J)≤e ∧ ∀ j∈J,∃ q:K[X],q.degree < (Finset.card J)∧Xb j=Z * q
noncomputable def bin (n As d ν:ℕ):ℝ:=n.choose (d + ν) / (As - ν).choose d
noncomputable def epsLong (n As k e r:ℕ) (p:ℕ→ℝ):ℝ :=
  bin n As (k + e - 1) (r + 1) * p (r + 1) +
    ∑ ω∈range (r + 1 - e),bin n As (k + ω) (2 * ω + 1) * p (e + ω)
noncomputable def choices {Col:Type} (cand:Dom→Finset Col) (j:ℕ):ℕ :=
  ∑ T∈powersetCard j univ,∏ x∈T,#(cand x)
noncomputable def eps1c (cnt:ℕ→ℝ) (As k e r:ℕ) (p:ℕ→ℝ):ℝ :=
  cnt (k + e - 1 + (r + 1)) / (As - (r + 1)).choose (k + e - 1) * p (r + 1) + ∑ ω∈range (r + 1 - e),
    cnt (k + ω + (2 * ω + 1)) / (As - (2 * ω + 1)).choose (k + ω) * p (e + ω)
noncomputable def mult (Xb:Fin e→K[X]) (c:Fin s × Fin e→W→K) (a:Fin s) (i:W):K[X] :=
  ∑ j,C (c (a,j) i) * Xb j
structure Gen (K I:Type) where
  Seed:Type
  [finSeed:Fintype Seed]
  [neSeed:Nonempty Seed]
  L:Type
  [finL:Fintype L]
  G:Seed→Matrix I L K
  shift:Seed→I→K
attribute [instance] Gen.finSeed Gen.neSeed Gen.finL
namespace Gen
variable {I:Type} [Fintype I] (γ:Gen K I) (Y:Finset K)
abbrev Coins:Type:=γ.Seed × (γ.L→Y)
def vec {Y:Finset K} (κ:γ.Coins Y):I→K:=γ.shift κ.1 + γ.G κ.1 *ᵥ fun t => κ.2 t
def Delta (δ:ℝ):Prop := ∀ φ:I→K,φ≠0→Pr (fun σ:γ.Seed => φ ᵥ* γ.G σ=0)≤δ
def Eta (d:ℕ) (η:ℝ):Prop := ∀ π:Matrix (Fin d) I K,π.rank=d →
  Ex (fun σ:γ.Seed => (1 / (Finset.card Y):ℝ) ^ (π * γ.G σ).rank)≤η
noncomputable abbrev uniform (K I:Type) [Field K] [Fintype I]:Gen K I :=
  { Seed:=Unit,L:=I,G:=fun _ => 1,shift:=0 }
abbrev powers (w:ℕ) (Al:Finset K) [Nonempty Al]:Gen K (Fin w) :=
  { Seed:=Al,L:=Unit,G:=fun a i _ => (a:K) ^ (i:ℕ),shift:=0 }
noncomputable abbrev tensor (I₁ I₂:Type) [Fintype I₁] [Fintype I₂] (Al:Finset K) [Nonempty Al] :
    Gen K (I₁ × I₂) :=
  { Seed:=I₁→Al,L:=I₂,G:=fun u i t => if i.2=t then (u i.1:K) else 0,shift:=0 }
abbrev multilinear (l:ℕ) (Al:Finset K) [Nonempty Al]:Gen K (Fin l→Bool) :=
  { Seed:=Fin l→Al,L:=Unit,G:=fun a b _ => ∏ i,if b i then (a i:K) else 1,shift:=0 }
noncomputable abbrev restrict {L D D':Type} [Field L] [Algebra K L] [Fintype D'] (γ:Gen L I)
    (b:Module.Basis D' K L) (pr:L →ₗ[K] D→K):Gen K (D × I) :=
  { Seed:=γ.Seed,L:=D' × γ.L,G:=fun σ p q => pr (γ.G σ p.2 q.2 * b q.1) p.1
    shift:=fun σ p => pr (γ.shift σ p.2) p.1 }
noncomputable abbrev shared (A:Type) [Fintype A]:Gen K (A × I) :=
  { Seed:=γ.Seed,L:=A × γ.L,G:=fun σ p q => if p.1=q.1 then γ.G σ p.2 q.2 else 0
    shift:=fun σ p => γ.shift σ p.2 }
end Gen
def Hit {Z I:Type} [Fintype Z] [Fintype I] (c:Z→I→K) (d:ℕ) (η:ℝ):Prop :=
  ∀ π:Matrix (Fin d) I K,π.rank=d → ∀ v,Pr (fun z => π *ᵥ c z=v)≤η
def Bias {Z I:Type} [Fintype Z] (c:Z→I→K) (δ:ℝ):Prop :=
  ∀ ψ:AddChar (I→K) ℂ,ψ≠0 → ‖∑ z,ψ (c z)‖ / Fintype.card Z≤δ
noncomputable def place {I J:Type} [Fintype I] (pos:I→J × W) (c:I→K) (q:J) (i:W):K :=
  ∑ x with pos x=(q,i),c x
def Covers {I Γ:Type} (pos:I→(Fin s × Fin e) × W) (cls:Fin e→Γ) (a:Fin s) (γ:Γ):Prop :=
  ∀ j i,cls j=γ → ∃ x,pos x=((a,j),i)
abbrev Block {J Blk:Type} (blk:J→Blk) (β:Blk):Type:={j // blk j=β}
def coeffs {J Blk:Type} {blk:J→Blk} (γ : ∀ β,Gen K (Block blk β × W)) {Y:Finset K}
    (χ : ∀ β,(γ β).Coins Y) (j:J) (i:W):K:=(γ (blk j)).vec (χ (blk j)) (⟨j,rfl⟩,i)
end PolyMultLevels
end
section
open Polynomial Finset
open scoped Classical
namespace PolyMultLevels
section
variable {α β:Type} [Fintype α] [Fintype β]
lemma Pr_nonneg (E:α→Prop):0≤Pr E:=by unfold Pr; positivity
lemma Pr_mono {E F:α→Prop} (h : ∀ a,E a→F a):Pr E≤Pr F:=by
  unfold Pr
  gcongr
  exact h _
lemma Pr_le_one (E:α→Prop):Pr E≤1:=by
  unfold Pr
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
lemma Pr_false {E:α→Prop} (h : ∀ a,¬ E a):Pr E=0:=by
  unfold Pr
  rw [filter_false_of_mem fun a _ => h a]; simp
lemma Pr_congr {E F:α→Prop} (h : ∀ a,E a↔F a):Pr E=Pr F:=by
  rw [show E=F from funext fun a => propext (h a)]
lemma Pr_le_of_card {E:α→Prop} {n:ℕ} (h : #{a | E a}≤n):Pr E≤n / Fintype.card α:=by
  unfold Pr; gcongr
lemma Pr_eq_sum (E:α→Prop):Pr E=(∑ a,if E a then (1:ℝ) else 0) / Fintype.card α:=by
  unfold Pr; simp
lemma Pr_equiv (e:α ≃ β) (E:β→Prop):Pr (fun a => E (e a))=Pr E:=by
  rw [Pr_eq_sum,Pr_eq_sum,Fintype.card_congr e,e.sum_comp fun b => if E b then (1:ℝ) else 0]
lemma Pr_prod (E:α × β→Prop) :
    Pr E=(∑ a,Pr fun b => E (a,b)) / Fintype.card α:=by
  simp only [Pr_eq_sum,Fintype.sum_prod_type,Fintype.card_prod,← sum_div]
  push_cast
  rw [div_div,mul_comm]
lemma Pr_prod_le {E:α × β→Prop} {Bad:α→Prop} {p q:ℝ} (hp:0≤p) (hq:0≤q)
    (h1 : ∀ a,Bad a→Pr (fun b => E (a,b))≤p) (h2 : ∀ a,¬ Bad a→Pr (fun b => E (a,b))≤q) :
    Pr E≤Pr Bad * p + q:=by
  rw [Pr_prod]
  rcases isEmpty_or_nonempty α with h | h
  · simp only [univ_eq_empty,sum_empty,zero_div]
    have:=Pr_nonneg Bad
    positivity
  have hc:(0:ℝ) < Fintype.card α:=by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc,Pr_eq_sum Bad]
  calc _ ≤ ∑ a,((if Bad a then (1:ℝ) else 0) * p + q):=by
        refine sum_le_sum fun a _ => ?_
        split_ifs with hb
        · linarith [h1 a hb]
        · linarith [h2 a hb]
    _=_:=by
        rw [sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul]; field_simp
lemma Pr_prod_le' {E:α × β→Prop} {q:ℝ} (hq:0≤q) (h : ∀ a,Pr (fun b => E (a,b))≤q) :
    Pr E≤q:=by
  have:=Pr_prod_le (E:=E) (Bad:=fun _ => False) le_rfl hq (fun _ h => h.elim) fun a _ => h a
  simpa using this
lemma Pr_or_le (E F:α→Prop):Pr (fun a => E a∨F a)≤Pr E + Pr F:=by
  simp only [Pr_eq_sum,← add_div,← sum_add_distrib]
  gcongr with a
  by_cases h1:E a <;> by_cases h2:F a <;> simp [h1,h2]
lemma Pr_pi {ι:Type} [Fintype ι] {A:ι→Type} [∀ i,Fintype (A i)] (E : ∀ i,A i→Prop) :
    Pr (fun x : ∀ i,A i => ∀ i,E i (x i)) = ∏ i,Pr (E i):=by
  unfold Pr
  rw [prod_div_distrib,Fintype.card_pi,← Nat.cast_prod,← Fintype.card_piFinset]
  push_cast
  congr 3
  ext x; simp
lemma Pr_count {τ:Type} (Ts:Finset τ) (Ev:τ→α→Prop) {Bad:α→Prop} {c:ℕ} (hc:0 < c)
    (h : ∀ a,Bad a→c ≤ #{t∈Ts | Ev t a}):Pr Bad≤(∑ t∈Ts,Pr (Ev t)) / c:=by
  have hc':(0:ℝ) < c:=by exact_mod_cast hc
  simp only [Pr_eq_sum,← sum_div]
  rw [div_right_comm,sum_comm]
  gcongr
  rw [le_div_iff₀ hc',sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_boole]
  split_ifs with hb
  · rw [one_mul]; exact_mod_cast h a hb
  · simp
end
section
variable {E:Type} [Field E]
lemma deg_lt_iff (P:E[X]) (n:ℕ):P.degree < (n:ℕ)↔P=0∨P.natDegree < n:=by
  by_cases h:P=0
  · simp [h]
  · simp [h,natDegree_lt_iff_degree_lt h]
lemma deg_mul_lt {D P:E[X]} {d n m:ℕ} (hD:D.natDegree≤d) (hP:P.degree < (n:ℕ))
    (h:n + d≤m):(D * P).degree < (m:ℕ):=by
  rw [deg_lt_iff] at hP ⊢
  rcases hP with rfl | hP
  · simp
  · right
    have:=natDegree_mul_le (p:=D) (q:=P)
    omega
lemma deg_add_lt {P Q:E[X]} {n:ℕ} (hP:P.degree < (n:ℕ)) (hQ:Q.degree < (n:ℕ)) :
    (P + Q).degree < (n:ℕ):=lt_of_le_of_lt (degree_add_le _ _) (max_lt hP hQ)
lemma deg_sub_lt {P Q:E[X]} {n:ℕ} (hP:P.degree < (n:ℕ)) (hQ:Q.degree < (n:ℕ)) :
    (P - Q).degree < (n:ℕ):=lt_of_le_of_lt (degree_sub_le _ _) (max_lt hP hQ)
lemma deg_sum_lt {ι:Type} (t:Finset ι) {P:ι→E[X]} {n:ℕ}
    (h : ∀ i∈t,(P i).degree < (n:ℕ)):(∑ i∈t,P i).degree < (n:ℕ) :=
  mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => mem_degreeLT.2 (h i hi))
lemma deg_lt_mono {P:E[X]} {n m:ℕ} (hP:P.degree < (n:ℕ)) (h:n≤m) :
    P.degree < (m:ℕ):=lt_of_lt_of_le hP (by exact_mod_cast h)
variable {B:Type} [Field B] [Algebra B E] {Dom:Finset B}
@[simp] lemma ev_add (P Q:E[X]) (x:Dom):ev (P + Q) x=ev P x + ev Q x:=eval_add
@[simp] lemma ev_sub (P Q:E[X]) (x:Dom):ev (P - Q) x=ev P x - ev Q x:=eval_sub _ _ _
@[simp] lemma ev_mul (P Q:E[X]) (x:Dom):ev (P * Q) x=ev P x * ev Q x:=eval_mul
@[simp] lemma ev_C (a:E) (x:Dom):ev (C a) x=a:=eval_C
@[simp] lemma ev_zero (x:Dom):ev (0:E[X]) x=0:=eval_zero
@[simp] lemma ev_one (x:Dom):ev (1:E[X]) x=1:=eval_one
@[simp] lemma ev_neg (P:E[X]) (x:Dom):ev (-P) x = -ev P x:=eval_neg _ _
@[simp] lemma ev_pow (P:E[X]) (n:ℕ) (x:Dom):ev (P ^ n) x=ev P x ^ n:=eval_pow _
@[simp] lemma ev_smul (a:E) (P:E[X]) (x:Dom):ev (a • P) x=a * ev P x:=by
  simp [ev]
lemma ev_X (x:Dom):ev (X:E[X]) x=algebraMap B E x:=eval_X
lemma ev_sum {ι:Type} (t:Finset ι) (P:ι→E[X]) (x:Dom) :
    ev (∑ i∈t,P i) x = ∑ i∈t,ev (P i) x:=eval_finsetSum _ _ _
lemma ev_prod {ι:Type} (t:Finset ι) (P:ι→E[X]) (x:Dom) :
    ev (∏ i∈t,P i) x = ∏ i∈t,ev (P i) x:=eval_prod _ _ _
lemma ev_map {K:Type} [Field K] [Algebra B K] [Algebra K E] [IsScalarTower B K E] (P:K[X])
    (x:Dom):ev (P.map (algebraMap K E)) x=algebraMap K E (ev P x):=by
  rw [ev,ev,IsScalarTower.algebraMap_apply B K E,eval_map,eval₂_hom]
lemma eq_zero_of_ev {S:Finset Dom} {P:E[X]} (hd:P.degree < ((Finset.card S):ℕ))
    (h : ∀ x∈S,ev P x=0):P=0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero S
    (((algebraMap B E).injective.comp Subtype.val_injective).injOn) hd h
variable {M:Type} {k:ℕ} {S:Finset Dom} {V:M→Dom→E}
theorem Frac.cross {d d':ℕ} {D D':E[X]} {P P':M→E[X]} (h:Frac k d S V D P)
    (h':Frac k d' S V D' P') (hS:k + d + d'≤(Finset.card S)) (c:M):D * P' c=D' * P c:=by
  rw [← sub_eq_zero]
  refine eq_zero_of_ev (S:=S) (deg_sub_lt (deg_mul_lt h.degD (h'.degP c) (by omega))
    (deg_mul_lt h'.degD (h.degP c) (by omega))) fun x hx => ?_
  simp only [ev_sub,ev_mul,← h.eq c x hx,← h'.eq c x hx]; ring
lemma Frac.mono {d d':ℕ} {D:E[X]} {P:M→E[X]} (h:Frac k d S V D P) (hd:d≤d') :
    Frac k d' S V D P :=
  ⟨h.ne,h.degD.trans hd,fun c => deg_lt_mono (h.degP c) (by omega),h.eq⟩
end
end PolyMultLevels
end
section
open Finset
namespace PolyMultLevels
abbrev Fr:=ℕ × ℕ
noncomputable def Fr.val (x:Fr):ℝ:=x.1 / x.2
def Below (x:ℝ) (t:Fr):Prop:=x ^ t.2 * 2 ^ t.1≤1
structure Round where
  add:Fr
  mul:Fr
  target:Fr
def Round.Holds (ρ:Round) (ε:ℝ):Prop:=Below ((ε + ρ.add.val) * ρ.mul.val) ρ.target
inductive Points
  | strata (l:List (ℕ × ℕ))
  | integer (n t:ℕ)
  | two (n t n' t':ℕ)
  | independent (n t:ℕ)
  | distinct (n t:ℕ)
noncomputable def Points.q (Θ:ℕ):Points→ℝ
  | strata l => ((Θ:ℝ) / (l.map (·.2)).sum) ^ (l.map (·.2)).sum / (l.map fun p => p.1 ^ p.2).prod
  | integer n t => (Θ / t:ℕ) ^ t * (((Θ / t:ℕ) + 1) / (Θ / t:ℕ)) ^ (Θ % t) / n ^ t
  | two n t n' t' => ((range (n + 1)).sup fun x => x.choose t * (Θ - x).choose t':ℕ) /
      (n.choose t * n'.choose t')
  | independent n t => ((Θ:ℝ) / n) ^ t
  | distinct n t => (Θ.choose t:ℝ) / n.choose t
def Points.size:Points→ℕ
  | strata l => (l.map fun p => p.1 * p.2).sum
  | integer n t => n * t
  | two n _ n' _ => n + n'
  | independent n _ | distinct n _ => n
inductive Law
  | uniform | powers | tensor | unscaled | given (η c:Fr)
  deriving DecidableEq
inductive Clause
  | a | coprime | large
  deriving DecidableEq
inductive Inner
  | direct | poly (b₀ β c μ H d extra f:ℕ) | modulo | given (wt:ℕ) (ε:Fr)
  deriving DecidableEq
def Inner.Fits (b k:ℕ):Inner→Prop
  | poly b₀ β c μ H d _ f => b₀ ^ β=b∧f≤b₀ ^ c∧μ * H=k∧(c - 1) * μ≤d
  | _ => True
structure Shape where
  (n dom b Q k e r As s m w:ℕ)
  law:Law
  clause:Clause
  (offsets half:Bool)
  inner:Inner
  pts:Points
  (first second last:Round)
  (ℓ ℓ' j:ℕ)
  ε₂:Fr
namespace Shape
variable (x:Shape)
def η:Fr:=match x.law with
  | .uniform => (1,x.Q) | .powers | .unscaled => (x.w,x.Q) | .tensor => (2,x.Q) | .given η _ => η
def c:Fr:=match x.law with
  | .given _ c => c | _ => (1,1)
def wt:ℕ:=match x.inner with
  | .direct => x.k + x.r - 1 | .poly _ _ _ _ _ d _ _ => x.k + d + x.r - 1
  | .modulo => 2 * x.k + x.r - 2 | .given wt _ => wt
def zeta:Fr:=match x.inner with
  | .poly _ β _ _ H _ extra f => (H + β * x.r - 1 + extra,f) | .given _ ε => ε | _ => (0,1)
def Fits:Prop :=
  (1≤x.k∧1≤x.e∧x.r≤2 * x.e - 2∧x.k + x.e + x.r≤x.As)∧1≤x.s∧1≤x.m∧1≤x.w ∧
  x.As≤x.dom∧x.dom≤x.n∧x.dom≤x.b∧x.b≤x.Q∧x.pts.size≤x.dom ∧
  (x.k + x.r≤x.wt + 1∧x.inner.Fits x.b x.k) ∧
  (x.e≤x.r→x.law = .uniform ∧ ¬ x.offsets)∧(x.law = .unscaled→x.e=1) ∧
  (x.clause = .a→x.m=1∧x.r < x.e∧x.inner = .direct) ∧
  (x.clause = .coprime→x.law ≠ .powers∧x.law ≠ .tensor) ∧
  (x.clause = .large→x.k + 3 * x.r≤x.As)∧(x.half→x.inner = .direct∧x.dom=x.n)
def Θ:ℕ:=if x.half then max (x.k + x.r) ((x.As + x.k) / 2) - 1 else max (x.As - 1) x.wt
def ListOK (C:ℕ→ℕ→ℕ):Prop :=
  C x.n (x.k + 2 * x.r) < (x.ℓ + 1) * C x.As (x.k + 2 * x.r)∨x.j≤x.k + 2 * x.r - 1 ∧
    (x.n - x.j:ℤ) * (x.As - (x.k + 2 * x.r - 1:ℕ)) <
      (x.ℓ' + 1) * ((x.As - x.j) ^ 2 - (x.n - x.j) * ((x.k + 2 * x.r - 1:ℕ) - x.j)) ∧
    C x.n x.j * x.ℓ' < (x.ℓ + 1) * C x.As x.j
def Holds:Prop :=
  x.Fits ∧
  (x.first.add=(x.ℓ * x.ε₂.1,x.ε₂.2)∧(x.ε₂.1=0∨x.ListOK Nat.choose)) ∧
  x.first.Holds (epsLong x.n x.As x.k x.e x.r fun ν => x.c.val * x.η.val ^ (x.s * ν)) ∧
  x.second.Holds x.zeta.val∧x.last.Holds (x.pts.q x.Θ)
end Shape
def p2 (a t:ℕ):ℕ:=a * 2 ^ t
noncomputable section
def force {α:Type} (n:ℕ) (f:ℕ→α):α:=Nat.rec (f 0) (fun m _ => f m.succ) n
lemma force_eq {α:Type} (n:ℕ) (f:ℕ→α):force n f=f n:=by cases n <;> rfl
def lin (a l:ℕ):ℕ:=Nat.rec 1 (fun i acc => Nat.mul (Nat.add a i) acc) l
lemma lin_eq (a l:ℕ):lin a l=a.ascFactorial l:=by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.ascFactorial_succ,← ih]; rfl
def asc (f:ℕ):ℕ→ℕ→ℕ:=Nat.rec lin (fun _ ih a l => Bool.rec (force (Nat.div l 2) fun h =>
  force (Nat.add a h) fun b => force (Nat.sub l h) fun m => Nat.mul (ih a h) (ih b m)) (lin a l)
  (Nat.ble l 24)) f
lemma asc_eq (f:ℕ) : ∀ a l,asc f a l=a.ascFactorial l:=by
  induction f with
  | zero => exact lin_eq
  | succ f ih =>
    intro a l
    show Bool.rec (motive:=fun _ => ℕ) (force (l / 2) fun h => force (a + h) fun b => force (l - h) fun m =>
      asc f a h * asc f b m) (lin a l) (Nat.ble l 24)=_
    simp only [force_eq,ih,lin_eq,Nat.ascFactorial_mul_ascFactorial,
      Nat.add_sub_cancel' (Nat.div_le_self _ _)]
    cases l.ble 24 <;> rfl
def ch (n k:ℕ):ℕ:=if k≤n then force (min k (n - k)) fun j => force (n - j + 1) fun a =>
  asc 20 a j / asc 20 1 j else 0
lemma ch_eq (n k:ℕ):ch n k=n.choose k:=by
  unfold ch
  split_ifs with h
  · rw [force_eq,force_eq,asc_eq,asc_eq,Nat.one_ascFactorial,
      ← Nat.choose_eq_asc_factorial_div_factorial,Nat.sub_add_cancel (by omega)]
    rcases min_choice k (n - k) with e | e <;> rw [e]
    exact Nat.choose_symm h
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 h)]
def iter (f:ℕ × ℕ × ℕ→ℕ × ℕ × ℕ):ℕ→ℕ→ℕ × ℕ × ℕ→ℕ × ℕ × ℕ
  | 0,l,s => f^[l] s
  | d + 1,l,s => bif l.ble 1 then f^[l] s else match iter f d (l / 2) s with
    | (a,b,c) => force a fun a => force b fun b => force c fun c => iter f d (l - l / 2) (a,b,c)
lemma iter_eq (f) : ∀ d l s,iter f d l s=f^[l] s
  | 0,_,_ => rfl
  | d + 1,l,s => by
    simp only [iter,force_eq,iter_eq f d,Prod.mk.eta,← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.div_le_self _ _),Bool.cond_self]
def step (n Q:ℕ) (s:ℕ × ℕ × ℕ):ℕ × ℕ × ℕ :=
  (s.1 + 3,s.2.1 * (n - s.1) / (s.1 + 1) * (n - (s.1 + 1)) / (s.1 + 2) * (n - (s.1 + 2)) / (s.1 + 3),
    (s.2.2 + s.2.1) * Q)
lemma step_iter (n Q a j:ℕ):(step n Q)^[j] (a,n.choose a,0) =
    (a + 3 * j,n.choose (a + 3 * j),∑ ω∈range j,n.choose (a + 3 * ω) * Q ^ (j - ω)):=by
  have h : ∀ a,n.choose a * (n - a) / (a + 1)=n.choose (a + 1):=fun a => by
    rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ a.succ_pos]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,step,h,h,h,sum_range_succ,add_mul,sum_mul,
      Nat.add_sub_cancel_left,pow_one]
    refine Prod.ext rfl (Prod.ext rfl (congrArg (· + _) (sum_congr rfl fun ω hω => ?_)))
    rw [mul_assoc,← pow_succ,Nat.sub_add_comm (mem_range.1 hω).le]
def Round.check (ρ:Round) (ε:Fr):Bool :=
  force (ε.2 * ρ.add.2 * ρ.mul.2) fun d => d != 0 &&
    ((((ε.1 * ρ.add.2 + ρ.add.1 * ε.2) * ρ.mul.1 * 2 ^ 600 + d - 1) / d) ^ ρ.target.2 *
      2 ^ ρ.target.1).ble ((2 ^ 600) ^ ρ.target.2)
lemma Round.sound {ρ:Round} {ε:Fr} (h:ρ.check ε) {y:ℝ} (h0:0≤y) (hy:y≤ε.val) :
    ρ.Holds y:=by
  simp only [check,force_eq,Bool.and_eq_true,bne_iff_ne,Nat.ble_eq] at h
  obtain ⟨hd,h⟩:=h
  generalize 600=v at h
  set m:=(ε.1 * ρ.add.2 + ρ.add.1 * ε.2) * ρ.mul.1 with hm
  set d:=ε.2 * ρ.add.2 * ρ.mul.2 with hd'
  have h1:m * 2 ^ v≤(m * 2 ^ v + d - 1) / d * d:=by
    have:=Nat.lt_div_mul_add (a:=m * 2 ^ v + d - 1) (Nat.pos_of_ne_zero hd)
    omega
  generalize (m * 2 ^ v + d - 1) / d=u at h h1
  have h2:(y + ρ.add.val) * ρ.mul.val≤u / 2 ^ v:=by
    have a:(ε.2:ℝ)≠0:=by exact_mod_cast left_ne_zero_of_mul (left_ne_zero_of_mul hd)
    have b:(ρ.add.2:ℝ)≠0:=by exact_mod_cast right_ne_zero_of_mul (left_ne_zero_of_mul hd)
    refine (mul_le_mul_of_nonneg_right (add_le_add_left hy _) (by unfold Fr.val; positivity)).trans ?_
    rw [Fr.val,Fr.val,Fr.val,div_add_div _ _ a b,div_mul_div_comm,mul_comm (ε.2:ℝ) ρ.add.1,
      div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd) (by positivity)]
    exact_mod_cast h1
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold Fr.val; positivity) h2 _)
    (by positivity)).trans ?_
  rw [div_pow,div_mul_eq_mul_div,div_le_one (by positivity)]
  exact_mod_cast h
def Points.fr (Θ:ℕ):Points→Fr
  | strata l => (Θ ^ (l.map (·.2)).sum,
      (l.map (·.2)).sum ^ (l.map (·.2)).sum * (l.map fun p => p.1 ^ p.2).prod)
  | integer n t => ((Θ / t) ^ t * (Θ / t + 1) ^ (Θ % t),(Θ / t) ^ (Θ % t) * n ^ t)
  | two n t n' t' => ((range (n + 1)).sup fun x => ch x t * ch (Θ - x) t',ch n t * ch n' t')
  | independent n t => (Θ ^ t,n ^ t)
  | distinct n t => (ch Θ t,ch n t)
lemma Points.q_eq (Θ:ℕ) (p:Points):p.q Θ=(p.fr Θ).val:=by
  cases p <;> simp only [q,fr,Fr.val,ch_eq,div_pow,← mul_div_assoc,div_div,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
namespace Shape
variable (x:Shape)
def e1:Fr:=force (ch (x.As - (x.r + 1)) (x.k + x.e - 1)) fun d =>
  (x.c.1 * (ch x.n (x.k + x.e - 1 + (x.r + 1)) * x.η.1 ^ (x.s * (x.r + 1)) + d *
    (iter (step x.n (x.η.2 ^ x.s)) 20 (x.r + 1 - x.e) (x.k + 1,ch x.n (x.k + 1),0)).2.2),
    x.c.2 * (d * x.η.2 ^ (x.s * (x.r + 1))))
instance (C:ℕ→ℕ→ℕ):Decidable (x.ListOK C):=by unfold ListOK; infer_instance
instance (b k:ℕ) (i:Inner):Decidable (i.Fits b k):=by
  cases i <;> unfold Inner.Fits <;> infer_instance
instance:Decidable x.Fits:=by unfold Fits; infer_instance
def check:Bool :=
  decide (x.first.add=(x.ℓ * x.ε₂.1,x.ε₂.2)∧(x.ε₂.1=0∨x.ListOK ch)) &&
  decide x.Fits && decide ((x.r < x.e∨x.η.1=1)∧0 < x.η.2) &&
  x.first.check x.e1 && x.second.check x.zeta && x.last.check (x.pts.fr x.Θ)
theorem sound (h:x.check):x.Holds:=by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2,h3⟩,h4⟩,h5⟩,h6⟩:=h
  refine ⟨h1,funext₂ ch_eq ▸ h0,Round.sound h4 (by unfold epsLong bin Fr.val; positivity) ?_,
    Round.sound h5 (by unfold Fr.val; positivity) le_rfl,
    Round.sound h6 (by rw [Points.q_eq]; unfold Fr.val; positivity) (Points.q_eq _ _).le⟩
  replace h1:=h1.1
  have hd:(0:ℝ) < (x.As - (x.r + 1)).choose (x.k + x.e - 1):=by
    exact_mod_cast Nat.choose_pos (by omega)
  have hb:(0:ℝ) < x.η.2:=by exact_mod_cast h3
  simp only [epsLong,e1,force_eq,iter_eq,ch_eq,step_iter,Fr.val,bin]
  push_cast
  rw [mul_div_mul_comm,add_div,mul_add (_ / _:ℝ),mul_div_mul_left _ _ hd.ne',sum_div,mul_sum]
  refine add_le_add (le_of_eq (by rw [div_pow]; ring)) (sum_le_sum fun ω hω => ?_)
  have hω:=mem_range.1 hω
  rw [h2.resolve_left (by omega),mul_left_comm,show x.k + ω + (2 * ω + 1)=x.k + 1 + 3 * ω by omega,
    show x.s * (x.r + 1)=x.s * (x.e + ω) + x.s * (x.r + 1 - x.e - ω) by
      rw [← mul_add]; congr 1; omega,pow_add,← pow_mul,mul_div_mul_right _ _ (by positivity),
    Nat.cast_one,one_div,inv_pow,← div_eq_mul_inv]
  gcongr
  exact div_le_self (by positivity) (by exact_mod_cast Nat.choose_pos (by omega))
theorem sound_all {l:List Shape} (h:l.all check) : ∀ x∈l,x.Holds :=
  fun x hx => x.sound (List.all_eq_true.1 h x hx)
end Shape
def eps1Q (n As k e r:ℕ) (p:ℕ→ℚ):ℚ :=
  ch n (k + e - 1 + (r + 1)) / ch (As - (r + 1)) (k + e - 1) * p (r + 1) +
    ∑ ω∈range (r + 1 - e),ch n (k + ω + (2 * ω + 1)) / ch (As - (2 * ω + 1)) (k + ω) * p (e + ω)
lemma eps1_cast (n As k e r:ℕ) (p:ℕ→ℚ):epsLong n As k e r (fun ν => p ν)=eps1Q n As k e r p:=by
  simp only [epsLong,eps1Q,bin,ch_eq]
  push_cast
  rfl
lemma running:let Q:ℝ:=2 ^ 64; let η:ℝ:=210 / Q + (1 - 210 / Q) / Q
    epsLong 230685 729 414 106 105 (fun ν => (211 / Q) ^ ν)≤1 / 2 ^ 141 ∧
    epsLong 230685 645 414 116 115 (fun ν => (211 / Q) ^ ν)≤1 / 2 ^ 133 ∧
    epsLong 230685 607 414 97 96 (fun ν => 211 / Q ^ ν)≤1 / 2 ^ 129 ∧
    epsLong 230685 607 414 97 96 (fun ν => 1 / Q ^ ν)≤1 / 2 ^ 137 ∧
    epsLong 230685 569 414 63 91 (fun ν => 1 / Q ^ ν + 210 / Q ^ 93)≤1 / 2 ^ 129 ∧
    epsLong 230685 592 414 71 107 (fun ν => η ^ ν)≤1 / 2 ^ 134:=by
  have h:let Q:ℚ:=2 ^ 64; let η:ℚ:=210 / Q + (1 - 210 / Q) / Q
      eps1Q 230685 729 414 106 105 (fun ν => (211 / Q) ^ ν)≤1 / 2 ^ 141 ∧
      eps1Q 230685 645 414 116 115 (fun ν => (211 / Q) ^ ν)≤1 / 2 ^ 133 ∧
      eps1Q 230685 607 414 97 96 (fun ν => 211 / Q ^ ν)≤1 / 2 ^ 129 ∧
      eps1Q 230685 607 414 97 96 (fun ν => 1 / Q ^ ν)≤1 / 2 ^ 137 ∧
      eps1Q 230685 569 414 63 91 (fun ν => 1 / Q ^ ν + 210 / Q ^ 93)≤1 / 2 ^ 129 ∧
      eps1Q 230685 592 414 71 107 (fun ν => η ^ ν)≤1 / 2 ^ 134:=by decide +kernel
  simp only [← Rat.cast_le (K:=ℝ),← eps1_cast] at h
  push_cast at h
  exact h
end
end PolyMultLevels
end
section
open Polynomial Finset
open scoped Classical NNReal
namespace PolyMultLevels
noncomputable abbrev rat {E:Type} [Field E] (p:E[X]):RatFunc E:=algebraMap E[X] (RatFunc E) p
noncomputable def subst {B₀ L:Type} [Field B₀] [Field L] [Algebra B₀ L] (φ:RatFunc B₀) (t:L):L :=
  aeval t φ.num / aeval t φ.denom
inductive Proto (Out:Type):Type 1
  | done (o:Out)
  | send (Msg:Type) (next:Msg→Proto Out)
  | coin (ε:ℝ≥0) (Ch:Type) [Fintype Ch] (next:Ch→Proto Out)
namespace Proto
variable {Out Out':Type}
def bind:Proto Out→(Out→Proto Out')→Proto Out'
  | done o,f => f o
  | send Msg next,f => send Msg fun m => (next m).bind f
  | @coin _ ε Ch _ next,f => coin ε Ch fun c => (next c).bind f
def RBR (good:Out→Prop):Proto Out→Prop
  | done o => good o
  | send _ next => ∀ m,RBR good (next m)
  | @coin _ ε Ch _ next => ∃ bad:Ch→Prop,Pr bad≤ε ∧ ∀ c,¬ bad c→RBR good (next c)
def All (good:Out→Prop):Proto Out→Prop
  | done o => good o
  | send _ next => ∀ m,All good (next m)
  | @coin _ _ _ _ next => ∀ c,All good (next c)
def Complete (good:Out→Prop):Proto Out→Prop
  | done o => good o
  | send _ next => ∃ m,Complete good (next m)
  | @coin _ _ _ _ next => ∀ c,Complete good (next c)
inductive Sum:Proto Out→Proto Out→Proto Out→Prop
  | done (o:Out):Sum (.done o) (.done o) (.done o)
  | send {Msg:Type} {n n' n'':Msg→Proto Out}:(∀ m,Sum (n m) (n' m) (n'' m)) →
      Sum (.send Msg n) (.send Msg n') (.send Msg n'')
  | coin {ε ε':ℝ≥0} {Ch:Type} [Fintype Ch] {n n' n'':Ch→Proto Out} :
      (∀ c,Sum (n c) (n' c) (n'' c))→Sum (.coin ε Ch n) (.coin ε' Ch n') (.coin (ε + ε') Ch n'')
def Prover:Proto Out→Type
  | done _ => Unit
  | send Msg next => Σ m:Msg,Prover (next m)
  | @coin _ _ Ch _ next => ∀ c:Ch,Prover (next c)
noncomputable def failure (good:Out→Prop):(π:Proto Out)→π.Prover→ℝ
  | done o,_ => if good o then 0 else 1
  | send _ next,p => failure good (next p.1) p.2
  | @coin _ _ Ch _ next,p => (∑ c,failure good (next c) (p c)) / Fintype.card Ch
def Total:Proto Out→ℝ→Prop
  | done _,e => 0≤e
  | send _ next,e => ∀ m,Total (next m) e
  | @coin _ ε _ _ next,e => ε≤e ∧ ∀ c,Total (next c) (e - ε)
end Proto
structure Outcome (St Wit:Type) where
  st:St
  accept:Prop
  extracted:Option Wit
def Proto.Knowledge {St Wit:Type} (Rel:St→Wit→Prop) (π:Proto (Outcome St Wit)):Prop :=
  π.RBR fun o => o.accept → ∃ w∈o.extracted,Rel o.st w
def Proto.Doomed {St Wit:Type} (Rel:St→Wit→Prop):Proto (Outcome St Wit)→Prop
  | done o => ¬ o.accept
  | send _ next => ∀ m,Doomed Rel (next m)
  | @coin _ ε _ _ next =>
    (∃ st w,Rel st w ∧ ∀ c,(next c).All fun o => o.st=st∧o.extracted=some w) ∨
      Pr (fun c => ¬ Doomed Rel (next c))≤ε
section Compile
variable {B K L W M R Ch Q St Wit:Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom:Finset B} {s:ℕ}
def FirstRound (Off:Set (Fin s→M→Dom→K)) (z:Ch→Fin s→W→K[X]) (N As:ℕ)
    (Concl:(W→M→Dom→B)→Finset Dom→Prop) (ε:ℝ):Prop :=
  ∀ U₀∈Off,∀ U,Pr (fun χ => ¬ ForAllResponses N As U₀ U (z χ) (Concl U))≤ε
def LastRound (pts:Q→Set Dom) (Θ:ℕ) (ε:ℝ):Prop :=
  ∀ T:Finset Dom,(Finset.card T)≤Θ→Pr (fun q => pts q ⊆ T)≤ε
def stratified {t:ℕ} (str:Fin t→Finset Dom) (x : ∀ q,str q):Set Dom :=
  Set.range fun q => (x q:Dom)
def IsFr (k r:ℕ) (φ:R→RatFunc B):Prop :=
  ∃ (D:B[X]) (P:R→B[X]),D≠0∧D.natDegree≤r ∧
    ∀ i,(P i).degree < (k + r:ℕ)∧φ i=rat (P i) / rat D
structure Solver (k r:ℕ) (Dom:Finset B) (W M:Type) where
  D:(W→M→Dom→B)→Finset Dom→B[X]
  P:(W→M→Dom→B)→Finset Dom→W × M→B[X]
  spec : ∀ U S,CommonDenom k r U S→Frac k r S (fun i => U i.1 i.2) (D U S) (P U S)
noncomputable def Solver.fracs {k r:ℕ} (A:Solver k r Dom W M) (U:W→M→Dom→B)
    (S:Finset Dom) (i:W × M):RatFunc B:=rat (A.P U S i) / rat (A.D U S)
structure Final (R L:Type) [Field L] where
  ok:Prop
  eqs:Set (MvPolynomial R L[X])
noncomputable def atPoint (E:MvPolynomial R L[X]) (x:Dom) (v:R→B):L :=
  ev (MvPolynomial.aeval (fun i => C (algebraMap B L (v i))) E) x
noncomputable def atFracs (E:MvPolynomial R L[X]) (φ:R→RatFunc B):RatFunc L :=
  MvPolynomial.aeval (fun i => subst (φ i) (rat X)) E
noncomputable def wt (k r:ℕ) (E:MvPolynomial R L[X]):ℕ :=
  E.support.sup fun b =>
    (E.coeff b).natDegree + (∑ i,b i) * (k + r - 1) + (E.totalDegree - ∑ i,b i) * r
def SoundForFractions (k r Θ:ℕ) (Rd:(R→RatFunc B)→Option Wit) (Rel:Wit→Prop)
    (π:Proto (Final R L)):Prop :=
  ∀ φ,IsFr k r φ→(¬ ∃ w∈Rd φ,Rel w) →
    π.RBR fun o => ¬ o.ok ∨ ∃ E∈o.eqs,wt k r E≤Θ∧atFracs E φ≠0
structure State (St W M L:Type) [Field L] (Dom:Finset B) where
  st:St
  U:W→M→Dom→B
  S:Finset Dom
  fin:Final (W × M) L
def State.accepts (p:State St W M L Dom) (T:Set Dom):Prop :=
  p.fin.ok ∧ ∀ x∈T,x∈p.S ∧ ∀ E∈p.fin.eqs,atPoint E x (fun i => p.U i.1 i.2 x)=0
noncomputable def respond (U₀:Fin s→M→Dom→K) (U:W→M→Dom→B) (z:Fin s→W→K[X])
    (N:ℕ) (π:St→Proto (Final (W × M) L)):Proto (State St W M L Dom) :=
  .send (Fin s→M→degreeLT K N) fun g =>
  .send St fun st =>
  (π st).bind fun o =>
  .done ⟨st,U,agree U₀ U z fun a c => g a c,o⟩
noncomputable def commit (Off:Set (Fin s→M→Dom→K)) (ε₁:ℝ≥0) (z:Ch→Fin s→W→K[X])
    (N:ℕ) (π:Ch→St→Proto (Final (W × M) L)):Proto (State St W M L Dom) :=
  .send (Off × (W→M→Dom→B)) fun U =>
  .coin ε₁ Ch fun χ =>
  respond U.1.1 U.2 (z χ) N (π χ)
noncomputable def points (εq:ℝ≥0) (pts:Q→Set Dom)
    (ext:(W→M→Dom→B)→Finset Dom→Option Wit) (p:State St W M L Dom) :
    Proto (Outcome St Wit) :=
  .coin εq Q fun q => .done ⟨p.st,p.accepts (pts q),ext p.U p.S⟩
noncomputable def compile (Off:Set (Fin s→M→Dom→K)) (ε₁:ℝ≥0) (z:Ch→Fin s→W→K[X])
    (N:ℕ) (π:Ch→St→Proto (Final (W × M) L)) (εq:ℝ≥0) (pts:Q→Set Dom)
    (ext:(W→M→Dom→B)→Finset Dom→Option Wit):Proto (Outcome St Wit) :=
  (commit Off ε₁ z N π).bind (points εq pts ext)
noncomputable def compileSubset (ε₁:ℝ≥0) (z:Ch→Fin s→W→K[X]) (N:ℕ)
    (π : ∀ J:Finset M,St→Proto (Final (W × J) L)) (εq:ℝ≥0) (pts:Q→Set Dom)
    (ext : ∀ J:Finset M,(W→J→Dom→B)→Finset Dom→Option Wit):Proto (Outcome St Wit) :=
  .send ((Fin s→M→Dom→K) × (W→M→Dom→B)) fun U =>
  .coin ε₁ Ch fun χ =>
  .send (Finset M) fun J =>
  (respond (fun a (c:J) => U.1 a c) (fun i (c:J) => U.2 i c) (z χ) N (π J)).bind
    (points εq pts (ext J))
def State.Columns (p:State St W M L Dom) (k r:ℕ) (Rd:(W × M→RatFunc B)→Option Wit)
    (Rel:St→Wit→Prop) (εq:ℝ) (pts:Q→Set Dom):Prop :=
  ∀ 𝒜:Finset Dom,εq < Pr (fun q => p.accepts (pts q)∧pts q ⊆ 𝒜) →
    CommonDenom k r p.U (p.S∩𝒜) ∧ ∀ D P,Frac k r (p.S∩𝒜) (fun i => p.U i.1 i.2) D P →
      ∃ w∈Rd fun i => rat (P i) / rat D,Rel p.st w
def fracList (k r As:ℕ) (U:R→Dom→B):Set (R→RatFunc B) :=
  {φ | ∃ S D P,As≤(Finset.card S)∧Frac k r S U D P∧φ=fun i => rat (P i) / rat D}
noncomputable def linEq (g:L[X]) (Mu:R→ L[X]):MvPolynomial R L[X] :=
  MvPolynomial.C g - ∑ i,MvPolynomial.C (Mu i) * MvPolynomial.X i
end Compile
section Second
variable {B₀ B F I R J:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J]
structure Split (B₀ B I:Type) [Field B₀] [Field B] [Algebra B₀ B] (μ:ℕ) where
  sg:B[X]
  monic:sg.Monic
  deg:sg.natDegree=μ
  pos:0 < μ
  b:Module.Basis I B₀ (degreeLT B μ)
variable {μ:ℕ} (σ:Split B₀ B I μ)
noncomputable def Split.asm (f:I→B₀[X]):B[X] := ∑ u,σ.b u * aeval σ.sg (f u)
noncomputable def Split.cmp (p:B[X]):I→B₀[X]:=Function.invFun σ.asm p
noncomputable def Split.asmRat (φ:I→RatFunc B₀):RatFunc B :=
  ∑ u,rat (σ.b u) * subst (φ u) (rat σ.sg)
noncomputable def Split.cmpRat (φ:RatFunc B):I→RatFunc B₀:=Function.invFun σ.asmRat φ
noncomputable def fold (y:J→F) (f:J→B₀[X]):F[X] :=
  ∑ j,C (y j) * (f j).map (algebraMap B₀ F)
noncomputable def foldRat (y:J→F) (φ:J→RatFunc B₀):RatFunc F :=
  ∑ j,rat (C (y j)) * subst (φ j) (rat X)
structure Realises (ζ:F) (y:R × I→F) (d:ℕ) (Φ:B[X]→F) (Mu:R→B[X]):Prop where
  add : ∀ p p',Φ (p + p')=Φ p + Φ p'
  semi : ∀ (q:B₀[X]) p,Φ (aeval σ.sg q * p)=aeval ζ q * Φ p
  deg : ∀ i,(Mu i).natDegree≤d
  weight : ∀ i u,Φ (Mu i * σ.b u)=y (i,u)
noncomputable def digit (sg:B[X]):ℕ→B[X]→B[X]
  | 0,p => p %ₘ sg
  | a + 1,p => digit sg a (p /ₘ sg)
noncomputable def Split.lam (τ:B →ₗ[B₀] B₀) (p:B[X]):B₀[X] :=
  ∑ a∈range (p.natDegree + 1),monomial a (τ ((digit σ.sg a p).coeff (μ - 1)))
def Split.IsDual (τ:B →ₗ[B₀] B₀) (bs:I→B[X]):Prop :=
  (∀ u,(bs u).degree < μ) ∧ ∀ u v,σ.lam τ (bs u * σ.b v)=if u=v then 1 else 0
def IsGenerator (B₀:Type) [Field B₀] [Algebra B₀ F] (ζ:F):Prop :=
  IntermediateField.adjoin B₀ {ζ} = ⊤
noncomputable def rep (B₀:Type) [Field B₀] [Algebra B₀ F] (ζ y:F):B₀[X] :=
  Classical.epsilon fun q => q.degree < Module.finrank B₀ F∧aeval ζ q=y
noncomputable def Split.multiplier (bs:I→B[X]) (y:R × I→F) (ζ:F) (i:R):B[X] :=
  ∑ u,bs u * aeval σ.sg (rep B₀ ζ (y (i,u)))
noncomputable def passing {Dom:Finset B} (S:Finset Dom) (U:R→Dom→B) (Mu:R→B[X])
    (g₂:B[X]):Finset Dom:={x∈S | ev g₂ x = ∑ i,ev (Mu i) x * U i x}
end Second
section Tables
variable {B₀ B F I R J O:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ:ℕ}
abbrev Table (B₀ J:Type) [Field B₀] (H:ℕ):Type:=J→degreeLT B₀ H
def S1 {H:ℕ} (Rel:Table B₀ J H→Prop) (π:Proto O) (y:O→J→F) (Adm:O→Set F[X]) :
    Prop := ∀ f,¬ Rel f→π.RBR fun o => fold (y o) (fun j => (f j:B₀[X]))∉Adm o
def S2 (B₀:Type) [Field B₀] [Algebra B₀ F] (π:Proto O) (y:O→J→F):Prop :=
  ∀ l:J→B₀,l≠0→π.RBR fun o => ∑ j,y o j * algebraMap B₀ F (l j)≠0
noncomputable def Split.table (σ:Split B₀ B I μ) (H:ℕ) (φ:R→RatFunc B) :
    Option (Table B₀ (R × I) H) :=
  if h : ∃ f:Table B₀ (R × I) H,∀ i,φ i=rat (σ.asm fun u => f (i,u)) then some h.choose
  else none
structure Projection (B₀:Type) [Field B₀] (H:ℕ) where
  pr:RatFunc B₀ →ₗ[B₀] degreeLT B₀ H
  fix : ∀ f:degreeLT B₀ H,pr (rat f)=f
noncomputable def second (π:Proto O) (Adm:O→Set F[X]) (H:ℕ) (εζ:ℝ≥0) (Z:Finset F)
    (k₂:ℕ) (Φ:O→F→B[X]→F) (Mu:O→F→R→B[X]):Proto (Final R B) :=
  π.bind fun o =>
  .send (degreeLT F H) fun h =>
  .coin εζ Z fun ζ =>
  .send (degreeLT B k₂) fun g₂ =>
  .done ⟨h.1∈Adm o∧Φ o ζ g₂=h.1.eval ζ.1,{linEq g₂ (Mu o ζ)}⟩
noncomputable def polys (k:ℕ) (φ:R→RatFunc B₀):Option (Table B₀ R k) :=
  if h : ∃ f:Table B₀ R k,∀ i,φ i=rat (f i) then some h.choose else none
noncomputable def direct (π:Proto O) (y:O→R→F) (Adm:O→Set F[X]) (k:ℕ) :
    Proto (Final R F) :=
  π.bind fun o =>
  .send (degreeLT F k) fun h =>
  .done ⟨h.1∈Adm o,{linEq h fun i => C (y o i)}⟩
noncomputable def modulo (sg:B[X]) (φ:R→RatFunc B):Option (R→AdjoinRoot sg) :=
  if h : ∃ (f:R→AdjoinRoot sg) (D:B[X]) (P:R→B[X]),IsCoprime D sg∧D≠0 ∧
    ∀ i,φ i=rat (P i) / rat D ∧ .mk sg D * f i = .mk sg (P i) then some h.choose else none
noncomputable def reading (sg:B[X]) (π:Proto O) (Mu:O→R→B[X])
    (Adm:O→Set (AdjoinRoot sg)) (k₂:ℕ):Proto (Final R B) :=
  π.bind fun o =>
  .send (degreeLT B k₂) fun g₂ =>
  .done ⟨.mk sg g₂∈Adm o,{linEq g₂ (Mu o)}⟩
noncomputable def decode {Dom:Finset B} (k r:ℕ) (U:R→Dom→B) (S:Finset Dom) :
    Option (Table B R k) :=
  if h : ∃ f:Table B R k,∀ i,#{x∈S | ev (f i:B[X]) x≠U i x}≤r then some h.choose
  else none
inductive Folds (a:ℕ) (y:O→R→F) :
    Proto O→Proto O→(n:ℕ)→(R→MvPolynomial (Fin n) F)→Prop
  | done (o:O):Folds a y (.done o) (.done o) 0 fun i => .C (y o i)
  | send {Msg:Type} {next next':Msg→Proto O} {n v} :
    (∀ m,Folds a y (next m) (next' m) n v)→Folds a y (.send Msg next) (.send Msg next') n v
  | other {ε:ℝ≥0} {Ch:Type} [Fintype Ch] {next next':Ch→Proto O} {n v} :
    (∀ c,Folds a y (next c) (next' c) n v)→Folds a y (.coin ε Ch next) (.coin ε Ch next') n v
  | fold {ε:ℝ≥0} {Al:Finset F} {next next':Al→Proto O} {n v} (δ:ℕ) :
    (∀ i,(v i).degreeOf 0≤δ) →
    (∀ ξ:Al,Folds a y (next ξ) (next' ξ) n fun i =>
      MvPolynomial.aeval (Fin.cons (.C ξ) .X) (v i)) →
    Folds a y (.coin ε Al next) (.coin (ε + a * δ / (Finset.card Al)) Al next') (n + 1) v
inductive FoldsAfter (B:Type) [Field B] [Algebra B F] (a:ℕ) (y:O→R→F) :
    Proto O→Proto O→Prop
  | start {π π' n v}:LinearIndependent B v→Folds a y π π' n v→FoldsAfter B a y π π'
  | send {Msg:Type} {next next':Msg→Proto O}:(∀ m,FoldsAfter B a y (next m) (next' m)) →
    FoldsAfter B a y (.send Msg next) (.send Msg next')
  | coin {ε:ℝ≥0} {Ch:Type} [Fintype Ch] {next next':Ch→Proto O} :
    (∀ c,FoldsAfter B a y (next c) (next' c))→FoldsAfter B a y (.coin ε Ch next) (.coin ε Ch next')
end Tables
end PolyMultLevels
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
abbrev Vec (B W:Type) [Field B]:=B[X] × (W→B[X])
section Claims
variable (B:Type) [Field B] {W:Type} [Fintype W]
  (R:Type) [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
def Gap (c:ℕ):Prop :=
  ∀ p:B[X],Irreducible p→p∣minpoly B (Algebra.lsmul B B R (X:B[X]))→c≤p.natDegree
variable {R}
noncomputable def ord (v:R):ℕ:=sInf {m | ∃ G:B[X],G.Monic∧G • v=0∧G.natDegree=m}
variable {B}
noncomputable def inv (Z:B[X]):R →ₗ[B[X]] R:=Ring.inverse (algebraMap B[X] (End B[X] R) Z)
noncomputable def defect (ψ:W→R) (v:R):Vec B W →ₗ[B[X]] R where
  toFun φ := ∑ i,φ.2 i • ψ i - φ.1 • v
  map_add' a b:=by simp [add_smul,sum_add_distrib]; abel
  map_smul' c a:=by simp [smul_sub,smul_sum,mul_smul]
noncomputable def quo (ψ:W→R) (v:R) (a:B) (u:W→B):R :=
  inv (C a - X) (defect ψ v (1,fun i => C (u i)))
end Claims
section Fractions
variable {B W ι:Type} [Field B] [Fintype W] [Fintype ι] (d:ℕ) (x:ι→B) (U:ι→W→B)
def Tr (S:Finset ι):Prop:=Set.InjOn x S
noncomputable def Z (S:Finset ι):B[X] := ∏ p∈S,(X - C (x p))
noncomputable def nrm (φ:Vec B W):ℕ:=max φ.1.natDegree (univ.sup fun i => (φ.2 i).natDegree - d)
def IsFrac (φ:Vec B W):Prop:=φ.1.Monic ∧ ∀ g:B[X],g∣φ.1→(∀ i,g∣φ.2 i)→IsUnit g
def Fits (φ:Vec B W) (p:ι):Prop := ∀ i,φ.1.eval (x p) * U p i=(φ.2 i).eval (x p)
noncomputable def miss (As:ℕ) (φ:Vec B W):ℕ:=As - #(({p | Fits x U φ p}:Finset ι).image x)
def Cand (As r:ℕ) (φ:Vec B W):Prop:=IsFrac φ∧nrm d φ + miss x U As φ≤r
def Lev (S:Finset ι) (j:ℕ):Submodule B (Vec B W) where
  carrier:={φ | φ.1.degree < j∧(∀ i,(φ.2 i).degree < (d + j:ℕ)) ∧ ∀ p∈S,Fits x U φ p}
  zero_mem':=by simp [Fits,← Nat.cast_add,- Nat.cast_add]
  add_mem':=fun ha hb => ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1),
    fun i => (degree_add_le _ _).trans_lt (max_lt (ha.2.1 i) (hb.2.1 i)),
    fun p h i => by simp [add_mul,ha.2.2 p h i,hb.2.2 p h i]⟩
  smul_mem':=fun c a ha => ⟨(degree_smul_le _ _).trans_lt ha.1,
    fun i => (degree_smul_le _ _).trans_lt (ha.2.1 i),fun p h i => by simp [mul_assoc,ha.2.2 p h i]⟩
def VS (S:Finset ι):Submodule B (Vec B W):=Lev d x U S ((Finset.card S) - d)
def Rank2 (𝒦:Submodule B (Vec B W)):Prop :=
  ∃ a∈𝒦,∃ b∈𝒦,LinearIndependent B[X] ![a,b]
noncomputable def bvec (T:Finset ι) (φ₁ φ₂:Vec B W) (i:W):B[X] :=
  (φ₁.1 * φ₂.2 i - φ₂.1 * φ₁.2 i) /ₘ Z x T
variable {M:Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
  (O:Finset W) (ψ:W→M) (v:M)
noncomputable def kerOn (𝒲:Submodule B (Vec B W)):Submodule B (Vec B W) :=
  𝒲 ⊓ (LinearMap.ker (defect ψ v)).restrictScalars B
noncomputable def word (p:ι):M × (O→B):=(quo ψ v (x p) (U p),fun i => U p i)
def Agrees {s:ℕ} (γ:M × (O→B) →ₗ[B] Fin s→B) (g:Fin s→degreeLT B d) (p:ι):Prop :=
  ∀ a,(g a).1.eval (x p)=γ (word x U O ψ v p) a
noncomputable def NS (S:Finset ι):Submodule B (Vec B W) :=
  kerOn ψ v (VS d x U S) ⊓
    ⨅ i:O,(degreeLT B ((Finset.card S) - 1)).comap (LinearMap.proj i.1 ∘ₗ LinearMap.snd B B[X] (W→B[X]))
noncomputable def syn (S:Finset ι):Vec B W →ₗ[B] M × (O→B) where
  toFun φ:=(inv (Z x S) (defect ψ v φ),fun i => - (φ.2 i).coeff ((Finset.card S) - 1))
  map_add' a b:=by ext <;> simp; ring
  map_smul' c a:=by
    ext
    · simp only [RingHom.id_apply,Prod.smul_fst]
      rw [LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower]
    · simp
noncomputable def IS (S:Finset ι):Submodule B (M × (O→B)):=(VS d x U S).map (syn x O ψ v S)
noncomputable def cost (S:Finset ι):ℕ:=finrank B (IS d x U O ψ v S)
end Fractions
noncomputable instance finLin {B A G:Type} [Field B] [AddCommGroup A] [Module B A] [Finite A]
    [AddCommGroup G] [Module B G] [Finite G]:Fintype (A →ₗ[B] G) :=
  @Fintype.ofFinite _ (Finite.of_injective _ DFunLike.coe_injective)
section Numbers
variable (Q n d s As r:ℕ)
noncomputable def w0:ℝ:=Real.exp (n / Q ^ s)
noncomputable def bb (ν:ℕ):ℝ:=n.choose (d + ν) / (As - ν).choose d
noncomputable def wt (i u:ℕ):ℝ:=w0 Q n s * n ^ u / u.factorial / Q ^ (s * (i + u))
noncomputable def Lj (i u j:ℕ):ℝ :=
  (Q ^ (2 * i + 2 - j) - 1) / (Q - 1) * (n.choose (d + j) / (As - u).choose (d + j))
noncomputable def LL (i u:ℕ):ℝ:=sInf (Lj Q n d As i u '' Set.Ioc i (min (2 * i + 1) (As - d - u)))
def types:Finset (ℕ × ℕ):={t∈range (r + 1) ×ˢ range (r + 1) | t.1 + t.2≤r}
def costs:Finset ℕ:={ν∈range (r + 1) | d + ν + 2≤As}
noncomputable def Lw (cap:ℝ) (t:ℕ × ℕ):ℝ:=LL Q n d As t.1 t.2 * min cap (wt Q n s t.1 t.2)
noncomputable def epsLong (ε' ε'':ℝ) (a:ℕ) (δ:ℝ):ℝ :=
  (∑ t∈types r,Lw Q n d s As ε' t) ^ 2 / ε' ^ 2 * ((d + 2 * r:ℕ) / a + δ) +
    δ / ε'' * (Q / (Q - 1)) ^ 2 * ∑ ν∈costs d As r,Q ^ (2 * ν) / Q ^ (s * ν) * bb n d As (ν + 2)
noncomputable def epsG (r₀ c':ℕ) (ε' ε'':ℝ):ℝ :=
  bb n d As (r + 1) / Q ^ (s * (r + 1)) + ε' + ε'' + w0 Q n s / Q ^ (s * min (r₀ + 1) c')
noncomputable def epsLongG (ε' ε'' cap:ℝ) (col:ℕ→ℝ) (j:ℕ→ℕ) (sp:ℕ→ℝ):ℝ :=
  ∑ t∈types r,∑ t'∈types r,
      Lw Q n d s As cap t * Lw Q n d s As cap t' / ε' ^ 2 * col (d + t.1 + t'.1) +
    ∑ ν∈costs d As r,
      sp ν / (ε'' * Q ^ (s * ν)) * (n.choose (d + j ν) / (As - ν - 2).choose (As - d - j ν))
noncomputable def omega (c:ℕ) (cap:ℝ):ℝ:=(w0 Q n s / cap) ^ (1 / c:ℝ) / Q ^ s
end Numbers
section Samples
variable {B W ι Ω:Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  {R:Ω→Type} [∀ o,AddCommGroup (R o)] [∀ o,Module B (R o)] [∀ o,Module B[X] (R o)]
  [∀ o,IsScalarTower B B[X] (R o)] [∀ o,Finite (R o)]
  (d:ℕ) (x:ι→B) (U:ι→W→B) (ψ : ∀ o,W→R o)
variable (B) in
def Col (db:ℕ) (ω col:ℝ):Prop :=
  0≤col ∧ ∀ b:W→B[X],b≠0→(∀ i,(b i).natDegree≤db) →
    Ex (fun o => ω ^ ord B (∑ i,b i • ψ o i))≤col
def Sp (j ν:ℕ) (sp:ℝ):Prop :=
  0≤sp ∧ ∀ T,Tr x T→(Finset.card T)=d + j→Pr (fun o => ∃ v:R o,
    finrank B (VS d x U T)≤finrank B (kerOn (ψ o) v (VS d x U T)) + ν ∧
      Rank2 (kerOn (ψ o) v (VS d x U T)))≤sp
def Found {R R':Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] {s:ℕ}
    (As m r₀:ℕ) (O:Finset W) (ψ:W→R) (v:R) (ψ':W→R') (v':R') (φs:Option (Vec B W))
    (γ:(R × R') × (O→B) →ₗ[B] Fin s→B):Prop :=
  ∀ (g:Fin s→degreeLT B d) (S:Finset ι),Tr x S→(Finset.card S)=As →
    (∀ p∈S,Agrees d x U O (fun i => (ψ i,ψ' i)) (v,v') γ g p) →
    ∃ φ∈φs,(nrm d φ≤r₀∧nrm d φ + #{p∈S | ¬ Fits x U φ p}≤m)∧defect ψ' v' φ=0 ∧
      NS d x U O (fun i => (ψ i,ψ' i)) (v,v') S ≠ ⊥ ∧
      ∀ χ∈NS d x U O (fun i => (ψ i,ψ' i)) (v,v') S,∃ f:B[X],χ=f • φ
def NamesFit (s As r m r₀ c':ℕ) (O:Finset W) (ε₁ εγ:ℝ):Prop :=
  Pr (fun o => ¬ ∀ v:R o,∃ φs:Option (Vec B W),(∀ φ∈φs,Cand d x U As r φ) ∧
    ∀ (R':Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
      [Finite R'],Gap B R' c' → ∀ (ψ':W→R') (v':R'),
      Pr (fun γ:(R o × R') × (O→B) →ₗ[B] Fin s→B =>
        ¬ Found d x U As m r₀ O (ψ o) v ψ' v' φs γ)≤εγ)≤ε₁
abbrev Names (s As r r₀ c':ℕ) (O:Finset W) (ε₁ εγ:ℝ):Prop:=NamesFit d x U ψ s As r r r₀ c' O ε₁ εγ
end Samples
end ProjQuotientTest
end
section
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)
instance {B A M:Type} [Field B] [CommRing A] [Algebra B A] [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower B A M] [Finite M] (a:A):Finite (AEval B M a):=inferInstanceAs (Finite M)
noncomputable def Ecl {ℓ:ℕ} (a:Fin ℓ→ℕ) (db:ℕ) (t:ℝ):ℝ :=
  ((db + t * ∑ l,(a l:ℝ)) / ℓ) ^ ℓ / ∏ l,(a l:ℝ)
noncomputable def Epk {ℓ:ℕ} (a:Fin ℓ→ℕ) (db:ℕ) (t:ℝ):ℝ := ∏ l,(db / (a l:ℝ) + t)
noncomputable def Eone (ℓ c a db:ℕ) (t:ℝ):ℝ := ∏ l∈range ℓ,((db + c * l:ℕ) / (a:ℝ) + t)
noncomputable def sp1 (Q ν:ℕ) (col:ℝ):ℝ:=(Q ^ (ν + 1) / (Q - 1)) ^ 2 * col
noncomputable def spFine (Q ℓ κ j ν:ℕ) (E:ℝ):ℝ :=
  (ℓ + 1) * (ν + 2) * (Q / (Q - 1)) ^ (ℓ + 2) * Q ^ max ν (3 * ν + κ + 1 - j) * E
variable {B K W:Type} [Field B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
structure Short (B K W:Type) [Field B] [Field K] [Algebra B K] (ℓ w':ℕ) where
  A:Fin ℓ→Finset K
  gen : ∀ l,∀ ξ∈A l,IsGenerator B ξ
  ne : ∀ l,(A l).Nonempty
  a:W→ℕ
  lt : ∀ i,a i < w'
  lam:W→K
  ind : ∀ t,LinearIndependent B fun i:{i // a i=t} => lam i.1
variable {ℓ w':ℕ} (𝒮:Short B K W ℓ w')
abbrev Short.Coins:Type := ∀ l,𝒮.A l × K
abbrev Short.Mod (o:𝒮.Coins):Type:=AEval B (Fin ℓ→K) fun l => (o l).1.1
noncomputable def Short.psi (o:𝒮.Coins) (i:W):𝒮.Mod o :=
  AEval.of B (Fin ℓ→K) _ fun l => 𝒮.lam i * (o l).2 ^ 𝒮.a i
def Short.Classes:Prop :=
  ∀ l l',l≠l' → ∀ ξ∈𝒮.A l,∀ ξ'∈𝒮.A l',minpoly B ξ≠minpoly B ξ'
def Short.Unpacked:Prop:=Function.Injective 𝒮.a
end ProjQuotientTest
end
section
open Finset
namespace ProjQuotientTest
open PolyMultLevels (Points)
inductive Law
  | long (c₀:ℕ)
  | classes (ℓ w' tot prod:ℕ)
  | unpacked (ℓ w' tot prod:ℕ)
  | one (ℓ w' a₀:ℕ)
structure Row where
  (n d L s A c r₀ c' r:ℕ)
  law:Law
  pts:Points
  (t₁ tγ tq e₁ e₂:ℕ × ℕ)
  (m₀ m₁ J₁ J₂:ℕ)
def dy (t:ℕ × ℕ):ℚ:=t.1 / (2 ^ t.2:ℕ)
namespace Row
variable (x:Row)
def Q:ℕ:=2 ^ x.L
noncomputable def cap:ℝ:=if x.s=1 then w0 x.Q x.n x.s else dy x.e₁
noncomputable def ω:ℝ:=omega x.Q x.n x.s x.c x.cap
def j (ν:ℕ):ℕ:=if ν=min x.r (x.A - x.d - 2) then x.J₁ else x.J₂
noncomputable def epsG1 (col sp:ℕ→ℝ):ℝ :=
  epsLongG x.Q x.n x.d x.s x.A x.r (dy x.e₁) (dy x.e₂) x.cap col x.j sp
structure Fits:Prop where
  hA:x.d + 1 + x.r≤x.A
  hc:2≤x.c
  hc':2≤x.c'
  hn:x.n≤x.Q ^ x.s
  h1:(0:ℝ) < dy x.e₁
  h2:(0:ℝ) < dy x.e₂
  h3:dy x.e₁≤x.cap
  h4:x.cap≤w0 x.Q x.n x.s
  hω:x.ω≤1
  hj : ∀ ν∈costs x.d x.A x.r,ν + 2≤x.j ν∧x.d + x.j ν≤x.A
def First:Law→Prop
  | .long c₀ => x.r < x.c ∧ ∀ a:ℕ,x.Q ^ x.c≤a + 2 * x.Q ^ (x.c / 2) →
      epsLong x.Q x.n x.d x.s x.A x.r (dy x.e₁) (dy x.e₂) a (c₀ / x.Q ^ x.c) +
        2 * x.Q ^ (x.c / 2) / x.Q ^ x.c≤dy x.t₁
  | .classes ℓ w' tot prod => ∀ a:Fin ℓ→ℕ,∑ l,a l≤tot→prod ≤ ∏ l,a l →
      x.epsG1 (fun db => Ecl a db ((w' - 1:ℕ) / x.Q ^ x.c + x.ω ^ x.c))
        (fun ν => sp1 x.Q ν (Ecl a (x.j ν - 2) ((w' - 1:ℕ) / x.Q ^ x.c)))≤dy x.t₁
  | .unpacked ℓ w' tot prod => ∀ a:Fin ℓ→ℕ,∑ l,a l≤tot→prod ≤ ∏ l,a l →
      x.epsG1 (fun db => Ecl a db ((w' - 1:ℕ) / x.Q ^ x.c + x.ω ^ x.c))
        (fun ν => spFine x.Q ℓ (2 * x.c - 2) (x.j ν) ν (Ecl a (x.j ν - 2) (w' / x.Q ^ x.c)))≤dy x.t₁
  | .one ℓ w' a₀ => ∀ a:ℕ,a₀≤a →
      x.epsG1 (fun db => Eone ℓ x.c a db ((w' - 1:ℕ) / x.Q ^ x.c + x.ω ^ x.c))
        (fun ν => spFine x.Q ℓ (2 * x.c ^ 2 - 2 * x.c) (x.j ν) ν (Eone ℓ x.c a (x.j ν) (w' / x.Q ^ x.c))) ≤
        dy x.t₁
def Holds:Prop :=
  x.Fits∧x.First x.law∧epsG x.Q x.n x.d x.s x.A x.r x.r₀ x.c' (dy x.e₁) (dy x.e₂)≤dy x.tγ ∧
    x.pts.q (x.A - 1)≤dy x.tq
end Row
end ProjQuotientTest
end
section
open Finset
namespace ProjQuotientTest
open PolyMultLevels (Points force asc ch)
noncomputable section
def dF (N m:ℕ):ℕ:=if m≤N then force (N - m + 1) fun a => asc 20 a m else 0
namespace Row
variable (x:Row)
def N:ℕ:=x.A - x.d - 1
def h:ℕ:=2 ^ (x.L * x.s / 2)
def p (m:ℕ):ℚ:=(2 ^ (x.L * m):ℕ)
def wb:ℚ:=(x.Q ^ x.s:ℕ) / (x.Q ^ x.s - x.n:ℕ)
def q1:ℚ:=x.Q / (x.Q - 1)
def capb:ℚ:=if x.s=1 then x.wb else dy x.e₁
def om:ℚ:=(if x.s=1 then 1 else x.wb / dy x.e₁) / x.p (x.s * x.c)
def cell (i u:ℕ):ℚ:=(x.n ^ (2 * i) * x.A ^ u:ℕ) / dF x.N (2 * i + u) *
  min x.capb (x.wb * (x.n ^ u:ℕ) / dF u u / x.p (x.s * (i + u)))
def f (m:ℕ):ℚ:=(x.n ^ m:ℕ) / (x.h ^ m * dF x.N m:ℕ)
def far:ℚ:=x.f (min (2 * x.r) x.N) +
  if x.N < 2 * x.r then x.p ((2 - x.s) * x.r) * (x.n ^ x.N:ℕ) / (x.p x.N * dF x.N x.N) else 0
def tail (m:ℕ):ℚ:=if 2 * x.r < m then 0 else ((x.r + 1) ^ 2:ℕ) * (x.q1 * x.wb * (x.f m + x.far))
def B0:ℚ:=ch x.n (x.d + 1) / ch x.A (x.d + 1)
def La:ℚ:=x.B0 * (∑ i∈range x.m₀,∑ u∈range (x.m₀ - 2 * i),x.cell i u + x.tail x.m₀)
def ν:ℕ:=min x.r (x.A - x.d - 2)
def bin (ν J:ℕ):ℚ:=ch x.n (x.d + J) / ch (x.A - ν - 2) (x.A - x.d - J)
def all (col:ℕ→ℚ) (sp:ℕ→ℕ→ℚ):ℚ :=
  (x.La * x.La * col (x.d + x.m₁ - 1) + 2 * x.La * (x.B0 * x.tail x.m₁) * col (x.d + 2 * x.r)) / dy x.e₁ ^ 2 +
    (sp x.J₁ x.ν / (dy x.e₂ * x.p (x.s * x.ν)) * x.bin x.ν x.J₁ +
      x.ν * (sp x.J₂ (x.ν - 1) / (dy x.e₂ * x.p (x.s * (x.ν - 1))) * x.bin (x.ν - 1) x.J₂))
def ecl (ℓ tot prod db:ℕ) (t:ℚ):ℚ:=((db + t * tot) / ℓ) ^ ℓ / prod
def eone (ℓ a db:ℕ) (t:ℚ):ℚ :=
  (∏ l∈range ℓ,((db + x.c * l) * t.den + t.num.natAbs * a):ℕ) / ((a * t.den) ^ ℓ:ℕ)
def s1 (ν:ℕ) (col:ℚ):ℚ:=(x.p (ν + 1) / (x.Q - 1)) ^ 2 * col
def sFine (ℓ κ j ν:ℕ) (E:ℚ):ℚ:=(ℓ + 1) * (ν + 2) * x.q1 ^ (ℓ + 2) * x.p (max ν (3 * ν + κ + 1 - j)) * E
def first:Law→Bool
  | .long c₀ => decide (x.r < x.c∧2 * x.A≤x.n∧x.J₁=x.ν + 2∧x.J₂=x.ν + 1 ∧
      2 * x.Q ^ (x.c / 2) < x.Q ^ x.c) &&
      decide (x.all (fun _ => (x.d + 2 * x.r:ℕ) / (x.Q ^ x.c - 2 * x.Q ^ (x.c / 2):ℕ) + c₀ / x.p x.c)
        (fun _ ν => x.s1 ν (c₀ / x.p x.c)) + 2 * x.p (x.c / 2) / x.p x.c≤dy x.t₁)
  | .classes ℓ w' tot prod => decide (0 < prod) &&
      decide (x.all (fun db => ecl ℓ tot prod db ((w' - 1:ℕ) / x.p x.c + x.om))
        (fun j ν => x.s1 ν (ecl ℓ tot prod (j - 2) ((w' - 1:ℕ) / x.p x.c)))≤dy x.t₁)
  | .unpacked ℓ w' tot prod => decide (0 < prod∧x.s=1) &&
      decide (x.all (fun db => ecl ℓ tot prod db ((w' - 1:ℕ) / x.p x.c + x.om))
        (fun j ν => x.sFine ℓ (2 * x.c - 2) j ν (ecl ℓ tot prod (j - 2) (w' / x.p x.c)))≤dy x.t₁)
  | .one ℓ w' a => decide (0 < a∧x.s=1) &&
      decide (x.all (fun db => x.eone ℓ a db ((w' - 1:ℕ) / x.p x.c + x.om))
        (fun j ν => x.sFine ℓ (2 * x.c ^ 2 - 2 * x.c) j ν (x.eone ℓ a j (w' / x.p x.c)))≤dy x.t₁)
def check:Bool :=
  decide (x.d + 1 + x.r≤x.A∧x.d + 2≤x.A∧2≤x.c∧2≤x.c'∧x.n < x.Q ^ x.s∧1≤x.L∧x.s≤2 ∧
    x.h * x.h≤x.Q ^ x.s∧x.A * x.h≤x.Q ^ x.s∧x.A≤x.Q∧x.d + x.m₀≤x.A∧1≤x.ν ∧
    x.ν + 2≤x.J₁∧x.d + x.J₁≤x.A∧x.ν + 1≤x.J₂∧x.d + x.J₂≤x.A) &&
  decide (0 < dy x.e₁∧dy x.e₁≤1∧0 < dy x.e₂∧x.om≤1) && x.first x.law &&
  decide (ch x.n (x.d + (x.r + 1)) / ch (x.A - (x.r + 1)) x.d / x.p (x.s * (x.r + 1)) + dy x.e₁ + dy x.e₂ +
    x.wb / x.p (x.s * min (x.r₀ + 1) x.c')≤dy x.tγ) &&
  decide (((x.pts.fr (x.A - 1)).1:ℚ) / (x.pts.fr (x.A - 1)).2≤dy x.tq)
end Row
end
end ProjQuotientTest
end
section
set_option maxRecDepth 100000
namespace ProjQuotientTest
def g0_0:List Row:=[
  ⟨230685,413,32,1,729,4,3,4,174,.unpacked 73 211 (73*(58040098*2^96)) ((58040098*2^96)^73),.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,316,316⟩,
  ⟨230685,413,32,1,729,354,3,4,174,.long 1,.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,176,175⟩,
  ⟨230685,413,32,1,729,354,3,4,174,.long 210,.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,176,175⟩]
theorem g0_0_ok:g0_0.all Row.check:=by decide +kernel
def group0:List Row:=g0_0
theorem group0_ok:group0.all Row.check:=by
  simp only [group0,List.all_append,Bool.and_self,g0_0_ok]
end ProjQuotientTest
end
section
open Polynomial Finset
open scoped Classical NNReal
namespace PolyMultLevels
section Oracle
variable {Tr Str Ans Col Lab Ext Pos:Type}
def Proto.Format (Str Ans:Type):Proto Tr→Type
  | .done _ => Unit
  | .send Msg next => (Str→Option Msg) × ∀ m,Format Str Ans (next m)
  | @coin _ _ Ch _ next => (Ans→Option Ch) × ∀ c,Format Str Ans (next c)
abbrev Node (Tr Str Ans:Type):Type 1:=Σ π:Proto Tr,π.Format Str Ans
def Proto.step (s:Str) (a:Ans):(π:Proto Tr)→π.Format Str Ans→Option (Node Tr Str Ans)
  | .done _,_ => none
  | .send _ next,f => (f.1 s).bind fun m => step s a (next m) (f.2 m)
  | @coin _ _ _ _ next,f => (f.1 a).map fun c => ⟨next c,f.2 c⟩
def Proto.Ground [Fintype Ans] (ε:ℝ):(π:Proto Tr)→π.Format Str Ans→Prop
  | .done _,_ => True
  | .send _ next,f => ∀ m,Ground ε (next m) (f.2 m)
  | @coin _ ε' Ch _ next,f => (∃ γ:ℝ≥0,γ * ε'≤ε ∧
      ∀ c,Pr (fun a => f.1 a=some c)≤γ / Fintype.card Ch) ∧ ∀ c,Ground ε (next c) (f.2 c)
inductive Query (Col Lab Str:Type)
  | leaf (c:Col)
  | node (depth:ℕ) (left right:Lab)
  | init
  | first (prev root:Lab) (s:Str)
  | chain (i:ℕ) (prev:Lab) (s:Str)
abbrev Log (Col Lab Ext Str:Type):Type:=List (Query Col Lab Str × Lab × Ext)
inductive Prog (Inp Ans:Type)
  | stop
  | ask (x:Inp) (next:Ans→Prog Inp Ans)
def Prog.Bound {Inp:Type}:Prog Inp Ans→ℕ→Prop
  | .stop,_ => True
  | .ask _ _,0 => False
  | .ask _ next,n + 1 => ∀ a,Bound (next a) n
def Prog.run {Inp:Type} (tag:Inp→Query Col Lab Str) (H:Inp→Lab × Ext) :
    Prog Inp (Lab × Ext)→Log Col Lab Ext Str→Log Col Lab Ext Str
  | .stop,log => log
  | .ask x next,log => run tag H (next (H x)) ((tag x,H x) :: log)
variable (log:Log Col Lab Ext Str)
inductive Path:ℕ→Lab→List Bool→Col→Prop
  | leaf {d c a}:(.leaf c,a)∈log→Path d a.1 [] c
  | node {d l r a b p c}:(.node d l r,a)∈log→Path (d + 1) (bif b then r else l) p c →
      Path d a.1 (b :: p) c
inductive Chain (start:Node Tr Str (Lab × Ext)) (root:Lab) :
    ℕ→Lab→Node Tr Str (Lab × Ext)→Prop
  | first {a₀ s a p}:(.init,a₀)∈log→(.first a₀.1 root s,a)∈log →
      start.1.step s a start.2=some p→Chain start root 1 a.1 p
  | chain {i l p s a p'}:Chain start root i l p→(.chain i l s,a)∈log →
      p.1.step s a p.2=some p'→Chain start root (i + 1) a.1 p'
noncomputable def descent [Inhabited Col] (path:Pos→List Bool) (root:Lab) (x:Pos):Col :=
  if h : ∃ c,Path log 0 root (path x) c then h.choose else default
def Accepts (start:Node Tr Str (Lab × Ext)) (path:Pos→List Bool) (reads:Tr→Set Pos)
    (acc:Tr→(Pos→Col)→Prop) (root:Lab) (tr:Tr):Prop :=
  (∃ i l,Chain log start root i l ⟨.done tr,()⟩) ∧
    ∃ cols,(∀ x∈reads tr,Path log 0 root (path x) (cols x))∧acc tr cols
end Oracle
section Clear
variable {B K L W M Ch Q St Col:Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom:Finset B} {s:ℕ}
structure Transcript (K L W M Ch Q St:Type) [Field K] [Field L] (s N:ℕ) where
  χ:Ch
  g:Fin s→M→degreeLT K N
  st:St
  fin:Final (W × M) L
  q:Q
noncomputable def clear (K:Type) [Field K] (s N:ℕ) (ε₁:ℝ≥0)
    (π:Ch→St→Proto (Final (W × M) L)) (εq:ℝ≥0) (Q:Type) [Fintype Q] :
    Proto (Transcript K L W M Ch Q St s N) :=
  .coin ε₁ Ch fun χ =>
  .send (Fin s→M→degreeLT K N) fun g =>
  .send St fun st =>
  (π χ st).bind fun o =>
  .coin εq Q fun q => .done ⟨χ,g,st,o,q⟩
noncomputable def Transcript.state {N:ℕ} (tr:Transcript K L W M Ch Q St s N)
    (z:Ch→Fin s→W→K[X]) (off:Col→Fin s→M→K) (row:Col→W→M→B)
    (cols:Dom→Col):State St W M L Dom :=
  ⟨tr.st,fun i c x => row (cols x) i c,agree (fun a c x => off (cols x) a c)
    (fun i c x => row (cols x) i c) (z tr.χ) fun a c => tr.g a c,tr.fin⟩
end Clear
end PolyMultLevels
end
section
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
lemma rat_inj {E:Type} [Field E]:Function.Injective (rat:E[X]→RatFunc E) :=
  IsFractionRing.injective _ _
lemma rat_ne {E:Type} [Field E] {p:E[X]} (h:p≠0):rat p≠0:=RatFunc.algebraMap_ne_zero h
section Subst
variable {B₀ L:Type} [Field B₀] [Field L] [Algebra B₀ L]
lemma aeval_rat (t:L[X]) (p:B₀[X]):aeval (rat t) p=rat (aeval t p) :=
  aeval_algebraMap_apply _ _ _
lemma aeval_eq_comp (t:L[X]) (p:B₀[X]):aeval t p=(p.map (algebraMap B₀ L)).comp t:=by
  rw [comp_eq_aeval,aeval_map_algebraMap]
lemma natDegree_aeval (t:L[X]) (p:B₀[X]) :
    (aeval t p).natDegree=p.natDegree * t.natDegree:=by
  rw [aeval_eq_comp,natDegree_comp,natDegree_map]
lemma aeval_inj {t:L[X]} (ht:0 < t.natDegree) :
    Function.Injective (aeval t:B₀[X] →ₐ[B₀] L[X]):=by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h:=natDegree_aeval t p
  rw [hp,natDegree_zero,eq_comm,mul_eq_zero] at h
  rw [eq_C_of_natDegree_eq_zero (h.resolve_right ht.ne')] at hp ⊢
  simpa using hp
noncomputable def substHom {t:L[X]} (ht:0 < t.natDegree):RatFunc B₀ →+* RatFunc L :=
  IsFractionRing.lift (g:=(aeval (rat t):B₀[X] →ₐ[B₀] RatFunc L).toRingHom) fun p q h =>
    aeval_inj ht (rat_inj (by rw [← aeval_rat,← aeval_rat]; exact h))
lemma substHom_rat {t:L[X]} (ht:0 < t.natDegree) (p:B₀[X]) :
    substHom ht (rat p)=rat (aeval t p):=by
  rw [← aeval_rat]; exact IsFractionRing.lift_algebraMap _ p
lemma subst_eq {t:L[X]} (ht:0 < t.natDegree) (φ:RatFunc B₀) :
    subst φ (rat t)=substHom ht φ:=by
  conv_rhs => rw [← φ.num_div_denom,map_div₀]
  rw [substHom_rat,substHom_rat,subst,aeval_rat,aeval_rat]
lemma X_pos:0 < (X:L[X]).natDegree:=by simp
lemma subst_X_div (P D:B₀[X]):subst (rat P / rat D) (rat (X:L[X])) =
    rat (P.map (algebraMap B₀ L)) / rat (D.map (algebraMap B₀ L)):=by
  rw [subst_eq X_pos,map_div₀,substHom_rat,substHom_rat,aeval_X_left_eq_map,aeval_X_left_eq_map]
lemma subst_X_rat (P:B₀[X]):subst (rat P) (rat (X:L[X]))=rat (P.map (algebraMap B₀ L)):=by
  rw [subst_eq X_pos,substHom_rat,aeval_X_left_eq_map]
lemma subst_X_self (φ:RatFunc L):subst φ (rat (X:L[X]))=φ:=by
  conv_lhs => rw [← φ.num_div_denom]
  rw [subst_X_div]; simp
lemma common_denom {J:Type} [Fintype J] (φ:J→RatFunc B₀) :
    ∃ (N:B₀[X]) (m:J→B₀[X]),N.Monic ∧ ∀ j,φ j=rat (m j) / rat N:=by
  have hN:(∏ j,(φ j).denom).Monic:=monic_prod_of_monic _ _ fun j _ => (φ j).monic_denom
  have h:=fun j => ((φ j).denom_dvd hN.ne_zero).1 (dvd_prod_of_mem (fun j => (φ j).denom) (mem_univ j))
  choose m hm using h
  exact ⟨_,m,hN,hm⟩
end Subst
variable {B₀ B F I R J:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ:ℕ}
lemma digit_add (sg:B[X]) : ∀ a p q,digit sg a (p + q)=digit sg a p + digit sg a q
  | 0,p,q => add_modByMonic _ _
  | a + 1,p,q => by simp only [digit,add_divByMonic,digit_add sg a]
lemma digit_smul (sg:B[X]) (c:B) : ∀ a p,digit sg a (c • p)=c • digit sg a p
  | 0,p => smul_modByMonic _ _
  | a + 1,p => by simp only [digit,smul_divByMonic,digit_smul sg c a]
lemma conorm [FiniteDimensional B₀ B] (sg:B[X]) {D:B[X]} (hD:D≠0) : ∃ (N:B₀[X]) (D':B[X]),
    N.Monic∧N.natDegree≤Module.finrank B₀ B * D.natDegree∧D * D'=aeval sg N:=by
  have:=(AdjoinRoot.powerBasis hD).finite
  have:Module.Finite B₀ (AdjoinRoot D):=Module.Finite.trans B _
  obtain ⟨D',e⟩:=AdjoinRoot.mk_eq_zero.mp
    (show AdjoinRoot.mk D (aeval sg (minpoly B₀ (AdjoinRoot.mk D sg)))=0 by
      have:=aeval_algHom_apply ((AdjoinRoot.mkₐ D).restrictScalars B₀) sg
        (minpoly B₀ (AdjoinRoot.mk D sg))
      exact this.symm.trans (minpoly.aeval _ _))
  refine ⟨_,D',minpoly.monic (IsIntegral.of_finite _ _),(minpoly.natDegree_le _).trans ?_,e.symm⟩
  rw [← Module.finrank_mul_finrank B₀ B (AdjoinRoot D),(AdjoinRoot.powerBasis hD).finrank]
  rfl
variable (σ:Split B₀ B I μ)
namespace Split
lemma sg_pos:0 < σ.sg.natDegree:=σ.pos.trans_eq σ.deg.symm
lemma sg_degree:σ.sg.degree=μ:=by rw [degree_eq_natDegree σ.monic.ne_zero,σ.deg]
lemma b_deg (u:I):(σ.b u:B[X]).degree < μ:=mem_degreeLT.1 (σ.b u).2
lemma mod_deg (p:B[X]):(p %ₘ σ.sg).degree < μ:=σ.sg_degree ▸ degree_modByMonic_lt p σ.monic
lemma div_deg {p:B[X]} {n:ℕ} (h:p.degree < (μ + n:ℕ)):(p /ₘ σ.sg).degree < n:=by
  rw [deg_lt_iff] at h ⊢
  by_cases h0:p /ₘ σ.sg=0
  · exact Or.inl h0
  right
  rw [divByMonic_eq_zero_iff σ.monic,σ.sg_degree,deg_lt_iff,not_or] at h0
  rw [natDegree_divByMonic _ σ.monic,σ.deg]
  have:=h.resolve_left h0.1
  omega
lemma digit_eq_zero : ∀ (a:ℕ) (p:B[X]),p.degree < (μ * a:ℕ)→digit σ.sg a p=0
  | 0,p,h => by
    have:p=0:=by simpa using h
    simp [digit,this]
  | a + 1,p,h => digit_eq_zero a _ (σ.div_deg (by rwa [mul_add,mul_one,add_comm] at h))
lemma digit_deg : ∀ (a:ℕ) (p:B[X]),(digit σ.sg a p).degree < μ
  | 0,p => σ.mod_deg p
  | a + 1,_ => digit_deg a _
lemma digit_sum : ∀ (H:ℕ) (p:B[X]),p.degree < (μ * H:ℕ) →
    p = ∑ a∈range H,digit σ.sg a p * σ.sg ^ a
  | 0,p,h => by simpa using h
  | H + 1,p,h => by
    have:=digit_sum H _ (σ.div_deg (n:=μ * H) (by rwa [mul_add,mul_one,add_comm] at h))
    rw [sum_range_succ']
    simp only [digit,pow_succ,← mul_assoc,← sum_mul,← this]
    rw [pow_zero,mul_one,add_comm,mul_comm,modByMonic_add_div]
include σ in
lemma deg_lt_mul (p:B[X]) {a:ℕ} (h:p.natDegree < a):p.degree < (μ * a:ℕ) :=
  (deg_lt_iff _ _).2 (Or.inr (h.trans_le (Nat.le_mul_of_pos_left _ σ.pos)))
noncomputable def lamOf (l:B[X] →ₗ[B₀] B₀) (p:B[X]):B₀[X] :=
  ∑ a∈range (p.natDegree + 1),monomial a (l (digit σ.sg a p))
variable (l:B[X] →ₗ[B₀] B₀)
lemma coeff_lamOf (p:B[X]) (a:ℕ):(σ.lamOf l p).coeff a=l (digit σ.sg a p):=by
  simp only [lamOf,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,sum_ite_eq',mem_range]
  split_ifs with h
  · rfl
  · rw [σ.digit_eq_zero a p (σ.deg_lt_mul p (by omega)),map_zero]
lemma lamOf_add (p q:B[X]):σ.lamOf l (p + q)=σ.lamOf l p + σ.lamOf l q:=by
  ext a; simp [coeff_lamOf,digit_add]
lemma lamOf_C (c:B₀) (p:B[X]) :
    σ.lamOf l (algebraMap B₀ B[X] c * p)=C c * σ.lamOf l p:=by
  ext a
  rw [← Algebra.smul_def,coeff_C_mul,coeff_lamOf,coeff_lamOf,← algebraMap_smul B c p,
    digit_smul,algebraMap_smul,map_smul,smul_eq_mul]
lemma lamOf_sg (p:B[X]):σ.lamOf l (σ.sg * p)=X * σ.lamOf l p:=by
  ext a
  cases a with
  | zero => simp [coeff_lamOf,digit,self_mul_modByMonic σ.monic]
  | succ a => simp [coeff_lamOf,digit,mul_divByMonic_cancel_left _ σ.monic]
lemma lamOf_semi (q:B₀[X]) (p:B[X]):σ.lamOf l (aeval σ.sg q * p)=q * σ.lamOf l p:=by
  induction q using Polynomial.induction_on generalizing p with
  | C c => rw [aeval_C,lamOf_C]
  | add q q' h h' => rw [map_add,add_mul,lamOf_add,h,h',add_mul]
  | monomial n c h =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,mul_assoc,h,lamOf_sg]; ring
lemma lamOf_deg {p:B[X]} {H:ℕ} (h:p.degree < (μ * H:ℕ)):(σ.lamOf l p).degree < H:=by
  rw [degree_lt_iff_coeff_zero]
  intro a ha
  rw [coeff_lamOf,σ.digit_eq_zero a p (deg_lt_mono h (Nat.mul_le_mul_left _ ha)),map_zero]
lemma lamOf_low {p:B[X]} (h:p.degree < μ):σ.lamOf l p=C (l p):=by
  have h1:(σ.lamOf l p).degree < (1:ℕ):=σ.lamOf_deg l (by simpa using h)
  rw [eq_C_of_degree_le_zero (p:=σ.lamOf l p) (by simpa [Nat.WithBot.lt_one_iff_le_zero] using h1),coeff_lamOf,digit,
    (modByMonic_eq_self_iff σ.monic).2 (σ.sg_degree ▸ h)]
lemma lamOf_sum {ι:Type} (t:Finset ι) (p:ι→B[X]) :
    σ.lamOf l (∑ i∈t,p i) = ∑ i∈t,σ.lamOf l (p i) :=
  map_sum (AddMonoidHom.mk' (σ.lamOf l) (σ.lamOf_add l)) p t
lemma lamOf_asm (M:B[X]) (f:I→B₀[X]) :
    σ.lamOf l (M * σ.asm f) = ∑ u,f u * σ.lamOf l (M * σ.b u):=by
  rw [asm,mul_sum,lamOf_sum]
  exact sum_congr rfl fun u _ => by rw [← lamOf_semi]; congr 1; ring
lemma exists_coord (u:I) : ∃ l:B[X] →ₗ[B₀] B₀,∀ f,σ.lamOf l (σ.asm f)=f u:=by
  obtain ⟨l,hl⟩:=LinearMap.exists_extend (p:=(degreeLT B μ).restrictScalars B₀) (σ.b.coord u)
  refine ⟨l,fun f => ?_⟩
  have h : ∀ v,l (σ.b v)=if v=u then 1 else 0:=fun v => by
    have:=LinearMap.congr_fun hl (σ.b v)
    refine this.trans ?_
    change σ.b.coord u (σ.b v)=_
    simp [Finsupp.single_apply]
  rw [← one_mul (σ.asm f),lamOf_asm]
  simp only [one_mul,σ.lamOf_low l (σ.b_deg _),h]
  simp [apply_ite C]
lemma asm_inj:Function.Injective σ.asm:=fun f g h => funext fun u => by
  obtain ⟨l,hl⟩:=σ.exists_coord u
  rw [← hl f,h,hl]
lemma asm_surj' : ∀ (H:ℕ) (p:B[X]),p.degree < (μ * H:ℕ) → ∃ f,σ.asm f=p
  | 0,p,h => ⟨0,by
    have : p=0 := by simpa using h
    simp [asm,this]⟩
  | H + 1,p,h => by
    obtain ⟨f,hf⟩:=asm_surj' H _ (σ.div_deg (n:=μ * H) (by rwa [mul_add,mul_one,add_comm] at h))
    have h0:=congrArg Subtype.val (σ.b.sum_repr ⟨_,mem_degreeLT.2 (σ.mod_deg p)⟩)
    refine ⟨fun u => C (σ.b.repr ⟨_,mem_degreeLT.2 (σ.mod_deg p)⟩ u) + X * f u,?_⟩
    conv_rhs => rw [← modByMonic_add_div p σ.sg,← hf]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Algebra.smul_def] at h0
    simp only [asm,map_add,map_mul,aeval_C,aeval_X,mul_add,sum_add_distrib,mul_sum]
    congr 1
    · exact (sum_congr rfl fun u _ => mul_comm _ _).trans h0
    · exact sum_congr rfl fun u _ => by ring
lemma asm_surj:Function.Surjective σ.asm:=fun p =>
  σ.asm_surj' _ p (σ.deg_lt_mul p (Nat.lt_succ_self _))
lemma asm_cmp (p:B[X]):σ.asm (σ.cmp p)=p:=Function.rightInverse_invFun σ.asm_surj p
lemma cmp_asm (f:I→B₀[X]):σ.cmp (σ.asm f)=f:=Function.leftInverse_invFun σ.asm_inj f
lemma cmp_eq (u:I) : ∃ l:B[X] →ₗ[B₀] B₀,∀ p,σ.cmp p u=σ.lamOf l p:=by
  obtain ⟨l,hl⟩:=σ.exists_coord u
  exact ⟨l,fun p => by rw [← hl (σ.cmp p),asm_cmp]⟩
lemma cmp_deg {p:B[X]} {H:ℕ} (h:p.degree < (μ * H:ℕ)) (u:I) :
    (σ.cmp p u).degree < H:=by
  obtain ⟨l,hl⟩:=σ.cmp_eq u
  rw [hl]; exact σ.lamOf_deg l h
lemma mul_aeval_deg {p:B[X]} (hp:p.degree < μ) {q:B₀[X]} {H:ℕ} (hq:q.degree < H) :
    (p * aeval σ.sg q).degree < (μ * H:ℕ):=by
  rcases (deg_lt_iff _ _).1 hq with rfl | hq
  · exact (deg_lt_iff _ _).2 (Or.inl (by simp))
  obtain ⟨H,rfl⟩ : ∃ H',H=H' + 1:=⟨H - 1,by omega⟩
  rw [mul_comm p]
  refine deg_mul_lt (d:=μ * H) ?_ hp (by rw [mul_add]; omega)
  rw [natDegree_aeval,σ.deg,mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)
lemma asm_deg {f:I→B₀[X]} {H:ℕ} (h : ∀ u,(f u).degree < H) :
    (σ.asm f).degree < (μ * H:ℕ):=deg_sum_lt _ fun u _ => σ.mul_aeval_deg (σ.b_deg u) (h u)
lemma asmRat_div (m:I→B₀[X]) (N:B₀[X]) :
    σ.asmRat (fun u => rat (m u) / rat N)=rat (σ.asm m) / rat (aeval σ.sg N):=by
  simp only [asmRat,asm,subst_eq σ.sg_pos,map_div₀,substHom_rat,rat,map_sum,map_mul,sum_div,
    mul_div_assoc]
lemma aeval_ne {N:B₀[X]} (h:N≠0):aeval σ.sg N≠0:=fun e =>
  h (aeval_inj σ.sg_pos (by rw [e,map_zero]))
lemma asmRat_inj:Function.Injective σ.asmRat:=by
  intro φ φ' h
  obtain ⟨N,m,hN,hm⟩:=common_denom (Sum.elim φ φ')
  have e:φ=fun u => rat (m (.inl u)) / rat N:=funext fun u => hm (.inl u)
  have e':φ'=fun u => rat (m (.inr u)) / rat N:=funext fun u => hm (.inr u)
  rw [e,e',asmRat_div,asmRat_div,div_left_inj' (rat_ne (σ.aeval_ne hN.ne_zero))] at h
  rw [e,e']
  funext u
  rw [congrFun (σ.asm_inj (rat_inj h)) u]
lemma components [FiniteDimensional B₀ B] {D:B[X]} (hD:D≠0) {r:ℕ} (hr:D.natDegree≤r) :
    ∃ (N:B₀[X]) (D':B[X]),N.Monic∧N.natDegree≤Module.finrank B₀ B * r ∧
      D * D'=aeval σ.sg N∧(∀ P:B[X],
        rat P / rat D=σ.asmRat fun u => rat (σ.cmp (D' * P) u) / rat N) ∧
      ∀ (H:ℕ) (P:B[X]),P.degree < (μ * H + r:ℕ) →
        ∀ u,(σ.cmp (D' * P) u).degree < (H + Module.finrank B₀ B * r:ℕ):=by
  obtain ⟨N,D',hN,hd,e⟩:=conorm (B₀:=B₀) σ.sg hD
  have hD':D'≠0:=fun h => σ.aeval_ne hN.ne_zero (by rw [← e,h,mul_zero])
  refine ⟨N,D',hN,hd.trans (Nat.mul_le_mul_left _ hr),e,fun P => ?_,fun H P hP => ?_⟩
  · rw [asmRat_div,asm_cmp,← e,rat,rat,rat,rat,map_mul,map_mul]
    have:=rat_ne hD; have:=rat_ne hD'
    field_simp
  · refine σ.cmp_deg (deg_mul_lt le_rfl hP ?_)
    have h1:=congrArg natDegree e
    rw [natDegree_mul hD hD',natDegree_aeval,σ.deg] at h1
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le hr
    have hβ:0 < Module.finrank B₀ B:=Module.finrank_pos
    have h2:=Nat.mul_le_mul_right μ hd
    have h3:x≤μ * (Module.finrank B₀ B * x) :=
      (Nat.le_mul_of_pos_left _ hβ).trans (Nat.le_mul_of_pos_left _ σ.pos)
    nlinarith
lemma asmRat_surj [FiniteDimensional B₀ B]:Function.Surjective σ.asmRat:=fun φ => by
  obtain ⟨N,D',-,-,-,h,-⟩:=σ.components φ.denom_ne_zero le_rfl
  exact ⟨_,(h φ.num).symm.trans φ.num_div_denom⟩
end Split
end PolyMultLevels
end
section
open Polynomial Finset
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
namespace Proto
variable {Out Out':Type} {good good':Out→Prop}
theorem rbr_bind {good:Out'→Prop} (π:Proto Out) (f:Out→Proto Out') :
    (π.bind f).RBR good↔π.RBR fun o => (f o).RBR good:=by
  induction π <;> simp only [bind,RBR, *]
theorem complete_bind {good:Out'→Prop} (π:Proto Out) (f:Out→Proto Out') :
    (π.bind f).Complete good↔π.Complete fun o => (f o).Complete good:=by
  induction π <;> simp only [bind,Complete, *]
theorem RBR.mono (h : ∀ o,good o→good' o) {π:Proto Out}:π.RBR good→π.RBR good':=by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact fun s m => ih m (s m)
  | coin _ _ _ ih => exact fun ⟨bad,h1,h2⟩ => ⟨bad,h1,fun c hc => ih c (h2 c hc)⟩
theorem Complete.mono (h : ∀ o,good o→good' o) {π:Proto Out} :
    π.Complete good→π.Complete good':=by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact fun ⟨m,s⟩ => ⟨m,ih m s⟩
  | coin _ _ _ ih => exact fun s c => ih c (s c)
theorem rbr_coin_of_forall {ε:ℝ≥0} {Ch:Type} [Fintype Ch] {next:Ch→Proto Out}
    (h : ∀ c,(next c).RBR good):(coin ε Ch next).RBR good :=
  ⟨fun _ => False,(Pr_false fun _ => id).trans_le ε.2,fun c _ => h c⟩
theorem rbr_of_forall (h : ∀ o,good o) (π:Proto Out):π.RBR good:=by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact ih
  | coin _ _ _ ih => exact rbr_coin_of_forall ih
lemma failure_le_one (π:Proto Out) (p:π.Prover):π.failure good p≤1:=by
  induction π with
  | done o => simp only [failure]; split_ifs <;> norm_num
  | send _ _ ih => exact ih _ _
  | coin _ _ _ ih =>
    refine div_le_one_of_le₀ ((sum_le_sum fun c _ => ih c (p c)).trans ?_) (by positivity)
    simp
theorem failure_le {π:Proto Out} (h:π.RBR good) {e:ℝ} (he:π.Total e) (p:π.Prover) :
    π.failure good p≤e:=by
  induction π generalizing e with
  | done o => simp only [failure,ite_eq_left (show good o from h)]; exact he
  | send _ _ ih => exact ih _ (h _) (he _) _
  | coin ε Ch next ih =>
    obtain ⟨bad,h1,h2⟩:=h
    have h0:0≤e - ε:=sub_nonneg.2 he.1
    rw [Pr_eq_sum] at h1
    calc _≤(∑ c,((if bad c then (1:ℝ) else 0) + (e - ε))) / Fintype.card Ch:=by
          simp only [failure]
          gcongr with c
          split_ifs with hb
          · linarith [failure_le_one (good:=good) (next c) (p c)]
          · linarith [ih c (h2 c hb) (he.2 c) (p c)]
      _≤ε + (e - ε):=by
          rw [sum_add_distrib,add_div,sum_const,card_univ,nsmul_eq_mul]
          refine add_le_add h1 (div_le_of_le_mul₀ (by positivity) h0 (mul_comm _ _).le)
      _=e:=by ring
theorem Complete.prover {π:Proto Out} (h:π.Complete good) :
    ∃ p:π.Prover,π.failure good p=0:=by
  induction π with
  | done o => exact ⟨(),ite_eq_left h⟩
  | send _ _ ih =>
    obtain ⟨m,hm⟩:=h
    obtain ⟨p,hp⟩:=ih m hm
    exact ⟨⟨m,p⟩,hp⟩
  | coin _ _ _ ih =>
    choose p hp using fun c => ih c (h c)
    exact ⟨p,by simp [failure,hp]⟩
end Proto
variable {B K L W M R Ch Q St Wit:Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom:Finset B} {s:ℕ}
lemma amgm {t:ℕ} (z:Fin t→ℝ) (hz : ∀ i,0≤z i) : ∏ i,z i≤((∑ i,z i) / t) ^ t:=by
  simpa [Fintype.card_fin] using HPQ2Amgm.amgmExp z hz
lemma Pr_mem {α:Type} [DecidableEq α] (Z T:Finset α):Pr (fun x:Z => x.1∈T) = #(Z∩T) / (Finset.card Z):=by
  rw [Pr,Fintype.card_coe]
  congr 2
  refine card_bij (fun x _ => x.1) (by simp) (fun _ _ _ _ => Subtype.ext) fun x hx => ?_
  exact ⟨⟨x,(mem_inter.1 hx).1⟩,by simpa using (mem_inter.1 hx).2,rfl⟩
theorem lastRound_strata {t:ℕ} (str:Fin t→Finset Dom)
    (hd:Pairwise fun q q' => Disjoint (str q) (str q')) (Θ:ℕ) :
    LastRound (stratified str) Θ (((Θ:ℝ) / t) ^ t / ∏ q,(#(str q):ℝ)):=by
  intro T hT
  have e:Pr (fun x => stratified str x ⊆ T) = ∏ q,Pr (fun x:str q => x.1∈T):=by
    rw [← Pr_pi]
    convert Pr_congr (α := ∀ q,str q) fun x => ?_
    simp [stratified,Set.range_subset_iff]
  have h2 : ∑ q,#(str q∩T)≤Θ:=by
    rw [← card_biUnion fun i _ j _ hij => (hd hij).mono inter_subset_left inter_subset_left]
    exact (card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)).trans hT
  simp only [e,Pr_mem,prod_div_distrib]
  refine div_le_div_of_nonneg_right ((amgm _ fun _ => by positivity).trans ?_) (by positivity)
  gcongr
  exact_mod_cast h2
theorem lastRound_distinct (t Θ:ℕ) :
    LastRound (fun x:powersetCard t (univ:Finset Dom) => (x.1:Set Dom)) Θ
      ((Θ.choose t:ℝ) / ((Finset.card Dom)).choose t):=by
  intro T hT
  have e:Pr (fun x:powersetCard t (univ:Finset Dom) => (x.1:Set Dom) ⊆ T) =
      Pr (fun x:powersetCard t (univ:Finset Dom) => x.1∈powersetCard t T) :=
    Pr_congr fun x => by simp [mem_powersetCard,(mem_powersetCard.1 x.2).2]
  rw [e,Pr_mem,card_powersetCard,card_univ,Fintype.card_coe]
  gcongr
  refine (card_le_card inter_subset_right).trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ hT
lemma clear_denoms {A:Type} [CommRing A] (E:MvPolynomial R L[X]) (D:L[X]) (P:R→ L[X])
    (f:L[X] →+* A) (v:R→A) (h : ∀ i,f D * v i=f (P i)) :
    f (∑ b∈E.support,E.coeff b * (∏ i,P i ^ b i) * D ^ (E.totalDegree - ∑ i,b i)) =
      f D ^ E.totalDegree * E.eval₂ f v:=by
  rw [MvPolynomial.eval₂_eq',map_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hle : ∑ i,b i≤E.totalDegree:=by
    have:=MvPolynomial.le_totalDegree hb
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  conv_rhs => rw [← Nat.add_sub_cancel' hle,pow_add,← prod_pow_eq_pow_sum]
  simp only [map_mul,map_prod,map_pow,← h,mul_pow,prod_mul_distrib]
  ring
theorem zeros_le_wt {k r:ℕ} {S:Finset Dom} {U:R→Dom→B} {D:B[X]} {P:R→B[X]}
    (hF:Frac k r S U D P) {E:MvPolynomial R L[X]}
    (hE:atFracs E (fun i => rat (P i) / rat D)≠0) :
    #{x∈S | atPoint E x (fun i => U i x)=0}≤wt k r E:=by
  have cl:=fun (A:Type) [CommRing A] => clear_denoms (A:=A) E (D.map (algebraMap B L))
    fun i => (P i).map (algebraMap B L)
  set G := ∑ b∈E.support,E.coeff b * (∏ i,(P i).map (algebraMap B L) ^ b i) *
    D.map (algebraMap B L) ^ (E.totalDegree - ∑ i,b i)
  have hD:=rat_ne (map_ne_zero (f:=algebraMap B L) hF.ne)
  have hG:G≠0:=fun e => by
    have:=cl _ (algebraMap _ (RatFunc L)) (fun i => subst (rat (P i) / rat D) (rat X)) fun i => by
      rw [subst_X_div,mul_div_cancel₀ _ hD]
    rw [e,map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hD) hE this.symm
  have hdeg:G.natDegree≤wt k r E:=by
    refine natDegree_sum_le_of_forall_le _ _ fun b hb => le_trans ?_ (le_sup (f:=fun b =>
      (E.coeff b).natDegree + (∑ i,b i) * (k + r - 1) + (E.totalDegree - ∑ i,b i) * r) hb)
    refine natDegree_mul_le_of_le (natDegree_mul_le_of_le le_rfl ?_)
      (natDegree_pow_le_of_le _ (by rw [natDegree_map]; exact hF.degD))
    rw [sum_mul]
    refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_pow_le_of_le _ ?_)
    rw [natDegree_map]
    rcases (deg_lt_iff _ _).1 (hF.degP i) with h | h
    · simp [h]
    · omega
  by_contra hc
  refine hG (eq_zero_of_ev (S:={x∈S | atPoint E x (fun i => U i x)=0})
    ((deg_lt_iff _ _).2 (Or.inr (by omega))) fun x hx => ?_)
  obtain ⟨h1,h2⟩:=mem_filter.1 hx
  have:=cl _ (evalRingHom (algebraMap B L x)) (fun i => algebraMap B L (U i x)) fun i => by
    change ev _ x * _=ev _ x
    rw [ev_map,ev_map,← map_mul,hF.eq i x h1]
  refine this.trans (mul_eq_zero_of_right _ (Eq.trans ?_ h2))
  rw [atPoint,MvPolynomial.aeval_def]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp_left (evalRingHom (algebraMap B L x)) _ _ E).symm
  congr 1
  funext i
  simp
lemma atPoint_linEq (g:L[X]) (Mu:R→ L[X]) (x:Dom) (v:R→B) :
    atPoint (linEq g Mu) x v=0↔ev g x = ∑ i,ev (Mu i) x * algebraMap B L (v i):=by
  simp [atPoint,linEq,ev_sum,sub_eq_zero]
lemma atFracs_linEq (g:L[X]) (Mu:R→ L[X]) (φ:R→RatFunc B) :
    atFracs (linEq g Mu) φ=rat g - ∑ i,rat (Mu i) * subst (φ i) (rat X):=by
  simp only [atFracs,linEq,map_sub,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
lemma wt_linEq {k r d:ℕ} (hk:0 < k) {g:L[X]} {Mu:R→ L[X]} (hg:g.degree < (k + d:ℕ))
    (hM : ∀ i,(Mu i).natDegree≤d):wt k r (linEq g Mu)≤k + d + r - 1:=by
  have he:(linEq g Mu).totalDegree≤1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  refine Finset.sup_le fun b hb => ?_
  have hle : ∑ i,b i≤(linEq g Mu).totalDegree:=by
    have:=MvPolynomial.le_totalDegree hb
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  have hc:(linEq g Mu).coeff b=(if 0=b then g else 0) -
      ∑ i,Mu i * if Finsupp.single i 1=b then 1 else 0:=by
    simp only [linEq,MvPolynomial.coeff_sub,MvPolynomial.coeff_sum,MvPolynomial.coeff_C,
      MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
  by_cases h0:0=b
  · subst h0
    have h1:g.natDegree≤k + d - 1:=by
      rcases (deg_lt_iff _ _).1 hg with h | h
      · simp [h]
      · omega
    have h2:=Nat.mul_le_mul_right r he
    simp [hc]
    omega
  · have h1 : ∑ i,b i≠0:=fun e => h0 (by
      ext i; exact ((sum_eq_zero_iff.1 e) i (mem_univ i)).symm)
    have h2:((linEq g Mu).coeff b).natDegree≤d:=by
      rw [hc,ite_eq_right h0,zero_sub,natDegree_neg]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      split_ifs
      · simpa using hM i
      · simp
    rw [show ∑ i,b i=1 by omega,show (linEq g Mu).totalDegree=1 by omega]
    omega
theorem solver_exists (k r:ℕ):Nonempty (Solver k r Dom W M):=by
  have : ∀ (U:W→M→Dom→B) S,∃ D P,CommonDenom k r U S →
      Frac k r S (fun i:W × M => U i.1 i.2) D P:=fun U S => by
    by_cases h:CommonDenom k r U S
    · obtain ⟨D,hD⟩:=h
      choose P hP using hD
      rcases isEmpty_or_nonempty W with hW | ⟨⟨i⟩⟩
      · exact ⟨1,0,fun _ => ⟨one_ne_zero,by simp,fun c => isEmptyElim c.1,fun c => isEmptyElim c.1⟩⟩
      · exact ⟨D,fun i => P i.1 i.2,fun _ =>
          ⟨(hP i).ne,(hP i).degD,fun c => (hP c.1).degP c.2,fun c => (hP c.1).eq c.2⟩⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose D P h using this
  exact ⟨⟨D,P,h⟩⟩
lemma Frac.isFr {k r:ℕ} {S:Finset Dom} {U:R→Dom→B} {D:B[X]} {P:R→B[X]}
    (h:Frac k r S U D P):IsFr k r fun i => rat (P i) / rat D :=
  ⟨D,P,h.ne,h.degD,fun i => ⟨h.degP i,rfl⟩⟩
lemma Frac.fracs_eq {k r:ℕ} {S:Finset Dom} {U:R→Dom→B} {D D':B[X]} {P P':R→B[X]}
    (h:Frac k r S U D P) (h':Frac k r S U D' P') (hS:k + 2 * r≤(Finset.card S)) (i:R) :
    rat (P i) / rat D=rat (P' i) / rat D':=by
  rw [div_eq_div_iff (rat_ne h.ne) (rat_ne h'.ne),rat,rat,rat,rat,← map_mul,← map_mul,
    mul_comm (P i),mul_comm (P' i),h.cross h' (by omega)]
lemma Frac.subset {E M:Type} [Field E] [Algebra B E] {k r:ℕ} {S S':Finset Dom}
    {V:M→Dom→E} {D:E[X]} {P:M→E[X]} (h:Frac k r S V D P) (hS:S' ⊆ S) :
    Frac k r S' V D P:=⟨h.ne,h.degD,h.degP,fun c x hx => h.eq c x (hS hx)⟩
lemma Frac.row {k r:ℕ} {S:Finset Dom} {U:W→M→Dom→B} {D:B[X]} {P:W × M→B[X]}
    (h:Frac k r S (fun i => U i.1 i.2) D P) (i:W):Frac k r S (U i) D fun c => P (i,c) :=
  ⟨h.ne,h.degD,fun c => h.degP (i,c),fun c => h.eq (i,c)⟩
variable {Off:Set (Fin s→M→Dom→K)} {ε₁ εq:ℝ≥0} {z:Ch→Fin s→W→K[X]}
  {N k r As Θ:ℕ} {pts:Q→Set Dom}
  {ω:(W × M→RatFunc B)→Option Wit} {Rel:St→Wit→Prop}
  {ext:(W→M→Dom→B)→Finset Dom→Option Wit}
def State.Few (p:State St W M L Dom) (Θ:ℕ):Prop :=
  ∃ T:Finset Dom,(Finset.card T)≤Θ ∧ ∀ T',p.accepts T'→T' ⊆ T
lemma State.few_of_small {p:State St W M L Dom} (h:(Finset.card p.S)≤Θ):p.Few Θ :=
  ⟨p.S,h,fun _ ha x hx => (ha.2 x hx).1⟩
lemma State.few_of {p:State St W M L Dom} (h : ¬ p.fin.ok ∨ ∃ E∈p.fin.eqs,
    #{x∈p.S | atPoint E x (fun i => p.U i.1 i.2 x)=0}≤Θ):p.Few Θ:=by
  rcases h with h | ⟨E,hE,h⟩
  · exact ⟨∅,by simp,fun _ ha => (h ha.1).elim⟩
  · exact ⟨_,h,fun _ ha x hx => mem_filter.2 ⟨(ha.2 x hx).1,(ha.2 x hx).2 E hE⟩⟩
lemma State.few_of_fracs {p:State St W M L Dom} {D:B[X]} {P:W × M→B[X]}
    (hF:Frac k r p.S (fun i => p.U i.1 i.2) D P) (h : ¬ p.fin.ok ∨ ∃ E∈p.fin.eqs,
      wt k r E≤Θ∧atFracs E (fun i => rat (P i) / rat D)≠0):p.Few Θ :=
  State.few_of (h.imp_right fun ⟨E,hE,hwt,hne⟩ => ⟨E,hE,(zeros_le_wt hF hne).trans hwt⟩)
lemma points_knowledge (hq:LastRound pts Θ εq) {p:State St W M L Dom}
    (h:(¬ ∃ w∈ext p.U p.S,Rel p.st w)→p.Few Θ):(points εq pts ext p).Knowledge Rel:=by
  by_cases hw : ∃ w∈ext p.U p.S,Rel p.st w
  · refine Proto.rbr_coin_of_forall fun q => ?_
    exact fun _ => hw
  · obtain ⟨T,h1,h2⟩:=h hw
    exact ⟨_,hq T h1,fun q hb ha => (hb (h2 _ ha)).elim⟩
section
variable {U₀:Fin s→M→Dom→K} {U:W→M→Dom→B} {z:Fin s→W→K[X]}
  {π:St→Proto (Final (W × M) L)} {Concl:Finset Dom→Prop}
lemma respond_rbr {good:State St W M L Dom→Prop} (h3:ForAllResponses N As U₀ U z Concl)
    (h : ∀ st S,(∀ S' ⊆ S,As≤(Finset.card S')→Concl S')→(π st).RBR fun o => good ⟨st,U,S,o⟩) :
    (respond U₀ U z N π).RBR good:=fun g st => (Proto.rbr_bind _ _).2
  (h st _ (h3 (fun a c => g a c) fun a c => mem_degreeLT.1 (g a c).2))
theorem respond_core (hq:LastRound pts Θ εq) (h3:ForAllResponses N As U₀ U z Concl)
    (h4 : ∀ st S,Θ < (Finset.card S)→(As≤(Finset.card S)→Concl S)→(¬ ∃ w∈ext U S,Rel st w) →
      (π st).RBR fun o => State.Few ⟨st,U,S,o⟩ Θ) :
    ((respond U₀ U z N π).bind (points εq pts ext)).Knowledge Rel:=by
  refine (Proto.rbr_bind _ _).2 (respond_rbr h3 fun st S h5 => ?_)
  by_cases h:Θ < (Finset.card S) ∧ ¬ ∃ w∈ext U S,Rel st w
  · exact (h4 st S h.1 (h5 S Subset.rfl) h.2).mono fun o ho => points_knowledge hq fun _ => ho
  · exact Proto.rbr_of_forall (fun o => points_knowledge hq fun hw =>
      State.few_of_small (not_lt.1 fun hS => h ⟨hS,hw⟩)) _
theorem respond_fracs (A:Solver k r Dom W M) (hΘ:As - 1≤Θ) (hq:LastRound pts Θ εq)
    (h3:ForAllResponses N As U₀ U z (CommonDenom k r U))
    (h4 : ∀ st,∀ φ∈fracList k r As (fun i:W × M => U i.1 i.2),(¬ ∃ w∈ω φ,Rel st w) →
      (π st).RBR fun o => ¬ o.ok ∨ ∃ E∈o.eqs,wt k r E≤Θ∧atFracs E φ≠0) :
    ((respond U₀ U z N π).bind (points εq pts fun U S => ω (A.fracs U S))).Knowledge Rel :=
  respond_core hq h3 fun st S hS hc hw =>
    have hF:=A.spec U S (hc (by omega))
    (h4 st _ ⟨S,_,_,by omega,hF,rfl⟩ hw).mono fun _ ho => State.few_of_fracs hF ho
end
lemma fracList_isFr {U:R→Dom→B} {φ:R→RatFunc B} (h:φ∈fracList k r As U) :
    IsFr k r φ:=by
  obtain ⟨S,D,P,-,h,rfl⟩:=h
  exact h.isFr
variable {π:Ch→St→Proto (Final (W × M) L)}
theorem compile_knowledge (A:Solver k r Dom W M)
    (h1:FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st,SoundForFractions k r Θ ω (Rel st) (π χ st)) (hΘ:As - 1≤Θ)
    (hq:LastRound pts Θ εq) :
    (compile Off ε₁ z N π εq pts fun U S => ω (A.fracs U S)).Knowledge Rel :=
  fun U => ⟨_,h1 _ U.1.2 U.2,fun χ hχ => respond_fracs A hΘ hq (not_not.1 hχ)
    fun st φ hφ => hπ χ st φ (fracList_isFr hφ)⟩
theorem commit_columns {εq:ℝ}
    (h1:FirstRound Off z N As (fun U S => CommonDenom k r U S∧UniqueFrac k r U S) ε₁)
    (hπ : ∀ χ st,SoundForFractions k r Θ ω (Rel st) (π χ st)) (hΘ:As - 1≤Θ)
    (hq:LastRound pts Θ εq) :
    (commit Off ε₁ z N π).RBR fun p => p.Columns k r ω Rel εq pts:=by
  refine fun U => ⟨_,h1 _ U.1.2 U.2,fun χ hχ => respond_rbr (not_not.1 hχ) fun st S h5 => ?_⟩
  have few : ∀ p:State St W M L Dom,p.Few Θ→p.Columns k r ω Rel εq pts :=
    fun p ⟨T,h1,h2⟩ 𝒜 h => absurd ((Pr_mono fun q hq => h2 _ hq.1).trans (hq T h1)) (not_le.2 h)
  by_cases hS:As≤(Finset.card S)
  swap
  · exact Proto.rbr_of_forall (fun o => few _ (State.few_of_small (by dsimp only; omega))) _
  obtain ⟨A⟩:=solver_exists (Dom:=Dom) (W:=W) (M:=M) k r
  have hF:=A.spec _ S (h5 S Subset.rfl hS).1
  by_cases hw : ∃ w∈ω (A.fracs U.2 S),Rel st w
  swap
  · exact (hπ χ st _ hF.isFr hw).mono fun o ho => few _ (State.few_of_fracs hF ho)
  refine Proto.rbr_of_forall (fun o 𝒜 h => ?_) _
  have hA:As ≤ #(S∩𝒜):=by
    by_contra hc
    refine absurd ((Pr_mono fun q hq x hx => ?_).trans (hq (S∩𝒜) (by omega))) (not_le.2 h)
    exact mem_inter.2 ⟨(hq.1.2 x hx).1,hq.2 hx⟩
  obtain ⟨c1,c2⟩:=h5 _ inter_subset_left hA
  refine ⟨c1,fun D P hP => ?_⟩
  have e:(fun i => rat (P i) / rat D)=A.fracs U.2 S:=funext fun i => by
    rw [Solver.fracs,div_eq_div_iff (rat_ne hP.ne) (rat_ne hF.ne),rat,rat,rat,rat,← map_mul,
      ← map_mul,mul_comm (P i),mul_comm _ D]
    exact congrArg _ (c2 _ _ _ _ (hF.subset inter_subset_left).row hP.row i.1 i.2)
  rwa [e]
theorem compile_complete {e:ℕ} (hz : ∀ χ a i,(z χ a i).natDegree≤e) (hN:k + e≤N)
    (f₀:Fin s→M→K[X]) (h₀ : ∀ a c,(f₀ a c).degree < N) (hOff:(fun a c => ev (f₀ a c))∈Off)
    (f:W × M→B[X]) (hf : ∀ i,(f i).degree < k) (st:St)
    (hπ : ∀ χ,(π χ st).Complete fun o =>
      o.ok ∧ ∀ E∈o.eqs,∀ x:Dom,atPoint E x (fun i => ev (f i) x)=0) :
    (compile Off ε₁ z N π εq pts ext).Complete fun o => o.st=st∧o.accept:=by
  refine (Proto.complete_bind _ _).2 ⟨(⟨_,hOff⟩,fun i c => ev (f (i,c))),fun χ => ⟨fun a c =>
    ⟨f₀ a c + ∑ i,z χ a i * (f (i,c)).map (algebraMap B K),mem_degreeLT.2 (deg_add_lt (h₀ a c)
      (deg_sum_lt _ fun i _ => deg_mul_lt (hz χ a i) (by rw [degree_map]; exact hf _) hN))⟩,st,
    (Proto.complete_bind _ _).2 ((hπ χ).mono fun o ho q =>
      ⟨rfl,ho.1,fun x _ => ⟨?_,fun E hE => ho.2 E hE x⟩⟩)⟩⟩
  simp [agree,ev_sum,ev_map]
end PolyMultLevels
end
section
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B₀ B F I R J:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ:ℕ}
lemma fold_deg (y:J→F) {f:J→B₀[X]} {H:ℕ} (h : ∀ j,(f j).degree < H) :
    (fold y f).degree < H :=
  deg_sum_lt _ fun j _ => deg_mul_lt (d:=0) (by simp) (by rw [degree_map]; exact h j) le_rfl
lemma fold_eval (y:J→F) (f:J→B₀[X]) (ζ:F) :
    (fold y f).eval ζ = ∑ j,y j * aeval ζ (f j):=by
  simp [fold,eval_finsetSum,eval_map_algebraMap]
lemma foldRat_div (y:J→F) (m:J→B₀[X]) (N:B₀[X]) :
    foldRat y (fun j => rat (m j) / rat N)=rat (fold y m) / rat (N.map (algebraMap B₀ F)):=by
  simp only [foldRat,subst_X_div,fold]
  simp only [rat,map_sum,map_mul,sum_div,mul_div_assoc]
lemma foldRat_rat (y:J→F) (f:J→B₀[X]):foldRat y (fun j => rat (f j))=rat (fold y f):=by
  simpa using foldRat_div y f 1
variable {σ:Split B₀ B I μ} {ζ:F} {y:R × I→F} {d:ℕ} {Φ:B[X]→F} {Mu:R→B[X]}
lemma Split.asmRat_rat (σ:Split B₀ B I μ) (f:I→B₀[X]) :
    σ.asmRat (fun u => rat (f u))=rat (σ.asm f):=by
  simpa using σ.asmRat_div f 1
lemma Realises.sum (h:Realises σ ζ y d Φ Mu) {ι:Type} (t:Finset ι) (p:ι→B[X]) :
    Φ (∑ i∈t,p i) = ∑ i∈t,Φ (p i):=map_sum (AddMonoidHom.mk' Φ h.add) p t
lemma Realises.mul_asm (h:Realises σ ζ y d Φ Mu) (M:B[X]) (f:I→B₀[X]) :
    Φ (M * σ.asm f) = ∑ u,Φ (M * σ.b u) * aeval ζ (f u):=by
  rw [Split.asm,mul_sum,h.sum]
  exact sum_congr rfl fun u _ => by rw [mul_comm (Φ _),← h.semi]; congr 1; ring
lemma Realises.eq_cmp (h:Realises σ ζ y d Φ Mu) (p:B[X]) :
    Φ p = ∑ u,Φ (σ.b u) * aeval ζ (σ.cmp p u):=by
  simpa [σ.asm_cmp] using h.mul_asm 1 (σ.cmp p)
lemma Realises.apply_asm (h:Realises σ ζ y d Φ Mu) (f:R × I→B₀[X]) :
    Φ (∑ i,Mu i * σ.asm fun u => f (i,u))=(fold y f).eval ζ:=by
  simp only [h.sum,h.mul_asm,h.weight,fold_eval,Fintype.sum_prod_type]
lemma rat_eq_iff {E:Type} [Field E] {D g:E[X]} (hD:D≠0) (Mu P:R→E[X]) :
    rat g = ∑ i,rat (Mu i) * (rat (P i) / rat D)↔D * g = ∑ i,Mu i * P i:=by
  simp only [← mul_div_assoc,← sum_div]
  rw [eq_div_iff (rat_ne hD),← rat_inj.eq_iff,mul_comm D]
  simp only [rat,map_sum,map_mul]
theorem second_sound [FiniteDimensional B₀ B] (σ:Split B₀ B I μ) {H r:ℕ} {D:B[X]}
    {P:R→B[X]} (hD:D≠0) (hr:D.natDegree≤r) (hP : ∀ i,(P i).degree < (μ * H + r:ℕ))
    {φ:R × I→RatFunc B₀} (hφ : ∀ i,rat (P i) / rat D=σ.asmRat fun u => φ (i,u))
    (y:R × I→F) {h:F[X]} (hh:h.degree < H) (hne:rat h≠foldRat y φ) :
    ∃ bad:Finset F,(Finset.card bad)≤H + Module.finrank B₀ B * r - 1 ∧ ∀ ζ∉bad,∀ d Φ Mu,
      Realises σ ζ y d Φ Mu → ∀ g₂,Φ g₂=h.eval ζ →
        rat g₂ ≠ ∑ i,rat (Mu i) * (rat (P i) / rat D):=by
  obtain ⟨N,D',hN,hd,e,h1,h2⟩:=σ.components hD hr
  let m:R × I→B₀[X]:=fun j => σ.cmp (D' * P j.1) j.2
  have eφ:φ=fun j => rat (m j) / rat N :=
    funext fun j => congrFun (σ.asmRat_inj ((hφ j.1).symm.trans (h1 _))) j.2
  have hN':=(hN.map (algebraMap B₀ F)).ne_zero
  have hΔ:N.map (algebraMap B₀ F) * h - fold y m≠0:=fun e0 => hne (by
    rw [eφ,foldRat_div,eq_div_iff (rat_ne hN'),← sub_eq_zero.1 e0,mul_comm,rat,rat,rat,map_mul])
  have hdeg:(N.map (algebraMap B₀ F) * h - fold y m).degree < (H + Module.finrank B₀ B * r:ℕ) :=
    deg_sub_lt (deg_mul_lt (by rwa [natDegree_map]) hh le_rfl) (fold_deg y fun j => h2 H _ (hP _) _)
  refine ⟨(N.map (algebraMap B₀ F) * h - fold y m).roots.toFinset,?_,?_⟩
  · have:=((deg_lt_iff _ _).1 hdeg).resolve_left hΔ
    exact ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (by omega)
  intro ζ hζ d Φ Mu hR g₂ hg hg2
  rw [rat_eq_iff hD] at hg2
  apply hζ
  rw [Multiset.mem_toFinset,mem_roots hΔ,IsRoot,eval_sub,eval_mul,eval_map_algebraMap,← hg,
    ← hR.semi,← hR.apply_asm,← e,mul_comm D,mul_assoc,hg2,mul_sum,sub_eq_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show (fun u => m (i,u))=σ.cmp (D' * P i) from rfl,σ.asm_cmp]
  ring
variable {Dom:Finset B}
theorem passing_lt {k r d:ℕ} {S:Finset Dom} {U:R→Dom→B} {D g₂:B[X]} {P Mu:R→B[X]}
    (hF:Frac k r S U D P) (hM : ∀ i,(Mu i).natDegree≤d) (hg:g₂.degree < (k + d:ℕ))
    (hne:rat g₂ ≠ ∑ i,rat (Mu i) * (rat (P i) / rat D)) : #(passing S U Mu g₂) < k + d + r:=by
  by_contra hc
  apply hne
  rw [rat_eq_iff hF.ne,← sub_eq_zero]
  refine eq_zero_of_ev (S:=passing S U Mu g₂) (deg_sub_lt (deg_mul_lt hF.degD hg (by omega))
    (deg_sum_lt _ fun i _ => deg_mul_lt (hM i) (hF.degP i) (by omega))) fun x hx => ?_
  obtain ⟨h1,h2⟩:=mem_filter.1 hx
  simp only [ev_sub,ev_mul,ev_sum,h2,← hF.eq _ x h1,mul_sum,sub_eq_zero]
  exact sum_congr rfl fun i _ => by ring
theorem second_complete (h:Realises σ ζ y d Φ Mu) {H:ℕ} {f:R→B[X]}
    (hf : ∀ i,(f i).degree < (μ * H:ℕ)) (S:Finset Dom) :
    (fold y fun j => σ.cmp (f j.1) j.2).degree < H∧(∑ i,Mu i * f i).degree < (μ * H + d:ℕ) ∧
      Φ (∑ i,Mu i * f i)=(fold y fun j => σ.cmp (f j.1) j.2).eval ζ ∧
      passing S (fun i => ev (f i)) Mu (∑ i,Mu i * f i)=S:=by
  refine ⟨fold_deg y fun j => σ.cmp_deg (hf _) _,
    deg_sum_lt _ fun i _ => deg_mul_lt (h.deg i) (hf i) le_rfl,?_,filter_true_of_mem fun x _ => ?_⟩
  · rw [← h.apply_asm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show (fun u => σ.cmp (f (i,u).1) (i,u).2)=σ.cmp (f i)
      from rfl,σ.asm_cmp]
  · simp [ev_sum]
lemma rep_spec [FiniteDimensional B₀ F] (hζ:IsGenerator B₀ ζ) (y:F) :
    (rep B₀ ζ y).degree < Module.finrank B₀ F∧aeval ζ (rep B₀ ζ y)=y:=by
  refine Classical.epsilon_spec
    (p:=fun q:B₀[X] => q.degree < Module.finrank B₀ F∧aeval ζ q=y) ?_
  have h1:=IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite B₀ ζ)
  have h2:y∈Algebra.adjoin B₀ {ζ}:=by rw [← h1,hζ]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨p,rfl⟩:=h2
  have hm:=minpoly.monic (IsIntegral.of_finite B₀ ζ)
  refine ⟨p %ₘ minpoly B₀ ζ,(degree_modByMonic_lt p hm).trans_le (minpoly.degree_le _),?_⟩
  exact minpoly.aeval_modByMonic_minpoly p ζ
lemma rep_unique [FiniteDimensional B₀ F] (hζ:IsGenerator B₀ ζ) {q:B₀[X]}
    (hq:q.degree < Module.finrank B₀ F):rep B₀ ζ (aeval ζ q)=q:=by
  obtain ⟨h1,h2⟩:=rep_spec hζ (aeval ζ q)
  by_contra hne
  have:=minpoly.degree_le_of_ne_zero B₀ ζ (sub_ne_zero.2 hne) (by rw [map_sub,h2,sub_self])
  rw [(Field.primitive_element_iff_minpoly_degree_eq B₀ ζ).1 hζ] at this
  exact absurd (deg_sub_lt h1 hq) (not_lt.2 this)
lemma natDegree_le_pred {E:Type} [Field E] {p:E[X]} {n:ℕ} (h:p.degree < n) :
    p.natDegree≤n - 1:=by
  rcases (deg_lt_iff _ _).1 h with rfl | h
  · simp
  · omega
theorem realises_product [FiniteDimensional B₀ F] (σ:Split B₀ B I μ) (hζ:IsGenerator B₀ ζ)
    (v:R→F) (κ:I→F) :
    Realises σ ζ (fun j => v j.1 * κ j.2) ((Module.finrank B₀ F - 1) * μ)
      (fun p => ∑ u,κ u * aeval ζ (σ.cmp p u)) (fun i => aeval σ.sg (rep B₀ ζ (v i))):=by
  have hs : ∀ (q:B₀[X]) p,∑ u,κ u * aeval ζ (σ.cmp (aeval σ.sg q * p) u) =
      aeval ζ q * ∑ u,κ u * aeval ζ (σ.cmp p u):=fun q p => by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨l,hl⟩:=σ.cmp_eq u
    rw [hl,hl,σ.lamOf_semi,map_mul]; ring
  refine ⟨fun p p' => ?_,hs,fun i => ?_,fun i u => ?_⟩
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨l,hl⟩:=σ.cmp_eq u
    rw [hl,hl,hl,σ.lamOf_add,map_add,mul_add]
  · rw [natDegree_aeval,σ.deg]
    exact Nat.mul_le_mul_right _ (natDegree_le_pred (rep_spec hζ _).1)
  · have:(σ.b u:B[X])=σ.asm (Pi.single u 1):=by
      simp [Split.asm,Pi.single_apply,apply_ite (aeval σ.sg)]
    rw [hs,(rep_spec hζ _).2,this,σ.cmp_asm]
    simp [Pi.single_apply,apply_ite (aeval ζ)]
lemma Split.lam_eq (σ:Split B₀ B I μ) (τ:B →ₗ[B₀] B₀) :
    σ.lam τ=σ.lamOf (τ.comp ((lcoeff B (μ - 1)).restrictScalars B₀)):=rfl
theorem realises_dual [FiniteDimensional B₀ F] (σ:Split B₀ B I μ) (hζ:IsGenerator B₀ ζ)
    {τ:B →ₗ[B₀] B₀} {bs:I→B[X]} (hb:σ.IsDual τ bs) (y:R × I→F) :
    Realises σ ζ y (Module.finrank B₀ F * μ - 1) (fun p => aeval ζ (σ.lam τ p))
      (σ.multiplier bs y ζ):=by
  refine ⟨fun p p' => ?_,fun q p => ?_,fun i => ?_,fun i u => ?_⟩
  · rw [σ.lam_eq,σ.lamOf_add,map_add]
  · rw [σ.lam_eq,σ.lamOf_semi,map_mul]
  · rw [mul_comm]
    exact natDegree_le_pred (deg_sum_lt _ fun u _ => σ.mul_aeval_deg (hb.1 u) (rep_spec hζ _).1)
  · have : ∀ v,σ.lam τ (bs v * aeval σ.sg (rep B₀ ζ (y (i,v))) * σ.b u) =
        rep B₀ ζ (y (i,v)) * if v=u then 1 else 0:=fun v => by
      rw [← hb.2,σ.lam_eq,← σ.lamOf_semi]; congr 1; ring
    rw [Split.multiplier,sum_mul,σ.lam_eq,σ.lamOf_sum,← σ.lam_eq]
    simp [this,(rep_spec hζ _).2]
theorem realises_mask [FiniteDimensional B₀ F] (h:Realises σ ζ y d Φ Mu)
    (hd:d≤Module.finrank B₀ F * μ) (R':Type) [Fintype R'] :
    Realises (R:=R ⊕ R') σ ζ (fun j => Sum.elim (fun i => y (i,j.2)) (fun _ => 0) j.1)
      (Module.finrank B₀ F * μ) Φ (Sum.elim Mu fun _ => aeval σ.sg (minpoly B₀ ζ)):=by
  refine ⟨h.add,h.semi,?_,?_⟩
  · rintro (i | i)
    · exact (h.deg i).trans hd
    · rw [Sum.elim_inr,natDegree_aeval,σ.deg]
      exact Nat.mul_le_mul_right _ (minpoly.natDegree_le _)
  · rintro (i | i) u
    · exact h.weight i u
    · simp [h.semi]
theorem exists_dual (σ:Split B₀ B I μ) {τ:B →ₗ[B₀] B₀} (hτ:τ≠0) : ∃ bs,σ.IsDual τ bs:=by
  set l:=τ.comp ((lcoeff B (μ - 1)).restrictScalars B₀) with hl
  have hμ:=σ.pos
  have low : ∀ p:degreeLT B μ,∀ v,σ.lam τ (p * σ.b v)=C (l ((p * σ.b v) %ₘ σ.sg)):=by
    intro p v
    have hd:((p * σ.b v:B[X]) /ₘ σ.sg).degree < (μ - 1:ℕ) :=
      σ.div_deg (deg_mul_lt (natDegree_le_pred (mem_degreeLT.1 p.2)) (σ.b_deg v) le_rfl)
    conv_lhs => rw [← modByMonic_add_div (p * σ.b v:B[X]) σ.sg]
    rw [σ.lam_eq,σ.lamOf_add,σ.lamOf_sg,σ.lamOf_low _ (σ.mod_deg _),
      σ.lamOf_low _ (deg_lt_mono hd (by omega))]
    simp [hl,coeff_eq_zero_of_degree_lt hd]
  let Ψ:degreeLT B μ →ₗ[B₀] (I→B₀):=LinearMap.pi fun v =>
    l ∘ₗ ((modByMonicHom σ.sg ∘ₗ LinearMap.mulRight B (σ.b v:B[X]) ∘ₗ
      (degreeLT B μ).subtype).restrictScalars B₀)
  have hΨ : ∀ p v,Ψ p v=l ((p * σ.b v) %ₘ σ.sg):=fun _ _ => rfl
  have:=Module.Finite.of_basis σ.b
  have inj:Function.Injective Ψ:=by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    have hp0:(p:B[X])≠0:=fun e => hne (Subtype.ext e)
    have hz : ∀ q,σ.lam τ (p * q)=0:=fun q => by
      rw [← σ.asm_cmp q,σ.lam_eq,σ.lamOf_asm,← σ.lam_eq]
      simp [low,← hΨ,hp]
    obtain ⟨a,ha⟩ : ∃ a,τ a≠0:=by
      by_contra h
      push Not at h
      exact hτ (LinearMap.ext h)
    have hd:=((deg_lt_iff _ _).1 (mem_degreeLT.1 p.2)).resolve_left hp0
    obtain ⟨e,he⟩ : ∃ e,μ - 1=p.1.natDegree + e:=⟨μ - 1 - p.1.natDegree,by omega⟩
    have h1:=hz (monomial e (a / p.1.leadingCoeff))
    rw [σ.lam_eq,σ.lamOf_low _ (deg_mul_lt (n:=e + 1) le_rfl
      ((degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self e)) (by omega)),
      C_eq_zero] at h1
    apply ha
    rw [← h1]
    change _=τ (AddMonoidAlgebra.coeff _ (μ - 1))
    rw [he,coeff_mul_monomial,coeff_natDegree,mul_div_cancel₀ _ (leadingCoeff_ne_zero.2 hp0)]
  have surj:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_eq_card_basis σ.b,Module.finrank_fintype_fun_eq_card])).1 inj
  choose bs hbs using fun u => surj (Pi.single u 1)
  refine ⟨fun u => bs u,fun u => mem_degreeLT.1 (bs u).2,fun u v => ?_⟩
  rw [low,← hΨ,hbs]
  simp [Pi.single_apply,apply_ite C,eq_comm]
theorem second_points [FiniteDimensional B₀ B] (σ:Split B₀ B I μ) {H r:ℕ} {S:Finset Dom}
    {U:R→Dom→B} {D:B[X]} {P:R→B[X]} (hF:Frac (μ * H) r S U D P)
    {φ:R × I→RatFunc B₀} (hφ : ∀ i,rat (P i) / rat D=σ.asmRat fun u => φ (i,u))
    (y:R × I→F) {h:F[X]} (hh:h.degree < H) (hne:rat h≠foldRat y φ) :
    ∃ bad:Finset F,(Finset.card bad)≤H + Module.finrank B₀ B * r - 1 ∧ ∀ ζ∉bad,∀ d Φ Mu,
      Realises σ ζ y d Φ Mu → ∀ g₂:B[X],g₂.degree < (μ * H + d:ℕ)→Φ g₂=h.eval ζ →
        #(passing S U Mu g₂) < μ * H + d + r:=by
  obtain ⟨bad,h1,h2⟩:=second_sound σ hF.ne hF.degD hF.degP hφ y hh hne
  exact ⟨bad,h1,fun ζ hζ d Φ Mu hR g₂ hg hc => passing_lt hF hR.deg hg (h2 ζ hζ d Φ Mu hR g₂ hc)⟩
lemma padded_degree_eq [FiniteDimensional B₀ F] (σ:Split B₀ B I μ) (k:ℕ) :
    k + Module.finrank B₀ F * μ - 1=k + (Module.finrank B₀ F * μ - 1):=by
  have:=Nat.mul_pos (Module.finrank_pos (R:=B₀) (M:=F)) σ.pos
  omega
theorem second_points_dual [FiniteDimensional B₀ B] [FiniteDimensional B₀ F] (σ:Split B₀ B I μ)
    {τ:B →ₗ[B₀] B₀} {bs:I→B[X]} (hb:σ.IsDual τ bs) {H r:ℕ} {S:Finset Dom}
    {U:R→Dom→B} {D:B[X]} {P:R→B[X]} (hF:Frac (μ * H) r S U D P)
    {φ:R × I→RatFunc B₀} (hφ : ∀ i,rat (P i) / rat D=σ.asmRat fun u => φ (i,u))
    (y:R × I→F) {h:F[X]} (hh:h.degree < H) (hne:rat h≠foldRat y φ) :
    ∃ bad:Finset F,(Finset.card bad)≤H + Module.finrank B₀ B * r - 1 ∧ ∀ ζ∉bad,IsGenerator B₀ ζ →
      ∀ g₂:B[X],g₂.degree < (μ * H + Module.finrank B₀ F * μ - 1:ℕ) →
        aeval ζ (σ.lam τ g₂)=h.eval ζ →
        #(passing S U (σ.multiplier bs y ζ) g₂) < (μ * H + Module.finrank B₀ F * μ - 1) + r:=by
  obtain ⟨bad,h1,h2⟩:=second_points σ hF hφ y hh hne
  rw [padded_degree_eq σ]
  exact ⟨bad,h1,fun ζ hζ hg => h2 ζ hζ _ _ _ (realises_dual σ hg hb y)⟩
theorem second_complete_dual [FiniteDimensional B₀ F] (σ:Split B₀ B I μ)
    {τ:B →ₗ[B₀] B₀} {bs:I→B[X]} (hb:σ.IsDual τ bs) (hζ:IsGenerator B₀ ζ) (y:R × I→F)
    {H:ℕ} {f:R→B[X]} (hf : ∀ i,(f i).degree < (μ * H:ℕ)) (S:Finset Dom) :
    (fold y fun j => σ.cmp (f j.1) j.2).degree < H ∧
      (∑ i,σ.multiplier bs y ζ i * f i).degree < (μ * H + Module.finrank B₀ F * μ - 1:ℕ) ∧
      aeval ζ (σ.lam τ (∑ i,σ.multiplier bs y ζ i * f i)) =
        (fold y fun j => σ.cmp (f j.1) j.2).eval ζ ∧
      passing S (fun i => ev (f i)) (σ.multiplier bs y ζ) (∑ i,σ.multiplier bs y ζ i * f i)=S:=by
  rw [padded_degree_eq σ]
  exact second_complete (realises_dual σ hζ hb y) hf S
end PolyMultLevels
end
section
open Polynomial Finset
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B₀ B F I R J O:Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ:ℕ}
lemma fold_coeff (y:J→F) (f:J→B₀[X]) (a:ℕ) :
    (fold y f).coeff a = ∑ j,y j * algebraMap B₀ F ((f j).coeff a):=by
  simp [fold]
lemma exists_test {H:ℕ} {φ:J→RatFunc B₀} (hφ : ¬ ∃ f:Table B₀ J H,∀ j,φ j=rat (f j)) :
    ∃ l:J→B₀,l≠0 ∧ ∀ (y:J→F) (h:F[X]),h.degree < H→ rat h=foldRat y φ →
      ∑ j,y j * algebraMap B₀ F (l j)=0:=by
  obtain ⟨N,m,hN,hm⟩:=common_denom φ
  have hN':=hN.map (algebraMap B₀ F)
  have key : ∀ (y:J→F) (h:F[X]),rat h=foldRat y φ →
      fold y (fun j => m j /ₘ N)=h∧fold y (fun j => m j %ₘ N)=0:=fun y h e => by
    rw [funext hm,foldRat_div,eq_div_iff (rat_ne hN'.ne_zero),rat,rat,← map_mul,
      rat_inj.eq_iff,mul_comm] at e
    have e1:=congrArg (divByMonicHom (N.map (algebraMap B₀ F))) e
    have e2:=congrArg (modByMonicHom (N.map (algebraMap B₀ F))) e
    simp only [fold,C_mul',map_sum,map_smul,divByMonicHom_apply,modByMonicHom_apply,
      mul_divByMonic_cancel_left _ hN',self_mul_modByMonic hN'] at e1 e2
    simp only [fold,C_mul',map_divByMonic _ hN,map_modByMonic _ hN]
    exact ⟨e1.symm,e2.symm⟩
  by_cases h1 : ∃ j a,(m j %ₘ N).coeff a≠0
  · obtain ⟨j,a,ha⟩:=h1
    exact ⟨fun j => (m j %ₘ N).coeff a,fun e => ha (congrFun e j),fun y h _ e => by
      rw [← fold_coeff,(key y h e).2,coeff_zero]⟩
  by_cases h2 : ∃ j a,H≤a∧(m j /ₘ N).coeff a≠0
  · obtain ⟨j,a,hH,ha⟩:=h2
    exact ⟨fun j => (m j /ₘ N).coeff a,fun e => ha (congrFun e j),fun y h hh e => by
      rw [← fold_coeff,(key y h e).1,(degree_lt_iff_coeff_zero _ _).1 hh a hH]⟩
  push Not at h1 h2
  refine (hφ ⟨fun j => ⟨m j /ₘ N,mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 (h2 j))⟩,
    fun j => ?_⟩).elim
  have:=modByMonic_add_div (m j) N
  rw [show m j %ₘ N=0 from Polynomial.ext (h1 j),zero_add] at this
  rw [hm j,div_eq_iff (rat_ne hN.ne_zero),rat,rat,rat,← map_mul,mul_comm,this]
lemma avoid_fold {H:ℕ} {Rel:Table B₀ J H→Prop} {π:Proto O} {y:O→J→F}
    {Adm:O→Set F[X]} (h1:S1 Rel π y Adm) (h2:S2 B₀ π y) {φ:J→RatFunc B₀}
    (hφ : ∀ f:Table B₀ J H,(∀ j,φ j=rat (f j)) → ¬ Rel f) :
    π.RBR fun o => ∀ h:degreeLT F H,h.1∈Adm o→ rat h.1≠foldRat (y o) φ:=by
  by_cases h : ∃ f:Table B₀ J H,∀ j,φ j=rat (f j)
  · obtain ⟨f,hf⟩:=h
    refine (h1 f (hφ f hf)).mono fun o ho h hh e => ho ?_
    rw [funext hf,foldRat_rat] at e
    rwa [← rat_inj e]
  · obtain ⟨l,hl,h⟩:=exists_test (F:=F) h
    exact (h2 l hl).mono fun o ho g _ e => ho (h _ _ (mem_degreeLT.1 g.2) e)
lemma Split.table_eq (σ:Split B₀ B I μ) {H:ℕ} {φ:R→RatFunc B} {f:Table B₀ (R × I) H} :
    σ.table H φ=some f ↔ ∀ i,φ i=rat (σ.asm fun u => f (i,u)):=by
  unfold Split.table
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨fun e => e ▸ h.choose_spec,fun e => funext fun j => Subtype.ext ?_⟩
    exact congrFun (σ.asm_inj (rat_inj ((h.choose_spec j.1).symm.trans (e j.1)))) j.2
  · exact ⟨fun e => (nomatch e),fun e => (h ⟨f,e⟩).elim⟩
lemma polys_eq {k:ℕ} {φ:R→RatFunc B₀} {f:Table B₀ R k} :
    polys k φ=some f ↔ ∀ i,φ i=rat (f i):=by
  unfold polys
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨fun e => e ▸ h.choose_spec,fun e => funext fun j => Subtype.ext ?_⟩
    exact rat_inj ((h.choose_spec j).symm.trans (e j))
  · exact ⟨fun e => (nomatch e),fun e => (h ⟨f,e⟩).elim⟩
lemma exists_coeffs (θ:F →ₗ[B₀] B₀) (h:F[X]) : ∃ h':B₀[X],∀ a,h'.coeff a=θ (h.coeff a) :=
  ⟨∑ n∈h.support,monomial n (θ (h.coeff n)),fun a => by
    simp only [finsetSum_coeff,coeff_monomial,Finsupp.single_apply,sum_ite_eq',mem_support_iff]
    split_ifs with e
    · rfl
    · rw [not_not.1 e,map_zero]⟩
lemma dual_sum (θ:F →ₗ[B₀] B₀) (y:J→F) (v:J→B₀) :
    θ (∑ j,y j * algebraMap B₀ F (v j)) = ∑ j,θ (y j) * v j:=by
  rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
lemma rat_C_mul (c:B₀) (p:B₀[X]):rat (C c * p)=c • rat p:=by
  rw [rat,map_mul,RatFunc.algebraMap_C,RatFunc.smul_eq_C_mul]
lemma Projection.fold_eq {H:ℕ} (π:Projection B₀ H) {φ:J→RatFunc B₀} {y:J→F} {h:F[X]}
    (hh:h.degree < H) (e:rat h=foldRat y φ):h=fold y fun j => (π.pr (φ j):B₀[X]):=by
  obtain ⟨N,m,hN,hm⟩:=common_denom φ
  rw [funext hm,foldRat_div,eq_div_iff (rat_ne (hN.map _).ne_zero),rat,rat,← map_mul,
    rat_inj.eq_iff] at e
  ext a
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff B₀]
  intro θ
  obtain ⟨h',hc⟩:=exists_coeffs θ h
  have hd:h'∈degreeLT B₀ H:=mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 fun n hn => by
    rw [hc,(degree_lt_iff_coeff_zero _ _).1 hh n hn,map_zero])
  have e1:h' * N = ∑ j,C (θ (y j)) * m j:=by
    ext n
    have:=congrArg (fun p => θ (p.coeff n)) e
    simp only [fold_coeff,dual_sum] at this
    simp only [coeff_mul,map_sum,coeff_map] at this
    simp only [finsetSum_coeff,coeff_C_mul,← this]
    rw [coeff_mul]
    exact sum_congr rfl fun i _ => by
      rw [hc,mul_comm (h.coeff _),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have e2:rat h' = ∑ j,θ (y j) • φ j:=by
    simp only [hm,← smul_div_assoc,← rat_C_mul,← sum_div]
    rw [eq_div_iff (rat_ne hN.ne_zero),rat,rat,← map_mul,e1,map_sum]
  have e3:=π.fix ⟨h',hd⟩
  rw [e2,map_sum] at e3
  have e4:=congrArg (fun p:degreeLT B₀ H => p.1.coeff a) e3
  simp only [map_smul,Submodule.coe_sum,Submodule.coe_smul,finsetSum_coeff,Polynomial.coeff_smul,
    smul_eq_mul] at e4
  rw [map_sub,fold_coeff,dual_sum,e4,hc,sub_self]
lemma avoid_proj {H:ℕ} (pr:Projection B₀ H) {Rel:Table B₀ J H→Prop} {π:Proto O}
    {y:O→J→F} {Adm:O→Set F[X]} (h1:S1 Rel π y Adm) {φ:J→RatFunc B₀}
    (hφ : ¬ Rel fun j => pr.pr (φ j)) :
    π.RBR fun o => ∀ h:degreeLT F H,h.1∈Adm o→ rat h.1≠foldRat (y o) φ :=
  by
  refine (h1 _ hφ).mono fun _ ho h hh e => ho ?_
  rwa [← pr.fold_eq (mem_degreeLT.1 h.2) e]
lemma polyPart_div (m:B₀[X]) {N:B₀[X]} (hN:N.Monic) :
    (rat m / rat N).num /ₘ (rat m / rat N).denom=m /ₘ N:=by
  set φ:=rat m / rat N with hφ
  obtain ⟨q,hq⟩:φ.denom∣N:=(φ.denom_dvd hN.ne_zero).2 ⟨m,hφ⟩
  have hq0:q≠0:=fun e => hN.ne_zero (by rw [hq,e,mul_zero])
  have hm:m=φ.num * q:=by
    have:=(RatFunc.num_mul_eq_mul_denom_iff hN.ne_zero).2 hφ
    rw [hq,mul_comm φ.denom,← mul_assoc] at this
    exact (mul_right_cancel₀ φ.denom_ne_zero this).symm
  refine (div_modByMonic_unique _ (φ.num %ₘ φ.denom * q) hN ⟨?_,?_⟩).1.symm
  · conv_rhs => rw [hm,← modByMonic_add_div φ.num φ.denom]
    conv_lhs => rw [hq]
    ring
  · conv_rhs => rw [hq]
    rw [degree_mul,degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.2 hq0) (degree_modByMonic_lt _ φ.monic_denom)
theorem projection_at_infinity (B₀:Type) [Field B₀] (H:ℕ) : ∃ π:Projection B₀ H,
    ∀ φ,(π.pr φ:B₀[X])=(φ.num /ₘ φ.denom) %ₘ X ^ H:=by
  have hd : ∀ p:B₀[X],p %ₘ X ^ H∈degreeLT B₀ H:=fun p => mem_degreeLT.2 (by
    simpa using degree_modByMonic_lt p (monic_X_pow H))
  refine ⟨⟨⟨⟨fun φ => ⟨_,hd (φ.num /ₘ φ.denom)⟩,fun φ φ' => Subtype.ext ?_⟩,
    fun c φ => Subtype.ext ?_⟩,fun f => Subtype.ext ?_⟩,fun _ => rfl⟩
  · obtain ⟨N,m,hN,hm⟩:=common_denom ![φ,φ']
    have e:φ=rat (m 0) / rat N:=hm 0
    have e':φ'=rat (m 1) / rat N:=hm 1
    rw [e,e',← add_div,rat,rat,← map_add]
    simp only [Submodule.coe_add,polyPart_div _ hN,add_divByMonic,add_modByMonic]
  · have e:c • φ=rat (C c * φ.num) / rat φ.denom:=by
      rw [rat_C_mul,smul_div_assoc,φ.num_div_denom]
    rw [e]
    simp only [polyPart_div _ φ.monic_denom,C_mul',smul_divByMonic,smul_modByMonic,
      RingHom.id_apply,Submodule.coe_smul]
  · have:=mem_degreeLT.1 f.2
    simpa [modByMonic_eq_self_iff (monic_X_pow H)]
lemma Split.asmRat_cmpRat [FiniteDimensional B₀ B] (σ:Split B₀ B I μ) (φ:RatFunc B) :
    σ.asmRat (σ.cmpRat φ)=φ:=Function.rightInverse_invFun σ.asmRat_surj φ
section
variable [FiniteDimensional B₀ B] (σ:Split B₀ B I μ) {H r d Θ:ℕ} (hH:0 < H)
  {π:Proto O} {y:O→R × I→F} {Adm:O→Set F[X]} {Z:Finset F} {Φ:O→F→B[X]→F}
  {Mu:O→F→R→B[X]} (hR : ∀ o,∀ ζ∈Z,Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
  (hΘ:μ * H + d + r - 1≤Θ)
include hH hR hΘ
theorem second_core {Wit:Type} {ω:(R→RatFunc B)→Option Wit} {Rel:Wit→Prop}
    (hav : ∀ φ,(¬ ∃ w∈ω φ,Rel w)→π.RBR fun o => ∀ h:degreeLT F H,h.1∈Adm o →
      rat h.1≠foldRat (y o) fun j => σ.cmpRat (φ j.1) j.2) :
    SoundForFractions (μ * H) r Θ ω Rel
      (second π Adm H ((H + Module.finrank B₀ B * r - 1:ℕ) / (Finset.card Z)) Z (μ * H + d) Φ Mu):=by
  rintro φ ⟨D,P,hD,hr,hP⟩ hw
  refine (Proto.rbr_bind _ _).2 ((hav φ hw).mono fun o ho h => ?_)
  by_cases hh:h.1∈Adm o
  swap
  · exact Proto.rbr_coin_of_forall fun ζ g₂ => Or.inl fun a => hh a.1
  obtain ⟨bad,b1,b2⟩:=second_sound σ hD hr (fun i => (hP i).1)
    (φ:=fun j => σ.cmpRat (φ j.1) j.2) (fun i => (hP i).2.symm.trans (σ.asmRat_cmpRat _).symm)
    (y o) (mem_degreeLT.1 h.2) (ho h hh)
  refine ⟨fun ζ => ζ.1∈bad,?_,fun ζ hζ g₂ => ?_⟩
  · rw [Pr_mem,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast]
    gcongr
    exact (card_le_card inter_subset_right).trans b1
  · refine or_iff_not_imp_left.2 fun hok => ⟨_,rfl,(wt_linEq (Nat.mul_pos σ.pos hH)
      (mem_degreeLT.1 g₂.2) (hR o ζ ζ.2).deg).trans hΘ,?_⟩
    rw [atFracs_linEq,sub_ne_zero]
    simp only [subst_X_self,fun i => (hP i).2]
    exact b2 ζ hζ _ _ _ (hR o ζ ζ.2) _ (not_not.1 hok).2
theorem second_fractions {Rel:Table B₀ (R × I) H→Prop} (h1:S1 Rel π y Adm) (h2:S2 B₀ π y) :
    SoundForFractions (μ * H) r Θ (σ.table H) Rel
      (second π Adm H ((H + Module.finrank B₀ B * r - 1:ℕ) / (Finset.card Z)) Z (μ * H + d) Φ Mu) :=
  second_core σ hH hR hΘ fun φ hw => avoid_fold h1 h2 fun f hf hrel =>
    hw ⟨f,σ.table_eq.2 fun i => by
      rw [← σ.asmRat_cmpRat (φ i),← σ.asmRat_rat]; congr 1; funext u; exact hf (i,u),hrel⟩
theorem second_projected (pr:Projection B₀ H) {Rel:Table B₀ (R × I) H→Prop}
    (h1:S1 Rel π y Adm) :
    SoundForFractions (μ * H) r Θ (fun φ => some fun j => pr.pr (σ.cmpRat (φ j.1) j.2)) Rel
      (second π Adm H ((H + Module.finrank B₀ B * r - 1:ℕ) / (Finset.card Z)) Z (μ * H + d) Φ Mu) :=
  second_core σ hH hR hΘ fun _ hw => avoid_proj pr h1 fun hrel => hw ⟨_,rfl,hrel⟩
end
section
variable {k r Θ:ℕ} (hk:0 < k) (hΘ:k + r - 1≤Θ) {π:Proto O} {y:O→R→F}
  {Adm:O→Set F[X]}
include hk hΘ
theorem direct_core {Wit:Type} {ω:(R→RatFunc B₀)→Option Wit} {Rel:Wit→Prop}
    (hav : ∀ φ,(¬ ∃ w∈ω φ,Rel w)→π.RBR fun o => ∀ h:degreeLT F k,h.1∈Adm o →
      rat h.1≠foldRat (y o) φ):SoundForFractions k r Θ ω Rel (direct π y Adm k):=by
  intro φ _ hw
  refine (Proto.rbr_bind _ _).2 ((hav φ hw).mono fun o ho h => ?_)
  refine or_iff_not_imp_left.2 fun hok => ⟨_,rfl,(wt_linEq (d:=0) hk
    (mem_degreeLT.1 h.2) (by simp)).trans hΘ,?_⟩
  rw [atFracs_linEq,sub_ne_zero]
  exact ho h (not_not.1 hok)
theorem direct_fractions {Rel:Table B₀ R k→Prop} (h1:S1 Rel π y Adm) (h2:S2 B₀ π y) :
    SoundForFractions k r Θ (polys k) Rel (direct π y Adm k) :=
  direct_core hk hΘ fun _ hw => avoid_fold h1 h2 fun f hf hrel => hw ⟨f,polys_eq.2 hf,hrel⟩
theorem direct_projected (pr:Projection B₀ k) {Rel:Table B₀ R k→Prop} (h1:S1 Rel π y Adm) :
    SoundForFractions k r Θ (fun φ => some fun i => pr.pr (φ i)) Rel (direct π y Adm k) :=
  direct_core hk hΘ fun _ hw => avoid_proj pr h1 fun hrel => hw ⟨_,rfl,hrel⟩
end
variable {Dom:Finset B}
theorem second_inner_complete (σ:Split B₀ B I μ) {H d:ℕ} {π:Proto O} {y:O→R × I→F}
    {Adm:O→Set F[X]} {εζ:ℝ≥0} {Z:Finset F} {Φ:O→F→B[X]→F} {Mu:O→F→R→B[X]}
    (hR : ∀ o,∀ ζ∈Z,Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ)) (f:Table B₀ (R × I) H)
    (hπ:π.Complete fun o => fold (y o) (fun j => (f j:B₀[X]))∈Adm o) :
    (second π Adm H εζ Z (μ * H + d) Φ Mu).Complete fun o => o.ok ∧ ∀ E∈o.eqs,∀ x:Dom,
      atPoint E x (fun i => ev (σ.asm fun u => f (i,u)) x)=0:=by
  have hf:=fun j => mem_degreeLT.1 (f j).2
  refine (Proto.complete_bind _ _).2 (hπ.mono fun o ho => ⟨⟨_,mem_degreeLT.2 (fold_deg (y o) hf)⟩,
    fun ζ => ⟨⟨∑ i,Mu o ζ i * σ.asm fun u => f (i,u),mem_degreeLT.2 (deg_sum_lt _ fun i _ =>
      deg_mul_lt ((hR o ζ ζ.2).deg i) (σ.asm_deg fun u => hf _) le_rfl)⟩,
      ⟨ho,(hR o ζ ζ.2).apply_asm fun j => f j⟩,?_⟩⟩)
  rintro E rfl x
  simp [atPoint_linEq,ev_sum]
end PolyMultLevels
end
section
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B₀ B K F L I W M R Ch Q O St Wit:Type} [Field B₀] [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B L] [Fintype I] [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q]
  {Dom:Finset B} {s t μ:ℕ} {Off:Set (Fin s→M→Dom→K)} {ε₁ εq:ℝ≥0}
  {z:Ch→Fin s→W→K[X]} {N k r As Θ:ℕ} {pts:Q→Set Dom}
lemma SoundForFractions.mono {Θ':ℕ} {ω:(R→RatFunc B)→Option Wit} {Rel:Wit→Prop}
    {π:Proto (Final R L)} (h:SoundForFractions k r Θ ω Rel π) (hΘ:Θ≤Θ') :
    SoundForFractions k r Θ' ω Rel π:=fun φ h1 h2 => (h φ h1 h2).mono fun _ ho =>
  ho.imp_right fun ⟨E,a,b,c⟩ => ⟨E,a,b.trans hΘ,c⟩
lemma lastRound_strata' {str:Fin t→Finset Dom}
    (hd:Pairwise fun q q' => Disjoint (str q) (str q')) (Θ:ℕ) :
    LastRound (stratified str) Θ ((((Θ:ℝ≥0) / t) ^ t / ∏ q,(#(str q):ℝ≥0):ℝ≥0):ℝ):=by
  simpa using lastRound_strata str hd Θ
lemma lastRound_distinct' (t Θ:ℕ) :
    LastRound (fun x:powersetCard t (univ:Finset Dom) => (x.1:Set Dom)) Θ
      (((Θ.choose t:ℝ≥0) / ((Finset.card Dom)).choose t:ℝ≥0):ℝ):=by
  simpa using lastRound_distinct t Θ
theorem compile_knowledge' {π:Ch→St→Proto (Final (W × M) L)}
    {ω:(W × M→RatFunc B)→Option Wit} {Rel:St→Wit→Prop} (A:Solver k r Dom W M)
    (h1:FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st,SoundForFractions k r Θ ω (Rel st) (π χ st))
    (hq:LastRound pts (max (As - 1) Θ) εq) :
    (compile Off ε₁ z N π εq pts fun U S => ω (A.fracs U S)).Knowledge Rel :=
  compile_knowledge A h1 (fun χ st => (hπ χ st).mono (le_max_right _ _)) (le_max_left _ _) hq
theorem commit_columns' {π:Ch→St→Proto (Final (W × M) L)} {εq:ℝ}
    {ω:(W × M→RatFunc B)→Option Wit} {Rel:St→Wit→Prop}
    (h1:FirstRound Off z N As (fun U S => CommonDenom k r U S∧UniqueFrac k r U S) ε₁)
    (hπ : ∀ χ st,SoundForFractions k r Θ ω (Rel st) (π χ st))
    (hq:LastRound pts (max (As - 1) Θ) εq) :
    (commit Off ε₁ z N π).RBR fun p => p.Columns k r ω Rel εq pts :=
  commit_columns h1 (fun χ st => (hπ χ st).mono (le_max_right _ _)) (le_max_left _ _) hq
section
variable [Algebra B₀ B] [Algebra B₀ F] [FiniteDimensional B₀ B] (σ:Split B₀ B I μ) {H d:ℕ}
  {π:St→Proto O} {y:O→(W × M) × I→F} {Adm:O→Set F[X]} {Z:Finset F}
  {Rel:St→Table B₀ ((W × M) × I) H→Prop}
theorem second_compiled (A:Solver (μ * H) r Dom W M) (hH:0 < H)
    (h1:FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
    (s1 : ∀ st,S1 (Rel st) (π st) y Adm) (s2 : ∀ st,S2 B₀ (π st) y)
    {Φ:O→F→B[X]→F} {Mu:O→F→W × M→B[X]}
    (hR : ∀ o,∀ ζ∈Z,Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
    (hq:LastRound pts (max As (μ * H + d + r) - 1) εq) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H
      ((H + finrank B₀ B * r - 1:ℕ) / (Finset.card Z)) Z (μ * H + d) Φ Mu) εq pts
      fun U S => σ.table H (A.fracs U S)).Knowledge Rel :=
  compile_knowledge A h1 (fun _ st => second_fractions σ hH hR (by omega) (s1 st) (s2 st))
    (by omega) hq
theorem dual_knowledge [FiniteDimensional B₀ F] {τ:B →ₗ[B₀] B₀} {bs:I→B[X]}
    (hb:σ.IsDual τ bs) (hZ : ∀ ζ∈Z,IsGenerator B₀ ζ) (A:Solver (μ * H) r Dom W M) (hH:0 < H)
    (h1:FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
    (s1 : ∀ st,S1 (Rel st) (π st) y Adm) (s2 : ∀ st,S2 B₀ (π st) y)
    (hq:LastRound pts (max As (μ * H + finrank B₀ F * μ - 1 + r) - 1) εq) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H
      ((H + finrank B₀ B * r - 1:ℕ) / (Finset.card Z)) Z (μ * H + finrank B₀ F * μ - 1)
      (fun _ ζ p => aeval ζ (σ.lam τ p)) fun o => σ.multiplier bs (y o)) εq pts
      fun U S => σ.table H (A.fracs U S)).Knowledge Rel:=by
  rw [padded_degree_eq σ] at hq ⊢
  exact second_compiled σ A hH h1 s1 s2 (fun o ζ h => realises_dual σ (hZ ζ h) hb (y o)) hq
theorem second_all_complete {e:ℕ} {εζ:ℝ≥0} {Φ:O→F→B[X]→F} {Mu:O→F→W × M→B[X]}
    {ext:(W→M→Dom→B)→Finset Dom→Option Wit}
    (hR : ∀ o,∀ ζ∈Z,Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
    (hz : ∀ χ a i,(z χ a i).natDegree≤e) (hN:μ * H + e≤N)
    (f₀:Fin s→M→K[X]) (h₀ : ∀ a c,(f₀ a c).degree < N) (hOff:(fun a c => ev (f₀ a c))∈Off)
    (st:St) (f:Table B₀ ((W × M) × I) H)
    (hπ:(π st).Complete fun o => fold (y o) (fun j => (f j:B₀[X]))∈Adm o) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H εζ Z (μ * H + d) Φ Mu) εq pts
      ext).Complete fun o => o.st=st∧o.accept :=
  compile_complete hz hN f₀ h₀ hOff (fun i => σ.asm fun u => f (i,u))
    (fun _ => σ.asm_deg fun _ => mem_degreeLT.1 (f _).2) st fun _ =>
      second_inner_complete σ hR f hπ
end
end PolyMultLevels
end
section
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
lemma Pr_union {α τ:Type} [Fintype α] (Ts:Finset τ) (Ev:τ→α→Prop) {ε:ℝ}
    (h : ∀ t∈Ts,Pr (Ev t)≤ε):Pr (fun a => ∃ t∈Ts,Ev t a)≤(Finset.card Ts) * ε:=by
  have:=Pr_count Ts Ev (Bad:=fun a => ∃ t∈Ts,Ev t a) one_pos
    fun a ⟨t,h1,h2⟩ => card_pos.2 ⟨t,mem_filter.2 ⟨h1,h2⟩⟩
  rw [Nat.cast_one,div_one] at this
  exact this.trans ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
lemma Pr_fst {α β:Type} [Fintype α] [Fintype β] (E:α→Prop) :
    Pr (fun p:α × β => E p.1)≤Pr E:=by
  simpa using Pr_prod_le (E:=fun p:α × β => E p.1) (Bad:=E) zero_le_one le_rfl
    (fun _ _ => Pr_le_one _) fun _ h => (Pr_false fun _ => h).le
lemma johnson {ι α:Type} [DecidableEq α] (G:Finset α) (Ls:Finset ι) (S:ι→Finset α)
    {a j:ℕ} (h0:Ls.Nonempty) (hG : ∀ i,S i ⊆ G) (ha : ∀ i∈Ls,#(S i)=a)
    (hj : ∀ i∈Ls,∀ i'∈Ls,i≠i' → #(S i∩S i')≤j) :
    ((Finset.card Ls):ℤ) * (a ^ 2 - (Finset.card G) * j)≤(Finset.card G) * (a - j):=by
  let d:α→ℤ:=fun x => ∑ i∈Ls,if x∈S i then 1 else 0
  have h1 : ∑ x∈G,d x=(Finset.card Ls) * a:=by
    rw [sum_comm,sum_congr rfl (g:=fun _ => (a:ℤ)) fun i hi => by
      simp [inter_eq_right.2 (hG i),ha i hi]]; simp
  have h2 : ∑ x∈G,d x ^ 2≤(Finset.card Ls) * (a + ((Finset.card Ls) - 1) * j):=by
    simp only [d,sq,sum_mul_sum]
    rw [sum_comm,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    have e : ∀ i',∑ x∈G,((if x∈S i then 1 else 0) * if x∈S i' then 1 else 0:ℤ) =
        #(S i∩S i'):=fun i' => by
      simp only [ite_zero_mul_ite_zero,mul_one,← mem_inter]
      simp [- mem_inter,inter_eq_right.2 (inter_subset_left.trans (hG i))]
    rw [sum_comm]
    simp only [e]
    rw [← add_sum_erase _ _ hi,inter_self,ha i hi]
    gcongr
    refine (sum_le_card_nsmul _ _ (j:ℤ) fun i' h => ?_).trans_eq ?_
    · exact_mod_cast hj i hi i' (mem_of_mem_erase h) (ne_of_mem_erase h).symm
    · rw [nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.2 h0),Nat.cast_one]
  have h3:=sq_sum_le_card_mul_sum_sq (s:=G) (f:=d)
  rw [h1] at h3
  have hL:(0:ℤ) < (Finset.card Ls):=by exact_mod_cast card_pos.2 h0
  have h4:=h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine le_of_mul_le_mul_left ?_ hL
  nlinarith
variable {B K L W M R Ch Q St Wit:Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom:Finset B} {s:ℕ}
  {Off:Set (Fin s→M→Dom→K)} {ε₁ εq:ℝ≥0} {z:Ch→Fin s→W→K[X]}
  {N k r As Θ:ℕ} {pts:Q→Set Dom}
lemma list_sets {U:R→Dom→B} {ℓ:ℕ} (h : ¬ (fracList k r As U).encard≤ℓ) :
    ∃ (Ls:Finset (R→RatFunc B)) (S:(R→RatFunc B)→Finset Dom),(Finset.card Ls)=ℓ + 1 ∧
      (∀ φ∈Ls,#(S φ)=As) ∧ ∀ φ∈Ls,∀ φ'∈Ls,φ≠φ' → #(S φ∩S φ') < k + 2 * r:=by
  obtain ⟨T,hT,hc⟩:=Set.exists_subset_encard_eq (k:=(ℓ + 1:ℕ))
    (Order.add_one_le_of_lt (not_le.1 h))
  have hf:=Set.finite_of_encard_eq_coe hc
  rw [hf.encard_eq_coe_toFinset_card,Nat.cast_inj] at hc
  have : ∀ φ∈T,∃ S:Finset Dom,(Finset.card S)=As ∧ ∃ D P,Frac k r S U D P ∧
      φ=fun i => rat (P i) / rat D:=fun φ hφ => by
    obtain ⟨S,D,P,h1,h2,h3⟩:=hT hφ
    obtain ⟨S',h4,h5⟩:=exists_subset_card_eq h1
    exact ⟨S',h5,D,P,h2.subset h4,h3⟩
  choose! S hS using this
  refine ⟨hf.toFinset,S,hc,
    fun φ hφ => (hS φ (hf.mem_toFinset.1 hφ)).1,fun φ hφ φ' hφ' hne => not_le.1 fun hle => hne ?_⟩
  obtain ⟨-,D,P,h1,h2⟩:=hS φ (hf.mem_toFinset.1 hφ)
  obtain ⟨-,D',P',h1',h2'⟩:=hS φ' (hf.mem_toFinset.1 hφ')
  exact h2.trans ((funext ((h1.subset inter_subset_left).fracs_eq
    (h1'.subset inter_subset_right) hle)).trans h2'.symm)
theorem list_through (U:R→Dom→B) {ℓ ℓ' j:ℕ} (hj:j≤k + 2 * r - 1)
    (h:((Finset.card Dom) - j:ℤ) * (As - (k + 2 * r - 1:ℕ)) <
      (ℓ' + 1) * ((As - j) ^ 2 - ((Finset.card Dom) - j) * ((k + 2 * r - 1:ℕ) - j)))
    (h':((Finset.card Dom)).choose j * ℓ' < (ℓ + 1) * As.choose j):(fracList k r As U).encard≤ℓ:=by
  by_contra hc
  obtain ⟨Ls,S,h1,h2,h3⟩:=list_sets hc
  have:=card_mul_le_card_mul (s:=Ls) (t:=powersetCard j (univ:Finset Dom))
    (fun φ J => J ⊆ S φ) (m:=As.choose j) (n:=ℓ') (fun φ hφ => by
      rw [← h2 φ hφ,← card_powersetCard]
      exact card_le_card fun J hJ => (mem_bipartiteAbove _).2
        ⟨powersetCard_mono (subset_univ _) hJ,(mem_powersetCard.1 hJ).1⟩) fun J hJ => by
    by_contra hl
    obtain ⟨Ls',a,b⟩:=exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 hl))
    have hJ:=(mem_powersetCard.1 hJ).2
    have m:=fun φ hφ => (mem_bipartiteBelow _).1 (a (show φ∈Ls' from hφ))
    obtain ⟨φ₀,h0⟩:Ls'.Nonempty:=card_pos.1 (by omega)
    have hA:j≤As:=hJ ▸ h2 _ (m _ h0).1 ▸ card_le_card (m _ h0).2
    have hn:j≤(Finset.card Dom):=hJ ▸ (card_le_univ J).trans_eq (Fintype.card_coe _)
    have:=johnson (univ \ J) Ls' (fun φ => S φ \ J) (a:=As - j) (j:=k + 2 * r - 1 - j) ⟨_,h0⟩
      (fun _ => sdiff_subset_sdiff (subset_univ _) Subset.rfl)
      (fun φ hφ => by rw [card_sdiff_of_subset (m φ hφ).2,h2 φ (m φ hφ).1,hJ])
      fun φ hφ φ' hφ' hne => by
        have:=h3 φ (m φ hφ).1 φ' (m φ' hφ').1 hne
        rw [show S φ \ J∩(S φ' \ J)=(S φ∩S φ') \ J by ext; simp; tauto,
          card_sdiff_of_subset (subset_inter (m φ hφ).2 (m φ' hφ').2)]
        omega
    rw [b,card_univ_sdiff,Fintype.card_coe,hJ,Nat.cast_sub hA,Nat.cast_sub hn,Nat.cast_sub hj,
      sub_sub_sub_cancel_right] at this
    exact absurd h (not_lt.2 (by exact_mod_cast this))
  rw [h1,card_powersetCard,card_univ,Fintype.card_coe] at this
  omega
theorem list_johnson (U:R→Dom→B) {ℓ:ℕ}
    (h:((Finset.card Dom):ℤ) * (As - (k + 2 * r - 1:ℕ)) < (ℓ + 1) * (As ^ 2 - (Finset.card Dom) * (k + 2 * r - 1:ℕ))) :
    (fracList k r As U).encard≤ℓ :=
  list_through U (ℓ':=ℓ) (Nat.zero_le _) (by simpa using h) (by simp)
theorem list_packing (U:R→Dom→B) {ℓ:ℕ}
    (h:((Finset.card Dom)).choose (k + 2 * r) < (ℓ + 1) * As.choose (k + 2 * r)) :
    (fracList k r As U).encard≤ℓ:=by
  by_contra hc
  obtain ⟨Ls,S,h1,h2,h3⟩:=list_sets hc
  have:=card_le_card (s:=Ls.biUnion fun φ => powersetCard (k + 2 * r) (S φ))
    (t:=powersetCard (k + 2 * r) univ) (biUnion_subset.2 fun _ _ => powersetCard_mono (subset_univ _))
  rw [card_biUnion,sum_congr rfl (g:=fun _ => As.choose (k + 2 * r)) fun φ hφ => by
    rw [card_powersetCard,h2 φ hφ],sum_const,h1,card_powersetCard,card_univ,
    Fintype.card_coe,smul_eq_mul] at this
  · omega
  · refine fun φ hφ φ' hφ' hne => disjoint_left.2 fun T a b => ?_
    have:=card_le_card (subset_inter (mem_powersetCard.1 a).1 (mem_powersetCard.1 b).1)
    have:=h3 φ hφ φ' hφ' hne
    have:=(mem_powersetCard.1 a).2
    omega
theorem list_knowledge {Co:Type} [Fintype Co] {ε₂:ℝ≥0} {next:Co→Proto (Final (W × M) L)}
    {ω:(W × M→RatFunc B)→Option Wit} {Rel:Wit→Prop} {ℓ:ℕ} (A:Solver k r Dom W M)
    (h1:FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ:SoundForFractions k r Θ ω Rel (.coin ε₂ Co next))
    (hℓ : ∀ U:W × M→Dom→B,(fracList k r As U).encard≤ℓ)
    (hΘ:As - 1≤Θ) (hq:LastRound pts Θ εq) :
    (compile Off (ε₁ + ℓ * ε₂) (fun c:Ch × Co => z c.1) N (fun c (_:Unit) => next c.2) εq pts
      fun U S => ω (A.fracs U S)).Knowledge fun _ => Rel:=by
  intro U
  have hl:=hℓ fun i => U.2 i.1 i.2
  have hf:=Set.finite_of_encard_le_coe hl
  have hc:(Finset.card hf.toFinset)≤ℓ:=by
    rw [hf.encard_eq_coe_toFinset_card] at hl; exact_mod_cast hl
  have : ∀ φ∈hf.toFinset,∃ bad:Co→Prop,Pr bad≤ε₂ ∧ ∀ c,¬ bad c →
      (¬ ∃ w∈ω φ,Rel w)→(next c).RBR fun o =>
        ¬ o.ok ∨ ∃ E∈o.eqs,wt k r E≤Θ∧atFracs E φ≠0:=fun φ hφ => by
    by_cases hw : ∃ w∈ω φ,Rel w
    · exact ⟨fun _ => False,(Pr_false fun _ => id).trans_le ε₂.2,fun _ _ h => (h hw).elim⟩
    · obtain ⟨bad,b1,b2⟩:=hπ φ (fracList_isFr (hf.mem_toFinset.1 hφ)) hw
      exact ⟨bad,b1,fun c hc _ => b2 c hc⟩
  choose! bad b1 b2 using this
  refine ⟨fun c => ¬ ForAllResponses N As U.1.1 U.2 (z c.1) (CommonDenom k r U.2) ∨
    ∃ φ∈hf.toFinset,bad φ c.2,(Pr_or_le _ _).trans ?_,fun c hc => ?_⟩
  · push_cast
    refine add_le_add ((Pr_fst fun χ => ¬ ForAllResponses N As U.1.1 U.2 (z χ)
      (CommonDenom k r U.2)).trans (h1 _ U.1.2 U.2)) (Pr_prod_le' (by positivity) fun _ => ?_)
    exact (Pr_union _ bad b1).trans (by gcongr)
  · rw [not_or,not_not] at hc
    exact respond_fracs A hΘ hq hc.1 fun _ φ hφ =>
      b2 φ (hf.mem_toFinset.2 hφ) _ fun h => hc.2 ⟨φ,hf.mem_toFinset.2 hφ,h⟩
lemma few_subspaces {E V ι:Type} [Field E] [AddCommGroup V] [Module E V] (p:ι→Submodule E V)
    (J:Finset ι) : ∀ (n:ℕ) (N:Submodule E V) [FiniteDimensional E N],finrank E N≤n →
      N ⊓ J.inf p = ⊥ → ∃ J' ⊆ J,(Finset.card J')≤n∧N ⊓ J'.inf p = ⊥ := by
  intro n
  induction n with
  | zero => exact fun N _ h _ => ⟨∅,empty_subset _,le_rfl,by
      rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h),bot_inf_eq]⟩
  | succ n ih =>
    intro N _ h hb
    by_cases hc : ∀ c∈J,N≤p c
    · exact ⟨∅,empty_subset _,by simp,by
        rw [← inf_eq_left.2 (Finset.le_inf hc),hb,bot_inf_eq]⟩
    push Not at hc
    obtain ⟨c,hc,hN⟩:=hc
    have:=Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 hN)
    obtain ⟨J',h1,h2,h3⟩:=ih (N ⊓ p c) (by omega)
      (le_bot_iff.1 (hb ▸ inf_le_inf_right _ inf_le_left))
    exact ⟨insert c J',insert_subset hc h1,(card_insert_le _ _).trans (by omega),by
      rwa [inf_insert,← inf_assoc]⟩
lemma few_provers {U:W→M→Dom→B} {S:Finset Dom} {J:Finset M}
    (h : ¬ CommonDenom k r (fun i (c:J) => U i c) S) :
    ∃ J' ⊆ J,(Finset.card J')∈Icc 1 (r + 1) ∧ ¬ CommonDenom k r (fun i (c:J') => U i c) S:=by
  let p:M→Submodule B B[X]:=fun c =>
    { carrier:={D | ∀ i,∃ P:B[X],P.degree < (k + r:ℕ) ∧ ∀ x∈S,ev D x * U i c x=ev P x}
      zero_mem':=fun _ => ⟨0,by simp,by simp⟩
      add_mem':=fun ha hb i => by
        obtain ⟨P,h1,h2⟩:=ha i
        obtain ⟨P',h1',h2'⟩:=hb i
        exact ⟨P + P',deg_add_lt h1 h1',fun x hx => by simp [add_mul,h2 x hx,h2' x hx]⟩
      smul_mem':=fun a _ ha i => by
        obtain ⟨P,h1,h2⟩:=ha i
        exact ⟨a • P,(degree_smul_le _ _).trans_lt h1,fun x hx => by simp [mul_assoc,h2 x hx]⟩ }
  have:=Module.Finite.of_basis (degreeLT.basis B (r + 1))
  obtain ⟨J',h1,h2,h3⟩:=few_subspaces p J (r + 1) (degreeLT B (r + 1))
    (by rw [finrank_eq_card_basis (degreeLT.basis B (r + 1)),Fintype.card_fin])
    ((Submodule.eq_bot_iff _).2 fun D ⟨a,b⟩ => by_contra fun hD => h ⟨D,fun i => by
      choose P hP using fun c:J => (Submodule.mem_finsetInf.1 b) c c.2 i
      exact ⟨P,hD,Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hD).2 (mem_degreeLT.1 a)),
        fun c => (hP c).1,fun c => (hP c).2⟩⟩)
  obtain ⟨i₀⟩:Nonempty W:=by
    by_contra hW
    exact h ⟨1,fun i => (hW ⟨i⟩).elim⟩
  have h4 : ¬ CommonDenom k r (fun i (c:J') => U i c) S:=fun ⟨D,hD⟩ => by
    choose P hP using hD
    exact (hP i₀).ne ((Submodule.eq_bot_iff _).1 h3 D ⟨mem_degreeLT.2 ((deg_lt_iff _ _).2
      (Or.inr (Nat.lt_succ_iff.2 (hP i₀).degD))),Submodule.mem_finsetInf.2 fun c hc i =>
        ⟨P i ⟨c,hc⟩,(hP i).degP _,(hP i).eq ⟨c,hc⟩⟩⟩)
  refine ⟨J',h1,mem_Icc.2 ⟨card_pos.2 (nonempty_iff_ne_empty.2 ?_),h2⟩,h4⟩
  rintro rfl
  exact h4 ⟨1,fun i => ⟨0,one_ne_zero,by simp,fun c => isEmptyElim c,fun c => isEmptyElim c⟩⟩
theorem first_round_subsets {ε:ℝ}
    (h1 : ∀ J:Finset M,FirstRound (M:=J) (Dom:=Dom) Set.univ z N As (CommonDenom k r) ε)
    (U₀:Fin s→M→Dom→K) (U:W→M→Dom→B) :
    Pr (fun χ => ∃ J:Finset M,¬ ForAllResponses N As (fun a (c:J) => U₀ a c)
      (fun i (c:J) => U i c) (z χ) (CommonDenom k r fun i (c:J) => U i c)) ≤
      (∑ j∈Icc 1 (r + 1),(Fintype.card M).choose j:ℕ) * ε:=by
  have hε:0≤ε:=(Pr_nonneg _).trans (h1 ∅ 0 trivial 0)
  refine (Pr_mono fun χ hJ => ?_).trans
    ((Pr_union ((Icc 1 (r + 1)).biUnion fun j => powersetCard j univ) _ fun J _ =>
      h1 J (fun a c => U₀ a c) trivial fun i c => U i c).trans ?_)
  · by_contra hc
    obtain ⟨J,hJ⟩:=hJ
    refine hJ fun g hg S hS hA => by_contra fun hn => ?_
    obtain ⟨J',a,b,c⟩:=few_provers hn
    refine hc ⟨J',mem_biUnion.2 ⟨_,b,mem_powersetCard.2 ⟨subset_univ _,rfl⟩⟩,fun h => c
      (h (fun t u => g t ⟨u,a u.2⟩) (fun _ _ => hg _ _) S (fun x hx => ?_) hA)⟩
    have:=hS hx
    simp only [agree,mem_filter,mem_univ,true_and] at this ⊢
    exact fun t u => this t ⟨u,a u.2⟩
  · gcongr
    exact card_biUnion_le.trans (by simp)
theorem subset_knowledge {ε:ℝ≥0} {π : ∀ J:Finset M,St→Proto (Final (W × J) L)}
    {ω : ∀ J:Finset M,(W × J→RatFunc B)→Option Wit} {Rel:St→Wit→Prop}
    (A : ∀ J:Finset M,Solver k r Dom W J)
    (h1 : ∀ J:Finset M,FirstRound (M:=J) (Dom:=Dom) Set.univ z N As (CommonDenom k r) ε)
    (hπ : ∀ J st,SoundForFractions k r Θ (ω J) (Rel st) (π J st)) (hΘ:As - 1≤Θ)
    (hq:LastRound pts Θ εq) :
    (compileSubset ((∑ j∈Icc 1 (r + 1),(Fintype.card M).choose j:ℕ) * ε) z N π εq pts
      fun J U S => ω J ((A J).fracs U S)).Knowledge Rel :=
  fun U => ⟨_,(first_round_subsets h1 U.1 U.2).trans_eq (by simp),fun χ hχ J =>
    respond_fracs (A J) hΘ hq (not_not.1 fun h => hχ ⟨J,h⟩)
      fun st φ hφ => hπ J st φ (fracList_isFr hφ)⟩
end PolyMultLevels
end
section
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {B E M:Type} [Field B] [Field E] [Algebra B E] {Dom:Finset B} {k r:ℕ} {S:Finset Dom}
lemma zeros_le {D:E[X]} (hD:D≠0) (S:Finset Dom) : #{x∈S | ev D x=0}≤D.natDegree:=by
  by_contra h
  exact hD (eq_zero_of_ev ((deg_lt_iff _ _).2 (Or.inr (not_le.1 h))) fun x hx => (mem_filter.1 hx).2)
lemma eq_zero_off {P:E[X]} {n:ℕ} (hP:P.degree < n) {T:Finset Dom} (hT:(Finset.card T) + n≤(Finset.card S))
    (h : ∀ x∈S,x∉T→ev P x=0):P=0 :=
  eq_zero_of_ev (S:=S \ T) (deg_lt_mono hP (by have:=le_card_sdiff T S; omega))
    fun x hx => h x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
variable {V:M→Dom→E} {f:M→E[X]}
lemma Frac.errors_le {D:E[X]} (h:Frac k r S V D fun c => D * f c) :
    #{x∈S | ∃ c,ev (f c) x≠V c x}≤r:=by
  refine le_trans (card_le_card fun x hx => ?_) ((zeros_le h.ne S).trans h.degD)
  obtain ⟨h1,c,hc⟩:=mem_filter.1 hx
  refine mem_filter.2 ⟨h1,by_contra fun h0 => hc ?_⟩
  have:=h.eq c x h1
  rw [ev_mul] at this
  exact (mul_left_cancel₀ h0 this).symm
lemma Frac.eq_mul {D:E[X]} {P:M→E[X]} (h:Frac k r S V D P) (hf : ∀ c,(f c).degree < k)
    (he : #{x∈S | ∃ c,ev (f c) x≠V c x} + (k + r)≤(Finset.card S)):P=fun c => D * f c:=by
  funext c
  rw [← sub_eq_zero]
  refine eq_zero_off (deg_sub_lt (h.degP c) (deg_mul_lt h.degD (hf c) le_rfl)) he fun x hx hT => ?_
  have:ev (f c) x=V c x:=by_contra fun e => hT (mem_filter.2 ⟨hx,c,e⟩)
  rw [ev_sub,ev_mul,this,h.eq c x hx,sub_self]
lemma frac_of_errors (hf : ∀ c,(f c).degree < k) (he : #{x∈S | ∃ c,ev (f c) x≠V c x}≤r) :
    ∃ D,Frac k r S V D fun c => D * f c:=by
  set T:={x∈S | ∃ c,ev (f c) x≠V c x}
  have hd:(∏ x∈T,(X - C (algebraMap B E x))).natDegree≤r:=by
    rwa [natDegree_finsetProd_X_sub_C_eq_card]
  refine ⟨∏ x∈T,(X - C (algebraMap B E x)),(monic_prod_X_sub_C _ _).ne_zero,hd,
    fun c => deg_mul_lt hd (hf c) le_rfl,fun c x hx => ?_⟩
  rw [ev_mul]
  by_cases e:ev (f c) x=V c x
  · rw [e]
  · rw [ev_prod,prod_eq_zero (mem_filter.2 ⟨hx,c,e⟩) (by simp [ev_X]),zero_mul,zero_mul]
theorem berlekamp_welch (hS:k + 2 * r≤(Finset.card S)) (hf : ∀ c,(f c).degree < k)
    (he : #{x∈S | ∃ c,ev (f c) x≠V c x}≤r) :
    (∃ D,Denom k r S V D) ∧ ∀ D P,Frac k r S V D P → ∀ c,P c=D * f c :=
  ⟨(frac_of_errors hf he).imp fun _ h => ⟨_,h⟩,fun _ _ h => congrFun (h.eq_mul hf (by omega))⟩
theorem Frac.agree_of_poly {D:E[X]} {P:M→E[X]} (h:Frac k r S V D P)
    (hf : ∀ c,rat (P c) / rat D=rat (f c)) : #{x∈S | ∃ c,ev (f c) x≠V c x}≤r:=by
  have:P=fun c => D * f c:=funext fun c => rat_inj (by
    rw [(div_eq_iff (rat_ne h.ne)).1 (hf c),rat,rat,rat,map_mul,mul_comm])
  exact (this ▸ h).errors_le
lemma exists_coeff_map (θ:E →ₗ[B] B) {h:E[X]} (hk:h.degree < k) :
    ∃ h':B[X],h'.degree < k ∧ ∀ x:Dom,ev h' x=θ (ev h x):=by
  refine ⟨∑ n∈h.support,monomial n (θ (h.coeff n)),deg_sum_lt _ fun n hn =>
    (degree_monomial_le _ _).trans_lt ((le_degree_of_ne_zero (mem_support_iff.1 hn)).trans_lt hk),
    fun x => ?_⟩
  rw [ev_sum,ev,eval_eq_sum,Polynomial.sum,map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [ev,eval_monomial,← map_pow,← map_pow,mul_comm (h.coeff n),← Algebra.smul_def,map_smul,
    smul_eq_mul,mul_comm]
  rfl
end
variable {B F Ω R:Type} [Field B] [Field F] [Field Ω] [Algebra B F] [Algebra F Ω] [Algebra B Ω]
  [IsScalarTower B F Ω] [Fintype R] {Dom:Finset B} {k r As:ℕ} {S:Finset Dom} {U:R→Dom→B}
lemma decode_eq (hS:k + 2 * r≤(Finset.card S)) {f:Table B R k} :
    decode k r U S=some f ↔ ∀ i,#{x∈S | ev (f i:B[X]) x≠U i x}≤r:=by
  unfold decode
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨fun e => e ▸ h.choose_spec,fun e => funext fun i => Subtype.ext ?_⟩
    have h1:=h.choose_spec i
    have h2:=e i
    rw [← sub_eq_zero]
    refine eq_zero_off (S:=S) (deg_sub_lt (mem_degreeLT.1 (h.choose i).2) (mem_degreeLT.1 (f i).2))
      (le_trans (Nat.add_le_add_right ((card_union_le _ _).trans (add_le_add h1 h2)) k) (by omega))
      fun x hx hT => ?_
    simp only [mem_union,mem_filter,hx,true_and,not_or,not_not] at hT
    rw [ev_sub,hT.1,hT.2,sub_self]
  · exact ⟨fun e => (nomatch e),fun e => (h ⟨f,e⟩).elim⟩
theorem close_dichotomy (hA:k + 2 * r≤As)
    (hD : ∀ a:R→Ω,∃ D,Denom k r S (fun (_:Unit) x => ∑ i,a i * algebraMap B Ω (U i x)) D) :
    (∃ f:Table B R k,(∀ i,#{x∈S | ev (f i:B[X]) x≠U i x}≤r) ∧
      ∀ (y:R→F) (h:F[X]),h.degree < k →
        As ≤ #{x∈S | ev h x = ∑ i,y i * algebraMap B F (U i x)} →
        h=fold y fun i => (f i:B[X])) ∨
    ∃ l:R→B,l≠0 ∧ ∀ (y:R→F) (h:F[X]),h.degree < k →
      As ≤ #{x∈S | ev h x = ∑ i,y i * algebraMap B F (U i x)} →
      ∑ i,y i * algebraMap B F (l i)=0:=by
  let Cl:Set (R→B):={b | ∃ h:B[X],h.degree < k ∧
    #{x∈S | ¬ ev h x = ∑ i,b i * U i x} + As≤(Finset.card S)}
  rcases eq_top_or_lt_top (Submodule.span B Cl) with htop | hlt
  · left
    obtain ⟨b,hb,hsp,-⟩:=Submodule.exists_fun_fin_finrank_span_eq B Cl
    choose g hg he using hb
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun B).1
      (show Pi.single i 1∈Submodule.span B (Set.range b) by rw [hsp,htop]; trivial)
    have comb : ∀ (γ:_→Ω) (τ:Finset _),
        #{x∈S | ∑ t∈τ,γ t * algebraMap B Ω (ev (g t) x - ∑ i,b t i * U i x)≠0}≤r:=by
      intro γ τ
      induction τ using Finset.induction_on with
      | empty => simp
      | insert t τ ht ih =>
        obtain ⟨D,P,hF⟩:=hD fun i => ∑ t∈insert t τ,γ t * algebraMap B Ω (b t i)
        have e:{x∈S | ∃ _:Unit,ev (∑ t∈insert t τ,C (γ t) * (g t).map (algebraMap B Ω)) x ≠
            ∑ i,(∑ t∈insert t τ,γ t * algebraMap B Ω (b t i)) * algebraMap B Ω (U i x)} =
            {x∈S | ∑ t∈insert t τ,
              γ t * algebraMap B Ω (ev (g t) x - ∑ i,b t i * U i x)≠0}:=by
          refine filter_congr fun x _ => ?_
          simp only [exists_const,ev_sum,ev_mul,ev_C,ev_map,map_sub,map_sum,map_mul,mul_sub,
            sum_sub_distrib,sub_ne_zero,sum_mul,mul_sum,mul_assoc]
          rw [sum_comm]
        have hP:=hF.eq_mul (f:=fun _ => ∑ t∈insert t τ,C (γ t) * (g t).map (algebraMap B Ω))
          (fun _ => deg_sum_lt _ fun t _ =>
            deg_mul_lt (d:=0) (by simp) (by rw [degree_map]; exact hg t) le_rfl) (by
          have h1:=he t
          have h2:=card_union_le {x∈S | ¬ ev (g t) x = ∑ i,b t i * U i x}
            {x∈S | ∑ t∈τ,γ t * algebraMap B Ω (ev (g t) x - ∑ i,b t i * U i x)≠0}
          refine le_trans (Nat.add_le_add_right (le_trans (card_le_card ?_) h2) _) (by omega)
          intro x hx
          have hx:=mem_filter.1 (e.subset (by convert hx))
          rw [sum_insert ht] at hx
          by_contra hn
          simp only [mem_union,mem_filter,hx.1,true_and,not_or,not_not] at hn
          exact hx.2 (by rw [hn.1,hn.2]; simp))
        rw [← e]
        convert (hP ▸ hF).errors_le
    have hrow : ∀ i x,ev (∑ t,C (c i t) * g t) x - U i x =
        ∑ t,c i t * (ev (g t) x - ∑ j,b t j * U j x):=fun i x => by
      have:U i x = ∑ j,(∑ t,c i t • b t) j * U j x:=by rw [hc]; simp [Pi.single_apply]
      simp only [ev_sum,ev_mul,ev_C,mul_sub,sum_sub_distrib,mul_sum]
      rw [this,sum_comm]
      simp [sum_mul,mul_assoc]
    have hdeg : ∀ i,(∑ t,C (c i t) * g t).degree < k:=fun i =>
      deg_sum_lt _ fun t _ => deg_mul_lt (d:=0) (by simp) (hg t) le_rfl
    refine ⟨fun i => ⟨_,mem_degreeLT.2 (hdeg i)⟩,fun i => ?_,fun y h hh hy => ?_⟩
    · refine le_trans (card_le_card fun x hx => ?_) (comb (fun t => algebraMap B Ω (c i t)) univ)
      refine mem_filter.2 ⟨(mem_filter.1 hx).1,fun e => (mem_filter.1 hx).2 ?_⟩
      simp only [← map_mul,← map_sum,map_eq_zero,← hrow] at e
      exact sub_eq_zero.1 e
    · have h1:=comb (fun t => ∑ i,algebraMap F Ω (y i) * algebraMap B Ω (c i t)) univ
      rw [← sub_eq_zero]
      refine eq_zero_off (deg_sub_lt hh (fold_deg y hdeg))
        (le_trans (Nat.add_le_add_right h1 k) (le_trans (by omega) hy)) fun x hx hT => ?_
      obtain ⟨h2,h3⟩:=mem_filter.1 hx
      simp only [mem_filter,h2,true_and,not_not,sum_mul,mul_assoc] at hT
      rw [sum_comm] at hT
      simp only [← mul_sum,← map_mul,← map_sum,← hrow] at hT
      simp only [IsScalarTower.algebraMap_apply B F Ω,← map_mul,← map_sum,map_eq_zero] at hT
      rw [ev_sub,h3,fold,ev_sum,← neg_eq_zero,← hT,neg_sub,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [ev_mul,ev_C,ev_map,map_sub,mul_sub]
  · right
    obtain ⟨φ,hφ,hker⟩:=Submodule.exists_le_ker_of_lt_top _ hlt
    refine ⟨fun i => φ (Pi.single i 1),fun e => hφ (LinearMap.pi_ext' fun i => ?_),
      fun y h hh hy => (forall_dual_apply_eq_zero_iff B _).1 fun θ => ?_⟩
    · ext; simpa using congrFun e i
    · obtain ⟨h',h1,h2⟩:=exists_coeff_map (Dom:=Dom) θ hh
      have hθ:=dual_sum θ y
      have:(fun i => θ (y i))∈Cl:=⟨h',h1,by
        have:=card_filter_add_card_filter_not (s:=S) fun x => ev h' x = ∑ i,θ (y i) * U i x
        have h3:As ≤ #{x∈S | ev h' x = ∑ i,θ (y i) * U i x} :=
          hy.trans (card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,by
            rw [h2,(mem_filter.1 hx).2,hθ]⟩)
        dsimp only
        omega⟩
      have h0:=LinearMap.mem_ker.1 (hker (Submodule.subset_span this))
      rw [hθ,← h0,pi_eq_sum_univ' (fun i => θ (y i)),map_sum]
      simp
lemma direct_few {W M O St:Type} [Fintype W] [Fintype M] {π:Proto O} {y:O→W × M→F}
    {Adm:O→Set F[X]} {st:St} {U:W→M→Dom→B} {Θ:ℕ}
    (h:π.RBR fun o => ∀ h∈Adm o,h.degree < k →
      #{x∈S | ev h x = ∑ i,y o i * algebraMap B F (U i.1 i.2 x)}≤Θ) :
    (direct π y Adm k).RBR fun o => State.Few ⟨st,U,S,o⟩ Θ:=by
  refine (Proto.rbr_bind _ _).2 (h.mono fun o ho h => State.few_of
    (or_iff_not_imp_left.2 fun hh => ⟨_,rfl,?_⟩))
  simpa only [atPoint_linEq,ev_C] using ho h.1 (not_not.1 hh) (mem_degreeLT.1 h.2)
theorem direct_knowledge_each {K W Ch Q O St:Type} [Field K] [Algebra B K] [Fintype W] [Fintype Ch]
    [Fintype Q] {s N:ℕ} {Off:Set (Fin s→Unit→Dom→K)} {ε₁ εq:ℝ≥0}
    {z:Ch→Fin s→W→K[X]} {pts:Q→Set Dom}
    {π:St→Proto O} {y:O→W × Unit→F} {Adm:O→Set F[X]}
    {Rel:St→Table B (W × Unit) k→Prop} (hA:k + 2 * r≤As)
    (h1:FirstRound Off z N As (EachDenom Ω k r) ε₁)
    (s1 : ∀ st,S1 (Rel st) (π st) y Adm) (s2 : ∀ st,S2 B (π st) y)
    (hq:LastRound pts (As - 1) εq) :
    (compile Off ε₁ z N (fun _ st => direct (π st) y Adm k) εq pts
      fun U S => decode k r (fun i => U i.1 i.2) S).Knowledge Rel:=by
  refine fun U => ⟨_,h1 _ U.1.2 U.2,fun χ hχ => respond_core hq (not_not.1 hχ)
    fun st S hS hc hw => direct_few ?_⟩
  rcases close_dichotomy (F:=F) (Ω:=Ω) (U:=fun i:W × Unit => U.2 i.1 i.2) hA (fun a => by
    simpa [Fintype.sum_prod_type] using hc (by omega) fun i => a (i,())) with ⟨f,hf,h⟩ | ⟨l,hl,h⟩
  · refine (s1 st f fun hr => hw ⟨f,(decode_eq (by omega)).2 hf,hr⟩).mono fun o ho g hg hk => ?_
    by_contra hy
    exact ho (h (y o) g hk (by omega) ▸ hg)
  · refine (s2 st l hl).mono fun o ho g _ hk => ?_
    by_contra hy
    exact ho (h _ _ hk (by omega))
end PolyMultLevels
end
section
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
namespace Proto
variable {Out St Wit:Type} {Rel:St→Wit→Prop}
theorem all_bind {Out':Type} {good:Out'→Prop} (π:Proto Out) (f:Out→Proto Out') :
    (π.bind f).All good↔π.All fun o => (f o).All good:=by
  induction π <;> simp only [bind,All, *]
theorem all_of_forall {good:Out→Prop} (h : ∀ o,good o) (π:Proto Out):π.All good:=by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact ih
  | coin _ _ _ ih => exact ih
theorem All.rbr {good:Out→Prop} {π:Proto Out} (h:π.All good):π.RBR good:=by
  induction π with
  | done o => exact h
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact rbr_coin_of_forall fun c => ih c (h c)
theorem Doomed.knowledge {π:Proto (Outcome St Wit)} (h:π.Doomed Rel):π.Knowledge Rel:=by
  induction π with
  | done o => exact fun ha => (h ha).elim
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih =>
    rcases h with ⟨st,w,hw,h⟩ | h
    · exact rbr_coin_of_forall fun c => (h c).rbr.mono fun o ho _ => ⟨w,ho.2,ho.1 ▸ hw⟩
    · exact ⟨_,h,fun c hc => ih c (not_not.1 hc)⟩
theorem doomed_of_rbr {π:Proto (Outcome St Wit)} (h:π.RBR fun o => ¬ o.accept) :
    π.Doomed Rel:=by
  induction π with
  | done o => exact h
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih =>
    obtain ⟨bad,h1,h2⟩:=h
    exact Or.inr ((Pr_mono fun c hc => by_contra fun hb => hc (ih c (h2 c hb))).trans h1)
theorem doomed_of_witness {st:St} {w:Wit} (hw:Rel st w) {f:Out→Proto (Outcome St Wit)}
    (h1 : ∀ o,(f o).All fun o => o.st=st∧o.extracted=some w) (h2 : ∀ o,(f o).Doomed Rel)
    (π:Proto Out):(π.bind f).Doomed Rel:=by
  induction π with
  | done o => exact h2 o
  | send _ _ ih => exact ih
  | coin _ _ _ _ => exact Or.inl ⟨st,w,hw,fun c => (all_bind _ _).2 (all_of_forall h1 _)⟩
theorem bind_assoc {Out' Out'':Type} (π:Proto Out) (f:Out→Proto Out')
    (g:Out'→Proto Out''):(π.bind f).bind g=π.bind fun o => (f o).bind g:=by
  induction π <;> simp only [bind, *]
end Proto
variable {B K L W M R Ch Q St Wit O:Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom:Finset B} {s:ℕ}
  {Off:Set (Fin s→M→Dom→K)} {ε₁ εq:ℝ≥0} {z:Ch→Fin s→W→K[X]}
  {N k r As Θ:ℕ} {pts:Q→Set Dom} {π:Ch→St→Proto (Final (W × M) L)}
  {ω:(W × M→RatFunc B)→Option Wit} {Rel:St→Wit→Prop}
theorem compile_doomed {ext:(W→M→Dom→B)→Finset Dom→Option Wit} :
    (compile Off ε₁ z N π εq pts ext).Knowledge Rel ↔
      (compile Off ε₁ z N π εq pts ext).Doomed Rel:=by
  refine ⟨fun h U => ?_,Proto.Doomed.knowledge⟩
  obtain ⟨bad,h1,h2⟩:=h U
  refine Or.inr ((Pr_mono fun χ hc => by_contra fun hb => hc fun g st => ?_).trans h1)
  have h3:=h2 χ hb g st
  dsimp only at h3 ⊢
  rw [Proto.bind_assoc] at h3 ⊢
  generalize agree U.1.1 U.2 (z χ) (fun a c => g a c)=S at h3 ⊢
  by_cases hw : ∃ w∈ext U.2 S,Rel st w
  · obtain ⟨w,e,hw⟩:=hw
    refine Proto.doomed_of_witness hw (fun o => ?_) (fun o => ?_) _
    · exact fun q => ⟨rfl,e⟩
    · exact Or.inl ⟨st,w,hw,fun q => ⟨rfl,e⟩⟩
  · refine Proto.doomed_of_rbr ((Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 h3).mono ?_))
    exact fun o ⟨b,b1,b2⟩ => ⟨b,b1,fun q hq ha => hw (b2 q hq ha)⟩
theorem lastRound_independent (t Θ:ℕ) :
    LastRound (fun x:Fin t→Dom => Set.range x) Θ (((Θ:ℝ) / (Finset.card Dom)) ^ t):=by
  intro T hT
  have e:Pr (fun x:Fin t→Dom => Set.range x ⊆ T) = ∏ _q:Fin t,Pr (fun x:Dom => x∈T):=by
    rw [← Pr_pi]
    convert Pr_congr (α:=Fin t→Dom) fun x => ?_
    simp [Set.range_subset_iff]
  rw [e,prod_const,card_univ,Fintype.card_fin]
  refine pow_le_pow_left₀ (Pr_nonneg _) ?_ _
  simpa using Pr_le_of_card (E:=fun x:Dom => x∈T) (n:=Θ)
    ((card_le_card fun x hx => by simpa using hx).trans hT)
theorem lastRound_strata_distinct {t:ℕ} (str:Fin t→Finset Dom) (c:Fin t→ℕ)
    (hd:Pairwise fun q q' => Disjoint (str q) (str q')) (Θ:ℕ) {ε:ℝ}
    (h : ∀ θ:Fin t→ℕ,(∀ q,θ q ≤ #(str q)) → ∑ q,θ q≤Θ →
      ∏ q,((θ q).choose (c q):ℝ) / (#(str q)).choose (c q)≤ε) :
    LastRound (fun x : ∀ q,powersetCard (c q) (str q) => ⋃ q,((x q).1:Set Dom)) Θ ε:=by
  intro T hT
  have e:Pr (fun x : ∀ q,powersetCard (c q) (str q) => ⋃ q,((x q).1:Set Dom) ⊆ T) =
      ∏ q,Pr (fun x:powersetCard (c q) (str q) => x.1∈powersetCard (c q) (str q∩T)):=by
    rw [← Pr_pi]
    convert Pr_congr (α := ∀ q,powersetCard (c q) (str q)) fun x => ?_
    simp [mem_powersetCard,subset_inter_iff,fun q => mem_powersetCard.1 (x q).2]
  rw [e]
  refine le_trans (le_of_eq (prod_congr rfl fun q _ => ?_)) (h (fun q => #(str q∩T))
    (fun _ => card_le_card inter_subset_left) ?_)
  · rw [Pr_mem,inter_eq_right.2 (powersetCard_mono inter_subset_left),card_powersetCard,
      card_powersetCard]
  · rw [← card_biUnion fun i _ j _ hij => (hd hij).mono inter_subset_left inter_subset_left]
    exact (card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)).trans hT
theorem commit_state (A:Solver k r Dom W M) (h1:FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st,SoundForFractions k r Θ ω (Rel st) (π χ st)) :
    (commit Off ε₁ z N π).RBR fun p => (∃ w∈ω (A.fracs p.U p.S),Rel p.st w)∨(Finset.card p.S) < As ∨
      ¬ p.fin.ok ∨ ∃ E∈p.fin.eqs,wt k r E≤Θ ∧
        #{x∈p.S | atPoint E x (fun i => p.U i.1 i.2 x)=0}≤wt k r E:=by
  refine fun U => ⟨_,h1 _ U.1.2 U.2,fun χ hχ => respond_rbr (not_not.1 hχ) fun st S h5 => ?_⟩
  by_cases h:(∃ w∈ω (A.fracs U.2 S),Rel st w)∨(Finset.card S) < As
  · exact Proto.rbr_of_forall (fun o => h.imp_right Or.inl) _
  rw [not_or,not_lt] at h
  have hF:=A.spec _ S (h5 S Subset.rfl h.2)
  exact (hπ χ st _ hF.isFr h.1).mono fun o ho => Or.inr (Or.inr (ho.imp_right
    fun ⟨E,hE,hwt,hne⟩ => ⟨E,hE,hwt,zeros_le_wt hF hne⟩))
theorem partial_tests {O Λ:Type} {π:Ch→St→Proto O} {ok:O→Prop}
    {E:O→Λ→MvPolynomial (W × M) L[X]} (A:Solver k r Dom W M)
    (h1:FirstRound Off z N As (CommonDenom k r) ε₁) (hπ : ∀ χ st,SoundForFractions k r Θ ω (Rel st)
      ((π χ st).bind fun o => .done ⟨ok o,Set.range (E o)⟩))
    {part:O→Λ→Q→Set Dom} (hp : ∀ o l q,part o l q ⊆ pts q) (hq:LastRound pts (As - 1) εq)
    (hq' : ∀ o l,wt k r (E o l)≤Θ→LastRound (part o l) (wt k r (E o l)) εq) :
    (Proto.send (Off × (W→M→Dom→B)) fun U => .coin ε₁ Ch fun χ =>
      .send (Fin s→M→degreeLT K N) fun g => .send St fun st => (π χ st).bind fun o =>
      .coin εq Q fun q => .done ⟨st,ok o∧pts q ⊆ agree U.1.1 U.2 (z χ) (fun a c => g a c) ∧
        ∀ l,∀ x∈part o l q,atPoint (E o l) x (fun i => U.2 i.1 i.2 x)=0,
        ω (A.fracs U.2 (agree U.1.1 U.2 (z χ) fun a c => g a c))⟩).Knowledge Rel:=by
  intro U
  obtain ⟨bad,b1,b2⟩:=commit_state A h1 hπ U
  refine ⟨bad,b1,fun χ hχ g st => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 ((Proto.rbr_bind _ _).1 (b2 χ hχ g st))).mono ?_)⟩
  rintro o (h | h | h | ⟨_,⟨l,rfl⟩,hwt,h⟩)
  · refine Proto.rbr_coin_of_forall fun q => ?_
    exact fun _ => h
  · exact ⟨_,hq _ (Nat.le_sub_one_of_lt h),fun q hb ha => (hb ha.2.1).elim⟩
  · exact Proto.rbr_coin_of_forall fun q ha => (h ha.1).elim
  · exact ⟨_,hq' o l hwt _ h,fun q hb ha =>
      (hb fun x hx => mem_filter.2 ⟨ha.2.1 (hp o l q hx),ha.2.2 l x hx⟩).elim⟩
theorem merged_checks {Γ:Type} [Fintype Γ] {ε':ℝ≥0} (A:Solver k r Dom W M)
    (h1:FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st,SoundForFractions k r Θ ω (Rel st) (π χ st))
    (hq:LastRound pts (max (As - 1) Θ) εq) {merged:State St W M L Dom→Q→Γ→Prop}
    (hm : ∀ p q,¬ p.accepts (pts q)→Pr (merged p q)≤ε')
    {later:State St W M L Dom→Q × Γ→Proto Prop}
    (hl : ∀ p c,¬ merged p c.1 c.2→(later p c).RBR Not) :
    ((commit Off ε₁ z N π).bind fun p => .coin (εq + ε') (Q × Γ) fun c =>
      (later p c).bind fun acc => .done ⟨p.st,acc,ω (A.fracs p.U p.S)⟩).Knowledge Rel:=by
  refine (Proto.rbr_bind _ _).2 ((commit_state A h1 hπ).mono ?_)
  rintro p (h | h)
  · refine Proto.rbr_coin_of_forall fun c => (Proto.rbr_bind _ _).2
      (Proto.rbr_of_forall (fun acc => ?_) _)
    exact fun _ => h
  obtain ⟨T,t1,t2⟩:p.Few (max (As - 1) Θ):=h.elim (fun h => State.few_of_small (by omega))
    fun h => State.few_of (h.imp_right fun ⟨E,hE,a,b⟩ => ⟨E,hE,by omega⟩)
  refine ⟨fun c => merged p c.1 c.2,?_,fun c hc => (Proto.rbr_bind _ _).2
    ((hl p c hc).mono fun acc hn => ?_)⟩
  · refine (Pr_prod_le (E:=fun c:Q × Γ => merged p c.1 c.2) (Bad:=fun q => p.accepts (pts q))
      zero_le_one ε'.2 (fun _ _ => Pr_le_one _) (hm p)).trans ?_
    rw [mul_one,NNReal.coe_add]
    exact add_le_add ((Pr_mono fun q => t2 _).trans (hq T t1)) le_rfl
  · exact fun ha => (hn ha).elim
theorem wrong_columns {E:Type} [Field E] [Algebra B E] {S S' T:Finset Dom} {V V':M→Dom→E}
    {D:E[X]} {P:M→E[X]} {j:ℕ} (h:Frac k r S V D P) (hS:T ⊆ S) (hS':T ⊆ S')
    (hV : ∀ c,∀ x∈T,V' c x=V c x) (hj : #(S' \ T)≤j) (hT:k + 2 * r + j≤(Finset.card T)) :
    (∃ D',Denom k (r + j) S' V' D') ∧
      ∀ D' P',Frac k (r + j) S' V' D' P' → ∀ c,rat (P' c) / rat D'=rat (P c) / rat D:=by
  constructor
  · have hd:(∏ x∈S' \ T,(X - C (algebraMap B E x))).natDegree≤j:=by
      rwa [natDegree_finsetProd_X_sub_C_eq_card]
    refine ⟨D * ∏ x∈S' \ T,(X - C (algebraMap B E x)),
      fun c => (∏ x∈S' \ T,(X - C (algebraMap B E x))) * P c,
      mul_ne_zero h.ne (monic_prod_X_sub_C _ _).ne_zero,natDegree_mul_le_of_le h.degD hd,
      fun c => deg_mul_lt hd (h.degP c) (by omega),fun c x hx => ?_⟩
    by_cases e:x∈T
    · rw [ev_mul,ev_mul,hV c x e,← h.eq c x (hS e)]; ring
    · rw [ev_mul,ev_mul,ev_prod,prod_eq_zero (mem_sdiff.2 ⟨hx,e⟩) (by simp [ev_X])]; ring
  · intro D' P' h' c
    have h2:Frac k (r + j) T V D' P' :=
      ⟨h'.ne,h'.degD,h'.degP,fun c x hx => hV c x hx ▸ h'.eq c x (hS' hx)⟩
    rw [div_eq_div_iff (rat_ne h'.ne) (rat_ne h.ne),rat,rat,rat,rat,← map_mul,← map_mul,
      mul_comm (P' c),mul_comm (P c),(h.subset hS).cross h2 (by omega)]
theorem packed_rows {E:Type} [Field E] [Algebra B E] [FiniteDimensional B E] {S:Finset Dom}
    {V:M→Dom→E} {D:E[X]} (h:Denom k r S V D) : ∃ D₀:B[X],
      ∀ θ:E →ₗ[B] B,Denom k (finrank B E * r) S (fun c x => θ (V c x)) D₀:=by
  obtain ⟨P,h⟩:=h
  obtain ⟨N,D',hN,hd,e⟩:=conorm (B₀:=B) X h.ne
  rw [aeval_X_left_eq_map] at e
  have hD':D'≠0:=fun h0 => (hN.map _).ne_zero (by rw [← e,h0,mul_zero])
  have h1:=congrArg natDegree e
  rw [natDegree_mul h.ne hD',natDegree_map] at h1
  have hβ:0 < finrank B E:=finrank_pos
  have hP : ∀ c,(D' * P c).degree < (k + finrank B E * r:ℕ):=fun c =>
    deg_mul_lt le_rfl (h.degP c) (by
      obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le h.degD
      have:=Nat.le_mul_of_pos_left x hβ
      rw [mul_add]; omega)
  refine ⟨N,fun θ => ?_⟩
  choose P' p1 p2 using fun c => exists_coeff_map (Dom:=Dom) θ (hP c)
  refine ⟨P',hN.ne_zero,hd.trans (Nat.mul_le_mul_left _ h.degD),p1,fun c x hx => ?_⟩
  rw [p2,ev_mul,← h.eq c x hx,← mul_assoc,← ev_mul,mul_comm D',e,ev_map,← Algebra.smul_def,
    map_smul,smul_eq_mul]
theorem packed_first_round {A:Type} [Fintype A] [Algebra L K] [IsScalarTower B L K]
    (θ:Basis A B L) {Dom':Finset L} (e:Dom ≃ Dom') (he : ∀ x,(e x:L)=algebraMap B L x)
    {ε:ℝ} {Off':Set (Fin s→M→Dom'→K)} (hO : ∀ U₀∈Off,(fun a c x => U₀ a c (e.symm x))∈Off')
    (h1:FirstRound Off' z N As (CommonDenom k r) ε) :
    FirstRound Off (fun χ a (i:W × A) => C (algebraMap L K (θ i.2)) * z χ a i.1) N As
      (CommonDenom k (finrank B L * r)) ε:=by
  have:=Module.Finite.of_basis θ
  have evK : ∀ (p:K[X]) x,ev p (e x)=ev p x:=fun p x => by
    rw [ev,ev,he,← IsScalarTower.algebraMap_apply]
  have evL : ∀ (p:L[X]) x,ev p (e x)=ev p x:=fun p x => by rw [ev,ev,he]; rfl
  intro U₀ h₀ U
  have h2:=h1 (fun a c x => U₀ a c (e.symm x)) (hO _ h₀)
    fun i c x => ∑ a,U (i,a) c (e.symm x) • θ a
  refine le_trans ?_ h2
  apply Pr_mono
  intro χ hn h
  refine hn fun g hg S hS hA => ?_
  obtain ⟨A'⟩:=solver_exists (Dom:=Dom') (W:=W) (M:=M) k r
  have hS':S.map e.toEmbedding ⊆ agree (fun a c x => U₀ a c (e.symm x))
      (fun i c x => ∑ a,U (i,a) c (e.symm x) • θ a) (z χ) g:=by
    intro x' hx'
    obtain ⟨x,hx,rfl⟩:=mem_map.1 hx'
    have:=hS hx
    simp only [agree,mem_filter,mem_univ,true_and,Fintype.sum_prod_type,ev_mul,ev_C] at this
    simp only [agree,mem_filter,mem_univ,true_and,Equiv.coe_toEmbedding,evK,e.symm_apply_apply,
      this,map_sum,mul_sum,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply]
    exact fun _ _ => congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have hF:=A'.spec _ _ (h g hg _ hS' (by rwa [card_map]))
  obtain ⟨D,hD⟩:=packed_rows (S:=S) (V:=fun (i:W × M) x => ∑ a,U (i.1,a) i.2 x • θ a)
    ⟨_,hF.ne,hF.degD,hF.degP,fun c x hx => by
      simpa only [evL,e.symm_apply_apply] using hF.eq c (e x) (mem_map_of_mem _ hx)⟩
  refine ⟨D,fun i => ?_⟩
  obtain ⟨P,hP⟩:=hD (θ.coord i.2)
  exact ⟨fun c => P (i.1,c),hP.ne,hP.degD,fun c => hP.degP _,fun c x hx => by
    simpa [Finsupp.single_apply] using hP.eq (i.1,c) x hx⟩
theorem first_round_each {ε:ℝ} {Concl:(W→Unit→Dom→B)→Finset Dom→Prop}
    (h1:FirstRound (M:=Unit) (Dom:=Dom) Set.univ z N As Concl ε)
    (U₀:Fin s→M→Dom→K) (U:W→M→Dom→B) :
    Pr (fun χ => ∃ p:M,¬ ForAllResponses N As (fun a (_:Unit) => U₀ a p) (fun i _ => U i p) (z χ)
      (Concl fun i _ => U i p))≤Fintype.card M * ε:=by
  simpa using Pr_union univ _ fun (p:M) _ => h1 (fun a _ => U₀ a p) trivial fun i _ => U i p
theorem reading_fractions {d:ℕ} (hk:0 < k) {sg:B[X]} {Rel:(R→AdjoinRoot sg)→Prop}
    {π:Proto O} {Mu:O→R→B[X]} {Adm:O→Set (AdjoinRoot sg)}
    (hM : ∀ o i,(Mu o i).natDegree≤d)
    (h1 : ∀ f,¬ Rel f→π.RBR fun o => ∑ i,.mk sg (Mu o i) * f i∉Adm o)
    (h2 : ∀ p:B[X],Irreducible p→p∣sg → ∀ P:R→B[X],(∃ i,¬ p∣P i) →
      π.RBR fun o => ¬ p ∣ ∑ i,Mu o i * P i) :
    SoundForFractions k r (k + d + r - 1) (modulo sg) Rel (reading sg π Mu Adm (k + d)):=by
  intro φ _ hw
  suffices h : ∃ (D:B[X]) (P:R→B[X]),D≠0∧(∀ i,φ i=rat (P i) / rat D) ∧
      π.RBR fun o => ∀ g:B[X],.mk sg g∈Adm o→D * g ≠ ∑ i,Mu o i * P i by
    obtain ⟨D,P,hD,hP,h⟩:=h
    refine (Proto.rbr_bind _ _).2 (h.mono fun o ho g => or_iff_not_imp_left.2 fun hok =>
      ⟨_,rfl,wt_linEq hk (mem_degreeLT.1 g.2) (hM o),?_⟩)
    rw [atFracs_linEq,sub_ne_zero]
    simp only [subst_X_self,hP]
    exact fun e => ho _ (not_not.1 hok) ((rat_eq_iff hD _ _).1 e)
  unfold modulo at hw
  split_ifs at hw with h
  · obtain ⟨D,P,⟨a,b,hc⟩,hD,hP⟩:=h.choose_spec
    refine ⟨D,P,hD,fun i => (hP i).1,
      (h1 _ fun hr => hw ⟨_,rfl,hr⟩).mono fun o ho g hg e => ho ?_⟩
    have e1:=congrArg (AdjoinRoot.mk sg) hc
    have e2:=congrArg (AdjoinRoot.mk sg) e
    simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] at e1
    simp only [map_mul,map_sum,← (hP _).2,mul_left_comm _ (AdjoinRoot.mk sg D),← mul_sum] at e2
    rwa [← one_mul (∑ _,_),← e1,mul_assoc,← e2,← mul_assoc,e1,one_mul]
  · have ex : ∃ n,∃ (D:B[X]) (P:R→B[X]),D.natDegree=n∧D≠0 ∧
        ∀ i,φ i=rat (P i) / rat D :=
      let ⟨D,P,h1,h2⟩:=common_denom φ; ⟨_,D,P,rfl,h1.ne_zero,h2⟩
    obtain ⟨D,P,hn,hD,hP⟩:=Nat.find_spec ex
    obtain ⟨p,hp,⟨D',e⟩,hs⟩ : ∃ p,Irreducible p∧p∣D∧p∣sg:=by
      by_contra hc
      have hco:IsCoprime D sg:=isCoprime_of_irreducible_dvd (fun e => hD e.1)
        fun p hp a b => hc ⟨p,hp,a,b⟩
      obtain ⟨a,b,hab⟩:=id hco
      have e1:=congrArg (AdjoinRoot.mk sg) hab
      simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] at e1
      exact h ⟨fun i => .mk sg a * .mk sg (P i),D,P,hco,hD,fun i => ⟨hP i,by
        rw [← mul_assoc,mul_comm _ (AdjoinRoot.mk sg a),e1,one_mul]⟩⟩
    refine ⟨D,P,hD,hP,(h2 p hp hs P (by_contra fun hc => ?_)).mono fun o ho g _ e' => ho ?_⟩
    swap
    · exact e' ▸ Dvd.dvd.mul_right ⟨D',e⟩ g
    push Not at hc
    choose P' hP' using hc
    have hD':D'≠0:=fun h0 => hD (by rw [e,h0,mul_zero])
    refine Nat.find_min ex (m:=D'.natDegree) ?_ ⟨D',P',rfl,hD',fun i => ?_⟩
    · rw [← hn,e,natDegree_mul hp.ne_zero hD']
      exact Nat.lt_add_of_pos_left hp.natDegree_pos
    · rw [hP i,hP' i,e,rat,rat,map_mul,map_mul,mul_div_mul_left _ _ (rat_ne hp.ne_zero)]
end PolyMultLevels
end
section
open Polynomial Finset
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section Oracle
variable {Tr Str Ans Col Lab Ext Pos:Type}
lemma step_ground [Fintype Ans] {ε:ℝ} {s:Str} {a:Ans} {p:Node Tr Str Ans} (π:Proto Tr)
    (f:π.Format Str Ans) (h:π.Ground ε f) (e:π.step s a f=some p):p.1.Ground ε p.2:=by
  induction π with
  | done o => cases e
  | send _ _ ih =>
    obtain ⟨m,-,e⟩:=Option.bind_eq_some_iff.1 e
    exact ih m _ (h m) e
  | coin _ _ _ _ =>
    obtain ⟨c,-,rfl⟩:=Option.map_eq_some_iff.1 e
    exact h.2 c
lemma step_rbr [Fintype Ans] {ε:ℝ} (hε:0≤ε) {good:Tr→Prop} (s:Str) (π:Proto Tr)
    (f:π.Format Str Ans) (h:π.Ground ε f) (hr:π.RBR good) :
    Pr (fun a => ∃ p,π.step s a f=some p ∧ ¬ p.1.RBR good)≤ε:=by
  induction π with
  | done o => exact (Pr_false fun a ⟨_,e,_⟩ => nomatch e).trans_le hε
  | send _ _ ih =>
    cases e:f.1 s with
    | none => exact (Pr_false fun a ⟨_,e',_⟩ => by simp [Proto.step,e] at e').trans_le hε
    | some m => simpa only [Proto.step,e,Option.bind_some] using ih m _ (h m) (hr m)
  | coin ε' Ch next _ =>
    obtain ⟨⟨γ,h1,h2⟩,-⟩:=h
    obtain ⟨bad,b1,b2⟩:=hr
    refine (Pr_mono fun a ha => ?_).trans ((Pr_union {c | bad c} _ fun c _ => h2 c).trans ?_)
    · obtain ⟨p,e,hp⟩:=ha
      obtain ⟨c,hc,rfl⟩:=Option.map_eq_some_iff.1 e
      exact ⟨c,mem_filter.2 ⟨mem_univ _,by_contra fun hb => hp (b2 c hb)⟩,hc⟩
    · rw [mul_div_left_comm]
      exact (mul_le_mul_of_nonneg_left b1 γ.2).trans h1
def Query.ptrs:Query Col Lab Str→List Lab
  | .node _ l r => [l,r]
  | .first l r _ => [l,r]
  | .chain _ l _ => [l]
  | _ => []
def Query.round:Query Col Lab Str→ℕ
  | .first _ _ _ => 1
  | .chain i _ _ => i + 1
  | _ => 0
def targets (log:Log Col Lab Ext Str):List Lab:=log.flatMap fun e => e.2.1 :: e.1.ptrs
variable {log:Log Col Lab Ext Str} {x:Query Col Lab Str} {a:Lab × Ext}
lemma targets_length (log:Log Col Lab Ext Str):(targets log).length≤3 * log.length:=by
  induction log with
  | nil => simp [targets]
  | cons e log ih =>
    have:e.1.ptrs.length≤2:=by cases e.1 <;> simp [Query.ptrs]
    simp only [targets,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega
lemma ptr_mem {l:Lab} (h:(x,a)∈log) (hl:l∈x.ptrs):l∈targets log :=
  List.mem_flatMap.2 ⟨_,h,List.mem_cons_of_mem _ hl⟩
lemma log_of_target {x':Query Col Lab Str} {a':Lab × Ext} (ha:a.1∉targets log)
    (h:(x',a')∈(x,a) :: log) (ht:a'.1∈targets log):(x',a')∈log :=
  (List.mem_cons.1 h).resolve_left fun e => ha (by cases e; exact ht)
lemma path_cons {d:ℕ} {l:Lab} {p:List Bool} {c:Col} (ha:a.1∉targets log)
    (hl:l∈targets log∨x.round≠0):Path ((x,a) :: log) d l p c↔Path log d l p c:=by
  constructor
  · intro h
    have old : ∀ {x' a'},(x',a')∈(x,a) :: log→x'.round=0 →
        a'.1∈targets log∨x.round≠0→(x',a')∈log:=fun h h0 hl =>
      hl.elim (log_of_target ha h) fun hx => (List.mem_cons.1 h).resolve_left fun e => by
        cases e; exact hx h0
    induction h with
    | leaf h => exact .leaf (old h rfl hl)
    | @node d l r a b p c h _ ih =>
      exact .node (old h rfl hl) (ih (Or.inl (ptr_mem (old h rfl hl) (by cases b <;> simp [Query.ptrs]))))
  · intro h
    clear hl
    induction h with
    | leaf h => exact .leaf (List.mem_cons_of_mem _ h)
    | node h _ ih => exact .node (List.mem_cons_of_mem _ h) ih
lemma descent_cons [Inhabited Col] (path:Pos→List Bool) {l:Lab} (ha:a.1∉targets log)
    (hl:l∈targets log∨x.round≠0):descent ((x,a) :: log) path l=descent log path l:=by
  funext u
  have:Path ((x,a) :: log) 0 l (path u)=Path log 0 l (path u) :=
    funext fun _ => propext (path_cons ha hl)
  unfold descent
  rw [this]
def Distinct (log:Log Col Lab Ext Str):Prop := ∀ e∈log,∀ e'∈log,e.2.1=e'.2.1→e=e'
lemma path_unique (hu:Distinct log) {d:ℕ} {l l':Lab} {p:List Bool} {c c':Col}
    (h:Path log d l p c) (h':Path log d l' p c') (e:l=l'):c=c':=by
  induction h generalizing l' with
  | leaf h =>
    cases h' with
    | leaf h' => cases hu _ h _ h' e; rfl
  | node h _ ih =>
    cases h' with
    | node h' hp => cases hu _ h _ h' e; exact ih hp rfl
variable {start p p':Node Tr Str (Lab × Ext)} {root root' l l':Lab} {i i':ℕ}
lemma chain_unique (hu:Distinct log) (h:Chain log start root i l p)
    (h':Chain log start root' i' l' p') (e:l=l'):root=root'∧p=p':=by
  induction h generalizing i' l' p' with
  | first _ h s =>
    cases h' with
    | first _ h' s' =>
      have:=hu _ h _ h' e
      simp only [Prod.mk.injEq,Query.first.injEq] at this
      obtain ⟨⟨-,rfl,rfl⟩,rfl⟩:=this
      exact ⟨rfl,Option.some_inj.1 (s.symm.trans s')⟩
    | chain _ h' _ => cases hu _ h _ h' e
  | chain _ h s ih =>
    cases h' with
    | first _ h' _ => cases hu _ h _ h' e
    | chain c h' s' =>
      cases hu _ h _ h' e
      obtain ⟨rfl,rfl⟩:=ih c rfl
      exact ⟨rfl,Option.some_inj.1 (s.symm.trans s')⟩
lemma chain_root (h:Chain log start root i l p):root∈targets log:=by
  induction h with
  | first _ h _ => exact ptr_mem h (by simp [Query.ptrs])
  | chain _ _ _ ih => exact ih
def Rooted (log:Log Col Lab Ext Str) (start:Node Tr Str (Lab × Ext)) (x:Query Col Lab Str)
    (root:Lab) (p:Node Tr Str (Lab × Ext)) (s:Str):Prop :=
  (∃ l,x = .first l root s∧p=start) ∨ ∃ i l,x = .chain i l s∧Chain log start root i l p
lemma chain_cons (ha:a.1∉targets log) (h:Chain ((x,a) :: log) start root i l p') :
    Chain log start root i l p'∨x.round=i∧i≠0∧l=a.1 ∧
      ∃ p s,Rooted log start x root p s∧p.1.step s a p.2=some p':=by
  induction h with
  | first h0 h s =>
    rcases List.mem_cons.1 h with e | h
    · cases e
      exact Or.inr ⟨rfl,one_ne_zero,rfl,_,_,Or.inl ⟨_,rfl,rfl⟩,s⟩
    · exact Or.inl (.first (log_of_target ha h0 (ptr_mem h (by simp [Query.ptrs]))) h s)
  | chain _ h s ih =>
    rcases List.mem_cons.1 h with e | h
    · cases e
      exact Or.inr ⟨rfl,Nat.succ_ne_zero _,rfl,_,_,Or.inr ⟨_,_,rfl,
        ih.resolve_right fun e => by simpa [Query.round] using e.1⟩,s⟩
    · exact Or.inl (.chain (ih.resolve_right fun e => ha
        (e.2.2.1 ▸ ptr_mem h (by simp [Query.ptrs]))) h s)
variable [Fintype Lab] [Fintype Ext] [Inhabited Col] {ε:ℝ} {path:Pos→List Bool}
  {G:(Pos→Col)→Tr→Prop}
def Safe (start:Node Tr Str (Lab × Ext)) (path:Pos→List Bool) (G:(Pos→Col)→Tr→Prop)
    (log:Log Col Lab Ext Str):Prop:=Distinct log ∧
  ∀ root i l p,Chain log start root i l p→p.1.RBR (G (descent log path root))
lemma Safe.again (h:Safe start path G log) (hx:(x,a)∈log) :
    Safe start path G ((x,a) :: log):=by
  have m : ∀ {e},e∈(x,a) :: log→e∈log:=fun he => (List.mem_cons.1 he).elim (· ▸ hx) id
  have e:Path ((x,a) :: log)=Path log:=by
    funext d l p c
    refine propext ⟨fun h => ?_,fun h => ?_⟩
    · induction h with
      | leaf h => exact .leaf (m h)
      | node h _ ih => exact .node (m h) ih
    · induction h with
      | leaf h => exact .leaf (List.mem_cons_of_mem _ h)
      | node h _ ih => exact .node (List.mem_cons_of_mem _ h) ih
  refine ⟨fun e he e' he' => h.1 e (m he) e' (m he'),fun root i l p hc => ?_⟩
  unfold descent
  rw [e]
  refine h.2 root i l p ?_
  induction hc with
  | first h0 h s => exact .first (m h0) (m h) s
  | chain _ h s ih => exact .chain ih (m h) s
lemma Safe.fresh (hε:0≤ε) (hg:start.1.Ground ε start.2) (hG : ∀ U,start.1.RBR (G U))
    (h:Safe start path G log) (x:Query Col Lab Str) :
    Pr (fun a => ¬ Safe start path G ((x,a) :: log))≤ε + log.length * (3 / Fintype.card Lab):=by
  refine le_trans ?_ ((Pr_or_le (fun a =>
    ∃ root p s,Rooted log start x root p s ∧ ∃ p',p.1.step s a p.2=some p' ∧
      ¬ p'.1.RBR (G (descent log path root))) fun a => a.1∈targets log).trans
    (add_le_add ?_ ((Pr_fst fun l => l∈targets log).trans ?_)))
  · apply Pr_mono
    refine fun a hn => by_contra fun ha => hn ?_
    rw [not_or] at ha
    refine ⟨fun e he e' he' hl => ?_,fun root i l p hc => ?_⟩
    · have ht : ∀ e∈log,e.2.1≠a.1:=fun e he e' => ha.2
        (List.mem_flatMap.2 ⟨e,he,e' ▸ List.mem_cons_self⟩)
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      exacts [rfl,(ht _ he' hl.symm).elim,(ht _ he hl).elim,h.1 _ he _ he' hl]
    · rcases chain_cons ha.2 hc with hc | ⟨e,h0,-,p₀,s,hr,hs⟩
      · rw [descent_cons path ha.2 (Or.inl (chain_root hc))]
        exact h.2 _ _ _ _ hc
      · rw [descent_cons path ha.2 (Or.inr (e ▸ h0))]
        exact by_contra fun hn => ha.1 ⟨_,_,_,hr,_,hs,hn⟩
  · by_cases hr : ∃ root p s,Rooted log start x root p s
    swap
    · exact (Pr_false fun a ⟨_,_,_,h,_⟩ => hr ⟨_,_,_,h⟩).trans_le hε
    obtain ⟨root,p,s,hr⟩:=hr
    have hp:p.1.Ground ε p.2∧p.1.RBR (G (descent log path root)):=by
      rcases hr with ⟨_,-,rfl⟩ | ⟨i,l,-,hc⟩
      · exact ⟨hg,hG _⟩
      · refine ⟨?_,h.2 _ _ _ _ hc⟩
        induction hc with
        | first _ _ s => exact step_ground _ _ hg s
        | chain _ _ s ih => exact step_ground _ _ ih s
    refine (Pr_mono fun a ⟨root',p',s',hr',ha⟩ => ?_).trans (step_rbr hε s _ _ hp.1 hp.2)
    rcases hr with ⟨_,rfl,rfl⟩ | ⟨i,l,rfl,hc⟩ <;>
      rcases hr' with ⟨_,e,rfl⟩ | ⟨_,_,e,hc'⟩ <;> cases e
    · exact ha
    · obtain ⟨rfl,rfl⟩:=chain_unique h.1 hc hc' rfl
      exact ha
  · rw [mul_div_assoc',mul_comm]
    exact_mod_cast Pr_le_of_card (n:=3 * log.length) ((card_le_card fun l hl => by
      simpa using hl).trans ((List.toFinset_card_le (targets log)).trans (targets_length log)))
variable {Inp:Type} [Fintype Inp] {tag:Inp→Query Col Lab Str}
lemma Pr_update {A:Type} [Fintype A] (E:(Inp→A)→Prop) (x:Inp) :
    Pr E≤Pr fun c:A × (Inp→A) => E (Function.update c.2 x c.1):=by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact (Pr_false fun H => isEmptyElim (H x)).trans_le (Pr_nonneg _)
  have inv:Function.Involutive fun c:A × (Inp→A) => (c.2 x,Function.update c.2 x c.1) :=
    fun c => by simp
  refine le_of_eq (Eq.trans ?_ (Pr_equiv inv.toPerm fun c => E c.2).symm)
  have:(Fintype.card A:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_prod]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ this]
lemma run_safe (hε:0≤ε) (hg:start.1.Ground ε start.2) (hG : ∀ U,start.1.RBR (G U))
    (adv:Prog Inp (Lab × Ext)) : ∀ (n:ℕ) (log:Log Col Lab Ext Str)
      (fix:(Inp→Lab × Ext)→Inp→Lab × Ext),adv.Bound n→Safe start path G log →
      (∀ x,(∀ H,fix H x=H x) ∨ ∃ a,(tag x,a)∈log ∧ ∀ H,fix H x=a) →
      Pr (fun H => ¬ Safe start path G (adv.run tag (fix H) log)) ≤
        n * ε + (n * log.length + n ^ 2 / 2) * (3 / Fintype.card Lab):=by
  have hu:(0:ℝ)≤3 / Fintype.card Lab:=by positivity
  induction adv with
  | stop => exact fun n log fix _ h _ => (Pr_false fun _ => not_not.2 h).trans_le (by positivity)
  | ask x next ih =>
    rintro (_ | n) log fix hb h hf
    · exact hb.elim
    have h0:(0:ℝ)≤log.length * (3 / Fintype.card Lab):=by positivity
    rcases hf x with hx | ⟨a,ha,hx⟩
    · refine (Pr_update _ x).trans ((Pr_prod_le (Bad:=fun a => ¬ Safe start path G
        ((tag x,a) :: log)) (q:=n * ε + (n * (log.length + 1:ℕ) + n ^ 2 / 2) *
          (3 / Fintype.card Lab)) zero_le_one (by positivity) (fun _ _ => Pr_le_one _)
        fun a ha => ?_).trans ?_)
      · simp only [Prog.run,hx,Function.update_self]
        refine ih a n _ (fun H => fix (Function.update H x a)) (hb a) (not_not.1 ha) fun y => ?_
        rcases hf y with hy | ⟨b,hb,hy⟩
        · by_cases e:y=x
          · exact Or.inr ⟨a,e ▸ List.mem_cons_self,fun H => by simp [hx,e]⟩
          · exact Or.inl fun H => by simp [hy,e]
        · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,fun H => hy _⟩
      · have:=h.fresh hε hg hG (tag x)
        push_cast
        nlinarith
    · simp only [Prog.run,hx]
      refine (ih a n _ fix (hb a) (h.again ha) fun y => (hf y).imp_right
        fun ⟨b,hb,hy⟩ => ⟨b,List.mem_cons_of_mem _ hb,hy⟩).trans ?_
      rw [List.length_cons]
      push_cast
      nlinarith
theorem oracle_knowledge {reads:Tr→Set Pos} {acc:Tr→(Pos→Col)→Prop}
    {good:(Pos→Col)→Tr→Prop} (hε:0≤ε) (hg:start.1.Ground ε start.2)
    (loc : ∀ tr U U',(∀ x∈reads tr,U x=U' x)→acc tr U→acc tr U')
    (h : ∀ U,start.1.RBR fun tr => acc tr U→good U tr) {n:ℕ} {adv:Prog Inp (Lab × Ext)}
    (hb:adv.Bound n) :
    Pr (fun H:Inp→Lab × Ext => ∃ root tr,Accepts (adv.run tag H []) start path reads acc root tr ∧
      ¬ good (descent (adv.run tag H []) path root) tr) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=by
  have:=run_safe (path:=path) (tag:=tag) hε hg h adv n [] id hb ⟨by simp [Distinct],
    fun _ _ _ _ hc => by simpa [targets] using chain_root hc⟩ fun _ => Or.inl fun _ => rfl
  refine le_trans ?_ (this.trans_eq (by simp; ring))
  apply Pr_mono
  rintro H ⟨root,tr,⟨⟨i,l,h1⟩,cols,h2,h3⟩,hn⟩ ⟨hu,hc⟩
  refine hn (hc _ _ _ _ h1 (loc tr _ _ (fun x hx => ?_) h3))
  have : ∃ c,Path (adv.run tag H []) 0 root (path x) c:=⟨_,h2 x hx⟩
  rw [id,descent,dite_eq_left this]
  exact path_unique hu (h2 x hx) this.choose_spec rfl
end Oracle
variable {B K L W M Ch Q St Wit Col Lab Ext Str:Type} [Field B] [Field K] [Field L] [Algebra B K]
  [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] [Fintype Lab] [Fintype Ext]
  [Inhabited Col] {Dom:Finset B} {s N:ℕ} {Off:Set (Fin s→M→Dom→K)} {ε₁ εq:ℝ≥0} {ε:ℝ}
  {z:Ch→Fin s→W→K[X]} {π:Ch→St→Proto (Final (W × M) L)} {pts:Q→Set Dom}
  {ext:(W→M→Dom→B)→Finset Dom→Option Wit} {Rel:St→Wit→Prop}
theorem compile_oracle (h:(compile Off ε₁ z N π εq pts ext).Knowledge Rel)
    (off:Col→Fin s→M→K) (row:Col→W→M→B)
    (hOff : ∀ cols:Dom→Col,(fun a c x => off (cols x) a c)∈Off)
    (fmt:(clear K s N ε₁ π εq Q).Format Str (Lab × Ext)) (hε:Proto.Ground ε _ fmt)
    (path:Dom→List Bool) {Inp:Type} [Fintype Inp] (tag:Inp→Query Col Lab Str)
    {n:ℕ} {adv:Prog Inp (Lab × Ext)} (hn:adv.Bound n) :
    Pr (fun H:Inp→Lab × Ext =>
      let log:=adv.run tag H []
      ∃ root tr,Accepts log ⟨_,fmt⟩ path (fun tr => pts tr.q)
          (fun tr cols => (tr.state z off row cols).accepts (pts tr.q)) root tr ∧
        let p:=tr.state z off row (descent log path root)
        ¬ ∃ w∈ext p.U p.S,Rel p.st w)≤n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab):=by
  refine oracle_knowledge (start:=⟨_,fmt⟩) (good:=fun U tr => ∃ w∈ext (tr.state z off row U).U
    (tr.state z off row U).S,Rel tr.st w) ?_ hε ?_ ?_ hn
  · obtain ⟨⟨γ,h,-⟩,-⟩:=hε
    exact le_trans (by positivity) h
  · refine fun tr U U' e ha => ⟨ha.1,fun x hx => ?_⟩
    simpa only [Transcript.state,agree,mem_filter,e x hx] using ha.2 x hx
  · intro U
    obtain ⟨bad,b1,b2⟩:=h (⟨_,hOff U⟩,fun i c x => row (U x) i c)
    refine ⟨bad,b1,fun χ hχ g st => (Proto.rbr_bind _ _).2 ?_⟩
    have:=(Proto.rbr_bind (π χ st) _).1 ((Proto.rbr_bind _ _).1 (b2 χ hχ g st))
    exact this
end PolyMultLevels
end
section
open Finset
namespace ProjQuotientTest
lemma star_le {n d A a u:ℕ} (h:d + 1 + a + u≤A) :
    (n.choose (d + 1 + a):ℝ) / (A - u).choose (d + 1 + a) ≤
      n.choose (d + 1) / A.choose (d + 1) * (n ^ a * A ^ u / (A - d - 1).descFactorial (a + u)):=by
  have c : ∀ n m k:ℕ,(n.choose k:ℝ) / m.choose k=n.descFactorial k / m.descFactorial k:=fun n m k => by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [mul_div_mul_left _ _ (by positivity)]
  have p : ∀ {m k:ℕ},k≤m→(0:ℝ) < m.descFactorial k:=fun h => by
    exact_mod_cast Nat.descFactorial_pos.2 h
  have e1:=Nat.descFactorial_mul_descFactorial (n:=n) (show d + 1≤d + 1 + a by omega)
  have e2:=Nat.descFactorial_mul_descFactorial (n:=A) (show u≤d + 1 + a + u by omega)
  have e3:=Nat.descFactorial_mul_descFactorial (n:=A) (show d + 1≤d + 1 + a + u by omega)
  rw [show d + 1 + a - (d + 1)=a by omega] at e1
  rw [show d + 1 + a + u - u=d + 1 + a by omega] at e2
  rw [show d + 1 + a + u - (d + 1)=a + u by omega,← e2,← Nat.sub_sub] at e3
  have b1:(n - (d + 1)).descFactorial a≤n ^ a :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have b2:=Nat.descFactorial_le_pow A u
  rw [c,c,div_mul_div_comm,div_le_div_iff₀ (p (by omega)) (mul_pos (p (by omega)) (p (by omega)))]
  have:n.descFactorial (d + 1 + a) * (A.descFactorial (d + 1) * (A - d - 1).descFactorial (a + u)) ≤
      n.descFactorial (d + 1) * (n ^ a * A ^ u) * (A - u).descFactorial (d + 1 + a):=by
    rw [mul_comm (A.descFactorial (d + 1)),e3,← e1]
    calc _=n.descFactorial (d + 1) * ((n - (d + 1)).descFactorial a * A.descFactorial u) *
          (A - u).descFactorial (d + 1 + a):=by ring
      _≤_:=by gcongr
  exact_mod_cast this
lemma conv_le {y:ℝ} (hy:0≤y) {N m₀ m M:ℕ} (h1:m₀≤m) (h2:m≤M) (h3:M≤N) :
    y ^ m / N.descFactorial m≤y ^ m₀ / N.descFactorial m₀ + y ^ M / N.descFactorial M:=by
  have p : ∀ {m k:ℕ},k≤m→(0:ℝ) < m.descFactorial k:=fun h => by
    exact_mod_cast Nat.descFactorial_pos.2 h
  rcases le_total y (N - m:ℕ) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le h1
    have e:=Nat.descFactorial_mul_descFactorial (n:=N) h1
    rw [Nat.add_sub_cancel_left] at e
    have b:y ^ t≤(N - m₀).descFactorial t:=(pow_le_pow_left₀ hy h t).trans (by
      exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial (N - m₀) t))
    rw [← e,div_le_div_iff₀ (by rw [e]; exact p (by omega)) (p (by omega)),pow_add]
    push_cast
    rw [mul_assoc]
    gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le h2
    have e:=Nat.descFactorial_mul_descFactorial (n:=N) h2
    rw [Nat.add_sub_cancel_left] at e
    have b:((N - m).descFactorial t:ℝ)≤y ^ t :=
      le_trans (by exact_mod_cast Nat.descFactorial_le_pow _ _) (pow_le_pow_left₀ (by positivity) h t)
    rw [← e,div_le_div_iff₀ (p (by omega)) (by rw [e]; exact p (by omega)),pow_add]
    push_cast
    rw [mul_assoc]
    gcongr
variable {Q n d s A r h:ℕ} {cap capb wb:ℝ}
lemma LL_le_Lj {i u j:ℕ} (h1:i < j) (h2:j≤2 * i + 1) (h3:j≤A - d - u) :
    LL Q n d A i u≤Lj Q n d A i u j :=
  csInf_le ((Set.finite_Ioc _ _).image _).bddBelow ⟨j,⟨h1,le_min h2 h3⟩,rfl⟩
lemma LL_nn (hQ:2≤Q) (i u:ℕ):0≤LL Q n d A i u:=Real.sInf_nonneg (by
  rintro _ ⟨j,-,rfl⟩
  have:(2:ℝ)≤Q:=by exact_mod_cast hQ
  have:(1:ℝ)≤Q ^ (2 * i + 2 - j):=one_le_pow₀ (by linarith)
  unfold Lj
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))
lemma w0_pos':0 < w0 Q n s:=Real.exp_pos _
lemma wt_nn (i u:ℕ):0≤wt Q n s i u:=by have := @w0_pos' Q n s; unfold wt; positivity
lemma Lw_nn (hQ:2≤Q) (hc:0≤cap) (t:ℕ × ℕ):0≤Lw Q n d s A cap t :=
  mul_nonneg (LL_nn hQ _ _) (le_min hc (wt_nn _ _))
noncomputable def cellR (Q n d s A:ℕ) (capb wb:ℝ) (i u:ℕ):ℝ :=
  n ^ (2 * i) * A ^ u / (A - d - 1).descFactorial (2 * i + u) *
    min capb (wb * n ^ u / u.factorial / Q ^ (s * (i + u)))
lemma head_le (hQ:2≤Q) (hc:0≤cap) (h1:cap≤capb) (h2:w0 Q n s≤wb) {i u:ℕ}
    (hi:d + 1 + 2 * i + u≤A) :
    Lw Q n d s A cap (i,u)≤n.choose (d + 1) / A.choose (d + 1) * cellR Q n d s A capb wb i u:=by
  have hQ':(2:ℝ)≤Q:=by exact_mod_cast hQ
  rw [cellR,← mul_assoc]
  refine mul_le_mul ((LL_le_Lj (j:=2 * i + 1) (by omega) le_rfl (by omega)).trans ?_)
    (min_le_min h1 (by unfold wt; gcongr)) (le_min hc (wt_nn _ _)) (by positivity)
  rw [Lj,show 2 * i + 2 - (2 * i + 1)=1 by omega,pow_one,div_self (by linarith),one_mul,
    show d + (2 * i + 1)=d + 1 + 2 * i by omega]
  exact star_le hi
noncomputable def farR (Q n d s A r h:ℕ) (wb:ℝ) (m:ℕ):ℝ :=
  Q / (Q - 1) * wb * ((n / h) ^ m / (A - d - 1).descFactorial m +
    (n / h) ^ min (2 * r) (A - d - 1) / (A - d - 1).descFactorial (min (2 * r) (A - d - 1)) +
    if A - d - 1 < 2 * r then
      (Q:ℝ) ^ ((2 - s) * r) * n ^ (A - d - 1) / (Q ^ (A - d - 1) * (A - d - 1).descFactorial (A - d - 1)) else 0)
lemma far_le (hQ:2≤Q) (hc:0≤cap) (h2:w0 Q n s≤wb) (hs:s≤2) (hA:d + 1 + r≤A) (h0:0 < h)
    (hh:h * h≤Q ^ s) (hh':A * h≤Q ^ s) (hAQ:A≤Q) {i u m:ℕ} (hr:i + u≤r)
    (hm:m≤2 * i + u) :
    Lw Q n d s A cap (i,u)≤n.choose (d + 1) / A.choose (d + 1) * farR Q n d s A r h wb m:=by
  have hQ':(2:ℝ)≤Q:=by exact_mod_cast hQ
  have hq:(1:ℝ)≤Q / (Q - 1):=(one_le_div (by linarith)).2 (by linarith)
  have hw:0 < wb:=w0_pos'.trans_le h2
  have h0':(0:ℝ) < h:=by exact_mod_cast h0
  have hf:(1:ℝ)≤u.factorial:=by exact_mod_cast u.factorial_pos
  have hwt:min cap (wt Q n s i u)≤wb * n ^ u / Q ^ (s * (i + u)):=(min_le_right _ _).trans (by
    unfold wt; gcongr; exact (div_le_self (by have := @w0_pos' Q n s; positivity) hf).trans (by gcongr))
  by_cases hi:d + 1 + 2 * i + u≤A
  · refine (head_le hQ hc le_rfl h2 hi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have c:=conv_le (y:=n / h) (by positivity) hm (show _≤min (2 * r) (A - d - 1) by omega) (min_le_right _ _)
    have k:(n:ℝ) ^ (2 * i) * A ^ u * (n ^ u / Q ^ (s * (i + u)))≤(n / h) ^ (2 * i + u):=by
      rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have:n ^ (2 * i) * A ^ u * n ^ u * h ^ (2 * i + u)≤n ^ (2 * i + u) * Q ^ (s * (i + u)) :=
        calc _=n ^ (2 * i + u) * ((h * h) ^ i * (A * h) ^ u):=by ring
          _≤n ^ (2 * i + u) * ((Q ^ s) ^ i * (Q ^ s) ^ u):=by gcongr
          _=_:=by ring
      exact_mod_cast this
    calc cellR Q n d s A cap wb i u
        ≤ n ^ (2 * i) * A ^ u / (A - d - 1).descFactorial (2 * i + u) * (wb * n ^ u / Q ^ (s * (i + u))):=by
          unfold cellR
          gcongr
          exact (min_le_right _ _).trans (by gcongr; exact div_le_self (by positivity) hf)
      _=1 * wb * (n ^ (2 * i) * A ^ u * (n ^ u / Q ^ (s * (i + u))) / (A - d - 1).descFactorial (2 * i + u)):=by
          ring
      _≤_:=by
          unfold farR
          gcongr
          refine le_add_of_le_of_nonneg (le_trans ?_ c) (by positivity)
          gcongr
  · obtain ⟨a,ha⟩ : ∃ a,A=d + 1 + a + u:=⟨A - d - 1 - u,by omega⟩
    obtain ⟨g,hg⟩ : ∃ g,2 * i=a + g:=⟨2 * i - a,by omega⟩
    have hN:A - d - 1=a + u:=by omega
    have l1:LL Q n d A i u≤Q / (Q - 1) * Q ^ g * (n.choose (d + 1) / A.choose (d + 1) *
        (n ^ a * A ^ u / (A - d - 1).descFactorial (a + u))):=by
      refine (LL_le_Lj (j:=a + 1) (by omega) (by omega) (by omega)).trans ?_
      rw [Lj,show 2 * i + 2 - (a + 1)=g + 1 by omega,show d + (a + 1)=d + 1 + a by omega]
      refine mul_le_mul ?_ (star_le ha.ge) (by positivity) (by positivity)
      rw [div_mul_eq_mul_div,pow_succ']
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have k:(Q:ℝ) ^ g * A ^ u / Q ^ (s * (i + u))≤Q ^ ((2 - s) * r) / Q ^ (a + u):=by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have:Q ^ g * A ^ u * Q ^ (a + u)≤Q ^ ((2 - s) * r) * Q ^ (s * (i + u)) :=
        calc _≤Q ^ g * Q ^ u * Q ^ (a + u):=by gcongr
          _≤_:=by
            rw [← pow_add,← pow_add,← pow_add]
            refine Nat.pow_le_pow_right (by omega) ?_
            interval_cases s <;> omega
      exact_mod_cast this
    calc Lw Q n d s A cap (i,u)≤_:=mul_le_mul l1 hwt (le_min hc (wt_nn _ _)) (by positivity)
      _=n.choose (d + 1) / A.choose (d + 1) * (Q / (Q - 1) * wb * (Q ^ g * A ^ u / Q ^ (s * (i + u)) *
          (n ^ (a + u) / (A - d - 1).descFactorial (a + u)))):=by ring
      _≤_:=by
          unfold farR
          rw [if_pos (by omega)]
          gcongr
          refine le_add_of_nonneg_of_le (by positivity) ?_
          rw [hN,show ∀ a b c e:ℝ,a * b / (c * e)=a / c * (b / e) from fun a b c e => by ring]
          gcongr
noncomputable def tailR (Q n d s A r h:ℕ) (wb:ℝ) (m:ℕ):ℝ :=
  if 2 * r < m then 0 else ((r + 1) ^ 2:ℕ) * farR Q n d s A r h wb m
noncomputable def headR (Q n d s A:ℕ) (capb wb:ℝ) (m:ℕ):ℝ :=
  ∑ i∈range m,∑ u∈range (m - 2 * i),cellR Q n d s A capb wb i u
section
variable (hQ:2≤Q) (hc:0≤cap) (h2:w0 Q n s≤wb) (hs:s≤2) (hA:d + 1 + r≤A) (h0:0 < h)
    (hh:h * h≤Q ^ s) (hh':A * h≤Q ^ s) (hAQ:A≤Q)
include hQ hc h2 hs hA h0 hh hh' hAQ
lemma tail_le (m:ℕ) : ∑ t∈types r with m≤2 * t.1 + t.2,Lw Q n d s A cap t ≤
    n.choose (d + 1) / A.choose (d + 1) * tailR Q n d s A r h wb m:=by
  unfold tailR
  split_ifs with hm
  · rw [sum_eq_zero,mul_zero]
    intro t ht
    simp only [types,mem_filter] at ht
    omega
  · refine (sum_le_card_nsmul _ _ _ fun t ht => far_le hQ hc h2 hs hA h0 hh hh' hAQ
      (mem_filter.1 (mem_filter.1 ht).1).2 (mem_filter.1 ht).2).trans ?_
    have p:0≤(n.choose (d + 1):ℝ) / A.choose (d + 1) * farR Q n d s A r h wb m :=
      (Lw_nn hQ hc _).trans (far_le hQ hc h2 hs hA h0 hh hh' hAQ (i:=r) (u:=0) (by omega) (by omega))
    rw [nsmul_eq_mul,mul_left_comm _ ((r + 1) ^ 2:ℕ).cast]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) p
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by simp [sq]))
lemma total_le (h1:cap≤capb) {m:ℕ} (hm:d + m≤A) : ∑ t∈types r,Lw Q n d s A cap t ≤
    n.choose (d + 1) / A.choose (d + 1) * (headR Q n d s A capb wb m + tailR Q n d s A r h wb m):=by
  rw [← sum_filter_not_add_sum_filter _ fun t => m≤2 * t.1 + t.2,mul_add]
  refine add_le_add ?_ (tail_le hQ hc h2 hs hA h0 hh hh' hAQ m)
  rw [headR,sum_sigma',mul_sum]
  calc _ ≤ ∑ t∈((range m).sigma fun i => range (m - 2 * i)).image fun t => (t.1,t.2),Lw Q n d s A cap t:=by
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => Lw_nn hQ hc t
        have:=(mem_filter.1 ht).2
        exact mem_image.2 ⟨⟨t.1,t.2⟩,by simp only [mem_sigma,mem_range]; omega,rfl⟩
    _≤_:=by
        refine (sum_image_le_of_nonneg fun t _ => Lw_nn hQ hc t).trans (sum_le_sum fun t ht => ?_)
        simp only [mem_sigma,mem_range] at ht
        exact head_le hQ hc h1 h2 (by omega)
end
lemma pair_le {f:ℕ × ℕ→ℝ} (hf : ∀ t,0≤f t) {col:ℕ→ℝ} (hc:Monotone col) (h0:0≤col 0)
    {m:ℕ} {Λ τ c₁ c₂:ℝ} (h1 : ∑ t∈types r,f t≤Λ) (h2 : ∑ t∈types r with m≤2 * t.1 + t.2,f t≤τ)
    (h3:col (d + m - 1)≤c₁) (h4:col (d + 2 * r)≤c₂) (ε:ℝ) :
    ∑ t∈types r,∑ t'∈types r,f t * f t' / ε ^ 2 * col (d + t.1 + t'.1) ≤
      (Λ * Λ * c₁ + 2 * Λ * τ * c₂) / ε ^ 2:=by
  set g:=fun t:ℕ × ℕ => if m≤2 * t.1 + t.2 then f t else 0 with hg
  have c1:0≤c₁:=(h0.trans (hc (Nat.zero_le _))).trans h3
  have c2:0≤c₂:=(h0.trans (hc (Nat.zero_le _))).trans h4
  rw [sum_filter] at h2
  have s1:0 ≤ ∑ t∈types r,f t:=sum_nonneg fun t _ => hf t
  have g0 : ∀ t,0≤g t:=fun t => by simp only [hg]; split_ifs; exacts [hf t,le_rfl]
  have s2:0 ≤ ∑ t∈types r,g t:=sum_nonneg fun t _ => g0 t
  calc _ ≤ ∑ t∈types r,∑ t'∈types r,(f t * f t' * c₁ + (g t * f t' + f t * g t') * c₂) / ε ^ 2:=by
        refine sum_le_sum fun t ht => sum_le_sum fun t' ht' => ?_
        have a:=(mem_filter.1 ht).2
        have a':=(mem_filter.1 ht').2
        have p:=mul_nonneg (hf t) (hf t')
        have q1:=mul_nonneg (g0 t) (hf t')
        have q2:=mul_nonneg (hf t) (g0 t')
        have b2:col (d + t.1 + t'.1)≤c₂:=(hc (by omega)).trans h4
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        by_cases b:m≤2 * t.1 + t.2
        · have:g t=f t:=if_pos b
          rw [this] at *
          nlinarith [mul_nonneg p c1,mul_nonneg q2 c2,mul_le_mul_of_nonneg_left b2 p]
        by_cases b':m≤2 * t'.1 + t'.2
        · have:g t'=f t':=if_pos b'
          rw [this] at *
          nlinarith [mul_nonneg p c1,mul_nonneg q1 c2,mul_le_mul_of_nonneg_left b2 p]
        · have b1:col (d + t.1 + t'.1)≤c₁:=(hc (by omega)).trans h3
          nlinarith [mul_nonneg q1 c2,mul_nonneg q2 c2,mul_le_mul_of_nonneg_left b1 p]
    _=((∑ t∈types r,f t) * (∑ t∈types r,f t) * c₁ + 2 * (∑ t∈types r,f t) * (∑ t∈types r,g t) * c₂) / ε ^ 2:=by
        simp only [← sum_div,sum_add_distrib,← sum_mul,← mul_sum]
        ring
    _≤_:=by have:=s1.trans h1; gcongr
lemma split_le {t:ℕ→ℝ} (hA:d + 2≤A) {a b:ℝ} (h1:t (min r (A - d - 2))≤a)
    (h2 : ∀ ν < min r (A - d - 2),t ν≤b) : ∑ ν∈costs d A r,t ν≤a + (min r (A - d - 2):ℕ) * b:=by
  have:costs d A r=range (min r (A - d - 2) + 1):=by
    ext ν; simp only [costs,mem_filter,mem_range]; omega
  rw [this,sum_range_succ,add_comm]
  refine add_le_add h1 ((sum_le_card_nsmul _ _ b fun ν h => h2 ν (mem_range.1 h)).trans ?_)
  simp
lemma w0_le (h:n < Q ^ s):w0 Q n s≤(Q ^ s:ℕ) / (Q ^ s - n:ℕ):=by
  have h':(n:ℝ) < Q ^ s:=by exact_mod_cast h
  have p:(0:ℝ) < Q ^ s:=lt_of_le_of_lt (by positivity) h'
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) ((div_lt_one p).2 h')).trans_eq ?_
  rw [Nat.cast_sub h.le]
  push_cast
  field_simp
end ProjQuotientTest
end
section
open Finset
namespace ProjQuotientTest
open PolyMultLevels (Points force asc ch force_eq asc_eq ch_eq)
lemma dF_eq (N m:ℕ):dF N m=N.descFactorial m:=by
  unfold dF
  split_ifs with h
  · rw [force_eq,asc_eq,← Nat.add_descFactorial_eq_ascFactorial,Nat.sub_add_cancel h]
  · exact (Nat.descFactorial_eq_zero_iff_lt.2 (by omega)).symm
lemma omega_pow {Q n s c:ℕ} (hc:c≠0) {cap:ℝ} (h:0≤cap) :
    omega Q n s c cap ^ c=w0 Q n s / cap / Q ^ (s * c):=by
  rw [omega,div_pow,one_div,Real.rpow_inv_natCast_pow (div_nonneg w0_pos'.le h) hc,← pow_mul]
lemma omega_nn {Q n s c:ℕ} {cap:ℝ} (h:0≤cap):0≤omega Q n s c cap :=
  div_nonneg (Real.rpow_nonneg (div_nonneg w0_pos'.le h) _) (by positivity)
lemma sp1_eq (Q ν:ℕ) (E:ℝ):sp1 Q ν E=(Q / (Q - 1)) ^ 2 * E * Q ^ (2 * ν):=by unfold sp1; ring
lemma pow_ratio {Q:ℕ} (hQ:2≤Q) {a b a' b':ℕ} (h:a + b'≤a' + b) :
    (Q:ℝ) ^ a / Q ^ b≤Q ^ a' / Q ^ b':=by
  have:(2:ℝ)≤Q:=by exact_mod_cast hQ
  rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by linarith) h
lemma sp1_mono {Q s ν ν':ℕ} (hQ:2≤Q) (hs:s≤2) (h:ν≤ν') {E E':ℝ} (h0:0≤E) (hE:E≤E') :
    sp1 Q ν E / Q ^ (s * ν)≤sp1 Q ν' E' / Q ^ (s * ν'):=by
  rw [sp1_eq,sp1_eq,mul_div_assoc,mul_div_assoc]
  have:=h0.trans hE
  have:=pow_ratio hQ (show 2 * ν + s * ν'≤2 * ν' + s * ν by interval_cases s <;> lia)
  gcongr
lemma spFine_mono {Q ℓ κ j ν ν':ℕ} (hQ:2≤Q) (h:ν≤ν') {E E':ℝ} (h0:0≤E) (hE:E≤E') :
    spFine Q ℓ κ j ν E / Q ^ (1 * ν)≤spFine Q ℓ κ j ν' E' / Q ^ (1 * ν'):=by
  have hQ':(2:ℝ)≤Q:=by exact_mod_cast hQ
  have:(0:ℝ)≤Q / (Q - 1):=div_nonneg (by linarith) (by linarith)
  have:=h0.trans hE
  have:=pow_ratio hQ (show max ν (3 * ν + κ + 1 - j) + 1 * ν'≤max ν' (3 * ν' + κ + 1 - j) + 1 * ν by lia)
  rw [spFine,spFine,mul_right_comm _ _ E,mul_right_comm _ _ E',mul_div_assoc,mul_div_assoc]
  gcongr
lemma sp1_nn (Q ν:ℕ) {E:ℝ} (h:0≤E):0≤sp1 Q ν E:=by unfold sp1; positivity
lemma spFine_nn {Q:ℕ} (hQ:2≤Q) (ℓ κ j ν:ℕ) {E:ℝ} (h:0≤E):0≤spFine Q ℓ κ j ν E:=by
  have hQ':(2:ℝ)≤Q:=by exact_mod_cast hQ
  have:(0:ℝ)≤Q / (Q - 1):=div_nonneg (by linarith) (by linarith)
  unfold spFine; positivity
lemma Ecl_le {ℓ tot prod:ℕ} {a:Fin ℓ→ℕ} (h1 : ∑ l,a l≤tot) (h2:prod ≤ ∏ l,a l) (h3:0 < prod)
    (db:ℕ) {t:ℝ} {tq:ℚ} (h0:0≤t) (ht:t≤tq):Ecl a db t≤(Row.ecl ℓ tot prod db tq:ℚ):=by
  have h1' : ∑ l,(a l:ℝ)≤tot:=by exact_mod_cast h1
  have h2':(prod:ℝ) ≤ ∏ l,(a l:ℝ):=by exact_mod_cast h2
  have h3':(0:ℝ) < prod:=by exact_mod_cast h3
  have:=h0.trans ht
  unfold Ecl Row.ecl
  push_cast
  gcongr
lemma Ecl_nn {ℓ:ℕ} (a:Fin ℓ→ℕ) (db:ℕ) {t:ℝ} (h0:0≤t):0≤Ecl a db t:=by
  unfold Ecl; positivity
lemma Ecl_mono' {ℓ:ℕ} (a:Fin ℓ→ℕ) {t:ℝ} (h0:0≤t):Monotone fun db => Ecl a db t:=fun b b' h => by
  unfold Ecl; dsimp only; gcongr
lemma Eone_nn (ℓ c a db:ℕ) {t:ℝ} (h0:0≤t):0≤Eone ℓ c a db t:=by unfold Eone; positivity
lemma Eone_mono' (ℓ c a:ℕ) {t:ℝ} (h0:0≤t):Monotone fun db => Eone ℓ c a db t:=fun b b' h => by
  unfold Eone; dsimp only; gcongr
namespace Row
variable {x:Row}
lemma eone_ge {ℓ a₀ a:ℕ} (h1:a₀≤a) (h3:0 < a₀) (db:ℕ) {t:ℝ} {tq:ℚ} (h0:0≤t) (ht:t≤tq) :
    Eone ℓ x.c a db t≤(x.eone ℓ a₀ db tq:ℚ):=by
  have h3':(0:ℝ) < a₀:=by exact_mod_cast h3
  have hq:0≤tq:=by exact_mod_cast h0.trans ht
  have hd:(0:ℝ) < tq.den:=by exact_mod_cast tq.den_pos
  have e:(tq:ℝ)=(tq.num.natAbs:ℕ) / tq.den:=by
    rw [Rat.cast_def,← Int.cast_natCast tq.num.natAbs,Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq)]
  unfold Eone eone
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_prod,Nat.cast_pow,← card_range ℓ,← prod_const,
    card_range,← prod_div_distrib]
  gcongr with l
  calc _≤((db + x.c * l:ℕ):ℝ) / a₀ + tq:=by gcongr
    _=_:=by
      rw [e]; generalize tq.num.natAbs=z
      push_cast; field_simp
lemma p_cast (m:ℕ):((x.p m:ℚ):ℝ)=(x.Q:ℝ) ^ m:=by simp [p,Q,pow_mul]
lemma s1_cast (ν:ℕ) (E:ℚ):((x.s1 ν E:ℚ):ℝ)=sp1 x.Q ν E:=by simp [s1,sp1,p_cast]
lemma sFine_cast (ℓ κ j ν:ℕ) (E:ℚ):((x.sFine ℓ κ j ν E:ℚ):ℝ)=spFine x.Q ℓ κ j ν E:=by
  simp [sFine,spFine,p_cast,q1]
lemma bin_cast (ν J:ℕ):((x.bin ν J:ℚ):ℝ) =
    x.n.choose (x.d + J) / (x.A - ν - 2).choose (x.A - x.d - J):=by simp [bin,ch_eq]
lemma tail_cast (m:ℕ):((x.tail m:ℚ):ℝ)=tailR x.Q x.n x.d x.s x.A x.r x.h x.wb m:=by
  unfold tail tailR farR far f q1 N
  split_ifs <;> simp [p_cast,dF_eq,div_div,div_pow,add_assoc]
lemma La_cast:((x.La:ℚ):ℝ)=x.n.choose (x.d + 1) / x.A.choose (x.d + 1) *
    (headR x.Q x.n x.d x.s x.A x.capb x.wb x.m₀ + tailR x.Q x.n x.d x.s x.A x.r x.h x.wb x.m₀):=by
  simp [La,B0,ch_eq,tail_cast,headR,cell,cellR,p_cast,dF_eq,N,Nat.descFactorial_self]
structure Pre (x:Row):Prop where
  a:x.d + 1 + x.r≤x.A∧x.d + 2≤x.A∧2≤x.c∧2≤x.c'∧x.n < x.Q ^ x.s∧1≤x.L∧x.s≤2 ∧
    x.h * x.h≤x.Q ^ x.s∧x.A * x.h≤x.Q ^ x.s∧x.A≤x.Q∧x.d + x.m₀≤x.A∧1≤x.ν ∧
    x.ν + 2≤x.J₁∧x.d + x.J₁≤x.A∧x.ν + 1≤x.J₂∧x.d + x.J₂≤x.A
  b:0 < dy x.e₁∧dy x.e₁≤1∧0 < dy x.e₂∧x.om≤1
variable (H:Pre x)
include H
lemma Pre.hQ:2≤x.Q:=by have:=H.a; lia
lemma Pre.w:w0 x.Q x.n x.s≤x.wb:=(w0_le H.a.2.2.2.2.1).trans_eq (by simp only [wb,Rat.cast_div,Rat.cast_natCast])
lemma Pre.e1:(0:ℝ) < dy x.e₁:=by exact_mod_cast H.b.1
lemma Pre.e2:(0:ℝ) < dy x.e₂:=by exact_mod_cast H.b.2.2.1
lemma Pre.c1:dy x.e₁≤x.cap∧x.cap≤w0 x.Q x.n x.s∧x.cap≤x.capb:=by
  have:(dy x.e₁:ℝ)≤w0 x.Q x.n x.s :=
    le_trans (by exact_mod_cast H.b.2.1) (Real.one_le_exp (by positivity))
  unfold cap capb
  split_ifs
  exacts [⟨this,le_rfl,H.w⟩,⟨le_rfl,this,le_rfl⟩]
lemma Pre.c0:0≤x.cap:=H.e1.le.trans H.c1.1
lemma Pre.om:x.ω ^ x.c≤x.om:=by
  rw [ω,omega_pow (by have:=H.a; lia) H.c0,Row.om,Rat.cast_div,p_cast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold cap
  split_ifs
  · simp [w0_pos'.ne']
  · rw [Rat.cast_div]; exact div_le_div_of_nonneg_right H.w H.e1.le
lemma Pre.fits:x.Fits:=by
  obtain ⟨a1,a2,a3,a4,a5,-,-,-,-,-,-,-,b1,b2,b3,b4⟩:=H.a
  refine ⟨a1,a3,a4,a5.le,H.e1,H.e2,H.c1.1,H.c1.2.1,?_,fun ν hν => ?_⟩
  · exact (pow_le_one_iff_of_nonneg (omega_nn H.c0) (by lia)).1 (H.om.trans (by exact_mod_cast H.b.2.2.2))
  · simp only [costs,mem_filter,mem_range] at hν
    unfold j Row.ν at *
    split_ifs <;> lia
lemma Pre.gen {col:ℕ→ℝ} {cq:ℕ→ℚ} (hm:Monotone col) (h0:0≤col 0) (hc : ∀ m,col m≤cq m)
    {j:ℕ→ℕ} {sp:ℕ→ℝ} {sq:ℕ→ℕ→ℚ} (hp : ∀ ν,0≤sp ν) (j1:j x.ν=x.J₁)
    (h1:sp x.ν / x.Q ^ (x.s * x.ν)≤sq x.J₁ x.ν / x.Q ^ (x.s * x.ν))
    (h2 : ∀ ν < x.ν,sp ν / x.Q ^ (x.s * ν)≤sq x.J₂ (x.ν - 1) / x.Q ^ (x.s * (x.ν - 1)) ∧
      (x.n.choose (x.d + j ν):ℝ) / (x.A - ν - 2).choose (x.A - x.d - j ν)≤x.bin (x.ν - 1) x.J₂) :
    epsLongG x.Q x.n x.d x.s x.A x.r (dy x.e₁) (dy x.e₂) x.cap col j sp≤x.all cq sq:=by
  obtain ⟨a1,a2,-,-,-,-,a7,a8,a9,a10,a11,-⟩:=H.a
  have hh:0 < x.h:=Nat.two_pow_pos _
  have e2:=H.e2
  unfold epsLongG all
  push_cast
  refine add_le_add (pair_le (Lw_nn H.hQ H.c0) hm h0 ?_ ?_ (hc _) (hc _) _) (split_le a2 ?_ fun ν hν => ?_)
  · exact La_cast ▸ total_le H.hQ H.c0 H.w a7 a1 hh a8 a9 a10 H.c1.2.2 a11
  · refine (tail_le H.hQ H.c0 H.w a7 a1 hh a8 a9 a10 _).trans_eq ?_
    simp [B0,ch_eq,tail_cast]
  · show sp x.ν / (_ * _ ^ (x.s * x.ν)) * (_ / (x.A - x.ν - 2).choose (x.A - x.d - j x.ν))≤_
    rw [show min x.r (x.A - x.d - 2)=x.ν from rfl,j1,bin_cast,p_cast,mul_comm (dy x.e₂:ℝ),← div_div,← div_div]
    gcongr
  · rw [p_cast,mul_comm (dy x.e₂:ℝ),mul_comm (dy x.e₂:ℝ),← div_div,← div_div]
    have:=hp ν
    exact mul_le_mul (div_le_div_of_nonneg_right (h2 ν hν).1 e2.le) (h2 ν hν).2 (by positivity)
      (div_nonneg (le_trans (by positivity) (h2 ν hν).1) e2.le)
lemma Pre.j2 {ν:ℕ} (h:ν < x.ν):x.j ν=x.J₂:=if_neg h.ne
lemma Pre.binRatio {ν:ℕ} (h:ν < x.ν) :
    (x.n.choose (x.d + x.j ν):ℝ) / (x.A - ν - 2).choose (x.A - x.d - x.j ν)≤x.bin (x.ν - 1) x.J₂:=by
  have:=H.a
  rw [H.j2 h,bin_cast]
  refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.choose_pos (by lia)) ?_
  exact_mod_cast Nat.choose_le_choose _ (by lia)
lemma Pre.first {l:Law} (h:x.first l):x.First l:=by
  have j1:x.j x.ν=x.J₁:=if_pos rfl
  have hs:=H.a.2.2.2.2.2.2.1
  have ω0:0≤x.ω ^ x.c:=pow_nonneg (omega_nn H.c0) _
  have t1 : ∀ w:ℕ,(w:ℝ) / x.Q ^ x.c + x.ω ^ x.c≤(w / x.p x.c + x.om:ℚ):=fun w => by
    push_cast; rw [p_cast]; linarith [H.om]
  have t2 : ∀ w:ℕ,(w:ℝ) / x.Q ^ x.c≤(w / x.p x.c:ℚ):=fun w => by push_cast; rw [p_cast]
  cases l <;> simp only [Row.first,Bool.and_eq_true,decide_eq_true_eq] at h
  case long c₀ =>
    obtain ⟨⟨b1,b2,b3,b4,b6⟩,h⟩:=h
    refine ⟨b1,fun a ha => le_trans ?_ (Rat.cast_le.2 h)⟩
    rw [Rat.cast_add]
    refine add_le_add (le_trans ?_ (H.gen (col:=fun _ => (x.d + 2 * x.r:ℕ) / a + c₀ / x.Q ^ x.c)
      (j:=fun ν => ν + 2) (sp:=fun ν => sp1 x.Q ν (c₀ / x.Q ^ x.c)) monotone_const (by positivity)
      (fun _ => ?_) (fun ν => sp1_nn _ _ (by positivity)) b3.symm ?_ fun ν hν => ⟨?_,?_⟩))
      (by simp [p_cast])
    · rw [epsLong,epsLongG,sq (∑ t∈_,_),sum_mul_sum,mul_sum]
      simp only [sum_div,sum_mul]
      have m : ∀ t,Lw x.Q x.n x.d x.s x.A (dy x.e₁) t≤Lw x.Q x.n x.d x.s x.A x.cap t:=fun t =>
        mul_le_mul_of_nonneg_left (min_le_min_right _ H.c1.1) (LL_nn H.hQ _ _)
      refine add_le_add (sum_le_sum fun t _ => sum_le_sum fun t' _ => mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul (m t) (m t') (Lw_nn H.hQ H.e1.le _) (Lw_nn H.hQ H.c0 _))
          (by positivity)) (by positivity)) (le_of_eq (sum_congr rfl fun ν hν => ?_))
      simp only [costs,mem_filter,mem_range] at hν
      rw [sp1_eq,bb,show x.A - x.d - (ν + 2)=x.A - ν - 2 - x.d by lia,Nat.choose_symm (by lia),
        Nat.sub_sub]
      ring
    · rw [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
      refine add_le_add (div_le_div_of_nonneg_left (by positivity) ?_ ?_) (t2 _)
      · exact_mod_cast Nat.sub_pos_of_lt b6
      · exact_mod_cast (by lia)
    · rw [s1_cast]; exact sp1_mono H.hQ hs le_rfl (by positivity) (t2 _)
    · rw [s1_cast]; exact sp1_mono H.hQ hs (by lia) (by positivity) (t2 _)
    · have:=H.a
      rw [bin_cast,b4,show x.A - x.d - (ν + 2)=x.A - ν - 2 - x.d by lia,Nat.choose_symm (by lia),
        show x.A - x.d - (x.ν + 1)=x.A - (x.ν - 1) - 2 - x.d by lia,Nat.choose_symm (by lia)]
      refine div_le_div₀ (by positivity) (Nat.cast_le.2 ?_) (by exact_mod_cast Nat.choose_pos (by lia))
        (by exact_mod_cast Nat.choose_le_choose _ (by lia))
      have k : ∀ b,x.d + (ν + 2)≤b→b≤x.n / 2→x.n.choose (x.d + (ν + 2))≤x.n.choose b:=by
        intro b hb
        induction b,hb using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ b hb ih => exact fun h => (ih (by lia)).trans (Nat.choose_le_succ_of_lt_half_left (by lia))
      exact k _ (by lia) (by lia)
  case classes ℓ w' tot prod =>
    refine fun a h1 h2 => (H.gen (Ecl_mono' a (by positivity)) (Ecl_nn a _ (by positivity))
      (fun m => Ecl_le h1 h2 h.1 m (by positivity) (t1 _)) (fun ν => sp1_nn _ _ (Ecl_nn a _ (by positivity))) j1 ?_
      fun ν hν => ⟨?_,H.binRatio hν⟩).trans (Rat.cast_le.2 h.2)
    · rw [s1_cast,j1]
      exact sp1_mono H.hQ hs le_rfl (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1 _ (by positivity) (t2 _))
    · rw [s1_cast,H.j2 hν]
      exact sp1_mono H.hQ hs (by lia) (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1 _ (by positivity) (t2 _))
  case unpacked ℓ w' tot prod =>
    refine fun a h1 h2 => (H.gen (Ecl_mono' a (by positivity)) (Ecl_nn a _ (by positivity))
      (fun m => Ecl_le h1 h2 h.1.1 m (by positivity) (t1 _))
      (fun ν => spFine_nn H.hQ _ _ _ _ (Ecl_nn a _ (by positivity))) j1 ?_
      fun ν hν => ⟨?_,H.binRatio hν⟩).trans (Rat.cast_le.2 h.2)
    · rw [sFine_cast,j1,h.1.2]
      exact spFine_mono H.hQ le_rfl (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1.1 _ (by positivity) (t2 _))
    · rw [sFine_cast,H.j2 hν,h.1.2]
      exact spFine_mono H.hQ (by lia) (Ecl_nn a _ (by positivity)) (Ecl_le h1 h2 h.1.1 _ (by positivity) (t2 _))
  case one ℓ w' a₀ =>
    refine fun a h1 => (H.gen (Eone_mono' _ _ a (by positivity)) (Eone_nn _ _ a _ (by positivity))
      (fun m => eone_ge h1 h.1.1 m (by positivity) (t1 _))
      (fun ν => spFine_nn H.hQ _ _ _ _ (Eone_nn _ _ a _ (by positivity))) j1 ?_
      fun ν hν => ⟨?_,H.binRatio hν⟩).trans (Rat.cast_le.2 h.2)
    · rw [sFine_cast,j1,h.1.2]
      exact spFine_mono H.hQ le_rfl (Eone_nn _ _ a _ (by positivity)) (eone_ge h1 h.1.1 _ (by positivity) (t2 _))
    · rw [sFine_cast,H.j2 hν,h.1.2]
      exact spFine_mono H.hQ (by lia) (Eone_nn _ _ a _ (by positivity)) (eone_ge h1 h.1.1 _ (by positivity) (t2 _))
omit H in
theorem sound (h:x.check):x.Holds:=by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩:=h
  have H:Pre x:=⟨h1,h2⟩
  refine ⟨H.fits,H.first h3,le_trans ?_ (Rat.cast_le.2 h4),?_⟩
  · have:=H.w
    simp only [epsG,bb,Rat.cast_add,Rat.cast_div,p_cast,ch_eq,Rat.cast_natCast]
    gcongr
  · rw [Points.q_eq,PolyMultLevels.Fr.val]
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).2 h5
omit H in
theorem sound_all {l:List Row} (h:l.all check) : ∀ x∈l,x.Holds :=
  fun x hx => sound (List.all_eq_true.1 h x hx)
end Row
end ProjQuotientTest
end
