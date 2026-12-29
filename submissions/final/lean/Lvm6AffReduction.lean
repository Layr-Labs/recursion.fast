import Lvm6AffCore
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Free
import Lvm6AffParams
import Mathlib.Algebra.MvPolynomial.Basic
import Lvm6AffFold
import Lvm6AffFactor
import Lvm6AffIncid

-- Lvm6AffPacking.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerPacking.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerPacking
  Packing the lanes of an interleaved word into one word over an extension field: an exceptional
  pair of the lanes is an exceptional pair of the packed word. Candidate for ArkLib.
-/



namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {F L:Type*} [Field F] [Field L] [Algebra F L]
section Proj
noncomputable def proj (φ:L →ₗ[F] F) (Q:L[X]):F[X] :=
  ∑ k∈range (Q.natDegree + 1),C (φ (Q.coeff k)) * X ^ k
@[simp] theorem coeff_proj (φ:L →ₗ[F] F) (Q:L[X]) (k:ℕ) :
    (proj φ Q).coeff k=φ (Q.coeff k):=by
  simp only [proj,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
theorem natDegree_proj_le (φ:L →ₗ[F] F) (Q:L[X]):(proj φ Q).natDegree≤Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_proj,coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk),map_zero]
theorem proj_add (φ:L →ₗ[F] F) (Q Q':L[X]):proj φ (Q + Q')=proj φ Q + proj φ Q':=by
  ext k; simp only [coeff_proj,coeff_add,map_add]
theorem proj_linL_mul (φ:L →ₗ[F] F) (α β:F) (Q:L[X]) :
    proj φ (linL α β * Q)=lin α β * proj φ Q:=by
  ext k
  simp only [coeff_proj,linL,lin,add_mul,coeff_add,coeff_C_mul,mul_assoc]
  rcases k with _ | k
  · simp only [← Algebra.smul_def,mul_coeff_zero,coeff_X_zero,zero_mul,mul_zero,add_zero,
      map_smul,smul_eq_mul,coeff_proj]
  · simp only [coeff_X_mul,← Algebra.smul_def,map_add,map_smul,smul_eq_mul,coeff_proj]
theorem eval_proj (φ:L →ₗ[F] F) (Q:L[X]) (a:F) :
    (proj φ Q).eval a=φ (Q.eval (algebraMap F L a)):=by
  rw [eval_eq_sum_range' (n:=Q.natDegree + 1) (Nat.lt_succ_of_le (natDegree_proj_le φ Q)),
    eval_eq_sum_range,map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_proj,← map_pow,mul_comm (Q.coeff k),← Algebra.smul_def,map_smul,smul_eq_mul,
    mul_comm]
end Proj
section Packing
variable {ι ρ:Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
def packW (b:ρ→L) (w:ρ→ι→F):ι→L:=fun x ↦ ∑ r,algebraMap F L (w r x) * b r
noncomputable def packP (b:ρ→L) (P:ρ→F[X]):L[X] :=
  ∑ r,(P r).map (algebraMap F L) * C (b r)
theorem natDegree_packP_le (b:ρ→L) {d:ℕ} {P:ρ→F[X]} (hP:DegLE d P) :
    (packP b P).natDegree≤d:=by
  refine natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
  exact (natDegree_mul_le).trans (by simpa only [natDegree_map,natDegree_C,add_zero] using hP r)
theorem eval_packP (b:ρ→L) (P:ρ→F[X]) (a:F) :
    (packP b P).eval (algebraMap F L a) = ∑ r,algebraMap F L ((P r).eval a) * b r:=by
  simp only [packP,eval_finsetSum,eval_mul,eval_map,eval₂_at_apply,eval_C]
theorem coeff_packP (b:ρ→L) (P:ρ→F[X]) (k:ℕ) :
    (packP b P).coeff k = ∑ r,algebraMap F L ((P r).coeff k) * b r:=by
  simp only [packP,finsetSum_coeff,coeff_mul_C,coeff_map]
variable (dom:ι ↪ F) (b:ρ→L) (π:L →ₗ[F] (ρ→F))
  (hπ : ∀ c:ρ→F,π (∑ r,algebraMap F L (c r) * b r)=c)
include hπ in
theorem proj_packP (P:ρ→F[X]) (r:ρ) :
    proj ((LinearMap.proj r).comp π) (packP b P)=P r:=by
  ext k
  rw [coeff_proj,coeff_packP]
  exact congrFun (hπ fun s ↦ (P s).coeff k) r
omit [DecidableEq ι] in
include hπ in
theorem excSet_subset_excSetL [Fintype F] (f g:ρ→ι→F) (d A:ℕ) :
    excSet dom f g d A ⊆ excSetL dom (packW b f) (packW b g) d A:=by
  classical
  intro p hp
  obtain ⟨P,hP,hA,hno⟩:=(mem_excSet _ _ _ _ _ _).mp hp
  have hsub:agree dom P (comb dom f g p.1 p.2) ⊆
      agreeL dom (packW b f) (packW b g) (packP b P) p.1 p.2:=by
    intro x hx
    rw [mem_agree] at hx
    rw [mem_agreeL,pt,eval_packP,eval_linL,packW,packW,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [hx r,comb]
    simp only [map_add,map_mul]
    ring
  refine mem_filter.mpr ⟨mem_univ _,packP b P,natDegree_packP_le b hP,
    hA.trans (card_le_card hsub),?_⟩
  rintro ⟨U,V,hU,hV,hPUV,hloss⟩
  apply hno
  let πr:ρ→L →ₗ[F] F:=fun r ↦ (LinearMap.proj r).comp π
  refine ⟨fun r ↦ proj (πr r) U,fun r ↦ proj (πr r) V,fun r ↦ (natDegree_proj_le _ _).trans hU,
    fun r ↦ (natDegree_proj_le _ _).trans hV,fun r ↦ ?_,?_⟩
  · rw [← proj_packP b π hπ P r,hPUV,proj_add,proj_linL_mul]
  · refine le_trans (card_le_card fun x hx ↦ ?_) hloss
    obtain ⟨hx,hbad⟩:=mem_filter.mp hx
    refine mem_filter.mpr ⟨hsub hx,?_⟩
    by_contra hgood
    push Not at hgood
    obtain ⟨r,hr⟩:=hbad
    have hf:π (packW b f x)=fun s ↦ f s x:=hπ fun s ↦ f s x
    have hg:π (packW b g x)=fun s ↦ g s x:=hπ fun s ↦ g s x
    rcases hr with hr | hr
    · apply hr
      rw [eval_proj,← pt,hgood.1]
      exact congrFun hf r
    · apply hr
      rw [eval_proj,← pt,hgood.2]
      exact congrFun hg r
end Packing
theorem exists_packing {ρ:Type*} [Fintype ρ] [Finite F] :
    ∃ (b:ρ→AlgebraicClosure F) (π:AlgebraicClosure F →ₗ[F] (ρ→F)),
      ∀ c:ρ→F,π (∑ r,algebraMap F (AlgebraicClosure F) (c r) * b r)=c:=by
  classical
  set K:=AlgebraicClosure F
  have hinf : ¬ Module.Finite F K:=fun h ↦ by
    have:=h
    have:Finite K:=Module.finite_of_finite F
    exact not_finite K
  obtain ⟨b,hb⟩ : ∃ b:ρ→K,LinearIndependent F b:=by
    have hrank:(Fintype.card ρ:Cardinal)≤Module.rank F K:=by
      by_contra h
      exact hinf (Module.rank_lt_aleph0_iff.mp ((not_le.mp h).trans Cardinal.natCast_lt_aleph0))
    obtain ⟨v,hv⟩:=exists_linearIndependent_of_le_rank hrank
    exact ⟨v ∘ Fintype.equivFin ρ,hv.comp _ (Fintype.equivFin ρ).injective⟩
  let φ:(ρ→F) →ₗ[F] K:=Fintype.linearCombination F b
  have hφ:LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hb
  obtain ⟨π,hπ⟩:=LinearMap.exists_leftInverse_of_injective φ hφ
  refine ⟨b,π,fun c ↦ ?_⟩
  have:=LinearMap.congr_fun hπ c
  simp only [LinearMap.comp_apply,LinearMap.id_apply] at this
  have e:φ c = ∑ r,algebraMap F K (c r) * b r:=by
    simp only [Fintype.linearCombination_apply,Algebra.smul_def,φ]
  rw [← e]
  exact this
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffInterpolation.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerInterpolation.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerInterpolation
  [CWYZ26], Lemma 4.2: an interpolating polynomial `Q(X, Y, Z)` that vanishes along
  every affine line and candidate of high agreement. Candidate for ArkLib.
-/



namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {L:Type*} [Field L]
def idxSet (d A m D:ℕ):Finset (Σ _:ℕ,ℕ × ℕ) :=
  (range (bigM d A m D + 1)).sigma fun j ↦ range (m * A - D - d * j) ×ˢ range (D - j + 1)
def eqSet (d A m D:ℕ):Finset (Σ _:ℕ,ℕ × ℕ) :=
  (range (min (m - 1) (bigM d A m D) + 1)).sigma fun s ↦ range (m - s) ×ˢ range (D - s + 1)
theorem card_idxSet (d A m D:ℕ):(idxSet d A m D).card=unknowns d A m D:=by
  simp only [idxSet,card_sigma,card_product,card_range,unknowns]
theorem card_eqSet (d A m D:ℕ) :
    (eqSet d A m D).card = ∑ s∈range (min (m - 1) (bigM d A m D) + 1),(m - s) * (D - s + 1):=by
  simp only [eqSet,card_sigma,card_product,card_range]
theorem mem_idxSet {d A m D:ℕ} {e:Σ _:ℕ,ℕ × ℕ} (he:e∈idxSet d A m D) :
    e.1≤bigM d A m D∧e.2.1 + d * e.1 < m * A - D∧e.2.2 + e.1≤D:=by
  simp only [idxSet,mem_sigma,mem_range,mem_product] at he
  refine ⟨by omega,by omega,?_⟩
  have:e.1≤D:=(Nat.lt_succ_iff.mp he.1).trans (min_le_left _ _)
  omega
noncomputable def eTerm (x fx gx:L) (s r:ℕ) (e:Σ _:ℕ,ℕ × ℕ):L[X] :=
  C ((e.2.1.choose r:L) * x ^ (e.2.1 - r) * (e.1.choose s:L)) * X ^ e.2.2 *
    (C fx + X * C gx) ^ (e.1 - s)
noncomputable def ePoly {d A m D:ℕ} (c:idxSet d A m D→L) (x fx gx:L) (s r:ℕ):L[X] :=
  ∑ e:idxSet d A m D,C (c e) * eTerm x fx gx s r e
theorem natDegree_eTerm_le {d A m D:ℕ} (x fx gx:L) (s r:ℕ) {e:Σ _:ℕ,ℕ × ℕ}
    (he:e∈idxSet d A m D):(eTerm x fx gx s r e).natDegree≤D - s:=by
  obtain ⟨-,-,hD⟩:=mem_idxSet he
  by_cases hs:s≤e.1
  · unfold eTerm
    refine (natDegree_mul_le).trans ?_
    have h1:(C fx + X * C gx:L[X]).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_C,
          zero_le]) ((natDegree_mul_le).trans (by simp)))
    have h2:=(natDegree_pow_le (p:=(C fx + X * C gx:L[X])) (n:=e.1 - s)).trans
      (Nat.mul_le_mul_left _ h1)
    have h3:(C ((e.2.1.choose r:L) * x ^ (e.2.1 - r) * (e.1.choose s:L)) *
        X ^ e.2.2:L[X]).natDegree≤e.2.2:=(natDegree_C_mul_le _ _).trans (by simp only [
            natDegree_pow,natDegree_X,mul_one,Std.le_refl])
    omega
  · have:(e.1.choose s:L)=0:=by rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    simp only [eTerm,this,mul_zero,map_zero,zero_mul,X_mul_C,natDegree_zero,zero_le]
theorem natDegree_ePoly_le {d A m D:ℕ} (c:idxSet d A m D→L) (x fx gx:L) (s r:ℕ) :
    (ePoly c x fx gx s r).natDegree≤D - s :=
  natDegree_sum_le_of_forall_le _ _ fun e _ ↦
    (natDegree_C_mul_le _ _).trans (natDegree_eTerm_le x fx gx s r e.2)
theorem ePoly_eq_zero_of_lt {d A m D:ℕ} (c:idxSet d A m D→L) (x fx gx:L) {s:ℕ}
    (r:ℕ) (hs:bigM d A m D < s):ePoly c x fx gx s r=0:=by
  refine sum_eq_zero fun e _ ↦ ?_
  have:(e.1.1.choose s:L)=0:=by
    rw [Nat.choose_eq_zero_of_lt (by have:=(mem_idxSet e.2).1; omega),Nat.cast_zero]
  simp only [eTerm,this,mul_zero,map_zero,zero_mul,X_mul_C]
noncomputable def evalSum {d A m D:ℕ} (c:idxSet d A m D→L) (ℓ P:L[X]):L[X] :=
  ∑ e:idxSet d A m D,C (c e) * X ^ e.1.2.1 * ℓ ^ e.1.2.2 * P ^ e.1.1
private theorem add_pow_extend (a b:L[X]) (i R:ℕ) (hR:i < R) :
    (a + b) ^ i = ∑ r∈range R,a ^ r * b ^ (i - r) * (i.choose r:L[X]):=by
  rw [add_pow]
  refine sum_subset (fun r hr ↦ mem_range.mpr ((mem_range.mp hr).trans_le hR)) fun r _ hr ↦ ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa only [mem_range,Order.lt_add_one_iff,not_le] using hr),
      Nat.cast_zero,mul_zero]
theorem evalSum_eq_sum_ePoly {d A m D:ℕ} (c:idxSet d A m D→L) (x fx gx:L) (ℓ P:L[X]) :
    evalSum c ℓ P = ∑ s∈range (bigM d A m D + 1),∑ r∈range (m * A),
      (ePoly c x fx gx s r).comp ℓ * (X - C x) ^ r * (P - (C fx + ℓ * C gx)) ^ s:=by
  set w:=C fx + ℓ * C gx
  have hterm (e:idxSet d A m D):C (c e) * X ^ e.1.2.1 * ℓ ^ e.1.2.2 * P ^ e.1.1 =
      ∑ s∈range (bigM d A m D + 1),∑ r∈range (m * A),
        C (c e) * (eTerm x fx gx s r e.1).comp ℓ * (X - C x) ^ r * (P - w) ^ s:=by
    obtain ⟨hj,hi,-⟩:=mem_idxSet e.2
    have hX:(X:L[X]) ^ e.1.2.1=((X - C x) + C x) ^ e.1.2.1:=by rw [sub_add_cancel]
    have hP:P ^ e.1.1=((P - w) + w) ^ e.1.1:=by rw [sub_add_cancel]
    rw [hX,hP,add_pow_extend _ _ _ (m * A) (by omega),
      add_pow_extend _ _ _ (bigM d A m D + 1) (by omega)]
    simp only [mul_sum,sum_mul]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [eTerm,w,mul_comp,C_comp,X_comp,pow_comp,add_comp,map_mul,map_pow,
      map_natCast,natCast_comp]
    ring
  rw [evalSum,sum_congr rfl fun e _ ↦ hterm e,sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_mul,← sum_mul]
  congr 2
  simp only [ePoly,Polynomial.sum_comp,mul_comp,C_comp]
theorem dvd_evalSum_of_ePoly {d A m D:ℕ} (c:idxSet d A m D→L) (x fx gx:L) (ℓ P:L[X])
    (hE : ∀ s r,r + s < m→ePoly c x fx gx s r=0)
    (hx:P.eval x=fx + ℓ.eval x * gx):(X - C x) ^ m∣evalSum c ℓ P:=by
  rw [evalSum_eq_sum_ePoly c x fx gx]
  refine dvd_sum fun s _ ↦ dvd_sum fun r _ ↦ ?_
  by_cases hrs:r + s < m
  · rw [hE s r hrs]; simp only [zero_comp,zero_mul,dvd_zero]
  · have hroot:X - C x∣P - (C fx + ℓ * C gx):=by
      rw [dvd_iff_isRoot]
      simp only [IsRoot.def,eval_sub,hx,eval_add,eval_C,eval_mul,sub_self]
    have:(X - C x) ^ m∣(X - C x) ^ r * (P - (C fx + ℓ * C gx)) ^ s :=
      (pow_dvd_pow _ (not_lt.mp hrs)).trans (by
        rw [pow_add]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hroot s))
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right this _
theorem natDegree_evalSum_lt {d A m D:ℕ} (hmA:0 < m * A) (c:idxSet d A m D→L)
    (ℓ P:L[X]) (hℓ:ℓ.natDegree≤1) (hP:P.natDegree≤d) :
    (evalSum c ℓ P).natDegree < m * A:=by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=m * A - 1) fun e _ ↦ ?_)
    (by omega)
  obtain ⟨-,hi,hD⟩:=mem_idxSet e.2
  refine (natDegree_mul_le).trans ?_
  have h1:=(natDegree_mul_le (p:=C (c e) * X ^ e.1.2.1) (q:=ℓ ^ e.1.2.2))
  have h2:(C (c e) * X ^ e.1.2.1:L[X]).natDegree≤e.1.2.1 :=
    (natDegree_C_mul_le _ _).trans (by simp only [natDegree_pow,natDegree_X,mul_one,Std.le_refl])
  have h3:=(natDegree_pow_le (p:=ℓ) (n:=e.1.2.2)).trans (Nat.mul_le_mul_left _ hℓ)
  have h4:=(natDegree_pow_le (p:=P) (n:=e.1.1)).trans (Nat.mul_le_mul_left _ hP)
  have:e.1.2.1 + e.1.2.2 + d * e.1.1≤m * A - 1:=by
    have:e.1.1≤D:=by omega
    rw [mul_comm d] at hi ⊢
    omega
  rw [mul_comm e.1.1 d] at h4
  omega
variable {F:Type*} [Field F] [Algebra F L] {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def constraintMap (dom:ι ↪ F) (f g:ι→L) (d A m D:ℕ) :
    (idxSet d A m D→L) →ₗ[L] (ι × eqSet d A m D→L) where
  toFun c q:=(ePoly c (pt dom q.1) (f q.1) (g q.1) q.2.1.1 q.2.1.2.1).coeff q.2.1.2.2
  map_add' c c':=by
    funext q
    simp [ePoly,add_mul,sum_add_distrib,finsetSum_coeff]
  map_smul' a c:=by
    funext q
    simp [ePoly,mul_assoc,mul_sum,finsetSum_coeff]
omit [Fintype ι] [DecidableEq ι] in
theorem evalSum_eq_zero (dom:ι ↪ F) (f g:ι→L) {d A m D:ℕ} (hm:1≤m)
    (c:idxSet d A m D→L) (hc:constraintMap dom f g d A m D c=0) (ℓ P:L[X])
    (hℓ:ℓ.natDegree≤1) (hP:P.natDegree≤d)
    (S:Finset ι) (hS:A≤S.card) (hagree : ∀ x∈S,P.eval (pt dom x)=f x + ℓ.eval (pt dom x) * g x) :
    evalSum c ℓ P=0:=by
  classical
  have hE : ∀ x,∀ s r,r + s < m→ePoly c (pt dom x) (f x) (g x) s r=0:=by
    intro x s r hrs
    by_cases hsM:s≤bigM d A m D
    · refine Polynomial.ext fun k ↦ ?_
      rw [coeff_zero]
      by_cases hk:k≤D - s
      · have hq:(⟨s,(r,k)⟩:Σ _:ℕ,ℕ × ℕ)∈eqSet d A m D:=by
          simp only [eqSet,mem_sigma,mem_range,mem_product]
          refine ⟨?_,by omega,by omega⟩
          have:s≤m - 1:=by omega
          exact Nat.lt_succ_of_le (le_min this hsM)
        have h:=congrFun hc (x,⟨_,hq⟩)
        simp only [constraintMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at h
        exact h
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_ePoly_le c _ _ _ s r).trans_lt
          (by omega))
    · exact ePoly_eq_zero_of_lt c _ _ _ r (by omega)
  by_contra hne
  have hdvd : ∏ x∈S,(X - C (pt dom x)) ^ m∣evalSum c ℓ P:=by
    refine Finset.prod_dvd_of_coprime ?_ fun x hx ↦
      dvd_evalSum_of_ePoly c _ _ _ ℓ P (hE x) (hagree x hx)
    intro x _ y _ hxy
    exact ((pairwise_coprime_X_sub_C (pt_injective dom)) hxy).pow
  have hdeg:=natDegree_le_of_dvd hdvd hne
  rw [natDegree_prod _ _ fun x _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)] at hdeg
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,smul_eq_mul] at hdeg
  have hmA:0 < m * A∨A=0:=by
    rcases Nat.eq_zero_or_pos A with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.mul_pos (by omega) h)
  rcases hmA with hmA | hA0
  · have:=natDegree_evalSum_lt hmA c ℓ P hℓ hP
    have:m * A≤S.card * m:=by rw [mul_comm]; exact Nat.mul_le_mul_right _ hS
    omega
  ·
    apply hne
    refine sum_eq_zero fun e _ ↦ ?_
    have:=(mem_idxSet e.2).2.1
    have h0:m * A - D=0:=by simp only [hA0,mul_zero,zero_tsub]
    omega
omit [DecidableEq ι] in
theorem exists_ne_zero_constraint (dom:ι ↪ F) (f g:ι→L) {d A m D:ℕ}
    (hineq:equations (Fintype.card ι) d A m D < unknowns d A m D) :
    ∃ c:idxSet d A m D→L,c≠0∧constraintMap dom f g d A m D c=0:=by
  have hrank:Module.finrank L (ι × eqSet d A m D→L) <
      Module.finrank L (idxSet d A m D→L):=by
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,card_idxSet,card_eqSet]
    exact hineq
  obtain ⟨c,hc,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=constraintMap dom f g d A m D) hrank)
  exact ⟨c,hne,hc⟩
noncomputable def expo (e:Σ _:ℕ,ℕ × ℕ):Fin 3 →₀ ℕ :=
  Finsupp.single 0 e.2.1 + Finsupp.single 1 e.2.2 + Finsupp.single 2 e.1
@[simp] theorem expo_zero (e:Σ _:ℕ,ℕ × ℕ):expo e 0=e.2.1:=by simp only [expo,
    Fin.isValue,Finsupp.coe_add,Pi.add_apply,Finsupp.single_eq_same,ne_eq,zero_ne_one,
    not_false_eq_true,Finsupp.single_eq_of_ne,add_zero,Fin.reduceEq]
@[simp] theorem expo_one (e:Σ _:ℕ,ℕ × ℕ):expo e 1=e.2.2:=by simp only [expo,Fin.isValue,
    Finsupp.coe_add,Pi.add_apply,ne_eq,one_ne_zero,not_false_eq_true,Finsupp.single_eq_of_ne,
    Finsupp.single_eq_same,zero_add,Fin.reduceEq,add_zero]
@[simp] theorem expo_two (e:Σ _:ℕ,ℕ × ℕ):expo e 2=e.1:=by simp only [expo,Fin.isValue,
    Finsupp.coe_add,Pi.add_apply,ne_eq,Fin.reduceEq,not_false_eq_true,Finsupp.single_eq_of_ne,
    add_zero,Finsupp.single_eq_same,zero_add]
theorem expo_injective:Function.Injective expo:=by
  intro e e' h
  have h0:=congrArg (· 0) h
  have h1:=congrArg (· 1) h
  have h2:=congrArg (· 2) h
  simp only [expo_zero,expo_one,expo_two] at h0 h1 h2
  obtain ⟨j,i,t⟩:=e
  obtain ⟨j',i',t'⟩:=e'
  simp only at h0 h1 h2
  subst h0 h1 h2
  rfl
noncomputable def interpolant {d A m D:ℕ} (c:idxSet d A m D→L):MvPolynomial (Fin 3) L :=
  ∑ e:idxSet d A m D,MvPolynomial.monomial (expo e.1) (c e)
theorem coeff_interpolant {d A m D:ℕ} (c:idxSet d A m D→L) (e:idxSet d A m D) :
    (interpolant c).coeff (expo e.1)=c e:=by
  classical
  rw [interpolant,MvPolynomial.coeff_sum]
  rw [sum_eq_single e (fun e' _ hne ↦ by
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact absurd (Subtype.ext (expo_injective h)) hne
      · rfl) (fun h ↦ absurd (mem_univ e) h)]
  simp only [MvPolynomial.coeff_monomial,↓reduceIte]
theorem interpolant_ne_zero {d A m D:ℕ} {c:idxSet d A m D→L} (hc:c≠0) :
    interpolant c≠0:=by
  intro h
  apply hc
  funext e
  rw [← coeff_interpolant c e,h]
  simp only [AddMonoidAlgebra.coeff_zero,Finsupp.coe_zero,Pi.zero_apply]
theorem aeval_interpolant {d A m D:ℕ} (c:idxSet d A m D→L) (ℓ P:L[X]) :
    MvPolynomial.aeval ![X,ℓ,P] (interpolant c)=evalSum c ℓ P:=by
  rw [interpolant,map_sum,evalSum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.aeval_monomial,expo,Finsupp.prod_add_index' (by simp only [Nat.succ_eq_add_one,
      Nat.reduceAdd,pow_zero,implies_true]) (by simp [pow_add]),
    Finsupp.prod_add_index' (by simp only [Nat.succ_eq_add_one,Nat.reduceAdd,pow_zero,
        implies_true]) (by simp [pow_add]),Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp only [Nat.succ_eq_add_one,Nat.reduceAdd,Fin.isValue,
        Matrix.cons_val_one,Matrix.cons_val_zero,pow_zero]),Finsupp.prod_single_index (by simp)]
  simp only [Polynomial.algebraMap_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Algebra.algebraMap_self,
    RingHom.id_apply]
  ring
theorem support_interpolant {d A m D:ℕ} (c:idxSet d A m D→L) :
    ∀ s∈(interpolant c).support,
      s 1 + s 2≤D∧s 2≤bigM d A m D∧s 0 + s 1 + d * s 2 < m * A:=by
  classical
  intro s hs
  obtain ⟨e,-,he⟩:=mem_biUnion.mp (MvPolynomial.support_sum hs)
  have hse:s=expo e.1:=by
    by_contra hne
    refine (MvPolynomial.mem_support_iff.mp he) ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact absurd h.symm hne
    · rfl
  subst hse
  obtain ⟨hj,hi,hD⟩:=mem_idxSet e.2
  simp only [expo_zero,expo_one,expo_two]
  refine ⟨by omega,hj,?_⟩
  have:e.1.2.2≤D:=by omega
  omega
omit [DecidableEq ι] in
theorem exists_interpolant (dom:ι ↪ F) (f g:ι→L) {d A m D:ℕ} (hm:1≤m)
    (hineq:equations (Fintype.card ι) d A m D < unknowns d A m D) :
    ∃ Q:MvPolynomial (Fin 3) L,Q≠0 ∧
      (∀ s∈Q.support,s 1 + s 2≤D∧s 2≤bigM d A m D∧s 0 + s 1 + d * s 2 < m * A) ∧
      ∀ ℓ P:L[X],ℓ.natDegree≤1→P.natDegree≤d → ∀ S:Finset ι,A≤S.card →
        (∀ x∈S,P.eval (pt dom x)=f x + ℓ.eval (pt dom x) * g x) →
        MvPolynomial.aeval ![X,ℓ,P] Q=0:=by
  obtain ⟨c,hc,hker⟩:=exists_ne_zero_constraint dom f g hineq
  refine ⟨interpolant c,interpolant_ne_zero hc,support_interpolant c,
    fun ℓ P hℓ hP S hS hagree ↦ ?_⟩
  rw [aeval_interpolant]
  exact evalSum_eq_zero dom f g hm c hker ℓ P hℓ hP S hS hagree
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffMca.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerMca.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerMca
  The affine MCA count for interleaved words and the escape count of one affine fold round, at
  admissible interpolation parameters. Candidate for ArkLib.
-/




/-!
# Affine MCA and the fold round, assembled
Annex B of the leanVM specification, `thm:mca-affine` and `lem:fold-list`, in
counting form, over a finite field `F` with `q = |F|`, a domain of `n` points, and words with any
finite number of lanes.
* `card_excSet_le_persistent_add`: the exceptional pairs of the lanes number at most the
  persistent term `jl n B (d + 1) max(q, C(n, 2))` plus the non-persistent exceptional pairs of the
  packed word over any packing field ([CWYZ26], Lemmas 4.4 and 4.5, and the proof of Theorem 5.2).
* `NonpersistentCount L dom d A m D B`: every word pair over `L` has at most
  `D² + 4 d² M² D³ (n/(A - B))²` non-persistent exceptional pairs ([CWYZ26, Lemmas 4.2, 4.3 and
  4.7]); `nonpersistentCount_of_interpolant` derives it, through Lemma 4.2
  (`exists_interpolant`), from `InterpolantCount`, the statement of Lemmas 4.3 and 4.7 for the
  interpolant, proved as `lemma43` (`AffineCombinerLemma43.lean`).
* `card_excSet_le_nAff` (`thm:mca-affine`): under `InterpolantCount` over the algebraic closure,
  at most `nAff q n d A m D B = q² ε_aff` exceptional pairs.
* `card_foldBad_le_nAff` (`lem:fold-list`): the escapes `(α, β)` of a fold round number at most
  `nAff + 2 L q`, that is the Annex's `ε_aff + 2L/|E|` times `q²`.
-/
namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {F:Type*} [Field F] [Fintype F] {ι ρ:Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
theorem card_excSet_le_persistent_add {L:Type*} [Field L] [Algebra F L] (dom:ι ↪ F)
    (b:ρ→L) (π:L →ₗ[F] (ρ→F))
    (hπ : ∀ c:ρ→F,π (∑ r,algebraMap F L (c r) * b r)=c)
    (f g:ρ→ι→F) {d A B:ℕ} (hgap:Fintype.card ι * (d + 1) < B * B) :
    (excSet dom f g d A).card≤nAffPersistent (Fintype.card F) (Fintype.card ι) d B +
      (nonpersSet dom (packW b f) (packW b g) d A B).card:=by
  refine (card_le_card (excSet_subset_excSetL dom b π hπ f g d A)).trans
    ((card_excSetL_le dom _ _ d A B).trans ?_)
  exact Nat.add_le_add_right (card_persSet_le dom _ _ hgap) _
def NonpersistentCount (L:Type*) [Field L] [Algebra F L] (dom:ι ↪ F) (d A m D B:ℕ):Prop :=
  ∀ f g:ι→L,((nonpersSet dom f g d A B).card:ℚ)≤nAffRest (Fintype.card ι) d A m D B
def InterpolantCount (L:Type*) [Field L] [Algebra F L] (dom:ι ↪ F) (d A m D B:ℕ):Prop :=
  ∀ (f g:ι→L) (Q:MvPolynomial (Fin 3) L),Q≠0 →
    (∀ s∈Q.support,s 1 + s 2≤D∧s 2≤bigM d A m D) →
    (∀ α β P,IsExcTriple dom f g d A α β P→MvPolynomial.aeval ![X,linL α β,P] Q=0) →
    ((nonpersSet dom f g d A B).card:ℚ)≤nAffRest (Fintype.card ι) d A m D B
omit [DecidableEq ι] in
theorem nonpersistentCount_of_interpolant {L:Type*} [Field L] [Algebra F L] (dom:ι ↪ F)
    {d A m D B:ℕ} (hadm:Admissible (Fintype.card ι) d A m D B)
    (hQ:InterpolantCount L dom d A m D B):NonpersistentCount L dom d A m D B:=by
  intro f g
  obtain ⟨Q,hQ0,hsupp,hvan⟩:=exists_interpolant dom f g hadm.2.2.1 hadm.2.2.2.2.1
  refine hQ f g Q hQ0 (fun s hs ↦ ⟨(hsupp s hs).1,(hsupp s hs).2.1⟩) fun α β P hP ↦ ?_
  exact hvan (linL α β) P (natDegree_linL_le α β) hP.1 _ hP.2.1 fun x hx ↦
    (mem_agreeL dom f g P α β x).mp hx
theorem card_excSet_le_nAff (dom:ι ↪ F) {d A m D B:ℕ}
    (hadm:Admissible (Fintype.card ι) d A m D B)
    (hN:InterpolantCount (AlgebraicClosure F) dom d A m D B) (f g:ρ→ι→F) :
    ((excSet dom f g d A).card:ℚ)≤nAff (Fintype.card F) (Fintype.card ι) d A m D B:=by
  obtain ⟨b,π,hπ⟩:=exists_packing (F:=F) (ρ:=ρ)
  have hN:=nonpersistentCount_of_interpolant dom hadm hN
  have h:=card_excSet_le_persistent_add dom b π hπ f g (d:=d) (A:=A) hadm.2.2.2.2.2.2.2
  unfold nAff
  calc ((excSet dom f g d A).card:ℚ)
      ≤ (nAffPersistent (Fintype.card F) (Fintype.card ι) d B:ℚ) +
          ((nonpersSet dom (packW b f) (packW b g) d A B).card:ℚ):=by exact_mod_cast h
    _≤_:=by gcongr; exact hN _ _
theorem card_foldBad_le_nAff [DecidableEq F] (dom:ι ↪ F) (f g:ρ→ι→F) {d A m D B:ℕ}
    (hgap:Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm:Admissible (Fintype.card ι) d A m D B)
    (hN:InterpolantCount (AlgebraicClosure F) dom d A m D B)
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c:F)
    (hviol : ∀ p∈pairList dom f g (A - 1) d,Λ₀ p.1 + Λ₁ p.2≠c) (u₀ v c₀ c₁:F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card:ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ):=by
  have h:=card_foldBad_le dom f g hgap Λ₀ Λ₁ c hviol u₀ v c₀ c₁
  have hmca:=card_excSet_le_nAff dom hadm hN g f
  calc ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card:ℚ)
      ≤ ((excSet dom g f d A).card:ℚ) +
          2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ):=by exact_mod_cast h
    _≤_:=by gcongr
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffFactorCount.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFactorCount.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; imports `Lvm6AffIncid`; new section `Surface` (`chartA_zero_eq_aeval`,
-- `chartA_zero_one_eq_pderiv`, `chartA_zero_zero_support`); in the proof of `card_factorPairs_le` (statement
-- unchanged) the incidence step uses `Incid.card_le_of_cuts_of_rigid`, with two-point rigidity from
-- `persistent_of_two_points`, instead of ArkLib's `MvPolynomial.card_le_of_agreement_off_excluded_of_hypersurface`
-- and `finite_principalOpen_iff_natDegree_affineHilbertPolynomial_eq_zero`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerFactorCount
  The count of non-persistent pairs on one factor of the interpolant, `[CWYZ26]`,
  Claims 4.8 and 4.9: at most `4 d² e² h³ (n / (A - B))²`. Candidate for ArkLib.
-/


namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial Polynomial.UniversalHenselNumerator
section
section Persist
variable {F L:Type*} [Field F] [Field L] [Algebra F L] {ι:Type*}
  (dom:ι ↪ F) (f g:ι→L) (R:MvPolynomial (Fin 3) L) (e d h:ℕ)
  {k:Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k] [IsScalarTower L (RatFunc L) k]
theorem aeval_chartCut_chartPoint {p κ:ℕ} [Fact p.Prime] [CharP k p] (he:e=p ^ κ)
    (hR : ∀ m∈R.support,m 1 + m 2≤h) (hh:1≤h) {α β:F} {α' β':L} {P:L[X]}
    (hP:P.natDegree≤d) (hα:α' ^ e=algebraMap F L α) (hβ:β' ^ e=algebraMap F L β)
    (hroot:MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R=0)
    (hs:MvPolynomial.aeval (chartPoint (k:=k) e α' β' P) (chartA R 0 1)≠0) (x:ι) :
    MvPolynomial.aeval (chartPoint (k:=k) e α' β' P) (chartCut dom f g R e d h x) =
      MvPolynomial.aeval (chartPoint (k:=k) e α' β' P) (chartA R 0 1) ^ (2 * e * d - 1) *
        algebraMap L k (P.eval (pt dom x) - f x - (linL α β).eval (pt dom x) * g x):=by
  have he1:1≤e:=by
    rw [he]; exact Nat.one_le_pow _ _ (Fact.out:p.Prime).pos
  rw [aeval_chartCut dom f g R e d h _ hs he1,hatP_eq R e d h he hR hh hP hroot hs]
  congr 1
  have ha:(chartPoint (k:=k) e α' β' P 0 - chartPoint (k:=k) e α' β' P 1 *
      algebraMap (RatFunc L) k RatFunc.X) ^ e=algebraMap L k (algebraMap F L α):=by
    have h0:chartPoint (k:=k) e α' β' P 0 - chartPoint (k:=k) e α' β' P 1 *
        algebraMap (RatFunc L) k RatFunc.X=algebraMap L k α':=by simp only [chartPoint,
            eval_map_algebraMap,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
            add_sub_cancel_right]
    rw [h0,← map_pow,hα]
  have hb:chartPoint (k:=k) e α' β' P 1 ^ e=algebraMap L k (algebraMap F L β):=by
    rw [show chartPoint (k:=k) e α' β' P 1=algebraMap L k β' by simp only [chartPoint,
        eval_map_algebraMap,Fin.isValue,Matrix.cons_val_one,Matrix.cons_val_zero],← map_pow,
      hβ]
  rw [ha,hb]
  simp only [eval_map_algebraMap,aeval_algebraMap_apply_eq_algebraMap_eval,eval_linL,map_sub,
      map_mul,map_add,Polynomial.eval_map_algebraMap]
omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
theorem natDegree_hatP_le (z:Fin 3→k):(hatP R e d h z).natDegree≤d:=by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  rw [natDegree_X_sub_C,mul_one]
  exact (mem_Icc.mp hj).2
omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
theorem eval_hatP_center (z:Fin 3→k) :
    (hatP R e d h z).eval (algebraMap (RatFunc L) k RatFunc.X ^ e)=z 2:=by
  rw [hatP,eval_add,eval_C,eval_finsetSum,add_eq_left]
  refine sum_eq_zero fun j hj ↦ ?_
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self]
  rw [zero_pow (by have:=(mem_Icc.mp hj).1; omega),mul_zero]
theorem persistent_of_two_points [Fintype ι] [DecidableEq ι] {p κ:ℕ} [Fact p.Prime] [CharP k p]
    (he:e=p ^ κ) (hR : ∀ m∈R.support,m 1 + m 2≤h) (hh:1≤h) {B:ℕ} (hdB:d + 1 < B)
    {α β:F} {α' β':L} {P:L[X]} (hP:P.natDegree≤d)
    (hα:α' ^ e=algebraMap F L α) (hβ:β' ^ e=algebraMap F L β)
    (hroot:MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R=0)
    (hs0:MvPolynomial.aeval (chartPoint (k:=k) e α' β' P) (chartA R 0 1)≠0)
    (z₁:Fin 3→k) (hs1:MvPolynomial.aeval z₁ (chartA R 0 1)≠0)
    (hne:z₁≠chartPoint (k:=k) e α' β' P) (Cs:Finset ι) (hC:B + 1≤Cs.card)
    (hcut0 : ∀ x∈Cs,MvPolynomial.aeval (chartPoint (k:=k) e α' β' P)
      (chartCut dom f g R e d h x)=0)
    (hcut1 : ∀ x∈Cs,MvPolynomial.aeval z₁ (chartCut dom f g R e d h x)=0) :
    IsPersistent dom f g d B α β P:=by
  classical
  set z₀:=chartPoint (k:=k) e α' β' P with hz₀
  set T:=algebraMap (RatFunc L) k RatFunc.X
  have he1:1≤e:=by rw [he]; exact Nat.one_le_pow _ _ (Fact.out:p.Prime).pos
  have hΦ : ∀ z:Fin 3→k,MvPolynomial.aeval z (chartA R 0 1)≠0 →
      (∀ x∈Cs,MvPolynomial.aeval z (chartCut dom f g R e d h x)=0) →
      ∀ x∈Cs,(hatP R e d h z).eval (algebraMap L k (pt dom x)) =
        algebraMap L k (f x) + ((z 0 - z 1 * T) ^ e + z 1 ^ e * algebraMap L k (pt dom x)) *
          algebraMap L k (g x):=by
    intro z hz hcut x hx
    have:=hcut x hx
    rw [aeval_chartCut dom f g R e d h z hz he1] at this
    have:=(mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hz)
    linear_combination this
  have h0:=hΦ z₀ hs0 hcut0
  have h1:=hΦ z₁ hs1 hcut1
  have hagree:Cs ⊆ agreeL dom f g P α β:=by
    intro x hx
    have:=hcut0 x hx
    rw [aeval_chartCut_chartPoint dom f g R e d h he hR hh hP hα hβ hroot hs0] at this
    have:=(map_eq_zero_iff _ (algebraMap L k).injective).mp
      ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs0))
    rw [mem_agreeL]
    linear_combination this
  have hfrob : ∀ u v:k,u ^ e=v ^ e→u=v:=by
    intro u v huv
    have:(u - v) ^ e=0:=by rw [he,sub_pow_char_pow,← he,huv,sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp this)
  set Δa:=(z₁ 0 - z₁ 1 * T) ^ e - (z₀ 0 - z₀ 1 * T) ^ e
  set Δb:=z₁ 1 ^ e - z₀ 1 ^ e
  set ΔP:=hatP R e d h z₁ - hatP R e d h z₀
  have hΔ : ¬ (Δa=0∧Δb=0∧ΔP=0):=by
    rintro ⟨ha,hb,hP'⟩
    apply hne
    have e1:z₁ 1=z₀ 1:=hfrob _ _ (sub_eq_zero.mp hb)
    have e0:z₁ 0=z₀ 0:=by
      have:=hfrob _ _ (sub_eq_zero.mp ha)
      rw [e1] at this
      exact sub_left_injective this
    have e2:z₁ 2=z₀ 2:=by
      rw [← eval_hatP_center R e d h z₁,← eval_hatP_center R e d h z₀,sub_eq_zero.mp hP']
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hΔdeg:ΔP.natDegree≤d :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_hatP_le R e d h _) (natDegree_hatP_le R e d h _))
  have hΔeq : ∀ x∈Cs,ΔP.eval (algebraMap L k (pt dom x)) =
      (Δa + Δb * algebraMap L k (pt dom x)) * algebraMap L k (g x):=by
    intro x hx
    simp only [ΔP,eval_sub,h0 x hx,h1 x hx,Δa,Δb]
    ring
  let M:Matrix Cs (Fin 2 ⊕ Fin (d + 1)) L:=Matrix.of fun x ↦
    Sum.elim ![-g x,-(g x * pt dom x)] fun i ↦ pt dom x ^ (i:ℕ)
  let v:Fin 2 ⊕ Fin (d + 1)→k:=Sum.elim ![Δa,Δb] fun i ↦ ΔP.coeff i
  have hevalΔ : ∀ y:k,ΔP.eval y = ∑ i:Fin (d + 1),ΔP.coeff i * y ^ (i:ℕ):=by
    intro y
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hΔdeg),Fin.sum_univ_eq_sum_range
      (fun i ↦ ΔP.coeff i * y ^ i)]
  have hMv:(M.map (algebraMap L k)).mulVec v=0:=by
    funext x
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,Fintype.sum_sum_type,
      Fin.sum_univ_two,M,v,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,
      Matrix.cons_val_one,map_neg,map_mul,map_pow,Pi.zero_apply]
    have:=hΔeq x x.2
    rw [hevalΔ] at this
    have hsum : ∑ i:Fin (d + 1),algebraMap L k (pt dom x) ^ (i:ℕ) * ΔP.coeff i =
        ∑ i:Fin (d + 1),ΔP.coeff i * algebraMap L k (pt dom x) ^ (i:ℕ) :=
      sum_congr rfl fun i _ ↦ mul_comm _ _
    linear_combination this + hsum
  have hv:v≠0:=by
    intro hv0
    apply hΔ
    have ha:Δa=0:=by simpa only [Fin.isValue,Sum.elim_inl,Matrix.cons_val_zero,
        Pi.zero_apply,v] using congrFun hv0 (Sum.inl 0)
    have hb:Δb=0:=by simpa only [Fin.isValue,Sum.elim_inl,Matrix.cons_val_one,
        Matrix.cons_val_fin_one,Pi.zero_apply,v] using congrFun hv0 (Sum.inl 1)
    refine ⟨ha,hb,Polynomial.ext fun i ↦ ?_⟩
    rw [coeff_zero]
    by_cases hi:i≤d
    · simpa only [Sum.elim_inr,Pi.zero_apply,v] using congrFun hv0 (Sum.inr ⟨i,
        Nat.lt_succ_of_le hi⟩)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨w,hw,hMw⟩:=exists_ne_zero_mulVec_of_map M v hv hMv
  set Lp:L[X]:=C (w (Sum.inl 0)) + C (w (Sum.inl 1)) * X
  set H:L[X] := ∑ i:Fin (d + 1),C (w (Sum.inr i)) * X ^ (i:ℕ)
  have hHdeg:H.natDegree≤d:=natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (by simpa only [natDegree_pow,natDegree_X,
        mul_one] using Nat.lt_succ_iff.mp i.2)
  have hLdeg:Lp.natDegree≤1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hHeq : ∀ x∈Cs,H.eval (pt dom x)=g x * Lp.eval (pt dom x):=by
    intro x hx
    have:=congrFun hMw ⟨x,hx⟩
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,M,
      Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,
      Pi.zero_apply] at this
    simp only [H,Lp,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_add]
    have hsum : ∑ i:Fin (d + 1),w (Sum.inr i) * pt dom x ^ (i:ℕ) =
        ∑ i:Fin (d + 1),pt dom x ^ (i:ℕ) * w (Sum.inr i) :=
      sum_congr rfl fun i _ ↦ mul_comm _ _
    linear_combination this + hsum
  have hLp:Lp≠0:=by
    intro hL0
    apply hw
    have hw0:w (Sum.inl 0)=0:=by
      simpa only [Fin.isValue,coeff_add,coeff_C_zero,mul_coeff_zero,coeff_X_zero,mul_zero,
        add_zero,coeff_zero,Lp] using congrArg (AddMonoidAlgebra.coeff · 0) hL0
    have hw1:w (Sum.inl 1)=0:=by
      simpa only [Fin.isValue,coeff_add,coeff_C_succ,coeff_mul_X,coeff_C_zero,zero_add,
        coeff_zero,Lp] using congrArg (AddMonoidAlgebra.coeff · 1) hL0
    have hH0:H=0:=by
      by_contra hH
      have:=card_le_natDegree_of_eval_eq_zero (pt_injective dom) hH Cs fun x hx ↦ by
        rw [hHeq x hx,hL0,eval_zero,mul_zero]
      omega
    funext c
    rcases c with c | i
    · fin_cases c
      · exact hw0
      · exact hw1
    · have:=congrArg (AddMonoidAlgebra.coeff · (i:ℕ)) hH0
      simp only [H,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at this
      rw [sum_eq_single i (fun j _ hji ↦ by
        simp only [ite_eq_right_iff]
        exact fun h ↦ absurd (Fin.ext h.symm) hji) (by simp)] at this
      simpa only [Pi.zero_apply,↓reduceIte] using this
  refine ⟨Cs.filter fun x ↦ Lp.eval (pt dom x)≠0,H,Lp,(filter_subset _ _).trans hagree,?_,
    hHdeg,hLp,hLdeg,fun x hx ↦ ?_⟩
  · have hroots:=card_le_natDegree_of_eval_eq_zero (pt_injective dom) hLp
      (Cs.filter fun x ↦ Lp.eval (pt dom x)=0) fun x hx ↦ (mem_filter.mp hx).2
    have hsplit:(Cs.filter fun x ↦ Lp.eval (pt dom x)=0).card +
        (Cs.filter fun x ↦ Lp.eval (pt dom x)≠0).card=Cs.card :=
      card_filter_add_card_filter_not _
    omega
  · obtain ⟨hxC,hx0⟩:=mem_filter.mp hx
    exact ⟨hx0,hHeq x hxC⟩
end Persist
/-! ## The surface of the chart (lvm2)
Added for lvm2: the facts that `card_factorPairs_le` needs to apply `Incid.card_le_of_cuts_of_rigid`
in place of ArkLib's `card_le_of_agreement_off_excluded_of_hypersurface`. The surface
`A_{0,0} = R(T₀, Y, Z)` does not involve `V`, and the separant is its `Z`-derivative. -/
section Surface
variable {L:Type*} [Field L]
theorem chartA_zero_eq_aeval (R:MvPolynomial (Fin 3) L) :
    chartA R 0 0=MvPolynomial.aeval
        ![MvPolynomial.C RatFunc.X,MvPolynomial.X 0,MvPolynomial.X 2] R ∧
      chartA R 0 1=MvPolynomial.aeval
        ![MvPolynomial.C RatFunc.X,MvPolynomial.X 0,MvPolynomial.X 2] (MvPolynomial.pderiv 2 R):=by
  set c:Fin 3→ChartRing L :=
    ![MvPolynomial.C RatFunc.X,MvPolynomial.X 0,MvPolynomial.X 2]
  have hW:(chartRs R).map (evalRingHom 0)=MvPolynomial.aeval ![C (c 0),C (c 1),C (c 2) + X] R:=by
    rw [chartRs,← coe_mapRingHom]
    refine map_aeval_eq (S:=(ChartRing L)[X][X]) (S':=(ChartRing L)[X])
      (mapRingHom (evalRingHom (0:ChartRing L))) (fun a ↦ ?_) _ _ (fun i ↦ ?_) R
    · simp only [Polynomial.algebraMap_apply,MvPolynomial.algebraMap_apply,
        RatFunc.algebraMap_eq_C,coe_mapRingHom,map_C,coe_evalRingHom,eval_C]
    · fin_cases i <;> simp only [chartSubst,RingHom.map_add,Fin.isValue,RingHom.map_mul,
        Fin.zero_eta,
        Matrix.cons_val_zero,coe_mapRingHom,map_C,coe_evalRingHom,eval_C,
        eval_X,RingHom.map_zero,add_zero,Nat.succ_eq_add_one,Nat.reduceAdd,Matrix.cons_val_one,
        Matrix.cons_val,c,Fin.mk_one,mul_zero,Fin.reduceFinMk,map_X]
  have hcoeff (b:ℕ):((chartRs R).map (evalRingHom 0)).coeff b=chartA R 0 b:=by
    simp only [coeff_map,coe_evalRingHom,← coeff_zero_eq_eval_zero,chartA]
  have hc:=coeff_aeval_add_X R c
  rw [← hW,hcoeff,hcoeff] at hc
  exact hc
theorem chartA_zero_one_eq_pderiv (R:MvPolynomial (Fin 3) L) :
    chartA R 0 1=MvPolynomial.pderiv 2 (chartA R 0 0):=by
  rw [(chartA_zero_eq_aeval R).1,(chartA_zero_eq_aeval R).2]
  induction R using MvPolynomial.induction_on with
  | C a => simp only [Nat.succ_eq_add_one,Nat.reduceAdd,Fin.isValue,MvPolynomial.derivation_C,
      map_zero,MvPolynomial.algHom_C,MvPolynomial.algebraMap_apply,RatFunc.algebraMap_eq_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,MvPolynomial.aeval_X,← hp]
    fin_cases i <;> simp only [Nat.succ_eq_add_one,Nat.reduceAdd,Fin.isValue,Fin.zero_eta,
        MvPolynomial.pderiv_X,ne_eq,Fin.reduceEq,not_false_eq_true,Pi.single_eq_of_ne,map_zero,
        mul_zero,Matrix.cons_val_zero,zero_add,MvPolynomial.derivation_C,Fin.mk_one,
        Matrix.cons_val_one,Fin.reduceFinMk,Pi.single_eq_same,map_one,mul_one,Matrix.cons_val]
theorem chartA_zero_zero_support (R:MvPolynomial (Fin 3) L) :
    ∀ m∈(chartA R 0 0).support,m 1=0:=by
  classical
  rw [(chartA_zero_eq_aeval R).1]
  set P:ChartRing L→Prop:=fun q ↦ ∀ m∈q.support,m 1=0
  have hmul : ∀ p q:ChartRing L,P p→P q→P (p * q):=by
    intro p q hp hq m hm
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
    simp only [Fin.isValue,Finsupp.coe_add,Pi.add_apply,hp a ha,hq b hb,add_zero]
  have hX : ∀ j:Fin 3,j≠1→P (MvPolynomial.X j):=by
    intro j hj m hm
    rw [MvPolynomial.support_X,Finset.mem_singleton] at hm
    simp only [hm,Fin.isValue,ne_eq,hj,not_false_eq_true,Finsupp.single_eq_of_ne']
  have hC : ∀ a,P (MvPolynomial.C a):=by
    intro a m hm
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_C] at hm
    split_ifs at hm with h0
    · rw [← h0,Finsupp.zero_apply]
    · exact absurd rfl hm
  induction R using MvPolynomial.induction_on with
  | C a => simp only [Nat.succ_eq_add_one,Nat.reduceAdd,Fin.isValue,MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_apply,RatFunc.algebraMap_eq_C,MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_C,ne_eq,ite_eq_right_iff,map_eq_zero,not_imp,and_imp,forall_eq',
      Finsupp.coe_zero,Pi.zero_apply,implies_true]
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.aeval_X]
    refine hmul _ _ hp ?_
    fin_cases i
    · exact hC _
    · exact hX 0 (by decide)
    · exact hX 2 (by decide)
end Surface
section Count
variable {F L:Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {ι:Type*} [Fintype ι]
  [DecidableEq ι] (dom:ι ↪ F) (f g:ι→L) (R:MvPolynomial (Fin 3) L) (e d h:ℕ)
open Classical in
noncomputable def factorPairs (A B:ℕ):Finset (F × F) :=
  univ.filter fun ab ↦ ∃ (P:L[X]) (α' β':L),P.natDegree≤d ∧
    A≤(agreeL dom f g P ab.1 ab.2).card ∧ ¬ IsPersistent dom f g d B ab.1 ab.2 P ∧
    α' ^ e=algebraMap F L ab.1∧β' ^ e=algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R=0 ∧
    MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] (MvPolynomial.pderiv 2 R)≠0
theorem card_factorPairs_le {A B p κ:ℕ} [Fact p.Prime] [CharP L p] (he:e=p ^ κ)
    (hR : ∀ m∈R.support,m 1 + m 2≤h) (hd:1≤d) (hh:1≤h) (hdB:d + 1 < B)
    (hBA:B < A) (hAn:A≤Fintype.card ι) :
    ((factorPairs dom f g R e d A B).card:ℚ) ≤
      h * (((Fintype.card ι * (2 * e * d * h):ℕ):ℚ) / ((A - B:ℕ):ℚ)) ^ 2:=by
  classical
  set K:=AlgebraicClosure (RatFunc L)
  have:CharP (RatFunc L) p :=
    charP_of_injective_algebraMap (algebraMap L (RatFunc L)).injective p
  have:CharP K p:=charP_of_injective_algebraMap (algebraMap (RatFunc L) K).injective p
  have he1:1≤e:=by rw [he]; exact Nat.one_le_pow _ _ (Fact.out:p.Prime).pos
  set S:=factorPairs dom f g R e d A B
  have hex : ∀ ab∈S,∃ (P:L[X]) (α' β':L),P.natDegree≤d ∧
      A≤(agreeL dom f g P ab.1 ab.2).card ∧ ¬ IsPersistent dom f g d B ab.1 ab.2 P ∧
      α' ^ e=algebraMap F L ab.1∧β' ^ e=algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R=0 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] (MvPolynomial.pderiv 2 R)≠0 :=
    fun ab hab ↦ (mem_filter.mp hab).2
  choose! P α' β' hPd hPA hPnp hα hβ hroot hsimple using hex
  let pt0:F × F→(Fin 3→K):=fun ab ↦ chartPoint (k:=K) e (α' ab) (β' ab) (P ab)
  have hinj:Set.InjOn pt0 S:=by
    intro ab hab ab' hab' heq
    have h1:algebraMap L K (β' ab)=algebraMap L K (β' ab'):=by
      exact congrFun heq 1
    have h0:=congrFun heq 0
    simp only [pt0,chartPoint,Matrix.cons_val_zero] at h0
    rw [h1] at h0
    have hβ':=(algebraMap L K).injective h1
    have hα':=(algebraMap L K).injective (add_right_cancel h0)
    have e2:ab.2=ab'.2:=(algebraMap F L).injective (by rw [← hβ ab hab,← hβ ab' hab',hβ'])
    have e1:ab.1=ab'.1:=(algebraMap F L).injective (by rw [← hα ab hab,← hα ab' hab',hα'])
    exact Prod.ext e1 e2
  have hcard:S.card=(S.image pt0).card:=(card_image_of_injOn hinj).symm
  rcases S.eq_empty_or_nonempty with hS0 | ⟨ab₀,hab₀⟩
  · rw [hS0,card_empty,Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hs00:MvPolynomial.aeval (pt0 ab₀) (chartA R 0 1)≠0 :=
    aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab₀ hab₀)
  have hsep:chartA R 0 1≠0:=fun h0 ↦ hs00 (by rw [h0,map_zero])
  have hg0:chartA R 0 0≠0:=fun h0 ↦ hsep (chartA_zero_one_eq_zero R h0)
  set ι':=algebraMap (RatFunc L) K
  set gk:=MvPolynomial.map ι' (chartA R 0 0)
  set sk:=MvPolynomial.map ι' (chartA R 0 1)
  let cutk:ι→MvPolynomial (Fin 3) K:=fun x ↦ MvPolynomial.map ι' (chartCut dom f g R e d h x)
  have hmapinj:Function.Injective (MvPolynomial.map (σ:=Fin 3) ι') :=
    MvPolynomial.map_injective _ ι'.injective
  have hgk:gk≠0:=fun h0 ↦ hg0 (hmapinj (by rw [map_zero]; exact h0))
  have hdegmap (q:ChartRing L):(MvPolynomial.map ι' q).totalDegree≤q.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have hv:gk.totalDegree≤h :=
    (hdegmap _).trans (by have:=chartA_totalDegree_le R hR 0 0 (Nat.zero_le h); omega)
  have hdeg : ∀ x,(cutk x).totalDegree≤2 * e * d * h:=fun x ↦
    (hdegmap _).trans (totalDegree_chartCut_le dom f g e d hR hd he1 hh x)
  have haeval (z:Fin 3→K) (q:ChartRing L) :
      MvPolynomial.aeval z (MvPolynomial.map ι' q)=MvPolynomial.aeval z q :=
    MvPolynomial.aeval_map_algebraMap K z q
  have hon : ∀ ab∈S,MvPolynomial.aeval (pt0 ab) gk=0∧MvPolynomial.aeval (pt0 ab) sk≠0:=by
    intro ab hab
    rw [haeval,haeval]
    exact ⟨aeval_chartA_zero_chartPoint R e (hroot ab hab),
      aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab hab)⟩
  have hcut0 : ∀ ab∈S,∀ x∈agreeL dom f g (P ab) ab.1 ab.2,
      MvPolynomial.aeval (pt0 ab) (cutk x)=0:=by
    intro ab hab x hx
    simp only [cutk]
    rw [haeval,aeval_chartCut_chartPoint dom f g R e d h he hR hh (hPd ab hab) (hα ab hab)
      (hβ ab hab) (hroot ab hab) (aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab hab))]
    rw [(mem_agreeL dom f g _ _ _ x).mp hx,eval_linL]
    simp only [add_sub_cancel_left,sub_self,map_zero,mul_zero]
  have hV : ∀ m∈gk.support,m 1=0:=fun m hm ↦
    chartA_zero_zero_support R m (MvPolynomial.support_map_subset _ _ hm)
  have hgs:MvPolynomial.pderiv 2 gk=sk:=by
    rw [MvPolynomial.pderiv_map,← chartA_zero_one_eq_pderiv]
  -- lvm2: the incidence count of `Lvm6AffIncid`, with two-point rigidity from
  -- `persistent_of_two_points` (in place of ArkLib's prime-component hypothesis).
  have key:=Incid.card_le_of_cuts_of_rigid (K:=K) gk hgk hV cutk (A:=A) (B:=B) hv hdeg hBA
    (S.image pt0) ?_ ?_
  · rw [hcard]; exact key
  · intro z hz
    obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
    refine ⟨(hon ab hab).1,hgs ▸ (hon ab hab).2,(hPA ab hab).trans ?_⟩
    exact card_le_card fun x hx ↦ mem_filter.mpr ⟨mem_univ _,hcut0 ab hab x hx⟩
  ·
    intro z hz y hne hy hys Cs hCs hcuts
    obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
    rw [hgs] at hys
    apply hPnp ab hab
    refine persistent_of_two_points dom f g R e d h he hR hh hdB (hPd ab hab) (hα ab hab)
      (hβ ab hab) (hroot ab hab) ?_ y ?_ hne Cs hCs (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [← haeval]; exact (hon ab hab).2
    · rw [← haeval]; exact hys
    · rw [← haeval]; exact (hcuts x hx).1
    · rw [← haeval]; exact (hcuts x hx).2
end Count
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffReduction.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerReduction.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerReduction
  [CWYZ26], Lemma 4.7 from Lemma 4.3: the non-persistent count of the interpolant from
  a factorization of it with bounded excluded pairs. Candidate for ArkLib.
-/


namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {F L:Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
open Classical in
structure ExcludedFactorization (Q:MvPolynomial (Fin 3) L) (p D M:ℕ) where
  r:ℕ
  R:Fin r→MvPolynomial (Fin 3) L
  κ:Fin r→ℕ
  h:Fin r→ℕ
  cpoly:MvPolynomial (Fin 2) L
  cY:ℕ
  deg_R : ∀ i,∀ m∈(R i).support,m 1 + m 2≤h i
  one_le_h : ∀ i,1≤h i
  e_le : ∀ i,p ^ κ i≤M
  deg_sum:cY + ∑ i,h i≤D
  cover : ∀ (α β:L) (P:L[X]),MvPolynomial.aeval ![X,C α + C β * X,P] Q=0 →
    MvPolynomial.aeval ![X,C α + C β * X] cpoly=0 ∨
      ∃ i,∃ α' β':L,α' ^ p ^ κ i=α∧β' ^ p ^ κ i=β ∧
        MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ κ i)] (R i)=0
  card_line:(univ.filter fun ab:F × F ↦ MvPolynomial.aeval
    ![X,C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] cpoly=0).card≤cY
  card_excluded : ∀ i,(univ.filter fun ab:F × F ↦ ∃ (P:L[X]) (α' β':L),
    α' ^ p ^ κ i=algebraMap F L ab.1∧β' ^ p ^ κ i=algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ κ i)] (R i)=0 ∧
    MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ κ i)]
      (MvPolynomial.pderiv 2 (R i))=0).card≤h i * (h i - 1)
theorem sum_cube_le_cube_sum {ι:Type*} (s:Finset ι) (a:ι→ℕ) :
    ∑ i∈s,a i ^ 3≤(∑ i∈s,a i) ^ 3:=by
  calc ∑ i∈s,a i ^ 3 ≤ ∑ i∈s,a i * (∑ j∈s,a j) ^ 2:=by
        refine sum_le_sum fun i hi ↦ ?_
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (single_le_sum (fun _ _ ↦ Nat.zero_le _)
          hi) 2)
    _=(∑ i∈s,a i) ^ 3:=by rw [← sum_mul]; ring
theorem sum_sq_le_sq_sum {ι:Type*} (s:Finset ι) (a:ι→ℕ) :
    ∑ i∈s,a i ^ 2≤(∑ i∈s,a i) ^ 2:=by
  calc ∑ i∈s,a i ^ 2 ≤ ∑ i∈s,a i * (∑ j∈s,a j):=by
        refine sum_le_sum fun i hi ↦ ?_
        rw [sq]
        exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    _=(∑ i∈s,a i) ^ 2:=by rw [← sum_mul]; ring
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem card_nonpersSet_le_of_factorization {p:ℕ} [Fact p.Prime] [CharP L p] (dom:ι ↪ F)
    (f g:ι→L) {d A m D B:ℕ} (hd:1≤d) (hdB:d + 1 < B) (hBA:B < A)
    (hAn:A≤Fintype.card ι) (Q:MvPolynomial (Fin 3) L)
    (hvan : ∀ α β P,IsExcTriple dom f g d A α β P →
      MvPolynomial.aeval ![X,linL α β,P] Q=0)
    (fac:ExcludedFactorization (F:=F) Q p D (bigM d A m D)) :
    ((nonpersSet dom f g d A B).card:ℚ)≤nAffRest (Fintype.card ι) d A m D B:=by
  classical
  set n:=Fintype.card ι
  set M:=bigM d A m D
  set Cs:=univ.filter fun ab:F × F ↦ MvPolynomial.aeval
    ![X,C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] fac.cpoly=0
  set Es:Fin fac.r→Finset (F × F):=fun i ↦ univ.filter fun ab:F × F ↦
    ∃ (P:L[X]) (α' β':L),α' ^ p ^ fac.κ i=algebraMap F L ab.1 ∧
      β' ^ p ^ fac.κ i=algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ fac.κ i)] (fac.R i)=0 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ fac.κ i)]
        (MvPolynomial.pderiv 2 (fac.R i))=0
  set Fs:Fin fac.r→Finset (F × F):=fun i ↦
    factorPairs dom f g (fac.R i) (p ^ fac.κ i) d A B
  have hsub:nonpersSet dom f g d A B ⊆
      Cs∪(univ.biUnion Es∪univ.biUnion Fs):=by
    intro ab hab
    obtain ⟨P,hexc,hnp⟩:=(mem_filter.mp hab).2
    have hQ:=hvan ab.1 ab.2 P hexc
    rcases fac.cover _ _ P (by simpa [linL] using hQ) with hC | ⟨i,α',β',hα,hβ,hR⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hC⟩)
    · refine mem_union_right _ ?_
      by_cases hZ:MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ fac.κ i)]
          (MvPolynomial.pderiv 2 (fac.R i))=0
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,
          mem_filter.mpr ⟨mem_univ _,P,α',β',hα,hβ,hR,hZ⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
          mem_filter.mpr ⟨mem_univ _,P,α',β',hexc.1,hexc.2.1,hnp,hα,hβ,hR,hZ⟩⟩)
  have hF : ∀ i,((Fs i).card:ℚ) ≤
      4 * d ^ 2 * (p ^ fac.κ i:ℕ) ^ 2 * fac.h i ^ 3 * ((n:ℚ) / ((A - B:ℕ):ℚ)) ^ 2:=by
    intro i
    have:=card_factorPairs_le dom f g (fac.R i) (p ^ fac.κ i) d (fac.h i) (κ:=fac.κ i) rfl
      (fac.deg_R i) hd (fac.one_le_h i) hdB hBA hAn
    refine this.trans (le_of_eq ?_)
    push_cast
    ring
  have hcard:((nonpersSet dom f g d A B).card:ℚ) ≤
      (fac.cY + ∑ i,fac.h i * (fac.h i - 1):ℕ) +
        ∑ i,4 * d ^ 2 * (p ^ fac.κ i:ℕ) ^ 2 * fac.h i ^ 3 *
          ((n:ℚ) / ((A - B:ℕ):ℚ)) ^ 2:=by
    have h1:=card_le_card hsub
    have h2:=card_union_le Cs (univ.biUnion Es∪univ.biUnion Fs)
    have h3:=card_union_le (univ.biUnion Es) (univ.biUnion Fs)
    have h4:(univ.biUnion Es).card ≤ ∑ i,fac.h i * (fac.h i - 1) :=
      card_biUnion_le.trans (sum_le_sum fun i _ ↦ fac.card_excluded i)
    have h5:((univ.biUnion Fs).card:ℚ) ≤ ∑ i,((Fs i).card:ℚ):=by
      exact_mod_cast card_biUnion_le
    have h6:((nonpersSet dom f g d A B).card:ℚ) ≤
        (Cs.card + (univ.biUnion Es).card:ℕ) + ((univ.biUnion Fs).card:ℚ):=by
      exact_mod_cast (h1.trans (h2.trans (by omega)))
    have h7:(Cs.card + (univ.biUnion Es).card:ℕ)≤fac.cY + ∑ i,fac.h i * (fac.h i - 1) :=
      add_le_add fac.card_line h4
    calc _≤_:=h6
      _≤_:=add_le_add (by exact_mod_cast h7) (h5.trans (sum_le_sum fun i _ ↦ hF i))
  refine hcard.trans ?_
  unfold nAffRest
  have hE:(fac.cY + ∑ i,fac.h i * (fac.h i - 1):ℕ)≤D ^ 2:=by
    have hsq:=sum_sq_le_sq_sum univ fac.h
    have hle : ∑ i,fac.h i * (fac.h i - 1) ≤ ∑ i,fac.h i ^ 2 :=
      sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcY:fac.cY≤fac.cY ^ 2:=by rw [sq]; exact Nat.le_mul_self _
    calc fac.cY + ∑ i,fac.h i * (fac.h i - 1)≤fac.cY ^ 2 + (∑ i,fac.h i) ^ 2 :=
          add_le_add hcY (hle.trans hsq)
      _≤(fac.cY + ∑ i,fac.h i) ^ 2:=by rw [add_sq]; omega
      _≤D ^ 2:=Nat.pow_le_pow_left fac.deg_sum 2
  have hN:(∑ i,(p ^ fac.κ i:ℕ) ^ 2 * fac.h i ^ 3:ℕ)≤M ^ 2 * D ^ 3:=by
    calc ∑ i,(p ^ fac.κ i) ^ 2 * fac.h i ^ 3 ≤ ∑ i,M ^ 2 * fac.h i ^ 3 :=
          sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (fac.e_le i) 2)
      _=M ^ 2 * ∑ i,fac.h i ^ 3:=by rw [mul_sum]
      _≤M ^ 2 * (∑ i,fac.h i) ^ 3:=Nat.mul_le_mul_left _ (sum_cube_le_cube_sum _ _)
      _≤M ^ 2 * D ^ 3:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (le_trans (Nat.le_add_left _ _) fac.deg_sum) 3)
  have hEq:(((fac.cY + ∑ i,fac.h i * (fac.h i - 1):ℕ)):ℚ)≤(D:ℚ) ^ 2:=by
    exact_mod_cast hE
  have hNq:((∑ i,(p ^ fac.κ i:ℕ) ^ 2 * fac.h i ^ 3:ℕ):ℚ) ≤
      (M:ℚ) ^ 2 * (D:ℚ) ^ 3:=by exact_mod_cast hN
  have hv:(0:ℚ)≤((n:ℚ) / ((A - B:ℕ):ℚ)) ^ 2:=sq_nonneg _
  have hsumq : ∑ i,4 * (d:ℚ) ^ 2 * ((p ^ fac.κ i:ℕ):ℚ) ^ 2 * (fac.h i:ℚ) ^ 3 *
      ((n:ℚ) / ((A - B:ℕ):ℚ)) ^ 2=4 * (d:ℚ) ^ 2 *
        ((∑ i,(p ^ fac.κ i:ℕ) ^ 2 * fac.h i ^ 3:ℕ):ℚ) * ((n:ℚ) / ((A - B:ℕ):ℚ)) ^ 2:=by
    push_cast
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsumq]
  have:4 * (d:ℚ) ^ 2 * ((∑ i,(p ^ fac.κ i:ℕ) ^ 2 * fac.h i ^ 3:ℕ):ℚ) *
      ((n:ℚ) / ((A - B:ℕ):ℚ)) ^ 2 ≤
      4 * (d:ℚ) ^ 2 * ((M:ℚ) ^ 2 * (D:ℚ) ^ 3) * ((n:ℚ) / ((A - B:ℕ):ℚ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNq (by positivity)) hv
  exact (add_le_add hEq this).trans_eq (by ring)
theorem interpolantCount_of_factorization {p:ℕ} [Fact p.Prime] [CharP L p] (dom:ι ↪ F)
    {d A m D B:ℕ} (hadm:Admissible (Fintype.card ι) d A m D B)
    (hfac : ∀ Q:MvPolynomial (Fin 3) L,Q≠0 →
      (∀ s∈Q.support,s 1 + s 2≤D∧s 2≤bigM d A m D) →
      Nonempty (ExcludedFactorization (F:=F) Q p D (bigM d A m D))) :
    InterpolantCount L dom d A m D B:=by
  intro f g Q hQ hsupp hvan
  obtain ⟨fac⟩:=hfac Q hQ hsupp
  obtain ⟨hd,hAn,-,-,-,hdB,hBA,-⟩:=hadm
  exact card_nonpersSet_le_of_factorization dom f g hd hdB hBA hAn Q hvan fac
def Lemma43 (F:Type*) [Field F] [Fintype F] (p D M:ℕ):Prop :=
  ∀ Q:MvPolynomial (Fin 3) (AlgebraicClosure F),Q≠0 →
    (∀ s∈Q.support,s 1 + s 2≤D∧s 2≤M) →
    Nonempty (ExcludedFactorization (F:=F) Q p D M)
theorem card_excSet_le_nAff_of_lemma43 {p:ℕ} [Fact p.Prime] [CharP F p] {ρ:Type*}
    [Fintype ρ] (dom:ι ↪ F) {d A m D B:ℕ} (hadm:Admissible (Fintype.card ι) d A m D B)
    (h43:Lemma43 F p D (bigM d A m D)) (f g:ρ→ι→F) :
    ((excSet dom f g d A).card:ℚ)≤nAff (Fintype.card F) (Fintype.card ι) d A m D B:=by
  have:CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_excSet_le_nAff dom hadm (interpolantCount_of_factorization dom hadm h43) f g
theorem card_foldBad_le_nAff_of_lemma43 [DecidableEq F] {p:ℕ} [Fact p.Prime] [CharP F p]
    {ρ:Type*} [Fintype ρ] (dom:ι ↪ F) (f g:ρ→ι→F) {d A m D B:ℕ}
    (hgap:Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm:Admissible (Fintype.card ι) d A m D B) (h43:Lemma43 F p D (bigM d A m D))
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c:F)
    (hviol : ∀ q∈pairList dom f g (A - 1) d,Λ₀ q.1 + Λ₁ q.2≠c) (u₀ v c₀ c₁:F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card:ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ):=by
  have:CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_foldBad_le_nAff dom f g hgap hadm (interpolantCount_of_factorization dom hadm h43)
    Λ₀ Λ₁ c hviol u₀ v c₀ c₁
end
end LeanVM.Protocol.Whir.AffineCombiner
end
