import HPQ2Rep
import Subfield32Budget
import Subfield32Machine
import LvmXLoop
import LvmXLookup
import Lvm6WhirCommit
import LvmXField
import LvmFieldE2
import Lvm6XDescFold
import CombinedWire
import Subfield32MachineOps
import Subfield32Inverse
import Subfield32Static
import Lvm6FDSemLam
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
/-!
# CN-BLD core (machine-independent): the `E2`-span of the lifted `𝒩(S)` is a laid-out system
`In2PQ` asks for `span_E2 K = SysSet dom g S nr dD A` with `K = V2.N.ker … S = liftV b '' 𝒩(S)`. Here `𝒩(S)`
(crypto-notes `NS`, `O = ∅`) is the part of `𝒱_S` (`deg D < |S| − d`, `deg P_i < |S|`, `P = D·U` on `S`) where the
defect `∂(D, P) = Σ_i P_i ψ_i − D v` vanishes.
**`span_liftV_NS`**: if the `B32` matrix `A` (`nr` rows, `dD + 1` columns, `|S| = d + dD + 1`) cuts out exactly
the defect's kernel on `𝒱_S` (`hA`: for every `φ ∈ 𝒱_S`, `A·coeff(φ.1) = 0 ↔ ∂φ = 0`), then the `E2`-span of
`liftV b '' 𝒩(S)` is `SysSet` of `A` (entries mapped to `E2`). Generic in the module `M`, the rows `ψ`, the claim
`v`, the basis `b` and the word `g`. The `⊇` direction splits an `E2` solution `D` into its `b`-coordinates
`D_t ∈ B32[X]`; each solves the `B32` system (the rows have `B32` entries and `b` is independent), so with the
interpolants `P_t = Interp_S(D_t·U)` it lies in `𝒩(S)`, and `Σ_t b_t·liftV(D_t, P_t) = (D, P)` (the lanes agree on
the `|S|` points of `S` and have degree `< |S|`).
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace Lvm6.Whir.PQ.BLD
open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
variable {M:Type} [AddCommGroup M] [Module B32 M] [Module B32[X] M] [IsScalarTower B32 B32[X] M]
noncomputable abbrev xB:Fin (2 ^ 22)→B32:=fun p ↦ domB 22 (by norm_num) p
theorem injOn_xB (S:Finset (Fin (2 ^ 22))):Set.InjOn xB (S:Set (Fin (2 ^ 22))) :=
  fun _ _ _ _ h ↦ domB_injective 22 (by norm_num) h
theorem domE_eq (p:Fin (2 ^ 22)) :
    Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p=((xB p:B32):E2):=rfl
theorem mem_NS_iff (d:ℕ) (U:Fin (2 ^ 22)→Row64→B32) (ψ:Row64→M) (v:M)
    (S:Finset (Fin (2 ^ 22))) (φ:Vec B32 Row64) :
    φ∈NS d xB U ∅ ψ v S↔φ∈VS d xB U S∧defect ψ v φ=0:=by
  simp only [NS,kerOn,Submodule.mem_inf,Submodule.mem_iInf,Submodule.restrictScalars_mem,
    LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨h1,h2⟩,-⟩; exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩; exact ⟨⟨h1,h2⟩,fun i ↦ absurd i.2 (Finset.notMem_empty _)⟩
theorem mem_VS_iff (d:ℕ) (U:Fin (2 ^ 22)→Row64→B32) (S:Finset (Fin (2 ^ 22))) (φ:Vec B32 Row64) :
    φ∈VS d xB U S↔φ.1.degree < (S.card - d:ℕ)∧(∀ i,(φ.2 i).degree < (d + (S.card - d):ℕ)) ∧
      ∀ p∈S,Fits xB U φ p:=Iff.rfl
theorem eval_liftT (b:Module.Basis (Fin 4) B32 E2) (g:Wd E2 (2 ^ 22) (0 + 4)) (φ:Vec B32 Row64)
    (p:Fin (2 ^ 22)) (hφ:Fits xB (rereadU b g) φ p) (u:Fin (0 + 4)→Bool) :
    (liftT b φ.2 u).eval ((xB p:B32):E2) =
      (φ.1.map (algebraMap B32 E2)).eval ((xB p:B32):E2) * g u p:=by
  have e : ∀ q:B32[X],aeval ((xB p:B32):E2) q=((q.eval (xB p):B32):E2):=fun q ↦
    aeval_algebraMap_apply_eq_algebraMap_eval (xB p) q
  simp only [liftT,eval_finsetSum,eval_mul,eval_C,eval_map_algebraMap,e]
  conv_rhs => rw [← b.sum_repr (g u p)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← hφ (u,t),Subfield.coe_mul,Subfield.smul_def]
  show b t * (_ * ((b.repr (g u p) t:B32):E2))=_
  ring
theorem sysSet_zero (dom:Fin (2 ^ 22) ↪ E2) (g:Wd E2 (2 ^ 22) (0 + 4)) (S:Finset (Fin (2 ^ 22)))
    (nr dD:ℕ) (A:ℕ→ℕ→E2) :
    (0:E2[X] × Tup E2 (0 + 4))∈SysSet dom g S nr dD A:=by
  refine ⟨by simp,fun i _ ↦ by simp,fun u ↦ ⟨?_,fun x _ ↦ by simp⟩⟩
  simp only [Prod.snd_zero,Pi.zero_apply,degree_zero]
  exact WithBot.bot_lt_coe _
theorem sysSet_add (dom:Fin (2 ^ 22) ↪ E2) (g:Wd E2 (2 ^ 22) (0 + 4)) (S:Finset (Fin (2 ^ 22)))
    (nr dD:ℕ) (A:ℕ→ℕ→E2) {χ χ':E2[X] × Tup E2 (0 + 4)} (h:χ∈SysSet dom g S nr dD A)
    (h':χ'∈SysSet dom g S nr dD A):χ + χ'∈SysSet dom g S nr dD A:=by
  obtain ⟨h1,h2,h3⟩:=h
  obtain ⟨h1',h2',h3'⟩:=h'
  refine ⟨(natDegree_add_le _ _).trans (max_le h1 h1'),fun i hi ↦ ?_,fun u ↦ ⟨?_,fun x hx ↦ ?_⟩⟩
  · simp only [Prod.fst_add,coeff_add,mul_add,sum_add_distrib,h2 i hi,h2' i hi,add_zero]
  · exact (degree_add_le _ _).trans_lt (max_lt (h3 u).1 (h3' u).1)
  · simp only [Prod.snd_add,Pi.add_apply,eval_add,Prod.fst_add,(h3 u).2 x hx,(h3' u).2 x hx]
    ring
theorem sysSet_smul (dom:Fin (2 ^ 22) ↪ E2) (g:Wd E2 (2 ^ 22) (0 + 4)) (S:Finset (Fin (2 ^ 22)))
    (nr dD:ℕ) (A:ℕ→ℕ→E2) (c:E2) {χ:E2[X] × Tup E2 (0 + 4)} (h:χ∈SysSet dom g S nr dD A) :
    c • χ∈SysSet dom g S nr dD A:=by
  obtain ⟨h1,h2,h3⟩:=h
  refine ⟨(natDegree_smul_le _ _).trans h1,fun i hi ↦ ?_,fun u ↦ ⟨?_,fun x hx ↦ ?_⟩⟩
  · simp only [Prod.smul_fst,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    rw [show ∑ j∈range (dD + 1),A i j * (c * χ.1.coeff j) =
        c * ∑ j∈range (dD + 1),A i j * χ.1.coeff j by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,h2 i hi,mul_zero]
  · exact (degree_smul_le _ _).trans_lt (h3 u).1
  · simp only [Prod.smul_snd,Pi.smul_apply,eval_smul,Prod.smul_fst,smul_eq_mul,(h3 u).2 x hx]
    ring
theorem span_liftV_NS (b:Module.Basis (Fin 4) B32 E2) (g:Wd E2 (2 ^ 22) (0 + 4)) (ψ:Row64→M) (v:M)
    (d dD nr:ℕ) (S:Finset (Fin (2 ^ 22))) (hS:S.card=d + (dD + 1)) (A:ℕ→ℕ→B32)
    (hA : ∀ φ∈VS d xB (rereadU b g) S,
      ((∀ i < nr,∑ j∈range (dD + 1),A i j * φ.1.coeff j=0)↔defect ψ v φ=0)) :
    ((Submodule.span E2 (liftV b '' (NS d xB (rereadU b g) ∅ ψ v S:Set (Vec B32 Row64)))) :
        Set (E2[X] × Tup E2 (0 + 4))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S nr dD (fun i j ↦ ((A i j:B32):E2)):=by
  have hj:S.card - d=dD + 1:=by lia
  apply Set.Subset.antisymm
  · intro χ hχ
    refine Submodule.span_induction (p:=fun χ _ ↦ χ∈SysSet _ g S nr dD _) ?_ ?_ ?_ ?_ hχ
    · rintro _ ⟨φ,hφ,rfl⟩
      rw [SetLike.mem_coe,mem_NS_iff,mem_VS_iff,hj] at hφ
      obtain ⟨⟨hd,hP,hF⟩,hdef⟩:=hφ
      have hrow:=(hA φ ((mem_VS_iff _ _ _ _).2 ⟨hj ▸ hd,hj ▸ hP,hF⟩)).2 hdef
      refine ⟨?_,fun i hi ↦ ?_,fun u ↦ ⟨?_,fun x hx ↦ ?_⟩⟩
      · simp only [liftV]
        rw [natDegree_map]
        by_cases h0:φ.1=0
        · simp [h0]
        · have:=(natDegree_lt_iff_degree_lt h0).2 (by exact_mod_cast hd); lia
      · simp only [liftV,coeff_map]
        have:=congrArg (fun z:B32 ↦ (z:E2)) (hrow i hi)
        have h2 : ∑ x∈range (dD + 1),((A i x:B32):E2) * ((φ.1.coeff x:B32):E2)=0:=by
          simpa using this
        exact h2
      · simp only [liftV,liftT]
        refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t _ ↦ ?_)
        rw [← smul_eq_C_mul]
        refine (degree_smul_le _ _).trans_lt ?_
        rw [degree_map]
        have:=hP (u,t)
        rw [show d + (dD + 1)=S.card by lia] at this
        exact this
      · simp only [liftV]
        rw [domE_eq]
        exact eval_liftT b g φ x (hF x hx) u
    · exact sysSet_zero _ g S nr dD _
    · intro _ _ _ _ h h'; exact sysSet_add _ g S nr dD _ h h'
    · intro c _ _ h; exact sysSet_smul _ g S nr dD _ c h
  · rintro ⟨D,P⟩ ⟨hD,hrow,hP⟩
    have hD':D.natDegree≤dD:=hD
    set Dt:Fin 4→B32[X]:=fun t ↦ coordPoly b D t with hDt
    set Pt:Fin 4→Row64→B32[X]:=fun t i ↦
      Lagrange.interpolate S xB (fun p ↦ (Dt t).eval (xB p) * rereadU b g p i) with hPt
    have hVS : ∀ t,((Dt t,Pt t):Vec B32 Row64)∈VS d xB (rereadU b g) S:=fun t ↦ by
      rw [mem_VS_iff,hj]
      refine ⟨?_,fun i ↦ ?_,fun p hp i ↦ ?_⟩
      · have h1:=natDegree_coordPoly_le b D t
        exact (degree_le_natDegree).trans_lt (by exact_mod_cast (show (Dt t).natDegree < dD + 1 by
          simp only [hDt]; lia))
      · rw [show d + (dD + 1)=S.card by lia]
        exact Lagrange.degree_interpolate_lt _ (injOn_xB S)
      · simp only [hPt]
        rw [Lagrange.eval_interpolate_at_node _ (injOn_xB S) hp]
    have hrowt : ∀ t,∀ i < nr,∑ j∈range (dD + 1),A i j * (Dt t).coeff j=0:=by
      intro t i hi
      have h:=hrow i hi
      have e : ∑ j∈range (dD + 1),((A i j:B32):E2) * D.coeff j =
          ∑ t,(∑ j∈range (dD + 1),A i j * (Dt t).coeff j) • b t:=by
        simp only [hDt,coeff_coordPoly,Finset.sum_smul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← b.sum_repr (D.coeff j),Finset.mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        simp only [Subfield.smul_def,smul_eq_mul,Subfield.coe_mul]
        ring
      rw [e] at h
      exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h t
    have hNS : ∀ t,((Dt t,Pt t):Vec B32 Row64)∈NS d xB (rereadU b g) ∅ ψ v S:=fun t ↦
      (mem_NS_iff _ _ _ _ _ _).2 ⟨hVS t,(hA _ (hVS t)).1 (hrowt t)⟩
    have hsum:((D,P):E2[X] × Tup E2 (0 + 4)) = ∑ t,b t • liftV b (Dt t,Pt t):=by
      refine Prod.ext ?_ ?_
      · simp only [liftV,Prod.fst_sum,Prod.smul_fst,smul_eq_C_mul]
        exact (sum_coordPoly b D).symm
      · funext u
        simp only [liftV,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply]
        have hR:(∑ t,b t • liftT b (Pt t) u).degree < S.card:=by
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t _ ↦ ?_)
          refine (degree_smul_le _ _).trans_lt ?_
          simp only [liftT]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t' _ ↦ ?_)
          rw [← smul_eq_C_mul]
          refine (degree_smul_le _ _).trans_lt ?_
          rw [degree_map]
          exact Lagrange.degree_interpolate_lt _ (injOn_xB S)
        have hinj:Set.InjOn (fun p ↦ Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p) (S:Set _) :=
          fun _ _ _ _ h ↦ (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)).injective h
        refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (S.image fun p ↦
          Lvm6.Subfield32.Deployed.domE 22 (by norm_num) p) ?_ ?_
        · rw [card_image_of_injOn hinj]
          exact (degree_sub_le _ _).trans_lt (max_lt (hP u).1 hR)
        · intro y hy
          obtain ⟨p,hp,rfl⟩:=mem_image.1 hy
          rw [(hP u).2 p hp,eval_finsetSum,domE_eq]
          simp only [eval_smul,smul_eq_mul]
          have e : ∀ t,(liftT b (Pt t) u).eval ((xB p:B32):E2) =
              ((Dt t).map (algebraMap B32 E2)).eval ((xB p:B32):E2) * g u p:=fun t ↦
            eval_liftT b g (Dt t,Pt t) p (((mem_VS_iff _ _ _ _).1 (hVS t)).2.2 p hp) u
          simp only [e,← mul_assoc,← Finset.sum_mul]
          congr 1
          conv_lhs => rw [← sum_coordPoly b D]
          simp only [eval_finsetSum,eval_mul,eval_C,hDt]
    rw [hsum]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_,hNS t,rfl⟩)
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace Lvm6.Whir.PQ.BLD
open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
theorem Nz_dvd_fold (z:E2):Nz z∣(aeval splitD.sg (minpoly B32 z)).map (algebraMap B32 E2):=by
  have:=Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval,map_zero,sub_zero] at this
noncomputable def foldE (z:E2):FoldMod splitD z →ₐ[B32] (E2[X] ⧸ Ideal.span {Nz z}) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ B32 (Ideal.span {Nz z})).comp (mapAlg B32 E2)) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨r,rfl⟩:=ha
    rw [AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton,mapAlg_eq_map,Polynomial.map_mul]
    exact dvd_mul_of_dvd_left (Nz_dvd_fold z) _)
theorem foldE_mk (z:E2) (q:B32[X]) :
    foldE z (Ideal.Quotient.mk _ q)=Ideal.Quotient.mk _ (q.map (algebraMap B32 E2)):=by
  rfl
theorem foldE_surjective {z:E2} (hz:z.im≠0):Function.Surjective (foldE z):=by
  intro y
  obtain ⟨q,rfl⟩:=Ideal.Quotient.mk_surjective y
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩:=hp
    obtain ⟨c,hc⟩:=hq
    exact ⟨a + c,by rw [map_add,ha,hc,map_add]⟩
  | monomial n e =>
    obtain ⟨G,hG⟩:=mem_range_aeval (e:=e) hz
    refine ⟨Ideal.Quotient.mk _ (aeval W4B G * X ^ n),?_⟩
    rw [foldE_mk,Ideal.Quotient.eq,Ideal.mem_span_singleton,Polynomial.map_mul,Polynomial.map_pow,
      map_X,← C_mul_X_pow_eq_monomial,← hG,
      show (aeval W4B G).map (algebraMap B32 E2) * X ^ n - C (aeval z G) * X ^ n =
        ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * X ^ n by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd z G) _
theorem finrank_quotN (z:E2):Module.finrank B32 (E2[X] ⧸ Ideal.span {Nz z})=64:=by
  show Module.finrank B32 (AdjoinRoot (Nz z))=64
  rw [← Module.finrank_mul_finrank B32 E2 (AdjoinRoot (Nz z)),finrank_B32,
    (AdjoinRoot.powerBasis' (Nz_monic z)).finrank,AdjoinRoot.powerBasis'_dim,natDegree_Nz]
theorem foldE_injective (bo:OutD) (ha:admD bo):Function.Injective (foldE (zeta' bo)):=by
  have:Module.Finite B32 (FoldMod splitD (zeta' bo)):=Module.Finite.of_finite
  have h1:=finrank_foldMod bo ha
  have h2:=finrank_quotN (zeta' bo)
  have:Module.Finite B32 (E2[X] ⧸ Ideal.span {Nz (zeta' bo)}) :=
    Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)
    (f:=(foldE (zeta' bo)).toLinearMap)).2 (foldE_surjective (zeta'_im ha))
variable (b:Module.Basis (Fin 4) B32 E2) (g:Wd E2 (2 ^ 22) (0 + 4))
theorem lane_interp {d:ℕ} {S:Finset (Fin (2 ^ 22))} (hd:d≤S.card) {φ:Vec B32 Row64}
    (hφ:φ∈VS d xB (rereadU b g) S) (i:Row64) :
    φ.2 i = ∑ p∈S,C (φ.1.eval (xB p) * rereadU b g p i) * Lagrange.basis S xB p:=by
  rw [mem_VS_iff] at hφ
  have h:=Lagrange.eq_interpolate (injOn_xB S) (f:=φ.2 i) (by
    have:=hφ.2.1 i; rwa [show d + (S.card - d)=S.card by lia] at this)
  rw [h,Lagrange.interpolate_apply]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← hφ.2.2 p hp i]
theorem aeval_eq_range {n:ℕ} {D:B32[X]} (hD:D.degree < n) (y:E2) :
    aeval y D = ∑ j∈range n,algebraMap B32 E2 (D.coeff j) * y ^ j:=by
  by_cases h0:D=0
  · subst h0; simp
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hD)]
  exact sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]
noncomputable def Hs (o:(shortD b).Coins) (l:Fin 80) (p:Fin (2 ^ 22)):E2 :=
  ∑ i:Row64,algebraMap B32 E2 (rereadU b g p i) * ((shortD b).lam i * (o l).2 ^ (shortD b).a i)
noncomputable def Rs (o:(shortD b).Coins) (vv:Fin 80→E2) (S:Finset (Fin (2 ^ 22))) (l:Fin 80)
    (j:ℕ):E2 :=
  ∑ p∈S,algebraMap B32 E2 (xB p) ^ j * aeval (o l).1.1 (Lagrange.basis S xB p) * Hs b g o l p -
    (o l).1.1 ^ j * vv l
theorem smp_formula {d:ℕ} {S:Finset (Fin (2 ^ 22))} (hd:d≤S.card) (o:(shortD b).Coins)
    (vv:Fin 80→E2) {φ:Vec B32 Row64} (hφ:φ∈VS d xB (rereadU b g) S) (l:Fin 80) :
    (Module.AEval.of B32 (Fin 80→E2) fun l ↦ (o l).1.1).symm
        (∑ i,φ.2 i • (shortD b).psi o i - φ.1 • Module.AEval.of B32 (Fin 80→E2) _ vv) l =
      ∑ j∈range (S.card - d),algebraMap B32 E2 (φ.1.coeff j) * Rs b g o vv S l j:=by
  have hD:φ.1.degree < (S.card - d:ℕ):=((mem_VS_iff _ _ _ _).1 hφ).1
  simp only [map_sub,map_sum,Module.AEval.of_symm_smul,Short.psi,LinearEquiv.symm_apply_apply,
    Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,smul_eq_mul,aeval_pi_apply₂]
  have hn:φ.1.natDegree < S.card - d∨φ.1=0:=by
    by_cases h0:φ.1=0
    · exact Or.inr h0
    · exact Or.inl ((natDegree_lt_iff_degree_lt h0).2 hD)
  have hev : ∀ p,φ.1.eval (xB p) = ∑ j∈range (S.card - d),φ.1.coeff j * xB p ^ j:=fun p ↦ by
    rcases hn with hn | h0
    · exact eval_eq_sum_range' hn _
    · simp [h0]
  rw [aeval_eq_range hD]
  simp only [lane_interp b g hd hφ,map_sum,map_mul,aeval_C,hev,map_pow]
  simp only [Rs,Hs,mul_sub,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  refine congrArg₂ (fun a c:E2 ↦ a - c) ?_ ?_
  · conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by ring
  · exact sum_congr rfl fun j _ ↦ by ring
theorem aeval_gPre {z t:E2} (hz:z.im≠0):aeval z (gPre z t)=t:=by
  have h:=mem_range_aeval (e:=t) hz
  unfold gPre
  rw [dif_pos h]
  exact h.choose_spec
noncomputable def Hf (bo:OutD) (p:Fin (2 ^ 22)):E2 :=
  ∑ i:Row64,algebraMap B32 E2 (rereadU b g p i) * y1 b bo i
noncomputable def VpolB (bo:OutD):E2[X] :=
  ∑ u:Fin 16,C (bo.V.getD u 0) * ((basisNovel u:degreeLT B32 16):B32[X]).map (algebraMap B32 E2)
noncomputable def Rf (bo:OutD) (S:Finset (Fin (2 ^ 22))) (j:ℕ):E2[X] :=
  ∑ p∈S,C (algebraMap B32 E2 (xB p) ^ j * Hf b g bo p) * (Lagrange.basis S xB p).map (algebraMap B32 E2) -
    X ^ j * VpolB bo
theorem smul_mkQ {I:Ideal B32[X]} (P q:B32[X]) :
    P • (Ideal.Quotient.mk I q)=Ideal.Quotient.mk I (P * q):=by
  rw [← smul_eq_mul,← Ideal.Quotient.mkₐ_eq_mk B32[X],map_smul]
theorem defect_fold_mk (bo:OutD) (φ:Vec B32 Row64) :
    ∑ i,φ.2 i • psD b bo i - φ.1 • vD bo=Ideal.Quotient.mk _ (∑ i,φ.2 i * MuD b bo i -
      φ.1 * ∑ u:Fin 16,((basisNovel u:degreeLT B32 16):B32[X]) * aeval W4B (gPre (zeta' bo) (bo.V.getD u 0))):=by
  simp only [psD,vD,map_sub,map_sum,Finset.mul_sum,Finset.smul_sum,smul_mkQ]
theorem fold_poly {d:ℕ} {S:Finset (Fin (2 ^ 22))} (hd:d≤S.card) (bo:OutD) {φ:Vec B32 Row64}
    (hφ:φ∈VS d xB (rereadU b g) S) :
    ∑ i,(φ.2 i).map (algebraMap B32 E2) * C (y1 b bo i) - φ.1.map (algebraMap B32 E2) * VpolB bo =
      ∑ j∈range (S.card - d),C (algebraMap B32 E2 (φ.1.coeff j)) * Rf b g bo S j:=by
  have hD:φ.1.degree < (S.card - d:ℕ):=((mem_VS_iff _ _ _ _).1 hφ).1
  have hev : ∀ p,φ.1.eval (xB p) = ∑ j∈range (S.card - d),φ.1.coeff j * xB p ^ j:=fun p ↦ by
    by_cases h0:φ.1=0
    · simp [h0]
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hD) _
  have hDm:φ.1.map (algebraMap B32 E2) =
      ∑ j∈range (S.card - d),C (algebraMap B32 E2 (φ.1.coeff j)) * X ^ j:=by
    by_cases h0:φ.1=0
    · simp [h0]
    · rw [(φ.1.map (algebraMap B32 E2)).as_sum_range' (S.card - d) (by
        rw [natDegree_map]; exact (natDegree_lt_iff_degree_lt h0).2 hD)]
      simp only [coeff_map,C_mul_X_pow_eq_monomial]
  rw [hDm]
  simp only [lane_interp b g hd hφ,Polynomial.map_sum,Polynomial.map_mul,map_C,hev,map_sum,map_mul,
    map_pow,Polynomial.map_pow]
  simp only [Rf,Hf,mul_sub,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,map_sum,map_mul]
  refine congrArg₂ (fun a c:E2[X] ↦ a - c) ?_ ?_
  · conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by rw [C_pow]; ring
  · exact sum_congr rfl fun j _ ↦ by ring
theorem Nz_dvd_gPre {z t:E2} (hz:z.im≠0) :
    Nz z∣(aeval W4B (gPre z t)).map (algebraMap B32 E2) - C t:=by
  have:=Nz_dvd z (gPre z t)
  rwa [aeval_gPre hz] at this
theorem fold_formula {d:ℕ} {S:Finset (Fin (2 ^ 22))} (hd:d≤S.card) (bo:OutD) (ha:admD bo)
    {φ:Vec B32 Row64} (hφ:φ∈VS d xB (rereadU b g) S) :
    foldE (zeta' bo) (∑ i,φ.2 i • psD b bo i - φ.1 • vD bo) =
      Ideal.Quotient.mk _ (∑ j∈range (S.card - d),C (algebraMap B32 E2 (φ.1.coeff j)) * Rf b g bo S j):=by
  have hz:=zeta'_im ha
  rw [defect_fold_mk,foldE_mk,← fold_poly b g hd bo hφ,Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have key:(∑ i,φ.2 i * MuD b bo i - φ.1 * ∑ u:Fin 16,((basisNovel u:degreeLT B32 16):B32[X]) *
        aeval W4B (gPre (zeta' bo) (bo.V.getD u 0))).map (algebraMap B32 E2) -
      (∑ i,(φ.2 i).map (algebraMap B32 E2) * C (y1 b bo i) - φ.1.map (algebraMap B32 E2) * VpolB bo) =
      ∑ i,(φ.2 i).map (algebraMap B32 E2) * ((MuD b bo i).map (algebraMap B32 E2) - C (y1 b bo i)) -
        φ.1.map (algebraMap B32 E2) * ∑ u:Fin 16,
          (((basisNovel u:degreeLT B32 16):B32[X]).map (algebraMap B32 E2) *
            (aeval W4B (gPre (zeta' bo) (bo.V.getD u 0))).map (algebraMap B32 E2) -
          C (bo.V.getD u 0) * ((basisNovel u:degreeLT B32 16):B32[X]).map (algebraMap B32 E2)):=by
    simp only [Polynomial.map_sub,Polynomial.map_sum,Polynomial.map_mul,VpolB,mul_sub,
      Finset.sum_sub_distrib,Finset.mul_sum]
    ring
  rw [key]
  refine dvd_sub (dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (Nz_dvd_gPre hz) _)
    (dvd_mul_of_dvd_right (dvd_sum fun u _ ↦ ?_) _)
  rw [show ∀ a c e:E2[X],a * c - e * a=a * (c - e) from fun a c e ↦ by ring]
  exact dvd_mul_of_dvd_right (Nz_dvd_gPre hz) _
noncomputable def RfK (bo:OutD) (S:Finset (Fin (2 ^ 22))) (k j:ℕ):E2 :=
  ((Rf b g bo S j) %ₘ Nz (zeta' bo)).coeff k
theorem mk_N_eq_zero_iff (z:E2) {n:ℕ} (a:ℕ→E2) (R:ℕ→E2[X]) :
    Ideal.Quotient.mk (Ideal.span {Nz z}) (∑ j∈range n,C (a j) * R j)=0 ↔
      ∀ k < 16,∑ j∈range n,a j * ((R j) %ₘ Nz z).coeff k=0:=by
  have e : ∀ k,((∑ j∈range n,C (a j) * R j) %ₘ Nz z).coeff k =
      ∑ j∈range n,a j * ((R j) %ₘ Nz z).coeff k:=fun k ↦ by
    rw [← modByMonicHom_apply,map_sum,finsetSum_coeff]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul,map_smul,modByMonicHom_apply,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,← modByMonic_eq_zero_iff_dvd (Nz_monic z)]
  constructor
  · intro h k _; rw [← e,h,coeff_zero]
  · intro h
    refine Polynomial.ext fun k ↦ ?_
    rw [coeff_zero]
    by_cases hk:k < 16
    · rw [e]; exact h k hk
    · refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (Nz_monic z)).trans_le ?_)
      rw [degree_eq_natDegree (Nz_monic z).ne_zero,natDegree_Nz]
      exact_mod_cast not_lt.1 hk
theorem defect_zero_iff {d:ℕ} {S:Finset (Fin (2 ^ 22))} (hd:d≤S.card) (s:Fin (159 + 1)→E2)
    (v:List E2) (bo:OutD) (ha:admD bo) {φ:Vec B32 Row64} (hφ:φ∈VS d xB (rereadU b g) S) :
    defect (fun i ↦ ((shortD b).psi (coinD b s) i,psD b bo i)) (ansD b s v,vD bo) φ=0 ↔
      (∀ l,∑ j∈range (S.card - d),algebraMap B32 E2 (φ.1.coeff j) *
          Rs b g (coinD b s) (fun t ↦ v.getD t 0) S l j=0) ∧
        ∀ k < 16,∑ j∈range (S.card - d),algebraMap B32 E2 (φ.1.coeff j) * RfK b g bo S k j=0:=by
  have e:defect (fun i ↦ ((shortD b).psi (coinD b s) i,psD b bo i)) (ansD b s v,vD bo) φ =
      (∑ i,φ.2 i • (shortD b).psi (coinD b s) i - φ.1 • ansD b s v,∑ i,φ.2 i • psD b bo i - φ.1 • vD bo):=by
    refine Prod.ext ?_ ?_ <;> simp [defect,Prod.fst_sum,Prod.snd_sum]
  rw [e,Prod.mk_eq_zero]
  refine and_congr ?_ ?_
  · rw [← (Module.AEval.of B32 (Fin 80→E2) fun l ↦ (coinD b s l).1.1).symm.map_eq_zero_iff,funext_iff]
    refine forall_congr' fun l ↦ ?_
    rw [Pi.zero_apply,← smp_formula b g hd (coinD b s) (fun t ↦ v.getD t 0) hφ l]
    rfl
  · rw [← _root_.map_eq_zero_iff (foldE (zeta' bo)) (foldE_injective bo ha),fold_formula b g hd bo ha hφ,
      mk_N_eq_zero_iff]
    rfl
theorem sum_eq_zero_iff_coord {n:ℕ} (D:ℕ→B32) (R:ℕ→E2) :
    ∑ j∈range n,algebraMap B32 E2 (D j) * R j=0 ↔ ∀ t,∑ j∈range n,b.coord t (R j) * D j=0:=by
  have e : ∀ t,b.coord t (∑ j∈range n,algebraMap B32 E2 (D j) * R j) =
      ∑ j∈range n,b.coord t (R j) * D j:=fun t ↦ by
    rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  constructor
  · intro h t; rw [← e,h,map_zero]
  · intro h
    refine b.ext_elem fun t ↦ ?_
    rw [map_zero,Finsupp.zero_apply]
    exact (e t).trans (h t)
noncomputable def Amat (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (S:Finset (Fin (2 ^ 22)))
    (i j:ℕ):B32 :=
  if h:i < 320 then b.coord ⟨i % 4,Nat.mod_lt _ (by norm_num)⟩
      (Rs b g (coinD b s) (fun t ↦ v.getD t 0) S ⟨i / 4,by lia⟩ j)
  else if i < 384 then b.coord ⟨i % 4,Nat.mod_lt _ (by norm_num)⟩ (RfK b g bo S ((i - 320) / 4) j)
  else 0
theorem Amat_smp (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (S:Finset (Fin (2 ^ 22)))
    (l:Fin 80) (t:Fin 4) (j:ℕ) :
    Amat b g s v bo S (4 * l + t) j=b.coord t (Rs b g (coinD b s) (fun t ↦ v.getD t 0) S l j):=by
  have h:4 * (l:ℕ) + t < 320:=by lia
  have e1:(⟨(4 * l + t) % 4,Nat.mod_lt _ (by norm_num)⟩:Fin 4)=t :=
    Fin.ext (show (4 * (l:ℕ) + t) % 4=t by lia)
  have e2:(⟨(4 * l + t) / 4,by lia⟩:Fin 80)=l:=Fin.ext (show (4 * (l:ℕ) + t) / 4=l by lia)
  simp only [Amat,dif_pos h,e1,e2]
theorem Amat_fold (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (S:Finset (Fin (2 ^ 22)))
    (k:ℕ) (hk:k < 16) (t:Fin 4) (j:ℕ) :
    Amat b g s v bo S (320 + 4 * k + t) j=b.coord t (RfK b g bo S k j):=by
  have h : ¬ 320 + 4 * k + (t:ℕ) < 320:=by lia
  have h':320 + 4 * k + (t:ℕ) < 384:=by lia
  have e1:(⟨(320 + 4 * k + t) % 4,Nat.mod_lt _ (by norm_num)⟩:Fin 4)=t :=
    Fin.ext (show (320 + 4 * k + (t:ℕ)) % 4=t by lia)
  have e2:(320 + 4 * k + t - 320) / 4=k:=by lia
  simp only [Amat,dif_neg h,if_pos h',e1,e2]
theorem Amat_rows {d:ℕ} {S:Finset (Fin (2 ^ 22))} (hd:d≤S.card) (s:Fin (159 + 1)→E2)
    (v:List E2) (bo:OutD) (ha:admD bo) {nr:ℕ} (hnr:384≤nr) (φ:Vec B32 Row64)
    (hφ:φ∈VS d xB (rereadU b g) S) :
    (∀ i < nr,∑ j∈range (S.card - d),Amat b g s v bo S i j * φ.1.coeff j=0) ↔
      defect (fun i ↦ ((shortD b).psi (coinD b s) i,psD b bo i)) (ansD b s v,vD bo) φ=0:=by
  rw [defect_zero_iff b g hd s v bo ha hφ]
  simp only [sum_eq_zero_iff_coord b]
  constructor
  · intro h
    refine ⟨fun l t ↦ ?_,fun k hk t ↦ ?_⟩
    · have:=h (4 * l + t) (by lia)
      simpa only [Amat_smp] using this
    · have:=h (320 + 4 * k + (t:ℕ)) (by lia)
      simp only [Amat_fold b g s v bo S k hk] at this
      exact this
  · rintro ⟨h1,h2⟩ i hi
    by_cases c1:i < 320
    · obtain ⟨l,t,rfl⟩ : ∃ (l:Fin 80) (t:Fin 4),i=4 * (l:ℕ) + t :=
        ⟨⟨i / 4,by lia⟩,⟨i % 4,by lia⟩,by simp only []; lia⟩
      simp only [Amat_smp]
      exact h1 l t
    · by_cases c2:i < 384
      · obtain ⟨k,t,rfl⟩ : ∃ (k:ℕ) (t:Fin 4),i=320 + 4 * k + (t:ℕ) :=
          ⟨(i - 320) / 4,⟨i % 4,by lia⟩,by simp only []; lia⟩
        have hk:k < 16:=by lia
        simp only [Amat_fold b g s v bo S k hk]
        exact h2 k hk t
      · simp [Amat,c1,c2]
set_option maxRecDepth 20000 in
theorem span_kerD (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (γ:Fin (95 + 1)→E2)
    (S:Finset (Fin (2 ^ 22))) (hS:S.card=696) (ha:admD bo) {nr:ℕ} (hnr:384≤nr) :
    ((Submodule.span E2 (kerD b g s v bo γ S)):Set (E2[X] × Tup E2 (0 + 4))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S nr 440
        (fun i j ↦ ((Amat b g s v bo S i j:B32):E2)):=by
  have hd:rowD.d=255:=rfl
  have e:S.card - rowD.d=440 + 1:=by rw [hS,hd]
  refine span_liftV_NS b g _ _ rowD.d 440 nr S (by rw [hS,hd]) (Amat b g s v bo S) fun φ hφ ↦ ?_
  have:=Amat_rows b g (show rowD.d≤S.card by rw [hS,hd]; norm_num) s v bo ha hnr φ hφ
  rw [e] at this
  exact this
noncomputable def AmatK (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (S:Finset (Fin (2 ^ 22)))
    (i j:ℕ):K :=
  ((Amat b g s v bo S i j:B32):E2).re
theorem algebraMap_AmatK (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (S:Finset (Fin (2 ^ 22)))
    (i j:ℕ):algebraMap K E2 (AmatK b g s v bo S i j)=((Amat b g s v bo S i j:B32):E2) :=
  (eq_algebraMap_of_im (im_of_mem_B32 (Amat b g s v bo S i j).2)).symm
theorem span_kerD_K (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (γ:Fin (95 + 1)→E2)
    (S:Finset (Fin (2 ^ 22))) (hS:S.card=696) (ha:admD bo) {nr:ℕ} (hnr:384≤nr) :
    ((Submodule.span E2 (kerD b g s v bo γ S)):Set (E2[X] × Tup E2 (0 + 4))) =
      SysSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g S nr 440
        (fun i j ↦ algebraMap K E2 (AmatK b g s v bo S i j)):=by
  simp only [algebraMap_AmatK]
  exact span_kerD b g s v bo γ S hS ha hnr
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace Lvm6.Whir.PQ.BLD
open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable (g:Wd E2 (2 ^ 22) (0 + 4))
theorem Hs_eq (b:Module.Basis (Fin 4) B32 E2) (o:(shortD b).Coins) (l:Fin 80) (p:Fin (2 ^ 22)) :
    Hs b g o l p=SE (fun u ↦ g u p) (o l).2:=by
  unfold Hs SE
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ ↦ ?_
  have e : ∀ t:Fin 4,algebraMap B32 E2 (rereadU b g p (u,t)) * ((shortD b).lam (u,t) * (o l).2 ^
      (shortD b).a (u,t))=(o l).2 ^ laneN u * (b.repr (g u p) t • b t):=fun t ↦ by
    simp only [rereadU,rereadW,shortD,Algebra.smul_def]; ring
  simp only [e,← Finset.mul_sum,b.sum_repr]
theorem Hf_eq (b:Module.Basis (Fin 4) B32 E2) (bo:OutD) (p:Fin (2 ^ 22)) :
    Hf b g bo p=LrE bo (fun u ↦ g u p):=by
  unfold Hf LrE
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ ↦ ?_
  have e : ∀ t:Fin 4,algebraMap B32 E2 (rereadU b g p (u,t)) * y1 b bo (u,t) =
      eqAt (bo.rs.take 4) (laneN u) * (b.repr (g u p) t • b t):=fun t ↦ by
    simp only [rereadU,rereadW,y1,Algebra.smul_def]; ring
  simp only [e,← Finset.mul_sum,b.sum_repr]
noncomputable abbrev xE2 (p:Fin (2 ^ 22)):E2:=algebraMap B32 E2 (xB p)
theorem aeval_basis (S:Finset (Fin (2 ^ 22))) (p:Fin (2 ^ 22)) (ξ:E2) :
    aeval ξ (Lagrange.basis S xB p) = ∏ q∈S.erase p,(xE2 p - xE2 q)⁻¹ * (ξ - xE2 q):=by
  rw [Lagrange.basis,map_prod]
  refine prod_congr rfl fun q _ ↦ ?_
  rw [Lagrange.basisDivisor,map_mul,aeval_C,map_sub,aeval_X,aeval_C,map_inv₀,map_sub]
theorem map_basis (S:Finset (Fin (2 ^ 22))) (p:Fin (2 ^ 22)) :
    (Lagrange.basis S xB p).map (algebraMap B32 E2) =
      ∏ q∈S.erase p,C (xE2 p - xE2 q)⁻¹ * (X - C (xE2 q)):=by
  rw [Lagrange.basis,Polynomial.map_prod]
  refine prod_congr rfl fun q _ ↦ ?_
  rw [Lagrange.basisDivisor,Polynomial.map_mul,map_C,Polynomial.map_sub,map_X,map_C,map_inv₀,map_sub]
theorem Rs_eq (b:Module.Basis (Fin 4) B32 E2) (o:(shortD b).Coins) (vv:Fin 80→E2)
    (S:Finset (Fin (2 ^ 22))) (l:Fin 80) (j:ℕ) :
    Rs b g o vv S l j = ∑ p∈S,xE2 p ^ j * (∏ q∈S.erase p,(xE2 p - xE2 q)⁻¹ * ((o l).1.1 - xE2 q)) *
      SE (fun u ↦ g u p) (o l).2 - (o l).1.1 ^ j * vv l:=by
  unfold Rs
  simp only [aeval_basis,Hs_eq]
theorem Rf_mod_eq (b:Module.Basis (Fin 4) B32 E2) (bo:OutD) (S:Finset (Fin (2 ^ 22))) (j:ℕ) :
    Rf b g bo S j %ₘ Nz (zeta' bo) =
      ∑ p∈S,C (xE2 p ^ j * LrE bo (fun u ↦ g u p)) *
          ((∏ q∈S.erase p,C (xE2 p - xE2 q)⁻¹ * (X - C (xE2 q))) %ₘ Nz (zeta' bo)) -
        (X ^ j * VpolB bo) %ₘ Nz (zeta' bo):=by
  unfold Rf
  rw [← modByMonicHom_apply,map_sub,map_sum]
  simp only [modByMonicHom_apply,map_basis,Hf_eq]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← smul_eq_C_mul,smul_modByMonic,smul_eq_C_mul]
theorem AmatK_eq (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (S:Finset (Fin (2 ^ 22))) (i j:ℕ) :
    AmatK bFmt g s v bo S i j =
      if h:i < 320 then Lvm6.Subfield32.point (codeHalf
          (Rs bFmt g (coinD bFmt s) (fun t ↦ v.getD t 0) S ⟨i / 4,by lia⟩ j) ⟨i % 4,Nat.mod_lt _ (by norm_num)⟩)
      else if i < 384 then Lvm6.Subfield32.point (codeHalf (RfK bFmt g bo S ((i - 320) / 4) j)
          ⟨i % 4,Nat.mod_lt _ (by norm_num)⟩)
      else 0:=by
  unfold AmatK Amat
  split_ifs
  · rw [bFmt_coord_code]; rfl
  · rw [bFmt_coord_code]; rfl
  · rfl
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace Lvm6.Whir.PQ.BLD
open Polynomial Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields ProjQuotientTest
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable (g:Wd E2 (2 ^ 22) (0 + 4)) (xs:ℕ→Fin (2 ^ 22))
noncomputable abbrev XA (k:ℕ):E2:=xE2 (xs k)
noncomputable def wA (k:ℕ):E2:=(∏ k'∈(range 696).erase k,(XA xs k - XA xs k'))⁻¹
noncomputable def cA (ξ α:E2) (k:ℕ):E2 :=
  wA xs k * (∏ k'∈(range 696).erase k,(ξ - XA xs k')) * SE (fun u ↦ g u (xs k)) α
noncomputable def RsA (ξ α vl:E2) (j:ℕ):E2 :=
  ∑ k∈range 696,XA xs k ^ j * cA g xs ξ α k - ξ ^ j * vl
noncomputable def LbA (N:E2[X]) (k:ℕ):E2[X] :=
  (C (wA xs k) * ∏ k'∈(range 696).erase k,(X - C (XA xs k'))) %ₘ N
noncomputable def RfA (bo:OutD) (j:ℕ):E2[X] :=
  ∑ k∈range 696,C (XA xs k ^ j * LrE bo (fun u ↦ g u (xs k))) * LbA xs (Nz (zeta' bo)) k -
    (X ^ j * VpolB bo) %ₘ Nz (zeta' bo)
variable {xs}
theorem prod_erase_image (hinj:Set.InjOn xs ((range 696:Finset ℕ):Set ℕ)) {k:ℕ} (hk:k < 696)
    {β:Type} [CommMonoid β] (f:Fin (2 ^ 22)→β) :
    ∏ q∈((range 696).image xs).erase (xs k),f q = ∏ k'∈(range 696).erase k,f (xs k'):=by
  have e:((range 696).image xs).erase (xs k)=((range 696).erase k).image xs:=by
    ext q
    simp only [mem_erase,mem_image,mem_range]
    constructor
    · rintro ⟨hne,a,ha,rfl⟩
      exact ⟨a,⟨fun h ↦ hne (h ▸ rfl),ha⟩,rfl⟩
    · rintro ⟨a,⟨hne,ha⟩,rfl⟩
      exact ⟨fun h ↦ hne (hinj (by simpa using ha) (by simpa using hk) h),a,ha,rfl⟩
  rw [e,prod_image]
  intro a ha c hc h
  exact hinj (by simpa using (mem_erase.1 ha).2) (by simpa using (mem_erase.1 hc).2) h
theorem Rs_alg (hinj:Set.InjOn xs ((range 696:Finset ℕ):Set ℕ)) (b:Module.Basis (Fin 4) B32 E2)
    (o:(shortD b).Coins) (vv:Fin 80→E2) (l:Fin 80) (j:ℕ) :
    Rs b g o vv ((range 696).image xs) l j=RsA g xs (o l).1.1 (o l).2 (vv l) j:=by
  rw [Rs_eq,sum_image (fun a ha c hc e ↦ hinj ha hc e),RsA]
  refine congrArg₂ (fun a c:E2 ↦ a - c) ?_ rfl
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_erase_image hinj (mem_range.1 hk),cA,wA,prod_mul_distrib,prod_inv_distrib]
  ring
theorem Rf_alg (hinj:Set.InjOn xs ((range 696:Finset ℕ):Set ℕ)) (b:Module.Basis (Fin 4) B32 E2)
    (bo:OutD) (j:ℕ) :
    Rf b g bo ((range 696).image xs) j %ₘ Nz (zeta' bo)=RfA g xs bo j:=by
  rw [Rf_mod_eq,sum_image (fun a ha c hc e ↦ hinj ha hc e),RfA]
  refine congrArg₂ (fun a c:E2[X] ↦ a - c) ?_ rfl
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_erase_image hinj (mem_range.1 hk),LbA,wA,prod_mul_distrib,← map_prod C,prod_inv_distrib]
theorem mulXsub_mod (z c:E2) {t:E2[X]} (ht:t.natDegree < 16) :
    ((X - C c) * t) %ₘ Nz z=X * t - C c * t - C (t.coeff 15) * Nz z:=by
  have hN:=Nz_monic z
  have hd:=natDegree_Nz z
  have e:(X - C c) * t=(X * t - C c * t - C (t.coeff 15) * Nz z) + C (t.coeff 15) * Nz z:=by ring
  rw [e,add_modByMonic,(modByMonic_eq_zero_iff_dvd hN).2 (dvd_mul_left _ _),add_zero,
    (modByMonic_eq_self_iff hN).2]
  rw [degree_eq_natDegree hN.ne_zero,hd]
  refine (degree_le_iff_coeff_zero _ 15).2 (fun m hm ↦ ?_) |>.trans_lt (by exact_mod_cast (by norm_num:15 < 16))
  have hm':16≤m:=by exact_mod_cast hm
  obtain ⟨m',rfl⟩ : ∃ m',m=m' + 1:=⟨m - 1,by lia⟩
  simp only [coeff_sub,coeff_X_mul,coeff_C_mul]
  rw [coeff_eq_zero_of_natDegree_lt (show t.natDegree < m' + 1 by lia),mul_zero,sub_zero]
  rcases Nat.lt_or_ge 15 m' with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by lia:(Nz z).natDegree < m' + 1),mul_zero,sub_zero,
      coeff_eq_zero_of_natDegree_lt (by lia:t.natDegree < m')]
  · obtain rfl:m'=15:=by lia
    rw [show 15 + 1=(Nz z).natDegree by rw [hd],hN.coeff_natDegree,mul_one,sub_self]
theorem mul_modByMonic_right (z:E2) (a t:E2[X]):(a * (t %ₘ Nz z)) %ₘ Nz z=(a * t) %ₘ Nz z:=by
  rw [modByMonic_congr (Nz_monic z)]
  rw [modByMonic_eq_sub_mul_div t (Nz z)]
  exact ⟨-(a * (t /ₘ Nz z)),by ring⟩
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.Rep
open RecursionFast Lvm Lvm.X Lvm6.X
theorem wf_fillPQ:WF fillPQ:=by
  have h:=wf_zeroIR
  unfold fillPQ; generalize zeroIR=z at h ⊢; generalize fillTabPQ=tab; exact ⟨h,wf_cpsIR tab⟩
theorem noLoopT_fillPQ:NoLoopT fillPQ:=by
  unfold fillPQ zeroIR; generalize zerosPQ=zs; generalize fillTabPQ=tab; exact ⟨trivial,noLoopT_cpsIR tab⟩
theorem hasOut_fillPQ:hasOut fillPQ=false:=by
  show (hasOut zeroIR || hasOut (cpsIR fillTabPQ))=false
  rw [hasOut_cpsIR]; rfl
theorem outs_fillPQ (t:ℕ):outs fillPQ t=0:=by
  show outs zeroIR t + outs (cpsIR fillTabPQ) t=0
  rw [outs_cpsIR]; rfl
theorem hasOutF_fillPQ:Lvm6.FD.hasOutF fillPQ=false:=by
  show (Lvm6.FD.hasOutF zeroIR || Lvm6.FD.hasOutF (cpsIR fillTabPQ))=false
  rw [Lvm6.Subfield32.hasOutF_cpsIR]; rfl
theorem blk_zero_le:blkSteps (zerosPQ.map fun z ↦ Prim.const z 0).length≤300:=by
  have h:=fillPQ_facts.2.2.2.2.2
  rw [List.length_map]
  unfold blkSteps; split <;> omega
theorem cost_fillPQ (t:ℕ):cost fillPQ t≤28000:=by
  have hc:=cost_cpsIR t fillTabPQ
  have hl:=fillPQ_facts.2.2.2.2.1
  have hz:=blk_zero_le
  unfold fillPQ zeroIR at *
  generalize fillTabPQ=tab at hc hl ⊢
  generalize zerosPQ=zs at hz ⊢
  show blkSteps _ + cost (cpsIR tab) t + 1≤28000
  omega
theorem kfix_sizeIR_fill_gen (zs:List ℕ) (tab:List (Bool × ℕ × ℕ))
    (hc:sizeIR (cpsIR tab)≤21 * tab.length + 4) (hl:tab.length≤1300)
    (hz:blkSteps (zs.map fun z ↦ Prim.const z 0).length≤300) :
    sizeIR (.seq (.blk (zs.map fun z ↦ Prim.const z 0)) (cpsIR tab))≤28000:=by
  show blkSteps _ + sizeIR (cpsIR tab) + 1≤28000
  omega
theorem sizeIR_fillPQ:sizeIR fillPQ≤28000 :=
  kfix_sizeIR_fill_gen zerosPQ fillTabPQ (sizeIR_cpsIR fillTabPQ) fillPQ_facts.2.2.2.2.1 blk_zero_le
theorem fillPQ_checked:Lvm6.Subfield32.Static.wellFormed fillPQ=true∧Lvm6.Subfield32.Static.fixed fillPQ=true ∧
    Lvm6.FD.hasOutF fillPQ=false∧cost fillPQ 0≤28000∧sizeIR fillPQ≤28000 :=
  ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).mpr wf_fillPQ,(Lvm6.Subfield32.Static.fixed_iff _).mpr noLoopT_fillPQ,
    hasOutF_fillPQ,cost_fillPQ 0,sizeIR_fillPQ⟩
end Lvm6.Whir.PQ.Rep
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset
def scB:ℕ:=8300000000
def xsB:ℕ:=scB
def scS:ℕ:=scB + 1024
def scM:ℕ:=scB + 100000000
def scEnd:ℕ:=scB + 2000000000
theorem map_ok:XGB.bDep < scB∧scEnd≤2 ^ 34∧regs≤Lvm6.Whir.PQ.Int.layD.mA ∧
    Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr <
      Lvm6.Whir.PQ.Int.layD.mX ∧
    Lvm6.Whir.PQ.Int.layD.mX + 696≤Lvm6.Whir.PQ.Int.layD.mY ∧
    Lvm6.Whir.PQ.Int.layD.mY + 696 * 32≤XGB.bDep∧xsB + 696≤scS∧scS≤scM∧scM≤scEnd:=by
  decide +kernel
def Checked (P:XIR) (C Z:ℕ):Prop :=
  Lvm6.Subfield32.Static.wellFormed P=true∧Lvm6.Subfield32.Static.fixed P=true ∧
    Lvm6.FD.hasOutF P=false∧cost P 0≤C∧sizeIR P≤Z
                                                   def cScan:ℕ:=85000000000000
         def zScan:ℕ:=60000
                                                def cWr:ℕ:=10000000000
         def zWr:ℕ:=6000
                                                     def cMat:ℕ:=87000000000000
         def zMat:ℕ:=110000
def bldOf (scan wr mat:XIR):XIR := .seq scan (.seq wr mat)
theorem checked_seq {P Q:XIR} {C Z C' Z':ℕ} (hP:Checked P C Z) (hQ:Checked Q C' Z') :
    Checked (.seq P Q) (C + C' + 1) (Z + Z' + 1):=by
  obtain ⟨w,f,o,c,z⟩:=hP
  obtain ⟨w',f',o',c',z'⟩:=hQ
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Lvm6.Subfield32.Static.wellFormed,w,w']
  · simp [Lvm6.Subfield32.Static.fixed,f,f']
  · simp [Lvm6.FD.hasOutF,o,o']
  · simp only [cost]; lia
  · simp only [sizeIR]; lia
theorem checked_bldOf {scan wr mat:XIR} (h2:Checked scan cScan zScan) (h3:Checked wr cWr zWr)
    (h4:Checked mat cMat zMat) :
    Checked (bldOf scan wr mat) (cScan + (cWr + cMat + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_seq h2 (checked_seq h3 h4)
theorem sizeIR_descPQ_x2PD :
    sizeIR (descPQ Lvm6.Whir.PQ.Int.x2PD (Lvm6.Subfield32.Desc.LvB FDep) Lvm6.XB.finXB)=292302:=by
  decide +kernel
theorem cost_descPQ_x2PD :
    cost (descPQ Lvm6.Whir.PQ.Int.x2PD (Lvm6.Subfield32.Desc.LvB FDep) Lvm6.XB.finXB) 0=27050897937112:=by
  decide +kernel
theorem descPQB_bldOf_size {scan wr mat:XIR} (h2:Checked scan cScan zScan) (h3:Checked wr cWr zWr)
    (h4:Checked mat cMat zMat) :
    sizeIR (descPQB (bldOf scan wr mat))≤512000∧cost (descPQB (bldOf scan wr mat)) 0≤200000000000000:=by
  obtain ⟨-,-,-,hc,hz⟩:=checked_bldOf h2 h3 h4
  have hf:=cost_fillPQ 0
  have hzf:=sizeIR_fillPQ
  have e1:sizeIR (descPQB (bldOf scan wr mat))=sizeIR fillPQ + (sizeIR (bldOf scan wr mat) + 292302 + 1) + 1:=by
    unfold descPQB; rw [sizeIR,sizeIR,sizeIR_descPQ_x2PD]
  have e2:cost (descPQB (bldOf scan wr mat)) 0 =
      cost fillPQ 0 + (cost (bldOf scan wr mat) 0 + 27050897937112 + 1) + 1:=by
    unfold descPQB; rw [cost,cost,cost_descPQ_x2PD]
  rw [e1,e2]
  simp only [cScan,cWr,cMat,zScan,zWr,zMat] at hc hz
  constructor <;> omega
def LogRS (l2:List Ev):Prop :=
  ∀ k < 306,(∃ x,l2[k]? = some (.read x))∨(∃ x,l2[k]? = some (.sample x))
noncomputable def wordOf (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)):Wd E2 (2 ^ 22) (0 + 4) :=
  (Lvm6.Whir.PQ.CNPD2.V2 bFmt).word (cs.take ((Lvm6.Whir.PQ.CNPD2.V2 bFmt).i + 1))
noncomputable def agreeOf (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)) (l2:List Ev):Finset (Fin (2 ^ 22)) :=
  agreeSet (Lvm6.Whir.PQ.CNPD2.V2 bFmt).N.dom ((Lvm6.Whir.PQ.CNPD2.V2 bFmt).N.Resp (decRv (l2Val l2)))
    ((Lvm6.Whir.PQ.CNPD2.V2 bFmt).N.qw (wordOf cs) o.s o.v (decBo (l2Val l2)) (gv (decGam (l2Val l2))))
def XsAt (M:Mem) (xs:ℕ→Fin (2 ^ 22)):Prop :=
  (∀ k < 696,(rd M (xsB + k)).toNat=xs k) ∧ ∀ k k',k < k'→k' < 696→xs k < xs k'
def ScanOK (scan:XIR):Prop :=
  ∀ (I:Array RecursionFast.Word) (s:St) (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)) (l2:List Ev),
    Inv s.M→2 ^ 34≤s.M.size→BldIn (Lvm6.Whir.PQ.CNPD2.V2 bFmt) s.M cs o l2 →
      (Inv (semXIR I scan s).M∧(semXIR I scan s).o=s.o ∧
        ∀ x,regs≤x→x < scB→ rd (semXIR I scan s).M x=rd s.M x) ∧
      (LogRS l2→Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2))→696≤(agreeOf cs o l2).card →
        ∃ xs:ℕ→Fin (2 ^ 22),(∀ k < 696,xs k∈agreeOf cs o l2)∧XsAt (semXIR I scan s).M xs)
def WriteOK (wr:XIR):Prop :=
  ∀ (I:Array RecursionFast.Word) (s:St),Inv s.M→2 ^ 34≤s.M.size →
    (Inv (semXIR I wr s).M∧(semXIR I wr s).o=s.o ∧
      ∀ x,regs≤x → ¬ (Lvm6.Whir.PQ.Int.layD.mX≤x∧x < Lvm6.Whir.PQ.Int.layD.mX + 696) →
        ¬ (Lvm6.Whir.PQ.Int.layD.mY≤x∧x < Lvm6.Whir.PQ.Int.layD.mY + 696 * 32) →
        rd (semXIR I wr s).M x=rd s.M x) ∧
    ∀ (W:Wd E2 (2 ^ 22) (0 + 4)) (xs:ℕ→Fin (2 ^ 22)),
      HoldsW s.M (XGB.wB6 2) 22 (0 + 4) W→XsAt s.M xs →
      (∀ k < 696,algebraMap BF64 E2 (rdK (semXIR I wr s).M (Lvm6.Whir.PQ.Int.layD.mX + k)) =
        Lvm6.Subfield32.Deployed.domE 22 (by norm_num) (xs k)) ∧
      ∀ k < 696,∀ u (i:Fin 2),
        rdK (semXIR I wr s).M (Lvm6.Whir.PQ.Int.layD.mY + 696 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k) =
          basisE2.coord i (W u (xs k))
def MatOK (mat:XIR):Prop :=
  ∀ (I:Array RecursionFast.Word) (s:St) (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)) (l2:List Ev),
    Inv s.M→2 ^ 34≤s.M.size→BldIn (Lvm6.Whir.PQ.CNPD2.V2 bFmt) s.M cs o l2 →
      (Inv (semXIR I mat s).M∧(semXIR I mat s).o=s.o ∧
        ∀ x,regs≤x→x < scM →
          ¬ (Lvm6.Whir.PQ.Int.layD.mA≤x ∧
            x < Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * Lvm6.Whir.PQ.Int.layD.nr) →
          rd (semXIR I mat s).M x=rd s.M x) ∧
      ∀ xs:ℕ→Fin (2 ^ 22),LogRS l2→Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2))→XsAt s.M xs →
        ∀ i < Lvm6.Whir.PQ.Int.layD.nr,∀ j≤Lvm6.Whir.PQ.Int.layD.dD,
          rdK (semXIR I mat s).M (Lvm6.Whir.PQ.Int.layD.mA + (Lvm6.Whir.PQ.Int.layD.dD + 1) * i + j) =
            AmatK bFmt (wordOf cs) o.s o.v (decBo (l2Val l2)) ((range 696).image xs) i j
theorem rdE2_congr {M M':Mem} {a:ℕ} (h0:rd M' a=rd M a) (h1:rd M' (a + 1)=rd M (a + 1)) :
    rdE2 M' a=rdE2 M a:=by
  unfold rdE2 rdK; rw [h0,h1]
def InCells (x:ℕ):Prop:=x < 2 ^ 26∨(XGB.wB6 2≤x∧x < XGB.wB6 2 + 2 * (2 ^ 22 * 2 ^ 4))
theorem bldIn_frame {V:FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 159} {M M':Mem}
    {cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)}
    {l2:List Ev} (hB:BldIn V M cs o l2) (hf : ∀ x,regs≤x→InCells x→ rd M' x=rd M x) :
    BldIn V M' cs o l2:=by
  have hw:XGB.wB6 2=2617245696:=rfl
  have hr:regs=256:=rfl
  have e : ∀ a,regs≤a→InCells a→InCells (a + 1)→ rdE2 M' a=rdE2 M a:=fun a h1 h2 h3 ↦
    rdE2_congr (hf a h1 h2) (hf (a + 1) (by lia) h3)
  refine ⟨fun p u ↦ ?_,fun k ↦ ?_,fun k hk ↦ ?_,fun k hk ev hev ↦ ?_⟩
  · have hu:=LeanVM.Protocol.Whir.bitsToNat_lt u
    have hp:=p.isLt
    rw [e _ (by lia) (Or.inr ⟨by lia,by simp only [hw] at *; norm_num at hu hp ⊢; lia⟩)
      (Or.inr ⟨by lia,by simp only [hw] at *; norm_num at hu hp ⊢; lia⟩)]
    exact hB.word p u
  · have:=k.isLt
    rw [e _ (by simp only [Rep.bS,hr]; lia) (Or.inl (by simp only [Rep.bS]; lia)) (Or.inl (by simp only [Rep.bS]; lia))]
    exact hB.smp k
  · rw [e _ (by simp only [Rep.bV,hr]; lia) (Or.inl (by simp only [Rep.bV]; lia)) (Or.inl (by simp only [Rep.bV]; lia))]
    exact hB.ans k hk
  · have h:=hB.evs k hk ev hev
    have ee:=e (bL2 + 2 * k) (by simp only [Rep.bL2,hr]; lia) (Or.inl (by simp only [Rep.bL2,Rep.nL2] at hk ⊢; lia))
      (Or.inl (by simp only [Rep.bL2,Rep.nL2] at hk ⊢; lia))
    cases ev <;> simp only [EvCell] at h ⊢ <;> first | trivial | rw [ee]; exact h
theorem rdK_congr {M M':Mem} {a:ℕ} (h:rd M' a=rd M a):rdK M' a=rdK M a:=by
  unfold rdK; rw [h]
theorem buildOK_bldOf (hdec:DecodeL2 bFmt) {scan wr mat:XIR} (h2:ScanOK scan) (h3:WriteOK wr)
    (h4:MatOK mat):BuildOK bFmt (bldOf scan wr mat):=by
  intro I s cs o l2 hInv hsz hB
  have hw:XGB.wB6 2=2617245696:=rfl
  have hr:regs=256:=rfl
  have hbD:XGB.bDep=3800000000:=rfl
  have hmA:Lvm6.Whir.PQ.Int.layD.mA=1000000000:=rfl
  have hmX:Lvm6.Whir.PQ.Int.layD.mX=2000000000:=rfl
  have hmY:Lvm6.Whir.PQ.Int.layD.mY=3000000000:=rfl
  have hnr:Lvm6.Whir.PQ.Int.layD.nr=512:=rfl
  have hdD:Lvm6.Whir.PQ.Int.layD.dD=440:=rfl
  have hscB:scB=8300000000:=rfl
  have hscM:scM=8400000000:=rfl
  obtain ⟨⟨i1,o1,f1⟩,r1⟩:=h2 I s cs o l2 hInv hsz hB
  set s1:=semXIR I scan s with hs1
  have hsz1:2 ^ 34≤s1.M.size:=by rw [hs1,size_sem]; exact hsz
  obtain ⟨⟨i2,o2,f2⟩,r2⟩:=h3 I s1 i1 hsz1
  set s2:=semXIR I wr s1 with hs2
  have hsz2:2 ^ 34≤s2.M.size:=by rw [hs2,size_sem]; exact hsz1
  have hB1:BldIn (Lvm6.Whir.PQ.CNPD2.V2 bFmt) s1.M cs o l2 :=
    bldIn_frame hB fun x hx hc ↦ f1 x hx (by unfold InCells at hc; omega)
  have hB2:BldIn (Lvm6.Whir.PQ.CNPD2.V2 bFmt) s2.M cs o l2 :=
    bldIn_frame hB1 fun x hx hc ↦ f2 x hx (by unfold InCells at hc; omega) (by unfold InCells at hc; omega)
  obtain ⟨⟨i3,o3,f3⟩,r3⟩:=h4 I s2 cs o l2 i2 hsz2 hB2
  set s3:=semXIR I mat s2 with hs3
  have hfin:semXIR I (bldOf scan wr mat) s=s3:=rfl
  rw [hfin]
  refine ⟨?_,i3,by rw [o3,o2,o1],fun x hx hx' hA hX hY ↦ ?_⟩
  swap
  · rw [f3 x hx (by lia) hA,f2 x hx hX hY,f1 x hx (by lia)]
  intro w σ bo γv rv hrun hΘ
  obtain ⟨hRS,hbo,hadm,hγ,hrv⟩:=hdec w σ o.s o.v l2 bo γv rv hrun
  subst hbo hγ hrv
  have hΘ':696≤(agreeOf cs o l2).card:=hΘ
  obtain ⟨xs,hxA,hxs⟩:=r1 hRS hadm hΘ'
  have hxs2:XsAt s2.M xs:=⟨fun k hk ↦ by
    rw [f2 _ (by simp only [xsB,hscB,hr]; lia) (by simp only [xsB,hscB,hmX]; lia)
      (by simp only [xsB,hscB,hmY]; lia)]
    exact hxs.1 k hk,hxs.2⟩
  have hinj:Set.InjOn xs ((range 696:Finset ℕ):Set ℕ):=by
    intro a ha c hc e
    simp only [coe_range,Set.mem_Iio] at ha hc
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (ne_of_lt (hxs.2 a c h hc))
    · exact absurd e (ne_of_gt (hxs.2 c a h ha))
  have hcard:((range 696).image xs).card=696:=by
    rw [card_image_of_injOn hinj,card_range]
  obtain ⟨hX,hY⟩:=r2 (wordOf cs) xs hB1.word hxs
  refine ⟨(range 696).image xs,fun x hx ↦ ?_,hcard,i3,by rw [hs3,size_sem]; exact hsz2,
    AmatK bFmt (wordOf cs) o.s o.v (decBo (l2Val l2)) ((range 696).image xs),xs,
    r3 xs hRS hadm hxs2,rfl,fun k hk ↦ ?_,fun k hk u i ↦ ?_,?_⟩
  · obtain ⟨k,hk,rfl⟩:=mem_image.1 hx
    exact hxA k (mem_range.1 hk)
  · have hk':k < 696:=hk
    rw [rdK_congr (f3 _ (by simp only [hmX,hr]; lia) (by simp only [hmX,hscM]; lia)
      (by simp only [hmX,hmA,hdD,hnr]; lia))]
    exact hX k hk'
  · have hk':k < 696:=hk
    have hu:=LeanVM.Protocol.Whir.bitsToNat_lt u
    have hi:=i.isLt
    have hΘv:(Lvm6.Whir.PQ.CNPD2.V2 bFmt).N.Θ=696:=rfl
    rw [hΘv]
    rw [rdK_congr (f3 _ (by simp only [hmY,hr]; lia) (by simp only [hmY,hscM]; norm_num at hu ⊢; lia)
      (by simp only [hmY,hmA,hdD,hnr]; lia))]
    exact hY k hk' u i
  · exact span_kerD_K bFmt (wordOf cs) o.s o.v (decBo (l2Val l2)) (gv (decGam (l2Val l2)))
      ((range 696).image xs) hcard hadm (by rw [hnr]; norm_num)
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset Polynomial Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
                                     def mXK:ℕ:=scM
                                      def mW:ℕ:=scM + 1024
                                                      def mStage:ℕ:=scM + 2048
                                    def mSF:ℕ:=scM + 100000
def WOut (M:Mem) (xs:ℕ→Fin (2 ^ 22)):Prop :=
  ∀ k < 696,algebraMap BF64 E2 (rdK M (mXK + k))=XA xs k∧algebraMap BF64 E2 (rdK M (mW + k))=wA xs k
def StageOK (M:Mem) (g:Wd E2 (2 ^ 22) (0 + 4)) (xs:ℕ→Fin (2 ^ 22)) (s:Fin (159 + 1)→E2)
    (v:List E2) (bo:OutD):Prop :=
  (∀ r (hr:r < 80),∀ j < 441,rdE2 M (mStage + 2 * (441 * r + j)) =
      RsA g xs (coinD bFmt s ⟨r,hr⟩).1.1 (s (ixa ⟨r,hr⟩)) (v.getD r 0) j) ∧
    ∀ kk < 16,∀ j < 441,rdE2 M (mStage + 2 * (441 * (80 + kk) + j))=(RfA g xs bo j).coeff kk
def SFOK (sf:XIR):Prop :=
  ∀ (I:Array RecursionFast.Word) (s:St) (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)) (l2:List Ev),
    Inv s.M→2 ^ 34≤s.M.size→BldIn (Lvm6.Whir.PQ.CNPD2.V2 bFmt) s.M cs o l2 →
      (Inv (semXIR I sf s).M∧(semXIR I sf s).o=s.o ∧
        ∀ x,regs≤x→(x < mStage∨(mStage + 2 * (96 * 441)≤x∧x < mSF)) →
          rd (semXIR I sf s).M x=rd s.M x) ∧
      ∀ xs:ℕ→Fin (2 ^ 22),LogRS l2→admD (decBo (l2Val l2))→XsAt s.M xs→WOut s.M xs →
        StageOK (semXIR I sf s).M (wordOf cs) xs o.s o.v (decBo (l2Val l2))
theorem iface_ok:mStage + 2 * (96 * 441)≤scM + 90000∧scM + 90000≤mSF∧mSF < scEnd ∧
    xsB + 696≤mXK:=by decide
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine
         def cvS:ℕ:=144
         def cvD:ℕ:=145
         def cvA:ℕ:=146
         def cvW:ℕ:=150
         def cvW2:ℕ:=151
         def cvV:ℕ:=152
         def cvM:ℕ:=153
         def cv32:ℕ:=154
         def c257:ℕ:=157
         def c514:ℕ:=158
         def c771:ℕ:=159
         def c2:ℕ:=155
         def cvZ:ℕ:=147
         def cvC1:ℕ:=140
         def cvN1:ℕ:=141
         def cvC2:ℕ:=142
         def cvN2:ℕ:=143
                        def decW (r:ℕ):XIR:=basisCode r gates.reverse
                        def encW (r:ℕ):XIR:=basisCode r gates
theorem gatesR_bounded : ∀ g∈gates.reverse,g.Good∧g.bit < 64 :=
  fun g hg ↦ gates_bounded g (List.mem_reverse.1 hg)
theorem and_mask_toWord {a:ℕ} (ha:a < 2 ^ 64) :
    XOp.and.eval (toWord a) (toWord (2 ^ 32 - 1))=toWord (a % 2 ^ 32):=by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and,toNat_toWord ha,toNat_toWord (by norm_num),Nat.and_two_pow_sub_one_eq_mod,
    toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]
theorem lok_basis' (r:ℕ) (hr:r < regs) : ∀ gs,LoK (basisCode r gs)
  | [] => by simp [basisCode,LoK]
  | g :: gs => ⟨fun p hp => by
      simp only [shearCode,List.mem_cons,List.not_mem_nil,or_false] at hp
      simp only [regs] at hr
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prim.dst,regs] <;> omega,
    lok_basis' r hr gs⟩
theorem encStore_sem (I:Array Word) (s:St) (hM:Inv s.M) {p x h:ℕ} (hp:p≠cvV) (hp7:p≠7)
    (hp8:p≠8) (hpr:p < regs) (hpT:p≠cTmp) (hV:rd s.M cvV=toWord h) (hh:h < 2 ^ 64)
    (hP:rd s.M p=toWord x) (hx:regs≤x) (hx2:x < 2 ^ 64) (hxs:x < s.M.size) :
    rdK (semXIR I (.seq (encW cvV) (.store p cvV)) s).M x=point h ∧
      (∀ i,i≠x→ regs≤ i→ rd (semXIR I (.seq (encW cvV) (.store p cvV)) s).M i=rd s.M i) ∧
      (∀ i < regs,i≠cvV→i≠7→i≠8→i≠cTmp →
        rd (semXIR I (.seq (encW cvV) (.store p cvV)) s).M i=rd s.M i) ∧
      Inv (semXIR I (.seq (encW cvV) (.store p cvV)) s).M:=by
  rw [semXIR_seq]
  set s1:=semXIR I (encW cvV) s with hs1
  have hwf:WF (encW cvV):=basis_wf cvV (by decide) gates
  have hM1:Inv s1.M:=inv_sem I hwf hM
  have hv1:rd s1.M cvV=toWord (encode h):=by
    rw [hs1,encW,basis_sem cvV (by decide) (by decide) gates gates_bounded I s hM,hV,toNat_toWord hh]; rfl
  have hp1:rd s1.M p=toWord x:=by
    rw [hs1,encW,basis_get cvV p (by decide) hpr hp hp7 hp8 gates I s hM,hP]
  have hsz:x < s1.M.size:=by rw [hs1,size_sem]; exact hxs
  obtain ⟨st1,st2,st3⟩:=store_sem I s1 hM1 (v:=cvV) hpT (by decide) hp1 hx hx2 hsz
  refine ⟨?_,fun i hi hir ↦ ?_,fun i hi h1 h2 h3 h4 ↦ ?_,st3⟩
  · rw [rdK_toWord (st1.trans hv1)]; rfl
  · rw [st2 i hi (by simp only [cTmp,regs] at *; lia),hs1]
    exact hframeK I _ s (lok_basis' cvV (by decide) gates) i hir
  · rw [st2 i (by lia) h4,hs1,encW,basis_get cvV i (by decide) hi h1 h2 h3 gates I s hM]
def halfC (kr orr:ℕ):XIR :=
  .seq (.blk [.op .shr cvV cvW kr,.op .and cvV cvV cvM,.op .add cvA cvD orr])
    (.seq (encW cvV) (.store cvA cvV))
theorem halfC_wf (kr orr:ℕ):WF (halfC kr orr) :=
  ⟨by simp [WF,Prim.dst,cvV,cvA],basis_wf cvV (by decide) gates,by simp [WF,cvA,cTmp]⟩
theorem halfC_sem (I:Array Word) (s:St) (hM:Inv s.M) {kr orr w k d o:ℕ} (hor:orr≠cvV)
    (hW:rd s.M cvW=toWord w) (hw:w < 2 ^ 64) (hK:rd s.M kr=toWord k) (hk:k < 64)
    (hMk:rd s.M cvM=toWord (2 ^ 32 - 1)) (hD:rd s.M cvD=toWord d) (hO:rd s.M orr=toWord o)
    (hx:regs≤d + o) (hx2:d + o < 2 ^ 64) (hxs:d + o < s.M.size) :
    rdK (semXIR I (halfC kr orr) s).M (d + o)=point (w / 2 ^ k % 2 ^ 32) ∧
      (∀ i,i≠cvV→i≠cvA→i≠7→i≠8→i≠cTmp→i≠d + o →
        rd (semXIR I (halfC kr orr) s).M i=rd s.M i) ∧
      Inv (semXIR I (halfC kr orr) s).M:=by
  rw [halfC,semXIR_seq]
  set s1:=semXIR I (.blk [.op .shr cvV cvW kr,.op .and cvV cvV cvM,.op .add cvA cvD orr]) s with hs1
  have hz:256≤s.M.size:=hM.1
  have hM1:Inv s1.M:=inv_sem I (halfC_wf kr orr).1 hM
  have hsz:s1.M.size=s.M.size:=by rw [hs1,semBlk]; simp [runPrims,Prim.run,List.foldl]
  have hv:rd s1.M cvV=toWord (w / 2 ^ k % 2 ^ 32):=by
    rw [hs1,semBlk]
    simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,cvV,cvA,cvW,cvM,cvD]; omega)) only
      [runPrims,List.foldl,Prim.run,rd_set_self,rd_set_ne,hW,hK,rd_set_ne hor.symm,hMk]
    rw [shr_toWord hw hk,and_mask_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) hw)]
  have ha:rd s1.M cvA=toWord (d + o):=by
    rw [hs1,semBlk]
    simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,cvV,cvA,cvW,cvM,cvD]; omega)) only
      [runPrims,List.foldl,Prim.run,rd_set_self,rd_set_ne,rd_set_ne hor.symm,hD,hO,add_toWord]
  have hf1 : ∀ i,i≠cvV→i≠cvA→ rd s1.M i=rd s.M i:=fun i h1 h2 ↦ by
    rw [hs1,semBlk]
    refine rd_runPrims_of_not_writes (fun p hp ↦ ?_) _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega
  obtain ⟨e1,e2,e3,e4⟩:=encStore_sem I s1 hM1 (p:=cvA) (by decide) (by decide) (by decide)
    (by decide) (by decide) hv (by
      exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)) ha hx hx2 (hsz ▸ hxs)
  refine ⟨e1,fun i h1 h2 h3 h4 h5 h6 ↦ ?_,e4⟩
  rcases Nat.lt_or_ge i regs with hi | hi
  · rw [e3 i hi h1 h3 h4 h5,hf1 i h1 h2]
  · rw [e2 i h6 hi,hf1 i h1 h2]
def Fr (M M':Mem) (S:ℕ→Prop):Prop := ∀ i,¬ S i→ rd M' i=rd M i
theorem Fr.trans {M1 M2 M3:Mem} {S T:ℕ→Prop} (h1:Fr M1 M2 S) (h2:Fr M2 M3 T) :
    Fr M1 M3 (fun i ↦ S i∨T i):=fun i hi ↦ by
  rw [h2 i (fun h ↦ hi (Or.inr h)),h1 i (fun h ↦ hi (Or.inl h))]
theorem Fr.mono {M M':Mem} {S T:ℕ→Prop} (h:Fr M M' S) (hST : ∀ i,S i→T i):Fr M M' T :=
  fun i hi ↦ h i (fun h' ↦ hi (hST i h'))
theorem decode_lt' (w:Word):decode w.toNat < 2 ^ 64 :=
  change_bounded (fun s hs ↦ gates_good s (List.mem_reverse.mp hs)) w.isLt
def ldDec (pr:ℕ):XIR := .seq (.load cvW pr) (decW cvW)
theorem ldDec_wf (pr:ℕ):WF (ldDec pr):=⟨by simp [WF,cvW],basis_wf cvW (by decide) _⟩
theorem ldDec_sem (I:Array Word) (s:St) (hM:Inv s.M) {pr a:ℕ} (hP:rd s.M pr=toWord a)
    (ha:a < 2 ^ 64) :
    rd (semXIR I (ldDec pr) s).M cvW=toWord (decode (rd s.M a).toNat) ∧
      Fr s.M (semXIR I (ldDec pr) s).M (fun i ↦ i=cvW∨i=7∨i=8) ∧
      Inv (semXIR I (ldDec pr) s).M:=by
  rw [ldDec,semXIR_seq]
  obtain ⟨l1,l2,l3⟩:=load_sem I s hM (d:=cvW) (by decide) (by decide) hP ha
  refine ⟨?_,fun i hi ↦ ?_,inv_sem I (basis_wf cvW (by decide) _) l3⟩
  · rw [decW,basis_sem cvW (by decide) (by decide) _ gatesR_bounded I _ l3,l1]; rfl
  · simp only [not_or] at hi
    rcases Nat.lt_or_ge i regs with h | h
    · rw [decW,basis_get cvW i (by decide) h hi.1 hi.2.1 hi.2.2 _ I _ l3,l2 i hi.1]
    · rw [decW,hframeK I _ _ (lok_basis' cvW (by decide) _) i h,l2 i hi.1]
def CK (M:Mem):Prop :=
  rd M cvZ=toWord 0∧rd M cv32=toWord 32∧rd M cvM=toWord (2 ^ 32 - 1)∧rd M c257=toWord 441 ∧
    rd M c514=toWord 882∧rd M c771=toWord 1323∧rd M c2=toWord 2
def cvBody:XIR :=
  .seq (ldDec cvS) (.seq (halfC cvZ cvZ) (.seq (halfC cv32 c257) (.seq (.blk [.op .add cvA cvS cOne])
    (.seq (ldDec cvA) (.seq (halfC cvZ c514) (.seq (halfC cv32 c771)
      (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne])))))))
theorem cvBody_wf:WF cvBody :=
  ⟨ldDec_wf _,halfC_wf _ _,halfC_wf _ _,by simp [WF,Prim.dst,cvA],ldDec_wf _,halfC_wf _ _,
    halfC_wf _ _,by simp [WF,Prim.dst,cvS,cvD]⟩
def BW (d i:ℕ):Prop :=
  i=cvW∨i=7∨i=8∨i=cvV∨i=cvA∨i=cTmp∨i=cvS∨i=cvD∨i=d∨i=d + 441 ∨
    i=d + 882∨i=d + 1323
theorem codeHalf_rd (M:Mem) (p:ℕ) (t:Fin 4):codeHalf (rdE2 M p) t =
    (if (t:ℕ) < 2 then decode (rd M p).toNat else decode (rd M (p + 1)).toNat) / 2 ^ (32 * ((t:ℕ) % 2)) %
      2 ^ 32:=rfl
theorem one_toWord:(1:Word)=toWord 1:=rfl
theorem add1_sem (I:Array Word) (s:St) {a b c:ℕ} (ha:4≤a) (har:a < regs) (hz:regs≤s.M.size) :
    rd (semXIR I (.blk [.op .add a b c]) s).M a=XOp.add.eval (rd s.M b) (rd s.M c) ∧
      Fr s.M (semXIR I (.blk [.op .add a b c]) s).M (fun i ↦ i=a):=by
  refine ⟨?_,fun i hi ↦ ?_⟩
  · rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]; exact rd_set_self (by simp only [regs] at *; lia)
  · rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]; exact rd_set_ne (Ne.symm hi)
private theorem lane_read {a b d:ℕ} (M:Mem)
    (h0:rdK M (d+0)=point (a / 2^0 % 2^32))
    (h1:rdK M (d+441)=point (a / 2^32 % 2^32))
    (h2:rdK M (d+882)=point (b / 2^0 % 2^32))
    (h3:rdK M (d+1323)=point (b / 2^32 % 2^32))
    (t:Fin 4) :
    rdK M (d + 441 * t)=point ((if (t:ℕ)<2 then a else b) / 2^(32*((t:ℕ)%2)) % 2^32):=by
  rcases t with ⟨t,ht⟩
  interval_cases t
  · simp only [Nat.reduceLT,Nat.reduceMod,Nat.reduceMul,↓reduceIte]; exact h0
  · simp only [Nat.reduceLT,Nat.reduceMod,Nat.reduceMul,↓reduceIte]; exact h1
  · simp only [Nat.reduceLT,Nat.reduceMod,Nat.reduceMul,↓reduceIte]; exact h2
  · simp only [Nat.reduceLT,Nat.reduceMod,Nat.reduceMul,↓reduceIte]; exact h3
private theorem lane_above {d i o:ℕ} (hd:256≤d) (hi:i<256) : i≠d+o:=
  Nat.ne_of_lt (hi.trans_le (hd.trans (Nat.le_add_right _ _)))
private theorem cv_stages (I:Array Word) (s:St) (hM:Inv s.M) (hK:CK s.M) {p d:ℕ}
    (hS:rd s.M cvS=toWord p) (hD:rd s.M cvD=toWord d) (hd:regs≤d) (hdp:d + 1323 < p)
    (hp:p + 2 < 2 ^ 40) (hds:d + 1323 < s.M.size)
    (loadPart:ℕ→XIR) (halfPart:ℕ→ℕ→XIR) (unpack:ℕ→ℕ)
    (bound:∀ w:Word,unpack w.toNat < 2^64)
    (ld:∀ (s:St) (hM:Inv s.M) {pr a:ℕ} (hP:rd s.M pr=toWord a)
    (ha:a < 2 ^ 64) ,
    rd (semXIR I (loadPart pr) s).M cvW=toWord (unpack (rd s.M a).toNat) ∧
      Fr s.M (semXIR I (loadPart pr) s).M (fun i ↦ i=cvW∨i=7∨i=8) ∧
      Inv (semXIR I (loadPart pr) s).M)
    (half:∀ (s:St) (hM:Inv s.M) {kr orr w k d o:ℕ} (hor:orr≠cvV)
    (hW:rd s.M cvW=toWord w) (hw:w < 2 ^ 64) (hK:rd s.M kr=toWord k) (hk:k < 64)
    (hMk:rd s.M cvM=toWord (2 ^ 32 - 1)) (hD:rd s.M cvD=toWord d) (hO:rd s.M orr=toWord o)
    (hx:regs≤d + o) (hx2:d + o < 2 ^ 64) (hxs:d + o < s.M.size) ,
    rdK (semXIR I (halfPart kr orr) s).M (d + o)=point (w / 2 ^ k % 2 ^ 32) ∧
      (∀ i,i≠cvV→i≠cvA→i≠7→i≠8→i≠cTmp→i≠d + o →
        rd (semXIR I (halfPart kr orr) s).M i=rd s.M i) ∧
      Inv (semXIR I (halfPart kr orr) s).M)
    (unpackCode:∀ t:Fin 4,codeHalf (rdE2 s.M p) t =
      (if (t:ℕ) < 2 then unpack (rd s.M p).toNat else unpack (rd s.M (p+1)).toNat) /
        2 ^ (32*((t:ℕ)%2)) % 2^32) :
    let program:XIR:=.seq (loadPart cvS) (.seq (halfPart cvZ cvZ) (.seq (halfPart cv32 c257) (.seq (.blk [.op .add cvA cvS cOne])
    (.seq (loadPart cvA) (.seq (halfPart cvZ c514) (.seq (halfPart cv32 c771)
      (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne])))))))
    (∀ t:Fin 4,rdK (semXIR I program s).M (d + 441 * t)=point (codeHalf (rdE2 s.M p) t)) ∧
      rd (semXIR I program s).M cvS=toWord (p + 2)∧rd (semXIR I program s).M cvD=toWord (d + 1) ∧
      Fr s.M (semXIR I program s).M (BW d)∧Inv (semXIR I program s).M:=by
  obtain ⟨kZ,k32,kM,k257,k514,k771,k2⟩:=hK
  have hz:regs≤s.M.size:=hM.1
  have hd':256≤d:=hd
  have h1:rd s.M cOne=toWord 1:=hM.2 0 (by decide)
  dsimp only
  simp only [semXIR_seq]
  obtain ⟨a1,f1,i1⟩:=ld s hM hS (by lia)
  have z1:(semXIR I (loadPart cvS) s).M.size=s.M.size:=size_sem ..
  generalize semXIR I (loadPart cvS) s=s1 at a1 f1 i1 z1 ⊢
  obtain ⟨b2,f2,i2⟩:=half s1 i1 (kr:=cvZ) (orr:=cvZ) (k:=0) (d:=d) (o:=0) (by decide)
    a1 (bound _) (by rw [f1 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),kZ]) (by norm_num) (by rw [f1 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),kM])
    (by rw [f1 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),hD]) (by rw [f1 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),kZ]) (by lia) (by lia) (by lia)
  have z2:(semXIR I (halfPart cvZ cvZ) s1).M.size=s.M.size:=(size_sem ..).trans z1
  generalize semXIR I (halfPart cvZ cvZ) s1=s2 at b2 f2 i2 z2 ⊢
  have f2':Fr s1.M s2.M (fun i ↦ i=cvV∨i=cvA∨i=7∨i=8∨i=cTmp∨i=d + 0) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f2 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e2:=f1.trans f2'
  obtain ⟨b3,f3,i3⟩:=half s2 i2 (kr:=cv32) (orr:=c257) (k:=32) (d:=d) (o:=441)
    (by decide) (by rw [f2' _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide))]; exact a1) (bound _) (by rw [e2 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),k32]) (by norm_num)
    (by rw [e2 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),kM]) (by rw [e2 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),hD]) (by rw [e2 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),k257]) (by lia)
    (by lia) (by lia)
  have z3:(semXIR I (halfPart cv32 c257) s2).M.size=s.M.size:=(size_sem ..).trans z2
  generalize semXIR I (halfPart cv32 c257) s2=s3 at b3 f3 i3 z3 ⊢
  have f3':Fr s2.M s3.M (fun i ↦ i=cvV∨i=cvA∨i=7∨i=8∨i=cTmp∨i=d + 441) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f3 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e3:=e2.trans f3'
  obtain ⟨b4,f4⟩:=add1_sem I s3 (a:=cvA) (b:=cvS) (c:=cOne) (by decide) (by decide) (z3 ▸ hz)
  rw [e3 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),e3 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),hS,h1,add_toWord] at b4
  have i4:Inv (semXIR I (.blk [.op .add cvA cvS cOne]) s3).M:=inv_sem I (by simp [WF,Prim.dst,cvA]) i3
  have z4:(semXIR I (.blk [.op .add cvA cvS cOne]) s3).M.size=s.M.size:=(size_sem ..).trans z3
  generalize semXIR I (.blk [.op .add cvA cvS cOne]) s3=s4 at b4 f4 i4 z4 ⊢
  have e4:=e3.trans f4
  obtain ⟨a5,f5,i5⟩:=ld s4 i4 b4 (by lia)
  rw [e4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,not_or] at ⊢; omega)))] at a5
  have z5:(semXIR I (loadPart cvA) s4).M.size=s.M.size:=(size_sem ..).trans z4
  generalize semXIR I (loadPart cvA) s4=s5 at a5 f5 i5 z5 ⊢
  have e5:=e4.trans f5
  obtain ⟨b6,f6,i6⟩:=half s5 i5 (kr:=cvZ) (orr:=c514) (k:=0) (d:=d) (o:=882) (by decide)
    a5 (bound _) (by rw [e5 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),kZ]) (by norm_num) (by rw [e5 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),kM])
    (by rw [e5 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),hD]) (by rw [e5 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),k514]) (by lia) (by lia) (by lia)
  have z6:(semXIR I (halfPart cvZ c514) s5).M.size=s.M.size:=(size_sem ..).trans z5
  generalize semXIR I (halfPart cvZ c514) s5=s6 at b6 f6 i6 z6 ⊢
  have f6':Fr s5.M s6.M (fun i ↦ i=cvV∨i=cvA∨i=7∨i=8∨i=cTmp∨i=d + 882) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f6 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e6:=e5.trans f6'
  obtain ⟨b7,f7,i7⟩:=half s6 i6 (kr:=cv32) (orr:=c771) (k:=32) (d:=d) (o:=1323)
    (by decide) (by rw [f6' _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide))]; exact a5) (bound _) (by rw [e6 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),k32]) (by norm_num)
    (by rw [e6 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),kM]) (by rw [e6 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),hD]) (by rw [e6 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),k771]) (by lia)
    (by lia) (by lia)
  have z7:(semXIR I (halfPart cv32 c771) s6).M.size=s.M.size:=(size_sem ..).trans z6
  generalize semXIR I (halfPart cv32 c771) s6=s7 at b7 f7 i7 z7 ⊢
  have f7':Fr s6.M s7.M (fun i ↦ i=cvV∨i=cvA∨i=7∨i=8∨i=cTmp∨i=d + 1323) :=
    fun i hi ↦ by simp only [not_or] at hi; exact f7 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have e7:=e6.trans f7'
  have z7':regs≤s7.M.size:=z7 ▸ hz
  have hS7:rd s7.M cvS=toWord p:=by rw [e7 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),hS]
  have hD7:rd s7.M cvD=toWord d:=by rw [e7 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),hD]
  have h27:rd s7.M c2=toWord 2:=by rw [e7 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),k2]
  have h17:rd s7.M cOne=toWord 1:=by rw [e7 _ (by simp only [not_or]; repeat' first | apply And.intro | decide | exact lane_above hd' (by decide)),h1]
  have i8:Inv (semXIR I (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne]) s7).M :=
    inv_sem I (by simp [WF,Prim.dst,cvS,cvD]) i7
  have f8:Fr s7.M (semXIR I (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne]) s7).M
      (fun i ↦ i=cvS∨i=cvD):=fun i hi ↦ by
    simp only [not_or] at hi
    rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (Ne.symm hi.2),rd_set_ne (Ne.symm hi.1)]
  have b8S:rd (semXIR I (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne]) s7).M cvS=toWord (p + 2):=by
    rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_self (by simp only [Array.size_setIfInBounds,cvS,regs] at *; lia),
      hS7,h27,add_toWord]
  have b8D:rd (semXIR I (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne]) s7).M cvD=toWord (d + 1):=by
    rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,cvD,regs] at *; lia),rd_set_ne (by decide),
      rd_set_ne (by decide),hD7,h17,add_toWord]
  generalize semXIR I (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne]) s7=s8 at i8 f8 b8S b8D ⊢
  have e8:=e7.trans f8
  refine ⟨fun t ↦ ?_,b8S,b8D,e8.mono (fun i hi ↦ by simp only [BW]; lia),i8⟩
  have r0:rdK s8.M (d + 0)=rdK s2.M (d + 0):=by unfold rdK; rw [(f3'.trans f4 |>.trans f5 |>.trans f6' |>.trans f7' |>.trans f8) _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,not_or] at ⊢; omega)))]
  have r1:rdK s8.M (d + 441)=rdK s3.M (d + 441):=by unfold rdK; rw [(f4.trans f5 |>.trans f6' |>.trans f7' |>.trans f8) _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,not_or] at ⊢; lia)))]
  have r2:rdK s8.M (d + 882)=rdK s6.M (d + 882):=by unfold rdK; rw [(f7'.trans f8) _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,not_or] at ⊢; lia)))]
  have r3:rdK s8.M (d + 1323)=rdK s7.M (d + 1323):=by unfold rdK; rw [f8 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,not_or] at ⊢; lia)))]
  rw [unpackCode]
  exact lane_read s8.M (r0.trans b2) (r1.trans b3) (r2.trans b6) (r3.trans b7) t
theorem cvBody_sem (I:Array Word) (s:St) (hM:Inv s.M) (hK:CK s.M) {p d:ℕ}
    (hS:rd s.M cvS=toWord p) (hD:rd s.M cvD=toWord d) (hd:regs≤d) (hdp:d + 1323 < p)
    (hp:p + 2 < 2 ^ 40) (hds:d + 1323 < s.M.size) :
    (∀ t:Fin 4,rdK (semXIR I cvBody s).M (d + 441 * t)=point (codeHalf (rdE2 s.M p) t)) ∧
      rd (semXIR I cvBody s).M cvS=toWord (p + 2)∧rd (semXIR I cvBody s).M cvD=toWord (d + 1) ∧
      Fr s.M (semXIR I cvBody s).M (BW d)∧Inv (semXIR I cvBody s).M:=
  cv_stages I s hM hK hS hD hd hdp hp hds ldDec halfC decode decode_lt'
    (ldDec_sem I) (halfC_sem I) (codeHalf_rd s.M p)
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM in
theorem loopK_invB (I:Array Word) {c n K:ℕ} (b:XIR) (hb:WF b) (P:ℕ→Mem→Prop)
    (s:St) (hM:Inv s.M) (hc:4 < c) (hcr:c < regs) (hn:n≠c)
    (hN:rd s.M n=toWord K) (hK:K < 2 ^ 64)
    (hP : ∀ j M M',(∀ i,i≠c→i≠cTmp→ rd M' i=rd M i)→M'.size=M.size→P j M →
      P j M')
    (h0:P 0 s.M)
    (hstep : ∀ j (s':St),j < K→Inv s'.M→P j s'.M→P (j + 1) (semXIR I b s').M) :
    P K (semXIR I (.loopK c n (toWord K) b) s).M∧Inv (semXIR I (.loopK c n (toWord K) b) s).M:=by
  have:=loopK_run I b (fun j (s':St) => Inv s'.M∧P j s'.M) s hM hc hcr hn hN hK
    ⟨inv_entryK hM hc,hP 0 _ _ (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2))
      (size_entryK ..) h0⟩
    (fun j (s':St) hj ⟨h1,h2⟩ => ⟨inv_decS (inv_sem I hb h1) (by lia),
      hP (j + 1) _ _ (fun i hi _ => rd_decS (Ne.symm hi) _) (size_decS ..) (hstep j s' hj h1 h2)⟩)
  exact ⟨this.2,this.1⟩
                  def mA0:ℕ:=1000000000
theorem mA0_eq:Lvm6.Whir.PQ.Int.layD.mA=mA0:=rfl
def cvRow:XIR :=
  .seq (.blk [.const cvN2 (toWord 441)]) (.seq (.loopK cvC2 cvN2 (toWord 441) cvBody)
    (.blk [.op .add cvD cvD c771]))
def cvInit:List Prim :=
  [.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0),
      .const cv32 (toWord 32),.const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),
      .const c514 (toWord 882),.const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)]
def convC:XIR := .seq (.blk cvInit) (.loopK cvC1 cvN1 (toWord 96) cvRow)
def QC (M0:Mem) (r j hi:ℕ) (M:Mem):Prop :=
  CK M∧rd M cvS=toWord (mStage + 882 * r + 2 * j)∧rd M cvD=toWord (mA0 + 1764 * r + j) ∧
    2 ^ 34≤M.size∧(∀ x,regs≤x → ¬ (mA0≤x∧x < hi)→ rd M x=rd M0 x) ∧
    ∀ r' j' (t:Fin 4),(r' < r∨(r'=r∧j' < j))→j' < 441 →
      rdK M (mA0 + 1764 * r' + j' + 441 * t)=point (codeHalf (rdE2 M0 (mStage + 2 * (441 * r' + j'))) t)
theorem QC_congr {M0 M M':Mem} {r j hi:ℕ} (h : ∀ i,(regs≤ i∨i=cvZ∨i=cv32∨i=cvM∨i=c257 ∨
    i=c514∨i=c771∨i=c2∨i=cvS∨i=cvD)→ rd M' i=rd M i) (hs:M'.size=M.size)
    (hQ:QC M0 r j hi M):QC M0 r j hi M':=by
  obtain ⟨⟨k1,k2,k3,k4,k5,k6,k7⟩,hS,hD,hz,hf,hd⟩:=hQ
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,hs ▸ hz,fun x hx hn ↦ ?_,fun r' j' t h1 h2 ↦ ?_⟩
  · rw [h _ (Or.inr (Or.inl rfl))]; exact k1
  · rw [h _ (Or.inr (Or.inr (Or.inl rfl)))]; exact k2
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact k3
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact k4
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact k5
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; exact k6
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))]; exact k7
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]; exact hS
  · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))]; exact hD
  · rw [h x (Or.inl hx),hf x hx hn]
  · have hr:regs≤mA0 + 1764 * r' + j' + 441 * ↑t:=by
      have:regs≤mA0:=by decide
      lia
    unfold rdK; rw [h _ (Or.inl hr)]; exact hd r' j' t h1 h2
theorem QC_mono {M0 M:Mem} {r j hi hi':ℕ} (h:hi≤hi') (hQ:QC M0 r j hi M):QC M0 r j hi' M :=
  ⟨hQ.1,hQ.2.1,hQ.2.2.1,hQ.2.2.2.1,fun x hx hn ↦ hQ.2.2.2.2.1 x hx (fun ⟨a,b⟩ ↦ hn ⟨a,by lia⟩),
    hQ.2.2.2.2.2⟩
theorem cvBody_step (I:Array Word) (M0:Mem) {r j:ℕ} (hr:r < 96) (hj:j < 441) (s:St)
    (hM:Inv s.M) (hQ:QC M0 r j (mA0 + 1764 * r + 1323 + j) s.M) :
    QC M0 r (j + 1) (mA0 + 1764 * r + 1323 + (j + 1)) (semXIR I cvBody s).M:=by
  obtain ⟨hK,hS,hD,hz,hf,hd⟩:=hQ
  have hz':17179869184≤s.M.size:=hz
  have e1:mStage=8400002048:=rfl
  have e2:mA0=1000000000:=rfl
  have e3:regs=256:=rfl
  obtain ⟨b1,b2,b3,b4,-⟩:=cvBody_sem I s hM hK (p:=mStage + 882 * r + 2 * j) (d:=mA0 + 1764 * r + j)
    hS hD (by lia) (by lia) (by rw [show (2:ℕ) ^ 40=1099511627776 by norm_num]; lia) (by lia)
  obtain ⟨k1,k2,k3,k4,k5,k6,k7⟩:=hK
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,fun x hx hn ↦ ?_,fun r' j' t h1 h2 ↦ ?_⟩
  · rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]; exact k1
  · rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]; exact k2
  · rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]; exact k3
  · rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]; exact k4
  · rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]; exact k5
  · rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]; exact k6
  · rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]; exact k7
  · rw [b2]; congr 1
  · rw [b3]; rfl
  · rw [size_sem]; exact hz
  · have hx':256≤x:=hx
    rw [b4 x (by simp only [mA0] at hn; ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; omega))),hf x hx (fun ⟨a,b⟩ ↦ hn ⟨a,by lia⟩)]
  · have ht:=t.isLt
    rcases (show (r' < r∨(r'=r∧j' < j))∨(r'=r∧j'=j) by lia) with h | ⟨rfl,rfl⟩
    · unfold rdK
      rw [b4 _ (by ((simp only [cvW,cvV,cvA,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cTmp,cOne,regs,BW,mA0,not_or] at ⊢; lia)))]
      exact hd r' j' t h h2
    · rw [b1 t,show mStage + 882 * r' + 2 * j'=mStage + 2 * (441 * r' + j') by ring,
        rdE2_congr (hf _ (by lia) (by lia)) (hf _ (by lia) (by lia))]
private theorem prefix_loop_body_wf {p q:XIR} {c n:ℕ} {k:Word}
    (h:WF (.seq p (.loopK c n k q))) : WF q:=by
  rw [WF,WF] at h
  exact h.2.2.2.2
private theorem cvBody_counters (c:ℕ) (hc:c=cvC1∨c=cvC2) : ¬ Writes cvBody c:=by
  have hw:=basis_no_write cvW c (by rcases hc with rfl|rfl <;> decide)
    (by rcases hc with rfl|rfl <;> decide) (by rcases hc with rfl|rfl <;> decide)
  have hv:=basis_no_write cvV c (by rcases hc with rfl|rfl <;> decide)
    (by rcases hc with rfl|rfl <;> decide) (by rcases hc with rfl|rfl <;> decide)
  simp only [cvBody,ldDec,halfC,encW,decW,Writes,hw,hv]
  rcases hc with rfl|rfl <;> simp +decide [Prim.dst]
theorem cvRow_wf:WF cvRow:=by
  refine ⟨by simp +decide [WF,Prim.dst],
    ⟨by decide,by decide,cvBody_counters _ (Or.inr rfl),cvBody_wf⟩,?_⟩
  simp +decide [WF,Prim.dst]
theorem convC_wf:WF convC:=by
  refine ⟨by simp +decide [WF,cvInit,Prim.dst],by decide,by decide,?_,cvRow_wf⟩
  simp only [cvRow,Writes,cvBody_counters _ (Or.inl rfl)]
  simp +decide [Prim.dst]
open Lvm6.Subfield32.Static in
private theorem basis_static (d:ℕ) (gs:List Lvm6.Subfield32.Shear) :
    fixed (basisCode d gs)=true ∧ hasOutF (basisCode d gs)=false:=by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    simp only [basisCode,fixed,hasOutF,ih.1,ih.2,Bool.and_true,Bool.or_false,true_and]
open Lvm6.Subfield32.Static in
private theorem conversion_stats (E D:XIR) (ec:cost E 0=1873) (ez:sizeIR E=1873)
    (ef:fixed E=true ∧ hasOutF E=false) (dc:cost D 0=1873) (dz:sizeIR D=1873)
    (df:fixed D=true ∧ hasOutF D=false) :
    let halfC (kr orr:ℕ):XIR:=.seq (.blk [.op .shr cvV cvW kr,.op .and cvV cvV cvM,.op .add cvA cvD orr])
      (.seq E (.store cvA cvV))
    let ldDec (pr:ℕ):XIR:=.seq (.load cvW pr) D
    let cvBody:XIR:=.seq (ldDec cvS) (.seq (halfC cvZ cvZ) (.seq (halfC cv32 c257) (.seq (.blk [.op .add cvA cvS cOne])
      (.seq (ldDec cvA) (.seq (halfC cvZ c514) (.seq (halfC cv32 c771)
        (.blk [.op .add cvS cvS c2,.op .add cvD cvD cOne])))))))
    let cvRow:XIR:=.seq (.blk [.const cvN2 (toWord 441)]) (.seq (.loopK cvC2 cvN2 (toWord 441) cvBody)
      (.blk [.op .add cvD cvD c771]))
    let p:XIR:=.seq (.blk cvInit) (.loopK cvC1 cvN1 (toWord 96) cvRow)
    cost p 0=478398268 ∧ fixed p=true ∧ hasOutF p=false ∧ sizeIR p≤11347:=by
  simp only [cost,fixed,hasOutF,sizeIR,ec,ez,ef.1,ef.2,dc,dz,df.1,df.2]
  decide +kernel
open Lvm6.Subfield32.Static in
private theorem convC_stats :
    cost convC 0=478398268 ∧ fixed convC=true ∧ hasOutF convC=false ∧ sizeIR convC≤11347:=
  conversion_stats (encW cvV) (decW cvW)
    (basis_cost cvV 0 gates) (basis_size cvV gates) (basis_static cvV gates)
    ((basis_cost cvW 0 gates.reverse).trans (by rw [List.length_reverse];decide))
    ((basis_size cvW gates.reverse).trans (by rw [List.length_reverse];decide))
    (basis_static cvW gates.reverse)
theorem cost_convC_exact : cost convC 0 = 478398268:=convC_stats.1
open Lvm6.Subfield32.Static in
private theorem conversion_checked : Checked convC 600000000 11347:=
  ⟨(wellFormed_iff _).2 convC_wf,convC_stats.2.1,convC_stats.2.2.1,
    cost_convC_exact.le.trans (by decide),convC_stats.2.2.2⟩
theorem cvRow_step (I:Array Word) (M0:Mem) {r:ℕ} (hr:r < 96) (s:St) (hM:Inv s.M)
    (hQ:QC M0 r 0 (mA0 + 1764 * r) s.M) :
    QC M0 (r + 1) 0 (mA0 + 1764 * (r + 1)) (semXIR I cvRow s).M:=by
  have e3:regs=256:=rfl
  have hwf:=cvRow_wf
  rw [cvRow,semXIR_seq,semXIR_seq]
  have hz:regs≤s.M.size:=hM.1
  have i1:Inv (semXIR I (.blk [.const cvN2 (toWord 441)]) s).M:=inv_sem I hwf.1 hM
  have n1:rd (semXIR I (.blk [.const cvN2 (toWord 441)]) s).M cvN2=toWord 441:=by
    rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]; exact rd_set_self (by simp only [cvN2]; lia)
  have q1:QC M0 r 0 (mA0 + 1764 * r + 1323 + 0) (semXIR I (.blk [.const cvN2 (toWord 441)]) s).M:=by
    refine QC_mono (by lia) (QC_congr (fun i hi ↦ ?_) (by rw [semBlk]; simp [runPrims,Prim.run]) hQ)
    rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]
    refine rd_set_ne ?_
    simp only [cvN2,cvZ,cv32,cvM,c257,c514,c771,c2,cvS,cvD] at hi ⊢; lia
  generalize semXIR I (.blk [.const cvN2 (toWord 441)]) s=s1 at i1 n1 q1 ⊢
  obtain ⟨q2,i2⟩:=loopK_invB I cvBody cvBody_wf (fun j M ↦ QC M0 r j (mA0 + 1764 * r + 1323 + j) M) s1 i1
    (c:=cvC2) (n:=cvN2) (K:=441) (by decide) (by decide) (by decide) n1 (by norm_num)
    (fun j M M' h hs hQ ↦ QC_congr (fun i hi ↦ h i
      (by simp only [cvC2,cvZ,cv32,cvM,c257,c514,c771,c2,cvS,cvD] at hi ⊢; lia)
      (by simp only [cTmp,cvZ,cv32,cvM,c257,c514,c771,c2,cvS,cvD] at hi ⊢; lia)) hs hQ)
    q1 (fun j s' hj hM' hQ ↦ cvBody_step I M0 hr hj s' hM' hQ)
  generalize semXIR I (.loopK cvC2 cvN2 (toWord 441) cvBody) s1=s2 at q2 i2 ⊢
  obtain ⟨⟨k1,k2,k3,k4,k5,k6,k7⟩,hS,hD,hz2,hf,hd⟩:=q2
  have hz2':256≤s2.M.size:=le_trans (by norm_num) hz2
  have fr : ∀ i,i≠cvD→ rd (semXIR I (.blk [.op .add cvD cvD c771]) s2).M i=rd s2.M i:=fun i hi ↦ by
    rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]; exact rd_set_ne (Ne.symm hi)
  have dD:rd (semXIR I (.blk [.op .add cvD cvD c771]) s2).M cvD=toWord (mA0 + 1764 * (r + 1) + 0):=by
    rw [semBlk]; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [cvD]; lia),hD,k6,add_toWord]; congr 1
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,dD,?_,fun x hx hn ↦ ?_,fun r' j' t h1 h2 ↦ ?_⟩
  · rw [fr _ (by decide)]; exact k1
  · rw [fr _ (by decide)]; exact k2
  · rw [fr _ (by decide)]; exact k3
  · rw [fr _ (by decide)]; exact k4
  · rw [fr _ (by decide)]; exact k5
  · rw [fr _ (by decide)]; exact k6
  · rw [fr _ (by decide)]; exact k7
  · rw [fr _ (by decide),hS]; congr 1
  · rw [size_sem]; exact hz2
  · rw [fr x (by simp only [cvD] at *; lia),hf x hx (fun ⟨a,b⟩ ↦ hn ⟨a,by lia⟩)]
  · have ht:=t.isLt
    have e2:mA0=1000000000:=rfl
    unfold rdK; rw [fr _ (by simp only [cvD]; lia)]
    exact hd r' j' t (by lia) h2
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine
theorem rd_runPrims_last (pre post:List Prim) {i:ℕ} {w:Word} (hpost : ∀ p∈post,p.dst≠i) (M:Mem)
    (hi:i < M.size):rd (runPrims (pre ++ Prim.const i w :: post) M) i=w:=by
  rw [runPrims_append,runPrims_cons,rd_runPrims_of_not_writes hpost,Prim.run,
    rd_set_self (by rw [size_runPrims]; exact hi)]
theorem cvInit_sem (I:Array Word) (s:St) (hM:Inv s.M) (hz:2 ^ 34≤s.M.size) :
    QC s.M 0 0 (mA0 + 1764 * 0) (semXIR I (.blk cvInit) s).M ∧
      rd (semXIR I (.blk cvInit) s).M cvN1=toWord 96:=by
  have hz':256≤s.M.size:=hM.1
  rw [semBlk]; dsimp only
  have hf : ∀ x,regs≤x→ rd (runPrims cvInit s.M) x=rd s.M x:=fun x hx ↦
    rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [cvInit,List.mem_cons,List.not_mem_nil,or_false] at hp
      simp only [regs] at hx
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Prim.dst,cvS,cvD,cvZ,cv32,cvM,c257,c514,c771,c2,cvN1] <;> lia) _
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,fun x hx _ ↦ hf x hx,fun r' j' t h1 _ ↦ by lia⟩,?_⟩
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0)] ++ .const cvZ (toWord 0) :: [.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),.const c514 (toWord 882),
      .const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvZ]; lia)
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0)] ++ .const cv32 (toWord 32) :: [
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),.const c514 (toWord 882),
      .const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cv32]; lia)
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0),.const cv32 (toWord 32)] ++ .const cvM (toWord (2 ^ 32 - 1)) :: [
      .const c257 (toWord 441),.const c514 (toWord 882),
      .const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvM]; lia)
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0),.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1))] ++ .const c257 (toWord 441) :: [.const c514 (toWord 882),
      .const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c257]; lia)
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0),.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441)] ++ .const c514 (toWord 882) :: [
      .const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c514]; lia)
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0),.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),.const c514 (toWord 882)] ++ .const c771 (toWord 1323) :: [
      .const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c771]; lia)
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0),.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),.const c514 (toWord 882),
      .const c771 (toWord 1323)] ++ .const c2 (toWord 2) :: [.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [c2]; lia)
  · rw [show cvInit=[] ++ .const cvS (toWord mStage) :: [.const cvD (toWord mA0),.const cvZ (toWord 0),.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),.const c514 (toWord 882),
      .const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvS]; lia)
  · rw [show cvInit=[.const cvS (toWord mStage)] ++ .const cvD (toWord mA0) :: [.const cvZ (toWord 0),.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),.const c514 (toWord 882),
      .const c771 (toWord 1323),.const c2 (toWord 2),.const cvN1 (toWord 96)] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvD]; lia)
  · rw [size_runPrims]; exact hz
  · rw [show cvInit=[.const cvS (toWord mStage),.const cvD (toWord mA0),.const cvZ (toWord 0),.const cv32 (toWord 32),
      .const cvM (toWord (2 ^ 32 - 1)),.const c257 (toWord 441),.const c514 (toWord 882),
      .const c771 (toWord 1323),.const c2 (toWord 2)] ++ .const cvN1 (toWord 96) :: [] from rfl]
    exact rd_runPrims_last _ _ (by decide) _ (by simp only [cvN1]; lia)
theorem convC_sem (I:Array Word) (s:St) (hM:Inv s.M) (hz:2 ^ 34≤s.M.size) :
    Inv (semXIR I convC s).M ∧
      (∀ x,regs≤x → ¬ (mA0≤x∧x < mA0 + 1764 * 96)→ rd (semXIR I convC s).M x=rd s.M x) ∧
      ∀ r < 96,∀ j < 441,∀ t:Fin 4,rdK (semXIR I convC s).M (mA0 + 1764 * r + j + 441 * t) =
        point (codeHalf (rdE2 s.M (mStage + 2 * (441 * r + j))) t):=by
  have hwf:=convC_wf
  rw [convC,semXIR_seq]
  have i1:=inv_sem I hwf.1 hM
  obtain ⟨q1,n1⟩:=cvInit_sem I s hM hz
  generalize semXIR I (.blk cvInit) s=s1 at i1 q1 n1 ⊢
  obtain ⟨q2,i2⟩:=loopK_invB I cvRow cvRow_wf (fun r M ↦ QC s.M r 0 (mA0 + 1764 * r) M) s1 i1
    (c:=cvC1) (n:=cvN1) (K:=96) (by decide) (by decide) (by decide) n1 (by norm_num)
    (fun j M M' h hs hQ ↦ QC_congr (fun i hi ↦ h i
      (by simp only [cvC1,cvZ,cv32,cvM,c257,c514,c771,c2,cvS,cvD,regs] at hi ⊢; lia)
      (by simp only [cTmp,cvZ,cv32,cvM,c257,c514,c771,c2,cvS,cvD,regs] at hi ⊢; lia)) hs hQ)
    q1 (fun r s' hr hM' hQ ↦ cvRow_step I s.M hr s' hM' hQ)
  refine ⟨i2,fun x hx hn ↦ q2.2.2.2.2.1 x hx hn,fun r hr j hj t ↦ q2.2.2.2.2.2 r j t (Or.inl hr) hj⟩
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.FD Lvm6.X
         def zD:ℕ:=130
         def zZ:ℕ:=131
         def zC:ℕ:=132
         def zNr:ℕ:=133
                                            def zS:ℕ:=mA0 + 1764 * 96
                                 def zCnt:ℕ:=441 * 512 - 1764 * 96
                 def zBody:XIR := .seq (.store zD zZ) (.blk [.op .add zD zD cOne])
def zeroZ:XIR :=
  .seq (.blk [.const zD (toWord zS),.const zZ (toWord 0),.const zNr (toWord zCnt)])
    (.loopK zC zNr (toWord zCnt) zBody)
theorem zBody_wf:WF zBody:=(Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide)
theorem zeroZ_wf:WF zeroZ:=(Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide)
def QZ (M0:Mem) (j:ℕ) (M:Mem):Prop :=
  rd M zD=toWord (zS + j)∧rd M zZ=toWord 0∧2 ^ 34≤M.size ∧
    (∀ x,regs≤x → ¬ (zS≤x∧x < zS + j)→ rd M x=rd M0 x) ∧ ∀ x,zS≤x→x < zS + j→ rd M x=toWord 0
theorem zBody_step (I:Array Word) (M0:Mem) {j:ℕ} (hj:j < zCnt) (s:St) (hM:Inv s.M)
    (hQ:QZ M0 j s.M):QZ M0 (j + 1) (semXIR I zBody s).M:=by
  obtain ⟨hD,hZ,hz,hf,h0⟩:=hQ
  have e1:zS=1000169344:=rfl
  have e2:zCnt=56448:=rfl
  have e3:regs=256:=rfl
  have hz':17179869184≤s.M.size:=hz
  rw [zBody,semXIR_seq]
  obtain ⟨st1,st2,st3⟩:=store_sem I s hM (p:=zD) (v:=zZ) (x:=zS + j) (by decide) (by decide) hD
    (by lia) (by lia) (by lia)
  have z1:(semXIR I (.store zD zZ) s).M.size=s.M.size:=size_sem ..
  generalize semXIR I (.store zD zZ) s=s1 at st1 st2 st3 z1 ⊢
  have hz1:256≤s1.M.size:=st3.1
  have fr : ∀ i,i≠zD→ rd (semXIR I (.blk [.op .add zD zD cOne]) s1).M i=rd s1.M i:=fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]; exact rd_set_ne (Ne.symm hi)
  have h1:rd s1.M cOne=toWord 1:=st3.2 0 (by decide)
  refine ⟨?_,?_,?_,fun x hx hn ↦ ?_,fun x h1 h2 ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [zD]; lia),st2 _ (by simp only [zD]; lia) (by decide),hD,h1,add_toWord]
    rfl
  · rw [fr _ (by decide),st2 _ (by simp only [zZ]; lia) (by decide),hZ]
  · rw [size_sem,z1]; exact hz
  · rw [fr _ (by simp only [zD]; lia),st2 _ (by lia) (by simp only [cTmp]; lia),
      hf x hx (fun ⟨a,b⟩ ↦ hn ⟨a,by lia⟩)]
  · rw [fr _ (by simp only [zD]; lia)]
    rcases Nat.lt_or_ge x (zS + j) with h | h
    · rw [st2 _ (by lia) (by simp only [cTmp]; lia),h0 x h1 h]
    · rw [show x=zS + j by lia,st1,hZ]
theorem zeroZ_sem (I:Array Word) (s:St) (hM:Inv s.M) (hz:2 ^ 34≤s.M.size) :
    Inv (semXIR I zeroZ s).M ∧
      (∀ x,regs≤x → ¬ (zS≤x∧x < zS + zCnt)→ rd (semXIR I zeroZ s).M x=rd s.M x) ∧
      ∀ x,zS≤x→x < zS + zCnt→ rd (semXIR I zeroZ s).M x=toWord 0:=by
  have hwf:=zeroZ_wf
  rw [zeroZ,semXIR_seq]
  have hz':256≤s.M.size:=hM.1
  have i1:=inv_sem I hwf.1 hM
  have hR : ∀ i,regs≤ i→ rd (semXIR I (.blk [.const zD (toWord zS),.const zZ (toWord 0),
      .const zNr (toWord zCnt)]) s).M i=rd s.M i:=fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [zNr]; lia),rd_set_ne (by simp only [zZ]; lia),
      rd_set_ne (by simp only [zD]; lia)]
  have q1:QZ s.M 0 (semXIR I (.blk [.const zD (toWord zS),.const zZ (toWord 0),
      .const zNr (toWord zCnt)]) s).M:=by
    refine ⟨?_,?_,?_,fun x hx _ ↦ hR x hx,fun x h1 h2 ↦ by lia⟩
    · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (by decide),rd_set_ne (by decide),rd_set_self (by simp only [zD]; lia)]; rfl
    · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (by decide),rd_set_self (by simp only [Array.size_setIfInBounds,zZ]; lia)]
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1:rd (semXIR I (.blk [.const zD (toWord zS),.const zZ (toWord 0),
      .const zNr (toWord zCnt)]) s).M zNr=toWord zCnt:=by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,zNr]; lia)]
  generalize semXIR I (.blk [.const zD (toWord zS),.const zZ (toWord 0),.const zNr (toWord zCnt)]) s=s1
    at i1 q1 n1 ⊢
  have hP : ∀ j M M',(∀ i,i≠zC→i≠cTmp→ rd M' i=rd M i)→M'.size=M.size→QZ s.M j M →
      QZ s.M j M':=by
    intro j M M' h hs ⟨a,b,c,d,e⟩
    have hr : ∀ x,regs≤x→ rd M' x=rd M x:=fun x hx ↦
      h x (by simp only [zC,regs] at *; lia) (by simp only [cTmp,regs] at *; lia)
    refine ⟨?_,?_,hs ▸ c,fun x hx hn ↦ ?_,fun x h1 h2 ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [hr x hx]; exact d x hx hn
    · rw [hr x (le_trans (by decide) h1)]; exact e x h1 h2
  obtain ⟨q2,i2⟩:=loopK_invB I zBody zBody_wf (fun j M ↦ QZ s.M j M) s1 i1 (c:=zC) (n:=zNr) (K:=zCnt)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ zBody_step I s.M hj s' hM' hQ)
  exact ⟨i2,q2.2.2.2.1,q2.2.2.2.2⟩
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.FD Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2)
         def wP:ℕ:=128
         def wQr:ℕ:=129
         def wC1:ℕ:=130
         def wN1:ℕ:=131
         def wC2:ℕ:=132
         def wN2:ℕ:=133
         def wAc:ℕ:=134
         def wXr:ℕ:=135
         def wY:ℕ:=136
         def wTr:ℕ:=137
         def wF:ℕ:=138
         def wKr:ℕ:=139
         def wJr:ℕ:=140
         def wR:ℕ:=141
         def wS:ℕ:=142
         def wI:ℕ:=143
         def wC3:ℕ:=144
         def wN3:ℕ:=145
def w1Body:XIR :=
  .seq (.load cvV wP) (.seq (.seq (encW cvV) (.store wQr cvV)) (.blk [.op .add wP wP cOne,.op .add wQr wQr cOne]))
def phW1:XIR :=
  .seq (.blk [.const wP (toWord xsB),.const wQr (toWord mXK),.const wN1 (toWord 696)])
    (.loopK wC1 wN1 (toWord 696) w1Body)
theorem phW1_wf:WF phW1:=by
  simp only [phW1,w1Body,encW,WF,Writes,basis_wf cvV (by decide),
    basis_no_write cvV wC1 (by decide) (by decide) (by decide)]
  simp +decide [Prim.dst]
theorem w1Body_wf:WF w1Body:=by
  have h:=phW1_wf
  unfold phW1 at h
  exact prefix_loop_body_wf h
theorem toWord_toNat (w:Word):toWord w.toNat=w:=by
  simp only [toWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]
def QW1 (M0:Mem) (k:ℕ) (M:Mem):Prop :=
  rd M wP=toWord (xsB + k)∧rd M wQr=toWord (mXK + k)∧2 ^ 34≤M.size ∧
    (∀ x,regs≤x → ¬ (mXK≤x∧x < mXK + k)→ rd M x=rd M0 x) ∧
    ∀ k' < k,rdK M (mXK + k')=point (rd M0 (xsB + k')).toNat
theorem w1Body_step (I:Array Word) (M0:Mem) {k:ℕ} (hk:k < 696) (s:St) (hM:Inv s.M)
    (hQ:QW1 M0 k s.M):QW1 M0 (k + 1) (semXIR I w1Body s).M:=by
  obtain ⟨hP,hQ',hz,hf,hd⟩:=hQ
  have e1:xsB=8300000000:=rfl
  have e2:mXK=8400000000:=rfl
  have e3:regs=256:=rfl
  have hz':17179869184≤s.M.size:=hz
  rw [w1Body,semXIR_seq,semXIR_seq]
  obtain ⟨l1,l2,l3⟩:=load_sem I s hM (d:=cvV) (by decide) (by decide) hP (by lia)
  have z1:(semXIR I (.load cvV wP) s).M.size=s.M.size:=size_sem ..
  generalize semXIR I (.load cvV wP) s=s1 at l1 l2 l3 z1 ⊢
  rw [hf _ (by lia) (by lia)] at l1
  obtain ⟨e1',e2',e3',e4'⟩:=encStore_sem I s1 l3 (p:=wQr) (x:=mXK + k) (h:=(rd M0 (xsB + k)).toNat)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [l1,toWord_toNat]) (BitVec.isLt _)
    (by rw [l2 _ (by decide),hQ']) (by lia) (by lia) (by lia)
  have z2:(semXIR I (.seq (encW cvV) (.store wQr cvV)) s1).M.size=s.M.size:=(size_sem ..).trans z1
  generalize semXIR I (.seq (encW cvV) (.store wQr cvV)) s1=s2 at e1' e2' e3' e4' z2 ⊢
  have hz2:256≤s2.M.size:=e4'.1
  have h1:rd s2.M cOne=toWord 1:=e4'.2 0 (by decide)
  have fr : ∀ i,i≠wP→i≠wQr→ rd (semXIR I (.blk [.op .add wP wP cOne,.op .add wQr wQr cOne]) s2).M i =
      rd s2.M i:=fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (Ne.symm h2),rd_set_ne (Ne.symm h1)]
  have rP:rd s2.M wP=toWord (xsB + k):=by
    rw [e3' _ (by decide) (by decide) (by decide) (by decide) (by decide),l2 _ (by decide),hP]
  have rQ:rd s2.M wQr=toWord (mXK + k):=by
    rw [e3' _ (by decide) (by decide) (by decide) (by decide) (by decide),l2 _ (by decide),hQ']
  refine ⟨?_,?_,?_,fun x hx hn ↦ ?_,fun k' hk' ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_self (by simp only [wP]; lia),rP,h1,add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,wQr]; lia),rd_set_ne (by decide),
      rd_set_ne (by decide),rQ,h1,add_toWord]; rfl
  · rw [size_sem,z2]; exact hz
  · rw [fr x (by simp only [wP]; lia) (by simp only [wQr]; lia),e2' x (by lia) hx,
      l2 x (by simp only [cvV]; lia),hf x hx (fun ⟨a,b⟩ ↦ hn ⟨a,by lia⟩)]
  · unfold rdK
    rw [fr _ (by simp only [wP]; lia) (by simp only [wQr]; lia)]
    rcases Nat.lt_or_ge k' k with h | h
    · rw [e2' _ (by lia) (by lia),l2 _ (by simp only [cvV]; lia)]
      exact hd k' h
    · obtain rfl:k'=k:=by lia
      exact e1'
theorem phW1_sem (I:Array Word) (s:St) (hM:Inv s.M) (hz:2 ^ 34≤s.M.size) :
    Inv (semXIR I phW1 s).M∧2 ^ 34≤(semXIR I phW1 s).M.size ∧
      (∀ x,regs≤x → ¬ (mXK≤x∧x < mXK + 696)→ rd (semXIR I phW1 s).M x=rd s.M x) ∧
      ∀ k < 696,rdK (semXIR I phW1 s).M (mXK + k)=point (rd s.M (xsB + k)).toNat:=by
  have hwf:=phW1_wf
  rw [phW1,semXIR_seq]
  have hz':256≤s.M.size:=hM.1
  have i1:=inv_sem I hwf.1 hM
  have hR : ∀ i,regs≤ i→ rd (semXIR I (.blk [.const wP (toWord xsB),.const wQr (toWord mXK),
      .const wN1 (toWord 696)]) s).M i=rd s.M i:=fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [wN1]; lia),rd_set_ne (by simp only [wQr]; lia),
      rd_set_ne (by simp only [wP]; lia)]
  have q1:QW1 s.M 0 (semXIR I (.blk [.const wP (toWord xsB),.const wQr (toWord mXK),
      .const wN1 (toWord 696)]) s).M:=by
    refine ⟨?_,?_,?_,fun x hx _ ↦ hR x hx,fun k' hk ↦ by lia⟩
    · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (by decide),rd_set_ne (by decide),rd_set_self (by simp only [wP]; lia)]; rfl
    · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (by decide),rd_set_self (by simp only [Array.size_setIfInBounds,wQr]; lia)]; rfl
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1:rd (semXIR I (.blk [.const wP (toWord xsB),.const wQr (toWord mXK),
      .const wN1 (toWord 696)]) s).M wN1=toWord 696:=by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,wN1]; lia)]
  generalize semXIR I (.blk [.const wP (toWord xsB),.const wQr (toWord mXK),.const wN1 (toWord 696)]) s=s1
    at i1 q1 n1 ⊢
  have hP : ∀ j M M',(∀ i,i≠wC1→i≠cTmp→ rd M' i=rd M i)→M'.size=M.size→QW1 s.M j M →
      QW1 s.M j M':=by
    intro j M M' h hs ⟨a,b,c,d,e⟩
    have hr : ∀ x,regs≤x→ rd M' x=rd M x:=fun x hx ↦
      h x (by simp only [wC1,regs] at *; lia) (by simp only [cTmp,regs] at *; lia)
    refine ⟨?_,?_,hs ▸ c,fun x hx hn ↦ ?_,fun k' hk' ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [hr x hx]; exact d x hx hn
    · unfold rdK; rw [hr _ (le_trans (by decide) (Nat.le_add_right _ _))]; exact e k' hk'
  obtain ⟨q2,i2⟩:=loopK_invB I w1Body w1Body_wf (fun j M ↦ QW1 s.M j M) s1 i1 (c:=wC1) (n:=wN1) (K:=696)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ w1Body_step I s.M hj s' hM' hQ)
  exact ⟨i2,q2.2.2.1,q2.2.2.2.1,q2.2.2.2.2⟩
def w2In:XIR :=
  .seq (.load wY wR) (.seq (.blk [.op .xor wTr wXr wY,.op .eq wF wKr wJr])
    (.seq (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) (.blk [.op .add wR wR cOne,.op .add wJr wJr cOne])))
def w2Out:XIR :=
  .seq (.blk [.const wAc (toWord 1),.const wR (toWord mXK),.const wJr (toWord 0),.const wN2 (toWord 696)])
    (.seq (.load wXr wQr) (.seq (.loopK wC2 wN2 (toWord 696) w2In) (.seq (.blk (invKC wI wAc))
      (.seq (.store wS wI) (.blk [.op .add wS wS cOne,.op .add wQr wQr cOne,.op .add wKr wKr cOne])))))
def phW2:XIR :=
  .seq (.blk [.const wQr (toWord mXK),.const wS (toWord mW),.const wKr (toWord 0),.const wN3 (toWord 696)])
    (.loopK wC3 wN3 (toWord 696) w2Out)
theorem w2In_wf:WF w2In:=(Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide +kernel)
theorem phW2_wf:WF phW2:=by
  have hi: XIR.blk (invKC wI wAc)=invK wI wAc:=rfl
  simp only [phW2,w2Out,hi,WF,Writes,wf_invK wI wAc (by decide),
    Lvm6.FD.nw_invK (d:=wI) (a:=wAc) (r:=wC3) (by decide) (by decide),w2In_wf]
  simp +decide [Writes,w2In,mulKC,redC,Prim.dst]
theorem w2Out_wf:WF w2Out:=by
  have h:=phW2_wf
  unfold phW2 at h
  exact prefix_loop_body_wf h
noncomputable def prW (M1:Mem) (k j:ℕ):BF64 :=
  ∏ k'∈(range j).filter (· ≠ k),(rdK M1 (mXK + k) + rdK M1 (mXK + k'))
def QI (M1:Mem) (k j:ℕ) (M:Mem):Prop :=
  (∀ i,(regs≤ i∨i=wQr∨i=wS∨i=wKr∨i=wXr)→ rd M i=rd M1 i) ∧
    rd M wR=toWord (mXK + j)∧rd M wJr=toWord j∧2 ^ 34≤M.size∧rdK M wAc=prW M1 k j
theorem toWord_inj {a b:ℕ} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:toWord a=toWord b):a=b:=by
  have:=congrArg BitVec.toNat h
  rwa [toNat_toWord ha,toNat_toWord hb] at this
theorem w2In_step (I:Array Word) (M1:Mem) {k j:ℕ} (hk:k < 696) (hj:j < 696)
    (hX:rd M1 wXr=rd M1 (mXK + k)) (hK:rd M1 wKr=toWord k) (s:St) (hM:Inv s.M)
    (hQ:QI M1 k j s.M):QI M1 k (j + 1) (semXIR I w2In s).M:=by
  obtain ⟨hf,hR,hJ,hz,hA⟩:=hQ
  have e2:mXK=8400000000:=rfl
  have e3:regs=256:=rfl
  have hz':17179869184≤s.M.size:=hz
  rw [w2In,semXIR_seq,semXIR_seq,semXIR_seq]
  obtain ⟨l1,l2,l3⟩:=load_sem I s hM (d:=wY) (by decide) (by decide) hR (by lia)
  have z1:(semXIR I (.load wY wR) s).M.size=s.M.size:=size_sem ..
  generalize semXIR I (.load wY wR) s=s1 at l1 l2 l3 z1 ⊢
  rw [hf _ (Or.inl (by lia))] at l1
  have i2:Inv (semXIR I (.blk [.op .xor wTr wXr wY,.op .eq wF wKr wJr]) s1).M:=inv_sem I w2In_wf.2.1 l3
  have z2:(semXIR I (.blk [.op .xor wTr wXr wY,.op .eq wF wKr wJr]) s1).M.size=s.M.size:=(size_sem ..).trans z1
  have hz1:256≤s1.M.size:=l3.1
  have bT:rdK (semXIR I (.blk [.op .xor wTr wXr wY,.op .eq wF wKr wJr]) s1).M wTr =
      rdK M1 (mXK + k) + rdK M1 (mXK + j):=by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    unfold rdK
    rw [rd_set_ne (by decide),rd_set_self (by simp only [wTr]; lia),l1,l2 _ (by decide),
      hf _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),hX]
    exact wK_xor _ _
  have bF:rd (semXIR I (.blk [.op .xor wTr wXr wY,.op .eq wF wKr wJr]) s1).M wF =
      if k=j then 1 else 0:=by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,wF]; lia),rd_set_ne (by decide),
      rd_set_ne (by decide),l2 _ (by decide),l2 _ (by decide),hf _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),hK,hJ]
    simp only [XOp.eval]
    by_cases h:k=j
    · simp [h]
    · rw [if_neg (fun e ↦ h (toWord_inj (by lia) (by lia) e)),if_neg h]
  have fB : ∀ i,i≠wTr→i≠wF→ rd (semXIR I (.blk [.op .xor wTr wXr wY,.op .eq wF wKr wJr]) s1).M i =
      rd s1.M i:=fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (Ne.symm h2),rd_set_ne (Ne.symm h1)]
  generalize semXIR I (.blk [.op .xor wTr wXr wY,.op .eq wF wKr wJr]) s1=s2 at i2 z2 bT bF fB ⊢
  have hz2:256≤s2.M.size:=i2.1
  have iteE:semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2 =
      if k=j then s2 else ⟨runPrims (mulKC wAc wAc wTr) s2.M,s2.o⟩:=by
    show (if rd s2.M wF=0 then semXIR I (.blk (mulKC wAc wAc wTr)) s2 else semXIR I (.blk []) s2)=_
    rw [bF]
    by_cases h:k=j
    · rw [if_pos h,if_neg (by decide),if_pos h,semBlk]; rfl
    · rw [if_neg h,if_pos rfl,if_neg h,semBlk]
  have i3:Inv (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M:=inv_sem I w2In_wf.2.2.1 i2
  have z3:(semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M.size=s.M.size :=
    (size_sem ..).trans z2
  have f3 : ∀ i,(i < 5∨9≤ i)→i≠wAc→ rd (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M i =
      rd s2.M i:=fun i h1 h2 ↦ by
    rw [iteE]; split
    · rfl
    · dsimp only; exact mulKC_frame _ _ _ h1 h2 _
  have pA:rdK s2.M wAc=prW M1 k j:=by
    unfold rdK; rw [fB _ (by decide) (by decide),l2 _ (by decide)]; exact hA
  have a3:rdK (semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2).M wAc=prW M1 k (j + 1):=by
    rw [iteE,prW,Finset.range_add_one,filter_insert]
    by_cases h:k=j
    · rw [if_pos h,if_neg (by simp [h])]; exact pA
    · rw [if_neg h,if_pos (Ne.symm h),prod_insert (by simp)]
      dsimp only
      rw [mulKC_spec i2 (by decide) (by decide) (by decide) (by decide),pA,bT,prW,mul_comm]
  generalize semXIR I (.ite wF (.blk []) (.blk (mulKC wAc wAc wTr))) s2=s3 at i3 z3 f3 a3 ⊢
  have hz3:256≤s3.M.size:=i3.1
  have h1:rd s3.M cOne=toWord 1:=i3.2 0 (by decide)
  have fr : ∀ i,i≠wR→i≠wJr→ rd (semXIR I (.blk [.op .add wR wR cOne,.op .add wJr wJr cOne]) s3).M i =
      rd s3.M i:=fun i h1 h2 ↦ by
    rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (Ne.symm h2),rd_set_ne (Ne.symm h1)]
  have back : ∀ i,(i < 5∨9≤ i)→i≠wAc→i≠wTr→i≠wF→i≠wY→ rd s3.M i=rd s.M i :=
    fun i a b c d e ↦ by rw [f3 i a b,fB i c d,l2 i e]
  refine ⟨fun i hi ↦ ?_,?_,?_,?_,?_⟩
  · rw [fr i (by simp only [wR,wQr,wS,wKr,wXr,regs] at *; lia) (by simp only [wJr,wQr,wS,wKr,wXr,regs] at *; lia),
      back i (by simp only [wQr,wS,wKr,wXr,regs] at *; lia) (by simp only [wAc,wQr,wS,wKr,wXr,regs] at *; lia)
        (by simp only [wTr,wQr,wS,wKr,wXr,regs] at *; lia) (by simp only [wF,wQr,wS,wKr,wXr,regs] at *; lia)
        (by simp only [wY,wQr,wS,wKr,wXr,regs] at *; lia),hf i hi]
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_self (by simp only [wR]; lia),
      back _ (by decide) (by decide) (by decide) (by decide) (by decide),hR,h1,add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,wJr]; lia),rd_set_ne (by decide),
      rd_set_ne (by decide),back _ (by decide) (by decide) (by decide) (by decide) (by decide),hJ,h1,add_toWord]
  · rw [size_sem,z3]; exact hz
  · unfold rdK; rw [fr _ (by decide) (by decide)]; exact a3
def QW2 (M1:Mem) (k:ℕ) (M:Mem):Prop :=
  rd M wQr=toWord (mXK + k)∧rd M wS=toWord (mW + k)∧rd M wKr=toWord k∧2 ^ 34≤M.size ∧
    (∀ x,regs≤x → ¬ (mW≤x∧x < mW + k)→ rd M x=rd M1 x) ∧
    ∀ k' < k,rdK M (mW + k')=(prW M1 k' 696)⁻¹
theorem w2Out_step (I:Array Word) (M1:Mem) {k:ℕ} (hk:k < 696) (s:St) (hM:Inv s.M)
    (hQ:QW2 M1 k s.M):QW2 M1 (k + 1) (semXIR I w2Out s).M:=by
  obtain ⟨hQr,hS,hK,hz,hf,hd⟩:=hQ
  have e2:mXK=8400000000:=rfl
  have e4:mW=8400001024:=rfl
  have e3:regs=256:=rfl
  have hz':17179869184≤s.M.size:=hz
  have hz0:256≤s.M.size:=hM.1
  have hwf:=w2Out_wf
  rw [w2Out,semXIR_seq,semXIR_seq,semXIR_seq,semXIR_seq,semXIR_seq]
  set B1:List Prim:=[.const wAc (toWord 1),.const wR (toWord mXK),.const wJr (toWord 0),
    .const wN2 (toWord 696)] with hB1
  have i1:Inv (semXIR I (.blk B1) s).M:=inv_sem I hwf.1 hM
  have z1:(semXIR I (.blk B1) s).M.size=s.M.size:=size_sem ..
  have f1 : ∀ i,i≠wAc→i≠wR→i≠wJr→i≠wN2→ rd (semXIR I (.blk B1) s).M i=rd s.M i :=
    fun i a b c d ↦ by
      rw [semBlk]; dsimp only; simp only [hB1,runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (Ne.symm d),rd_set_ne (Ne.symm c),rd_set_ne (Ne.symm b),rd_set_ne (Ne.symm a)]
  have v1:rd (semXIR I (.blk B1) s).M wAc=toWord 1∧rd (semXIR I (.blk B1) s).M wR=toWord (mXK + 0) ∧
      rd (semXIR I (.blk B1) s).M wJr=toWord 0∧rd (semXIR I (.blk B1) s).M wN2=toWord 696:=by
    rw [semBlk]; dsimp only; simp only [hB1,runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,?_⟩
    · rw [rd_set_ne (by decide),rd_set_ne (by decide),rd_set_ne (by decide),rd_set_self (by simp only [wAc]; lia)]
    · rw [rd_set_ne (by decide),rd_set_ne (by decide),rd_set_self (by simp only [Array.size_setIfInBounds,wR]; lia)]
      rfl
    · rw [rd_set_ne (by decide),rd_set_self (by simp only [Array.size_setIfInBounds,wJr]; lia)]
    · rw [rd_set_self (by simp only [Array.size_setIfInBounds,wN2]; lia)]
  generalize semXIR I (.blk B1) s=s1 at i1 z1 f1 v1 ⊢
  obtain ⟨vA,vR,vJ,vN⟩:=v1
  obtain ⟨l1,l2,l3⟩:=load_sem I s1 i1 (d:=wXr) (by decide) (by decide)
    (by rw [f1 wQr (by decide) (by decide) (by decide) (by decide)]; exact hQr) (by lia)
  have z2:(semXIR I (.load wXr wQr) s1).M.size=s.M.size:=(size_sem ..).trans z1
  generalize semXIR I (.load wXr wQr) s1=s2 at l1 l2 l3 z2 ⊢
  have hX:rd s2.M wXr=rd s2.M (mXK + k):=by
    rw [l1,l2 _ (by simp only [wXr]; lia)]
  have hXM : ∀ x,regs≤x→ rd s2.M x=rd s.M x:=fun x hx ↦ by
    rw [l2 x (by simp only [wXr,regs] at *; lia),f1 x (by simp only [wAc,regs] at *; lia)
      (by simp only [wR,regs] at *; lia) (by simp only [wJr,regs] at *; lia)
      (by simp only [wN2,regs] at *; lia)]
  have hK2:rd s2.M wKr=toWord k:=by
    rw [l2 _ (by decide),f1 _ (by decide) (by decide) (by decide) (by decide),hK]
  have q0:QI s2.M k 0 s2.M:=⟨fun _ _ ↦ rfl,by rw [l2 _ (by decide)]; exact vR,
    by rw [l2 _ (by decide)]; exact vJ,z2 ▸ hz,by
      unfold rdK; rw [l2 _ (by decide),vA]; simp [prW]; rfl⟩
  have hPI : ∀ j M M',(∀ i,i≠wC2→i≠cTmp→ rd M' i=rd M i)→M'.size=M.size→QI s2.M k j M →
      QI s2.M k j M':=by
    intro j M M' h hs ⟨a,b,c,d,e⟩
    refine ⟨fun i hi ↦ ?_,?_,?_,hs ▸ d,?_⟩
    · rw [h i (by simp only [wC2,wQr,wS,wKr,wXr,regs] at *; lia)
        (by simp only [cTmp,wQr,wS,wKr,wXr,regs] at *; lia)]; exact a i hi
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [h _ (by decide) (by decide)]; exact c
    · unfold rdK; rw [h _ (by decide) (by decide)]; exact e
  obtain ⟨q3,i3⟩:=loopK_invB I w2In w2In_wf (fun j M ↦ QI s2.M k j M) s2 l3 (c:=wC2) (n:=wN2) (K:=696)
    (by decide) (by decide) (by decide) (by rw [l2 _ (by decide)]; exact vN) (by decide) hPI q0
    (fun j s' hj hM' hQ ↦ w2In_step I s2.M hk hj hX hK2 s' hM' hQ)
  have z3:(semXIR I (.loopK wC2 wN2 (toWord 696) w2In) s2).M.size=s.M.size:=(size_sem ..).trans z2
  generalize semXIR I (.loopK wC2 wN2 (toWord 696) w2In) s2=s3 at q3 i3 z3 ⊢
  obtain ⟨g3,-,-,-,a3⟩:=q3
  have pr:prW s2.M k 696=prW M1 k 696:=by
    unfold prW rdK
    refine prod_congr rfl fun k' hk' ↦ ?_
    have hk'':k' < 696:=mem_range.1 (mem_filter.1 hk').1
    rw [hXM _ (by lia),hXM _ (by lia),hf _ (by lia) (by lia),hf _ (by lia) (by lia)]
  have hz3:256≤s3.M.size:=i3.1
  have a4:rdK (semXIR I (.blk (invKC wI wAc)) s3).M wI=(prW M1 k 696)⁻¹:=by
    rw [semBlk]; dsimp only; rw [invKC_spec i3 (by decide) (by decide),a3,pr]
  have f4 : ∀ i,(i < 5∨12≤ i)→i≠wI→ rd (semXIR I (.blk (invKC wI wAc)) s3).M i=rd s3.M i :=
    fun i h1 h2 ↦ by rw [semBlk]; dsimp only; exact invKC_frame _ _ h1 h2 _
  have i4:Inv (semXIR I (.blk (invKC wI wAc)) s3).M:=inv_sem I hwf.2.2.2.1 i3
  have z4:(semXIR I (.blk (invKC wI wAc)) s3).M.size=s.M.size:=(size_sem ..).trans z3
  generalize semXIR I (.blk (invKC wI wAc)) s3=s4 at a4 f4 i4 z4 ⊢
  have back : ∀ i,(regs≤ i∨i=wQr∨i=wS∨i=wKr)→ rd s4.M i=rd s.M i:=fun i hi ↦ by
    rw [f4 i (by simp only [wQr,wS,wKr,regs] at *; lia) (by simp only [wI,wQr,wS,wKr,regs] at *; lia),
      g3 i (by rcases hi with h | h | h | h <;> simp only [h,true_or,or_true])]
    rcases hi with h | h | h | h
    · exact hXM i h
    all_goals (subst h; rw [l2 _ (by decide),f1 _ (by decide) (by decide) (by decide) (by decide)])
  obtain ⟨st1,st2,st3⟩:=store_sem I s4 i4 (p:=wS) (v:=wI) (x:=mW + k) (by decide) (by decide)
    (by rw [back _ (Or.inr (Or.inr (Or.inl rfl))),hS]) (by lia) (by lia) (by lia)
  have z5:(semXIR I (.store wS wI) s4).M.size=s.M.size:=(size_sem ..).trans z4
  generalize semXIR I (.store wS wI) s4=s5 at st1 st2 st3 z5 ⊢
  have hz5:256≤s5.M.size:=st3.1
  have h1:rd s5.M cOne=toWord 1:=st3.2 0 (by decide)
  have b5 : ∀ i,(i=wQr∨i=wS∨i=wKr)→ rd s5.M i=rd s.M i:=fun i hi ↦ by
    rw [st2 i (by rcases hi with h | h | h <;> (subst h; simp only [wQr,wS,wKr]; lia)) (by rcases hi with h | h | h <;> (subst h; decide)),
      back i (Or.inr hi)]
  have fr : ∀ i,i≠wS→i≠wQr→i≠wKr →
      rd (semXIR I (.blk [.op .add wS wS cOne,.op .add wQr wQr cOne,.op .add wKr wKr cOne]) s5).M i=rd s5.M i :=
    fun i a b c ↦ by
      rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (Ne.symm c),rd_set_ne (Ne.symm b),rd_set_ne (Ne.symm a)]
  refine ⟨?_,?_,?_,?_,fun x hx hn ↦ ?_,fun k' hk' ↦ ?_⟩
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_self (by simp only [Array.size_setIfInBounds,wQr]; lia),
      rd_set_ne (by decide),rd_set_ne (by decide),b5 _ (Or.inl rfl),hQr,h1,add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_ne (by decide),rd_set_self (by simp only [wS]; lia),
      b5 _ (Or.inr (Or.inl rfl)),hS,h1,add_toWord]; rfl
  · rw [semBlk]; dsimp only; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,wKr]; lia),rd_set_ne (by decide),
      rd_set_ne (by decide),rd_set_ne (by decide),rd_set_ne (by decide),
      b5 _ (Or.inr (Or.inr rfl)),hK,h1,add_toWord]
  · rw [size_sem,z5]; exact hz
  · rw [fr x (by simp only [wS,regs] at *; lia) (by simp only [wQr,regs] at *; lia)
      (by simp only [wKr,regs] at *; lia),st2 x (by lia) (by simp only [cTmp,regs] at *; lia),
      back x (Or.inl hx),hf x hx (fun ⟨a,b⟩ ↦ hn ⟨a,by lia⟩)]
  · unfold rdK
    rw [fr _ (by simp only [wS]; lia) (by simp only [wQr]; lia) (by simp only [wKr]; lia)]
    rcases Nat.lt_or_ge k' k with h | h
    · rw [st2 _ (by lia) (by simp only [cTmp]; lia),back _ (Or.inl (by lia))]
      exact hd k' h
    · obtain rfl:k'=k:=by lia
      rw [st1]; exact a4
theorem phW2_sem (I:Array Word) (s:St) (hM:Inv s.M) (hz:2 ^ 34≤s.M.size) :
    Inv (semXIR I phW2 s).M∧2 ^ 34≤(semXIR I phW2 s).M.size ∧
      (∀ x,regs≤x → ¬ (mW≤x∧x < mW + 696)→ rd (semXIR I phW2 s).M x=rd s.M x) ∧
      ∀ k < 696,rdK (semXIR I phW2 s).M (mW + k)=(prW s.M k 696)⁻¹:=by
  have hwf:=phW2_wf
  rw [phW2,semXIR_seq]
  have hz':256≤s.M.size:=hM.1
  have i1:=inv_sem I hwf.1 hM
  set B:List Prim:=[.const wQr (toWord mXK),.const wS (toWord mW),.const wKr (toWord 0),
    .const wN3 (toWord 696)] with hB
  have hR : ∀ i,regs≤ i→ rd (semXIR I (.blk B) s).M i=rd s.M i:=fun i hi ↦ by
    rw [semBlk]; dsimp only; simp only [hB,runPrims,List.foldl,Prim.run]
    simp only [regs] at hi
    rw [rd_set_ne (by simp only [wN3]; lia),rd_set_ne (by simp only [wKr]; lia),
      rd_set_ne (by simp only [wS]; lia),rd_set_ne (by simp only [wQr]; lia)]
  have q1:QW2 s.M 0 (semXIR I (.blk B) s).M:=by
    refine ⟨?_,?_,?_,?_,fun x hx _ ↦ hR x hx,fun k' hk ↦ by lia⟩
    · rw [semBlk]; dsimp only; simp only [hB,runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (by decide),rd_set_ne (by decide),rd_set_ne (by decide),
        rd_set_self (by simp only [wQr]; lia)]; rfl
    · rw [semBlk]; dsimp only; simp only [hB,runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (by decide),rd_set_ne (by decide),
        rd_set_self (by simp only [Array.size_setIfInBounds,wS]; lia)]; rfl
    · rw [semBlk]; dsimp only; simp only [hB,runPrims,List.foldl,Prim.run]
      rw [rd_set_ne (by decide),rd_set_self (by simp only [Array.size_setIfInBounds,wKr]; lia)]
    · rw [semBlk]; dsimp only; rw [size_runPrims]; exact hz
  have n1:rd (semXIR I (.blk B) s).M wN3=toWord 696:=by
    rw [semBlk]; dsimp only; simp only [hB,runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [Array.size_setIfInBounds,wN3]; lia)]
  generalize semXIR I (.blk B) s=s1 at i1 q1 n1 ⊢
  have hP : ∀ j M M',(∀ i,i≠wC3→i≠cTmp→ rd M' i=rd M i)→M'.size=M.size→QW2 s.M j M →
      QW2 s.M j M':=by
    intro j M M' h hs ⟨a,b,c,d,e,f⟩
    have hr : ∀ x,regs≤x→ rd M' x=rd M x:=fun x hx ↦
      h x (by simp only [wC3,regs] at *; lia) (by simp only [cTmp,regs] at *; lia)
    refine ⟨?_,?_,?_,hs ▸ d,fun x hx hn ↦ ?_,fun k' hk' ↦ ?_⟩
    · rw [h _ (by decide) (by decide)]; exact a
    · rw [h _ (by decide) (by decide)]; exact b
    · rw [h _ (by decide) (by decide)]; exact c
    · rw [hr x hx]; exact e x hx hn
    · unfold rdK; rw [hr _ (le_trans (by decide) (Nat.le_add_right _ _))]; exact f k' hk'
  obtain ⟨q2,i2⟩:=loopK_invB I w2Out w2Out_wf (fun j M ↦ QW2 s.M j M) s1 i1 (c:=wC3) (n:=wN3) (K:=696)
    (by decide) (by decide) (by decide) n1 (by decide) hP q1
    (fun j s' hj hM' hQ ↦ w2Out_step I s.M hj s' hM' hQ)
  exact ⟨i2,q2.2.2.2.1,q2.2.2.2.2.1,q2.2.2.2.2.2⟩
def phW:XIR := .seq phW1 phW2
theorem XA_eq (xs:ℕ→Fin (2 ^ 22)) (k:ℕ):XA xs k=algebraMap BF64 E2 (point (xs k)):=rfl
theorem phW_sem (I:Array Word) (s:St) (hM:Inv s.M) (hz:2 ^ 34≤s.M.size) :
    Inv (semXIR I phW s).M∧2 ^ 34≤(semXIR I phW s).M.size ∧
      (∀ x,regs≤x → ¬ (mXK≤x∧x < mXK + 2048)→ rd (semXIR I phW s).M x=rd s.M x) ∧
      ∀ xs:ℕ→Fin (2 ^ 22),XsAt s.M xs→WOut (semXIR I phW s).M xs:=by
  rw [phW,semXIR_seq]
  obtain ⟨i1,z1,f1,v1⟩:=phW1_sem I s hM hz
  obtain ⟨i2,z2,f2,v2⟩:=phW2_sem I _ i1 z1
  have e2:mXK=8400000000:=rfl
  have e4:mW=8400001024:=rfl
  refine ⟨i2,z2,fun x hx hn ↦ by rw [f2 x hx (by lia),f1 x hx (by lia)],fun xs hxs k hk ↦ ⟨?_,?_⟩⟩
  · unfold rdK; rw [f2 _ (by simp only [regs]; lia) (by lia)]
    rw [show Lvm.X.wK (rd (semXIR I phW1 s).M (mXK + k))=rdK (semXIR I phW1 s).M (mXK + k) from rfl,v1 k hk,
      hxs.1 k hk,XA_eq]
  · rw [v2 k hk,prW,map_inv₀,map_prod,wA,Finset.filter_ne']
    refine congrArg Inv.inv (prod_congr rfl fun k' hk' ↦ ?_)
    have hk'':k' < 696:=mem_range.1 (mem_of_mem_erase hk')
    rw [v1 k hk,v1 k' hk'',hxs.1 k hk,hxs.1 k' hk'',XA_eq,XA_eq,← map_sub,CharTwo.sub_eq_add,map_add]
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
open Finset Polynomial Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
def matOf (sf:XIR):XIR := .seq phW (.seq sf (.seq convC zeroZ))
theorem injOn_of_xsAt {M:Mem} {xs:ℕ→Fin (2 ^ 22)} (h:XsAt M xs) :
    Set.InjOn xs ((range 696:Finset ℕ):Set ℕ):=by
  intro a ha b hb e
  simp only [coe_range,Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact absurd e (ne_of_lt (h.2 a b h1 hb))
  · exact absurd e.symm (ne_of_lt (h.2 b a h1 ha))
theorem xsAt_frame {M M':Mem} {xs:ℕ→Fin (2 ^ 22)} (h:XsAt M xs)
    (hf : ∀ k < 696,rd M' (xsB + k)=rd M (xsB + k)):XsAt M' xs :=
  ⟨fun k hk ↦ by rw [hf k hk]; exact h.1 k hk,h.2⟩
theorem o_phW (I:Array Word) (s:St):(semXIR I phW s).o=s.o:=sem_oF I _ s (by decide +kernel)
theorem o_convC (I:Array Word) (s:St):(semXIR I convC s).o=s.o:=sem_oF I _ s (by decide +kernel)
theorem o_zeroZ (I:Array Word) (s:St):(semXIR I zeroZ s).o=s.o:=sem_oF I _ s (by decide)
theorem matOK_of {sf:XIR} (hsf:SFOK sf):MatOK (matOf sf):=by
  intro I s cs o l2 hM hz hB
  have e1:scM=8400000000:=rfl
  have e2:mStage=8400002048:=rfl
  have e3:regs=256:=rfl
  have e4:mSF=8400100000:=rfl
  have e5:xsB=8300000000:=rfl
  have e6:mA0=1000000000:=rfl
  have e7:zS=1000169344:=rfl
  have e8:zCnt=56448:=rfl
  have e9:mXK=8400000000:=rfl
  have eA:Lvm6.Whir.PQ.Int.layD.mA=1000000000:=rfl
  have eD:Lvm6.Whir.PQ.Int.layD.dD=440:=rfl
  have eN:Lvm6.Whir.PQ.Int.layD.nr=512:=rfl
  have hw:XGB.wB6 2=2617245696:=rfl
  rw [matOf,semXIR_seq,semXIR_seq,semXIR_seq]
  obtain ⟨i1,z1,f1,w1⟩:=phW_sem I s hM hz
  have hB1:BldIn (Lvm6.Whir.PQ.CNPD2.V2 bFmt) (semXIR I phW s).M cs o l2 :=
    bldIn_frame hB fun x hx hc ↦ f1 x hx (by unfold InCells at hc; omega)
  have o1:=o_phW I s
  generalize semXIR I phW s=s1 at i1 z1 f1 w1 hB1 o1 ⊢
  obtain ⟨⟨i2,o2,f2⟩,h2⟩:=hsf I s1 cs o l2 i1 z1 hB1
  have z2:2 ^ 34≤(semXIR I sf s1).M.size:=by rw [size_sem]; exact z1
  generalize semXIR I sf s1=s2 at i2 o2 f2 h2 z2 ⊢
  obtain ⟨i3,f3,v3⟩:=convC_sem I s2 i2 z2
  have z3:2 ^ 34≤(semXIR I convC s2).M.size:=by rw [size_sem]; exact z2
  have o3:=o_convC I s2
  generalize semXIR I convC s2=s3 at i3 f3 v3 z3 o3 ⊢
  obtain ⟨i4,f4,v4⟩:=zeroZ_sem I s3 i3 z3
  have o4:=o_zeroZ I s3
  generalize semXIR I zeroZ s3=s4 at i4 f4 v4 o4 ⊢
  refine ⟨⟨i4,by rw [o4,o3,o2,o1],fun x hx hx' hA ↦ ?_⟩,fun xs hL hadm hxs i hi j hj ↦ ?_⟩
  · rw [eA,eD,eN] at hA
    rw [f4 x hx (by omega),f3 x hx (by omega),f2 x hx (Or.inl (by lia)),f1 x hx (by lia)]
  · rw [eA,eD]
    rw [eN] at hi
    rw [eD] at hj
    have hxs1:XsAt s1.M xs:=xsAt_frame hxs fun k hk ↦ f1 _ (by lia) (by lia)
    have hst:=h2 xs hL hadm hxs1 (w1 xs hxs)
    have hinj:=injOn_of_xsAt hxs
    rw [AmatK_eq]
    by_cases hi5:i < 384
    · have ad:1000000000 + (440 + 1) * i + j=mA0 + 1764 * (i / 4) + j + 441 * ((⟨i % 4,Nat.mod_lt _
          (by norm_num)⟩:Fin 4):ℕ):=by
        simp only [Fin.val_mk]; lia
      rw [ad]
      unfold rdK
      rw [f4 _ (by lia) (by lia)]
      have v:=v3 (i / 4) (by lia) j (by lia) ⟨i % 4,Nat.mod_lt _ (by norm_num)⟩
      unfold rdK at v
      rw [v]
      by_cases hi4:i < 320
      · rw [dif_pos hi4,Rs_alg (hinj:=hinj),hst.1 (i / 4) (by lia) j (by lia)]
        rfl
      · rw [dif_neg hi4,if_pos hi5,RfK,Rf_alg (hinj:=hinj),
          show i / 4=80 + (i - 320) / 4 by lia,hst.2 _ (by lia) j (by lia)]
    · rw [dif_neg (by lia),if_neg hi5]
      unfold rdK
      rw [v4 _ (by lia) (by lia)]
      rfl
open Lvm6.Subfield32 Lvm6.Subfield32.Static Lvm6.Subfield32.Machine in
private theorem phase_stats (E:XIR) (inv:List Prim) (hinv:inv.length=517)
    (hc:cost E 0=1873) (hz:sizeIR E=1873) (hf:fixed E=true ∧ hasOutF E=false) :
    let a:XIR:=.seq (.load cvV wP)
      (.seq (.seq E (.store wQr cvV)) (.blk [.op .add wP wP cOne,.op .add wQr wQr cOne]))
    let b:XIR:=.seq (.blk [.const wAc (toWord 1),.const wR (toWord mXK),.const wJr (toWord 0),.const wN2 (toWord 696)])
      (.seq (.load wXr wQr) (.seq (.loopK wC2 wN2 (toWord 696) w2In) (.seq (.blk inv)
        (.seq (.store wS wI) (.blk [.op .add wS wS cOne,.op .add wQr wQr cOne,.op .add wKr wKr cOne])))))
    let p:XIR:=.seq (.seq (.blk [.const wP (toWord xsB),.const wQr (toWord mXK),.const wN1 (toWord 696)])
      (.loopK wC1 wN1 (toWord 696) a))
      (.seq (.blk [.const wQr (toWord mXK),.const wS (toWord mW),.const wKr (toWord 0),.const wN3 (toWord 696)])
        (.loopK wC3 wN3 (toWord 696) b))
    cost p 0=15134551 ∧ fixed p=true ∧ hasOutF p=false ∧ sizeIR p≤3014:=by
  simp only [cost,fixed,hasOutF,sizeIR,hc,hz,hf.1,hf.2,hinv]
  decide +kernel
open Lvm6.Subfield32 Lvm6.Subfield32.Static Lvm6.Subfield32.Machine in
private theorem phW_stats :
    cost phW 0=15134551 ∧ fixed phW=true ∧ hasOutF phW=false ∧ sizeIR phW≤3014:=
  phase_stats (basisCode cvV gates) (invKC wI wAc) (len_invKC wI wAc)
    (basis_cost cvV 0 gates) (basis_size cvV gates) (basis_static cvV gates)
theorem cost_phW_exact : cost phW 0 = 15134551:=phW_stats.1
open Lvm6.Subfield32.Static in
private theorem phW_checked : Checked phW 20000000 3014:=
  ⟨(wellFormed_iff _).2 ⟨phW1_wf,phW2_wf⟩,phW_stats.2.1,phW_stats.2.2.1,
    cost_phW_exact.le.trans (by decide),phW_stats.2.2.2⟩
theorem checked_matOf {sf:XIR} (h:Checked sf 85000000000000 70000):Checked (matOf sf) cMat zMat:=by
  have hW:=phW_checked
  have hC:=conversion_checked
  have hZ:Checked zeroZ 1000000 24:=⟨by decide,by decide,by decide,by decide,by decide⟩
  have:=checked_seq hW (checked_seq h (checked_seq hC hZ))
  exact ⟨this.1,this.2.1,this.2.2.1,le_trans this.2.2.2.1 (by norm_num [cMat]),
    le_trans this.2.2.2.2 (by norm_num [zMat])⟩
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.BLD
open Finset LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Protocol.Compile
def RS (e:Ev):Prop:=(∃ x,e = .read x)∨(∃ x,e = .sample x)
def AllRS (l:List Ev):Prop := ∀ e∈l,RS e
theorem allRS_append {A B:List Ev} (hA:AllRS A) (hB:AllRS B):AllRS (A ++ B):=by
  intro e he
  rcases List.mem_append.1 he with h | h
  exacts [hA e h,hB e h]
theorem allRS_nil:AllRS []:=fun _ h ↦ absurd h List.not_mem_nil
theorem l2Val_app_l {A B:List Ev} {k:ℕ} (h:k < A.length):l2Val (A ++ B) k=l2Val A k:=by
  unfold l2Val; rw [List.getElem?_append_left h]
theorem l2Val_app_r {A B:List Ev} {k j:ℕ} (h:A.length + j=k):l2Val (A ++ B) k=l2Val B j:=by
  subst h; unfold l2Val; rw [List.getElem?_append_right (by lia)]; simp
theorem l2Val_cons {e:Ev} {A:List Ev} {k:ℕ}:l2Val (e :: A) (k + 1)=l2Val A k:=by
  simp [l2Val]
theorem l2Val_read0 {x:E} {A:List Ev}:l2Val (.read x :: A) 0=e2OfE x:=by simp [l2Val]
theorem l2Val_sample0 {x:E} {A:List Ev}:l2Val (.sample x :: A) 0=e2OfE x:=by simp [l2Val]
theorem ofFn_l2Val_samples (cs:List E) :
    List.ofFn (fun i:Fin cs.length ↦ l2Val (cs.map Ev.sample) i)=cs.map e2OfE:=by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [l2Val]
variable {α β:Type}
theorem abr {p:VerifierProgram α} {f:α→VerifierProgram β} {l:List Ev} {b:β}
    (h:(p >>= f).after l=some (.ret b)) :
    ∃ a l₁ l₂,l=l₁ ++ l₂∧p.after l₁=some (.ret a)∧(f a).after l₂=some (.ret b) :=
  after_bind_ret h
theorem pure_run {a b:α} {l:List Ev} (h:(pure a:VerifierProgram α).after l=some (.ret b)) :
    l=[]∧b=a:=by
  obtain ⟨rfl,h⟩:=after_ret_eq h
  cases h
  exact ⟨rfl,rfl⟩
theorem require_run {c:Prop} [Decidable c] {l:List Ev} {u:Unit}
    (h:(VerifierProgram.require c).after l=some (.ret u)):l=[]∧c:=by
  unfold VerifierProgram.require at h
  split_ifs at h with hc
  · exact ⟨(after_ret_eq h).1,hc⟩
  · exact (after_fail h).elim
theorem readScalar_run {l:List Ev} {x:E} (h:VerifierProgram.readScalar.after l=some (.ret x)) :
    l=[.read x]:=by
  rcases l with _ | ⟨e,es⟩
  · simp [VerifierProgram.readScalar,VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.readScalar,VerifierProgram.after] at h
    obtain ⟨rfl,h2⟩:=after_ret_eq h
    cases h2
    rfl
theorem rd_chalE2T (x:E):chalE2T.toChalIface.rd x=e2OfE x:=rfl
theorem readF_run {l:List Ev} {y:E2} (h:(readF chalE2T.toChalIface).after l=some (.ret y)) :
    ∃ x,l=[.read x]∧y=e2OfE x:=by
  obtain ⟨x,l₁,l₂,rfl,h1,h2⟩:=abr h
  obtain ⟨rfl,rfl⟩:=pure_run h2
  exact ⟨x,by rw [readScalar_run h1]; rfl,rd_chalE2T x⟩
theorem readFs_run : ∀ (k:ℕ) {l:List Ev} {xs:List E2},
    (readFs chalE2T.toChalIface k).after l=some (.ret xs) →
    l.length=k∧AllRS l∧xs=List.ofFn (fun i:Fin k ↦ l2Val l i)
  | 0,l,xs,h => by
    obtain ⟨rfl,rfl⟩:=pure_run h
    exact ⟨rfl,allRS_nil,rfl⟩
  | k + 1,l,xs,h => by
    obtain ⟨y,l₁,l₂,rfl,h1,h2⟩:=abr h
    obtain ⟨x,rfl,rfl⟩:=readF_run h1
    obtain ⟨ys,l₃,l₄,rfl,h3,h4⟩:=abr h2
    obtain ⟨rfl,rfl⟩:=pure_run h4
    obtain ⟨hl,hr,rfl⟩:=readFs_run k h3
    refine ⟨by simp [hl],?_,?_⟩
    · simp only [List.append_nil]
      exact allRS_append (fun e he ↦ by simp at he; exact Or.inl ⟨x,he⟩) hr
    · simp only [List.append_nil,List.singleton_append,List.ofFn_succ,Fin.val_zero,l2Val_read0,
        Fin.val_succ,l2Val_cons]
theorem drawN_run' {γ:Type} {f:List E→VerifierProgram γ} {c:γ} :
    ∀ (n:ℕ) (l:List Ev),(Lvm6.drawN n f).after l=some (.ret c) →
      ∃ cs l',cs.length=n∧l=cs.map Ev.sample ++ l'∧(f cs).after l'=some (.ret c)
  | 0,l,h => ⟨[],l,rfl,rfl,h⟩
  | n + 1,l,h => by
    rcases l with _ | ⟨e,es⟩
    · simp [Lvm6.drawN,VerifierProgram.after] at h
    · cases e <;> simp [Lvm6.drawN,VerifierProgram.after] at h
      rename_i c₀
      obtain ⟨cs,l',hlen,rfl,hf⟩:=drawN_run' (f:=fun cs ↦ f (c₀ :: cs)) n es h
      exact ⟨c₀ :: cs,l',by simp [hlen],rfl,hf⟩
theorem grp6P_run (pw:E→Prop) [DecidablePred pw] {k:ℕ} {l:List Ev} {ys:List E2}
    (h:(Lvm6.grp6P pw k).after l=some (.ret ys)) :
    ∃ (x c:E) (cs:List E),l=Ev.read x :: Ev.sample c :: cs.map Ev.sample∧cs.length=k ∧
      ys=e2OfE c :: cs.map e2OfE:=by
  rcases l with _ | ⟨e,es⟩
  · simp [Lvm6.grp6P,VerifierProgram.after,VerifierProgram.readScalar,VerifierProgram.bind] at h
  · cases e <;> simp [Lvm6.grp6P,VerifierProgram.after,VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    rcases es with _ | ⟨e,es⟩
    · simp [Lvm6.draws6P,VerifierProgram.after] at h
    · cases e <;> simp [Lvm6.draws6P,VerifierProgram.after] at h
      rename_i c
      split at h
      · obtain ⟨cs,l',hlen,rfl,hf⟩:=drawN_run' k es h
        obtain ⟨rfl,hr⟩:=after_ret_eq hf
        exact ⟨x,c,cs,by simp,hlen,
          (by simpa using hr.symm:e2OfE c :: cs.map e2OfE=ys).symm⟩
      · cases es <;> simp [VerifierProgram.after] at h
theorem grpT_run (T k:ℕ) {l:List Ev} {ys:List E2} (h:(chalE2T.grpT T k).after l=some (.ret ys)) :
    l.length=k + 2∧AllRS l∧ys=List.ofFn (fun i:Fin (k + 1) ↦ l2Val l (i + 1)):=by
  obtain ⟨x,c,cs,rfl,rfl,rfl⟩:=grp6P_run (Lvm6.powOKT T) (k:=k) h
  refine ⟨by simp,?_,?_⟩
  · intro e he
    simp only [List.mem_cons,List.mem_map] at he
    rcases he with rfl | rfl | ⟨y,-,rfl⟩
    exacts [Or.inl ⟨x,rfl⟩,Or.inr ⟨c,rfl⟩,Or.inr ⟨y,rfl⟩]
  · rw [List.ofFn_succ]
    simp only [Fin.val_zero,zero_add,l2Val_cons,l2Val_sample0,Fin.val_succ]
    congr 1
    exact (ofFn_l2Val_samples cs).symm
theorem roundD_run {st st':E2 × List E2} {l:List Ev} (h:(roundD st).after l=some (.ret st')) :
    l.length=4∧AllRS l∧st'.2=st.2 ++ [l2Val l 3]:=by
  unfold roundD at h
  obtain ⟨m,l₁,l₂,rfl,h1,h2⟩:=abr h
  obtain ⟨rv,l₃,l₄,rfl,h3,h4⟩:=abr h2
  obtain ⟨rfl,rfl⟩:=pure_run h4
  obtain ⟨hl1,hr1,-⟩:=readFs_run 2 h1
  obtain ⟨hl3,hr3,rfl⟩:=grpT_run _ _ h3
  simp only [List.append_nil]
  refine ⟨by simp [hl1,hl3],allRS_append hr1 hr3,?_⟩
  simp only [gv,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [l2Val_app_r (show l₁.length + 1=3 by lia)]
theorem roundsD_run : ∀ (k:ℕ) {st st':E2 × List E2} {l:List Ev},
    (roundsD k st).after l=some (.ret st') →
    l.length=4 * k∧AllRS l∧st'.2=st.2 ++ List.ofFn (fun r:Fin k ↦ l2Val l (4 * r + 3))
  | 0,st,st',l,h => by
    obtain ⟨rfl,rfl⟩:=pure_run h
    exact ⟨rfl,allRS_nil,by simp⟩
  | k + 1,st,st',l,h => by
    simp only [roundsD] at h
    obtain ⟨st₁,l₁,l₂,rfl,h1,h2⟩:=abr h
    obtain ⟨hl1,hr1,e1⟩:=roundD_run h1
    obtain ⟨hl2,hr2,e2⟩:=roundsD_run k h2
    refine ⟨by simp [hl1,hl2]; ring,allRS_append hr1 hr2,?_⟩
    rw [e2,e1,List.ofFn_succ,List.append_assoc,List.singleton_append]
    simp only [Fin.val_zero,mul_zero,zero_add,Fin.val_succ]
    rw [l2Val_app_l (by lia)]
    congr 2
    congr 1; funext r
    exact (l2Val_app_r (by lia)).symm
theorem innerD_run {w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)} {σ:E2} {s:Fin (159 + 1)→E2}
    {v:List E2} {l:List Ev} {bo:OutD} (h:(innerD w σ s v).after l=some (.ret bo)) :
    l.length=81∧AllRS l∧admD bo ∧ ∀ L:List Ev,bo=decBo (l2Val (l ++ L)):=by
  unfold innerD at h
  obtain ⟨st,la,r1,rfl,ha,hA⟩:=abr h
  obtain ⟨hh,lb,r2,rfl,hb,hB⟩:=abr hA
  obtain ⟨_,lc,r3,rfl,hc,hC⟩:=abr hB
  obtain ⟨rfl,-⟩:=require_run hc
  obtain ⟨zv,ld,r4,rfl,hd,hD⟩:=abr hC
  obtain ⟨_,le,r5,rfl,he,hE⟩:=abr hD
  obtain ⟨rfl,hz⟩:=require_run he
  obtain ⟨V,lf,r6,rfl,hf,hF⟩:=abr hE
  obtain ⟨_,lg,r7,rfl,hg,hG⟩:=abr hF
  obtain ⟨rfl,-⟩:=require_run hg
  obtain ⟨rfl,rfl⟩:=pure_run hG
  obtain ⟨hla,hra,est⟩:=roundsD_run 12 ha
  obtain ⟨hlb,hrb,rfl⟩:=readFs_run 16 hb
  obtain ⟨hld,hrd,rfl⟩:=grpT_run _ _ hd
  obtain ⟨hlf,hrf,rfl⟩:=readFs_run 15 hf
  simp only [List.nil_append,List.append_nil]
  refine ⟨by simp [hla,hlb,hld,hlf],allRS_append hra (allRS_append hrb (allRS_append hrd hrf)),
    hz,fun L ↦ ?_⟩
  simp only [List.append_assoc]
  have e1:(List.ofFn fun r:Fin 12 ↦ l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) (4 * r + 3))=st.2:=by
    rw [est,List.nil_append]
    congr 1; funext r
    exact l2Val_app_l (by lia)
  have e2:(List.ofFn fun c:Fin 16 ↦ l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) (48 + c)) =
      List.ofFn (fun i:Fin 16 ↦ l2Val lb i):=by
    congr 1; funext c
    rw [l2Val_app_r (show la.length + c=48 + c by lia),l2Val_app_l (by lia)]
  have e3:l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) 65 =
      gv (k:=1) (List.ofFn (fun i:Fin (0 + 1) ↦ l2Val ld (i + 1))) 0:=by
    rw [l2Val_app_r (show la.length + 17=65 by lia),l2Val_app_r (show lb.length + 1=17 by lia),
      l2Val_app_l (by lia)]
    simp [gv]
  have e4:(List.ofFn fun u:Fin 15 ↦ l2Val (la ++ (lb ++ (ld ++ (lf ++ L)))) (66 + u)) =
      List.ofFn (fun i:Fin 15 ↦ l2Val lf i):=by
    congr 1; funext u
    rw [l2Val_app_r (show la.length + (18 + u)=66 + u by lia),
      l2Val_app_r (show lb.length + (2 + u)=18 + u by lia),
      l2Val_app_r (show ld.length + u=2 + u by lia),l2Val_app_l (by lia)]
  simp only [decBo,e1,e2,e3,e4]
theorem decodeL2 (b:Module.Basis (Fin 4) B32 E2):DecodeL2 b:=by
  intro w σ s v l bo γv rv ⟨l₁,l₃,l₄,l₅,hl,h1,h3,h4⟩
  subst hl
  change (innerD w σ s v).after l₁=some (.ret bo) at h1
  change (chalE2T.grpT (2 ^ 60) 95).after l₃=some (.ret γv) at h3
  change (readFs chalE2T.toChalIface 128).after l₄=some (.ret rv) at h4
  obtain ⟨hl1,hr1,hadm,hbo⟩:=innerD_run h1
  obtain ⟨hl3,hr3,rfl⟩:=grpT_run _ _ h3
  obtain ⟨hl4,hr4,rfl⟩:=readFs_run 128 h4
  refine ⟨fun k hk ↦ ?_,hbo _,hadm,?_,?_⟩
  · have hP:AllRS (l₁ ++ (l₃ ++ l₄)):=allRS_append hr1 (allRS_append hr3 hr4)
    have hk':k < (l₁ ++ (l₃ ++ l₄)).length:=by simp [hl1,hl3,hl4]; lia
    have e:(l₁ ++ (l₃ ++ (l₄ ++ l₅)))[k]? = some (l₁ ++ (l₃ ++ l₄))[k]:=by
      rw [show l₁ ++ (l₃ ++ (l₄ ++ l₅))=(l₁ ++ (l₃ ++ l₄)) ++ l₅ by simp,
        List.getElem?_append_left hk',List.getElem?_eq_getElem hk']
    rw [e]
    rcases hP _ (List.getElem_mem hk') with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact Or.inl ⟨x,by rw [hx]⟩
    · exact Or.inr ⟨x,by rw [hx]⟩
  · show _=List.ofFn (n:=95 + 1) _
    congr 1; funext i
    rw [l2Val_app_r (show l₁.length + (1 + i)=82 + i by lia),
      l2Val_app_l (by lia),add_comm]
  · show _=List.ofFn (n:=128) _
    congr 1; funext i
    rw [l2Val_app_r (show l₁.length + (97 + i)=178 + i by lia),
      l2Val_app_r (show l₃.length + i=97 + i by lia),l2Val_app_l (by lia)]
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.FD
open Lvm6.Subfield32.Machine (copyPoint)
                                  def wK0:ℕ:=192
                                def wKn:ℕ:=193
                              def wPs:ℕ:=194
                             def wPX:ℕ:=195
                             def wPY:ℕ:=196
                         def wX:ℕ:=197
                           def wPt:ℕ:=198
                                                def wB:ℕ:=199
                                            def wQ:ℕ:=200
                                def wJ:ℕ:=201
                              def wJn:ℕ:=202
                       def wV:ℕ:=203
                    def wT:ℕ:=204
def innerB:XIR :=
  .seq (.load wV wB) (.seq (.store wQ wV)
    (.blk [.op .add wB wB cOne,.const wT (toWord 696),.op .add wQ wQ wT]))
def outerB:XIR :=
  .seq (.load wX wPs) (.seq (copyPoint wPt wX) (.seq (.store wPX wPt)
    (.seq (.blk [.const wT (toWord 32),.op .mul wB wX wT,.const wT (toWord (XGB.wB6 2)),
        .op .add wB wB wT,.op .or wQ wPY wPY,.const wJn (toWord 32)])
      (.seq (.loopK wJ wJn (toWord 32) innerB)
        (.blk [.op .add wPs wPs cOne,.op .add wPX wPX cOne,.op .add wPY wPY cOne])))))
def wr:XIR :=
  .seq (.blk [.const wPs (toWord xsB),.const wPX (toWord Lvm6.Whir.PQ.Int.layD.mX),
      .const wPY (toWord Lvm6.Whir.PQ.Int.layD.mY),.const wKn (toWord 696)])
    (.loopK wK0 wKn (toWord 696) outerB)
open Lvm6.Subfield32.Static in
private theorem write_stats (E:XIR) (ec:cost E 0=1873) (ez:sizeIR E=1873)
    (ef:fixed E=true ∧ hasOutF E=false) :
    let outerB:XIR:=.seq (.load wX wPs) (.seq (.seq (.blk [.op .or wPt wX wX]) E) (.seq (.store wPX wPt)
      (.seq (.blk [.const wT (toWord 32),.op .mul wB wX wT,.const wT (toWord (XGB.wB6 2)),
          .op .add wB wB wT,.op .or wQ wPY wPY,.const wJn (toWord 32)])
        (.seq (.loopK wJ wJn (toWord 32) innerB)
          (.blk [.op .add wPs wPs cOne,.op .add wPX wPX cOne,.op .add wPY wPY cOne])))))
    let p:XIR:=.seq (.blk [.const wPs (toWord xsB),.const wPX (toWord Lvm6.Whir.PQ.Int.layD.mX),
        .const wPY (toWord Lvm6.Whir.PQ.Int.layD.mY),.const wKn (toWord 696)])
      (.loopK wK0 wKn (toWord 696) outerB)
    cost p 0=1664848 ∧ fixed p=true ∧ hasOutF p=false ∧ sizeIR p≤zWr:=by
  simp only [cost,fixed,hasOutF,sizeIR,ec,ez,ef.1,ef.2]
  decide +kernel
open Lvm6.Subfield32 Lvm6.Subfield32.Machine Lvm6.Subfield32.Static in
private theorem wr_stats :
    cost wr 0=1664848 ∧ fixed wr=true ∧ hasOutF wr=false ∧ sizeIR wr≤zWr:=
  write_stats (basisCode wPt gates) (basis_cost wPt 0 gates) (basis_size wPt gates) (basis_static wPt gates)
theorem cost_wr_exact : cost wr 0 = 1664848:=wr_stats.1
open Lvm6.Subfield32 Lvm6.Subfield32.Machine Lvm6.Subfield32.Static in
theorem wr_checked:Checked wr cWr zWr:=by
  have hw:WF wr:=by
    simp only [wr,outerB,innerB,copyPoint,WF,Writes,basis_wf wPt (by decide),
      basis_no_write wPt wK0 (by decide) (by decide) (by decide)]
    simp +decide [Prim.dst]
  exact ⟨(wellFormed_iff _).2 hw,wr_stats.2.1,wr_stats.2.2.1,
    cost_wr_exact.le.trans (by decide),wr_stats.2.2.2⟩
theorem wf_wr:WF wr:=(Lvm6.Subfield32.Static.wellFormed_iff wr).1 wr_checked.1
theorem wf_innerB:WF innerB:=wf_wr.2.2.2.2.2.2.2.2.1.2.2.2
theorem wf_outerB:WF outerB:=wf_wr.2.2.2.2
theorem wtn (w:Word):toWord w.toNat=w:=BitVec.eq_of_toNat_eq (toNat_toWord w.isLt)
theorem one_w {M:Mem} (hM:Inv M):rd M cOne=toWord 1:=hM.2 0 (by decide)
theorem loopK_inv' (I:Array Word) {c n K:ℕ} (b:XIR) (hb:WF b) (P:ℕ→Mem→Prop)
    (s:St) (hM:Inv s.M) (hc:4 < c) (hcr:c < regs) (hn:n≠c)
    (hN:rd s.M n=toWord K) (hK:K < 2 ^ 64)
    (hP : ∀ j M M',(∀ i,i≠c→i≠cTmp→ rd M' i=rd M i)→M'.size=M.size→P j M →
      P j M')
    (h0:P 0 s.M)
    (hstep : ∀ j (s':St),j < K→Inv s'.M→P j s'.M→P (j + 1) (semXIR I b s').M) :
    P K (semXIR I (.loopK c n (toWord K) b) s).M∧Inv (semXIR I (.loopK c n (toWord K) b) s).M:=by
  have:=loopK_run I b (fun j (s':St) => Inv s'.M∧P j s'.M) s hM hc hcr hn hN hK
    ⟨inv_entryK hM hc,hP 0 _ _ (fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2))
      (size_entryK ..) h0⟩
    (fun j (s':St) hj ⟨h1,h2⟩ => ⟨inv_decS (inv_sem I hb h1) (by lia),
      hP (j + 1) _ _ (fun i hi _ => rd_decS (Ne.symm hi) _) (size_decS ..) (hstep j s' hj h1 h2)⟩)
  exact ⟨this.2,this.1⟩
theorem innerB_step (I:Array Word) (s:St) (hM:Inv s.M) (hsz:2 ^ 34≤s.M.size) {q:ℕ}
    (hQ:rd s.M wQ=toWord q) (hq:regs≤q) (hq2:q < 2 ^ 34) :
    rd (semXIR I innerB s).M q=rd s.M (rd s.M wB).toNat ∧
    (∀ i,regs≤ i→i≠q→ rd (semXIR I innerB s).M i=rd s.M i) ∧
    rd (semXIR I innerB s).M wB=toWord ((rd s.M wB).toNat + 1) ∧
    rd (semXIR I innerB s).M wQ=toWord (q + 696):=by
  have hr:regs=256:=rfl
  rw [innerB,semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=wV) (p:=wB) (x:=(rd s.M wB).toNat) (by decide)
    (by decide) (wtn _).symm (BitVec.isLt _)
  have z1:(semXIR I (.load wV wB) s).M.size=s.M.size:=size_sem ..
  generalize semXIR I (.load wV wB) s=s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨t1,t2,hM2⟩:=store_sem I s1 hM1 (p:=wQ) (v:=wV) (x:=q) (by decide) (by decide)
    (by rw [l2 _ (by decide)]; exact hQ) hq (by lia) (by lia)
  have z2:(semXIR I (.store wQ wV) s1).M.size=s1.M.size:=size_sem ..
  generalize semXIR I (.store wQ wV) s1=s2 at t1 t2 hM2 z2
  have hs2:regs≤s2.M.size:=hM2.1
  simp only [hr] at hs2
  have hB2:rd s2.M wB=rd s.M wB:=by
    rw [t2 _ (by simp only [wB,hr] at *; lia) (by decide),l2 _ (by decide)]
  have hQ2:rd s2.M wQ=toWord q:=by
    rw [t2 _ (by simp only [wQ,hr] at *; lia) (by decide),l2 _ (by decide),hQ]
  have h12:rd s2.M cOne=toWord 1:=one_w hM2
  refine ⟨?_,fun i hi hiq => ?_,?_,?_⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst,wB,wT,wQ,hr] at hq ⊢; lia),t1,l1]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst,wB,wT,wQ,hr] at hi ⊢; lia),
      t2 i hiq (by simp only [cTmp,hr] at *; lia),l2 i (by simp only [wV,hr] at *; lia)]
  · simp only [sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wB,wT,wQ]; omega)) only
      [rd_set_self,rd_set_ne]
    rw [hB2,h12,← wtn (rd s.M wB),add_toWord,wtn]
  · simp only [sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wB,wT,wQ]; omega)) only
      [rd_set_self,rd_set_ne]
    rw [hQ2,add_toWord]
theorem inner_loop (I:Array Word) (s:St) (hM:Inv s.M) (hsz:2 ^ 34≤s.M.size) {Q0:ℕ}
    (hQ:rd s.M wQ=toWord Q0) (hq:regs≤Q0) (hq2:Q0 + 696 * 32≤2 ^ 34)
    (hJn:rd s.M wJn=toWord 32) (B0:ℕ) :
    Inv (semXIR I (.loopK wJ wJn (toWord 32) innerB) s).M ∧
    (∀ i,regs≤ i→(∀ j < 32,i≠Q0 + 696 * j) →
      rd (semXIR I (.loopK wJ wJn (toWord 32) innerB) s).M i=rd s.M i) ∧
    (rd s.M wB=toWord B0→ regs≤B0→B0 + 32≤Q0 →
      ∀ j < 32,rd (semXIR I (.loopK wJ wJn (toWord 32) innerB) s).M (Q0 + 696 * j) =
        rd s.M (B0 + j)):=by
  have hr:regs=256:=rfl
  let D:Prop:=rd s.M wB=toWord B0∧regs≤B0∧B0 + 32≤Q0
  let P:ℕ→Mem→Prop:=fun j M => rd M wQ=toWord (Q0 + 696 * j)∧2 ^ 34≤M.size ∧
    (∀ i,regs≤ i→(∀ j' < j,i≠Q0 + 696 * j')→ rd M i=rd s.M i) ∧
    (D→ rd M wB=toWord (B0 + j) ∧ ∀ j' < j,rd M (Q0 + 696 * j')=rd s.M (B0 + j'))
  have hfin:=loopK_inv' I innerB wf_innerB P s hM (c:=wJ) (n:=wJn) (K:=32) (by decide)
    (by decide) (by decide) hJn (by norm_num)
    (fun j M M' hag hs ⟨p1,p2,p3,p4⟩ => by
      refine ⟨by rw [hag _ (by decide) (by decide),p1],by rw [hs]; exact p2,
        fun i hi hj => by
          rw [hag _ (by simp only [wJ,hr] at *; lia) (by simp only [cTmp,hr] at *; lia),
            p3 i hi hj],
        fun hD => ⟨by rw [hag _ (by decide) (by decide),(p4 hD).1],fun j' hj' => by
          rw [hag _ (by simp only [wJ,hr] at *; lia) (by simp only [cTmp,hr] at *; lia),
            (p4 hD).2 j' hj']⟩⟩)
    ⟨by rw [hQ,Nat.mul_zero,Nat.add_zero],hsz,fun i _ _ => rfl,
      fun hD => ⟨by rw [hD.1,Nat.add_zero],fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩⟩
    (fun j s' hj hM' ⟨p1,p2,p3,p4⟩ => by
      obtain ⟨e1,e2,e3,e4⟩:=innerB_step I s' hM' p2 p1 (by lia) (by lia)
      refine ⟨by rw [e4]; ring_nf,by rw [size_sem]; exact p2,fun i hi hj' => ?_,fun hD => ?_⟩
      · rw [e2 i hi (hj' j (by lia)),p3 i hi (fun j'' h'' => hj' j'' (by lia))]
      · obtain ⟨d1,d2,d3⟩:=hD
        obtain ⟨w1,w2⟩:=p4 ⟨d1,d2,d3⟩
        have hb:(rd s'.M wB).toNat=B0 + j:=by rw [w1,toNat_toWord (by lia)]
        refine ⟨by rw [e3,hb,Nat.add_assoc],fun j' hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · rw [e2 _ (by lia) (by lia),w2 j' h]
        · subst h
          rw [e1,hb,p3 _ (by lia) (fun j'' _ => by lia)])
  obtain ⟨⟨-,-,f3,f4⟩,hInv⟩:=hfin
  exact ⟨hInv,fun i hi hj => f3 i hi (fun j' hj' => hj j' hj'),
    fun h1 h2 h3 j hj => (f4 ⟨h1,h2,h3⟩).2 j hj⟩
local notation "mXw" => Lvm6.Whir.PQ.Int.layD.mX
local notation "mYw" => Lvm6.Whir.PQ.Int.layD.mY
theorem not_writes_of {P:XIR} {r:ℕ} (h:Lvm6.Subfield32.Static.writesB P r=false) :
    ¬ Writes P r:=fun hw => by
  rw [(Lvm6.Subfield32.Static.writesB_iff P r).2 hw] at h; exact Bool.noConfusion h
theorem wf_innerL:WF (.loopK wJ wJn (toWord 32) innerB):=wf_outerB.2.2.2.2.1
theorem outerB_step (I:Array Word) (s:St) (hM:Inv s.M) (hsz:2 ^ 34≤s.M.size) {k:ℕ}
    (hk:k < 696) (hPs:rd s.M wPs=toWord (xsB + k)) (hPX:rd s.M wPX=toWord (mXw + k))
    (hPY:rd s.M wPY=toWord (mYw + k)) :
    rd (semXIR I outerB s).M wPs=toWord (xsB + (k + 1)) ∧
    rd (semXIR I outerB s).M wPX=toWord (mXw + (k + 1)) ∧
    rd (semXIR I outerB s).M wPY=toWord (mYw + (k + 1)) ∧
    (∀ i,regs≤ i→i≠mXw + k→(∀ j < 32,i≠mYw + k + 696 * j) →
      rd (semXIR I outerB s).M i=rd s.M i) ∧
    rd (semXIR I outerB s).M (mXw + k) =
      toWord (Lvm6.Subfield32.encode (rd s.M (xsB + k)).toNat) ∧
    ((rd s.M (xsB + k)).toNat < 2 ^ 22 → ∀ j < 32,
      rd (semXIR I outerB s).M (mYw + k + 696 * j) =
        rd s.M (XGB.wB6 2 + 32 * (rd s.M (xsB + k)).toNat + j)):=by
  have hr:regs=256:=rfl
  have hmX:mXw=2000000000:=rfl
  have hmY:mYw=3000000000:=rfl
  have hxs:xsB=8300000000:=rfl
  have hw:XGB.wB6 2=2617245696:=rfl
  set xv:=(rd s.M (xsB + k)).toNat with hxv
  rw [outerB,semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=wX) (p:=wPs) (x:=xsB + k) (by decide)
    (by decide) hPs (by lia)
  have z1:(semXIR I (.load wX wPs) s).M.size=s.M.size:=size_sem ..
  generalize semXIR I (.load wX wPs) s=s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  have c1:=Lvm6.Subfield32.Machine.copyPoint_eq wPt wX (by decide) (by decide) I s1 hM1
  have c2:=fun q hq hqd =>
    Lvm6.Subfield32.Machine.copyPoint_frame wPt wX q (by decide) (by decide) hq hqd I s1 hM1
  have hM2:=inv_sem I (Lvm6.Subfield32.Machine.copyPoint_wf wPt wX (by decide)) hM1
  have z2:(semXIR I (copyPoint wPt wX) s1).M.size=s1.M.size:=size_sem ..
  rw [l1] at c1
  generalize semXIR I (copyPoint wPt wX) s1=s2 at c1 c2 hM2 z2
  rw [semXIR_seq]
  obtain ⟨t1,t2,hM3⟩:=store_sem I s2 hM2 (p:=wPX) (v:=wPt) (x:=mXw + k) (by decide)
    (by decide) (by rw [c2 _ (by decide) (by decide),l2 _ (by decide),hPX]) (by lia) (by lia)
    (by lia)
  have z3:(semXIR I (.store wPX wPt) s2).M.size=s2.M.size:=size_sem ..
  generalize semXIR I (.store wPX wPt) s2=s3 at t1 t2 hM3 z3
  have rg : ∀ r,r < regs→ r≠wPt→9≤r→ r≠wX→ rd s3.M r=rd s.M r:=fun r h1 h2 h3 h4 => by
    rw [t2 _ (by lia) (by simp only [cTmp]; lia),c2 _ (Or.inr h3) h2,l2 _ h4]
  have hp : ∀ i,regs≤ i→i≠mXw + k→ rd s3.M i=rd s.M i:=fun i h1 h2 => by
    rw [t2 _ h2 (by simp only [cTmp]; lia),c2 _ (Or.inr (by lia)) (by simp only [wPt]; lia),
      l2 _ (by simp only [wX]; lia)]
  have hX3:rd s3.M wX=toWord xv:=by
    rw [t2 _ (by simp only [wX,hmX]; lia) (by decide),c2 _ (by decide) (by decide),l1,wtn]
  have hPY3:rd s3.M wPY=toWord (mYw + k):=by rw [rg _ (by decide) (by decide) (by decide) (by decide),hPY]
  have hPs3:rd s3.M wPs=toWord (xsB + k):=by rw [rg _ (by decide) (by decide) (by decide) (by decide),hPs]
  have hPX3:rd s3.M wPX=toWord (mXw + k):=by rw [rg _ (by decide) (by decide) (by decide) (by decide),hPX]
  have hmX3:rd s3.M (mXw + k)=toWord (Lvm6.Subfield32.encode xv):=by rw [t1,c1]
  clear t1 t2 c1 c2 l1 l2 hM1 hM2
  rw [semXIR_seq]
  set B6:List Prim:=[.const wT (toWord 32),.op .mul wB wX wT,.const wT (toWord (XGB.wB6 2)),
    .op .add wB wB wT,.op .or wQ wPY wPY,.const wJn (toWord 32)] with hB6
  have hs3:=hM3.1
  simp only [hr] at hs3
  have b1:rd (semXIR I (.blk B6) s3).M wB=toWord (xv * 32 + XGB.wB6 2):=by
    simp only [hB6,sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wB,wT,wQ,wJn]; omega)) only
      [rd_set_self,rd_set_ne]
    rw [hX3,mul_toWord,add_toWord]
  have b2:rd (semXIR I (.blk B6) s3).M wQ=toWord (mYw + k):=by
    simp only [hB6,sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wB,wT,wQ,wJn]; omega)) only
      [rd_set_self,rd_set_ne]
    rw [hPY3]; exact BitVec.or_self
  have b3:rd (semXIR I (.blk B6) s3).M wJn=toWord 32:=by
    simp only [hB6,sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wB,wT,wQ,wJn]; omega)) only
      [rd_set_self,rd_set_ne]
  have b4 : ∀ r,(∀ p∈B6,p.dst≠r)→ rd (semXIR I (.blk B6) s3).M r=rd s3.M r :=
    fun r h => rd_blk_of_not_dst I _ s3 h
  have hM4:=inv_sem I (P := .blk B6) wf_outerB.2.2.2.1 hM3
  have z4:(semXIR I (.blk B6) s3).M.size=s3.M.size:=size_sem ..
  have hp4 : ∀ i,regs≤ i→i≠mXw + k→ rd (semXIR I (.blk B6) s3).M i=rd s.M i :=
    fun i h1 h2 => by
      rw [b4 i (by simp [hB6,Prim.dst,wT,wB,wQ,wJn,hr] at h1 ⊢; lia),hp i h1 h2]
  have hPs4:rd (semXIR I (.blk B6) s3).M wPs=toWord (xsB + k):=by
    rw [b4 _ (by simp +decide [hB6,Prim.dst,wT,wB,wQ,wJn,wPs]),hPs3]
  have hPX4:rd (semXIR I (.blk B6) s3).M wPX=toWord (mXw + k):=by
    rw [b4 _ (by simp +decide [hB6,Prim.dst,wT,wB,wQ,wJn,wPX]),hPX3]
  have hPY4:rd (semXIR I (.blk B6) s3).M wPY=toWord (mYw + k):=by
    rw [b4 _ (by simp +decide [hB6,Prim.dst,wT,wB,wQ,wJn,wPY]),hPY3]
  have hmX4:rd (semXIR I (.blk B6) s3).M (mXw + k)=toWord (Lvm6.Subfield32.encode xv):=by
    rw [b4 _ (by simp [hB6,Prim.dst,wT,wB,wQ,wJn,hmX]; lia),hmX3]
  generalize semXIR I (.blk B6) s3=s4 at b1 b2 b3 hM4 z4 hp4 hPs4 hPX4 hPY4 hmX4
  clear b4
  rw [semXIR_seq]
  obtain ⟨i1,i2,i3⟩:=inner_loop I s4 hM4 (by lia) b2 (by lia) (by lia) b3
    (xv * 32 + XGB.wB6 2)
  have i4:=fun r hr hnw => frame I (.loopK wJ wJn (toWord 32) innerB) s4 wf_innerL hM4 r hr hnw
  have hPs5:=(i4 wPs (by decide) (not_writes_of (by decide))).trans hPs4
  have hPX5:=(i4 wPX (by decide) (not_writes_of (by decide))).trans hPX4
  have hPY5:=(i4 wPY (by decide) (not_writes_of (by decide))).trans hPY4
  generalize semXIR I (.loopK wJ wJn (toWord 32) innerB) s4=s5 at i1 i2 i3 i4 hPs5 hPX5 hPY5
  have hs5:=i1.1
  simp only [hr] at hs5
  have h15:rd s5.M cOne=toWord 1:=one_w i1
  have e5 : ∀ i,regs≤ i →
      rd (semXIR I (.blk [.op .add wPs wPs cOne,.op .add wPX wPX cOne,.op .add wPY wPY cOne]) s5).M i
        = rd s5.M i:=fun i hi =>
    rd_blk_of_not_dst I _ s5 (by simp [Prim.dst,wPs,wPX,wPY,hr] at hi ⊢; lia)
  refine ⟨?_,?_,?_,fun i hi h1 h2 => ?_,?_,fun hx j hj => ?_⟩
  · simp only [sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wPs,wPX,wPY]; omega)) only
      [rd_set_self,rd_set_ne]
    rw [hPs5,h15,add_toWord,Nat.add_assoc]
  · simp only [sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wPs,wPX,wPY]; omega)) only
      [rd_set_self,rd_set_ne]
    rw [hPX5,h15,add_toWord,Nat.add_assoc]
  · simp only [sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,wPs,wPX,wPY]; omega)) only
      [rd_set_self,rd_set_ne]
    rw [hPY5,h15,add_toWord,Nat.add_assoc]
  · rw [e5 i hi,i2 i hi (fun j hj => by have:=h2 j hj; lia),hp4 i hi h1]
  · rw [e5 _ (by lia),i2 _ (by lia) (fun j hj => by lia),hmX4]
  · rw [e5 _ (by lia),show mYw + k + 696 * j=(mYw + k) + 696 * j by ring,
      i3 b1 (by lia) (by lia) j hj,hp4 _ (by lia) (by lia)]
    congr 1; ring
theorem wr_sem (I:Array Word) (s:St) (hM:Inv s.M) (hsz:2 ^ 34≤s.M.size) :
    Inv (semXIR I wr s).M ∧
    (∀ i,regs≤ i → ¬ (mXw≤ i∧i < mXw + 696) → ¬ (mYw≤ i∧i < mYw + 696 * 32) →
      rd (semXIR I wr s).M i=rd s.M i) ∧
    (∀ k < 696,rd (semXIR I wr s).M (mXw + k) =
      toWord (Lvm6.Subfield32.encode (rd s.M (xsB + k)).toNat)) ∧
    ((∀ k < 696,(rd s.M (xsB + k)).toNat < 2 ^ 22) → ∀ k < 696,∀ j < 32,
      rd (semXIR I wr s).M (mYw + k + 696 * j) =
        rd s.M (XGB.wB6 2 + 32 * (rd s.M (xsB + k)).toNat + j)):=by
  have hr:regs=256:=rfl
  have hmX:mXw=2000000000:=rfl
  have hmY:mYw=3000000000:=rfl
  have hxs:xsB=8300000000:=rfl
  have hw:XGB.wB6 2=2617245696:=rfl
  have hs:=hM.1
  simp only [hr] at hs
  rw [wr,semXIR_seq]
  set B4:List Prim:=[.const wPs (toWord xsB),.const wPX (toWord mXw),.const wPY (toWord mYw),
    .const wKn (toWord 696)] with hB4
  have hM0:=inv_sem I (P := .blk B4) wf_wr.1 hM
  have v0:rd (semXIR I (.blk B4) s).M wPs=toWord xsB∧rd (semXIR I (.blk B4) s).M wPX=toWord mXw ∧
      rd (semXIR I (.blk B4) s).M wPY=toWord mYw∧rd (semXIR I (.blk B4) s).M wKn=toWord 696:=by
    simp only [hB4,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,wPs,wPX,wPY,wKn]; omega)) only
      [rd_set_self,rd_set_ne]
  have k0 : ∀ i,regs≤ i→ rd (semXIR I (.blk B4) s).M i=rd s.M i:=fun i hi =>
    rd_blk_of_not_dst I _ s (by simp [hB4,Prim.dst,wPs,wPX,wPY,wKn,hr] at hi ⊢; omega)
  have z0:(semXIR I (.blk B4) s).M.size=s.M.size:=size_sem ..
  generalize semXIR I (.blk B4) s=s0 at hM0 v0 k0 z0
  let xv:ℕ→ℕ:=fun k => (rd s.M (xsB + k)).toNat
  let Hx:Prop := ∀ k < 696,xv k < 2 ^ 22
  let P:ℕ→Mem→Prop:=fun k M => rd M wPs=toWord (xsB + k) ∧
    rd M wPX=toWord (mXw + k)∧rd M wPY=toWord (mYw + k)∧2 ^ 34≤M.size ∧
    (∀ i,regs≤ i → ¬ (mXw≤ i∧i < mXw + k)→(∀ k' < k,∀ j < 32,i≠mYw + k' + 696 * j) →
      rd M i=rd s.M i) ∧
    (∀ k' < k,rd M (mXw + k')=toWord (Lvm6.Subfield32.encode (xv k'))) ∧
    (Hx → ∀ k' < k,∀ j < 32,rd M (mYw + k' + 696 * j)=rd s.M (XGB.wB6 2 + 32 * xv k' + j))
  have hfin:=loopK_inv' I outerB wf_outerB P s0 hM0 (c:=wK0) (n:=wKn) (K:=696) (by decide)
    (by decide) (by decide) v0.2.2.2 (by norm_num)
    (fun j M M' hag hsz' ⟨p1,p2,p3,p4,p5,p6,p7⟩ => by
      have hh : ∀ i,regs≤ i→ rd M' i=rd M i:=fun i hi =>
        hag i (by simp only [wK0,hr] at *; omega) (by simp only [cTmp,hr] at *; omega)
      refine ⟨by rw [hag _ (by decide) (by decide),p1],by rw [hag _ (by decide) (by decide),p2],
        by rw [hag _ (by decide) (by decide),p3],by rw [hsz']; exact p4,
        fun i hi h1 h2 => by rw [hh i hi,p5 i hi h1 h2],
        fun k' hk' => by rw [hh _ (by omega),p6 k' hk'],
        fun hx k' hk' j hj => by rw [hh _ (by omega),p7 hx k' hk' j hj]⟩)
    ⟨by rw [v0.1,Nat.add_zero],by rw [v0.2.1,Nat.add_zero],by rw [v0.2.2.1,Nat.add_zero],
      by omega,fun i hi _ _ => k0 i hi,fun k' hk' => absurd hk' (Nat.not_lt_zero _),
      fun _ k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    (fun k s' hk hM' ⟨p1,p2,p3,p4,p5,p6,p7⟩ => by
      obtain ⟨e1,e2,e3,e4,e5,e6⟩:=outerB_step I s' hM' p4 hk p1 p2 p3
      have hxk:rd s'.M (xsB + k)=rd s.M (xsB + k) :=
        p5 _ (by omega) (by omega) (fun k' _ j _ => by omega)
      refine ⟨e1,e2,e3,by rw [size_sem]; exact p4,fun i hi h1 h2 => ?_,fun k' hk' => ?_,
        fun hx k' hk' j hj => ?_⟩
      · rw [e4 i hi (by omega) (fun j hj => h2 k (by omega) j hj),
          p5 i hi (by omega) (fun k' hk' j hj => h2 k' (by omega) j hj)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · rw [e4 _ (by omega) (by omega) (fun j _ => by omega),p6 k' h]
        · subst h; rw [e5,hxk]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · rw [e4 _ (by omega) (by omega) (fun j' _ => by omega),p7 hx k' h j hj]
        · subst h
          have hx':xv k' < 2 ^ 22:=hx k' hk
          have hxe:xv k'=(rd s.M (xsB + k')).toNat:=rfl
          rw [e6 (by rw [hxk]; exact hx') j hj,hxk]
          exact p5 _ (by omega) (by omega) (fun k'' _ j' _ => by omega))
  obtain ⟨⟨-,-,-,-,f5,f6,f7⟩,hInv⟩:=hfin
  exact ⟨hInv,fun i hi h1 h2 => f5 i hi (by omega) (fun k' hk' j hj => by omega),f6,
    fun hx k hk j hj => f7 hx k hk j hj⟩
theorem wr_writeOK:WriteOK wr:=by
  intro I s hM hsz
  obtain ⟨h1,h2,h3,h4⟩:=wr_sem I s hM hsz
  refine ⟨⟨h1,Lvm6.FD.sem_oF I wr s wr_checked.2.2.1,h2⟩,fun W xs hW hX => ⟨fun k hk => ?_,
    fun k hk u i => ?_⟩⟩
  · rw [rdK,h3 k hk,hX.1 k hk]
    rfl
  · have hxk : ∀ k < 696,(rd s.M (xsB + k)).toNat < 2 ^ 22:=fun k hk => by
      rw [hX.1 k hk]; exact (xs k).isLt
    have hu:=LeanVM.Protocol.Whir.bitsToNat_lt u
    have hi:=i.isLt
    norm_num at hu
    have e:=hW (xs k) u
    rw [show Lvm6.Whir.PQ.Int.layD.mY + 696 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) + k =
      Lvm6.Whir.PQ.Int.layD.mY + k + 696 * (2 * LeanVM.Protocol.Whir.bitsToNat u + i) by ring,
      rdK,h4 hxk k hk _ (by lia),hX.1 k hk]
    rcases (by lia:i=0∨i=1) with rfl | rfl
    · rw [Lvm6.X.coord0_E2,← e]
      simp only [Lvm6.X.rdE2,rdK]
      congr 2
      norm_num
      ring
    · rw [Lvm6.X.coord1_E2,← e]
      simp only [Lvm6.X.rdE2,rdK]
      congr 2
      norm_num
      ring
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep
theorem buildOK_final {scan sf:XIR} (hscan:ScanOK scan) (hsf:SFOK sf) :
    BuildOK bFmt (bldOf scan wr (matOf sf)) :=
  buildOK_bldOf (decodeL2 bFmt) hscan wr_writeOK (matOK_of hsf)
theorem checked_final {scan sf:XIR} (hs:Checked scan cScan zScan) (hf:Checked sf 85000000000000 70000) :
    Checked (bldOf scan wr (matOf sf)) (cScan + (cWr + cMat + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_bldOf hs wr_checked (checked_matOf hf)
end Lvm6.Whir.PQ.BLD
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X LeanVM.Parameters
namespace E2K
inductive KOp where
  | xor (d a b:ℕ)
  | cst (d:ℕ) (w:Word)
  | mov (d a:ℕ)
  | mul (d a b:ℕ)
  | inv (d a:ℕ)
namespace KOp
def code:KOp→List Prim
  | xor d a b => [.op .xor d a b]
  | cst d w => [.const d w]
  | mov d a => [.op .or d a a]
  | mul d a b => mulKC d a b
  | inv d a => invKC d a
def dst:KOp→ℕ
  | xor d _ _ => d
  | cst d _ => d
  | mov d _ => d
  | mul d _ _ => d
  | inv d _ => d
def Lo:KOp→Prop
  | xor d a b => 12≤d∧12≤a∧12≤b
  | cst d _ => 12≤d
  | mov d a => 12≤d∧12≤a
  | mul d a b => 12≤d∧12≤a∧12≤b
  | inv d a => 12≤d∧12≤a
def step {R:Type*} [Add R] [Mul R] [Inv R] (c:Word→R) (f:ℕ→R):KOp→ℕ→R
  | xor d a b => Function.update f d (f a + f b)
  | cst d w => Function.update f d (c w)
  | mov d a => Function.update f d (f a)
  | mul d a b => Function.update f d (f a * f b)
  | inv d a => Function.update f d (f a)⁻¹
def len:KOp→ℕ
  | mul .. => 7
  | inv .. => 517
  | _ => 1
theorem len_code : ∀ o:KOp,o.code.length=o.len
  | xor .. => rfl
  | cst .. => rfl
  | mov .. => rfl
  | mul .. => rfl
  | inv d a => len_invKC d a
theorem code_dst : ∀ (o:KOp),∀ p∈o.code,p.dst=o.dst∨(5≤p.dst∧p.dst < 12)
  | xor ..,p,hp => by simp only [code,List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | cst ..,p,hp => by simp only [code,List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | mov ..,p,hp => by simp only [code,List.mem_singleton] at hp; subst hp; exact Or.inl rfl
  | mul d a b,p,hp => by have:=mulKC_dst d a b p hp; simp only [dst]; lia
  | inv d a,p,hp => invKC_dst d a p hp
end KOp
def kCode:List KOp→List Prim
  | [] => []
  | o :: os => o.code ++ kCode os
def kRun {R:Type*} [Add R] [Mul R] [Inv R] (c:Word→R):List KOp→(ℕ→R)→ℕ→R
  | [],f => f
  | o :: os,f => kRun c os (o.step c f)
def kLen:List KOp→ℕ
  | [] => 0
  | o :: os => o.len + kLen os
def kIR (os:List KOp):XIR := .blk (kCode os)
theorem kCode_append (os qs:List KOp):kCode (os ++ qs)=kCode os ++ kCode qs:=by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append,kCode,ih,List.append_assoc]
theorem kRun_append (os qs:List KOp) (f:ℕ→K):kRun wK (os ++ qs) f=kRun wK qs (kRun wK os f):=by
  induction os generalizing f with
  | nil => rfl
  | cons o os ih => exact ih _
theorem kLen_append (os qs:List KOp):kLen (os ++ qs)=kLen os + kLen qs:=by
  induction os with
  | nil => simp [kLen]
  | cons o os ih => simp only [List.cons_append,kLen,ih]; omega
theorem len_kCode : ∀ os:List KOp,(kCode os).length=kLen os
  | [] => rfl
  | o :: os => by rw [kCode,List.length_append,KOp.len_code,len_kCode os,kLen]
theorem kCode_dst : ∀ (os:List KOp),∀ p∈kCode os,
    (∃ o∈os,p.dst=o.dst)∨(5≤p.dst∧p.dst < 12)
  | [],p,hp => by simp [kCode] at hp
  | o :: os,p,hp => by
    rcases List.mem_append.1 hp with h | h
    · rcases KOp.code_dst o p h with h' | h'
      · exact Or.inl ⟨o,List.mem_cons_self,h'⟩
      · exact Or.inr h'
    · rcases kCode_dst os p h with ⟨o',ho',h'⟩ | h'
      · exact Or.inl ⟨o',List.mem_cons_of_mem _ ho',h'⟩
      · exact Or.inr h'
theorem mulKC_run' {M:Mem} (hM:Inv M) {d a b:ℕ} (hd:9≤d) (hd':d < M.size)
    (ha:9≤a) (hb:9≤b) :
    rd (runPrims (mulKC d a b) M) d=mulKW (rd M a) (rd M b):=by
  obtain ⟨hs,h0,h2,h3⟩:=inv_consts hM
  simp only [mulKC,redC,List.cons_append,List.nil_append,runPrims_cons,runPrims_nil,
    Prim.run,cRed,mulKW,redW]
  simp (disch:=first | decide | ((try simp only [size_set]); omega)) only [rd_set_self,rd_set_ne,h2,
    eval_clmul,eval_clmulh,eval_xor]
theorem mulKC_spec' {M:Mem} (hM:Inv M) {d a b:ℕ} (hd:9≤d) (hd':d < M.size)
    (ha:9≤a) (hb:9≤b):rdK (runPrims (mulKC d a b) M) d=rdK M a * rdK M b:=by
  rw [rdK,mulKC_run' hM hd hd' ha hb,mulKW_spec]; rfl
theorem invKC_spec' {M:Mem} (hM:Inv M) {d a:ℕ} (hd:12≤d) (hd':d < M.size) :
    rdK (runPrims (invKC d a) M) d=(rdK M a)⁻¹:=by
  have hs:11 < M.size:=by have:=hM.1; simp only [regs] at this; lia
  set x:=rdK M a
  have h0:ChainSt (runPrims [.op .or 9 a a,.op .or 10 9 9] M) x x (rdK M 11):=by
    refine ⟨inv_runPrims (by simp [Prim.dst]) hM,?_,?_,?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]); omega)) only [runPrims_cons,
        runPrims_nil,Prim.run,rdK,x,rd_set_self,rd_set_ne,eval_or,BitVec.or_self]
  have h1:=(stepC_chain h0 1).1
  have h2:=(stepC_chain h1 1).1
  have h3:=(stepC_chain (copy_chain h2) 3).2
  have h4:=(stepC_chain h3 1).1
  have h5:=(stepC_chain (copy_chain h4) 7).2
  have h6:=(stepC_chain h5 1).1
  have h7:=(stepC_chain (copy_chain h6) 15).2
  have h8:=(stepC_chain h7 1).1
  have h9:=(stepC_chain (copy_chain h8) 31).2
  have h10:=(stepC_chain h9 1).1
  delta invKC
  simp only [runPrims_append]
  rw [mulKC_spec' h10.1 (by lia) (by simp only [size_runPrims]; exact hd') (by lia) (by lia),
    inv_eq_chainK,h10.2.2.1]
  rfl
theorem op_sim (o:KOp) {M:Mem} (hM:Inv M) (hL:o.Lo) (hd:o.dst < M.size) {f:ℕ→K}
    (hf : ∀ r,12≤r→ rdK M r=f r) :
    Inv (runPrims o.code M) ∧ ∀ r,12≤r→ rdK (runPrims o.code M) r=o.step wK f r:=by
  have hI:Inv (runPrims o.code M):=inv_runPrims (fun p hp => by
    have:=KOp.code_dst o p hp
    cases o <;> simp only [KOp.Lo,KOp.dst] at hL this <;> lia) hM
  refine ⟨hI,fun r hr => ?_⟩
  cases o with
  | xor d a b =>
    obtain ⟨h1,h2,h3⟩:=hL
    simp only [KOp.code,KOp.step,KOp.dst,runPrims_cons,runPrims_nil,Prim.run,rdK,
      Function.update_apply] at hd ⊢
    by_cases e:r=d
    · subst e; rw [rd_set_self hd,if_pos rfl,eval_xor,wK_xor]; exact congrArg₂ _ (hf a h2) (hf b h3)
    · rw [rd_set_ne (Ne.symm e),if_neg e]; exact hf r hr
  | cst d w =>
    simp only [KOp.code,KOp.step,KOp.dst,runPrims_cons,runPrims_nil,Prim.run,rdK,
      Function.update_apply] at hd ⊢
    by_cases e:r=d
    · subst e; rw [rd_set_self hd,if_pos rfl]
    · rw [rd_set_ne (Ne.symm e),if_neg e]; exact hf r hr
  | mov d a =>
    obtain ⟨h1,h2⟩:=hL
    simp only [KOp.code,KOp.step,KOp.dst,runPrims_cons,runPrims_nil,Prim.run,rdK,
      Function.update_apply] at hd ⊢
    by_cases e:r=d
    · subst e; rw [rd_set_self hd,if_pos rfl,eval_or,BitVec.or_self]; exact hf a h2
    · rw [rd_set_ne (Ne.symm e),if_neg e]; exact hf r hr
  | mul d a b =>
    obtain ⟨h1,h2,h3⟩:=hL
    simp only [KOp.code,KOp.step,KOp.dst,Function.update_apply] at hd ⊢
    by_cases e:r=d
    · subst e; rw [if_pos rfl,mulKC_spec' hM (by lia) hd (by lia) (by lia),hf a h2,hf b h3]
    · rw [if_neg e,rdK,mulKC_frame d a b (by lia) e]; exact hf r hr
  | inv d a =>
    obtain ⟨h1,h2⟩:=hL
    simp only [KOp.code,KOp.step,KOp.dst,Function.update_apply] at hd ⊢
    by_cases e:r=d
    · subst e; rw [if_pos rfl,invKC_spec' hM h1 hd,hf a h2]
    · rw [if_neg e,rdK,invKC_frame d a (by lia) e]; exact hf r hr
theorem kSim : ∀ (os:List KOp) {M:Mem} (f:ℕ→K),Inv M→(∀ o∈os,o.Lo∧o.dst < M.size) →
    (∀ r,12≤r→ rdK M r=f r) →
    Inv (runPrims (kCode os) M) ∧ ∀ r,12≤r→ rdK (runPrims (kCode os) M) r=kRun wK os f r
  | [],_,_,hM,_,hf => ⟨hM,hf⟩
  | o :: os,M,f,hM,hok,hf => by
    obtain ⟨h1,h2⟩:=op_sim o hM (hok o List.mem_cons_self).1 (hok o List.mem_cons_self).2 hf
    rw [kCode,runPrims_append]
    exact kSim os (o.step wK f) h1 (fun o' ho' => by
      rw [size_runPrims]; exact hok o' (List.mem_cons_of_mem _ ho')) h2
theorem kFrame (os:List KOp) (M:Mem) {i:ℕ} (hi:i < 5∨12≤ i) (h : ∀ o∈os,o.dst≠i) :
    rd (runPrims (kCode os) M) i=rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by
    rcases kCode_dst os p hp with ⟨o,ho,e⟩ | e
    · rw [e]; exact h o ho
    · omega) M
theorem wf_kIR (os:List KOp) (h : ∀ o∈os,o.Lo):WF (kIR os):=fun p hp => by
  rcases kCode_dst os p hp with ⟨o,ho,e⟩ | e
  · have:=h o ho; rw [e]; cases o <;> simp only [KOp.Lo,KOp.dst] at this ⊢ <;> omega
  · omega
theorem sem_kIR (I:Array Word) (os:List KOp) (s:St) :
    semXIR I (kIR os) s=⟨runPrims (kCode os) s.M,s.o⟩:=rfl
theorem steps_kIR (I:Array Word) (os:List KOp) (s:St) :
    steps I (kIR os) s=blkSteps (kLen os):=by rw [kIR,steps,len_kCode]
theorem cost_kIR (os:List KOp) (t:ℕ):cost (kIR os) t=blkSteps (kLen os):=by
  rw [kIR,cost,len_kCode]
theorem size_kIR (os:List KOp):sizeIR (kIR os)=blkSteps (kLen os):=by
  rw [kIR,sizeIR,len_kCode]
theorem runs_kIR (I:Array Word) (os:List KOp) (h : ∀ o∈os,o.Lo) (s:St) (hM:Inv s.M) :
    XStmt.Runs I (compile (kIR os)) s.M s.o (steps I (kIR os) s) (semXIR I (kIR os) s).M
      (semXIR I (kIR os) s).o :=
  compile_correct (kIR os) s (wf_kIR os h) hM
private theorem K_two:(2:K)=0:=CharP.cast_eq_zero K 2
theorem wK_two:wK 2=g:=rfl
def nrm (a₀ a₁:K):K:=a₀ * (g * a₁ + a₀) + a₁ * a₁
theorem mul_conj (a₀ a₁:K) :
    (⟨a₀,a₁⟩:E2) * ⟨g * a₁ + a₀,a₁⟩=⟨nrm a₀ a₁,0⟩:=by
  apply QuadraticAlgebra.ext
  · rw [Lvm.Quad.re_mul,nrm]
  · rw [Lvm.Quad.im_mul]; dsimp only
    linear_combination (a₀ * a₁ + g * a₁ * a₁) * K_two
theorem inv_formula (a₀ a₁:K) :
    (⟨a₀,a₁⟩:E2)⁻¹=⟨(g * a₁ + a₀) * (nrm a₀ a₁)⁻¹,a₁ * (nrm a₀ a₁)⁻¹⟩:=by
  by_cases hz:(⟨a₀,a₁⟩:E2)=0
  · have h0:a₀=0:=congrArg QuadraticAlgebra.re hz
    have h1:a₁=0:=congrArg QuadraticAlgebra.im hz
    rw [hz,inv_zero]; subst h0; subst h1
    apply QuadraticAlgebra.ext <;> simp
  · have hN:nrm a₀ a₁≠0:=by
      intro hN
      have h:=mul_conj a₀ a₁
      rw [hN] at h
      have hc:(⟨g * a₁ + a₀,a₁⟩:E2)=0 :=
        (mul_eq_zero.1 (h.trans (QuadraticAlgebra.ext rfl rfl))).resolve_left hz
      have h1:a₁=0:=congrArg QuadraticAlgebra.im hc
      have h0:g * a₁ + a₀=0:=congrArg QuadraticAlgebra.re hc
      rw [h1,mul_zero,zero_add] at h0
      exact hz (by rw [h0,h1]; rfl)
    apply inv_eq_of_mul_eq_one_right
    have h:=mul_conj a₀ a₁
    apply QuadraticAlgebra.ext
    · rw [Lvm.Quad.re_mul]; dsimp only
      have:=congrArg QuadraticAlgebra.re h
      rw [Lvm.Quad.re_mul] at this; dsimp only at this
      rw [show a₀ * ((g * a₁ + a₀) * (nrm a₀ a₁)⁻¹) + a₁ * (a₁ * (nrm a₀ a₁)⁻¹) =
        (a₀ * (g * a₁ + a₀) + a₁ * a₁) * (nrm a₀ a₁)⁻¹ by ring,this,mul_inv_cancel₀ hN]; rfl
    · rw [Lvm.Quad.im_mul]; dsimp only
      have:=congrArg QuadraticAlgebra.im h
      rw [Lvm.Quad.im_mul] at this; dsimp only at this
      rw [show a₀ * (a₁ * (nrm a₀ a₁)⁻¹) + a₁ * ((g * a₁ + a₀) * (nrm a₀ a₁)⁻¹) +
          g * a₁ * (a₁ * (nrm a₀ a₁)⁻¹) =
        (a₀ * a₁ + a₁ * (g * a₁ + a₀) + g * a₁ * a₁) * (nrm a₀ a₁)⁻¹ by ring,this,zero_mul]; rfl
theorem sq_formula (a₀ a₁:K) :
    (⟨a₀,a₁⟩:E2) ^ 2=⟨a₀ * a₀ + a₁ * a₁,g * (a₁ * a₁)⟩:=by
  rw [sq]
  apply QuadraticAlgebra.ext
  · rw [Lvm.Quad.re_mul]
  · rw [Lvm.Quad.im_mul]; dsimp only
    linear_combination (a₀ * a₁) * K_two
theorem mulK_formula (a₀ a₁ k:K) :
    (⟨a₀,a₁⟩:E2) * algebraMap K E2 k=⟨a₀ * k,a₁ * k⟩:=by
  apply QuadraticAlgebra.ext
  · rw [← Lvm.Quad.C_eq_algebraMap,Lvm.Quad.re_mul_C]
  · rw [← Lvm.Quad.C_eq_algebraMap,Lvm.Quad.im_mul_C]
def addOps (d a b:ℕ):List KOp:=[.xor d a b,.xor (d + 1) (a + 1) (b + 1)]
def mulKOps (d a k:ℕ):List KOp:=[.mul d a k,.mul (d + 1) (a + 1) k]
def mulOps (d a b:ℕ):List KOp :=
  [.mul 12 a b,.mul 13 (a + 1) (b + 1),.xor 14 a (a + 1),.xor 15 b (b + 1),
    .mul 14 14 15,.cst 15 2,.mul 15 15 13,.xor d 12 13,
    .xor 14 14 12,.xor 14 14 13,.xor (d + 1) 14 15]
def sqOps (d a:ℕ):List KOp :=
  [.mul 12 a a,.mul 13 (a + 1) (a + 1),.cst 14 2,.xor d 12 13,.mul (d + 1) 14 13]
def invOps (d a:ℕ):List KOp :=
  [.cst 12 2,.mul 13 12 (a + 1),.xor 13 13 a,.mul 14 a 13,
    .mul 15 (a + 1) (a + 1),.xor 14 14 15,.inv 15 14,
    .mul (d + 1) (a + 1) 15,.mul d 13 15]
end E2K
open E2K
def addE2C (d a b:ℕ):List Prim:=kCode (addOps d a b)
def mulE2KC (d a k:ℕ):List Prim:=kCode (mulKOps d a k)
def mulE2C (d a b:ℕ):List Prim:=kCode (mulOps d a b)
def sqE2C (d a:ℕ):List Prim:=kCode (sqOps d a)
def invE2C (d a:ℕ):List Prim:=kCode (invOps d a)
namespace E2K
section Pure
variable {R:Type*} [Add R] [Mul R] [Inv R] (c:Word→R) (f:ℕ→R)
theorem addOps_run {d a b:ℕ} (ha:d≠a + 1) (hb:d≠b + 1) :
    kRun c (addOps d a b) f d=f a + f b ∧
      kRun c (addOps d a b) f (d + 1)=f (a + 1) + f (b + 1):=by
  constructor <;> simp (disch:=omega) only [addOps,kRun,KOp.step,Function.update_self,
    Function.update_of_ne]
theorem mulKOps_run {d a k:ℕ} (ha:d≠a + 1) (hk:d≠k) :
    kRun c (mulKOps d a k) f d=f a * f k ∧
      kRun c (mulKOps d a k) f (d + 1)=f (a + 1) * f k:=by
  constructor <;> simp (disch:=omega) only [mulKOps,kRun,KOp.step,Function.update_self,
    Function.update_of_ne]
theorem mulOps_run {d a b:ℕ} (ha:16≤a) (hb:16≤b) (hd:16≤d) :
    kRun c (mulOps d a b) f d=f a * f b + f (a + 1) * f (b + 1) ∧
      kRun c (mulOps d a b) f (d + 1) =
        (f a + f (a + 1)) * (f b + f (b + 1)) + f a * f b + f (a + 1) * f (b + 1) +
          c 2 * (f (a + 1) * f (b + 1)):=by
  constructor <;> simp (disch:=omega) only [mulOps,kRun,KOp.step,Function.update_self,
    Function.update_of_ne]
theorem sqOps_run {d a:ℕ} (ha:16≤a) (hd:16≤d) :
    kRun c (sqOps d a) f d=f a * f a + f (a + 1) * f (a + 1) ∧
      kRun c (sqOps d a) f (d + 1)=c 2 * (f (a + 1) * f (a + 1)):=by
  constructor <;> simp (disch:=omega) only [sqOps,kRun,KOp.step,Function.update_self,
    Function.update_of_ne]
theorem invOps_run {d a:ℕ} (ha:16≤a) (hd:16≤d) :
    kRun c (invOps d a) f d=(c 2 * f (a + 1) + f a) *
        (f a * (c 2 * f (a + 1) + f a) + f (a + 1) * f (a + 1))⁻¹ ∧
      kRun c (invOps d a) f (d + 1)=f (a + 1) *
        (f a * (c 2 * f (a + 1) + f a) + f (a + 1) * f (a + 1))⁻¹:=by
  constructor <;> simp (disch:=omega) only [invOps,kRun,KOp.step,Function.update_self,
    Function.update_of_ne]
end Pure
abbrev Opnd (r:ℕ):Prop:=24≤r∧r + 1 < regs
theorem kSim' (os:List KOp) {M:Mem} (hM:Inv M) (hok : ∀ o∈os,o.Lo∧o.dst < M.size) :
    Inv (runPrims (kCode os) M) ∧
      ∀ r,12≤r→ rdK (runPrims (kCode os) M) r=kRun wK os (rdK M) r :=
  kSim os (rdK M) hM hok fun _ _ => rfl
theorem size_ge {M:Mem} (hM:Inv M):regs≤M.size:=hM.1
theorem rdE2_sim {M:Mem} (os:List KOp) (hM:Inv M) (hok : ∀ o∈os,o.Lo∧o.dst < M.size)
    {d:ℕ} (hd:12≤d) :
    Lvm6.X.rdE2 (runPrims (kCode os) M) d=⟨kRun wK os (rdK M) d,kRun wK os (rdK M) (d + 1)⟩:=by
  have h:=(kSim' os hM hok).2
  show (⟨_,_⟩:E2)=_
  rw [h d hd,h (d + 1) (by lia)]
end E2K
open E2K
variable {M:Mem}
section Specs
theorem addE2C_spec (hM:Inv M) {d a b:ℕ} (hd:Opnd d) (ha:Opnd a) (hb:Opnd b)
    (had:d≠a + 1) (hbd:d≠b + 1) :
    Lvm6.X.rdE2 (runPrims (addE2C d a b) M) d=Lvm6.X.rdE2 M a + Lvm6.X.rdE2 M b:=by
  have hs:=size_ge hM
  rw [addE2C,rdE2_sim _ hM (by
    simp only [addOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      KOp.Lo,KOp.dst]; lia) (by lia)]
  obtain ⟨h0,h1⟩:=addOps_run wK (rdK M) had hbd
  rw [h0,h1]; rfl
theorem mulE2KC_spec (hM:Inv M) {d a k:ℕ} (hd:Opnd d) (ha:Opnd a) (hk:24≤k)
    (had:d≠a + 1) (hkd:d≠k) :
    Lvm6.X.rdE2 (runPrims (mulE2KC d a k) M) d=Lvm6.X.rdE2 M a * algebraMap K E2 (rdK M k):=by
  have hs:=size_ge hM
  rw [mulE2KC,rdE2_sim _ hM (by
    simp only [mulKOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      KOp.Lo,KOp.dst]; omega) (by omega)]
  obtain ⟨h0,h1⟩:=mulKOps_run wK (rdK M) had hkd
  rw [h0,h1,Lvm6.X.rdE2,mulK_formula]
theorem mulE2C_spec (hM:Inv M) {d a b:ℕ} (hd:Opnd d) (ha:Opnd a) (hb:Opnd b) :
    Lvm6.X.rdE2 (runPrims (mulE2C d a b) M) d=Lvm6.X.rdE2 M a * Lvm6.X.rdE2 M b:=by
  have hs:=size_ge hM
  rw [mulE2C,rdE2_sim _ hM (by
    simp only [mulOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      KOp.Lo,KOp.dst]; omega) (by lia)]
  obtain ⟨h0,h1⟩:=mulOps_run wK (rdK M) (by lia) (by lia) (by lia) (d:=d) (a:=a) (b:=b)
  rw [h0,h1,Lvm6.X.rdE2,Lvm6.X.rdE2,Lvm.Quad.karatsuba,wK_two]
theorem sqE2C_spec (hM:Inv M) {d a:ℕ} (hd:Opnd d) (ha:Opnd a) :
    Lvm6.X.rdE2 (runPrims (sqE2C d a) M) d=Lvm6.X.rdE2 M a ^ 2:=by
  have hs:=size_ge hM
  rw [sqE2C,rdE2_sim _ hM (by
    simp only [sqOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      KOp.Lo,KOp.dst]; omega) (by omega)]
  obtain ⟨h0,h1⟩:=sqOps_run wK (rdK M) (by omega) (by omega) (d:=d) (a:=a)
  rw [h0,h1,Lvm6.X.rdE2,sq_formula,wK_two]
theorem invE2C_spec (hM:Inv M) {d a:ℕ} (hd:Opnd d) (ha:Opnd a) :
    Lvm6.X.rdE2 (runPrims (invE2C d a) M) d=(Lvm6.X.rdE2 M a)⁻¹:=by
  have hs:=size_ge hM
  rw [invE2C,rdE2_sim _ hM (by
    simp only [invOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      KOp.Lo,KOp.dst]; omega) (by lia)]
  obtain ⟨h0,h1⟩:=invOps_run wK (rdK M) (by lia) (by lia) (d:=d) (a:=a)
  rw [h0,h1,Lvm6.X.rdE2,inv_formula,wK_two,nrm]
theorem invE2C_spec_ring (hM:Inv M) {d a:ℕ} (hd:Opnd d) (ha:Opnd a) :
    Lvm6.X.rdE2 (runPrims (invE2C d a) M) d=Ring.inverse (Lvm6.X.rdE2 M a):=by
  rw [Ring.inverse_eq_inv',invE2C_spec hM hd ha]
end Specs
section Frame
abbrev DstOk (d:ℕ) (ps:List Prim):Prop :=
  ∀ p∈ps,(5≤p.dst∧p.dst < 24)∨p.dst=d∨p.dst=d + 1
theorem dstOk_kCode {d:ℕ} (os:List KOp)
    (h : ∀ o∈os,(12≤o.dst∧o.dst < 24)∨o.dst=d∨o.dst=d + 1):DstOk d (kCode os) :=
  fun p hp => by
    rcases kCode_dst os p hp with ⟨o,ho,e⟩ | e
    · rw [e]; have:=h o ho; lia
    · lia
theorem addE2C_dst (d a b:ℕ):DstOk d (addE2C d a b):=dstOk_kCode (d:=d) _ (by
  simp only [addOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    KOp.dst]; simp)
theorem mulE2KC_dst (d a k:ℕ):DstOk d (mulE2KC d a k):=dstOk_kCode (d:=d) _ (by
  simp only [mulKOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    KOp.dst]; simp)
theorem mulE2C_dst (d a b:ℕ):DstOk d (mulE2C d a b):=dstOk_kCode (d:=d) _ (by
  simp only [mulOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    KOp.dst]; simp)
theorem sqE2C_dst (d a:ℕ):DstOk d (sqE2C d a):=dstOk_kCode (d:=d) _ (by
  simp only [sqOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    KOp.dst]; simp)
theorem invE2C_dst (d a:ℕ):DstOk d (invE2C d a):=dstOk_kCode (d:=d) _ (by
  simp only [invOps,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    KOp.dst]; simp)
theorem dst_ge4 {d:ℕ} {ps:List Prim} (h:DstOk d ps) (hd:4≤d) : ∀ p∈ps,4≤p.dst :=
  fun p hp => by have:=h p hp; lia
theorem frame_of_dstOk {d:ℕ} {ps:List Prim} (h:DstOk d ps) (M:Mem) {i:ℕ}
    (hi:i < 5∨24≤ i) (h0:i≠d) (h1:i≠d + 1):rd (runPrims ps M) i=rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by have:=h p hp; lia) M
theorem inv_of_dstOk {d:ℕ} {ps:List Prim} (h:DstOk d ps) (hd:4≤d) (hM:Inv M) :
    Inv (runPrims ps M) :=
  inv_runPrims (dst_ge4 h hd) hM
theorem addE2C_frame (d a b:ℕ) (M:Mem) {i:ℕ} (hi:i < 5∨24≤ i) (h0:i≠d)
    (h1:i≠d + 1):rd (runPrims (addE2C d a b) M) i=rd M i :=
  frame_of_dstOk (addE2C_dst d a b) M hi h0 h1
theorem mulE2KC_frame (d a k:ℕ) (M:Mem) {i:ℕ} (hi:i < 5∨24≤ i) (h0:i≠d)
    (h1:i≠d + 1):rd (runPrims (mulE2KC d a k) M) i=rd M i :=
  frame_of_dstOk (mulE2KC_dst d a k) M hi h0 h1
theorem mulE2C_frame (d a b:ℕ) (M:Mem) {i:ℕ} (hi:i < 5∨24≤ i) (h0:i≠d)
    (h1:i≠d + 1):rd (runPrims (mulE2C d a b) M) i=rd M i :=
  frame_of_dstOk (mulE2C_dst d a b) M hi h0 h1
theorem sqE2C_frame (d a:ℕ) (M:Mem) {i:ℕ} (hi:i < 5∨24≤ i) (h0:i≠d)
    (h1:i≠d + 1):rd (runPrims (sqE2C d a) M) i=rd M i :=
  frame_of_dstOk (sqE2C_dst d a) M hi h0 h1
theorem invE2C_frame (d a:ℕ) (M:Mem) {i:ℕ} (hi:i < 5∨24≤ i) (h0:i≠d)
    (h1:i≠d + 1):rd (runPrims (invE2C d a) M) i=rd M i :=
  frame_of_dstOk (invE2C_dst d a) M hi h0 h1
theorem addE2C_inv (d a b:ℕ) (hd:4≤d) (hM:Inv M):Inv (runPrims (addE2C d a b) M) :=
  inv_of_dstOk (addE2C_dst d a b) hd hM
theorem mulE2KC_inv (d a k:ℕ) (hd:4≤d) (hM:Inv M):Inv (runPrims (mulE2KC d a k) M) :=
  inv_of_dstOk (mulE2KC_dst d a k) hd hM
theorem mulE2C_inv (d a b:ℕ) (hd:4≤d) (hM:Inv M):Inv (runPrims (mulE2C d a b) M) :=
  inv_of_dstOk (mulE2C_dst d a b) hd hM
theorem sqE2C_inv (d a:ℕ) (hd:4≤d) (hM:Inv M):Inv (runPrims (sqE2C d a) M) :=
  inv_of_dstOk (sqE2C_dst d a) hd hM
theorem invE2C_inv (d a:ℕ) (hd:4≤d) (hM:Inv M):Inv (runPrims (invE2C d a) M) :=
  inv_of_dstOk (invE2C_dst d a) hd hM
end Frame
theorem len_addE2C_eq (d a b:ℕ):(addE2C d a b).length=(addE2C 0 0 0).length:=by
  rw [addE2C,addE2C,len_kCode,len_kCode]; rfl
theorem len_mulE2KC_eq (d a k:ℕ):(mulE2KC d a k).length=(mulE2KC 0 0 0).length:=by
  rw [mulE2KC,mulE2KC,len_kCode,len_kCode]; rfl
theorem len_mulE2C_eq (d a b:ℕ):(mulE2C d a b).length=(mulE2C 0 0 0).length:=by
  rw [mulE2C,mulE2C,len_kCode,len_kCode]; rfl
theorem len_sqE2C_eq (d a:ℕ):(sqE2C d a).length=(sqE2C 0 0).length:=by
  rw [sqE2C,sqE2C,len_kCode,len_kCode]; rfl
theorem len_invE2C_eq (d a:ℕ):(invE2C d a).length=(invE2C 0 0).length:=by
  rw [invE2C,invE2C,len_kCode,len_kCode]; rfl
theorem lens_checked :
    (addE2C 0 0 0).length=2∧(mulE2KC 0 0 0).length=14∧(mulE2C 0 0 0).length=35 ∧
      (sqE2C 0 0).length=23∧(invE2C 0 0).length=555 ∧
      cost (.blk (mulE2C 0 0 0)) 0=69∧sizeIR (.blk (mulE2C 0 0 0))=69 ∧
      cost (.blk (invE2C 0 0)) 0=1109∧sizeIR (.blk (invE2C 0 0))=1109:=by
  simp only [cost,sizeIR,addE2C,mulE2KC,mulE2C,sqE2C,invE2C,len_kCode]
  decide +kernel
@[simp] theorem len_addE2C (d a b:ℕ):(addE2C d a b).length=2:=by
  rw [len_addE2C_eq]; exact lens_checked.1
@[simp] theorem len_mulE2KC (d a k:ℕ):(mulE2KC d a k).length=14:=by
  rw [len_mulE2KC_eq]; exact lens_checked.2.1
@[simp] theorem len_mulE2C (d a b:ℕ):(mulE2C d a b).length=35:=by
  rw [len_mulE2C_eq]; exact lens_checked.2.2.1
@[simp] theorem len_sqE2C (d a:ℕ):(sqE2C d a).length=23:=by
  rw [len_sqE2C_eq]; exact lens_checked.2.2.2.1
@[simp] theorem len_invE2C (d a:ℕ):(invE2C d a).length=555:=by
  rw [len_invE2C_eq]; exact lens_checked.2.2.2.2.1
theorem blk_runs (I:Array Word) (ps:List Prim) (s:St) :
    XStmt.Runs I (compile (.blk ps)) s.M s.o (blkSteps ps.length) (runPrims ps s.M) s.o :=
  runs_stmts ps s.M s.o
end Lvm6.Whir.PQ.BLD
end
