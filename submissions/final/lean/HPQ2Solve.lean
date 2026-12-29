import HPQ2Core
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Lvm6.Whir.PQ
open Polynomial Finset
open Lvm6.Whir RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
noncomputable abbrev liftK (p:BF64[X]):E2[X]:=p.map (algebraMap BF64 E2)
noncomputable def pipeQ (Θ:ℕ) (X:ℕ→BF64) (Dk:BF64[X]) (y:ℕ→BF64):BF64[X] :=
  Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * y k) /ₘ Dk
noncomputable def pipeI (Θ:ℕ) (X:ℕ→BF64) (Dk:BF64[X]) (y:ℕ→BF64):BF64[X] :=
  Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * y k)
noncomputable def pipeP (Θ:ℕ) (X:ℕ→BF64) (Dk:BF64[X]) (y:Fin 2→ℕ→BF64):E2[X] :=
  ∑ i:Fin 2,liftK (pipeI Θ X Dk (y i)) * C (basisE2 i)
theorem eval_liftK (p:BF64[X]) (x:BF64):(liftK p).eval (algebraMap BF64 E2 x)=algebraMap BF64 E2 (p.eval x):=by
  simp [liftK,eval_map]
theorem degree_liftK (p:BF64[X]):(liftK p).degree=p.degree :=
  degree_map _ _
theorem eval_pipeP {Θ:ℕ} {X:ℕ→BF64} (hX:Set.InjOn X ↑(range Θ)) (Dk:BF64[X]) {k:ℕ} (hk:k < Θ)
    (z:E2) (y:Fin 2→ℕ→BF64) (hy : ∀ i,y i k=basisE2.coord i z) :
    (pipeP Θ X Dk y).eval (algebraMap BF64 E2 (X k))=algebraMap BF64 E2 (Dk.eval (X k)) * z:=by
  simp only [pipeP,Polynomial.eval_finsetSum,eval_mul,eval_C,eval_liftK,pipeI]
  have hk':k∈range Θ:=mem_range.2 hk
  simp only [Lagrange.eval_interpolate_at_node _ hX hk',hy,map_mul]
  conv_rhs => rw [← basisE2.sum_repr z]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def,← Module.Basis.coord_apply]
  ring
theorem degree_pipeP_lt {Θ:ℕ} {X:ℕ→BF64} (hX:Set.InjOn X ↑(range Θ)) (Dk:BF64[X])
    (y:Fin 2→ℕ→BF64):(pipeP Θ X Dk y).degree < Θ:=by
  have h : ∀ i:Fin 2,(liftK (pipeI Θ X Dk (y i)) * C (basisE2 i)).degree < Θ:=fun i ↦ by
    calc _≤(liftK (pipeI Θ X Dk (y i))).degree + (C (basisE2 i)).degree:=degree_mul_le _ _
      _≤(liftK (pipeI Θ X Dk (y i))).degree + 0:=by gcongr; exact degree_C_le
      _ < Θ:=by
        rw [add_zero,degree_liftK]
        have:=Lagrange.degree_interpolate_lt (fun k ↦ Dk.eval (X k) * y i k) hX
        rwa [card_range] at this
  simp only [pipeP,Fin.sum_univ_two]
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (h 0) (h 1))
theorem pipeP_divByMonic {Θ:ℕ} (X:ℕ→BF64) {Dk:BF64[X]} (hD:Dk.Monic) (y:Fin 2→ℕ→BF64) :
    pipeP Θ X Dk y /ₘ liftK Dk = ∑ i:Fin 2,liftK (pipeQ Θ X Dk (y i)) * C (basisE2 i):=by
  have hDl:(liftK Dk).Monic:=hD.map _
  refine (div_modByMonic_unique _ (∑ i:Fin 2,liftK (pipeI Θ X Dk (y i) %ₘ Dk) * C (basisE2 i)) hDl
    ⟨?_,?_⟩).1
  · simp only [pipeP,pipeQ,Fin.sum_univ_two]
    have e : ∀ i:Fin 2,liftK (pipeI Θ X Dk (y i)) =
        liftK (pipeI Θ X Dk (y i) %ₘ Dk) + liftK Dk * liftK (pipeI Θ X Dk (y i) /ₘ Dk):=fun i ↦ by
      conv_lhs => rw [← modByMonic_add_div (pipeI Θ X Dk (y i)) Dk]
      simp [liftK,Polynomial.map_add,Polynomial.map_mul]
    rw [e 0,e 1]; simp only [pipeI]; ring
  · simp only [Fin.sum_univ_two]
    have h : ∀ i:Fin 2,(liftK (pipeI Θ X Dk (y i) %ₘ Dk) * C (basisE2 i)).degree < (liftK Dk).degree :=
      fun i ↦ by
        calc _≤(liftK (pipeI Θ X Dk (y i) %ₘ Dk)).degree + (C (basisE2 i)).degree:=degree_mul_le _ _
          _≤(liftK (pipeI Θ X Dk (y i) %ₘ Dk)).degree + 0:=by gcongr; exact degree_C_le
          _ < (liftK Dk).degree:=by
            rw [add_zero,degree_liftK,degree_liftK]
            exact degree_modByMonic_lt _ hD
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (h 0) (h 1))
noncomputable abbrev liftA (A:ℕ→ℕ→BF64):ℕ→ℕ→E2:=fun i j ↦ algebraMap BF64 E2 (A i j)
noncomputable def gaussD (N nr:ℕ) (A:ℕ→ℕ→BF64):BF64[X] :=
  Gauss.polyOf N (Gauss.kerVec N (Gauss.gauss N A nr) ((Gauss.firstFree N (Gauss.gauss N A nr)).getD 0))
theorem gaussD_spec (N nr:ℕ) (A:ℕ→ℕ→BF64)
    (h : ∃ c:ℕ→BF64,(∃ j < N,c j≠0) ∧ ∀ i < nr,Gauss.dot N (A i) c=0) :
    (gaussD N nr A).Monic∧(gaussD N nr A).natDegree < N ∧
      ∀ i < nr,∑ j∈range N,A i j * (gaussD N nr A).coeff j=0:=by
  obtain ⟨j₀,hff,hj₀,-,hker⟩:=Gauss.gauss_ker N nr A h
  have e:gaussD N nr A=Gauss.polyOf N (Gauss.kerVec N (Gauss.gauss N A nr) j₀):=by
    rw [gaussD,hff,Option.getD_some]
  obtain ⟨hm,hd⟩:=Gauss.kerPoly_monic (Gauss.ech_gauss N A nr) hj₀
  rw [e]
  refine ⟨hm,by rw [hd]; exact hj₀,fun i hi ↦ ?_⟩
  rw [← hker i hi,Gauss.dot]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Gauss.coeff_polyOf,if_pos (mem_range.1 hj)]
theorem coord_lift_mul (i:Fin 2) (a:BF64) (z:E2) :
    basisE2.coord i (algebraMap BF64 E2 a * z)=a * basisE2.coord i z:=by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
theorem coord_comb (a:Fin 2→BF64) (i:Fin 2) :
    basisE2.coord i (∑ j:Fin 2,algebraMap BF64 E2 (a j) * basisE2 j)=a i:=by
  have:(∑ j:Fin 2,algebraMap BF64 E2 (a j) * basisE2 j) = ∑ j:Fin 2,a j • basisE2 j:=by
    simp only [Algebra.smul_def]
  rw [this,Module.Basis.coord_apply,Module.Basis.repr_sum_self]
theorem kSol_of_sys {n m:ℕ} {dom:Fin n ↪ E2} {g:Wd E2 n m} {S:Finset (Fin n)} {nr dD:ℕ}
    {A:ℕ→ℕ→BF64} {χ:E2[X] × Tup E2 m} (hχ:χ∈SysSet dom g S nr dD (liftA A)) (h0:χ≠0) :
    ∃ c:ℕ→BF64,(∃ j < dD + 1,c j≠0) ∧ ∀ i < nr,Gauss.dot (dD + 1) (A i) c=0:=by
  have hD:=sys_fst_ne_zero hχ h0
  have hlc:χ.1.coeff χ.1.natDegree≠0:=leadingCoeff_ne_zero.2 hD
  obtain ⟨i,hi⟩ : ∃ i:Fin 2,basisE2.coord i (χ.1.coeff χ.1.natDegree)≠0:=by
    by_contra hc
    push Not at hc
    apply hlc
    rw [← basisE2.sum_repr (χ.1.coeff χ.1.natDegree)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← Module.Basis.coord_apply,hc i,zero_smul]
  refine ⟨fun j ↦ basisE2.coord i (χ.1.coeff j),⟨_,by have:=hχ.1; omega,hi⟩,fun r hr ↦ ?_⟩
  have h:=congrArg (basisE2.coord i) (hχ.2.1 r hr)
  rw [map_sum,map_zero] at h
  rw [Gauss.dot,← h]
  exact Finset.sum_congr rfl fun j _ ↦ (coord_lift_mul i _ _).symm
noncomputable def laneY {n m:ℕ} (g:Wd E2 n m) (xs:ℕ→Fin n) (u:Fin m→Bool):Fin 2→ℕ→BF64 :=
  fun i k ↦ basisE2.coord i (g u (xs k))
noncomputable def pipeχ {n m:ℕ} (Θ:ℕ) (X:ℕ→BF64) (Dk:BF64[X]) (g:Wd E2 n m) (xs:ℕ→Fin n) :
    E2[X] × Tup E2 m :=
  (liftK Dk,fun u ↦ pipeP Θ X Dk (laneY g xs u))
theorem injOn_X {n:ℕ} {dom:Fin n ↪ E2} {Θ:ℕ} {X:ℕ→BF64} {xs:ℕ→Fin n}
    (hX : ∀ k < Θ,algebraMap BF64 E2 (X k)=dom (xs k)) (hS:((range Θ).image xs).card=Θ) :
    Set.InjOn X ↑(range Θ):=by
  have hinj:Set.InjOn xs ↑(range Θ):=Finset.card_image_iff.1 (by rw [hS,card_range])
  intro a ha b hb hab
  have ha':=mem_range.1 ha; have hb':=mem_range.1 hb
  apply hinj ha hb
  apply dom.injective
  rw [← hX a ha',← hX b hb',hab]
theorem pipe_mem {n m:ℕ} {dom:Fin n ↪ E2} {g:Wd E2 n m} {nr dD Θ:ℕ} (A:ℕ→ℕ→BF64)
    (X:ℕ→BF64) (xs:ℕ→Fin n) (hX : ∀ k < Θ,algebraMap BF64 E2 (X k)=dom (xs k))
    (hS:((range Θ).image xs).card=Θ)
    (hnz : ∃ χ∈SysSet dom g ((range Θ).image xs) nr dD (liftA A),χ≠0) :
    pipeχ Θ X (gaussD (dD + 1) nr A) g xs∈SysSet dom g ((range Θ).image xs) nr dD (liftA A) ∧
      pipeχ Θ X (gaussD (dD + 1) nr A) g xs≠0∧(gaussD (dD + 1) nr A).Monic:=by
  obtain ⟨χ,hχ,h0⟩:=hnz
  obtain ⟨hm,hdeg,hA⟩:=gaussD_spec (dD + 1) nr A (kSol_of_sys hχ h0)
  have hXi:=injOn_X hX hS
  set Dk:=gaussD (dD + 1) nr A
  refine ⟨⟨?_,fun i hi ↦ ?_,fun u ↦ ⟨?_,fun x hx ↦ ?_⟩⟩,fun h ↦ ?_,hm⟩
  · simp only [pipeχ,liftK,natDegree_map]; lia
  · have:=congrArg (algebraMap BF64 E2) (hA i hi)
    rw [map_sum,map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pipeχ,liftK,coeff_map]
  · rw [hS]; exact degree_pipeP_lt hXi Dk _
  · obtain ⟨k,hk,rfl⟩:=Finset.mem_image.1 hx
    have hk':=mem_range.1 hk
    simp only [pipeχ]
    rw [← hX k hk',eval_pipeP hXi Dk hk' (g u (xs k)) _ (fun i ↦ rfl),eval_liftK]
  · have:=congrArg Prod.fst h
    simp only [pipeχ,Prod.fst_zero,liftK] at this
    exact hm.ne_zero (Polynomial.map_injective _ (algebraMap BF64 E2).injective (by rw [this,Polynomial.map_zero]))
theorem pipeQ_congr {Θ:ℕ} {X:ℕ→BF64} {Dk:BF64[X]} {y y':ℕ→BF64} (h : ∀ k < Θ,y k=y' k) :
    pipeQ Θ X Dk y=pipeQ Θ X Dk y':=by
  have e : ∀ k∈range Θ,(fun k ↦ Dk.eval (X k) * y k) k=(fun k ↦ Dk.eval (X k) * y' k) k :=
    fun k hk ↦ by simp only [h k (mem_range.1 hk)]
  exact congrArg (· /ₘ Dk) (Lagrange.interpolate_eq_of_values_eq_on _ _ e)
theorem novM_lift (x:ℕ) :
    liftK (Lvm.Nb.novM (M:=BF64) Lvm6.Subfield32.point x)=Lvm.Nb.novM (M:=E2) Lvm6.Subfield32.point x:=by
  simp only [liftK,Lvm.Nb.novM,Polynomial.map_map]
  congr 1
theorem natDegree_coord_le {q:Fin 2→BF64[X]} {d:ℕ}
    (h:(∑ i:Fin 2,liftK (q i) * C (basisE2 i)).natDegree≤d) (i:Fin 2):(q i).natDegree≤d:=by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  intro N hN
  have h1:=h N hN
  simp only [finsetSum_coeff,coeff_mul_C,liftK,coeff_map] at h1
  have h2:=congrArg (basisE2.coord i) h1
  rw [map_zero] at h2
  rw [← coord_comb (fun j ↦ (q j).coeff N) i,← h2]
def SolveSpecK (x2:XIR) (lay:X2Lay) (Θ nC d2:ℕ):Prop :=
  ∀ (I:Array RecursionFast.Word) (s:St) (A:ℕ→ℕ→BF64) (X:ℕ→BF64) (Y:ℕ→ℕ→BF64),
    Inv s.M→2 ^ 34≤s.M.size →
    (∀ i < lay.nr,∀ j≤lay.dD,rdK s.M (lay.mA + (lay.dD + 1) * i + j)=A i j) →
    (∀ k < Θ,rdK s.M (lay.mX + k)=X k) →
    (∀ c < nC,∀ k < Θ,rdK s.M (lay.mY + Θ * c + k)=Y c k) →
    Set.InjOn X ↑(range Θ) →
    (∃ v:ℕ→BF64,(∃ j < lay.dD + 1,v j≠0) ∧ ∀ i < lay.nr,Gauss.dot (lay.dD + 1) (A i) v=0) →
    (∀ c < nC,(pipeQ Θ X (gaussD (lay.dD + 1) lay.nr A) (Y c)).natDegree≤d2) →
    ∃ cf:ℕ→ℕ→BF64,
      (∀ c < nC,pipeQ Θ X (gaussD (lay.dD + 1) lay.nr A) (Y c) =
        ∑ x:Fin (d2 + 1),C (cf c x) * Lvm.Nb.novM (M:=BF64) Lvm6.Subfield32.point x) ∧
      (∀ c < nC,∀ x < d2 + 1,rdK (semXIR I x2 s).M (lay.L2.colB + lay.L2.str * c + x)=cf c x) ∧
      Inv (semXIR I x2 s).M∧(semXIR I x2 s).o=s.o ∧
      ∀ x,regs≤x→x < lay.lo→ rd (semXIR I x2 s).M x=rd s.M x
variable {WI:WtIface E2}
theorem x2StepF_of_solveK {n ℓ ks:ℕ} (I:Array RecursionFast.Word) (x2:XIR) (lay:X2Lay) (d2 nO:ℕ)
    (V:FinPQ WI n ℓ ks) (hpost:V.N.post=id) (hd:V.N.dc + V.N.r₀≤d2)
    (hS:SolveSpecK x2 lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2) :
    X2StepF I x2 lay.L2 d2 nO lay.lo V (In2PQ V lay):=by
  intro s g S K hIn _ hSc hnz D P hD hPB hmul
  obtain ⟨hI,hsz,A,xs,hA,hSe,hX,hY,hspan⟩:=hIn
  subst hSe
  set Θ:=V.N.Θ
  set X:ℕ→BF64:=fun k ↦ rdK s.M (lay.mX + k)
  set Y:ℕ→ℕ→BF64:=fun c k ↦ rdK s.M (lay.mY + Θ * c + k)
  have hXi:Set.InjOn X ↑(range Θ):=injOn_X hX hSc
  have hspan' : ∀ χ,χ∈SysSet V.N.dom g ((range Θ).image xs) lay.nr lay.dD (liftA A) ↔
      χ∈Submodule.span E2 K:=fun χ ↦ by
    rw [← SetLike.mem_coe,hspan]
  obtain ⟨χ₀,hχ₀,hχ₀0⟩:=hnz
  have hnzS : ∃ χ∈SysSet V.N.dom g ((range Θ).image xs) lay.nr lay.dD (liftA A),χ≠0 :=
    ⟨χ₀,(hspan' χ₀).2 (Submodule.subset_span hχ₀),hχ₀0⟩
  obtain ⟨hmem,-,hm⟩:=pipe_mem A X xs hX hSc hnzS
  set Dk:=gaussD (lay.dD + 1) lay.nr A
  have hmulχ:IsMul (pipeχ Θ X Dk g xs) D P:=isMul_of_mem_span hmul ((hspan' _).1 hmem)
  have hread:readT (liftK Dk) (fun u ↦ pipeP Θ X Dk (laneY g xs u))=readT D P:=by
    obtain ⟨f,hf⟩:=hmulχ
    have h1:liftK Dk=f * D:=congrArg Prod.fst hf
    have h2:(fun u ↦ pipeP Θ X Dk (laneY g xs u))=fun u ↦ f * P u:=congrArg Prod.snd hf
    rw [h2,h1]
    exact readT_monic_rep₂ D f P hD (h1 ▸ hm.map _)
  have hsplit : ∀ u,readT D P u = ∑ i:Fin 2,liftK (pipeQ Θ X Dk (laneY g xs u i)) * C (basisE2 i) :=
    fun u ↦ by rw [← hread]; exact pipeP_divByMonic X hm _
  have hrd : ∀ u,(readT D P u).natDegree≤d2:=fun u ↦ by
    simp only [readT]
    rw [natDegree_divByMonic _ hD]
    have:=hPB.2 u
    omega
  have hYl : ∀ u (i:Fin 2),∀ k < Θ,Y (2 * LeanVM.Protocol.Whir.bitsToNat u + i) k=laneY g xs u i k :=
    fun u i k hk ↦ hY k hk u i
  have hdeg : ∀ c < 2 * 2 ^ (0 + ℓ),(pipeQ Θ X Dk (Y c)).natDegree≤d2:=by
    intro c hc
    have hb:LeanVM.Protocol.Whir.bitsToNat (Lvm6.X.laneOf (0 + ℓ) (c / 2))=c / 2:=by
      rw [Lvm6.X.bitsToNat_laneOf]; exact Nat.mod_eq_of_lt (by omega)
    have hi:c % 2 < 2:=Nat.mod_lt _ (by norm_num)
    set u:=Lvm6.X.laneOf (0 + ℓ) (c / 2)
    have hc'':2 * LeanVM.Protocol.Whir.bitsToNat u + ((⟨c % 2,hi⟩:Fin 2):ℕ)=c:=by
      rw [hb]; show 2 * (c / 2) + c % 2=c; omega
    rw [pipeQ_congr (y':=laneY g xs u ⟨c % 2,hi⟩) (fun k hk ↦ by have:=hYl u ⟨c % 2,hi⟩ k hk; rwa [hc''] at this)]
    refine natDegree_coord_le (q:=fun i ↦ pipeQ Θ X Dk (laneY g xs u i)) ?_ _
    rw [← hsplit]; exact hrd _
  obtain ⟨cf,hcf,hmemo,hI',hO,hF⟩:=hS I s A X Y hI hsz hA (fun k _ ↦ rfl) (fun c _ k _ ↦ rfl) hXi
    (kSol_of_sys (χ:=χ₀) ((hspan' χ₀).2 (Submodule.subset_span hχ₀)) hχ₀0) hdeg
  refine ⟨?_,hI',hO,hF⟩
  rw [hpost]
  refine ⟨fun u x ↦ ∑ i:Fin 2,algebraMap BF64 E2 (cf (2 * LeanVM.Protocol.Whir.bitsToNat u + i) x) * basisE2 i,
    fun u ↦ ?_,fun u i _ x hx ↦ ?_⟩
  · show readT D P u=_
    rw [hsplit u]
    have hc : ∀ i:Fin 2,2 * LeanVM.Protocol.Whir.bitsToNat u + (i:ℕ) < 2 * 2 ^ (0 + ℓ):=fun i ↦ by
      have:=LeanVM.Protocol.Whir.bitsToNat_lt u; have:=i.2; omega
    have e : ∀ i:Fin 2,pipeQ Θ X Dk (laneY g xs u i) = ∑ x:Fin (d2 + 1),
        C (cf (2 * LeanVM.Protocol.Whir.bitsToNat u + i) x) * Lvm.Nb.novM (M:=BF64) Lvm6.Subfield32.point x :=
      fun i ↦ by rw [← pipeQ_congr (fun k hk ↦ hYl u i k hk)]; exact hcf _ (hc i)
    have hl : ∀ a:ℕ→BF64,liftK (∑ x:Fin (d2 + 1),C (a x) * Lvm.Nb.novM (M:=BF64) Lvm6.Subfield32.point x) =
        ∑ x:Fin (d2 + 1),C (algebraMap BF64 E2 (a x)) * Lvm.Nb.novM (M:=E2) Lvm6.Subfield32.point x:=by
      intro a
      rw [liftK,Polynomial.map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Polynomial.map_mul,Polynomial.map_C,← novM_lift]
    simp only [e,hl,Fin.sum_univ_two,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [C_add,C_mul]
    ring
  · rw [coord_comb (fun i' ↦ cf (2 * LeanVM.Protocol.Whir.bitsToNat u + i') x) i]
    exact (hmemo _ (by have:=LeanVM.Protocol.Whir.bitsToNat_lt u; have:=i.2; omega) x hx)
end Lvm6.Whir.PQ
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.X13
open Polynomial Finset
noncomputable abbrev nov (x:ℕ):BF64[X]:=Lvm.Nb.novelX Lvm6.Subfield32.point x
noncomputable def A2f (Θ d2 dD:ℕ) (X:ℕ→BF64) (Dk:BF64[X]) (Y:ℕ→ℕ→BF64) (k j:ℕ):BF64 :=
  if j≤d2 then (if j + Dk.natDegree < Θ then Dk.eval (X k) * (nov j).eval (X k) else 0)
  else if j < d2 + 1 + dD then
    (if j - (d2 + 1) < Dk.natDegree then (nov (j - (d2 + 1))).eval (X k) else 0)
  else Dk.eval (X k) * Y (j - (d2 + 1 + dD)) k
end Lvm6.Whir.PQ.X13
namespace Lvm6.Whir.PQ.X13
def rDelta:ℕ:=140
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Lvm6.Whir.PQ.X13
open Polynomial Finset RecursionFast Lvm.X
open Lvm6.Subfield32.Machine (copyPoint)
def rNc:ℕ:=100
def rNn:ℕ:=101
def rPX:ℕ:=102
def rPY:ℕ:=103
def rD:ℕ:=104
def rY:ℕ:=105
def rE:ℕ:=106
def rPw:ℕ:=107
def rT:ℕ:=108
def rC:ℕ:=110
def rCn:ℕ:=111
def rP:ℕ:=112
def rW:ℕ:=113
def rWd:ℕ:=114
def rA:ℕ:=115
def rPt:ℕ:=116
def rPv:ℕ:=117
def rH:ℕ:=118
def rIv:ℕ:=119
def rQ:ℕ:=120
def rJ:ℕ:=121
def rF:ℕ:=122
def rTh:ℕ:=123
def rV:ℕ:=126
def evalBody:XIR :=
  .seq (.load rT rP) (.seq (mulK rT rT rPw) (.seq (addK rE rE rT) (.seq (mulK rPw rPw rY)
    (.blk [.op .add rP rP cOne]))))
def evalIR (dD dB:ℕ):XIR :=
  .seq (.blk [.const rE 0,.const rPw 1,.const rP (toWord dB),.const rCn (toWord (dD + 1))])
    (.loopK rC rCn (toWord (dD + 1)) evalBody)
def wBody:XIR :=
  .seq (copyPoint rPt rA) (.seq (addK rT rY rPt) (.seq (mulK rW rW rT) (.seq (addK rT rPv rPt)
    (.seq (mulK rWd rWd rT) (.blk [.op .add rA rA cOne])))))
def wIR (v:ℕ):XIR :=
  .seq (.blk [.const rW 1,.const rWd 1,.const rA (toWord (2 ^ v))])
    (.seq (copyPoint rPv rA)
      (.seq (.blk [.const rA 0,.const rCn (toWord (2 ^ v))])
        (.seq (.loopK rC rCn (toWord (2 ^ v)) wBody) (.seq (invK rIv rWd) (mulK rH rW rIv)))))
def fillBody:XIR :=
  .seq (.load rT rP) (.seq (mulK rV rT rH) (.seq (.store rQ rV)
    (.blk [.op .add rP rP cOne,.op .add rQ rQ cOne])))
def fillIR (v tabB:ℕ):XIR :=
  .seq (.blk [.const rP (toWord tabB),.const rQ (toWord (tabB + 2 ^ v)),.const rCn (toWord (2 ^ v))])
    (.loopK rC rCn (toWord (2 ^ v)) fillBody)
def stage (tabB v:ℕ):XIR := .seq (wIR v) (fillIR v tabB)
def stages (tabB:ℕ):ℕ→XIR
  | 0 => .blk []
  | v + 1 => .seq (stages tabB v) (stage tabB v)
def tabIR (tabB:ℕ):XIR :=
  .seq (.blk [.const rV 1,.const rQ (toWord tabB)]) (.seq (.store rQ rV) (stages tabB 9))
def body1:XIR :=
  .seq (.blk [.op .add rT rJ rDelta,.op .ltu rF rT rTh])
    (.seq (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0]))
      (.seq (.store rD rV) (.blk [.op .add rJ rJ cOne,.op .add rP rP cOne,.op .add rD rD cOne])))
def body2:XIR :=
  .seq (.blk [.op .ltu rF rJ rDelta])
    (.seq (.ite rF (.load rV rP) (.blk [.const rV 0]))
      (.seq (.store rD rV) (.blk [.op .add rJ rJ cOne,.op .add rP rP cOne,.op .add rD rD cOne])))
def body3:XIR :=
  .seq (.load rT rP) (.seq (mulK rV rE rT) (.seq (.store rD rV)
    (.blk [.op .add rP rP rTh,.op .add rD rD cOne])))
def seg1 (d2 tabB:ℕ):XIR :=
  .seq (.blk [.const rJ 0,.const rP (toWord tabB),.const rCn (toWord (d2 + 1))])
    (.loopK rC rCn (toWord (d2 + 1)) body1)
def seg2 (dD tabB:ℕ):XIR :=
  .seq (.blk [.const rJ 0,.const rP (toWord tabB),.const rCn (toWord dD)])
    (.loopK rC rCn (toWord dD) body2)
def seg3 (nC:ℕ):XIR :=
  .seq (.blk [.op .or rP rPY rPY,.const rCn (toWord nC)]) (.loopK rC rCn (toWord nC) body3)
def nodeIR (d2 dD nC dB tabB:ℕ):XIR :=
  .seq (.load rY rPX) (.seq (evalIR dD dB) (.seq (tabIR tabB)
    (.seq (seg1 d2 tabB) (.seq (seg2 dD tabB) (.seq (seg3 nC)
      (.blk [.op .add rPX rPX cOne,.op .add rPY rPY cOne]))))))
def buildIR (Θ d2 dD nC dB mX mY a2B tabB:ℕ):XIR :=
  .seq (.blk [.const rNn (toWord Θ),.const rPX (toWord mX),.const rPY (toWord mY),
      .const rD (toWord a2B),.const rTh (toWord Θ)])
    (.loopK rNc rNn (toWord Θ) (nodeIR d2 dD nC dB tabB))
attribute [local irreducible] entryK storeM
def Wr (x:ℕ):Prop:=x < 12∨(100≤x∧x < 140)
theorem loopK_inv (I:Array Word) {c n K:ℕ} (b:XIR) (hb:WF b) (P:ℕ→Mem→Prop)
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
open Lvm6.Subfield32.Machine in
theorem lok_basis (r:ℕ) (hr:r < regs) : ∀ gs,LoK (basisCode r gs)
  | [] => by simp [basisCode,LoK]
  | g :: gs => ⟨fun p hp => by
      simp only [shearCode,List.mem_cons,List.not_mem_nil,or_false] at hp
      simp only [regs] at hr
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prim.dst,regs] <;> omega,
    lok_basis r hr gs⟩
open Lvm6.Subfield32.Machine in
theorem noLoopT_basis (r:ℕ) : ∀ gs,NoLoopT (basisCode r gs)
  | [] => by simp [basisCode,NoLoopT]
  | g :: gs => ⟨trivial,noLoopT_basis r gs⟩
open Lvm6.Subfield32.Machine in
theorem hasOutF_basis (r:ℕ) : ∀ gs,Lvm6.FD.hasOutF (basisCode r gs)=false
  | [] => rfl
  | g :: gs => by simp [basisCode,Lvm6.FD.hasOutF,hasOutF_basis r gs]
theorem lok_copyPoint (d b:ℕ) (hd:d < regs):LoK (copyPoint d b) :=
  ⟨fun p hp => by simp at hp; subst hp; exact hd,lok_basis d hd _⟩
theorem noLoopT_copyPoint (d b:ℕ):NoLoopT (copyPoint d b):=⟨trivial,noLoopT_basis d _⟩
theorem hasOutF_copyPoint (d b:ℕ):Lvm6.FD.hasOutF (copyPoint d b)=false:=by
  simp [copyPoint,Lvm6.FD.hasOutF,hasOutF_basis]
theorem writes_copyPoint {d b q:ℕ} (h:Writes (copyPoint d b) q):q=d∨q=7∨q=8:=by
  rcases h with h | h
  · obtain ⟨p,hp,he⟩:=h; simp at hp; subst hp; simp [Prim.dst] at he; lia
  · by_contra hc; push Not at hc
    exact Lvm6.Subfield32.Machine.basis_no_write d q hc.1 hc.2.1 hc.2.2 _ h
theorem writes_invK {d a q:ℕ} (h:Writes (invK d a) q):q=d∨(5≤q∧q < 12):=by
  obtain ⟨p,hp,he⟩:=h
  have:=invKC_dst d a p hp; lia
theorem lok_invK (d a:ℕ) (hd:d < regs):LoK (invK d a):=fun p hp => by
  have:=invKC_dst d a p hp; simp [regs] at *; lia
theorem lok_mulK (d a b:ℕ) (hd:d < regs):LoK (mulK d a b):=fun p hp => by
  have:=mulKC_dst d a b p hp; simp [regs] at *; lia
theorem notw_copyPoint {d b q:ℕ} (h1:q≠d) (h2:q≠7) (h3:q≠8) :
    Writes (copyPoint d b) q↔False :=
  ⟨fun h => by rcases writes_copyPoint h with h | h | h <;> contradiction,False.elim⟩
theorem notw_invK {d a q:ℕ} (h1:q≠d) (h2:q < 5∨12≤q):Writes (invK d a) q↔False :=
  ⟨fun h => by rcases writes_invK h with h | h <;> lia,False.elim⟩
theorem wf_copyPoint' (d b:ℕ) (hd:8 < d):WF (copyPoint d b) :=
  Lvm6.Subfield32.Machine.copyPoint_wf d b hd
theorem wf_evalIR (dD dB:ℕ):WF (evalIR dD dB):=by
  simp +decide [evalIR,evalBody,WF,Writes,mulKC,redC,mulK,addK,Prim.dst,rE,rPw,rP,rCn,rC,rT,rY,
    cTmp,regs,cOne]
theorem wf_stage (tabB v:ℕ):WF (stage tabB v):=by
  simp +decide [stage,wIR,fillIR,wBody,fillBody,WF,Writes,mulKC,redC,Prim.dst,rW,rWd,
    rA,rPv,rPt,rH,rIv,rP,rQ,rV,rCn,rC,rT,rY,cTmp,regs,cOne,mulK,addK,wf_copyPoint',
    wf_invK,notw_copyPoint]
theorem wf_stages (tabB:ℕ) : ∀ v,WF (stages tabB v)
  | 0 => by simp [stages,WF]
  | v + 1 => ⟨wf_stages tabB v,wf_stage tabB v⟩
theorem wf_tabIR (tabB:ℕ):WF (tabIR tabB):=by
  refine ⟨?_,?_,wf_stages tabB 9⟩
  · simp +decide [WF,Prim.dst,rV,rQ]
  · simp +decide [WF,rQ,cTmp]
theorem wf_nodeIR (d2 dD nC dB tabB:ℕ):WF (nodeIR d2 dD nC dB tabB):=by
  refine ⟨by simp +decide [WF,rY],wf_evalIR dD dB,wf_tabIR tabB,?_,?_,?_,?_⟩
  · simp +decide [seg1,body1,WF,Writes,mulKC,redC,Prim.dst,rJ,rP,rCn,rC,rT,rF,rV,rD,
      rE,cTmp,regs,mulK]
  · simp +decide [seg2,body2,WF,Writes,Prim.dst,rJ,rP,rCn,rC,rF,rV,rD,cTmp,regs]
  · simp +decide [seg3,body3,WF,Writes,mulKC,redC,Prim.dst,rP,rCn,rC,rT,rV,rD,rPY,
      rE,cTmp,regs,mulK]
  · simp +decide [WF,Prim.dst,rPX,rPY]
abbrev StW (q:ℕ):Prop:=q < 12∨q=108∨(110≤q∧q≤120)∨q=126
theorem writes_stage {tabB v q:ℕ} (h:Writes (stage tabB v) q):StW q:=by
  by_contra hn
  simp only [StW,not_or,not_and,not_lt,not_le] at hn
  simp (disch:=omega) only [stage,wIR,fillIR,wBody,fillBody,Writes,mulK,addK,mulKC,redC,
    List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,
    exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,notw_copyPoint,notw_invK,rW,rWd,rA,rPv,rPt,rH,rIv,rP,rQ,
    rV,rCn,rC,rT,rY,cTmp] at h
  omega
theorem writes_stages {tabB q:ℕ} : ∀ {v},Writes (stages tabB v) q→StW q
  | 0,h => by obtain ⟨p,hp,_⟩:=h; simp at hp
  | v + 1,h => h.elim writes_stages writes_stage
theorem notw_tabIR {tabB q:ℕ} (h : ¬ StW q):Writes (tabIR tabB) q↔False:=by
  refine ⟨fun hw => h ?_,False.elim⟩
  rcases hw with ⟨p,hp,he⟩ | hw | hw
  · simp at hp; rcases hp with rfl | rfl <;> simp [Prim.dst,rV,rQ] at he <;> omega
  · simp [Writes,cTmp] at hw; omega
  · exact writes_stages hw
section Steps
variable (I:Array Word) (s:St)
theorem mulK_step (hM:Inv s.M) {d a b:ℕ} (hd:9≤d) (hd':d < regs) (ha:9≤a)
    (hb:9≤b) :
    rdK (semXIR I (mulK d a b) s).M d=rdK s.M a * rdK s.M b ∧
    (∀ i,(i < 5∨9≤ i)→i≠d→ rd (semXIR I (mulK d a b) s).M i=rd s.M i) ∧
    Inv (semXIR I (mulK d a b) s).M :=
  ⟨mulK_sem hM hd hd' ha hb,fun i h1 h2 => by rw [mulK,sem_blk]; exact mulKC_frame _ _ _ h1 h2 _,
    inv_sem I (wf_mulK d a b (by lia)) hM⟩
theorem addK_step (hM:Inv s.M) {d a b:ℕ} (hd:4≤d) (hd':d < regs) :
    rdK (semXIR I (addK d a b) s).M d=rdK s.M a + rdK s.M b ∧
    (∀ i,i≠d→ rd (semXIR I (addK d a b) s).M i=rd s.M i) ∧
    Inv (semXIR I (addK d a b) s).M :=
  ⟨addK_sem hM hd',fun i h => by
    rw [addK,sem_blk]; exact rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm h) _,
    inv_sem I (wf_addK d a b hd) hM⟩
theorem invK_step (hM:Inv s.M) {d a:ℕ} (hd:12≤d) (hd':d < regs) :
    rdK (semXIR I (invK d a) s).M d=(rdK s.M a)⁻¹ ∧
    (∀ i,(i < 5∨12≤ i)→i≠d→ rd (semXIR I (invK d a) s).M i=rd s.M i) ∧
    Inv (semXIR I (invK d a) s).M :=
  ⟨invK_sem hM hd hd',fun i h1 h2 => by rw [invK,sem_blk]; exact invKC_frame _ _ h1 h2 _,
    inv_sem I (wf_invK d a (by lia)) hM⟩
theorem copyPoint_step (hM:Inv s.M) {d b:ℕ} (hd:8 < d) (hd':d < regs) :
    rdK (semXIR I (copyPoint d b) s).M d=Lvm6.Subfield32.point (rd s.M b).toNat ∧
    (∀ i,(i < 5∨9≤ i)→i≠d→ rd (semXIR I (copyPoint d b) s).M i=rd s.M i) ∧
    Inv (semXIR I (copyPoint d b) s).M :=
  ⟨congrArg wK (Lvm6.Subfield32.Machine.copyPoint_eq d b hd hd' I s hM),
    fun i h1 h2 => Lvm6.Subfield32.Machine.copyPoint_frame d b i hd hd' h1 h2 I s hM,
    inv_sem I (wf_copyPoint' d b hd) hM⟩
theorem add_step (hM:Inv s.M) {d a b x y:ℕ} (hd:4≤d) (hd':d < regs)
    (ha:rd s.M a=toWord x) (hb:rd s.M b=toWord y) :
    rd (semXIR I (.blk [.op .add d a b]) s).M d=toWord (x + y) ∧
    (∀ i,i≠d→ rd (semXIR I (.blk [.op .add d a b]) s).M i=rd s.M i) ∧
    Inv (semXIR I (.blk [.op .add d a b]) s).M:=by
  have hs:=hM.1
  refine ⟨?_,fun i h => ?_,inv_sem I (P := .blk [.op .add d a b]) (by simp [WF,Prim.dst]; lia) hM⟩
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp [regs] at *; lia),ha,hb,add_toWord]
  · exact rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm h)
theorem one_word (hM:Inv s.M):rd s.M cOne=toWord 1:=hM.2 0 (by decide)
end Steps
theorem evalBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {p:ℕ} (hP:rd s.M rP=toWord p)
    (hp:p + 1 < 2 ^ 64) :
    rdK (semXIR I evalBody s).M rE=rdK s.M rE + rdK s.M p * rdK s.M rPw ∧
    rdK (semXIR I evalBody s).M rPw=rdK s.M rPw * rdK s.M rY ∧
    rd (semXIR I evalBody s).M rP=toWord (p + 1):=by
  rw [evalBody,semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=rT) (p:=rP) (by decide) (by decide) hP
    (by lia)
  generalize semXIR I (.load rT rP) s=s1 at l1 l2 hM1
  rw [semXIR_seq]
  obtain ⟨m1,m2,hM2⟩:=mulK_step I s1 hM1 (d:=rT) (a:=rT) (b:=rPw) (by decide) (by decide)
    (by decide) (by decide)
  generalize semXIR I (mulK rT rT rPw) s1=s2 at m1 m2 hM2
  rw [semXIR_seq]
  obtain ⟨a1,a2,hM3⟩:=addK_step I s2 hM2 (d:=rE) (a:=rE) (b:=rT) (by decide) (by decide)
  generalize semXIR I (addK rE rE rT) s2=s3 at a1 a2 hM3
  rw [semXIR_seq]
  obtain ⟨n1,n2,hM4⟩:=mulK_step I s3 hM3 (d:=rPw) (a:=rPw) (b:=rY) (by decide)
    (by decide) (by decide) (by decide)
  generalize semXIR I (mulK rPw rPw rY) s3=s4 at n1 n2 hM4
  have hP4:rd s4.M rP=toWord p:=by
    rw [n2 _ (by decide) (by decide),a2 _ (by decide),m2 _ (by decide) (by decide),
      l2 _ (by decide),hP]
  obtain ⟨b1,b2,-⟩:=add_step I s4 hM4 (d:=rP) (a:=rP) (b:=cOne) (by decide) (by decide)
    hP4 (one_word s4 hM4)
  refine ⟨?_,?_,b1⟩
  · rw [rdK_eq (b2 _ (by decide)),rdK_eq (n2 _ (by decide) (by decide)),a1,m1,
      rdK_eq (m2 _ (by decide) (by decide)),rdK_eq l1,rdK_eq (l2 _ (by decide)),
      rdK_eq (l2 _ (by decide))]
  · rw [rdK_eq (b2 _ (by decide)),n1,rdK_eq (a2 _ (by decide)),rdK_eq (a2 _ (by decide)),
      rdK_eq (m2 _ (by decide) (by decide)),rdK_eq (m2 _ (by decide) (by decide)),
      rdK_eq (l2 _ (by decide)),rdK_eq (l2 _ (by decide))]
theorem lok_evalBody:LoK evalBody:=by
  simp +decide [evalBody,LoK,mulK,addK,mulKC,redC,Prim.dst,rT,rE,rPw,rP,regs]
theorem lok_evalIR (dD dB:ℕ):LoK (evalIR dD dB):=by
  simp +decide [evalIR,evalBody,LoK,mulK,addK,mulKC,redC,Prim.dst,rT,rE,rPw,rP,rCn,rC,
    regs]
theorem evalIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {dD dB:ℕ} {Dk:BF64[X]}
    (hdB:regs≤dB) (hdB2:dB + dD + 2 < 2 ^ 64)
    (hD : ∀ j≤dD,rdK s.M (dB + j)=Dk.coeff j) (hDdeg:Dk.natDegree≤dD) :
    rdK (semXIR I (evalIR dD dB) s).M rE=Dk.eval (rdK s.M rY):=by
  have hs:=hM.1
  rw [evalIR,semXIR_seq]
  set B:XIR := .blk [.const rE 0,.const rPw 1,.const rP (toWord dB),.const rCn (toWord (dD + 1))]
  have hB:WF B:=by simp +decide [B,WF,Prim.dst,rE,rPw,rP,rCn]
  have hM0:=inv_sem I hB hM
  have z0:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have v0:rd (semXIR I B s).M rE=0∧rd (semXIR I B s).M rPw=1 ∧
      rd (semXIR I B s).M rP=toWord dB∧rd (semXIR I B s).M rCn=toWord (dD + 1):=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,rE,rPw,rP,rCn]; simp only [regs] at hs; omega)) only [rd_set_self,rd_set_ne]
  have k0 : ∀ i,regs≤ i→ rd (semXIR I B s).M i=rd s.M i:=fun i hi =>
    hframeK I B s (by simp +decide [B,LoK,Prim.dst,rE,rPw,rP,rCn,regs]) i hi
  have y0:rd (semXIR I B s).M rY=rd s.M rY :=
    rd_blk_of_not_dst I _ s (by simp +decide [Prim.dst,rE,rPw,rP,rCn,rY])
  generalize semXIR I B s=s0 at hM0 z0 v0 k0 y0
  set y:=rdK s.M rY
  let P:ℕ→Mem→Prop:=fun j M => rd M rP=toWord (dB + j) ∧
    rdK M rE = ∑ i∈range j,Dk.coeff i * y ^ i∧rdK M rPw=y ^ j∧rd M rY=rd s.M rY ∧
    (∀ i,regs≤ i→ rd M i=rd s.M i)
  have hfin:=loopK_inv I evalBody (wf_evalIR dD dB).2.2.2.2 P s0 hM0 (c:=rC) (n:=rCn)
    (K:=dD + 1) (by decide) (by decide) (by decide) v0.2.2.2 (by lia)
    (fun j M M' hag _ ⟨p1,p2,p3,p4,p5⟩ => by
      refine ⟨by rw [hag _ (by decide) (by decide),p1],by rw [rdK_eq (hag _ (by decide) (by decide)),p2],
        by rw [rdK_eq (hag _ (by decide) (by decide)),p3],by rw [hag _ (by decide) (by decide),p4],
        fun i hi => by rw [hag _ (by simp [rC,regs] at *; lia) (by simp [cTmp,regs] at *; lia),p5 i hi]⟩)
    ⟨by rw [v0.2.2.1,Nat.add_zero],by rw [rdK,v0.1]; simp; rfl,by rw [rdK,v0.2.1]; simp; rfl,
      y0,k0⟩
    (fun j s' hj hM' ⟨p1,p2,p3,p4,p5⟩ => by
      obtain ⟨e1,e2,e3⟩:=evalBody_sem I s' hM' p1 (by lia)
      have hy:rdK s'.M rY=y:=rdK_eq p4
      refine ⟨e3.trans (by rw [Nat.add_assoc]),?_,?_,?_,fun i hi => ?_⟩
      · rw [e1,p2,p3,Finset.sum_range_succ,rdK_eq (p5 _ (by lia)),hD j (by lia)]
      · rw [e2,p3,pow_succ,hy]
      · rw [frame I evalBody s' (wf_evalIR dD dB).2.2.2.2 hM' rY (by decide)
          (by simp +decide [evalBody,Writes,mulK,addK,mulKC,redC,Prim.dst,rT,rE,rPw,rP,rY]),p4]
      · rw [hframeK I evalBody s' lok_evalBody i hi,p5 i hi])
  rw [hfin.1.2.1,eval_eq_sum_range' (n:=dD + 1) (by lia)]
local notation "pt" => Lvm6.Subfield32.point
theorem wBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {a:ℕ} (hA:rd s.M rA=toWord a)
    (ha:a + 1 < 2 ^ 64) :
    rdK (semXIR I wBody s).M rW=rdK s.M rW * (rdK s.M rY + pt a) ∧
    rdK (semXIR I wBody s).M rWd=rdK s.M rWd * (rdK s.M rPv + pt a) ∧
    rd (semXIR I wBody s).M rA=toWord (a + 1):=by
  rw [wBody,semXIR_seq]
  obtain ⟨c1,c2,hM1⟩:=copyPoint_step I s hM (d:=rPt) (b:=rA) (by decide) (by decide)
  rw [hA,toNat_toWord (by lia)] at c1
  generalize semXIR I (copyPoint rPt rA) s=s1 at c1 c2 hM1
  rw [semXIR_seq]
  obtain ⟨a1,a2,hM2⟩:=addK_step I s1 hM1 (d:=rT) (a:=rY) (b:=rPt) (by decide) (by decide)
  generalize semXIR I (addK rT rY rPt) s1=s2 at a1 a2 hM2
  rw [semXIR_seq]
  obtain ⟨m1,m2,hM3⟩:=mulK_step I s2 hM2 (d:=rW) (a:=rW) (b:=rT) (by decide) (by decide)
    (by decide) (by decide)
  generalize semXIR I (mulK rW rW rT) s2=s3 at m1 m2 hM3
  rw [semXIR_seq]
  obtain ⟨b1,b2,hM4⟩:=addK_step I s3 hM3 (d:=rT) (a:=rPv) (b:=rPt) (by decide) (by decide)
  generalize semXIR I (addK rT rPv rPt) s3=s4 at b1 b2 hM4
  rw [semXIR_seq]
  obtain ⟨n1,n2,hM5⟩:=mulK_step I s4 hM4 (d:=rWd) (a:=rWd) (b:=rT) (by decide)
    (by decide) (by decide) (by decide)
  generalize semXIR I (mulK rWd rWd rT) s4=s5 at n1 n2 hM5
  have hA5:rd s5.M rA=toWord a:=by
    rw [n2 _ (by decide) (by decide),b2 _ (by decide),m2 _ (by decide) (by decide),
      a2 _ (by decide),c2 _ (by decide) (by decide),hA]
  obtain ⟨d1,d2,-⟩:=add_step I s5 hM5 (d:=rA) (a:=rA) (b:=cOne) (by decide) (by decide)
    hA5 (one_word s5 hM5)
  refine ⟨?_,?_,d1⟩ <;> simp only [rdK] at c1 a1 m1 b1 n1 ⊢ <;>
    simp (disch:=decide) only [d2,n1,n2,b1,b2,m1,m2,a1,a2,c1,c2]
theorem lok_wBody:LoK wBody :=
  ⟨lok_copyPoint _ _ (by decide),by simp +decide [LoK,mulK,addK,mulKC,redC,Prim.dst,rT,rW,rWd,rA,regs]⟩
theorem lok_wIR (v:ℕ):LoK (wIR v) :=
  ⟨by simp +decide [LoK,Prim.dst,rW,rWd,rA,regs],lok_copyPoint _ _ (by decide),
    by simp +decide [LoK,Prim.dst,rA,rCn,regs],⟨by decide,lok_wBody⟩,
    lok_invK _ _ (by decide),lok_mulK _ _ _ (by decide)⟩
theorem eval_normW (v:ℕ) (y:BF64):(Lvm.Nb.normW pt v).eval y =
    (∏ a∈range (2 ^ v),(y + pt a)) * (∏ a∈range (2 ^ v),(pt (2 ^ v) + pt a))⁻¹:=by
  rw [Lvm.Nb.normW,eval_mul,eval_C,Lvm.Nb.eval_subW,Lvm.Nb.eval_subW,mul_comm]
  simp only [CharTwo.sub_eq_add]
theorem wIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {v:ℕ} (hv:2 ^ v + 1 < 2 ^ 64) :
    rdK (semXIR I (wIR v) s).M rH=(Lvm.Nb.normW pt v).eval (rdK s.M rY):=by
  have hs:=hM.1
  simp only [regs] at hs
  rw [wIR,semXIR_seq]
  set B:XIR := .blk [.const rW 1,.const rWd 1,.const rA (toWord (2 ^ v))]
  have hM0:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rW,rWd,rA]) hM
  have v0:rd (semXIR I B s).M rW=1∧rd (semXIR I B s).M rWd=1 ∧
      rd (semXIR I B s).M rA=toWord (2 ^ v)∧rd (semXIR I B s).M rY=rd s.M rY:=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,rW,rWd,rA]; omega)) only [rd_set_self,rd_set_ne]
  generalize semXIR I B s=s0 at hM0 v0
  rw [semXIR_seq]
  obtain ⟨c1,c2,hM1⟩:=copyPoint_step I s0 hM0 (d:=rPv) (b:=rA) (by decide) (by decide)
  rw [v0.2.2.1,toNat_toWord (by lia)] at c1
  generalize semXIR I (copyPoint rPv rA) s0=s1 at c1 c2 hM1
  rw [semXIR_seq]
  set B2:XIR := .blk [.const rA 0,.const rCn (toWord (2 ^ v))]
  have hM2:=inv_sem I (P:=B2) (by simp +decide [B2,WF,Prim.dst,rCn,rA]) hM1
  have z1:=hM1.1
  simp only [regs] at z1
  have v2:rd (semXIR I B2 s1).M rA=toWord 0∧rd (semXIR I B2 s1).M rCn=toWord (2 ^ v) ∧
      (∀ i,i≠rA→i≠rCn→ rd (semXIR I B2 s1).M i=rd s1.M i):=by
    simp only [B2,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,fun i h1 h2 => ?_⟩ <;>
    simp (disch:=first | decide | assumption | exact Ne.symm ‹_› | (simp only [size_set,rCn,rA]; omega)) only [rd_set_self,rd_set_ne]
    rfl
  generalize semXIR I B2 s1=s2 at hM2 v2
  set y:=rdK s.M rY
  set pv:=pt (2 ^ v)
  rw [semXIR_seq]
  let P:ℕ→Mem→Prop:=fun j M => rd M rA=toWord j ∧
    rdK M rW = ∏ a∈range j,(y + pt a)∧rdK M rWd = ∏ a∈range j,(pv + pt a) ∧
    rdK M rY=y∧rdK M rPv=pv
  have hfin:=loopK_inv I wBody (wf_stage 0 v).1.2.2.2.1.2.2.2 P s2 hM2 (c:=rC) (n:=rCn)
    (K:=2 ^ v) (by decide) (by decide) (by decide) v2.2.1 (by lia)
    (fun j M M' hag _ ⟨p1,p2,p3,p4,p5⟩ => by
      refine ⟨by rw [hag _ (by decide) (by decide),p1],by rw [rdK_eq (hag _ (by decide) (by decide)),p2],
        by rw [rdK_eq (hag _ (by decide) (by decide)),p3],by rw [rdK_eq (hag _ (by decide) (by decide)),p4],
        by rw [rdK_eq (hag _ (by decide) (by decide)),p5]⟩)
    ⟨v2.1,by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)),rdK_eq (c2 _ (by decide) (by decide)),rdK,v0.1]; simp; rfl,
      by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)),rdK_eq (c2 _ (by decide) (by decide)),rdK,v0.2.1]; simp; rfl,
      by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)),rdK_eq (c2 _ (by decide) (by decide)),rdK_eq v0.2.2.2],
      by rw [rdK_eq (v2.2.2 _ (by decide) (by decide)),c1]⟩
    (fun j s' hj hM' ⟨p1,p2,p3,p4,p5⟩ => by
      obtain ⟨e1,e2,e3⟩:=wBody_sem I s' hM' p1 (by lia)
      have hw : ∀ r,r < regs → ¬ Writes wBody r→ rdK (semXIR I wBody s').M r=rdK s'.M r :=
        fun r hr hw => rdK_eq (frame I wBody s' (wf_stage 0 v).1.2.2.2.1.2.2.2 hM' r hr hw)
      refine ⟨e3,?_,?_,?_,?_⟩
      · rw [e1,p2,p4,Finset.prod_range_succ]
      · rw [e2,p3,p5,Finset.prod_range_succ]
      · rw [hw rY (by decide) (by unfold wBody; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p4]
      · rw [hw rPv (by decide) (by unfold wBody; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p5])
  generalize semXIR I (.loopK rC rCn (toWord (2 ^ v)) wBody) s2=s3 at hfin
  obtain ⟨⟨-,f2,f3,-,-⟩,hM3⟩:=hfin
  rw [semXIR_seq]
  obtain ⟨i1,i2,hM4⟩:=invK_step I s3 hM3 (d:=rIv) (a:=rWd) (by decide) (by decide)
  generalize semXIR I (invK rIv rWd) s3=s4 at i1 i2 hM4
  obtain ⟨m1,-,-⟩:=mulK_step I s4 hM4 (d:=rH) (a:=rW) (b:=rIv) (by decide) (by decide)
    (by decide) (by decide)
  rw [m1,i1,rdK_eq (i2 _ (by decide) (by decide)),f2,f3,eval_normW]
theorem add2_step (I:Array Word) (s:St) (hM:Inv s.M) {a b x y:ℕ} (ha4:4≤a)
    (hb4:4≤b) (har:a < regs) (hbr:b < regs) (hab:a≠b)
    (hx:rd s.M a=toWord x) (hy:rd s.M b=toWord y) :
    rd (semXIR I (.blk [.op .add a a cOne,.op .add b b cOne]) s).M a=toWord (x + 1) ∧
    rd (semXIR I (.blk [.op .add a a cOne,.op .add b b cOne]) s).M b=toWord (y + 1) ∧
    (∀ i,i≠a→i≠b→ rd (semXIR I (.blk [.op .add a a cOne,.op .add b b cOne]) s).M i =
      rd s.M i) ∧
    Inv (semXIR I (.blk [.op .add a a cOne,.op .add b b cOne]) s).M:=by
  have hs:=hM.1
  have h1:=one_word s hM
  have hb1:b≠cOne:=by simp [cOne]; lia
  have ha1:a≠cOne:=by simp [cOne]; lia
  simp only [regs] at hs har hbr
  refine ⟨?_,?_,fun i h1 h2 => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; lia),
    inv_sem I (P := .blk [.op .add a a cOne,.op .add b b cOne]) (by simp [WF,Prim.dst]; lia) hM⟩
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (Ne.symm hab),rd_set_self (by lia),hx,h1,add_toWord]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp; lia),rd_set_ne hab,rd_set_ne ha1,hy,h1,add_toWord]
theorem fillBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {p q:ℕ}
    (hP:rd s.M rP=toWord p) (hQ:rd s.M rQ=toWord q) (hp:p + 1 < 2 ^ 64)
    (hq:regs≤q) (hq2:q + 1 < 2 ^ 64) (hqs:q < s.M.size) :
    rdK (semXIR I fillBody s).M q=rdK s.M p * rdK s.M rH ∧
    (∀ i,regs≤ i→i≠q→ rd (semXIR I fillBody s).M i=rd s.M i) ∧
    rd (semXIR I fillBody s).M rP=toWord (p + 1) ∧
    rd (semXIR I fillBody s).M rQ=toWord (q + 1):=by
  have hqr : ∀ i,i < regs→i≠q:=fun i hi => by lia
  rw [fillBody,semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=rT) (p:=rP) (by decide) (by decide) hP
    (by lia)
  have z1:=size_sem I (.load rT rP) s
  generalize semXIR I (.load rT rP) s=s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨m1,m2,hM2⟩:=mulK_step I s1 hM1 (d:=rV) (a:=rT) (b:=rH) (by decide) (by decide)
    (by decide) (by decide)
  have z2:=size_sem I (mulK rV rT rH) s1
  generalize semXIR I (mulK rV rT rH) s1=s2 at m1 m2 hM2 z2
  rw [semXIR_seq]
  have hQ2:rd s2.M rQ=toWord q:=by
    rw [m2 _ (by decide) (by decide),l2 _ (by decide),hQ]
  obtain ⟨c1,c2,hM3⟩:=store_sem I s2 hM2 (p:=rQ) (v:=rV) (x:=q) (by decide) (by decide)
    hQ2 hq (by lia) (by lia)
  generalize semXIR I (.store rQ rV) s2=s3 at c1 c2 hM3
  have hP3:rd s3.M rP=toWord p:=by
    rw [c2 _ (hqr _ (by decide)) (by decide),m2 _ (by decide) (by decide),
      l2 _ (by decide),hP]
  have hQ3:rd s3.M rQ=toWord q:=by
    rw [c2 _ (hqr _ (by decide)) (by decide),hQ2]
  obtain ⟨d1,d2,d3,-⟩:=add2_step I s3 hM3 (a:=rP) (b:=rQ) (by decide) (by decide)
    (by decide) (by decide) (by decide) hP3 hQ3
  refine ⟨?_,fun i hi hiq => ?_,d1,d2⟩
  · rw [rdK_eq (d3 _ (Ne.symm (hqr _ (by decide))) (Ne.symm (hqr _ (by decide)))),rdK_eq c1,m1,
      rdK_eq l1,rdK_eq (l2 _ (by decide))]
  · have hr : ∀ r,r < regs→ r≠i:=fun r hr => by lia
    rw [d3 _ (hr _ (by decide)).symm (hr _ (by decide)).symm,c2 _ hiq (hr _ (by decide)).symm,
      m2 _ (Or.inr (by simp [regs] at hi; lia)) (hr _ (by decide)).symm,l2 _ (hr _ (by decide)).symm]
theorem fillIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {v tabB:ℕ} (hv:v < 9)
    (hT:regs≤tabB) (hTe:tabB + 512≤s.M.size) (hT2:tabB + 512 < 2 ^ 64) :
    (∀ x < 2 ^ v,rdK (semXIR I (fillIR v tabB) s).M (tabB + 2 ^ v + x) =
      rdK s.M (tabB + x) * rdK s.M rH) ∧
    (∀ i,regs≤ i→(i < tabB + 2 ^ v∨tabB + 2 ^ v + 2 ^ v≤ i) →
      rd (semXIR I (fillIR v tabB) s).M i=rd s.M i) ∧
    Inv (semXIR I (fillIR v tabB) s).M:=by
  have hs:=hM.1
  have hv2:2 ^ v≤256:=by
    calc 2 ^ v≤2 ^ 8:=Nat.pow_le_pow_right (by norm_num) (by lia)
      _=256:=by norm_num
  have hv1:1≤2 ^ v:=Nat.one_le_two_pow
  simp only [regs] at hs hT
  rw [fillIR,semXIR_seq]
  set B:XIR := .blk [.const rP (toWord tabB),.const rQ (toWord (tabB + 2 ^ v)),
    .const rCn (toWord (2 ^ v))]
  have hM0:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rP,rQ,rCn]) hM
  have z0:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have v0:rd (semXIR I B s).M rP=toWord tabB∧rd (semXIR I B s).M rQ=toWord (tabB + 2 ^ v) ∧
      rd (semXIR I B s).M rCn=toWord (2 ^ v)∧rd (semXIR I B s).M rH=rd s.M rH:=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,rP,rQ,rCn]; omega)) only [rd_set_self,rd_set_ne]
  have k0 : ∀ i,regs≤ i→ rd (semXIR I B s).M i=rd s.M i:=fun i hi =>
    hframeK I B s (by simp +decide [B,LoK,Prim.dst,rP,rQ,rCn,regs]) i hi
  generalize semXIR I B s=s0 at hM0 z0 v0 k0
  let P:ℕ→Mem→Prop:=fun j M => M.size=s.M.size∧rd M rP=toWord (tabB + j) ∧
    rd M rQ=toWord (tabB + 2 ^ v + j)∧rd M rH=rd s.M rH ∧
    (∀ x < j,rdK M (tabB + 2 ^ v + x)=rdK s.M (tabB + x) * rdK s.M rH) ∧
    (∀ i,regs≤ i→(i < tabB + 2 ^ v∨tabB + 2 ^ v + j≤ i)→ rd M i=rd s.M i)
  have hfin:=loopK_inv I fillBody (wf_stage 0 v).2.2.2.2.2 P s0 hM0 (c:=rC) (n:=rCn)
    (K:=2 ^ v) (by decide) (by decide) (by decide) v0.2.2.1 (by lia)
    (fun j M M' hag hz ⟨p0,p1,p2,p3,p4,p5⟩ => by
      have hr : ∀ i,regs≤ i→ rd M' i=rd M i:=fun i hi =>
        hag _ (by simp [rC,regs] at *; lia) (by simp [cTmp,regs] at *; lia)
      refine ⟨hz.trans p0,by rw [hag _ (by decide) (by decide),p1],by rw [hag _ (by decide) (by decide),p2],
        by rw [hag _ (by decide) (by decide),p3],fun x hx => ?_,fun i hi h => by rw [hr i hi,p5 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; lia)),p4 x hx])
    ⟨z0,by rw [v0.1,Nat.add_zero],by rw [v0.2.1,Nat.add_zero],v0.2.2.2,
      fun x hx => absurd hx (by lia),fun i hi _ => k0 i hi⟩
    (fun j s' hj hM' ⟨p0,p1,p2,p3,p4,p5⟩ => by
      obtain ⟨e1,e2,e3,e4⟩:=fillBody_sem I s' hM' p1 p2 (by lia) (by simp only [regs]; lia)
        (by lia) (by lia)
      have hH:rd (semXIR I fillBody s').M rH=rd s.M rH:=by
        rw [frame I fillBody s' (wf_stage 0 v).2.2.2.2.2 hM' rH (by decide) (by unfold fillBody; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p3]
      refine ⟨by rw [size_sem,p0],e3.trans (by rw [Nat.add_assoc]),e4.trans (by rw [Nat.add_assoc]),hH,
        fun x hx => ?_,fun i hi h => ?_⟩
      · by_cases hxj:x=j
        · subst hxj
          rw [e1,rdK_eq (p5 _ (by simp only [regs]; lia) (by lia)),rdK_eq p3]
        · rw [rdK_eq (e2 _ (by simp only [regs]; lia) (by lia)),p4 x (by lia)]
      · rw [e2 _ hi (by lia),p5 i hi (by lia)])
  refine ⟨fun x hx => hfin.1.2.2.2.2.1 x hx,fun i hi h => hfin.1.2.2.2.2.2 i hi h,hfin.2⟩
theorem nov_zero:nov 0=1:=by simp [nov,Lvm.Nb.novelX,Lvm.Nb.bitProd,Lvm.Nb.bitSel]
theorem stage_sem (I:Array Word) (s:St) (hM:Inv s.M) {v tabB:ℕ} (hv:v < 9)
    (hT:regs≤tabB) (hTe:tabB + 512≤s.M.size) (hT2:tabB + 512 < 2 ^ 64)
    (htab : ∀ x < 2 ^ v,rdK s.M (tabB + x)=(nov x).eval (rdK s.M rY)) :
    (∀ x < 2 ^ (v + 1),rdK (semXIR I (stage tabB v) s).M (tabB + x)=(nov x).eval (rdK s.M rY)) ∧
    (∀ i,regs≤ i→(i < tabB∨tabB + 512≤ i)→ rd (semXIR I (stage tabB v) s).M i=rd s.M i) ∧
    rd (semXIR I (stage tabB v) s).M rY=rd s.M rY∧Inv (semXIR I (stage tabB v) s).M:=by
  have hv2:2 ^ v≤256:=by
    calc 2 ^ v≤2 ^ 8:=Nat.pow_le_pow_right (by norm_num) (by omega)
      _=256:=by norm_num
  rw [stage,semXIR_seq]
  have w1:=wIR_sem I s hM (v:=v) (by omega)
  have w2 : ∀ i,regs≤ i→ rd (semXIR I (wIR v) s).M i=rd s.M i:=hframeK I _ s (lok_wIR v)
  have w3:rd (semXIR I (wIR v) s).M rY=rd s.M rY :=
    frame I (wIR v) s (wf_stage tabB v).1 hM rY (by decide) (by unfold wIR wBody; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega)))
  have hM1:=inv_sem I (wf_stage tabB v).1 hM
  have z1:=size_sem I (wIR v) s
  generalize semXIR I (wIR v) s=s1 at w1 w2 w3 hM1 z1
  obtain ⟨f1,f2,hM2⟩:=fillIR_sem I s1 hM1 hv hT (by omega) hT2
  have f3:rd (semXIR I (fillIR v tabB) s1).M rY=rd s1.M rY :=
    frame I (fillIR v tabB) s1 (wf_stage tabB v).2 hM1 rY (by decide) (by unfold fillIR fillBody; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega)))
  refine ⟨fun x hx => ?_,fun i hi h => ?_,f3.trans w3,hM2⟩
  · by_cases hxv:x < 2 ^ v
    · rw [rdK_eq (f2 _ (by omega) (by omega)),rdK_eq (w2 _ (by omega)),htab x hxv]
    · obtain ⟨x',rfl⟩ : ∃ x',x=2 ^ v + x':=⟨x - 2 ^ v,by omega⟩
      rw [pow_succ] at hx
      rw [← Nat.add_assoc,f1 x' (by omega),w1,rdK_eq (w2 _ (by omega)),htab x' (by omega),
        show nov (2 ^ v + x')=_ from Lvm.Nb.novelX_two_pow_add _ (by omega:x' < 2 ^ v),eval_mul]
  · rw [f2 i hi (by omega),w2 i hi]
theorem stages_sem (I:Array Word) (s:St) (hM:Inv s.M) {tabB:ℕ}
    (hT:regs≤tabB) (hTe:tabB + 512≤s.M.size) (hT2:tabB + 512 < 2 ^ 64)
    (h0:rdK s.M tabB=1) : ∀ v≤9,
    (∀ x < 2 ^ v,rdK (semXIR I (stages tabB v) s).M (tabB + x)=(nov x).eval (rdK s.M rY)) ∧
    (∀ i,regs≤ i→(i < tabB∨tabB + 512≤ i)→ rd (semXIR I (stages tabB v) s).M i=rd s.M i) ∧
    rd (semXIR I (stages tabB v) s).M rY=rd s.M rY∧Inv (semXIR I (stages tabB v) s).M
  | 0,_ => ⟨fun x hx => by
      obtain rfl:x=0:=by simpa using hx
      simp only [stages,sem_blk',runPrims_nil,Nat.add_zero,h0,nov_zero,eval_one],
      fun _ _ _ => rfl,rfl,hM⟩
  | v + 1,hv => by
    obtain ⟨a1,a2,a3,hM1⟩:=stages_sem I s hM hT hTe hT2 h0 v (by lia)
    rw [stages,semXIR_seq]
    have z1:=size_sem I (stages tabB v) s
    obtain ⟨b1,b2,b3,hM2⟩:=stage_sem I (semXIR I (stages tabB v) s) hM1 (v:=v) (tabB:=tabB)
      (by lia) hT (by lia) hT2 (fun x hx => by rw [a1 x hx,rdK_eq a3])
    refine ⟨fun x hx => by rw [b1 x hx,rdK_eq a3],fun i hi h => by rw [b2 i hi h,a2 i hi h],
      b3.trans a3,hM2⟩
theorem tabIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {tabB:ℕ}
    (hT:regs≤tabB) (hTe:tabB + 512≤s.M.size) (hT2:tabB + 512 < 2 ^ 64) :
    (∀ x < 512,rdK (semXIR I (tabIR tabB) s).M (tabB + x)=(nov x).eval (rdK s.M rY)) ∧
    (∀ i,regs≤ i→(i < tabB∨tabB + 512≤ i)→ rd (semXIR I (tabIR tabB) s).M i=rd s.M i) ∧
    Inv (semXIR I (tabIR tabB) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  rw [tabIR,semXIR_seq]
  set B:XIR := .blk [.const rV 1,.const rQ (toWord tabB)]
  have hM0:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rV,rQ]) hM
  have z0:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have v0:rd (semXIR I B s).M rV=1∧rd (semXIR I B s).M rQ=toWord tabB ∧
      rd (semXIR I B s).M rY=rd s.M rY:=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,rV,rQ]; omega)) only [rd_set_self,rd_set_ne]
  have k0 : ∀ i,regs≤ i→ rd (semXIR I B s).M i=rd s.M i:=fun i hi =>
    hframeK I B s (by simp +decide [B,LoK,Prim.dst,rV,rQ,regs]) i hi
  generalize semXIR I B s=s0 at hM0 z0 v0 k0
  rw [semXIR_seq]
  obtain ⟨c1,c2,hM1⟩:=store_sem I s0 hM0 (p:=rQ) (v:=rV) (x:=tabB) (by decide) (by decide)
    v0.2.1 hT (by lia) (by lia)
  have z1:=size_sem I (.store rQ rV) s0
  generalize semXIR I (.store rQ rV) s0=s1 at c1 c2 hM1 z1
  obtain ⟨a1,a2,a3,hM2⟩:=stages_sem I s1 hM1 hT (by lia) hT2 (by rw [rdK,c1,v0.1]; rfl) 9
    (le_refl _)
  have hY:rdK s1.M rY=rdK s.M rY:=rdK_eq ((c2 _ (by simp [regs] at hT; simp [rY]; lia)
    (by decide)).trans v0.2.2)
  refine ⟨fun x hx => by rw [a1 x (by norm_num; lia),hY],fun i hi h => ?_,hM2⟩
  rw [a2 i hi h,c2 i (by lia) (by simp [regs,cTmp] at *; lia),k0 i hi]
theorem add3_step (I:Array Word) (s:St) (hM:Inv s.M) {j p d:ℕ}
    (hJ:rd s.M rJ=toWord j) (hP:rd s.M rP=toWord p) (hD:rd s.M rD=toWord d) :
    rd (semXIR I (.blk [.op .add rJ rJ cOne,.op .add rP rP cOne,.op .add rD rD cOne]) s).M rJ =
      toWord (j + 1) ∧
    rd (semXIR I (.blk [.op .add rJ rJ cOne,.op .add rP rP cOne,.op .add rD rD cOne]) s).M rP =
      toWord (p + 1) ∧
    rd (semXIR I (.blk [.op .add rJ rJ cOne,.op .add rP rP cOne,.op .add rD rD cOne]) s).M rD =
      toWord (d + 1) ∧
    (∀ i,i≠rJ→i≠rP→i≠rD →
      rd (semXIR I (.blk [.op .add rJ rJ cOne,.op .add rP rP cOne,.op .add rD rD cOne]) s).M i =
        rd s.M i):=by
  have hs:=hM.1
  have h1:=one_word s hM
  simp only [regs] at hs
  refine ⟨?_,?_,?_,fun i h1 h2 h3 => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; lia)⟩ <;>
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,rJ,rP,rD]; omega)) only [rd_set_self,rd_set_ne,hJ,hP,hD,h1,add_toWord]
theorem tail_sem (I:Array Word) (s:St) (hM:Inv s.M) {j p d:ℕ}
    (hJ:rd s.M rJ=toWord j) (hP:rd s.M rP=toWord p) (hD:rd s.M rD=toWord d)
    (hd:regs≤d) (hd2:d < 2 ^ 64) (hds:d < s.M.size) :
    let T:XIR := .seq (.store rD rV) (.blk [.op .add rJ rJ cOne,.op .add rP rP cOne,.op .add rD rD cOne])
    rd (semXIR I T s).M d=rd s.M rV∧rd (semXIR I T s).M rJ=toWord (j + 1) ∧
    rd (semXIR I T s).M rP=toWord (p + 1)∧rd (semXIR I T s).M rD=toWord (d + 1) ∧
    (∀ i,regs≤ i→i≠d→ rd (semXIR I T s).M i=rd s.M i):=by
  intro T
  have hr : ∀ r,r < regs→ r≠d:=fun r hr => by lia
  simp only [T]
  rw [semXIR_seq]
  obtain ⟨c1,c2,hM1⟩:=store_sem I s hM (p:=rD) (v:=rV) (x:=d) (by decide) (by decide)
    hD hd hd2 hds
  generalize semXIR I (.store rD rV) s=s1 at c1 c2 hM1
  have e : ∀ r,r < regs→ r≠cTmp→ rd s1.M r=rd s.M r:=fun r h1 h2 => c2 r (hr r h1) h2
  obtain ⟨a1,a2,a3,a4⟩:=add3_step I s1 hM1 (j:=j) (p:=p) (d:=d)
    (by rw [e _ (by decide) (by decide),hJ]) (by rw [e _ (by decide) (by decide),hP])
    (by rw [e _ (by decide) (by decide),hD])
  have hd' : ∀ r,r < regs→d≠r:=fun r h => (hr r h).symm
  refine ⟨by rw [a4 _ (hd' _ (by decide)) (hd' _ (by decide)) (hd' _ (by decide)),c1],a1,a2,a3,
    fun i hi hid => ?_⟩
  have hi' : ∀ r,r < regs→i≠r:=fun r h => by lia
  rw [a4 _ (hi' _ (by decide)) (hi' _ (by decide)) (hi' _ (by decide)),c2 i hid (hi' _ (by decide))]
theorem bW_ne (b:Bool) (h:b=true):bW b≠0:=by subst h; decide
structure Mid (s s2:St) (j p d:ℕ):Prop where
  inv:Inv s2.M
  size:s2.M.size=s.M.size
  j:rd s2.M rJ=toWord j
  p:rd s2.M rP=toWord p
  d:rd s2.M rD=toWord d
  heap : ∀ i,regs≤ i→ rd s2.M i=rd s.M i
theorem body1_sem (I:Array Word) (s:St) (hM:Inv s.M) {j p d δ Θ:ℕ}
    (hJ:rd s.M rJ=toWord j) (hP:rd s.M rP=toWord p) (hD:rd s.M rD=toWord d)
    (hδ:rd s.M rDelta=toWord δ) (hΘ:rd s.M rTh=toWord Θ)
    (hj:j + δ < 2 ^ 64) (hΘ2:Θ < 2 ^ 64) (hp:p < 2 ^ 64) (hpr:regs≤p)
    (hd:regs≤d) (hd2:d + 1 < 2 ^ 64) (hds:d < s.M.size) :
    rdK (semXIR I body1 s).M d=(if j + δ < Θ then rdK s.M rE * rdK s.M p else 0) ∧
    rd (semXIR I body1 s).M rJ=toWord (j + 1) ∧
    rd (semXIR I body1 s).M rP=toWord (p + 1)∧rd (semXIR I body1 s).M rD=toWord (d + 1) ∧
    (∀ i,regs≤ i→i≠d→ rd (semXIR I body1 s).M i=rd s.M i):=by
  have hs:=hM.1
  simp only [regs] at hs
  rw [body1,semXIR_seq]
  set B:XIR := .blk [.op .add rT rJ rDelta,.op .ltu rF rT rTh]
  have hM1:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rT,rF]) hM
  have z1:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have f1:rd (semXIR I B s).M rF=bW (decide (j + δ < Θ)):=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,rT,rF]; omega)) only [rd_set_self,rd_set_ne,hJ,hδ,hΘ,add_toWord]
    exact ltW_toWord hj hΘ2
  have k1 : ∀ i,i≠rT→i≠rF→ rd (semXIR I B s).M i=rd s.M i:=fun i h1 h2 =>
    rd_blk_of_not_dst I _ s (by simp [Prim.dst,B]; lia)
  generalize semXIR I B s=s1 at hM1 z1 f1 k1
  rw [semXIR_seq]
  have hmid:Mid s (semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1)
      j p d∧rdK (semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1).M rV =
        (if j + δ < Θ then rdK s.M rE * rdK s.M p else 0):=by
    by_cases h:j + δ < Θ
    · have hne:rd s1.M rF≠0:=by rw [f1]; exact bW_ne _ (by simpa using h)
      rw [show semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1 =
        semXIR I (.seq (.load rT rP) (mulK rV rE rT)) s1 from if_neg hne,semXIR_seq,if_pos h]
      obtain ⟨l1,l2,hM2⟩:=load_sem I s1 hM1 (d:=rT) (p:=rP) (by decide) (by decide)
        (by rw [k1 _ (by decide) (by decide),hP]) hp
      have z2:=size_sem I (.load rT rP) s1
      generalize semXIR I (.load rT rP) s1=s2 at l1 l2 hM2 z2
      obtain ⟨m1,m2,hM3⟩:=mulK_step I s2 hM2 (d:=rV) (a:=rE) (b:=rT) (by decide) (by decide)
        (by decide) (by decide)
      have e : ∀ i,(i < 5∨9≤ i)→i≠rV→i≠rT→i≠rF →
          rd (semXIR I (mulK rV rE rT) s2).M i=rd s.M i:=fun i a b c d =>
        by rw [m2 i a b,l2 i c,k1 i c d]
      refine ⟨⟨hM3,by rw [size_sem,z2,z1],by rw [e _ (by decide) (by decide) (by decide) (by decide),hJ],
        by rw [e _ (by decide) (by decide) (by decide) (by decide),hP],
        by rw [e _ (by decide) (by decide) (by decide) (by decide),hD],
        fun i hi => e i (Or.inr (by simp [regs] at hi; lia)) (by simp [rV,regs] at *; lia)
          (by simp [rT,regs] at *; lia) (by simp [rF,regs] at *; lia)⟩,?_⟩
      rw [m1,rdK_eq (l2 _ (by decide)),rdK_eq (k1 _ (by decide) (by decide)),rdK_eq l1,
        rdK_eq (k1 p (by simp [rT,regs] at *; lia) (by simp [rF,regs] at *; lia))]
    · have he:rd s1.M rF=0:=by rw [f1]; simp [h,bW]
      rw [show semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1 =
        semXIR I (.blk [.const rV 0]) s1 from if_pos he,if_neg h]
      have e : ∀ i,i≠rV→i≠rT→i≠rF→ rd (semXIR I (.blk [.const rV 0]) s1).M i=rd s.M i :=
        fun i a b c => by rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; lia),k1 i b c]
      refine ⟨⟨inv_sem I (P := .blk [.const rV 0]) (by simp +decide [WF,Prim.dst,rV]) hM1,
        by rw [size_sem,z1],by rw [e _ (by decide) (by decide) (by decide),hJ],
        by rw [e _ (by decide) (by decide) (by decide),hP],
        by rw [e _ (by decide) (by decide) (by decide),hD],
        fun i hi => e i (by simp [rV,regs] at *; lia) (by simp [rT,regs] at *; lia)
          (by simp [rF,regs] at *; lia)⟩,?_⟩
      rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run,rdK]
      rw [rd_set_self (by simp [rV]; lia)]; rfl
  obtain ⟨⟨i1,i2,i3,i4,i5,i6⟩,hv⟩:=hmid
  generalize semXIR I (.ite rF (.seq (.load rT rP) (mulK rV rE rT)) (.blk [.const rV 0])) s1=s2
    at i1 i2 i3 i4 i5 i6 hv
  obtain ⟨t1,t2,t3,t4,t5⟩:=tail_sem I s2 i1 i3 i4 i5 hd (by lia) (by lia)
  refine ⟨by rw [rdK_eq t1,hv],t2,t3,t4,fun i hi hid => by rw [t5 i hi hid,i6 i hi]⟩
theorem body2_sem (I:Array Word) (s:St) (hM:Inv s.M) {j p d δ:ℕ}
    (hJ:rd s.M rJ=toWord j) (hP:rd s.M rP=toWord p) (hD:rd s.M rD=toWord d)
    (hδ:rd s.M rDelta=toWord δ) (hj:j < 2 ^ 64) (hδ2:δ < 2 ^ 64) (hp:p < 2 ^ 64)
    (hpr:regs≤p) (hd:regs≤d) (hd2:d + 1 < 2 ^ 64) (hds:d < s.M.size) :
    rdK (semXIR I body2 s).M d=(if j < δ then rdK s.M p else 0) ∧
    rd (semXIR I body2 s).M rJ=toWord (j + 1) ∧
    rd (semXIR I body2 s).M rP=toWord (p + 1)∧rd (semXIR I body2 s).M rD=toWord (d + 1) ∧
    (∀ i,regs≤ i→i≠d→ rd (semXIR I body2 s).M i=rd s.M i):=by
  have hs:=hM.1
  simp only [regs] at hs
  rw [body2,semXIR_seq]
  set B:XIR := .blk [.op .ltu rF rJ rDelta]
  have hM1:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rF]) hM
  have z1:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have f1:rd (semXIR I B s).M rF=bW (decide (j < δ)):=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,rF]; omega)) only [rd_set_self,hJ,hδ]
    exact ltW_toWord hj hδ2
  have k1 : ∀ i,i≠rF→ rd (semXIR I B s).M i=rd s.M i:=fun i h1 =>
    rd_blk_of_not_dst I _ s (by simp [Prim.dst,B]; lia)
  generalize semXIR I B s=s1 at hM1 z1 f1 k1
  rw [semXIR_seq]
  have hmid:Mid s (semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1) j p d ∧
      rdK (semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1).M rV =
        (if j < δ then rdK s.M p else 0):=by
    by_cases h:j < δ
    · have hne:rd s1.M rF≠0:=by rw [f1]; exact bW_ne _ (by simpa using h)
      rw [show semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1 =
        semXIR I (.load rV rP) s1 from if_neg hne,if_pos h]
      obtain ⟨l1,l2,hM2⟩:=load_sem I s1 hM1 (d:=rV) (p:=rP) (by decide) (by decide)
        (by rw [k1 _ (by decide),hP]) hp
      have e : ∀ i,i≠rV→i≠rF→ rd (semXIR I (.load rV rP) s1).M i=rd s.M i :=
        fun i a b => by rw [l2 i a,k1 i b]
      refine ⟨⟨hM2,by rw [size_sem,z1],by rw [e _ (by decide) (by decide),hJ],
        by rw [e _ (by decide) (by decide),hP],by rw [e _ (by decide) (by decide),hD],
        fun i hi => e i (by simp [rV,regs] at *; lia) (by simp [rF,regs] at *; lia)⟩,?_⟩
      rw [rdK_eq l1,rdK_eq (k1 p (by simp [rF,regs] at *; lia))]
    · have he:rd s1.M rF=0:=by rw [f1]; simp [h,bW]
      rw [show semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1 =
        semXIR I (.blk [.const rV 0]) s1 from if_pos he,if_neg h]
      have e : ∀ i,i≠rV→i≠rF→ rd (semXIR I (.blk [.const rV 0]) s1).M i=rd s.M i :=
        fun i a c => by rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; lia),k1 i c]
      refine ⟨⟨inv_sem I (P := .blk [.const rV 0]) (by simp +decide [WF,Prim.dst,rV]) hM1,
        by rw [size_sem,z1],by rw [e _ (by decide) (by decide),hJ],
        by rw [e _ (by decide) (by decide),hP],by rw [e _ (by decide) (by decide),hD],
        fun i hi => e i (by simp [rV,regs] at *; lia) (by simp [rF,regs] at *; lia)⟩,?_⟩
      rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run,rdK]
      rw [rd_set_self (by simp [rV]; lia)]; rfl
  obtain ⟨⟨i1,i2,i3,i4,i5,i6⟩,hv⟩:=hmid
  generalize semXIR I (.ite rF (.load rV rP) (.blk [.const rV 0])) s1=s2 at i1 i2 i3 i4 i5 i6 hv
  obtain ⟨t1,t2,t3,t4,t5⟩:=tail_sem I s2 i1 i3 i4 i5 hd (by lia) (by lia)
  refine ⟨by rw [rdK_eq t1,hv],t2,t3,t4,fun i hi hid => by rw [t5 i hi hid,i6 i hi]⟩
theorem body3_sem (I:Array Word) (s:St) (hM:Inv s.M) {p d Θ:ℕ}
    (hP:rd s.M rP=toWord p) (hD:rd s.M rD=toWord d) (hΘ:rd s.M rTh=toWord Θ)
    (hp:p + Θ < 2 ^ 64) (hd:regs≤d) (hd2:d + 1 < 2 ^ 64) (hds:d < s.M.size) :
    rdK (semXIR I body3 s).M d=rdK s.M rE * rdK s.M p ∧
    rd (semXIR I body3 s).M rP=toWord (p + Θ)∧rd (semXIR I body3 s).M rD=toWord (d + 1) ∧
    (∀ i,regs≤ i→i≠d→ rd (semXIR I body3 s).M i=rd s.M i):=by
  have hs:=hM.1
  have hr : ∀ r,r < regs→ r≠d:=fun r hr => by lia
  simp only [regs] at hs
  rw [body3,semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=rT) (p:=rP) (by decide) (by decide) hP (by lia)
  have z1:=size_sem I (.load rT rP) s
  generalize semXIR I (.load rT rP) s=s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨m1,m2,hM2⟩:=mulK_step I s1 hM1 (d:=rV) (a:=rE) (b:=rT) (by decide) (by decide)
    (by decide) (by decide)
  have z2:=size_sem I (mulK rV rE rT) s1
  generalize semXIR I (mulK rV rE rT) s1=s2 at m1 m2 hM2 z2
  have e2 : ∀ i,(i < 5∨9≤ i)→i≠rV→i≠rT→ rd s2.M i=rd s.M i:=fun i a b c => by
    rw [m2 i a b,l2 i c]
  rw [semXIR_seq]
  obtain ⟨c1,c2,hM3⟩:=store_sem I s2 hM2 (p:=rD) (v:=rV) (x:=d) (by decide) (by decide)
    (by rw [e2 _ (by decide) (by decide) (by decide),hD]) hd (by lia) (by lia)
  generalize semXIR I (.store rD rV) s2=s3 at c1 c2 hM3
  have e3 : ∀ r,r < regs→ r≠cTmp→ r≠rV→ r≠rT→(r < 5∨9≤r)→ rd s3.M r=rd s.M r :=
    fun r h1 h2 h3 h4 h5 => by rw [c2 r (hr r h1) h2,e2 r h5 h3 h4]
  have h1:=one_word s3 hM3
  have h1s:=one_word s hM
  set B:XIR := .blk [.op .add rP rP rTh,.op .add rD rD cOne]
  have b1:rd (semXIR I B s3).M rP=toWord (p + Θ)∧rd (semXIR I B s3).M rD=toWord (d + 1):=by
    have z3:=hM3.1; simp only [regs] at z3
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    have:=e3 rP (by decide) (by decide) (by decide) (by decide) (by decide)
    have:=e3 rD (by decide) (by decide) (by decide) (by decide) (by decide)
    have:=e3 rTh (by decide) (by decide) (by decide) (by decide) (by decide)
    constructor <;>
    simp (disch:=first | decide | (simp only [size_set,rP,rD]; omega)) only [rd_set_self,rd_set_ne, *,add_toWord]
  have b2 : ∀ i,i≠rP→i≠rD→ rd (semXIR I B s3).M i=rd s3.M i:=fun i a b =>
    rd_blk_of_not_dst I _ s3 (by simp [Prim.dst,B]; lia)
  refine ⟨?_,b1.1,b1.2,fun i hi hid => ?_⟩
  · rw [rdK_eq (b2 _ (hr _ (by decide)).symm (hr _ (by decide)).symm),rdK_eq c1,m1,
      rdK_eq (l2 _ (by decide)),rdK_eq l1]
  · have hi' : ∀ r,r < regs→i≠r:=fun r h => by lia
    rw [b2 _ (hi' _ (by decide)) (hi' _ (by decide)),c2 i hid (hi' _ (by decide)),
      e2 i (Or.inr (by simp [regs] at hi; lia)) (hi' _ (by decide)) (hi' _ (by decide))]
theorem wf_body1:WF body1:=(wf_nodeIR 0 0 0 0 0).2.2.2.1.2.2.2.2
theorem wf_body2:WF body2:=(wf_nodeIR 0 0 0 0 0).2.2.2.2.1.2.2.2.2
theorem wf_body3:WF body3:=(wf_nodeIR 0 0 0 0 0).2.2.2.2.2.1.2.2.2.2
theorem seg1_sem (I:Array Word) (s:St) (hM:Inv s.M) {d2 tabB b δ Θ:ℕ}
    (hD:rd s.M rD=toWord b) (hδ:rd s.M rDelta=toWord δ) (hΘ:rd s.M rTh=toWord Θ)
    (hδ2:δ < 2 ^ 9) (hΘ2:Θ≤2 ^ 12) (hd2:d2 < 2 ^ 9)
    (hb:regs≤b) (hbe:b + d2 + 1≤s.M.size) (hb2:b + d2 + 2 < 2 ^ 64)
    (hT:regs≤tabB) (hT2:tabB + 512 < 2 ^ 64) (hdis:b + d2 + 1≤tabB∨tabB + 512≤b) :
    (∀ j≤d2,rdK (semXIR I (seg1 d2 tabB) s).M (b + j) =
      if j + δ < Θ then rdK s.M rE * rdK s.M (tabB + j) else 0) ∧
    (∀ i,regs≤ i→(i < b∨b + d2 + 1≤ i)→ rd (semXIR I (seg1 d2 tabB) s).M i=rd s.M i) ∧
    rd (semXIR I (seg1 d2 tabB) s).M rD=toWord (b + d2 + 1) ∧
    Inv (semXIR I (seg1 d2 tabB) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs hb hT
  rw [seg1,semXIR_seq]
  set B:XIR := .blk [.const rJ 0,.const rP (toWord tabB),.const rCn (toWord (d2 + 1))]
  have hM0:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rJ,rP,rCn]) hM
  have z0:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have v0:rd (semXIR I B s).M rJ=toWord 0∧rd (semXIR I B s).M rP=toWord tabB ∧
      rd (semXIR I B s).M rCn=toWord (d2 + 1):=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,rJ,rP,rCn]; omega)) only [rd_set_self,rd_set_ne]
    rfl
  have k0 : ∀ i,i≠rJ→i≠rP→i≠rCn→ rd (semXIR I B s).M i=rd s.M i:=fun i a b c =>
    rd_blk_of_not_dst I _ s (by simp [B,Prim.dst]; lia)
  generalize semXIR I B s=s0 at hM0 z0 v0 k0
  let P:ℕ→Mem→Prop:=fun j M => M.size=s.M.size∧rd M rJ=toWord j ∧
    rd M rP=toWord (tabB + j)∧rd M rD=toWord (b + j)∧rd M rE=rd s.M rE ∧
    rd M rDelta=toWord δ∧rd M rTh=toWord Θ ∧
    (∀ x < j,rdK M (b + x)=if x + δ < Θ then rdK s.M rE * rdK s.M (tabB + x) else 0) ∧
    (∀ i,regs≤ i→(i < b∨b + j≤ i)→ rd M i=rd s.M i)
  have hfin:=loopK_inv I body1 wf_body1 P s0 hM0 (c:=rC) (n:=rCn)
    (K:=d2 + 1) (by decide) (by decide) (by decide) v0.2.2 (by lia)
    (fun j M M' hag hz ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8⟩ => by
      have hr : ∀ i,regs≤ i→ rd M' i=rd M i:=fun i hi =>
        hag _ (by simp [rC,regs] at *; lia) (by simp [cTmp,regs] at *; lia)
      refine ⟨hz.trans p0,by rw [hag _ (by decide) (by decide),p1],
        by rw [hag _ (by decide) (by decide),p2],by rw [hag _ (by decide) (by decide),p3],
        by rw [hag _ (by decide) (by decide),p4],by rw [hag _ (by decide) (by decide),p5],
        by rw [hag _ (by decide) (by decide),p6],fun x hx => ?_,
        fun i hi h => by rw [hr i hi,p8 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; lia)),p7 x hx])
    ⟨z0,v0.1,by rw [v0.2.1,Nat.add_zero],by rw [k0 _ (by decide) (by decide) (by decide),hD,Nat.add_zero],
      k0 _ (by decide) (by decide) (by decide),by rw [k0 _ (by decide) (by decide) (by decide),hδ],
      by rw [k0 _ (by decide) (by decide) (by decide),hΘ],fun x hx => absurd hx (by lia),
      fun i hi _ => k0 i (by simp [rJ,regs] at *; lia) (by simp [rP,regs] at *; lia)
        (by simp [rCn,regs] at *; lia)⟩
    (fun j s' hj hM' ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8⟩ => by
      obtain ⟨e1,e2,e3,e4,e5⟩:=body1_sem I s' hM' p1 p2 p3 p5 p6 (by lia) (by lia)
        (by lia) (by simp only [regs]; lia) (by simp only [regs]; lia) (by lia) (by lia)
      have hw : ∀ r,r < regs → ¬ Writes body1 r→ rd (semXIR I body1 s').M r=rd s'.M r :=
        fun r hr hw => frame I body1 s' wf_body1 hM' r hr hw
      refine ⟨by rw [size_sem,p0],e2,e3.trans (by rw [Nat.add_assoc]),
        e4.trans (by rw [Nat.add_assoc]),
        by rw [hw rE (by decide) (by unfold body1; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p4],
        by rw [hw rDelta (by decide) (by unfold body1; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p5],
        by rw [hw rTh (by decide) (by unfold body1; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p6],fun x hx => ?_,fun i hi h => ?_⟩
      · by_cases hxj:x=j
        · subst hxj
          rw [e1,rdK_eq p4,rdK_eq (p8 _ (by simp only [regs]; lia) (by lia))]
        · rw [rdK_eq (e5 _ (by simp only [regs]; lia) (by lia)),p7 x (by lia)]
      · rw [e5 _ hi (by lia),p8 i hi (by lia)])
  refine ⟨fun j hj => hfin.1.2.2.2.2.2.2.2.1 j (by lia),fun i hi h => hfin.1.2.2.2.2.2.2.2.2 i hi h,
    hfin.1.2.2.2.1.trans (by rw [Nat.add_assoc]),hfin.2⟩
theorem seg2_sem (I:Array Word) (s:St) (hM:Inv s.M) {dD tabB b δ:ℕ}
    (hD:rd s.M rD=toWord b) (hδ:rd s.M rDelta=toWord δ)
    (hδ2:δ < 2 ^ 9) (hdD:dD < 2 ^ 9)
    (hb:regs≤b) (hbe:b + dD≤s.M.size) (hb2:b + dD + 1 < 2 ^ 64)
    (hT:regs≤tabB) (hT2:tabB + 512 < 2 ^ 64) (hdis:b + dD≤tabB∨tabB + 512≤b) :
    (∀ j < dD,rdK (semXIR I (seg2 dD tabB) s).M (b + j) =
      if j < δ then rdK s.M (tabB + j) else 0) ∧
    (∀ i,regs≤ i→(i < b∨b + dD≤ i)→ rd (semXIR I (seg2 dD tabB) s).M i=rd s.M i) ∧
    rd (semXIR I (seg2 dD tabB) s).M rD=toWord (b + dD) ∧
    Inv (semXIR I (seg2 dD tabB) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs hb hT
  rw [seg2,semXIR_seq]
  set B:XIR := .blk [.const rJ 0,.const rP (toWord tabB),.const rCn (toWord dD)]
  have hM0:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rJ,rP,rCn]) hM
  have z0:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have v0:rd (semXIR I B s).M rJ=toWord 0∧rd (semXIR I B s).M rP=toWord tabB ∧
      rd (semXIR I B s).M rCn=toWord dD:=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,rJ,rP,rCn]; omega)) only [rd_set_self,rd_set_ne]
    rfl
  have k0 : ∀ i,i≠rJ→i≠rP→i≠rCn→ rd (semXIR I B s).M i=rd s.M i:=fun i a b c =>
    rd_blk_of_not_dst I _ s (by simp [B,Prim.dst]; lia)
  generalize semXIR I B s=s0 at hM0 z0 v0 k0
  let P:ℕ→Mem→Prop:=fun j M => M.size=s.M.size∧rd M rJ=toWord j ∧
    rd M rP=toWord (tabB + j)∧rd M rD=toWord (b + j)∧rd M rDelta=toWord δ ∧
    (∀ x < j,rdK M (b + x)=if x < δ then rdK s.M (tabB + x) else 0) ∧
    (∀ i,regs≤ i→(i < b∨b + j≤ i)→ rd M i=rd s.M i)
  have hfin:=loopK_inv I body2 wf_body2 P s0 hM0 (c:=rC) (n:=rCn)
    (K:=dD) (by decide) (by decide) (by decide) v0.2.2 (by lia)
    (fun j M M' hag hz ⟨p0,p1,p2,p3,p5,p7,p8⟩ => by
      have hr : ∀ i,regs≤ i→ rd M' i=rd M i:=fun i hi =>
        hag _ (by simp [rC,regs] at *; lia) (by simp [cTmp,regs] at *; lia)
      refine ⟨hz.trans p0,by rw [hag _ (by decide) (by decide),p1],
        by rw [hag _ (by decide) (by decide),p2],by rw [hag _ (by decide) (by decide),p3],
        by rw [hag _ (by decide) (by decide),p5],fun x hx => ?_,
        fun i hi h => by rw [hr i hi,p8 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; lia)),p7 x hx])
    ⟨z0,v0.1,by rw [v0.2.1,Nat.add_zero],by rw [k0 _ (by decide) (by decide) (by decide),hD,Nat.add_zero],
      by rw [k0 _ (by decide) (by decide) (by decide),hδ],fun x hx => absurd hx (by lia),
      fun i hi _ => k0 i (by simp [rJ,regs] at *; lia) (by simp [rP,regs] at *; lia)
        (by simp [rCn,regs] at *; lia)⟩
    (fun j s' hj hM' ⟨p0,p1,p2,p3,p5,p7,p8⟩ => by
      obtain ⟨e1,e2,e3,e4,e5⟩:=body2_sem I s' hM' p1 p2 p3 p5 (by lia) (by lia)
        (by lia) (by simp only [regs]; lia) (by simp only [regs]; lia) (by lia) (by lia)
      have hw : ∀ r,r < regs → ¬ Writes body2 r→ rd (semXIR I body2 s').M r=rd s'.M r :=
        fun r hr hw => frame I body2 s' wf_body2 hM' r hr hw
      refine ⟨by rw [size_sem,p0],e2,e3.trans (by rw [Nat.add_assoc]),
        e4.trans (by rw [Nat.add_assoc]),
        by rw [hw rDelta (by decide) (by unfold body2; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p5],fun x hx => ?_,fun i hi h => ?_⟩
      · by_cases hxj:x=j
        · subst hxj
          rw [e1,rdK_eq (p8 _ (by simp only [regs]; lia) (by lia))]
        · rw [rdK_eq (e5 _ (by simp only [regs]; lia) (by lia)),p7 x (by lia)]
      · rw [e5 _ hi (by lia),p8 i hi (by lia)])
  refine ⟨fun j hj => hfin.1.2.2.2.2.2.1 j (by lia),fun i hi h => hfin.1.2.2.2.2.2.2 i hi h,
    hfin.1.2.2.2.1,hfin.2⟩
theorem seg3_sem (I:Array Word) (s:St) (hM:Inv s.M) {nC b py Θ:ℕ}
    (hD:rd s.M rD=toWord b) (hPY:rd s.M rPY=toWord py) (hΘ:rd s.M rTh=toWord Θ)
    (hb:regs≤b) (hbe:b + nC≤s.M.size) (hb2:b + nC + 1 < 2 ^ 64)
    (hpy:0 < nC→py + Θ * nC < 2 ^ 64)
    (hY : ∀ c < nC,regs≤py + Θ * c∧(py + Θ * c < b∨b + nC≤py + Θ * c)) :
    (∀ c < nC,rdK (semXIR I (seg3 nC) s).M (b + c)=rdK s.M rE * rdK s.M (py + Θ * c)) ∧
    (∀ i,regs≤ i→(i < b∨b + nC≤ i)→ rd (semXIR I (seg3 nC) s).M i=rd s.M i) ∧
    rd (semXIR I (seg3 nC) s).M rD=toWord (b + nC) ∧
    Inv (semXIR I (seg3 nC) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs hb
  rw [seg3,semXIR_seq]
  set B:XIR := .blk [.op .or rP rPY rPY,.const rCn (toWord nC)]
  have hM0:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rP,rCn]) hM
  have z0:(semXIR I B s).M.size=s.M.size:=size_sem ..
  have v0:rd (semXIR I B s).M rP=toWord py∧rd (semXIR I B s).M rCn=toWord nC:=by
    simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_⟩ <;>
    simp (disch:=first | decide | (simp only [size_set,rP,rCn]; omega)) only [rd_set_self,rd_set_ne,hPY,eval_or,BitVec.or_self]
  have k0 : ∀ i,i≠rP→i≠rCn→ rd (semXIR I B s).M i=rd s.M i:=fun i a b =>
    rd_blk_of_not_dst I _ s (by simp [B,Prim.dst]; lia)
  generalize semXIR I B s=s0 at hM0 z0 v0 k0
  let P:ℕ→Mem→Prop:=fun j M => M.size=s.M.size ∧
    rd M rP=toWord (py + Θ * j)∧rd M rD=toWord (b + j)∧rd M rE=rd s.M rE ∧
    rd M rTh=toWord Θ ∧
    (∀ x < j,rdK M (b + x)=rdK s.M rE * rdK s.M (py + Θ * x)) ∧
    (∀ i,regs≤ i→(i < b∨b + j≤ i)→ rd M i=rd s.M i)
  have hfin:=loopK_inv I body3 wf_body3 P s0 hM0 (c:=rC) (n:=rCn)
    (K:=nC) (by decide) (by decide) (by decide) v0.2 (by lia)
    (fun j M M' hag hz ⟨p0,p2,p3,p4,p6,p7,p8⟩ => by
      have hr : ∀ i,regs≤ i→ rd M' i=rd M i:=fun i hi =>
        hag _ (by simp [rC,regs] at *; lia) (by simp [cTmp,regs] at *; lia)
      refine ⟨hz.trans p0,by rw [hag _ (by decide) (by decide),p2],
        by rw [hag _ (by decide) (by decide),p3],by rw [hag _ (by decide) (by decide),p4],
        by rw [hag _ (by decide) (by decide),p6],fun x hx => ?_,
        fun i hi h => by rw [hr i hi,p8 i hi h]⟩
      rw [rdK_eq (hr _ (by simp only [regs]; lia)),p7 x hx])
    ⟨z0,by rw [v0.1,Nat.mul_zero,Nat.add_zero],by rw [k0 _ (by decide) (by decide),hD,Nat.add_zero],
      k0 _ (by decide) (by decide),by rw [k0 _ (by decide) (by decide),hΘ],
      fun x hx => absurd hx (by lia),
      fun i hi _ => k0 i (by simp [rP,regs] at *; lia) (by simp [rCn,regs] at *; lia)⟩
    (fun j s' hj hM' ⟨p0,p2,p3,p4,p6,p7,p8⟩ => by
      have hmul:Θ * j + Θ≤Θ * nC:=by
        have:=Nat.mul_le_mul_left Θ (show j + 1≤nC by lia); rw [Nat.mul_succ] at this; lia
      have hpy':=hpy (by lia)
      obtain ⟨e1,e3,e4,e5⟩:=body3_sem I s' hM' p2 p3 p6 (by lia)
        (by simp only [regs]; lia) (by lia) (by lia)
      have hw : ∀ r,r < regs → ¬ Writes body3 r→ rd (semXIR I body3 s').M r=rd s'.M r :=
        fun r hr hw => frame I body3 s' wf_body3 hM' r hr hw
      refine ⟨by rw [size_sem,p0],e3.trans (by rw [Nat.mul_succ,Nat.add_assoc]),
        e4.trans (by rw [Nat.add_assoc]),
        by rw [hw rE (by decide) (by unfold body3; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p4],
        by rw [hw rTh (by decide) (by unfold body3; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p6],fun x hx => ?_,fun i hi h => ?_⟩
      · by_cases hxj:x=j
        · subst hxj
          obtain ⟨y1,y2⟩:=hY x hj
          rw [e1,rdK_eq p4,rdK_eq (p8 _ y1 (by lia))]
        · rw [rdK_eq (e5 _ (by simp only [regs]; lia) (by lia)),p7 x (by lia)]
      · rw [e5 _ hi (by lia),p8 i hi (by lia)])
  exact ⟨fun j hj => hfin.1.2.2.2.2.2.1 j hj,fun i hi h => hfin.1.2.2.2.2.2.2 i hi h,
    hfin.1.2.2.1,hfin.2⟩
private theorem avoid_segment {x a b c d:ℕ} (ab:a≤b) (cd:c≤d) (h:x<a∨d≤x) :
    x<b∨c≤x:=h.imp (fun l => l.trans_le ab) (fun r => cd.trans r)
private theorem segment_index {j i n:ℕ} (b:ℕ) (lo:i≤j) (hi:j < i+n) :
    j-i < n ∧ b+i+(j-i)=b+j:=by
  refine ⟨?_,by rw [Nat.add_assoc,Nat.add_sub_of_le lo]⟩
  omega
theorem nodeIR_sem (I:Array Word) (s:St) (hM:Inv s.M) (hsz:2 ^ 34≤s.M.size)
    {Θ d2 dD nC dB mX mY tabB k b:ℕ} {X:ℕ→BF64} {Dk:BF64[X]} {Y:ℕ→ℕ→BF64}
    (hΘs:Θ≤2 ^ 12) (hd2:d2 < 2 ^ 9) (hdD:dD < 2 ^ 9) (hnC:nC≤2 ^ 6)
    (hb:regs≤b) (hbe:b + (d2 + 1 + dD + nC)≤2 ^ 34)
    (hT:regs≤tabB) (hTe:tabB + 512≤2 ^ 34)
    (hdis:b + (d2 + 1 + dD + nC)≤tabB∨tabB + 512≤b)
    (hdB:regs≤dB) (hdB2:dB + dD < 2 ^ 34)
    (hRy : ∀ c < nC,regs≤mY + Θ * c + k∧mY + Θ * c + k < 2 ^ 34 ∧
      (mY + Θ * c + k < b∨b + (d2 + 1 + dD + nC)≤mY + Θ * c + k) ∧
      (mY + Θ * c + k < tabB∨tabB + 512≤mY + Θ * c + k))
    (hD : ∀ j≤dD,rdK s.M (dB + j)=Dk.coeff j) (hDdeg:Dk.natDegree≤dD)
    (hδ:rd s.M rDelta=toWord Dk.natDegree)
    (hX:rdK s.M (mX + k)=X k) (hX2:mX + k < 2 ^ 34)
    (hYm : ∀ c < nC,rdK s.M (mY + Θ * c + k)=Y c k)
    (hPX:rd s.M rPX=toWord (mX + k)) (hPY:rd s.M rPY=toWord (mY + k))
    (hDr:rd s.M rD=toWord b) (hTh:rd s.M rTh=toWord Θ) :
    (∀ j < d2 + 1 + dD + nC,rdK (semXIR I (nodeIR d2 dD nC dB tabB) s).M (b + j) =
      A2f Θ d2 dD X Dk Y k j) ∧
    (∀ i,regs≤ i→(i < b∨b + (d2 + 1 + dD + nC)≤ i)→(i < tabB∨tabB + 512≤ i) →
      rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M i=rd s.M i) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rPX=toWord (mX + k + 1) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rPY=toWord (mY + k + 1) ∧
    rd (semXIR I (nodeIR d2 dD nC dB tabB) s).M rD=toWord (b + (d2 + 1 + dD + nC)) ∧
    Inv (semXIR I (nodeIR d2 dD nC dB tabB) s).M:=by
  have hδ9:=hDdeg.trans_lt hdD
  have ba:b≤b+d2+1:=(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have ac:b+d2+1≤b+d2+1+dD:=Nat.le_add_right _ _
  have ce:b+d2+1+dD≤b+d2+1+dD+nC:=Nat.le_add_right _ _
  have eqc:b+d2+1+dD=b+(d2+1+dD):=by simp only [Nat.add_assoc]
  have eqe:b+d2+1+dD+nC=b+(d2+1+dD+nC):=by simp only [Nat.add_assoc]
  have cb:=ce.trans (Nat.le_of_eq eqe)
  have ab:=ac.trans cb
  have ca:=cb.trans hbe
  have aa:=ac.trans ca
  have extended {x:ℕ} (hx:x≤2^34):x+1<2^64:=
    (Nat.succ_le_succ hx).trans_lt (by decide)
  have tableBound:tabB+512<2^64:=hTe.trans_lt (by decide)
  have hwf:=wf_nodeIR d2 dD nC dB tabB
  rw [nodeIR,semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=rY) (p:=rPX) (by decide) (by decide) hPX
    (by lia)
  have z1:=size_sem I (.load rY rPX) s
  generalize semXIR I (.load rY rPX) s=s1 at l1 l2 hM1 z1
  have hy1:rdK s1.M rY=X k:=by rw [rdK_eq l1,hX]
  have hr1 : ∀ i,regs≤ i→ rd s1.M i=rd s.M i:=fun i hi => l2 i (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi))
  rw [semXIR_seq]
  have e1:=evalIR_sem I s1 hM1 (dD:=dD) (dB:=dB) (Dk:=Dk) hdB (by lia)
    (fun j hj => by rw [rdK_eq (hr1 _ (by lia)),hD j hj]) hDdeg
  rw [hy1] at e1
  have er : ∀ r,r < regs → ¬ Writes (evalIR dD dB) r→ rd (semXIR I (evalIR dD dB) s1).M r=rd s1.M r :=
    fun r hr hw => frame I _ s1 hwf.2.1 hM1 r hr hw
  have eh : ∀ i,regs≤ i→ rd (semXIR I (evalIR dD dB) s1).M i=rd s1.M i :=
    hframeK I _ s1 (lok_evalIR dD dB)
  have hM2:=inv_sem I hwf.2.1 hM1
  have z2:=size_sem I (evalIR dD dB) s1
  have ey:rd (semXIR I (evalIR dD dB) s1).M rY=rd s1.M rY:=er rY (by decide) (by unfold evalIR evalBody; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega)))
  have ex : ∀ r,r=rPX∨r=rPY∨r=rD∨r=rTh∨r=rDelta →
      rd (semXIR I (evalIR dD dB) s1).M r=rd s.M r:=by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;>
      rw [er _ (by decide) (by unfold evalIR evalBody; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),l2 _ (by decide)]
  generalize semXIR I (evalIR dD dB) s1=s2 at e1 er eh hM2 z2 ey ex
  rw [semXIR_seq]
  obtain ⟨t1,t2,hM3⟩:=tabIR_sem I s2 hM2 (tabB:=tabB) hT (by rw [z2,z1];exact hTe.trans hsz) tableBound
  have tr : ∀ r,r < regs → ¬ StW r→ rd (semXIR I (tabIR tabB) s2).M r=rd s2.M r :=
    fun r hr hw => frame I _ s2 hwf.2.2.1 hM2 r hr (fun h => by rw [notw_tabIR hw] at h; exact h)
  have z3:=size_sem I (tabIR tabB) s2
  rw [rdK_eq ey,hy1] at t1
  have te:rdK (semXIR I (tabIR tabB) s2).M rE=Dk.eval (X k):=by
    rw [rdK_eq (tr _ (by decide) (by decide)),e1]
  have tx : ∀ r,r=rPX∨r=rPY∨r=rD∨r=rTh∨r=rDelta →
      rd (semXIR I (tabIR tabB) s2).M r=rd s.M r:=by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> rw [tr _ (by decide) (by decide),ex _ (by simp)]
  generalize semXIR I (tabIR tabB) s2=s3 at t1 t2 hM3 tr z3 te tx
  have h3 : ∀ i,regs≤ i→(i < tabB∨tabB + 512≤ i)→ rd s3.M i=rd s.M i:=fun i hi h =>
    by rw [t2 i hi h,eh i hi,hr1 i hi]
  have hwf1:WF (seg1 d2 tabB):=hwf.2.2.2.1
  have hwf2:WF (seg2 dD tabB):=hwf.2.2.2.2.1
  have hwf3:WF (seg3 nC):=hwf.2.2.2.2.2.1
  rw [semXIR_seq]
  obtain ⟨a1,a2,a3,hM4⟩:=seg1_sem I s3 hM3 (d2:=d2) (tabB:=tabB) (b:=b)
    (δ:=Dk.natDegree) (Θ:=Θ) (by rw [tx _ (by simp),hDr]) (by rw [tx _ (by simp),hδ])
    (by rw [tx _ (by simp),hTh]) hδ9 hΘs hd2 hb
    (by rw [z3,z2,z1];exact aa.trans hsz) (extended aa) hT tableBound
    (hdis.imp (fun h => ab.trans h) id)
  have ar : ∀ r,r < regs → ¬ Writes (seg1 d2 tabB) r→ rd (semXIR I (seg1 d2 tabB) s3).M r=rd s3.M r :=
    fun r hr hw => frame I _ s3 hwf1 hM3 r hr hw
  have z4:=size_sem I (seg1 d2 tabB) s3
  have ae:rdK (semXIR I (seg1 d2 tabB) s3).M rE=Dk.eval (X k):=by
    rw [rdK_eq (ar _ (by decide) (by unfold seg1 body1; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega)))),te]
  have ax : ∀ r,r=rPX∨r=rPY∨r=rTh∨r=rDelta →
      rd (semXIR I (seg1 d2 tabB) s3).M r=rd s.M r:=by
    rintro r (rfl | rfl | rfl | rfl) <;> rw [ar _ (by decide) (by unfold seg1 body1; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),tx _ (by simp)]
  generalize semXIR I (seg1 d2 tabB) s3=s4 at a1 a2 a3 hM4 ar z4 ae ax
  rw [semXIR_seq]
  obtain ⟨b1,b2,b3,hM5⟩:=seg2_sem I s4 hM4 (dD:=dD) (tabB:=tabB) (b:=b + d2 + 1)
    (δ:=Dk.natDegree) a3 (by rw [ax _ (by simp),hδ]) hδ9 hdD (hb.trans ba)
    (by rw [z4,z3,z2,z1];exact ca.trans hsz) (extended ca)
    hT tableBound (hdis.imp (fun h => cb.trans h) (fun h => h.trans ba))
  have br : ∀ r,r < regs → ¬ Writes (seg2 dD tabB) r→ rd (semXIR I (seg2 dD tabB) s4).M r=rd s4.M r :=
    fun r hr hw => frame I _ s4 hwf2 hM4 r hr hw
  have z5:=size_sem I (seg2 dD tabB) s4
  have be:rdK (semXIR I (seg2 dD tabB) s4).M rE=Dk.eval (X k):=by
    rw [rdK_eq (br _ (by decide) (by unfold seg2 body2; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega)))),ae]
  have bx : ∀ r,r=rPX∨r=rPY∨r=rTh →
      rd (semXIR I (seg2 dD tabB) s4).M r=rd s.M r:=by
    rintro r (rfl | rfl | rfl) <;> rw [br _ (by decide) (by unfold seg2 body2; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),ax _ (by simp)]
  generalize semXIR I (seg2 dD tabB) s4=s5 at b1 b2 b3 hM5 br z5 be bx
  have h5 : ∀ i,regs≤ i→(i < b∨b + (d2 + 1 + dD)≤ i)→(i < tabB∨tabB + 512≤ i) →
      rd s5.M i=rd s.M i:=fun i hi h h' => by
    rw [b2 i hi (avoid_segment ba (Nat.le_of_eq eqc) h),
      a2 i hi (avoid_segment le_rfl (ac.trans (Nat.le_of_eq eqc)) h),h3 i hi h']
  rw [semXIR_seq]
  obtain ⟨c1,c2,c3,hM6⟩:=seg3_sem I s5 hM5 (nC:=nC) (b:=b + d2 + 1 + dD) (py:=mY + k)
    (Θ:=Θ) b3 (by rw [bx _ (by simp),hPY]) (by rw [bx _ (by simp),hTh])
    (hb.trans (ba.trans ac)) (by rw [eqe,z5,z4,z3,z2,z1];exact hbe.trans hsz)
    (extended ((Nat.le_of_eq eqe).trans hbe)) (fun hn => by
      obtain ⟨-,y2,-,-⟩:=hRy (nC - 1) (by lia)
      have:Θ * nC=Θ * (nC - 1) + Θ:=by
        rw [← Nat.mul_succ]; congr 1; lia
      have:Θ≤2 ^ 12:=hΘs
      lia)
    (fun c hc => by
      rw [Nat.add_right_comm mY k]
      obtain ⟨y1,-,y3,-⟩:=hRy c hc
      exact ⟨y1,avoid_segment (ba.trans ac) (Nat.le_of_eq eqe) y3⟩)
  have cr : ∀ r,r < regs → ¬ Writes (seg3 nC) r→ rd (semXIR I (seg3 nC) s5).M r=rd s5.M r :=
    fun r hr hw => frame I _ s5 hwf3 hM5 r hr hw
  have cx : ∀ r,r=rPX∨r=rPY→ rd (semXIR I (seg3 nC) s5).M r=rd s.M r:=by
    rintro r (rfl | rfl) <;> rw [cr _ (by decide) (by unfold seg3 body3; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),bx _ (by simp)]
  generalize semXIR I (seg3 nC) s5=s6 at c1 c2 c3 hM6 cr cx
  obtain ⟨d1,d2',d3,hM7⟩:=add2_step I s6 hM6 (a:=rPX) (b:=rPY) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [cx _ (by simp),hPX]) (by rw [cx _ (by simp),hPY])
  have dh : ∀ i,regs≤ i→ rd (semXIR I (.blk [.op .add rPX rPX cOne,.op .add rPY rPY cOne]) s6).M i =
      rd s6.M i:=fun i hi => d3 i (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi)) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi))
  refine ⟨fun j hj => ?_,fun i hi h h' => ?_,d1,d2',?_,hM7⟩
  · have reg:=hb.trans (Nat.le_add_right b j)
    rw [rdK_eq (dh _ reg)]
    unfold A2f
    by_cases hj1:j≤d2
    · have ha:b+j<b+d2+1:=Nat.lt_succ_of_le (Nat.add_le_add_left hj1 b)
      rw [if_pos hj1,rdK_eq (c2 _ reg (Or.inl (ha.trans_le ac))),
        rdK_eq (b2 _ reg (Or.inl ha)),a1 j hj1,t1 j (hj1.trans_lt hd2),te]
    · rw [if_neg hj1]
      by_cases hj2:j < d2 + 1 + dD
      · have hlow:d2+1≤j:=Nat.lt_of_not_ge hj1
        obtain ⟨hx,he⟩:=segment_index b hlow hj2
        have hhi:b+j<b+d2+1+dD:=(Nat.add_lt_add_left hj2 b).trans_le (Nat.le_of_eq eqc.symm)
        rw [if_pos hj2,rdK_eq (c2 _ reg (Or.inl hhi))]
        have hread:=b1 _ hx
        rw [← Nat.add_assoc b d2 1] at he
        rw [he] at hread
        rw [hread,rdK_eq (a2 _ (hT.trans (Nat.le_add_right _ _))
          (by clear * - hdis hx hdD ab; omega)),
          t1 _ (hx.trans hdD)]
      · rw [if_neg hj2]
        obtain ⟨hx,he⟩:=segment_index b (Nat.le_of_not_gt hj2) hj
        have hread:=c1 _ hx
        rw [← eqc] at he
        rw [he] at hread
        obtain ⟨y1,-,y3,y4⟩:=hRy _ hx
        rw [hread,be,← hYm _ hx]
        congr 1
        rw [Nat.add_right_comm mY k]
        exact rdK_eq (h5 _ y1 (avoid_segment le_rfl ((Nat.le_add_right _ _).trans
          (Nat.le_of_eq (Nat.add_assoc b (d2+1+dD) nC))) y3) y4)
  · rw [dh i hi,c2 i hi (avoid_segment (ba.trans ac) (Nat.le_of_eq eqe) h),
      h5 i hi (avoid_segment le_rfl ((Nat.le_of_eq eqc.symm).trans cb) h) h']
  · rw [d3 _ (by decide) (by decide),c3,eqe]
theorem wf_buildIR (Θ d2 dD nC dB mX mY a2B tabB:ℕ):WF (buildIR Θ d2 dD nC dB mX mY a2B tabB):=by
  refine ⟨by simp +decide [WF,Prim.dst,rNn,rPX,rPY,rD,rTh],⟨by decide,by decide,by decide⟩,
    by decide,fun h => ?_,wf_nodeIR d2 dD nC dB tabB⟩
  have hn : ¬ StW 100:=by decide
  simp (disch:=first | decide | omega) only [nodeIR,evalIR,evalBody,seg1,seg2,seg3,body1,body2,body3,
    Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,
    List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,
    exists_false,Prim.dst,notw_tabIR hn,rNc,rY,rE,rPw,rT,rC,rCn,rP,rJ,rF,rV,rD,rPX,rPY,
    cTmp,rDelta] at h
  lia
theorem writes_buildIR {Θ d2 dD nC dB mX mY a2B tabB q:ℕ}
    (h:Writes (buildIR Θ d2 dD nC dB mX mY a2B tabB) q):Wr q:=by
  by_contra hn
  have hs : ¬ StW q:=by simp only [Wr,StW] at *; omega
  simp only [Wr,not_or,not_and,not_lt] at hn
  simp (disch:=omega) only [buildIR,nodeIR,evalIR,evalBody,seg1,seg2,seg3,body1,body2,body3,
    Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,
    List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,
    exists_false,Prim.dst,notw_tabIR hs,rNc,rNn,rY,rE,rPw,rT,rC,rCn,rP,rJ,rF,rV,rD,
    rPX,rPY,rTh,cTmp,rDelta] at h
  omega
theorem noLoopT_buildIR (Θ d2 dD nC dB mX mY a2B tabB:ℕ) :
    NoLoopT (buildIR Θ d2 dD nC dB mX mY a2B tabB):=by
  have hs : ∀ v,NoLoopT (stages tabB v):=by
    intro v; induction v with
    | zero => trivial
    | succ v ih => simp [stages,stage,wIR,fillIR,wBody,fillBody,NoLoopT,mulK,addK,invK,
        noLoopT_copyPoint,ih]
  simp [buildIR,nodeIR,evalIR,evalBody,tabIR,seg1,seg2,seg3,body1,body2,body3,NoLoopT,
    mulK,addK,hs]
theorem hasOutF_buildIR (Θ d2 dD nC dB mX mY a2B tabB:ℕ) :
    Lvm6.FD.hasOutF (buildIR Θ d2 dD nC dB mX mY a2B tabB)=false:=by
  have hs : ∀ v,Lvm6.FD.hasOutF (stages tabB v)=false:=by
    intro v; induction v with
    | zero => rfl
    | succ v ih => simp [stages,stage,wIR,fillIR,wBody,fillBody,Lvm6.FD.hasOutF,ih,mulK,addK,
        invK,hasOutF_copyPoint]
  simp [buildIR,nodeIR,evalIR,evalBody,tabIR,seg1,seg2,seg3,body1,body2,body3,
    Lvm6.FD.hasOutF,mulK,addK,hs]
theorem mul_lt_mul_aux {N k k' j:ℕ} (hk:k' < k) (hj:j < N):N * k' + j < N * k:=by
  have:=Nat.mul_le_mul_left N (show k' + 1≤k by omega); rw [Nat.mul_succ] at this; omega
theorem buildIR_sem' (I:Array Word) (s:St) (hM:Inv s.M) (hsz:2 ^ 34≤s.M.size)
    {Θ d2 dD nC dB mX mY a2B tabB:ℕ} {X:ℕ→BF64} {Dk:BF64[X]} {Y:ℕ→ℕ→BF64}
    (hΘ:dD < Θ) (hΘs:Θ≤2 ^ 12) (hd2:d2 < 2 ^ 9) (hdD:dD < 2 ^ 9) (hnC:nC≤2 ^ 6)
    (hA2:regs≤a2B) (hA2e:a2B + (d2 + 1 + dD + nC) * Θ≤2 ^ 34)
    (hT:regs≤tabB) (hTe:tabB + 512≤2 ^ 34)
    (hdisjAT:a2B + (d2 + 1 + dD + nC) * Θ≤tabB∨tabB + 512≤a2B)
    (hRd : ∀ x,(dB≤x∧x≤dB + dD)∨(mX≤x∧x < mX + Θ)∨(mY≤x∧x < mY + Θ * nC) →
      x < 2 ^ 34∧(x < a2B∨a2B + (d2 + 1 + dD + nC) * Θ≤x)∧(x < tabB∨tabB + 512≤x))
    (hRr : ∀ x,(dB≤x∧x≤dB + dD)∨(mX≤x∧x < mX + Θ)∨(mY≤x∧x < mY + Θ * nC) →
      regs≤x)
    (hD : ∀ j≤dD,rdK s.M (dB + j)=Dk.coeff j) (hDdeg:Dk.natDegree≤dD)
    (hδ:rd s.M rDelta=toWord Dk.natDegree)
    (hXm : ∀ k < Θ,rdK s.M (mX + k)=X k)
    (hYm : ∀ c < nC,∀ k < Θ,rdK s.M (mY + Θ * c + k)=Y c k) :
    (∀ k < Θ,∀ j < d2 + 1 + dD + nC,
      rdK (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M (a2B + (d2 + 1 + dD + nC) * k + j) =
        A2f Θ d2 dD X Dk Y k j) ∧
    (∀ x,(12≤x∧x < 100)∨140≤x→(x < a2B∨a2B + (d2 + 1 + dD + nC) * Θ≤x) →
      (x < tabB∨tabB + 512≤x) →
      rd (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M x=rd s.M x) ∧
    Inv (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M ∧
    (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).o=s.o:=by
  set N:=d2 + 1 + dD + nC with hN
  have hwf:=wf_buildIR Θ d2 dD nC dB mX mY a2B tabB
  have hs:=hM.1
  simp only [regs] at hs hA2 hT
  have hdB:regs≤dB:=hRr dB (Or.inl ⟨le_refl _,by omega⟩)
  have hdB2:dB + dD < 2 ^ 34:=(hRd (dB + dD) (Or.inl ⟨by omega,le_refl _⟩)).1
  have hYc : ∀ c < nC,∀ k < Θ,mY≤mY + Θ * c + k∧mY + Θ * c + k < mY + Θ * nC:=by
    intro c hc k hk
    have:=mul_lt_mul_aux (N:=Θ) (j:=k) hc hk; omega
  have key:(∀ k < Θ,∀ j < N,rdK (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M
        (a2B + N * k + j)=A2f Θ d2 dD X Dk Y k j) ∧
      (∀ i,regs≤ i→(i < a2B∨a2B + N * Θ≤ i)→(i < tabB∨tabB + 512≤ i) →
        rd (semXIR I (buildIR Θ d2 dD nC dB mX mY a2B tabB) s).M i=rd s.M i):=by
    rw [buildIR,semXIR_seq]
    set B:XIR := .blk [.const rNn (toWord Θ),.const rPX (toWord mX),.const rPY (toWord mY),
        .const rD (toWord a2B),.const rTh (toWord Θ)]
    have hM0:=inv_sem I (P:=B) (by simp +decide [B,WF,Prim.dst,rNn,rPX,rPY,rD,rTh]) hM
    have z0:(semXIR I B s).M.size=s.M.size:=size_sem ..
    have v0:rd (semXIR I B s).M rNn=toWord Θ∧rd (semXIR I B s).M rPX=toWord mX ∧
        rd (semXIR I B s).M rPY=toWord mY∧rd (semXIR I B s).M rD=toWord a2B ∧
        rd (semXIR I B s).M rTh=toWord Θ∧rd (semXIR I B s).M rDelta=rd s.M rDelta:=by
      simp only [B,sem_blk',runPrims,List.foldl,Prim.run]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      simp (disch:=first | decide | (simp only [size_set,rNn,rPX,rPY,rD,rTh]; omega)) only [rd_set_self,rd_set_ne]
    have k0 : ∀ i,regs≤ i→ rd (semXIR I B s).M i=rd s.M i:=fun i hi =>
      hframeK I B s (by simp +decide [B,LoK,Prim.dst,rNn,rPX,rPY,rD,rTh,regs]) i hi
    generalize semXIR I B s=s0 at hM0 z0 v0 k0
    let P:ℕ→Mem→Prop:=fun k M => M.size=s.M.size ∧
      rd M rPX=toWord (mX + k)∧rd M rPY=toWord (mY + k)∧rd M rD=toWord (a2B + N * k) ∧
      rd M rTh=toWord Θ∧rd M rDelta=rd s.M rDelta ∧
      (∀ k' < k,∀ j < N,rdK M (a2B + N * k' + j)=A2f Θ d2 dD X Dk Y k' j) ∧
      (∀ i,regs≤ i→(i < a2B∨a2B + N * k≤ i)→(i < tabB∨tabB + 512≤ i)→ rd M i=rd s.M i)
    have hfin:=loopK_inv I (nodeIR d2 dD nC dB tabB) (wf_nodeIR ..) P s0 hM0 (c:=rNc)
      (n:=rNn) (K:=Θ) (by decide) (by decide) (by decide) v0.1 (by omega)
      (fun j M M' hag hz ⟨p0,p1,p2,p3,p4,p5,p6,p7⟩ => by
        have hr : ∀ i,regs≤ i→ rd M' i=rd M i:=fun i hi =>
          hag _ (by simp [rNc,regs] at *; omega) (by simp [cTmp,regs] at *; omega)
        refine ⟨hz.trans p0,by rw [hag _ (by decide) (by decide),p1],
          by rw [hag _ (by decide) (by decide),p2],by rw [hag _ (by decide) (by decide),p3],
          by rw [hag _ (by decide) (by decide),p4],by rw [hag _ (by decide) (by decide),p5],
          fun k' hk' x hx => ?_,fun i hi h h' => by rw [hr i hi,p7 i hi h h']⟩
        rw [rdK_eq (hr _ (by simp only [regs]; omega)),p6 k' hk' x hx])
      ⟨z0,by rw [v0.2.1,Nat.add_zero],by rw [v0.2.2.1,Nat.add_zero],
        by rw [v0.2.2.2.1,Nat.mul_zero,Nat.add_zero],v0.2.2.2.2.1,v0.2.2.2.2.2,
        fun k' hk' => absurd hk' (by omega),fun i hi _ _ => k0 i hi⟩
      (fun k s' hk hM' ⟨p0,p1,p2,p3,p4,p5,p6,p7⟩ => by
        have hNk:N * k + N≤N * Θ:=by
          have:=Nat.mul_le_mul_left N (show k + 1≤Θ by omega); rw [Nat.mul_succ] at this; omega
        have hNΘ:N * Θ=(d2 + 1 + dD + nC) * Θ:=by rw [hN]
        have pre:a2B≤a2B+N*k:=Nat.le_add_right _ _
        have step:a2B+N*k≤a2B+N*k+N:=Nat.le_add_right _ _
        have post:a2B+N*k+N≤a2B+N*Θ:=by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left hNk _
        have hin : ∀ x,(dB≤x∧x≤dB + dD)∨(mX≤x∧x < mX + Θ)∨(mY≤x∧x < mY + Θ * nC) →
            rd s'.M x=rd s.M x:=fun x hx => by
          obtain ⟨r1,r2,r3⟩:=hRd x hx
          exact p7 x (hRr x hx) (avoid_segment le_rfl (step.trans post) r2) r3
        obtain ⟨n1,n2,n3,n4,n5,hM''⟩:=nodeIR_sem I s' hM' (by rw [p0];exact hsz) (Θ:=Θ) (d2:=d2)
          (dD:=dD) (nC:=nC) (dB:=dB) (mX:=mX) (mY:=mY) (tabB:=tabB) (k:=k)
          (b:=a2B + N * k) (X:=X) (Dk:=Dk) (Y:=Y) hΘs hd2 hdD hnC (hA2.trans pre)
          (post.trans hA2e) hT hTe
          (hdisjAT.imp (fun l => post.trans l) (fun r => r.trans pre)) hdB hdB2
          (fun c hc => by
            have hx:=hYc c hc k hk
            obtain ⟨r1,r2,r3⟩:=hRd _ (Or.inr (Or.inr hx))
            exact ⟨hRr _ (Or.inr (Or.inr hx)),r1,avoid_segment pre post r2,r3⟩)
          (fun j hj => by rw [rdK_eq (hin _ (Or.inl ⟨by omega,by omega⟩)),hD j hj]) hDdeg
          (by rw [p5,hδ]) (by rw [rdK_eq (hin _ (Or.inr (Or.inl ⟨by omega,by omega⟩))),hXm k hk])
          (by have:=(hRd (mX + k) (Or.inr (Or.inl ⟨by omega,by omega⟩))).1; omega)
          (fun c hc => by rw [rdK_eq (hin _ (Or.inr (Or.inr (hYc c hc k hk)))),hYm c hc k hk])
          p1 p2 p3 p4
        have hw : ∀ r,r < regs → ¬ Writes (nodeIR d2 dD nC dB tabB) r →
            rd (semXIR I (nodeIR d2 dD nC dB tabB) s').M r=rd s'.M r :=
          fun r hr hw => frame I _ s' (wf_nodeIR ..) hM' r hr hw
        have hnw : ∀ r,¬ Wr r → ¬ Writes (nodeIR d2 dD nC dB tabB) r:=fun r hr hw' =>
          hr (writes_buildIR (Θ:=Θ) (mX:=mX) (mY:=mY) (a2B:=a2B) (Or.inr (Or.inr (Or.inr hw'))))
        refine ⟨by rw [size_sem,p0],n3.trans (by rw [Nat.add_assoc]),n4.trans (by rw [Nat.add_assoc]),
          n5.trans (by rw [Nat.mul_succ,Nat.add_assoc]),
          by rw [hw rTh (by decide) (by unfold nodeIR evalIR evalBody seg1 seg2 seg3 body1 body2 body3; ((simp (disch:=decide) only [Writes,mulK,addK,mulKC,redC,List.cons_append,List.nil_append,List.append_assoc,List.mem_cons,List.not_mem_nil,exists_eq_or_imp,exists_eq_left,or_false,false_or,exists_false,Prim.dst,Lvm6.Whir.PQ.X13.notw_copyPoint,Lvm6.Whir.PQ.X13.notw_invK,Lvm6.Whir.PQ.X13.notw_tabIR,rNc,rNn,rPX,rPY,rD,rY,rE,rPw,rT,rC,rCn,rP,rW,rWd,rA,rPt,rPv,rH,rIv,rQ,rJ,rF,rTh,rV,cTmp,cOne,cRed,rDelta] <;> first | decide | omega))),p4],
          by rw [hw rDelta (by decide) (hnw _ (by simp [Wr,rDelta])),p5],fun k' hk' x hx => ?_,
          fun i hi h h' => ?_⟩
        · by_cases hkk:k'=k
          · subst hkk; exact n1 x hx
          · have:=mul_lt_mul_aux (N:=N) (k:=k) (k':=k') (j:=x) (by omega) hx
            rw [rdK_eq (n2 _ (by simp only [regs]; omega) (by omega) (by omega)),p6 k' (by omega) x hx]
        · rw [Nat.mul_succ,← Nat.add_assoc] at h
          rw [n2 i hi (avoid_segment pre le_rfl h) h',p7 i hi (avoid_segment le_rfl step h) h'])
    exact ⟨hfin.1.2.2.2.2.2.2.1,hfin.1.2.2.2.2.2.2.2⟩
  refine ⟨?_,?_,inv_sem I hwf hM,Lvm6.FD.sem_oF I _ s (hasOutF_buildIR ..)⟩
  · intro k hk j hj
    rw [show (d2 + 1 + dD + nC) * k=N * k by rw [hN]]
    exact key.1 k hk j hj
  · intro x hx h h'
    by_cases hxr:x < regs
    · rw [frame I _ s hwf hM x hxr (fun hw => by
        have:=writes_buildIR hw; simp only [Wr] at this; omega)]
    · exact key.2 x (by omega) (by rw [show N * Θ=(d2 + 1 + dD + nC) * Θ by rw [hN]]; omega) h'
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X
attribute [local irreducible] entryK storeM
def gD:ℕ:=64
def gS:ℕ:=65
def gA:ℕ:=66
def gF:ℕ:=67
def gU:ℕ:=68
def gV:ℕ:=69
def gT1:ℕ:=70
def gT2:ℕ:=71
def gC1:ℕ:=72
def gN1:ℕ:=73
def linBody:XIR :=
  .seq (.load gU gD) (.seq (.load gV gS) (.seq (mulK gT1 gA gU) (.seq (mulK gT2 gF gV)
    (.seq (.blk [.op .xor gT1 gT1 gT2]) (.seq (.store gD gT1) (.blk [.op .add gD gD cOne,.op .add gS gS cOne]))))))
theorem wf_linBody:WF linBody:=by
  refine (Lvm6.Subfield32.Static.wellFormed_iff _).1 ?_
  decide
theorem linBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {d0 s0:ℕ} (hd:regs≤d0)
    (hds:d0 < s.M.size) (hd2:d0 + 1 < 2 ^ 64) (hss:regs≤s0) (hs2:s0 + 1 < 2 ^ 64)
    (hD:rd s.M gD=toWord d0) (hS:rd s.M gS=toWord s0) :
    rdK (semXIR I linBody s).M d0=rdK s.M gA * rdK s.M d0 + rdK s.M gF * rdK s.M s0 ∧
    rd (semXIR I linBody s).M gD=toWord (d0 + 1)∧rd (semXIR I linBody s).M gS=toWord (s0 + 1) ∧
    (∀ x,regs≤x→x≠d0→ rd (semXIR I linBody s).M x=rd s.M x):=by
  have hs:=hM.1
  simp only [regs] at hs hd hss
  simp only [linBody,Lvm.X.semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=gU) (p:=gD) (by decide) (by decide) hD (by lia)
  have z1:=size_sem I (.load gU gD) s
  generalize semXIR I (.load gU gD) s=s1 at l1 l2 hM1 z1
  obtain ⟨m1,m2,hM2⟩:=load_sem I s1 hM1 (d:=gV) (p:=gS) (by decide) (by decide)
    (by rw [l2 _ (by decide),hS]) (by lia)
  have z2:=size_sem I (.load gV gS) s1
  generalize semXIR I (.load gV gS) s1=s2 at m1 m2 hM2 z2
  have k3:=mulK_sem (I:=I) (s:=s2) hM2 (d:=gT1) (a:=gA) (b:=gU) (by decide) (by decide) (by decide) (by decide)
  have f3 : ∀ i,(i < 5∨9≤ i)→i≠gT1→ rd (semXIR I (mulK gT1 gA gU) s2).M i=rd s2.M i :=
    fun i h1 h2 => by rw [mulK,sem_blk]; exact mulKC_frame _ _ _ h1 h2 _
  have hM3:=inv_sem I (wf_mulK gT1 gA gU (by decide)) hM2
  have z3:=size_sem I (mulK gT1 gA gU) s2
  generalize semXIR I (mulK gT1 gA gU) s2=s3 at k3 f3 hM3 z3
  have k4:=mulK_sem (I:=I) (s:=s3) hM3 (d:=gT2) (a:=gF) (b:=gV) (by decide) (by decide) (by decide) (by decide)
  have f4 : ∀ i,(i < 5∨9≤ i)→i≠gT2→ rd (semXIR I (mulK gT2 gF gV) s3).M i=rd s3.M i :=
    fun i h1 h2 => by rw [mulK,sem_blk]; exact mulKC_frame _ _ _ h1 h2 _
  have hM4:=inv_sem I (wf_mulK gT2 gF gV (by decide)) hM3
  have z4:=size_sem I (mulK gT2 gF gV) s3
  generalize semXIR I (mulK gT2 gF gV) s3=s4 at k4 f4 hM4 z4
  have k5:rdK (semXIR I (.blk [.op .xor gT1 gT1 gT2]) s4).M gT1=rdK s4.M gT1 + rdK s4.M gT2 :=
    addK_sem (d:=gT1) (a:=gT1) (b:=gT2) hM4 (by decide)
  have f5 : ∀ i,i≠gT1→ rd (semXIR I (.blk [.op .xor gT1 gT1 gT2]) s4).M i=rd s4.M i :=
    fun i h => rd_blk_of_not_dst I _ s4 (by simp [Prim.dst]; exact Ne.symm h)
  have hM5:=inv_sem I (P := .blk [.op .xor gT1 gT1 gT2]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 (by decide)) hM4
  have z5:=size_sem I (.blk [.op .xor gT1 gT1 gT2]) s4
  generalize semXIR I (.blk [.op .xor gT1 gT1 gT2]) s4=s5 at k5 f5 hM5 z5
  have pD:rd s5.M gD=toWord d0:=by
    rw [f5 _ (by decide),f4 _ (by decide) (by decide),f3 _ (by decide) (by decide),m2 _ (by decide),
      l2 _ (by decide),hD]
  obtain ⟨c1,c2,hM6⟩:=store_sem I s5 hM5 (p:=gD) (v:=gT1) (x:=d0) (by decide) (by decide) pD
    (by simp only [regs]; lia) (by lia) (by lia)
  have z6:=size_sem I (.store gD gT1) s5
  generalize semXIR I (.store gD gT1) s5=s6 at c1 c2 hM6 z6
  have e5 : ∀ i,(i < 5∨9≤ i)→i≠gT1→i≠gT2→i≠gU→i≠gV→ rd s5.M i=rd s.M i :=
    fun i h1 h2 h3 h4 h5 => by
      rw [f5 _ h2,f4 _ h1 h3,f3 _ h1 h2,m2 _ h5,l2 _ h4]
  have h1c:rd s6.M cOne=1:=hM6.2 0 (by decide)
  have v5:rdK s5.M gT1=rdK s.M gA * rdK s.M d0 + rdK s.M gF * rdK s.M s0:=by
    rw [k5,rdK_eq (f4 gT1 (by decide) (by decide)),k3,k4,rdK_eq (f3 gF (by decide) (by decide)),
      rdK_eq (f3 gV (by decide) (by decide)),rdK_eq m1,rdK_eq (m2 gA (by decide)),rdK_eq (m2 gU (by decide)),
      rdK_eq (m2 gF (by decide)),rdK_eq l1,rdK_eq (l2 gA (by decide)),rdK_eq (l2 gF (by decide)),
      rdK_eq (l2 s0 (by simp only [gU]; lia))]
  have e6 : ∀ i,(i < 5∨9≤ i)→i≠gT1→i≠gT2→i≠gU→i≠gV→i≠d0→i≠cTmp→ rd s6.M i=rd s.M i :=
    fun i h1 h2 h3 h4 h5 h6 h7 => (c2 i h6 h7).trans (e5 i h1 h2 h3 h4 h5)
  have hsz6:256≤s6.M.size:=by lia
  refine ⟨?_,?_,?_,fun x hx hxd => ?_⟩
  · rw [rdK_eq (rd_blk_of_not_dst I _ s6 (by simp [Prim.dst,gD,gS]; lia)),rdK_eq c1,v5]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_self (by simp only [gD]; lia),h1c,
      e6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [gD]; lia) (by decide),hD,
      add_one_toWord]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [size_set,gS]; lia),rd_set_ne (by decide),rd_set_ne (by decide),h1c,
      e6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [gS]; lia) (by decide),hS,
      add_one_toWord]
  · simp only [regs] at hx
    rw [rd_blk_of_not_dst I _ s6 (by simp [Prim.dst,gD,gS]; lia),
      e6 x (by lia) (by simp only [gT1]; lia) (by simp only [gT2]; lia) (by simp only [gU]; lia)
        (by simp only [gV]; lia) hxd (by simp only [cTmp]; lia)]
def linLoop (n:ℕ):XIR := .seq (.blk [.const gN1 (toWord n)]) (.loopK gC1 gN1 (toWord n) linBody)
theorem wf_linLoop (n:ℕ):WF (linLoop n):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem nw_linBody {r:ℕ} (hr:r≠gU∧r≠gV∧r≠gT1∧r≠gT2∧r≠gD∧r≠gS∧r≠cTmp ∧
    (r < 5∨9≤r)) : ¬ Writes linBody r:=by
  rw [← Lvm6.Subfield32.Static.writesB_iff]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=hr
  simp only [linBody,Lvm6.Subfield32.Static.writesB,mulK,mulKC,redC,List.cons_append,List.nil_append,
    List.any_cons,List.any_nil,Prim.dst,beq_iff_eq,Bool.or_false,Bool.or_eq_true,not_or,
    gU,gV,gT1,gT2,gD,gS,cTmp] at *
  omega
theorem linLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {n d0 s0:ℕ} (hd:regs≤d0)
    (hdn:d0 + n≤s.M.size) (hd2:d0 + n < 2 ^ 64) (hss:regs≤s0) (hs2:s0 + n < 2 ^ 64)
    (hdisj : ∀ q < n,s0 + q < d0∨d0 + n≤s0 + q)
    (hD:rd s.M gD=toWord d0) (hS:rd s.M gS=toWord s0) :
    (∀ q < n,rdK (semXIR I (linLoop n) s).M (d0 + q) =
      rdK s.M gA * rdK s.M (d0 + q) + rdK s.M gF * rdK s.M (s0 + q)) ∧
    rd (semXIR I (linLoop n) s).M gD=toWord (d0 + n)∧rd (semXIR I (linLoop n) s).M gS=toWord (s0 + n) ∧
    (∀ x,regs≤x→(x < d0∨d0 + n≤x)→ rd (semXIR I (linLoop n) s).M x=rd s.M x):=by
  have hs:=hM.1
  simp only [regs] at hs hd hss
  rw [linLoop,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const gN1 (toWord n)]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have n0:rd (semXIR I (.blk [.const gN1 (toWord n)]) s).M gN1=toWord n:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [gN1]; lia)]
  have k0 : ∀ r,r≠gN1→ rd (semXIR I (.blk [.const gN1 (toWord n)]) s).M r=rd s.M r :=
    fun r hr => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z0:=size_sem I (.blk [.const gN1 (toWord n)]) s
  generalize semXIR I (.blk [.const gN1 (toWord n)]) s=s0' at hM0 n0 k0 z0
  have hn64:n < 2 ^ 64:=by lia
  let P:ℕ→St→Prop:=fun j t => Inv t.M∧t.M.size=s.M.size ∧
    rd t.M gD=toWord (d0 + j)∧rd t.M gS=toWord (s0 + j) ∧
    rd t.M gA=rd s.M gA∧rd t.M gF=rd s.M gF ∧
    (∀ q < j,rdK t.M (d0 + q)=rdK s.M gA * rdK s.M (d0 + q) + rdK s.M gF * rdK s.M (s0 + q)) ∧
    (∀ x,256≤x→(x < d0∨d0 + j≤x)→ rd t.M x=rd s.M x)
  have hE : ∀ i,i≠gC1→i≠cTmp→ rd (entryK gC1 gN1 (toWord n) s0'.M) i=rd s0'.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK gC1 gN1 (toWord n) s0'.M,s0'.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,?_,?_,?_,
      fun q hq => absurd hq (by lia),fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),k0 _ (by decide),hD,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),k0 _ (by decide),hS,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),k0 _ (by decide)]
    · rw [hE _ (by decide) (by decide),k0 _ (by decide)]
    · rw [hE _ (by simp only [gC1]; lia) (by simp only [cTmp]; lia),k0 _ (by simp only [gN1]; lia)]
  have hstep : ∀ j t,j < n→P j t→P (j + 1) (decS gC1 (semXIR I linBody t)):=by
    rintro j t hj ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    obtain ⟨b1,b2,b3,b4⟩:=linBody_sem I t i1 (d0:=d0 + j) (s0:=s0 + j) (by simp only [regs]; lia)
      (by lia) (by lia) (by simp only [regs]; lia) (by lia) i3 i4
    have bI:=inv_sem I wf_linBody i1
    have bz:=size_sem I linBody t
    have fr : ∀ r,r < 256 → ¬ Writes linBody r→ rd (semXIR I linBody t).M r=rd t.M r :=
      fun r hr hw => frame I linBody t wf_linBody i1 r hr hw
    have dc : ∀ i,i≠gC1→ rd (decS gC1 (semXIR I linBody t)).M i=rd (semXIR I linBody t).M i :=
      fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS bI (by decide),by rw [size_decS,bz,i2],?_,?_,?_,?_,fun q hq => ?_,fun x hx hx' => ?_⟩
    · rw [dc _ (by decide),b2,Nat.add_assoc]
    · rw [dc _ (by decide),b3,Nat.add_assoc]
    · rw [dc _ (by decide),fr _ (by decide) (nw_linBody (by decide)),i5]
    · rw [dc _ (by decide),fr _ (by decide) (nw_linBody (by decide)),i6]
    · rw [rdK_eq (dc _ (by simp only [gC1]; lia))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
      · rw [rdK_eq (b4 _ (by simp only [regs]; lia) (by lia)),i7 q hq]
      · rw [hq,b1,rdK_eq i5,rdK_eq i6,rdK_eq (i8 _ (by lia) (by lia)),
          rdK_eq (i8 _ (by lia) (by rcases hdisj j hj with h | h <;> lia))]
    · rw [dc _ (by simp only [gC1]; lia),b4 _ (by simp only [regs]; lia) (by lia),i8 x hx (by lia)]
  have:=loopK_run I linBody P s0' hM0 (by decide) (by decide) (by decide) n0 hn64 h0 hstep
  obtain ⟨-,-,r3,r4,-,-,r7,r8⟩:=this
  exact ⟨r7,r3,r4,fun x hx hx' => r8 x (by simp only [regs] at hx; lia) hx'⟩
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X
attribute [local irreducible] entryK storeM
private theorem slot_lt_size {M:Mem} {i:ℕ} (hi:i<256) (h:Inv M) :
    i<M.size:=Nat.lt_of_lt_of_le hi h.1
private theorem slot_lt_bound {n i:ℕ} (hi:i<256) (hn:256≤n) :
    i<n:=Nat.lt_of_lt_of_le hi hn
private theorem slot_ne {i a:ℕ} (hi:i < 256) (ha:256≤a) :
    i≠a:=Nat.ne_of_lt (slot_lt_bound hi ha)
private theorem shifted_address {a b:ℕ} (ha:256≤a) :
    256≤a+b:=ha.trans (Nat.le_add_right _ _)
def gI:ℕ:=74
def gC0:ℕ:=75
def gN0:ℕ:=76
def gP:ℕ:=77
def gC2:ℕ:=78
def gN2:ℕ:=79
def gR:ℕ:=80
def gK:ℕ:=81
def gFl:ℕ:=82
def gFd:ℕ:=83
def gJ:ℕ:=84
def gQ:ℕ:=85
def gC3:ℕ:=86
def gN3:ℕ:=87
def gIv:ℕ:=88
def gW:ℕ:=89
def gE:ℕ:=90
def gRA:ℕ:=91
theorem rd_blk_keep (I:Array Word) (ps:List Prim) (s:St) {r:ℕ}
    (h : ∀ p∈ps,p.dst≠r):rd (semXIR I (.blk ps) s).M r=rd s.M r:=rd_blk_of_not_dst I ps s h
theorem rd_cOne {M:Mem} (h:Inv M):rd M cOne=1:=h.2 0 (by decide)
theorem rdK_one {M:Mem} {r:ℕ} (h:rd M r=1):rdK M r=1:=by rw [rdK,h]; rfl
theorem rdK_zero {M:Mem} {r:ℕ} (h:rd M r=0):rdK M r=0:=by rw [rdK,h]; rfl
theorem nwr {P:XIR} {r:ℕ} (h:Lvm6.Subfield32.Static.writesB P r=false) : ¬ Writes P r:=by
  rw [← Lvm6.Subfield32.Static.writesB_iff,h]; decide
def redBody (N pB wB:ℕ):XIR :=
  .seq (.blk [.const gK (toWord pB),.op .add gK gK gP]) (.seq (.load gFl gK)
    (.seq (.ite gFl (.seq (.blk [.op .add gK gRA gP]) (.seq (.load gF gK)
        (.seq (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) (linLoop N)))) (.blk []))
      (.blk [.op .add gP gP cOne,.const gK (toWord N),.op .add gR gR gK])))
theorem wf_redBody (N pB wB:ℕ):WF (redBody N pB wB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem redBody_sem (I:Array Word) (t:St) (hM:Inv t.M) {N pB wB tB ra p:ℕ}
    (hsz:2 ^ 34≤t.M.size)
    (hw:256≤wB) (hwe:wB + N≤2 ^ 34) (hpB:256≤pB) (hpe:pB + p < 2 ^ 34)
    (hra:256≤ra + p) (hrae:ra + p < 2 ^ 34) (htb:256≤tB + N * p) (hte:tB + N * p + N≤2 ^ 34)
    (hdisW:wB + N≤tB + N * p∨tB + N * p + N≤wB)
    (hdisP:pB + p < wB∨wB + N≤pB + p) (hdisA:ra + p < wB∨wB + N≤ra + p)
    (hP:rd t.M gP=toWord p) (hR:rd t.M gR=toWord (tB + N * p)) (hRA:rd t.M gRA=toWord ra)
    (hpiv:rd t.M (pB + p)=0∨rd t.M (pB + p)=1) :
    (∀ q < N,rdK (semXIR I (redBody N pB wB) t).M (wB + q)=rdK t.M (wB + q) +
      (if rd t.M (pB + p)=0 then 0 else rdK t.M (ra + p) * rdK t.M (tB + N * p + q))) ∧
    rd (semXIR I (redBody N pB wB) t).M gP=toWord (p + 1) ∧
    rd (semXIR I (redBody N pB wB) t).M gR=toWord (tB + N * (p + 1)) ∧
    (∀ x,256≤x→(x < wB∨wB + N≤x)→ rd (semXIR I (redBody N pB wB) t).M x=rd t.M x):=by
  have hs:256≤t.M.size:=by lia
  simp only [redBody,Lvm.X.semXIR_seq]
  have hM1:=inv_sem I (P := .blk [.const gK (toWord pB),.op .add gK gK gP])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have a1:rd (semXIR I (.blk [.const gK (toWord pB),.op .add gK gK gP]) t).M gK=toWord (pB + p):=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [hP,add_toWord]
  have k1 : ∀ r,r≠gK→ rd (semXIR I (.blk [.const gK (toWord pB),.op .add gK gK gP]) t).M r=rd t.M r :=
    fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
  have z1:=size_sem I (.blk [.const gK (toWord pB),.op .add gK gK gP]) t
  generalize semXIR I (.blk [.const gK (toWord pB),.op .add gK gK gP]) t=t1 at hM1 a1 k1 z1
  obtain ⟨l1,l2,hM2⟩:=load_sem I t1 hM1 (d:=gFl) (p:=gK) (by decide) (by decide) a1 (by lia)
  have z2:=size_sem I (.load gFl gK) t1
  generalize semXIR I (.load gFl gK) t1=t2 at l1 l2 hM2 z2
  rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))] at l1
  have e2 : ∀ r,r≠gK→ r≠gFl→ rd t2.M r=rd t.M r:=fun r h1 h2 => (l2 r h2).trans (k1 r h1)
  have hbr : ∃ t3:St,semXIR I (.ite gFl (.seq (.blk [.op .add gK gRA gP]) (.seq (.load gF gK)
        (.seq (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) (linLoop N)))) (.blk [])) t2=t3 ∧
      Inv t3.M∧t3.M.size=t.M.size ∧
      (∀ q < N,rdK t3.M (wB + q)=rdK t.M (wB + q) +
        (if rd t.M (pB + p)=0 then 0 else rdK t.M (ra + p) * rdK t.M (tB + N * p + q))) ∧
      rd t3.M gP=toWord p∧rd t3.M gR=toWord (tB + N * p) ∧
      (∀ x,256≤x→(x < wB∨wB + N≤x)→ rd t3.M x=rd t.M x):=by
    refine ⟨_,rfl,?_⟩
    rw [Lvm.X.semXIR_ite]
    by_cases h0:rd t.M (pB + p)=0
    · rw [if_pos (by rw [l1,h0])]
      refine ⟨hM2,by rw [sem_blk']; simp [z2,z1],fun q hq => ?_,?_,?_,fun x hx _ => ?_⟩
      · rw [if_pos h0,add_zero,sem_blk']; simp only [runPrims_nil]
        exact rdK_eq (e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))
      · rw [sem_blk']; simp only [runPrims_nil]; rw [e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hP]
      · rw [sem_blk']; simp only [runPrims_nil]; rw [e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hR]
      · rw [sem_blk']; simp only [runPrims_nil]; rw [e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))]
    · have h1:rd t.M (pB + p)=1:=hpiv.resolve_left h0
      rw [if_neg (by rw [l1,h1]; decide)]
      simp only [Lvm.X.semXIR_seq]
      have hM3:=inv_sem I (P := .blk [.op .add gK gRA gP]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
      have a3:rd (semXIR I (.blk [.op .add gK gRA gP]) t2).M gK=toWord (ra + p):=by
        rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
        rw [e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hRA,hP,add_toWord]
      have k3 : ∀ r,r≠gK→ rd (semXIR I (.blk [.op .add gK gRA gP]) t2).M r=rd t2.M r :=
        fun r hr => rd_blk_keep I _ t2 (by simp [Prim.dst]; exact Ne.symm hr)
      have z3:=size_sem I (.blk [.op .add gK gRA gP]) t2
      generalize semXIR I (.blk [.op .add gK gRA gP]) t2=t3 at hM3 a3 k3 z3
      obtain ⟨m1,m2,hM4⟩:=load_sem I t3 hM3 (d:=gF) (p:=gK) (by decide) (by decide) a3 (by lia)
      have z4:=size_sem I (.load gF gK) t3
      generalize semXIR I (.load gF gK) t3=t4 at m1 m2 hM4 z4
      have e4 : ∀ r,r≠gK→ r≠gFl→ r≠gF→ rd t4.M r=rd t.M r :=
        fun r h1 h2 h3 => (m2 r h3).trans ((k3 r h1).trans (e2 r h1 h2))
      rw [k3 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))] at m1
      have hM5:=inv_sem I (P := .blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR])
        ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM4
      have b5:rd (semXIR I (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) t4).M gA=1 ∧
          rd (semXIR I (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) t4).M gD=toWord wB ∧
          rd (semXIR I (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) t4).M gS =
            toWord (tB + N * p) ∧
          rd (semXIR I (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) t4).M gF=rd t.M (ra + p):=by
        rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
        refine ⟨by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),?_,?_⟩
        · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hR]
        · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [m1]
      have k5 : ∀ r,r≠gA→ r≠gD→ r≠gS →
          rd (semXIR I (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) t4).M r=rd t4.M r :=
        fun r h1 h2 h3 => rd_blk_keep I _ t4 (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2,Ne.symm h3⟩)
      have z5:=size_sem I (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) t4
      generalize semXIR I (.blk [.const gA 1,.const gD (toWord wB),.op .or gS gR gR]) t4=t5 at hM5 b5 k5 z5
      obtain ⟨b5a,b5d,b5s,b5f⟩:=b5
      have e5 : ∀ r,r≠gK→ r≠gFl→ r≠gF→ r≠gA→ r≠gD→ r≠gS→ rd t5.M r=rd t.M r :=
        fun r h1 h2 h3 h4 h5 h6 => (k5 r h4 h5 h6).trans (e4 r h1 h2 h3)
      obtain ⟨n1,-,-,n4⟩:=linLoop_sem I t5 hM5 (n:=N) (d0:=wB) (s0:=tB + N * p)
        (by simp only [regs]; lia) (by lia) (by lia) (by simp only [regs]; lia) (by lia)
        (fun q hq => by rcases hdisW with h | h <;> lia) b5d b5s
      have fr6 : ∀ r,r < 256 → ¬ Writes (linLoop N) r→ rd (semXIR I (linLoop N) t5).M r=rd t5.M r :=
        fun r hr hw => frame I (linLoop N) t5 (wf_linLoop N) hM5 r hr hw
      refine ⟨inv_sem I (wf_linLoop N) hM5,by rw [size_sem,z5,z4,z3,z2,z1],fun q hq => ?_,?_,?_,
        fun x hx hx' => ?_⟩
      · rw [n1 q hq,if_neg h0,rdK_one b5a,rdK_eq b5f,
          rdK_eq (e5 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),
          rdK_eq (e5 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
        rw [one_mul]
      · rw [fr6 _ (by decide) (nwr rfl),e5 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hP]
      · rw [fr6 _ (by decide) (nwr rfl),e5 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hR]
      · rw [n4 x (by simp only [regs]; lia) hx',e5 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))]
  obtain ⟨t3,ht3,hM3,z3,w3,p3,r3,f3⟩:=hbr
  rw [ht3]
  refine ⟨fun q hq => ?_,?_,?_,fun x hx hx' => ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ t3 (by simp [Prim.dst]; refine ⟨?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),w3 q hq]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [rd_cOne hM3,p3,add_one_toWord]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [r3,add_toWord]; congr 1; ring
  · rw [rd_blk_keep I _ t3 (by simp [Prim.dst]; refine ⟨?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),f3 x hx hx']
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset
attribute [local irreducible] entryK storeM
theorem row_lt {N p q:ℕ} (hp:p < N) (hq:q < N):N * p + q < N * N:=by
  have:N * p + N≤N * N:=by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp
  omega
theorem row_le {N p:ℕ} (hp:p < N):N * p + N≤N * N:=by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp
theorem row_disj {N p j q:ℕ} (hq:q < N) (hpj:p≠j):N * j + q < N * p∨N * p + N≤N * j + q:=by
  rcases Nat.lt_or_gt_of_ne hpj with h | h
  · right; have:N * (p + 1)≤N * j:=Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this; omega
  · left; have:N * (j + 1)≤N * p:=Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this; omega
theorem rdK_eq_zero_iff {M:Mem} {x:ℕ}:rdK M x=0↔rd M x=0:=by
  rw [rdK,show (0:BF64)=wK 0 from rfl,wK_inj]
def redLoop (N tB pB wB:ℕ):XIR :=
  .seq (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)])
    (.loopK gC2 gN2 (toWord N) (redBody N pB wB))
theorem redLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {N tB pB wB ra:ℕ}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 20)
    (hw:256≤wB) (hwe:wB + N≤2 ^ 34) (hpB:256≤pB) (hpe:pB + N≤2 ^ 34)
    (hra:256≤ra) (hrae:ra + N≤2 ^ 34) (htb:256≤tB) (hte:tB + N * N≤2 ^ 34)
    (hdisW:wB + N≤tB∨tB + N * N≤wB)
    (hdisP:pB + N≤wB∨wB + N≤pB) (hdisA:ra + N≤wB∨wB + N≤ra)
    (hRA:rd s.M gRA=toWord ra)
    (hpiv : ∀ p < N,rd s.M (pB + p)=0∨rd s.M (pB + p)=1) :
    (∀ q < N,rdK (semXIR I (redLoop N tB pB wB) s).M (wB + q)=rdK s.M (wB + q) +
      ∑ p∈range N,(if rd s.M (pB + p)=0 then 0 else rdK s.M (ra + p) * rdK s.M (tB + N * p + q))) ∧
    (∀ x,256≤x→(x < wB∨wB + N≤x)→ rd (semXIR I (redLoop N tB pB wB) s).M x=rd s.M x) ∧
    rd (semXIR I (redLoop N tB pB wB) s).M gRA=toWord ra:=by
  have hs:256≤s.M.size:=by lia
  rw [redLoop,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0:rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M gP=toWord 0 ∧
      rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M gR=toWord tB ∧
      rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M gN2=toWord N:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_,?_⟩ <;> ((simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ r,r≠gP→ r≠gR→ r≠gN2 →
      rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M r=rd s.M r :=
    fun r h1 h2 h3 => rd_blk_keep I _ s (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2,Ne.symm h3⟩)
  have z0:=size_sem I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s
  generalize semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s=s0 at hM0 b0 k0 z0
  obtain ⟨b0p,b0r,b0n⟩:=b0
  let P:ℕ→St→Prop:=fun p t => Inv t.M∧t.M.size=s.M.size ∧
    rd t.M gP=toWord p∧rd t.M gR=toWord (tB + N * p)∧rd t.M gRA=toWord ra ∧
    (∀ x,256≤x→(x < wB∨wB + N≤x)→ rd t.M x=rd s.M x) ∧
    (∀ q < N,rdK t.M (wB + q)=rdK s.M (wB + q) +
      ∑ p'∈range p,(if rd s.M (pB + p')=0 then 0 else rdK s.M (ra + p') * rdK s.M (tB + N * p' + q)))
  have hE : ∀ i,i≠gC2→i≠cTmp→ rd (entryK gC2 gN2 (toWord N) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK gC2 gN2 (toWord N) s0.M,s0.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,?_,?_,fun x hx _ => ?_,
      fun q hq => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),b0p]
    · rw [hE _ (by decide) (by decide),b0r,Nat.mul_zero,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),k0 _ (by decide) (by decide) (by decide),hRA]
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k0 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))]
    · rw [range_zero,sum_empty,add_zero,rdK_eq (hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),rdK_eq (k0 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
  have hstep : ∀ p t,p < N→P p t→P (p + 1) (decS gC2 (semXIR I (redBody N pB wB) t)):=by
    rintro p t hp ⟨i1,i2,i3,i4,i5,i6,i7⟩
    have hTp:=row_le hp
    obtain ⟨b1,b2,b3,b4⟩:=redBody_sem I t i1 (N:=N) (pB:=pB) (wB:=wB) (tB:=tB) (ra:=ra) (p:=p)
      (by lia) hw hwe hpB (by lia) (by lia) (by lia) (by lia) (by lia)
      (by rcases hdisW with h | h <;> lia) (by rcases hdisP with h | h <;> lia)
      (by rcases hdisA with h | h <;> lia) i3 i4 i5
      (by rw [i6 _ (by lia) (by rcases hdisP with h | h <;> lia)]; exact hpiv p hp)
    have bI:=inv_sem I (wf_redBody N pB wB) i1
    have fr : ∀ r,r < 256 → ¬ Writes (redBody N pB wB) r→ rd (semXIR I (redBody N pB wB) t).M r=rd t.M r :=
      fun r hr hw => frame I _ t (wf_redBody N pB wB) i1 r hr hw
    have dc : ∀ i,i≠gC2→ rd (decS gC2 (semXIR I (redBody N pB wB) t)).M i =
        rd (semXIR I (redBody N pB wB) t).M i:=fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS bI (by decide),by rw [size_decS,size_sem,i2],?_,?_,?_,fun x hx hx' => ?_,
      fun q hq => ?_⟩
    · rw [dc _ (by decide),b2]
    · rw [dc _ (by decide),b3]
    · rw [dc _ (by decide),fr _ (by decide) (nwr rfl),i5]
    · rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),b4 x hx hx',i6 x hx hx']
    · have key:(if rd t.M (pB + p)=0 then 0 else rdK t.M (ra + p) * rdK t.M (tB + N * p + q)) =
          (if rd s.M (pB + p)=0 then 0 else rdK s.M (ra + p) * rdK s.M (tB + N * p + q)):=by
        rw [i6 (pB + p) (by lia) (by rcases hdisP with h | h <;> lia),
          rdK_eq (i6 (ra + p) (by lia) (by rcases hdisA with h | h <;> lia)),
          rdK_eq (i6 (tB + N * p + q) (by lia) (by have:=row_lt hp hq; rcases hdisW with h | h <;> lia))]
      rw [rdK_eq (dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),b1 q hq,i7 q hq,sum_range_succ,add_assoc,key]
  have:=loopK_run I (redBody N pB wB) P s0 hM0 (by decide) (by decide) (by decide) b0n (by lia) h0 hstep
  obtain ⟨-,-,-,-,r5,r6,r7⟩:=this
  exact ⟨r7,r6,r5⟩
def copyRow (N wB:ℕ):XIR :=
  .seq (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) (linLoop N)
theorem wf_copyRow (N wB:ℕ):WF (copyRow N wB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem copyRow_sem (I:Array Word) (s:St) (hM:Inv s.M) {N wB ra:ℕ}
    (hsz:2 ^ 34≤s.M.size) (hw:256≤wB) (hwe:wB + N≤2 ^ 34)
    (hra:256≤ra) (hrae:ra + N≤2 ^ 34) (hdisA:ra + N≤wB∨wB + N≤ra)
    (hRA:rd s.M gRA=toWord ra) :
    (∀ q < N,rdK (semXIR I (copyRow N wB) s).M (wB + q)=rdK s.M (ra + q)) ∧
    (∀ x,256≤x→(x < wB∨wB + N≤x)→ rd (semXIR I (copyRow N wB) s).M x=rd s.M x):=by
  have hs:256≤s.M.size:=by lia
  rw [copyRow,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0:rd (semXIR I (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) s).M gD =
        toWord wB ∧
      rd (semXIR I (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) s).M gS =
        toWord ra ∧
      rd (semXIR I (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) s).M gA=0 ∧
      rd (semXIR I (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) s).M gF=1:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    refine ⟨by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),?_,by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])⟩
    (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,hRA]
  have k0 : ∀ x,256≤x →
      rd (semXIR I (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) s).M x=rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_,?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))
  have z0:=size_sem I (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) s
  generalize semXIR I (.blk [.const gD (toWord wB),.op .or gS gRA gRA,.const gA 0,.const gF 1]) s=s0
    at hM0 b0 k0 z0
  obtain ⟨b1,b2,b3,b4⟩:=b0
  obtain ⟨n1,-,-,n4⟩:=linLoop_sem I s0 hM0 (n:=N) (d0:=wB) (s0:=ra) (by simp only [regs]; lia)
    (by lia) (by lia) (by simp only [regs]; lia) (by lia)
    (fun q hq => by rcases hdisA with h | h <;> lia) b1 b2
  refine ⟨fun q hq => ?_,fun x hx hx' => ?_⟩
  · rw [n1 q hq,rdK_zero b3,rdK_one b4,zero_mul,one_mul,zero_add,rdK_eq (k0 _ (by lia))]
  · rw [n4 x (by simp only [regs]; lia) hx',k0 x hx]
def findBody (wB:ℕ):XIR :=
  .seq (.blk [.const gK (toWord wB),.op .add gK gK gQ]) (.seq (.load gW gK)
    (.seq (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ,.const gFd 1]) (.blk [])))
      (.blk [.op .add gQ gQ cOne])))
def findLoop (N wB:ℕ):XIR :=
  .seq (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)])
    (.loopK gC3 gN3 (toWord N) (findBody wB))
theorem wf_findBody (wB:ℕ):WF (findBody wB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem wf_findLoop (N wB:ℕ):WF (findLoop N wB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem firstNZ_succ (q:ℕ) (w:ℕ→BF64):Gauss.firstNZ (q + 1) w =
    match Gauss.firstNZ q w with | some j => some j | none => if w q≠0 then some q else none:=by
  simp only [Gauss.firstNZ,List.range_succ,List.find?_append]
  cases h:List.find? (fun j ↦ decide (w j≠0)) (List.range q) with
  | some j => rfl
  | none =>
    simp only [Option.none_or,List.find?_cons,List.find?_nil]
    by_cases hw:w q=0 <;> simp [hw]
def FindOK (M:Mem) (o:Option ℕ):Prop :=
  match o with | none => rd M gFd=0 | some j => rd M gFd=1∧rd M gJ=toWord j
theorem findLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {N wB:ℕ}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 20) (hw:256≤wB) (hwe:wB + N≤2 ^ 34) :
    FindOK (semXIR I (findLoop N wB) s).M (Gauss.firstNZ N (fun q ↦ rdK s.M (wB + q))) ∧
    (∀ x,256≤x→ rd (semXIR I (findLoop N wB) s).M x=rd s.M x):=by
  have hs:256≤s.M.size:=by lia
  rw [findLoop,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0:rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M gFd=0 ∧
      rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M gQ=toWord 0 ∧
      rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M gN3=toWord N:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_,?_⟩ <;> ((simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ x,256≤x →
      rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M x=rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_,?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))
  have z0:=size_sem I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s
  generalize semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s=s0
    at hM0 b0 k0 z0
  obtain ⟨b1,b2,b3⟩:=b0
  set w:ℕ→BF64:=fun q ↦ rdK s.M (wB + q)
  let P:ℕ→St→Prop:=fun q t => Inv t.M∧t.M.size=s.M.size∧rd t.M gQ=toWord q ∧
    (∀ x,256≤x→ rd t.M x=rd s.M x)∧FindOK t.M (Gauss.firstNZ q w)
  have hE : ∀ i,i≠gC3→i≠cTmp→ rd (entryK gC3 gN3 (toWord N) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK gC3 gN3 (toWord N) s0.M,s0.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,fun x hx => ?_,?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),b2]
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k0 x hx]
    · show rd _ gFd=0
      rw [hE _ (by decide) (by decide),b1]
  have hstep : ∀ q t,q < N→P q t→P (q + 1) (decS gC3 (semXIR I (findBody wB) t)):=by
    rintro q t hq ⟨i1,i2,i3,i4,i5⟩
    have dc : ∀ i,i≠gC3→ rd (decS gC3 (semXIR I (findBody wB) t)).M i =
        rd (semXIR I (findBody wB) t).M i:=fun i h => rd_decS (Ne.symm h) _
    simp only [findBody,Lvm.X.semXIR_seq] at dc ⊢
    have hM1:=inv_sem I (P := .blk [.const gK (toWord wB),.op .add gK gK gQ])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) i1
    have a1:rd (semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t).M gK=toWord (wB + q):=by
      rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [i3,add_toWord]
    have k1 : ∀ r,r≠gK→ rd (semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t).M r=rd t.M r :=
      fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
    have z1:=size_sem I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t
    generalize semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t=t1 at hM1 a1 k1 z1 dc
    obtain ⟨l1,l2,hM2⟩:=load_sem I t1 hM1 (d:=gW) (p:=gK) (by decide) (by decide) a1 (by lia)
    have z2:=size_sem I (.load gW gK) t1
    generalize semXIR I (.load gW gK) t1=t2 at l1 l2 hM2 z2 dc
    rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),i4 _ (by lia)] at l1
    have e2 : ∀ r,r≠gK→ r≠gW→ rd t2.M r=rd t.M r:=fun r h1 h2 => (l2 r h2).trans (k1 r h1)
    have hbr : ∀ r,r≠gJ→ r≠gFd →
        rd (semXIR I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ,.const gFd 1]) (.blk []))) t2).M r =
          rd t2.M r:=by
      intro r h1 h2
      rw [Lvm.X.semXIR_ite]; split
      · rw [Lvm.X.semXIR_ite]; split
        · rfl
        · exact rd_blk_keep I _ t2 (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2⟩)
      · rfl
    have hfd:FindOK (semXIR I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ,.const gFd 1])
        (.blk []))) t2).M (Gauss.firstNZ (q + 1) w):=by
      rw [firstNZ_succ]
      have hfd2:rd t2.M gFd=rd t.M gFd:=e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega)))
      have hj2:rd t2.M gJ=rd t.M gJ:=e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega)))
      have hq2:rd t2.M gQ=toWord q:=by rw [e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),i3]
      have hs2:256≤t2.M.size:=by lia
      revert i5
      cases Gauss.firstNZ q w with
      | some j =>
        rintro ⟨f1,f2⟩
        rw [Lvm.X.semXIR_ite,if_neg (by rw [hfd2,f1]; decide)]
        rw [sem_blk']; simp only [runPrims_nil]
        exact ⟨by rw [hfd2,f1],by rw [hj2,f2]⟩
      | none =>
        intro f0
        rw [Lvm.X.semXIR_ite,if_pos (by rw [hfd2]; exact f0),Lvm.X.semXIR_ite]
        by_cases hwq:w q=0
        · rw [if_pos (by rw [l1]; exact rdK_eq_zero_iff.1 hwq)]
          simp only [hwq,ne_eq,not_true_eq_false,if_false]
          show rd t2.M gFd=0
          rw [hfd2]; exact f0
        · rw [if_neg (by rw [l1]; exact fun h => hwq (rdK_eq_zero_iff.2 h))]
          simp only [ne_eq,hwq,not_false_eq_true,if_true]
          rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
          refine ⟨by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),?_⟩
          (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,hq2]
    have z3:=size_sem I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ,.const gFd 1]) (.blk []))) t2
    have hM3:=inv_sem I (P := .ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ,.const gFd 1]) (.blk [])))
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
    generalize semXIR I (.ite gFd (.blk []) (.ite gW (.blk [.op .or gJ gQ gQ,.const gFd 1]) (.blk []))) t2=t3
      at hbr hfd z3 hM3 dc
    have hM4:=inv_sem I (P := .blk [.op .add gQ gQ cOne]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
    have k4 : ∀ r,r≠gQ→ rd (semXIR I (.blk [.op .add gQ gQ cOne]) t3).M r=rd t3.M r :=
      fun r hr => rd_blk_keep I _ t3 (by simp [Prim.dst]; exact Ne.symm hr)
    refine ⟨inv_decS hM4 (by decide),by rw [size_decS,size_sem,z3,z2,z1,i2],?_,fun x hx => ?_,?_⟩
    · rw [dc _ (by decide),sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
      rw [rd_cOne hM3,hbr _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),i3,add_one_toWord]
    · rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),hbr _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),i4 x hx]
    · have g1:rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gFd=rd t3.M gFd:=by
        rw [rd_decS (by decide),k4 _ (by decide)]
      have g2:rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gJ=rd t3.M gJ:=by
        rw [rd_decS (by decide),k4 _ (by decide)]
      revert hfd
      cases Gauss.firstNZ (q + 1) w with
      | none => intro h; show rd _ gFd=0; rw [g1]; exact h
      | some j => rintro ⟨h1,h2⟩; exact ⟨by rw [g1,h1],by rw [g2,h2]⟩
  have:=loopK_run I (findBody wB) P s0 hM0 (by decide) (by decide) (by decide) b3 (by lia) h0 hstep
  obtain ⟨-,-,-,r4,r5⟩:=this
  exact ⟨r5,r4⟩
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset
attribute [local irreducible] entryK storeM
theorem toWord_tB_add (tB N j:ℕ):toWord (j * N + tB)=toWord (tB + N * j):=by
  congr 1; ring
theorem eval_eq_toWord {a b:ℕ} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) :
    XOp.eq.eval (toWord a) (toWord b)=if a=b then 1 else 0:=by
  rw [eqW_toWord ha hb,bW]; by_cases h:a=b <;> simp [h]
def updBody (N tB:ℕ):XIR :=
  .seq (.blk [.op .eq gE gP gJ]) (.seq (.ite gE (.blk []) (.seq (.blk [.op .add gK gR gJ]) (.seq (.load gF gK)
    (.seq (.blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),.op .add gS gS gK,
      .op .or gD gR gR,.const gA 1]) (linLoop N)))))
    (.blk [.op .add gP gP cOne,.const gK (toWord N),.op .add gR gR gK]))
theorem wf_updBody (N tB:ℕ):WF (updBody N tB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem updBody_sem (I:Array Word) (t:St) (hM:Inv t.M) {N tB p j:ℕ}
    (hsz:2 ^ 34≤t.M.size) (hN:N < 2 ^ 20) (hp:p < N) (hj:j < N)
    (htb:256≤tB) (hte:tB + N * N≤2 ^ 34)
    (hP:rd t.M gP=toWord p) (hR:rd t.M gR=toWord (tB + N * p)) (hJ:rd t.M gJ=toWord j) :
    (∀ q < N,rdK (semXIR I (updBody N tB) t).M (tB + N * p + q) =
      if p=j then rdK t.M (tB + N * p + q)
      else rdK t.M (tB + N * p + q) + rdK t.M (tB + N * p + j) * rdK t.M (tB + N * j + q)) ∧
    rd (semXIR I (updBody N tB) t).M gP=toWord (p + 1) ∧
    rd (semXIR I (updBody N tB) t).M gR=toWord (tB + N * (p + 1)) ∧
    rd (semXIR I (updBody N tB) t).M gJ=toWord j ∧
    (∀ x,256≤x→(x < tB + N * p∨tB + N * p + N≤x)→ rd (semXIR I (updBody N tB) t).M x=rd t.M x):=by
  have hs:256≤t.M.size:=by lia
  have hrl:=row_lt hp (show 0 < N by lia)
  have hrN:=row_le hp
  have hjl:=row_le hj
  simp only [updBody,Lvm.X.semXIR_seq]
  have hM1:=inv_sem I (P := .blk [.op .eq gE gP gJ]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have a1:rd (semXIR I (.blk [.op .eq gE gP gJ]) t).M gE=if p=j then 1 else 0:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [hP,hJ,eval_eq_toWord (by lia) (by lia)]
  have k1 : ∀ r,r≠gE→ rd (semXIR I (.blk [.op .eq gE gP gJ]) t).M r=rd t.M r :=
    fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
  have z1:=size_sem I (.blk [.op .eq gE gP gJ]) t
  generalize semXIR I (.blk [.op .eq gE gP gJ]) t=t1 at hM1 a1 k1 z1
  have hbr : ∃ t2:St,semXIR I (.ite gE (.blk []) (.seq (.blk [.op .add gK gR gJ]) (.seq (.load gF gK)
      (.seq (.blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),.op .add gS gS gK,
        .op .or gD gR gR,.const gA 1]) (linLoop N))))) t1=t2∧Inv t2.M∧t2.M.size=t.M.size ∧
      (∀ q < N,rdK t2.M (tB + N * p + q) =
        if p=j then rdK t.M (tB + N * p + q)
        else rdK t.M (tB + N * p + q) + rdK t.M (tB + N * p + j) * rdK t.M (tB + N * j + q)) ∧
      rd t2.M gP=toWord p∧rd t2.M gR=toWord (tB + N * p)∧rd t2.M gJ=toWord j ∧
      (∀ x,256≤x→(x < tB + N * p∨tB + N * p + N≤x)→ rd t2.M x=rd t.M x):=by
    refine ⟨_,rfl,?_⟩
    rw [Lvm.X.semXIR_ite]
    by_cases hpj:p=j
    · rw [if_neg (by rw [a1,if_pos hpj]; decide),sem_blk']; simp only [runPrims_nil]
      refine ⟨hM1,z1,fun q _ => by rw [if_pos hpj]; exact rdK_eq (k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),by rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hP],
        by rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hR],by rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hJ],fun x hx _ => k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))⟩
    · rw [if_pos (by rw [a1,if_neg hpj])]
      simp only [Lvm.X.semXIR_seq]
      have hM2:=inv_sem I (P := .blk [.op .add gK gR gJ]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM1
      have a2:rd (semXIR I (.blk [.op .add gK gR gJ]) t1).M gK=toWord (tB + N * p + j):=by
        rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
        rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hR,hJ,add_toWord]
      have k2 : ∀ r,r≠gK→ rd (semXIR I (.blk [.op .add gK gR gJ]) t1).M r=rd t1.M r :=
        fun r hr => rd_blk_keep I _ t1 (by simp [Prim.dst]; exact Ne.symm hr)
      have z2:=size_sem I (.blk [.op .add gK gR gJ]) t1
      generalize semXIR I (.blk [.op .add gK gR gJ]) t1=t2 at hM2 a2 k2 z2
      obtain ⟨m1,m2,hM3⟩:=load_sem I t2 hM2 (d:=gF) (p:=gK) (by decide) (by decide) a2 (by lia)
      have z3:=size_sem I (.load gF gK) t2
      generalize semXIR I (.load gF gK) t2=t3 at m1 m2 hM3 z3
      rw [k2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))] at m1
      have e3 : ∀ r,r≠gK→ r≠gE→ r≠gF→ rd t3.M r=rd t.M r :=
        fun r h1 h2 h3 => (m2 r h3).trans ((k2 r h1).trans (k1 r h2))
      have hM4:=inv_sem I (P := .blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),
        .op .add gS gS gK,.op .or gD gR gR,.const gA 1]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
      have b4:rd (semXIR I (.blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),
            .op .add gS gS gK,.op .or gD gR gR,.const gA 1]) t3).M gS=toWord (tB + N * j) ∧
          rd (semXIR I (.blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),
            .op .add gS gS gK,.op .or gD gR gR,.const gA 1]) t3).M gD=toWord (tB + N * p) ∧
          rd (semXIR I (.blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),
            .op .add gS gS gK,.op .or gD gR gR,.const gA 1]) t3).M gA=1:=by
        rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
        refine ⟨?_,?_,by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])⟩
        · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [e3 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hJ,mul_toWord,add_toWord,toWord_tB_add]
        · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,e3 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hR]
      have k4 : ∀ r,r≠gK→ r≠gS→ r≠gD→ r≠gA→ rd (semXIR I (.blk [.const gK (toWord N),
          .op .mul gS gJ gK,.const gK (toWord tB),.op .add gS gS gK,.op .or gD gR gR,.const gA 1]) t3).M r =
            rd t3.M r :=
        fun r h1 h2 h3 h4 => rd_blk_keep I _ t3 (by
          simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4⟩)
      have z4:=size_sem I (.blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),
        .op .add gS gS gK,.op .or gD gR gR,.const gA 1]) t3
      generalize semXIR I (.blk [.const gK (toWord N),.op .mul gS gJ gK,.const gK (toWord tB),
        .op .add gS gS gK,.op .or gD gR gR,.const gA 1]) t3=t4 at hM4 b4 k4 z4
      obtain ⟨b4s,b4d,b4a⟩:=b4
      have e4 : ∀ r,r≠gK→ r≠gE→ r≠gF→ r≠gS→ r≠gD→ r≠gA→ rd t4.M r=rd t.M r :=
        fun r h1 h2 h3 h4 h5 h6 => (k4 r h1 h4 h5 h6).trans (e3 r h1 h2 h3)
      have hdj:=fun q (hq:q < N) => row_disj (N:=N) (p:=p) (j:=j) hq hpj
      obtain ⟨n1,-,-,n4⟩:=linLoop_sem I t4 hM4 (n:=N) (d0:=tB + N * p) (s0:=tB + N * j)
        (by simp only [regs]; lia) (by lia) (by lia) (by simp only [regs]; lia) (by lia)
        (fun q hq => by rcases hdj q hq with h | h <;> lia) b4d b4s
      have fr5 : ∀ r,r < 256 → ¬ Writes (linLoop N) r→ rd (semXIR I (linLoop N) t4).M r=rd t4.M r :=
        fun r hr hw => frame I (linLoop N) t4 (wf_linLoop N) hM4 r hr hw
      refine ⟨inv_sem I (wf_linLoop N) hM4,by rw [size_sem,z4,z3,z2,z1],fun q hq => ?_,?_,?_,?_,
        fun x hx hx' => ?_⟩
      · rw [n1 q hq,if_neg hpj,rdK_one b4a,one_mul,rdK_eq (k4 gF (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega)))),
          rdK_eq m1,rdK_eq (e4 (tB + N * p + q) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),
          rdK_eq (e4 (tB + N * j + q) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
      · rw [fr5 _ (by decide) (nwr rfl),e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hP]
      · rw [fr5 _ (by decide) (nwr rfl),e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hR]
      · rw [fr5 _ (by decide) (nwr rfl),e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hJ]
      · rw [n4 x (by simp only [regs]; lia) hx',e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))]
  obtain ⟨t2,ht2,hM2,z2,w2,p2,r2,j2,f2⟩:=hbr
  rw [ht2]
  refine ⟨fun q hq => ?_,?_,?_,?_,fun x hx hx' => ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ t2 (by simp [Prim.dst]; refine ⟨?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),w2 q hq]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [rd_cOne hM2,p2,add_one_toWord]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [r2,add_toWord]; congr 1; ring
  · rw [rd_blk_keep I _ t2 (by simp [Prim.dst]; refine ⟨?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),j2]
  · rw [rd_blk_keep I _ t2 (by simp [Prim.dst]; refine ⟨?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),f2 x hx hx']
def updLoop (N tB:ℕ):XIR :=
  .seq (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) (.loopK gC2 gN2 (toWord N) (updBody N tB))
theorem wf_updLoop (N tB:ℕ):WF (updLoop N tB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
def updF (N tB j:ℕ) (M:Mem) (p q:ℕ):BF64 :=
  if p=j then rdK M (tB + N * p + q)
  else rdK M (tB + N * p + q) + rdK M (tB + N * p + j) * rdK M (tB + N * j + q)
theorem updLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {N tB j:ℕ}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 20) (hj:j < N)
    (htb:256≤tB) (hte:tB + N * N≤2 ^ 34) (hJ:rd s.M gJ=toWord j) :
    (∀ p < N,∀ q < N,rdK (semXIR I (updLoop N tB) s).M (tB + N * p + q)=updF N tB j s.M p q) ∧
    (∀ x,256≤x→(x < tB∨tB + N * N≤x)→ rd (semXIR I (updLoop N tB) s).M x=rd s.M x):=by
  have hs:256≤s.M.size:=by lia
  rw [updLoop,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0:rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M gP=toWord 0 ∧
      rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M gR=toWord tB ∧
      rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M gN2=toWord N:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_,?_⟩ <;> ((simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ r,r≠gP→ r≠gR→ r≠gN2 →
      rd (semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s).M r=rd s.M r :=
    fun r h1 h2 h3 => rd_blk_keep I _ s (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2,Ne.symm h3⟩)
  have z0:=size_sem I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s
  generalize semXIR I (.blk [.const gP 0,.const gR (toWord tB),.const gN2 (toWord N)]) s=s0 at hM0 b0 k0 z0
  obtain ⟨b0p,b0r,b0n⟩:=b0
  let P:ℕ→St→Prop:=fun p t => Inv t.M∧t.M.size=s.M.size ∧
    rd t.M gP=toWord p∧rd t.M gR=toWord (tB + N * p)∧rd t.M gJ=toWord j ∧
    (∀ x,256≤x→(x < tB∨tB + N * N≤x)→ rd t.M x=rd s.M x) ∧
    (∀ p' < N,∀ q < N,rdK t.M (tB + N * p' + q)=if p' < p then updF N tB j s.M p' q
      else rdK s.M (tB + N * p' + q))
  have hE : ∀ i,i≠gC2→i≠cTmp→ rd (entryK gC2 gN2 (toWord N) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK gC2 gN2 (toWord N) s0.M,s0.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,?_,?_,fun x hx _ => ?_,
      fun p' hp' q hq => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),b0p]
    · rw [hE _ (by decide) (by decide),b0r,Nat.mul_zero,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),k0 _ (by decide) (by decide) (by decide),hJ]
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k0 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))]
    · rw [if_neg (by lia),rdK_eq (hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),rdK_eq (k0 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
  have hstep : ∀ p t,p < N→P p t→P (p + 1) (decS gC2 (semXIR I (updBody N tB) t)):=by
    rintro p t hp ⟨i1,i2,i3,i4,i5,i6,i7⟩
    obtain ⟨b1,b2,b3,b4,b5⟩:=updBody_sem I t i1 (N:=N) (tB:=tB) (p:=p) (j:=j)
      (by lia) hN hp hj htb hte i3 i4 i5
    have bI:=inv_sem I (wf_updBody N tB) i1
    have dc : ∀ i,i≠gC2→ rd (decS gC2 (semXIR I (updBody N tB) t)).M i =
        rd (semXIR I (updBody N tB) t).M i:=fun i h => rd_decS (Ne.symm h) _
    have hrow : ∀ q < N,rdK t.M (tB + N * j + q)=rdK s.M (tB + N * j + q):=fun q hq => by
      rw [i7 j hj q hq]; split_ifs
      · simp only [updF,if_true]
      · rfl
    refine ⟨inv_decS bI (by decide),by rw [size_decS,size_sem,i2],?_,?_,?_,fun x hx hx' => ?_,
      fun p' hp' q hq => ?_⟩
    · rw [dc _ (by decide),b2]
    · rw [dc _ (by decide),b3]
    · rw [dc _ (by decide),b4]
    · have:=row_le hp
      rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),b5 x hx (by lia),i6 x hx hx']
    · rw [rdK_eq (dc _ (by have:=row_lt hp' hq; (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
      by_cases hpp:p'=p
      · subst hpp
        rw [b1 q hq,if_pos (Nat.lt_succ_self _)]
        have hjq:j < N:=hj
        rw [i7 p' hp' q hq,if_neg (lt_irrefl _)]
        unfold updF
        split_ifs with h
        · rfl
        · rw [i7 p' hp' j hj,if_neg (lt_irrefl _),hrow q hq]
      · have hd:=row_disj (N:=N) (p:=p) (j:=p') hq (Ne.symm hpp)
        rw [rdK_eq (b5 _ (by lia) (by rcases hd with h | h <;> lia)),i7 p' hp' q hq]
        by_cases hlt:p' < p
        · rw [if_pos hlt,if_pos (by lia)]
        · rw [if_neg hlt,if_neg (by lia)]
  have:=loopK_run I (updBody N tB) P s0 hM0 (by decide) (by decide) (by decide) b0n (by lia) h0 hstep
  obtain ⟨-,-,-,-,-,r6,r7⟩:=this
  exact ⟨fun p hp q hq => by rw [r7 p hp q hq,if_pos hp],r6⟩
def updU (N tB pB wB:ℕ):XIR :=
  .seq (.blk [.const gK (toWord wB),.op .add gK gK gJ]) (.seq (.load gW gK) (.seq (invK gIv gW)
    (.seq (.blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),.op .add gD gD gK,
      .const gS (toWord wB),.const gA 0,.op .or gF gIv gIv]) (.seq (linLoop N) (.seq (updLoop N tB)
    (.seq (.blk [.const gK (toWord pB),.op .add gK gK gJ,.const gW 1]) (.store gK gW)))))))
theorem wf_updU (N tB pB wB:ℕ):WF (updU N tB pB wB):=⟨(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl,(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl,wf_invK gIv gW (by decide),(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl,wf_linLoop N,wf_updLoop N tB,(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl,(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl⟩
theorem updU_sem (I:Array Word) (s:St) (hM:Inv s.M) {N tB pB wB j:ℕ}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 20) (hj:j < N)
    (htb:256≤tB) (hte:tB + N * N≤2 ^ 34) (hw:256≤wB) (hwe:wB + N≤2 ^ 34)
    (hpB:256≤pB + j) (hpe:pB + j < 2 ^ 34)
    (hdW:wB + N≤tB∨tB + N * N≤wB) (hdP:pB + j < tB∨tB + N * N≤pB + j)
    (hJ:rd s.M gJ=toWord j) :
    (∀ p < N,∀ q < N,rdK (semXIR I (updU N tB pB wB) s).M (tB + N * p + q) =
      if p=j then (rdK s.M (wB + j))⁻¹ * rdK s.M (wB + q)
      else rdK s.M (tB + N * p + q) + rdK s.M (tB + N * p + j) * ((rdK s.M (wB + j))⁻¹ * rdK s.M (wB + q))) ∧
    rd (semXIR I (updU N tB pB wB) s).M (pB + j)=1 ∧
    (∀ x,256≤x→(x < tB∨tB + N * N≤x)→x≠pB + j →
      rd (semXIR I (updU N tB pB wB) s).M x=rd s.M x):=by
  have hs:256≤s.M.size:=by lia
  have hjl:=row_le hj
  simp only [updU,Lvm.X.semXIR_seq]
  have hM1:=inv_sem I (P := .blk [.const gK (toWord wB),.op .add gK gK gJ])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have a1:rd (semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gJ]) s).M gK=toWord (wB + j):=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [hJ,add_toWord]
  have k1 : ∀ r,r≠gK→ rd (semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gJ]) s).M r=rd s.M r :=
    fun r hr => rd_blk_keep I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z1:=size_sem I (.blk [.const gK (toWord wB),.op .add gK gK gJ]) s
  generalize semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gJ]) s=s1 at hM1 a1 k1 z1
  obtain ⟨l1,l2,hM2⟩:=load_sem I s1 hM1 (d:=gW) (p:=gK) (by decide) (by decide) a1 (by lia)
  have z2:=size_sem I (.load gW gK) s1
  generalize semXIR I (.load gW gK) s1=s2 at l1 l2 hM2 z2
  rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))] at l1
  have i3:=invK_sem (I:=I) (s:=s2) hM2 (d:=gIv) (a:=gW) (by decide) (by decide)
  have f3 : ∀ i,(i < 5∨12≤ i)→i≠gIv→ rd (semXIR I (invK gIv gW) s2).M i=rd s2.M i :=
    fun i h1 h2 => by rw [invK,sem_blk]; exact invKC_frame _ _ h1 h2 _
  have hM3:=inv_sem I (wf_invK gIv gW (by decide)) hM2
  have z3:=size_sem I (invK gIv gW) s2
  generalize semXIR I (invK gIv gW) s2=s3 at i3 f3 hM3 z3
  rw [rdK_eq l1] at i3
  have e3 : ∀ r,(r < 5∨12≤r)→ r≠gK→ r≠gW→ r≠gIv→ rd s3.M r=rd s.M r :=
    fun r h1 h2 h3 h4 => (f3 r h1 h4).trans ((l2 r h3).trans (k1 r h2))
  have hM4:=inv_sem I (P := .blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),
    .op .add gD gD gK,.const gS (toWord wB),.const gA 0,.op .or gF gIv gIv])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
  have b4:rd (semXIR I (.blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),
        .op .add gD gD gK,.const gS (toWord wB),.const gA 0,.op .or gF gIv gIv]) s3).M gD=toWord (tB + N * j) ∧
      rd (semXIR I (.blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),
        .op .add gD gD gK,.const gS (toWord wB),.const gA 0,.op .or gF gIv gIv]) s3).M gS=toWord wB ∧
      rd (semXIR I (.blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),
        .op .add gD gD gK,.const gS (toWord wB),.const gA 0,.op .or gF gIv gIv]) s3).M gA=0 ∧
      rd (semXIR I (.blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),
        .op .add gD gD gK,.const gS (toWord wB),.const gA 0,.op .or gF gIv gIv]) s3).M gF=rd s3.M gIv:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    refine ⟨?_,by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),?_⟩
    · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [e3 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hJ,mul_toWord,add_toWord,toWord_tB_add]
    · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self]
  have k4 : ∀ r,r≠gK→ r≠gD→ r≠gS→ r≠gA→ r≠gF→ rd (semXIR I (.blk [.const gK (toWord N),
      .op .mul gD gJ gK,.const gK (toWord tB),.op .add gD gD gK,.const gS (toWord wB),.const gA 0,
      .op .or gF gIv gIv]) s3).M r=rd s3.M r :=
    fun r h1 h2 h3 h4 h5 => rd_blk_keep I _ s3 (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5⟩)
  have z4:=size_sem I (.blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),
    .op .add gD gD gK,.const gS (toWord wB),.const gA 0,.op .or gF gIv gIv]) s3
  generalize semXIR I (.blk [.const gK (toWord N),.op .mul gD gJ gK,.const gK (toWord tB),
    .op .add gD gD gK,.const gS (toWord wB),.const gA 0,.op .or gF gIv gIv]) s3=s4 at hM4 b4 k4 z4
  obtain ⟨b4d,b4s,b4a,b4f⟩:=b4
  have e4 : ∀ r,(r < 5∨12≤r)→ r≠gK→ r≠gW→ r≠gIv→ r≠gD→ r≠gS→ r≠gA→ r≠gF →
      rd s4.M r=rd s.M r :=
    fun r h1 h2 h3 h4 h5 h6 h7 h8 => (k4 r h2 h5 h6 h7 h8).trans (e3 r h1 h2 h3 h4)
  obtain ⟨n1,-,-,n4⟩:=linLoop_sem I s4 hM4 (n:=N) (d0:=tB + N * j) (s0:=wB)
    (by simp only [regs]; lia) (by lia) (by lia) (by simp only [regs]; lia) (by lia)
    (fun q hq => by rcases hdW with h | h <;> lia) b4d b4s
  have fr5 : ∀ r,r < 256 → ¬ Writes (linLoop N) r→ rd (semXIR I (linLoop N) s4).M r=rd s4.M r :=
    fun r hr hw => frame I (linLoop N) s4 (wf_linLoop N) hM4 r hr hw
  have hM5:=inv_sem I (wf_linLoop N) hM4
  have z5:=size_sem I (linLoop N) s4
  generalize semXIR I (linLoop N) s4=s5 at n1 n4 fr5 hM5 z5
  have hJ5:rd s5.M gJ=toWord j:=by
    rw [fr5 _ (by decide) (nwr rfl),e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hJ]
  have h5 : ∀ x,256≤x→(x < tB + N * j∨tB + N * j + N≤x)→ rd s5.M x=rd s.M x:=fun x hx hx' => by
    rw [n4 x (by simp only [regs]; lia) hx',e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | lia | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))]
  have r5 : ∀ q < N,rdK s5.M (tB + N * j + q)=(rdK s.M (wB + j))⁻¹ * rdK s.M (wB + q):=fun q hq => by
    rw [n1 q hq,rdK_zero b4a,zero_mul,zero_add,rdK_eq b4f,i3,
      rdK_eq (e4 (wB + q) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | lia | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
  obtain ⟨u1,u2⟩:=updLoop_sem I s5 hM5 (N:=N) (tB:=tB) (j:=j) (by lia) hN hj htb hte hJ5
  have hM6:=inv_sem I (wf_updLoop N tB) hM5
  have z6:=size_sem I (updLoop N tB) s5
  have fr6 : ∀ r,r < 256 → ¬ Writes (updLoop N tB) r→ rd (semXIR I (updLoop N tB) s5).M r=rd s5.M r :=
    fun r hr hw => frame I _ s5 (wf_updLoop N tB) hM5 r hr hw
  generalize semXIR I (updLoop N tB) s5=s6 at u1 u2 hM6 z6 fr6
  have hJ6:rd s6.M gJ=toWord j:=by rw [fr6 _ (by decide) (nwr rfl),hJ5]
  have hM7:=inv_sem I (P := .blk [.const gK (toWord pB),.op .add gK gK gJ,.const gW 1])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM6
  have b7:rd (semXIR I (.blk [.const gK (toWord pB),.op .add gK gK gJ,.const gW 1]) s6).M gK =
        toWord (pB + j) ∧
      rd (semXIR I (.blk [.const gK (toWord pB),.op .add gK gK gJ,.const gW 1]) s6).M gW=1:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    refine ⟨?_,by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])⟩
    (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [hJ6,add_toWord]
  have k7 : ∀ r,r≠gK→ r≠gW →
      rd (semXIR I (.blk [.const gK (toWord pB),.op .add gK gK gJ,.const gW 1]) s6).M r=rd s6.M r :=
    fun r h1 h2 => rd_blk_keep I _ s6 (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2⟩)
  have z7:=size_sem I (.blk [.const gK (toWord pB),.op .add gK gK gJ,.const gW 1]) s6
  generalize semXIR I (.blk [.const gK (toWord pB),.op .add gK gK gJ,.const gW 1]) s6=s7 at hM7 b7 k7 z7
  obtain ⟨b7k,b7w⟩:=b7
  obtain ⟨c1,c2,-⟩:=store_sem I s7 hM7 (p:=gK) (v:=gW) (x:=pB + j) (by decide) (by decide) b7k
    (by simp only [regs]; lia) (by lia) (by lia)
  refine ⟨fun p hp q hq => ?_,by rw [c1,b7w],fun x hx hx' hxp => ?_⟩
  · have hrl:=row_lt hp hq
    rw [rdK_eq (c2 _ (by rcases hdP with h | h <;> lia) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),rdK_eq (k7 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),u1 p hp q hq]
    unfold updF
    by_cases hpj:p=j
    · subst hpj; rw [if_pos rfl,if_pos rfl,r5 q hq]
    · have hd:=row_disj (N:=N) (p:=j) (j:=p) hq (Ne.symm hpj)
      have hd':=row_disj (N:=N) (p:=j) (j:=p) hj (Ne.symm hpj)
      rw [if_neg hpj,if_neg hpj,r5 q hq,rdK_eq (h5 _ (by lia) (by rcases hd with h | h <;> lia)),
        rdK_eq (h5 _ (by lia) (by rcases hd' with h | h <;> lia))]
  · rw [c2 x hxp (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k7 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),u2 x hx hx',h5 x hx (by lia)]
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset
attribute [local irreducible] entryK storeM
def GRel (N tB pB:ℕ) (M:Mem) (st:Gauss.GS BF64):Prop :=
  (∀ p < N,∀ q < N,rdK M (tB + N * p + q)=st.T p q) ∧
  (∀ p < N,rd M (pB + p)=if st.piv p then 1 else 0)
def GEq (N:ℕ) (st st':Gauss.GS BF64):Prop :=
  (∀ p < N,∀ q < N,st.T p q=st'.T p q)∧(∀ p < N,st.piv p=st'.piv p)
theorem GRel.of_geq {N tB pB:ℕ} {M:Mem} {st st':Gauss.GS BF64} (h:GRel N tB pB M st) (e:GEq N st st') :
    GRel N tB pB M st' :=
  ⟨fun p hp q hq => (h.1 p hp q hq).trans (e.1 p hp q hq),fun p hp => by rw [h.2 p hp,e.2 p hp]⟩
theorem firstNZ_congr {N:ℕ} {w w':ℕ→BF64} (h : ∀ q < N,w q=w' q) :
    Gauss.firstNZ N w=Gauss.firstNZ N w':=by
  have key : ∀ n≤N,Gauss.firstNZ n w=Gauss.firstNZ n w':=by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [firstNZ_succ,firstNZ_succ,ih (by lia),h n (by lia)]
  exact key N le_rfl
theorem pivs_congr {N:ℕ} {st st':Gauss.GS BF64} (e:GEq N st st'):Gauss.pivs N st=Gauss.pivs N st':=by
  unfold Gauss.pivs
  exact Finset.filter_congr fun p hp => by rw [e.2 p (mem_range.1 hp)]
theorem gred_congr {N:ℕ} {st st':Gauss.GS BF64} {v v':ℕ→BF64} (e:GEq N st st')
    (hv : ∀ j < N,v j=v' j) : ∀ q < N,Gauss.gred N st v q=Gauss.gred N st' v' q:=by
  intro q hq
  simp only [Gauss.gred]
  rw [hv q hq,pivs_congr e]
  refine congrArg (v' q - ·) (Finset.sum_congr rfl fun p hp => ?_)
  have hp':=(Gauss.mem_pivs.1 hp).1
  rw [hv p hp',e.1 p hp' q hq]
theorem gstep_congr {N:ℕ} {st st':Gauss.GS BF64} {v v':ℕ→BF64} (e:GEq N st st')
    (hv : ∀ j < N,v j=v' j):GEq N (Gauss.gstep N st v) (Gauss.gstep N st' v'):=by
  have hg:=gred_congr e hv
  have hf:=firstNZ_congr hg
  unfold Gauss.gstep
  rw [hf]
  cases h:Gauss.firstNZ N (Gauss.gred N st' v') with
  | none => exact e
  | some j =>
    have hj:=(Gauss.firstNZ_some h).1
    refine ⟨fun p hp q hq => ?_,fun p hp => ?_⟩
    · simp only
      rw [hg j hj,hg q hq,e.1 p hp q hq,e.1 p hp j hj]
    · simp only [Function.update_apply]
      split_ifs; · rfl
      exact e.2 p hp
theorem gauss_congr {N:ℕ} {A A':ℕ→ℕ→BF64} : ∀ k,(∀ i < k,∀ j < N,A i j=A' i j) →
    GEq N (Gauss.gauss N A k) (Gauss.gauss N A' k)
  | 0,_ => ⟨fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  | k + 1,h => gstep_congr (gauss_congr k fun i hi j hj => h i (by lia) j hj) (h k (by lia))
theorem gred_char2 (N:ℕ) (st:Gauss.GS BF64) (v:ℕ→BF64) (q:ℕ) :
    Gauss.gred N st v q=v q + ∑ p∈range N,(if st.piv p then v p * st.T p q else 0):=by
  simp only [Gauss.gred,Gauss.pivs,Finset.sum_filter,CharTwo.sub_eq_add]
theorem wf_redLoop (N tB pB wB:ℕ):WF (redLoop N tB pB wB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
def rowIR (N aS gB:ℕ):XIR :=
  .seq (copyRow N (gB + N * N + N)) (.seq (redLoop N gB (gB + N * N) (gB + N * N + N))
    (.seq (findLoop N (gB + N * N + N)) (.seq (.ite gFd (updU N gB (gB + N * N) (gB + N * N + N)) (.blk []))
      (.blk [.const gK (toWord aS),.op .add gRA gRA gK]))))
theorem wf_rowIR (N aS gB:ℕ):WF (rowIR N aS gB):=⟨wf_copyRow ..,wf_redLoop ..,wf_findLoop ..,⟨wf_updU ..,(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl⟩,(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl⟩
theorem rowIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {N aS gB ra:ℕ} {st:Gauss.GS BF64}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 20) (hg:256≤gB) (hge:gB + N * N + 2 * N≤2 ^ 34)
    (hra:256≤ra) (hrae:ra + N≤2 ^ 34) (hdis:ra + N≤gB∨gB + N * N + 2 * N≤ra)
    (hRA:rd s.M gRA=toWord ra) (hG:GRel N gB (gB + N * N) s.M st) :
    GRel N gB (gB + N * N) (semXIR I (rowIR N aS gB) s).M (Gauss.gstep N st (fun j ↦ rdK s.M (ra + j))) ∧
    rd (semXIR I (rowIR N aS gB) s).M gRA=toWord (ra + aS) ∧
    (∀ x,256≤x→(x < gB∨gB + N * N + 2 * N≤x)→ rd (semXIR I (rowIR N aS gB) s).M x=rd s.M x) ∧
    Inv (semXIR I (rowIR N aS gB) s).M∧(semXIR I (rowIR N aS gB) s).M.size=s.M.size:=by
  have hs:256≤s.M.size:=hM.1
  set tB:=gB
  set pB:=gB + N * N
  set wB:=gB + N * N + N
  have tp:tB≤pB:=Nat.le_add_right _ _
  have pw:pB≤wB:=Nat.le_add_right _ _
  have tw:=tp.trans pw
  have hpB:=hg.trans tp
  have hw:=hg.trans tw
  have endW:wB+N=gB+N*N+2*N:=by
    rw [two_mul,← Nat.add_assoc]
  have we: wB+N≤2^34:=endW.le.trans hge
  have wb:= (Nat.le_add_right wB N).trans we
  have disA:ra+N≤wB∨wB+N≤ra:=
    hdis.imp (fun l => l.trans tw) (fun r => endW.le.trans r)
  have table {p q:ℕ} (hp:p < N) (hq:q < N) :
      256≤tB+N*p+q ∧ tB+N*p+q < wB:=by
    rw [Nat.add_assoc]
    exact ⟨hg.trans (Nat.le_add_right _ _),(Nat.add_lt_add_left (row_lt hp hq) tB).trans_le pw⟩
  have pivot {p:ℕ} (hp:p < N) : 256≤pB+p ∧ pB+p < wB:=
    ⟨hpB.trans (Nat.le_add_right _ _),Nat.add_lt_add_left hp pB⟩
  set v:ℕ→BF64:=fun j ↦ rdK s.M (ra + j)
  simp only [rowIR,Lvm.X.semXIR_seq]
  obtain ⟨c1,c2⟩:=copyRow_sem I s hM (N:=N) (wB:=wB) (ra:=ra) hsz hw we hra hrae disA hRA
  have hM1:=inv_sem I (wf_copyRow N wB) hM
  have z1:=size_sem I (copyRow N wB) s
  have fr1 : ∀ r,r < 256 → ¬ Writes (copyRow N wB) r→ rd (semXIR I (copyRow N wB) s).M r=rd s.M r :=
    fun r hr hw => frame I _ s (wf_copyRow N wB) hM r hr hw
  generalize semXIR I (copyRow N wB) s=s1 at c1 c2 hM1 z1 fr1
  have hRA1:rd s1.M gRA=toWord ra:=by rw [fr1 _ (by decide) (nwr rfl),hRA]
  have hpiv1 : ∀ p < N,rd s1.M (pB + p)=if st.piv p then 1 else 0:=fun p hp => by
    rw [c2 _ (pivot hp).1 (Or.inl (pivot hp).2),hG.2 p hp]
  obtain ⟨d1,d2,d3⟩:=redLoop_sem I s1 hM1 (N:=N) (tB:=tB) (pB:=pB) (wB:=wB) (ra:=ra)
    (by rw [z1];exact hsz) hN hw we hpB wb hra hrae hg (pw.trans wb)
    (Or.inr pw) (Or.inl le_rfl) disA hRA1 (fun p hp => by rw [hpiv1 p hp]; split_ifs <;> simp)
  have hM2:=inv_sem I (wf_redLoop N tB pB wB) hM1
  have z2:=size_sem I (redLoop N tB pB wB) s1
  have fr2 : ∀ r,r < 256 → ¬ Writes (redLoop N tB pB wB) r →
      rd (semXIR I (redLoop N tB pB wB) s1).M r=rd s1.M r :=
    fun r hr hw => frame I _ s1 (wf_redLoop N tB pB wB) hM1 r hr hw
  generalize semXIR I (redLoop N tB pB wB) s1=s2 at d1 d2 d3 hM2 z2 fr2
  have hw2 : ∀ q < N,rdK s2.M (wB + q)=Gauss.gred N st v q:=fun q hq => by
    rw [d1 q hq,gred_char2,c1 q hq]
    refine congrArg (v q + ·) (Finset.sum_congr rfl fun p hp => ?_)
    have hp':=mem_range.1 hp
    obtain ⟨reg,lt⟩:=table hp' hq
    have ha:ra+p < wB∨wB+N≤ra+p:=
      disA.imp (fun l => (Nat.add_lt_add_left hp' ra).trans_le l)
        (fun r => r.trans (Nat.le_add_right _ _))
    rw [hpiv1 p hp',rdK_eq (c2 (ra + p) (hra.trans (Nat.le_add_right _ _)) ha),
      rdK_eq (c2 _ reg (Or.inl lt)),hG.1 p hp' q hq]
    by_cases h:st.piv p
    · rw [if_pos h,if_pos h,if_neg (by decide)]
    · rw [if_neg h,if_neg h,if_pos rfl]
  obtain ⟨f1,f2⟩:=findLoop_sem I s2 hM2 (N:=N) (wB:=wB) (by rw [z2,z1];exact hsz) hN hw we
  rw [firstNZ_congr hw2] at f1
  have hM3:=inv_sem I (wf_findLoop N wB) hM2
  have z3:=size_sem I (findLoop N wB) s2
  have fr3 : ∀ r,r < 256 → ¬ Writes (findLoop N wB) r→ rd (semXIR I (findLoop N wB) s2).M r=rd s2.M r :=
    fun r hr hw => frame I _ s2 (wf_findLoop N wB) hM2 r hr hw
  generalize semXIR I (findLoop N wB) s2=s3 at f1 f2 hM3 z3 fr3
  have hRA3:rd s3.M gRA=toWord ra:=by
    rw [fr3 _ (by decide) (nwr rfl),d3]
  have hT3 : ∀ p < N,∀ q < N,rdK s3.M (tB + N * p + q)=st.T p q:=fun p hp q hq => by
    obtain ⟨reg,lt⟩:=table hp hq
    rw [rdK_eq (f2 _ reg),rdK_eq (d2 _ reg (Or.inl lt)),rdK_eq (c2 _ reg (Or.inl lt)),
      hG.1 p hp q hq]
  have hP3 : ∀ p < N,rd s3.M (pB + p)=if st.piv p then 1 else 0:=fun p hp => by
    rw [f2 _ (pivot hp).1,d2 _ (pivot hp).1 (Or.inl (pivot hp).2),hpiv1 p hp]
  have hW3 : ∀ q < N,rdK s3.M (wB + q)=Gauss.gred N st v q:=fun q hq => by
    rw [rdK_eq (f2 _ (hw.trans (Nat.le_add_right _ _))),hw2 q hq]
  have hX3 : ∀ x,256≤x→(x < gB∨gB + N * N + 2 * N≤x)→ rd s3.M x=rd s.M x:=fun x hx hx' => by
    have hsafe:=avoid_segment tw endW.le hx'
    rw [f2 x hx,d2 x hx hsafe,c2 x hx hsafe]
  have hR4 : ∃ s4:St,semXIR I (.ite gFd (updU N tB pB wB) (.blk [])) s3=s4∧Inv s4.M ∧
      s4.M.size=s.M.size∧GRel N gB (gB + N * N) s4.M (Gauss.gstep N st v)∧rd s4.M gRA=toWord ra ∧
      (∀ x,256≤x→(x < gB∨gB + N * N + 2 * N≤x)→ rd s4.M x=rd s.M x):=by
    refine ⟨_,rfl,?_⟩
    rw [Lvm.X.semXIR_ite]
    unfold Gauss.gstep
    revert f1
    cases h:Gauss.firstNZ N (Gauss.gred N st v) with
    | none =>
      intro f1
      rw [if_pos (show rd s3.M gFd=0 from f1),sem_blk']; simp only [runPrims_nil]
      exact ⟨hM3,by rw [z3,z2,z1],⟨hT3,hP3⟩,hRA3,hX3⟩
    | some j =>
      intro f1
      obtain ⟨f1a,f1b⟩:rd s3.M gFd=1∧rd s3.M gJ=toWord j:=f1
      have hj:=(Gauss.firstNZ_some h).1
      rw [if_neg (by rw [f1a]; decide)]
      obtain ⟨u1,u2,u3⟩:=updU_sem I s3 hM3 (N:=N) (tB:=tB) (pB:=pB) (wB:=wB) (j:=j)
        (by rw [z3,z2,z1];exact hsz) hN hj hg (pw.trans wb) hw we (pivot hj).1
        ((pivot hj).2.trans_le wb) (Or.inr pw) (Or.inr (Nat.le_add_right _ _)) f1b
      have hM4:=inv_sem I (wf_updU N tB pB wB) hM3
      refine ⟨hM4,by rw [size_sem,z3,z2,z1],⟨fun p hp q hq => ?_,fun p hp => ?_⟩,?_,fun x hx hx' => ?_⟩
      · rw [u1 p hp q hq]
        simp only
        split_ifs
        · rw [hW3 j hj,hW3 q hq]
        · rw [hT3 p hp q hq,hT3 p hp j hj,hW3 j hj,hW3 q hq,CharTwo.sub_eq_add]
      · simp only [Function.update_apply]
        by_cases hpj:p=j
        · subst hpj; rw [if_pos rfl,if_pos rfl]; exact u2
        · rw [if_neg hpj,u3 _ (pivot hp).1 (Or.inr (Nat.le_add_right _ _))
            (fun h => hpj (Nat.add_left_cancel h)),hP3 p hp]
      · rw [frame I _ s3 (wf_updU N tB pB wB) hM3 _ (by decide) (nwr rfl),hRA3]
      · have pe:=pw.trans ((Nat.le_add_right wB N).trans endW.le)
        have ne:x≠pB+j:=hx'.elim
          (fun l => Nat.ne_of_lt (l.trans_le (tp.trans (Nat.le_add_right _ _))))
          (fun r => Nat.ne_of_gt ((pivot hj).2.trans_le (((Nat.le_add_right wB N).trans endW.le).trans r)))
        rw [u3 x hx (avoid_segment le_rfl pe hx') ne,hX3 x hx hx']
  obtain ⟨s4,hs4,hM4,z4,hG4,hRA4,hX4⟩:=hR4
  rw [hs4]
  refine ⟨⟨fun p hp q hq => ?_,fun p hp => ?_⟩,?_,fun x hx hx' => ?_,?_,?_⟩
  · rw [rdK_eq (rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),hG4.1 p hp q hq]
  · rw [rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),hG4.2 p hp]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [hRA4,add_toWord]
  · rw [rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),hX4 x hx hx']
  · exact inv_sem I (P := .blk [.const gK (toWord aS),.op .add gRA gRA gK])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM4
  · rw [size_sem,z4]
def gaussIR (N rows mA gB:ℕ):XIR :=
  .seq (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,.const gF 0])
    (.seq (linLoop (N * N + N)) (.seq (.blk [.const gRA (toWord mA),.const gN0 (toWord rows)])
      (.loopK gC0 gN0 (toWord rows) (rowIR N N gB))))
theorem wf_gaussIR (N rows mA gB:ℕ):WF (gaussIR N rows mA gB) :=
  by
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl,wf_linLoop _,(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl,by decide,by decide,?_,wf_rowIR ..⟩
  simp only [rowIR,updU,Writes,notw_invK (q:=gC0) (d:=gIv) (by decide) (by decide),not_or]
  repeat' apply And.intro
  all_goals first | (rw [← Lvm6.Subfield32.Static.writesB_iff];exact Bool.false_ne_true) | simp +decide [Prim.dst]
theorem gaussIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {N rows mA gB:ℕ} {A:ℕ→ℕ→BF64}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 20) (hrows:rows < 2 ^ 20) (hg:256≤gB)
    (hge:gB + N * N + 2 * N≤2 ^ 34) (hm:256≤mA) (hme:mA + N * rows≤2 ^ 34)
    (hdis:mA + N * rows≤gB∨gB + N * N + 2 * N≤mA)
    (hA : ∀ i < rows,∀ j < N,rdK s.M (mA + N * i + j)=A i j) :
    GRel N gB (gB + N * N) (semXIR I (gaussIR N rows mA gB) s).M (Gauss.gauss N A rows) ∧
    (∀ x,256≤x→(x < gB∨gB + N * N + 2 * N≤x)→ rd (semXIR I (gaussIR N rows mA gB) s).M x=rd s.M x) ∧
    Inv (semXIR I (gaussIR N rows mA gB) s).M∧(semXIR I (gaussIR N rows mA gB) s).M.size=s.M.size:=by
  have hs:256≤s.M.size:=by lia
  simp only [gaussIR,Lvm.X.semXIR_seq]
  have hM1:=inv_sem I (P := .blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,
    .const gF 0]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b1:rd (semXIR I (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,
        .const gF 0]) s).M gD=toWord gB ∧
      rd (semXIR I (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,
        .const gF 0]) s).M gS=toWord (gB + N * N + N) ∧
      rd (semXIR I (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,
        .const gF 0]) s).M gA=0 ∧
      rd (semXIR I (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,
        .const gF 0]) s).M gF=0:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_,?_,?_⟩ <;> (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
  have z1:=size_sem I (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,
    .const gF 0]) s
  have k1 : ∀ x,256≤x→ rd (semXIR I (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),
      .const gA 0,.const gF 0]) s).M x=rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_,?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))
  generalize semXIR I (.blk [.const gD (toWord gB),.const gS (toWord (gB + N * N + N)),.const gA 0,
    .const gF 0]) s=s1 at hM1 b1 z1 k1
  obtain ⟨b1d,b1s,b1a,b1f⟩:=b1
  obtain ⟨l1,-,-,l4⟩:=linLoop_sem I s1 hM1 (n:=N * N + N) (d0:=gB) (s0:=gB + N * N + N)
    (by simp only [regs]; lia) (by lia) (by lia) (by simp only [regs]; lia) (by lia)
    (fun q hq => Or.inr (by lia)) b1d b1s
  have hM2:=inv_sem I (wf_linLoop (N * N + N)) hM1
  have z2:=size_sem I (linLoop (N * N + N)) s1
  generalize semXIR I (linLoop (N * N + N)) s1=s2 at l1 l4 hM2 z2
  have hz2 : ∀ q < N * N + N,rdK s2.M (gB + q)=0:=fun q hq => by
    rw [l1 q hq,rdK_zero b1a,rdK_zero b1f,zero_mul,zero_mul,add_zero]
  have hk2 : ∀ x,256≤x→(x < gB∨gB + N * N + N≤x)→ rd s2.M x=rd s.M x:=fun x hx hx' => by
    rw [l4 x (by simp only [regs]; lia) (by lia),k1 x hx]
  have hM3:=inv_sem I (P := .blk [.const gRA (toWord mA),.const gN0 (toWord rows)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
  have b3:rd (semXIR I (.blk [.const gRA (toWord mA),.const gN0 (toWord rows)]) s2).M gRA=toWord mA ∧
      rd (semXIR I (.blk [.const gRA (toWord mA),.const gN0 (toWord rows)]) s2).M gN0=toWord rows:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_⟩ <;> (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
  have z3:=size_sem I (.blk [.const gRA (toWord mA),.const gN0 (toWord rows)]) s2
  have k3 : ∀ x,256≤x→ rd (semXIR I (.blk [.const gRA (toWord mA),.const gN0 (toWord rows)]) s2).M x =
      rd s2.M x :=
    fun x hx => rd_blk_keep I _ s2 (by simp [Prim.dst]; refine ⟨?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))
  generalize semXIR I (.blk [.const gRA (toWord mA),.const gN0 (toWord rows)]) s2=s3 at hM3 b3 z3 k3
  obtain ⟨b3r,b3n⟩:=b3
  let A':ℕ→ℕ→BF64:=fun i j ↦ rdK s.M (mA + N * i + j)
  let P:ℕ→St→Prop:=fun i t => Inv t.M∧t.M.size=s.M.size∧rd t.M gRA=toWord (mA + N * i) ∧
    GRel N gB (gB + N * N) t.M (Gauss.gauss N A' i) ∧
    (∀ x,256≤x→(x < gB∨gB + N * N + 2 * N≤x)→ rd t.M x=rd s.M x)
  have hE : ∀ i,i≠gC0→i≠cTmp→ rd (entryK gC0 gN0 (toWord rows) s3.M) i=rd s3.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK gC0 gN0 (toWord rows) s3.M,s3.o⟩:=by
    refine ⟨inv_entryK hM3 (by decide),by simp only [size_entryK,z3,z2,z1],?_,⟨fun p hp q hq => ?_,
      fun p hp => ?_⟩,fun x hx hx' => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),b3r,Nat.mul_zero,Nat.add_zero]
    · have:=row_lt hp hq
      rw [rdK_eq (hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),rdK_eq (k3 _ (by lia)),add_assoc,hz2 _ (by lia)]; rfl
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k3 _ (by lia),← rdK_eq_zero_iff.1 (hz2 (N * N + p) (by lia))]
      · simp only [Gauss.gauss,Bool.false_eq_true,if_false]; rw [add_assoc]
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k3 x hx,hk2 x hx (by lia)]
  have hstep : ∀ i t,i < rows→P i t→P (i + 1) (decS gC0 (semXIR I (rowIR N N gB) t)):=by
    rintro i t hi ⟨i1,i2,i3,i4,i5⟩
    have hil:N * i + N≤N * rows:=by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left N hi
    have left:mA≤mA+N*i:=Nat.le_add_right _ _
    have right:mA+N*i+N≤mA+N*rows:=by rw [Nat.add_assoc];exact Nat.add_le_add_left hil _
    have apart:=hdis.imp (fun l => right.trans l) (fun r => r.trans left)
    obtain ⟨r1,r2,r3,r4,r5⟩:=rowIR_sem I t i1 (N:=N) (aS:=N) (gB:=gB) (ra:=mA + N * i)
      (st:=Gauss.gauss N A' i) (by rw [i2];exact hsz) hN hg hge (hm.trans left)
      (right.trans hme) apart i3 i4
    have dc : ∀ x,x≠gC0→ rd (decS gC0 (semXIR I (rowIR N N gB) t)).M x=rd (semXIR I (rowIR N N gB) t).M x :=
      fun x h => rd_decS (Ne.symm h) _
    have hrow:GEq N (Gauss.gstep N (Gauss.gauss N A' i) fun j ↦ rdK t.M (mA + N * i + j))
        (Gauss.gauss N A' (i + 1)) :=
      gstep_congr ⟨fun _ _ _ _ => rfl,fun _ _ => rfl⟩ fun j hj =>
        rdK_eq (i5 _ ((hm.trans left).trans (Nat.le_add_right _ _))
          (apart.imp (fun l => (Nat.add_lt_add_left hj _).trans_le l)
            (fun r => r.trans (Nat.le_add_right _ _))))
    refine ⟨inv_decS r4 (by decide),by rw [size_decS,r5,i2],?_,⟨fun p hp q hq => ?_,fun p hp => ?_⟩,
      fun x hx hx' => ?_⟩
    · rw [dc _ (by decide),r2,Nat.mul_succ,Nat.add_assoc]
    · have:=row_lt hp hq
      rw [rdK_eq (dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),r1.1 p hp q hq,hrow.1 p hp q hq]
    · rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),r1.2 p hp,hrow.2 p hp]
    · rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),r3 x hx hx',i5 x hx hx']
  have:=loopK_run I (rowIR N N gB) P s3 hM3 (by decide) (by decide) (by decide) b3n (by lia) h0 hstep
  obtain ⟨p1,p2,-,p4,p5⟩:=this
  exact ⟨p4.of_geq (gauss_congr rows hA),p5,p1,p2⟩
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset
attribute [local irreducible] entryK storeM
def findZBody (wB:ℕ):XIR :=
  .seq (.blk [.const gK (toWord wB),.op .add gK gK gQ]) (.seq (.load gW gK)
    (.seq (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ,.const gFd 1])))
      (.blk [.op .add gQ gQ cOne])))
def findZLoop (N wB:ℕ):XIR :=
  .seq (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)])
    (.loopK gC3 gN3 (toWord N) (findZBody wB))
theorem wf_findZBody (wB:ℕ):WF (findZBody wB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem wf_findZLoop (N wB:ℕ):WF (findZLoop N wB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem findZLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {N wB:ℕ}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 20) (hw:256≤wB) (hwe:wB + N≤2 ^ 34) :
    FindOK (semXIR I (findZLoop N wB) s).M (Gauss.firstNZ N (fun q ↦ if rd s.M (wB + q)=0 then (1:BF64) else 0)) ∧
    (∀ x,256≤x→ rd (semXIR I (findZLoop N wB) s).M x=rd s.M x):=by
  have hs:256≤s.M.size:=by lia
  rw [findZLoop,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0:rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M gFd=0 ∧
      rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M gQ=toWord 0 ∧
      rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M gN3=toWord N:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_,?_⟩ <;> ((simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); try rfl)
  have k0 : ∀ x,256≤x →
      rd (semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s).M x=rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; refine ⟨?_,?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))
  have z0:=size_sem I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s
  generalize semXIR I (.blk [.const gFd 0,.const gJ 0,.const gQ 0,.const gN3 (toWord N)]) s=s0
    at hM0 b0 k0 z0
  obtain ⟨b1,b2,b3⟩:=b0
  set w:ℕ→BF64:=fun q ↦ if rd s.M (wB + q)=0 then (1:BF64) else 0
  let P:ℕ→St→Prop:=fun q t => Inv t.M∧t.M.size=s.M.size∧rd t.M gQ=toWord q ∧
    (∀ x,256≤x→ rd t.M x=rd s.M x)∧FindOK t.M (Gauss.firstNZ q w)
  have hE : ∀ i,i≠gC3→i≠cTmp→ rd (entryK gC3 gN3 (toWord N) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK gC3 gN3 (toWord N) s0.M,s0.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,fun x hx => ?_,?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),b2]
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k0 x hx]
    · show rd _ gFd=0
      rw [hE _ (by decide) (by decide),b1]
  have hstep : ∀ q t,q < N→P q t→P (q + 1) (decS gC3 (semXIR I (findZBody wB) t)):=by
    rintro q t hq ⟨i1,i2,i3,i4,i5⟩
    have dc : ∀ i,i≠gC3→ rd (decS gC3 (semXIR I (findZBody wB) t)).M i =
        rd (semXIR I (findZBody wB) t).M i:=fun i h => rd_decS (Ne.symm h) _
    simp only [findZBody,Lvm.X.semXIR_seq] at dc ⊢
    have hM1:=inv_sem I (P := .blk [.const gK (toWord wB),.op .add gK gK gQ])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) i1
    have a1:rd (semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t).M gK=toWord (wB + q):=by
      rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [i3,add_toWord]
    have k1 : ∀ r,r≠gK→ rd (semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t).M r=rd t.M r :=
      fun r hr => rd_blk_keep I _ t (by simp [Prim.dst]; exact Ne.symm hr)
    have z1:=size_sem I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t
    generalize semXIR I (.blk [.const gK (toWord wB),.op .add gK gK gQ]) t=t1 at hM1 a1 k1 z1 dc
    obtain ⟨l1,l2,hM2⟩:=load_sem I t1 hM1 (d:=gW) (p:=gK) (by decide) (by decide) a1 (by lia)
    have z2:=size_sem I (.load gW gK) t1
    generalize semXIR I (.load gW gK) t1=t2 at l1 l2 hM2 z2 dc
    rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),i4 _ (by lia)] at l1
    have e2 : ∀ r,r≠gK→ r≠gW→ rd t2.M r=rd t.M r:=fun r h1 h2 => (l2 r h2).trans (k1 r h1)
    have hbr : ∀ r,r≠gJ→ r≠gFd →
        rd (semXIR I (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ,.const gFd 1]))) t2).M r =
          rd t2.M r:=by
      intro r h1 h2
      rw [Lvm.X.semXIR_ite]; split
      · rw [Lvm.X.semXIR_ite]; split
        · exact rd_blk_keep I _ t2 (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2⟩)
        · rfl
      · rfl
    have hfd:FindOK (semXIR I (.ite gFd (.blk []) (.ite gW (.blk [])
        (.blk [.op .or gJ gQ gQ,.const gFd 1]))) t2).M (Gauss.firstNZ (q + 1) w):=by
      rw [firstNZ_succ]
      have hfd2:rd t2.M gFd=rd t.M gFd:=e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega)))
      have hj2:rd t2.M gJ=rd t.M gJ:=e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega)))
      have hq2:rd t2.M gQ=toWord q:=by rw [e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),i3]
      have hs2:256≤t2.M.size:=by lia
      revert i5
      cases Gauss.firstNZ q w with
      | some j =>
        rintro ⟨f1,f2⟩
        rw [Lvm.X.semXIR_ite,if_neg (by rw [hfd2,f1]; decide)]
        rw [sem_blk']; simp only [runPrims_nil]
        exact ⟨by rw [hfd2,f1],by rw [hj2,f2]⟩
      | none =>
        intro f0
        rw [Lvm.X.semXIR_ite,if_pos (by rw [hfd2]; exact f0),Lvm.X.semXIR_ite]
        by_cases hr:rd s.M (wB + q)=0
        · have hwq:w q≠0:=by simp only [w,if_pos hr]; exact one_ne_zero
          rw [if_pos (by rw [l1]; exact hr)]
          simp only [ne_eq,hwq,not_false_eq_true,if_true]
          rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
          refine ⟨by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),?_⟩
          (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,hq2]
        · have hwq:w q=0:=by simp only [w,if_neg hr]
          rw [if_neg (by rw [l1]; exact hr)]
          simp only [hwq,ne_eq,not_true_eq_false,if_false]
          show rd t2.M gFd=0
          rw [hfd2]; exact f0
    have z3:=size_sem I (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ,.const gFd 1]))) t2
    have hM3:=inv_sem I (P := .ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ,.const gFd 1])))
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
    generalize semXIR I (.ite gFd (.blk []) (.ite gW (.blk []) (.blk [.op .or gJ gQ gQ,.const gFd 1]))) t2=t3
      at hbr hfd z3 hM3 dc
    have hM4:=inv_sem I (P := .blk [.op .add gQ gQ cOne]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
    have k4 : ∀ r,r≠gQ→ rd (semXIR I (.blk [.op .add gQ gQ cOne]) t3).M r=rd t3.M r :=
      fun r hr => rd_blk_keep I _ t3 (by simp [Prim.dst]; exact Ne.symm hr)
    refine ⟨inv_decS hM4 (by decide),by rw [size_decS,size_sem,z3,z2,z1,i2],?_,fun x hx => ?_,?_⟩
    · rw [dc _ (by decide),sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
      rw [rd_cOne hM3,hbr _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),i3,add_one_toWord]
    · rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),hbr _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),e2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),i4 x hx]
    · have g1:rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gFd=rd t3.M gFd:=by
        rw [rd_decS (by decide),k4 _ (by decide)]
      have g2:rd (decS gC3 (semXIR I (.blk [.op .add gQ gQ cOne]) t3)).M gJ=rd t3.M gJ:=by
        rw [rd_decS (by decide),k4 _ (by decide)]
      revert hfd
      cases Gauss.firstNZ (q + 1) w with
      | none => intro h; show rd _ gFd=0; rw [g1]; exact h
      | some j => rintro ⟨h1,h2⟩; exact ⟨by rw [g1,h1],by rw [g2,h2]⟩
  have:=loopK_run I (findZBody wB) P s0 hM0 (by decide) (by decide) (by decide) b3 (by lia) h0 hstep
  obtain ⟨-,-,-,r4,r5⟩:=this
  exact ⟨r5,r4⟩
theorem firstFree_eq (N:ℕ) (st:Gauss.GS BF64) :
    Gauss.firstFree N st=Gauss.firstNZ N (fun q ↦ if st.piv q then (0:BF64) else 1):=by
  unfold Gauss.firstFree Gauss.firstNZ
  congr 1
  funext j
  rcases h:st.piv j <;> simp [h]
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset
attribute [local irreducible] entryK storeM
def oA:ℕ:=141
def oB:ℕ:=142
def oD:ℕ:=143
def oU:ℕ:=144
def oV:ℕ:=145
def oT:ℕ:=146
def oSt:ℕ:=147
def oC:ℕ:=148
def oN:ℕ:=149
def oC2:ℕ:=150
def oN2:ℕ:=151
def oRc:ℕ:=152
def oDc:ℕ:=153
def oK:ℕ:=154
def pmBody:XIR :=
  .seq (.load oU oA) (.seq (.load oV oB) (.seq (mulK oT oU oV) (.seq (.store oD oT)
    (.blk [.op .add oA oA cOne,.op .add oB oB oSt,.op .add oD oD cOne]))))
theorem wf_pmBody:WF pmBody:=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem pmBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {a b d st:ℕ}
    (hsz:2 ^ 34≤s.M.size) (ha:256≤a) (hae:a < 2 ^ 34) (hb:256≤b) (hbe:b < 2 ^ 34)
    (hd:256≤d) (hde:d < 2 ^ 34) (hst:st < 2 ^ 34)
    (hA:rd s.M oA=toWord a) (hB:rd s.M oB=toWord b) (hD:rd s.M oD=toWord d)
    (hS:rd s.M oSt=toWord st) :
    rdK (semXIR I pmBody s).M d=rdK s.M a * rdK s.M b ∧
    rd (semXIR I pmBody s).M oA=toWord (a + 1)∧rd (semXIR I pmBody s).M oB=toWord (b + st) ∧
    rd (semXIR I pmBody s).M oD=toWord (d + 1) ∧
    (∀ x,(x < 5∨9≤x)→x≠oU→x≠oV→x≠oT→x≠oA→x≠oB→x≠oD→x≠cTmp→x≠d →
      rd (semXIR I pmBody s).M x=rd s.M x):=by
  have hs:256≤s.M.size:=by lia
  simp only [pmBody,Lvm.X.semXIR_seq]
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM (d:=oU) (p:=oA) (by decide) (by decide) hA (by lia)
  have z1:=size_sem I (.load oU oA) s
  generalize semXIR I (.load oU oA) s=s1 at l1 l2 hM1 z1
  obtain ⟨m1,m2,hM2⟩:=load_sem I s1 hM1 (d:=oV) (p:=oB) (by decide) (by decide)
    (by rw [l2 _ (by decide),hB]) (by lia)
  have z2:=size_sem I (.load oV oB) s1
  generalize semXIR I (.load oV oB) s1=s2 at m1 m2 hM2 z2
  have k3:=mulK_sem (I:=I) (s:=s2) hM2 (d:=oT) (a:=oU) (b:=oV) (by decide) (by decide) (by decide)
    (by decide)
  have f3 : ∀ i,(i < 5∨9≤ i)→i≠oT→ rd (semXIR I (mulK oT oU oV) s2).M i=rd s2.M i :=
    fun i h1 h2 => by rw [mulK,sem_blk]; exact mulKC_frame _ _ _ h1 h2 _
  have hM3:=inv_sem I (wf_mulK oT oU oV (by decide)) hM2
  have z3:=size_sem I (mulK oT oU oV) s2
  generalize semXIR I (mulK oT oU oV) s2=s3 at k3 f3 hM3 z3
  have e3 : ∀ i,(i < 5∨9≤ i)→i≠oT→i≠oU→i≠oV→ rd s3.M i=rd s.M i :=
    fun i h1 h2 h3 h4 => by rw [f3 i h1 h2,m2 i h4,l2 i h3]
  obtain ⟨c1,c2,hM4⟩:=store_sem I s3 hM3 (p:=oD) (v:=oT) (x:=d) (by decide) (by decide)
    (by rw [e3 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hD]) (by simp only [regs]; lia) (by lia) (by lia)
  have z4:=size_sem I (.store oD oT) s3
  generalize semXIR I (.store oD oT) s3=s4 at c1 c2 hM4 z4
  have e4 : ∀ i,(i < 5∨9≤ i)→i≠oT→i≠oU→i≠oV→i≠d→i≠cTmp→ rd s4.M i=rd s.M i :=
    fun i h1 h2 h3 h4 h5 h6 => (c2 i h5 h6).trans (e3 i h1 h2 h3 h4)
  have v4:rdK s4.M d=rdK s.M a * rdK s.M b:=by
    rw [rdK_eq c1,k3,rdK_eq m1,rdK_eq (m2 oU (by decide)),rdK_eq l1,rdK_eq (l2 b (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
  have hs4:256≤s4.M.size:=by lia
  have h1c:rd s4.M cOne=1:=rd_cOne hM4
  refine ⟨?_,?_,?_,?_,fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  · rw [rdK_eq (rd_blk_keep I _ s4 (by simp [Prim.dst]; refine ⟨?_,?_,?_⟩ <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),v4]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [h1c,e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hA,add_one_toWord]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hB,
      e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hS,add_toWord]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [h1c,e4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),hD,add_one_toWord]
  · rw [rd_blk_keep I _ s4 (by simp [Prim.dst]; exact ⟨Ne.symm h5,Ne.symm h6,Ne.symm h7⟩),
      e4 x h1 h4 h2 h3 h9 h8]
def pmLoop (n st:ℕ):XIR :=
  .seq (.blk [.const oN (toWord n),.const oSt (toWord st)]) (.loopK oC oN (toWord n) pmBody)
theorem wf_pmLoop (n st:ℕ):WF (pmLoop n st):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem pmLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {n st a0 b0 d0:ℕ}
    (hsz:2 ^ 34≤s.M.size) (hn:n < 2 ^ 20) (hst:st < 2 ^ 12)
    (ha:256≤a0) (hae:a0 + n≤2 ^ 34) (hb:256≤b0) (hbe:b0 + st * n < 2 ^ 34)
    (hd:256≤d0) (hde:d0 + n≤2 ^ 34)
    (hdisA : ∀ q < n,a0 + q < d0∨d0 + n≤a0 + q) (hdisB : ∀ q < n,b0 + st * q < d0∨d0 + n≤b0 + st * q)
    (hA:rd s.M oA=toWord a0) (hB:rd s.M oB=toWord b0) (hD:rd s.M oD=toWord d0) :
    (∀ q < n,rdK (semXIR I (pmLoop n st) s).M (d0 + q)=rdK s.M (a0 + q) * rdK s.M (b0 + st * q)) ∧
    (∀ x,256≤x→(x < d0∨d0 + n≤x)→ rd (semXIR I (pmLoop n st) s).M x=rd s.M x):=by
  have hs:256≤s.M.size:=by lia
  rw [pmLoop,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const oN (toWord n),.const oSt (toWord st)])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0':rd (semXIR I (.blk [.const oN (toWord n),.const oSt (toWord st)]) s).M oN=toWord n ∧
      rd (semXIR I (.blk [.const oN (toWord n),.const oSt (toWord st)]) s).M oSt=toWord st:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_⟩ <;> (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
  have k0 : ∀ r,r≠oN→ r≠oSt →
      rd (semXIR I (.blk [.const oN (toWord n),.const oSt (toWord st)]) s).M r=rd s.M r :=
    fun r h1 h2 => rd_blk_keep I _ s (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2⟩)
  have z0:=size_sem I (.blk [.const oN (toWord n),.const oSt (toWord st)]) s
  generalize semXIR I (.blk [.const oN (toWord n),.const oSt (toWord st)]) s=s0 at hM0 b0' k0 z0
  obtain ⟨b0n,b0s⟩:=b0'
  let P:ℕ→St→Prop:=fun j t => Inv t.M∧t.M.size=s.M.size ∧
    rd t.M oA=toWord (a0 + j)∧rd t.M oB=toWord (b0 + st * j)∧rd t.M oD=toWord (d0 + j) ∧
    rd t.M oSt=toWord st ∧
    (∀ q < j,rdK t.M (d0 + q)=rdK s.M (a0 + q) * rdK s.M (b0 + st * q)) ∧
    (∀ x,256≤x→(x < d0∨d0 + j≤x)→ rd t.M x=rd s.M x)
  have hE : ∀ i,i≠oC→i≠cTmp→ rd (entryK oC oN (toWord n) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK oC oN (toWord n) s0.M,s0.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,?_,?_,?_,
      fun q hq => absurd hq (by lia),fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),k0 _ (by decide) (by decide),hA,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),k0 _ (by decide) (by decide),hB,Nat.mul_zero,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),k0 _ (by decide) (by decide),hD,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),b0s]
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k0 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))]
  have hstep : ∀ j t,j < n→P j t→P (j + 1) (decS oC (semXIR I pmBody t)):=by
    rintro j t hj ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have hbj:st * j + st≤st * n:=by
      have:=Nat.mul_le_mul_left st (show j + 1≤n by lia); rw [Nat.mul_succ] at this; exact this
    obtain ⟨c1,c2,c3,c4,c5⟩:=pmBody_sem I t i1 (a:=a0 + j) (b:=b0 + st * j) (d:=d0 + j) (st:=st)
      (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) i3 i4 i5 i6
    have bI:=inv_sem I wf_pmBody i1
    have dc : ∀ i,i≠oC→ rd (decS oC (semXIR I pmBody t)).M i=rd (semXIR I pmBody t).M i :=
      fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS bI (by decide),by rw [size_decS,size_sem,i2],?_,?_,?_,?_,fun q hq => ?_,
      fun x hx hx' => ?_⟩
    · rw [dc _ (by decide),c2,Nat.add_assoc]
    · rw [dc _ (by decide),c3,Nat.mul_succ,Nat.add_assoc]
    · rw [dc _ (by decide),c4,Nat.add_assoc]
    · rw [dc _ (by decide),c5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),i6]
    · rw [rdK_eq (dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
      · rw [rdK_eq (c5 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | lia | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by lia)),
          i7 q hq]
      · rw [hq,c1,rdK_eq (i8 _ (by lia) (by rcases hdisA j hj with h | h <;> lia)),
          rdK_eq (i8 _ (by lia) (by rcases hdisB j hj with h | h <;> lia))]
    · rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),c5 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | lia | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by lia),
        i8 x hx (by lia)]
  have:=loopK_run I pmBody P s0 hM0 (by decide) (by decide) (by decide) b0n (by lia) h0 hstep
  obtain ⟨-,-,-,-,-,-,r7,r8⟩:=this
  exact ⟨r7,r8⟩
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset
attribute [local irreducible] entryK storeM
theorem col_le {str c n:ℕ} (h:c < n):str * c + str≤str * n:=by
  have:=Nat.mul_le_mul_left str (show c + 1≤n by lia); rw [Nat.mul_succ] at this; exact this
theorem rdK_flag {M:Mem} {x:ℕ} {b:Bool} (h:rd M x=if b then 1 else 0) :
    rdK M x=if b then (1:BF64) else 0:=by
  cases b
  · rw [if_neg (by decide)]; exact rdK_zero (by rw [h]; rfl)
  · rw [if_pos rfl]; exact rdK_one (by rw [h]; rfl)
def kerIR (N gB dB:ℕ):XIR :=
  .seq (findZLoop N (gB + N * N)) (.seq (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
    .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) (.seq (pmLoop N N)
    (.seq (.blk [.const oK (toWord dB),.op .add oK oK gJ,.const oU 1]) (.seq (.store oK oU)
      (.blk [.op .or rDelta gJ gJ])))))
theorem wf_kerIR (N gB dB:ℕ):WF (kerIR N gB dB):=(Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem kerIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {N gB dB j₀:ℕ} {st:Gauss.GS BF64}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 12) (hg:256≤gB) (hge:gB + N * N + 2 * N≤2 ^ 34)
    (hd:256≤dB) (hde:dB + N≤2 ^ 34) (hdis:dB + N≤gB∨gB + N * N + 2 * N≤dB)
    (hG:GRel N gB (gB + N * N) s.M st) (hff:Gauss.firstFree N st=some j₀) :
    (∀ q < N,rdK (semXIR I (kerIR N gB dB) s).M (dB + q)=Gauss.kerVec N st j₀ q) ∧
    rd (semXIR I (kerIR N gB dB) s).M rDelta=toWord j₀ ∧
    (∀ x,256≤x→(x < dB∨dB + N≤x)→ rd (semXIR I (kerIR N gB dB) s).M x=rd s.M x) ∧
    Inv (semXIR I (kerIR N gB dB) s).M∧(semXIR I (kerIR N gB dB) s).M.size=s.M.size:=by
  have hs:256≤s.M.size:=by lia
  have hj:j₀ < N:=(List.mem_range.1 (List.mem_of_find?_eq_some hff))
  simp only [kerIR,Lvm.X.semXIR_seq]
  obtain ⟨f1,f2⟩:=findZLoop_sem I s hM (N:=N) (wB:=gB + N * N) hsz (by lia) (by lia) (by lia)
  have e1:Gauss.firstNZ N (fun q ↦ if rd s.M (gB + N * N + q)=0 then (1:BF64) else 0)=some j₀:=by
    rw [← hff,firstFree_eq]
    refine firstNZ_congr fun q hq => ?_
    rw [hG.2 q hq]
    cases st.piv q
    · simp
    · simp only [if_true]; rw [if_neg (by decide)]
  rw [e1] at f1
  obtain ⟨-,f1j⟩:rd _ gFd=1∧rd _ gJ=toWord j₀:=f1
  have hM1:=inv_sem I (wf_findZLoop N (gB + N * N)) hM
  have z1:=size_sem I (findZLoop N (gB + N * N)) s
  generalize semXIR I (findZLoop N (gB + N * N)) s=s1 at f1j f2 hM1 z1
  have hM2:=inv_sem I (P := .blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
    .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM1
  have b2:rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
        .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) s1).M oA=toWord (gB + N * N) ∧
      rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
        .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) s1).M oB=toWord (gB + j₀) ∧
      rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
        .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) s1).M oD=toWord dB:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    refine ⟨by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),?_,by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])⟩
    (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,f1j,add_toWord,Nat.add_comm]
  have k2 : ∀ x,256≤x→ rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
      .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) s1).M x=rd s1.M x :=
    fun x hx => rd_blk_keep I _ s1 (by simp [Prim.dst]; (repeat' constructor) <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))
  have kJ:rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
      .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) s1).M gJ=toWord j₀:=by
    rw [rd_blk_keep I _ s1 (by simp [Prim.dst]; (repeat' constructor) <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),f1j]
  have z2:=size_sem I (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
      .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) s1
  generalize semXIR I (.blk [.const oA (toWord (gB + N * N)),.const oK (toWord gB),
      .op .or oB gJ gJ,.op .add oB oB oK,.const oD (toWord dB)]) s1=s2 at hM2 b2 k2 kJ z2
  obtain ⟨b2a,b2b,b2d⟩:=b2
  obtain ⟨p1,p2⟩:=pmLoop_sem I s2 hM2 (n:=N) (st:=N) (a0:=gB + N * N) (b0:=gB + j₀) (d0:=dB)
    (by lia) (by lia) hN (by lia) (by lia) (by lia) (by lia)
    hd hde (fun q hq => by rcases hdis with h | h <;> lia)
    (fun q hq => by have:=row_lt hq hj; rcases hdis with h | h <;> lia) b2a b2b b2d
  have hM3:=inv_sem I (wf_pmLoop N N) hM2
  have z3:=size_sem I (pmLoop N N) s2
  have fr3 : ∀ r,r < 256 → ¬ Writes (pmLoop N N) r→ rd (semXIR I (pmLoop N N) s2).M r=rd s2.M r :=
    fun r hr hw => frame I _ s2 (wf_pmLoop N N) hM2 r hr hw
  generalize semXIR I (pmLoop N N) s2=s3 at p1 p2 hM3 z3 fr3
  have kJ3:rd s3.M gJ=toWord j₀:=by rw [fr3 _ (by decide) (nwr rfl),kJ]
  have hM4:=inv_sem I (P := .blk [.const oK (toWord dB),.op .add oK oK gJ,.const oU 1])
    ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM3
  have b4:rd (semXIR I (.blk [.const oK (toWord dB),.op .add oK oK gJ,.const oU 1]) s3).M oK =
        toWord (dB + j₀) ∧
      rd (semXIR I (.blk [.const oK (toWord dB),.op .add oK oK gJ,.const oU 1]) s3).M oU=1:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
    refine ⟨?_,by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])⟩
    (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [kJ3,add_toWord]
  have k4 : ∀ x,x≠oK→x≠oU →
      rd (semXIR I (.blk [.const oK (toWord dB),.op .add oK oK gJ,.const oU 1]) s3).M x=rd s3.M x :=
    fun x h1 h2 => rd_blk_keep I _ s3 (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2⟩)
  have z4:=size_sem I (.blk [.const oK (toWord dB),.op .add oK oK gJ,.const oU 1]) s3
  generalize semXIR I (.blk [.const oK (toWord dB),.op .add oK oK gJ,.const oU 1]) s3=s4 at hM4 b4 k4 z4
  obtain ⟨b4k,b4u⟩:=b4
  obtain ⟨c1,c2,hM5⟩:=store_sem I s4 hM4 (p:=oK) (v:=oU) (x:=dB + j₀) (by decide) (by decide) b4k
    (by simp only [regs]; lia) (by lia) (by lia)
  have z5:=size_sem I (.store oK oU) s4
  generalize semXIR I (.store oK oU) s4=s5 at c1 c2 hM5 z5
  have kJ5:rd s5.M gJ=toWord j₀:=by rw [c2 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),k4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),kJ3]
  refine ⟨fun q hq => ?_,?_,fun x hx hx' => ?_,?_,?_⟩
  · rw [rdK_eq (rd_blk_keep I _ s5 (by simp [Prim.dst]; (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
    by_cases hqj:q=j₀
    · rw [hqj,rdK_eq c1,rdK_one b4u]; simp [Gauss.kerVec]
    · rw [rdK_eq (c2 _ (by lia) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),rdK_eq (k4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),p1 q hq]
      have hrl:=row_lt hq hj
      rw [rdK_eq (k2 _ (by lia)),rdK_eq (f2 _ (by lia)),rdK_flag (hG.2 q hq),
        rdK_eq (k2 _ (by lia)),rdK_eq (f2 _ (by lia)),show gB + j₀ + N * q=gB + N * q + j₀ by ring,
        hG.1 q hq j₀ hj]
      simp only [Gauss.kerVec,if_neg hqj,hq,true_and]
      cases st.piv q
      · simp
      · simp [CharTwo.neg_eq]
  · rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
    rw [eval_or,BitVec.or_self,kJ5]
  · rw [rd_blk_keep I _ s5 (by simp [Prim.dst]; (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),c2 _ (by lia) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k4 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),
      p2 x hx hx',k2 x hx,f2 x hx]
  · exact inv_sem I (P := .blk [.op .or rDelta gJ gJ]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM5
  · rw [size_sem,z5,z4,z3,z2,z1]
def outBody (N gB d2 str:ℕ):XIR :=
  .seq (.blk [.const oA (toWord (gB + N * N)),.op .or oB oRc oRc,.op .or oD oDc oDc]) (.seq (pmLoop (d2 + 1) N)
    (.blk [.op .add oRc oRc cOne,.const oK (toWord str),.op .add oDc oDc oK]))
def outIR (N gB f0 d2 nC colB str:ℕ):XIR :=
  .seq (.blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),.const oN2 (toWord nC)])
    (.loopK oC2 oN2 (toWord nC) (outBody N gB d2 str))
theorem wf_outIR (N gB f0 d2 nC colB str:ℕ):WF (outIR N gB f0 d2 nC colB str) :=
  (Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl
theorem outIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {N gB f0 d2 nC colB str:ℕ}
    {st:Gauss.GS BF64}
    (hsz:2 ^ 34≤s.M.size) (hN:N < 2 ^ 12) (hg:256≤gB) (hge:gB + N * N + 2 * N≤2 ^ 34)
    (hd2:d2 < N) (hf:f0 + nC≤N) (hnC:nC < 2 ^ 12) (hstr:d2 + 1≤str) (hstr':str < 2 ^ 34)
    (hc:256≤colB) (hce:colB + str * nC≤2 ^ 34)
    (hdis:colB + str * nC≤gB∨gB + N * N + 2 * N≤colB)
    (hG:GRel N gB (gB + N * N) s.M st) :
    (∀ c < nC,∀ x < d2 + 1,rdK (semXIR I (outIR N gB f0 d2 nC colB str) s).M (colB + str * c + x) =
      (if st.piv x then (1:BF64) else 0) * st.T x (f0 + c)) ∧
    (∀ x,256≤x→(x < colB∨colB + str * nC≤x) →
      rd (semXIR I (outIR N gB f0 d2 nC colB str) s).M x=rd s.M x) ∧
    Inv (semXIR I (outIR N gB f0 d2 nC colB str) s).M:=by
  have hs:256≤s.M.size:=by lia
  rw [outIR,Lvm.X.semXIR_seq]
  have hM0:=inv_sem I (P := .blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),
    .const oN2 (toWord nC)]) ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM
  have b0:rd (semXIR I (.blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),
        .const oN2 (toWord nC)]) s).M oRc=toWord (gB + f0) ∧
      rd (semXIR I (.blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),
        .const oN2 (toWord nC)]) s).M oDc=toWord colB ∧
      rd (semXIR I (.blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),
        .const oN2 (toWord nC)]) s).M oN2=toWord nC:=by
    rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]; refine ⟨?_,?_,?_⟩ <;> (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
  have k0 : ∀ x,256≤x→ rd (semXIR I (.blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),
      .const oN2 (toWord nC)]) s).M x=rd s.M x :=
    fun x hx => rd_blk_keep I _ s (by simp [Prim.dst]; (repeat' constructor) <;> (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))
  have z0:=size_sem I (.blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),
      .const oN2 (toWord nC)]) s
  generalize semXIR I (.blk [.const oRc (toWord (gB + f0)),.const oDc (toWord colB),
      .const oN2 (toWord nC)]) s=s0 at hM0 b0 k0 z0
  obtain ⟨b0r,b0d,b0n⟩:=b0
  let P:ℕ→St→Prop:=fun c t => Inv t.M∧t.M.size=s.M.size ∧
    rd t.M oRc=toWord (gB + f0 + c)∧rd t.M oDc=toWord (colB + str * c) ∧
    (∀ c' < c,∀ x < d2 + 1,rdK t.M (colB + str * c' + x) =
      (if st.piv x then (1:BF64) else 0) * st.T x (f0 + c')) ∧
    (∀ x,256≤x→(x < colB∨colB + str * c≤x)→ rd t.M x=rd s.M x)
  have hE : ∀ i,i≠oC2→i≠cTmp→ rd (entryK oC2 oN2 (toWord nC) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK oC2 oN2 (toWord nC) s0.M,s0.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,?_,
      fun c' hc' => absurd hc' (by lia),fun x hx _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),b0r,Nat.add_zero]
    · rw [hE _ (by decide) (by decide),b0d,Nat.mul_zero,Nat.add_zero]
    · rw [hE _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k0 x hx]
  have hstep : ∀ c t,c < nC→P c t→P (c + 1) (decS oC2 (semXIR I (outBody N gB d2 str) t)):=by
    rintro c t hcn ⟨i1,i2,i3,i4,i5,i6⟩
    have hcc:=col_le (str:=str) hcn
    have dc : ∀ i,i≠oC2→ rd (decS oC2 (semXIR I (outBody N gB d2 str) t)).M i =
        rd (semXIR I (outBody N gB d2 str) t).M i:=fun i h => rd_decS (Ne.symm h) _
    simp only [outBody,Lvm.X.semXIR_seq] at dc ⊢
    have hM1:=inv_sem I (P := .blk [.const oA (toWord (gB + N * N)),.op .or oB oRc oRc,.op .or oD oDc oDc])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) i1
    have b1:rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.op .or oB oRc oRc,.op .or oD oDc oDc])
          t).M oA=toWord (gB + N * N) ∧
        rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.op .or oB oRc oRc,.op .or oD oDc oDc])
          t).M oB=toWord (gB + f0 + c) ∧
        rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),.op .or oB oRc oRc,.op .or oD oDc oDc])
          t).M oD=toWord (colB + str * c):=by
      rw [sem_blk']; simp only [runPrims,List.foldl,Prim.run]
      refine ⟨by (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]),?_,?_⟩
      · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,i3]
      · (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds]); rw [eval_or,BitVec.or_self,i4]
    have k1 : ∀ x,x≠oA→x≠oB→x≠oD→ rd (semXIR I (.blk [.const oA (toWord (gB + N * N)),
        .op .or oB oRc oRc,.op .or oD oDc oDc]) t).M x=rd t.M x :=
      fun x h1 h2 h3 => rd_blk_keep I _ t (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2,Ne.symm h3⟩)
    have z1:=size_sem I (.blk [.const oA (toWord (gB + N * N)),.op .or oB oRc oRc,.op .or oD oDc oDc]) t
    generalize semXIR I (.blk [.const oA (toWord (gB + N * N)),.op .or oB oRc oRc,.op .or oD oDc oDc]) t=t1
      at hM1 b1 k1 z1 dc
    obtain ⟨b1a,b1b,b1d⟩:=b1
    have hrd : ∀ x,gB≤x→x < gB + N * N + 2 * N→ rd t1.M x=rd s.M x:=fun x h1 h2 => by
      rw [k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),i6 x (by lia) (by rcases hdis with h | h <;> lia)]
    obtain ⟨p1,p2⟩:=pmLoop_sem I t1 hM1 (n:=d2 + 1) (st:=N) (a0:=gB + N * N) (b0:=gB + f0 + c)
      (d0:=colB + str * c) (by lia) (by lia) hN (by lia) (by lia) (by lia)
      (by have:=row_le (show d2 < N from hd2); have:=Nat.mul_add_one N d2; lia)
      (by lia) (by lia) (fun q hq => by rcases hdis with h | h <;> lia)
      (fun q hq => by have:=row_lt (show q < N by lia) (show f0 + c < N by lia)
                      rcases hdis with h | h <;> lia) b1a b1b b1d
    have hM2:=inv_sem I (wf_pmLoop (d2 + 1) N) hM1
    have z2:=size_sem I (pmLoop (d2 + 1) N) t1
    have fr2 : ∀ r,r < 256 → ¬ Writes (pmLoop (d2 + 1) N) r →
        rd (semXIR I (pmLoop (d2 + 1) N) t1).M r=rd t1.M r :=
      fun r hr hw => frame I _ t1 (wf_pmLoop (d2 + 1) N) hM1 r hr hw
    generalize semXIR I (pmLoop (d2 + 1) N) t1=t2 at p1 p2 hM2 z2 fr2 dc
    have hM3:=inv_sem I (P := .blk [.op .add oRc oRc cOne,.const oK (toWord str),.op .add oDc oDc oK])
      ((Lvm6.Subfield32.Static.wellFormed_iff _).1 rfl) hM2
    have k3 : ∀ x,x≠oRc→x≠oK→x≠oDc→ rd (semXIR I (.blk [.op .add oRc oRc cOne,.const oK (toWord str),
        .op .add oDc oDc oK]) t2).M x=rd t2.M x :=
      fun x h1 h2 h3 => rd_blk_keep I _ t2 (by simp [Prim.dst]; exact ⟨Ne.symm h1,Ne.symm h2,Ne.symm h3⟩)
    refine ⟨inv_decS hM3 (by decide),by rw [size_decS,size_sem,z2,z1,i2],?_,?_,fun c' hc' x hx => ?_,
      fun x hx hx' => ?_⟩
    · rw [dc _ (by decide),sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
      rw [rd_cOne hM2,fr2 _ (by decide) (nwr rfl),k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),i3,add_one_toWord,
        Nat.add_assoc]
    · rw [dc _ (by decide),sem_blk']; simp only [runPrims,List.foldl,Prim.run]; (simp (disch:=(first | decide | ((try simp only [Array.size_setIfInBounds]);first | (apply slot_lt_size;decide;assumption) | (apply slot_lt_bound;decide;assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) only [rd_set_self,rd_set_ne,Array.size_setIfInBounds])
      rw [fr2 _ (by decide) (nwr rfl),k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; omega))),i4,add_toWord,Nat.mul_succ,
        Nat.add_assoc]
    · rw [rdK_eq (dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),rdK_eq (k3 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | hc'
      · have:=col_le (str:=str) hc'
        rw [rdK_eq (p2 _ (by lia) (Or.inl (by lia))),rdK_eq (k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia)))),
          i5 c' hc' x hx]
      · rw [hc',p1 x hx,rdK_eq (hrd _ (by lia) (by lia)),rdK_flag (hG.2 x (by lia)),
          rdK_eq (hrd _ (by lia) (by have:=row_lt (show x < N by lia) (show f0 + c < N by lia); lia)),
          show gB + f0 + c + N * x=gB + N * x + (f0 + c) by ring,hG.1 x (by lia) (f0 + c) (by lia)]
    · have:=Nat.mul_add_one str c
      rw [dc _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),k3 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),p2 x hx (by lia),k1 _ (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))) (by (first | decide | (first | (apply slot_ne;decide;(repeat' apply shifted_address);assumption) | (apply Ne.symm;apply slot_ne;decide;(repeat' apply shifted_address);assumption)) | omega | (simp only [oA,oB,oD,oU,oV,oT,oSt,oC,oN,oC2,oN2,oRc,oDc,oK,rDelta,gD,gS,gA,gF,gU,gV,gT1,gT2,gC1,gN1,gI,gC0,gN0,gP,gC2,gN2,gR,gK,gFl,gFd,gJ,gQ,gC3,gN3,gIv,gW,gE,gRA,cTmp,cOne,regs,Array.size_setIfInBounds] at *; lia))),
        i6 x hx (by lia)]
  have:=loopK_run I (outBody N gB d2 str) P s0 hM0 (by decide) (by decide) (by decide) b0n (by lia) h0 hstep
  obtain ⟨r1,-,-,-,r5,r6⟩:=this
  exact ⟨r5,r6,r1⟩
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.Gauss
open Finset
variable {F:Type} [Field F] [DecidableEq F]
theorem T_zero_col (N:ℕ) (A:ℕ→ℕ→F) {z:ℕ} :
    ∀ k,(∀ i < k,A i z=0) → ∀ p,(gauss N A k).T p z=0
  | 0,_,_ => rfl
  | k + 1,h,p => by
    have ih:=T_zero_col N A k (fun i hi ↦ h i (by lia))
    have hg:gred N (gauss N A k) (A k) z=0:=by
      simp only [gred,h k (by lia),ih,mul_zero,sum_const_zero,sub_zero]
    show (gstep N (gauss N A k) (A k)).T p z=0
    unfold gstep
    split
    · exact ih p
    · simp only [hg,mul_zero,ih,sub_zero]
      split_ifs <;> rfl
theorem piv_zero_col {N:ℕ} {A:ℕ→ℕ→F} {k z:ℕ} (hz:z < N) (h : ∀ i < k,A i z=0) :
    (gauss N A k).piv z=false:=by
  by_contra hp
  have hm:z∈pivs N (gauss N A k):=mem_pivs.2 ⟨hz,by simpa using hp⟩
  have:=(red_gauss N A k z hm).1
  rw [T_zero_col N A k h] at this
  exact zero_ne_one this
theorem ker_piv_zero {N k:ℕ} {A:ℕ→ℕ→F} {c:ℕ→F} (hk : ∀ i < k,dot N (A i) c=0)
    (hc : ∀ q < N,(gauss N A k).piv q=false→c q=0) {p:ℕ}
    (hp:p∈pivs N (gauss N A k)):c p=0:=by
  have hR:=red_gauss N A k
  have h:=(ker_gauss N A c k).2 hk p hp
  simp only [dot] at h
  rw [Finset.sum_eq_single_of_mem p (mem_range.2 (mem_pivs.1 hp).1) (fun q hq hqp ↦ ?_),
    (hR p hp).1,one_mul] at h
  · exact h
  · by_cases hq':(gauss N A k).piv q=true
    · rw [(hR p hp).2 q (mem_pivs.2 ⟨mem_range.1 hq,hq'⟩) hqp,zero_mul]
    · rw [hc q (mem_range.1 hq) (by simpa using hq'),mul_zero]
theorem kerVec_ker {N k:ℕ} {A:ℕ→ℕ→F} {j:ℕ} (hj:j < N)
    (hf:(gauss N A k).piv j=false) : ∀ i < k,dot N (A i) (kerVec N (gauss N A k) j)=0 :=
  (ker_gauss N A _ k).1 fun _ hp ↦ dot_kerVec (red_gauss N A k) hj hf hp
omit [DecidableEq F] in
theorem dot_sub (N:ℕ) (u a b:ℕ→F) :
    dot N u (fun q ↦ a q - b q)=dot N u a - dot N u b:=by
  simp [dot,mul_sub,sum_sub_distrib]
end Lvm6.Whir.PQ.Gauss
namespace Lvm6.Whir.PQ.X13
open Polynomial Finset
theorem card_le {Θ:ℕ} {X:ℕ→BF64} (hX:Set.InjOn X ↑(range Θ)):Θ≤2 ^ 64:=by
  classical
  have:=Finset.card_le_univ ((range Θ).image X)
  rwa [card_image_of_injOn hX,card_range,BF64.card_bf64] at this
theorem nov_deg {x:ℕ} (hx:x < 2 ^ 64):nov x≠0∧(nov x).natDegree=x :=
  Lvm.Nb.novelX_natDegree Lvm6.Subfield32.point_injOn hx
theorem natDeg_lt {p:BF64[X]} {m:ℕ} (hm:0 < m) (h:p.degree < m):p.natDegree < m:=by
  by_cases hp:p=0
  · simp [hp,hm]
  · exact (natDegree_lt_iff_degree_lt hp).2 h
theorem degree_sum_lt (s:Finset ℕ) (c:ℕ→BF64) (m:ℕ)
    (h : ∀ x∈s,c x≠0→x < m∧x < 2 ^ 64):(∑ x∈s,C (c x) * nov x).degree < m:=by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  have hj':m≤j:=by exact_mod_cast hj
  rw [finsetSum_coeff]
  refine sum_eq_zero fun x hx ↦ ?_
  by_cases h0:c x=0
  · simp [h0]
  · obtain ⟨h1,h2⟩:=h x hx h0
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt,mul_zero]
    rw [(nov_deg h2).2]; lia
theorem sum_nov_eq_zero : ∀ (n:ℕ) (c:ℕ→BF64),(∀ x < n,c x≠0→x < 2 ^ 64) →
    ∑ x∈range n,C (c x) * nov x=0 → ∀ x < n,c x=0
  | 0,_,_,_,x,hx => absurd hx (Nat.not_lt_zero _)
  | n + 1,c,hc,h,x,hx => by
    rw [sum_range_succ] at h
    have hlt:=degree_sum_lt (range n) c n
      (fun y hy hy0 ↦ ⟨mem_range.1 hy,hc y (by simp at hy; lia) hy0⟩)
    have hn:c n=0:=by
      by_contra h0
      have hco:=congrArg (fun p ↦ p.coeff n) h
      simp only [coeff_add,coeff_C_mul,coeff_zero] at hco
      rw [coeff_eq_zero_of_degree_lt hlt,zero_add] at hco
      obtain ⟨hne,hd⟩:=nov_deg (hc n (by lia) h0)
      have h1:(nov n).coeff (nov n).natDegree≠0:=leadingCoeff_ne_zero.2 hne
      rw [hd] at h1
      exact h1 ((mul_eq_zero.1 hco).resolve_left h0)
    rw [hn,C_0,zero_mul,add_zero] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · exact sum_nov_eq_zero n c (fun y hy ↦ hc y (by lia)) h x hx
    · exact hn
theorem expand {P:BF64[X]} {m:ℕ} (hm:m≤2 ^ 64) (hP:P.degree < m) :
    ∃ q:ℕ→BF64,(∀ x,q x≠0→x < m)∧P = ∑ x∈range m,C (q x) * nov x:=by
  obtain ⟨q',hq'⟩:=Lvm.Nb.novel_expand (M:=BF64) Lvm6.Subfield32.point_injOn m hm P hP
  refine ⟨fun x ↦ if h:x < m then q' ⟨x,h⟩ else 0,fun x hx ↦ ?_,?_⟩
  · by_contra h; exact hx (dif_neg h)
  · rw [hq',← Fin.sum_univ_eq_sum_range (fun x ↦ C (if h:x < m then q' ⟨x,h⟩ else 0) * nov x)]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [Lvm.Nb.novM]
theorem sum_extend {q:ℕ→BF64} {m n:ℕ} (hq : ∀ x,q x≠0→x < m) (hmn:m≤n) :
    ∑ x∈range m,C (q x) * nov x = ∑ x∈range n,C (q x) * nov x:=by
  refine sum_subset (fun x hx ↦ mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hmn)) fun x _ hx ↦ ?_
  have:q x=0:=by by_contra h; exact hx (mem_range.2 (hq x h))
  simp [this]
theorem dot_split {Θ d2 dD nC:ℕ} (X:ℕ→BF64) (Dk:BF64[X]) (Y:ℕ→ℕ→BF64) (k:ℕ)
    (w:ℕ→BF64) :
    Gauss.dot (d2 + 1 + dD + nC) (A2f Θ d2 dD X Dk Y k) w =
      Dk.eval (X k) *
        (∑ j∈range (d2 + 1),C (if j + Dk.natDegree < Θ then w j else 0) * nov j).eval (X k) +
      (∑ i∈range dD,C (if i < Dk.natDegree then w (d2 + 1 + i) else 0) * nov i).eval (X k) +
      ∑ c∈range nC,Dk.eval (X k) * Y c k * w (d2 + 1 + dD + c):=by
  rw [Gauss.dot,sum_range_add _ (d2 + 1 + dD) nC,sum_range_add _ (d2 + 1) dD]
  simp only [eval_finsetSum,eval_mul,eval_C,mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun j hj ↦ ?_
    have:j≤d2:=by simp at hj; lia
    simp only [A2f,if_pos this]; split_ifs <;> ring
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi':i < dD:=by simpa using hi
    simp only [A2f,if_neg (show ¬ d2 + 1 + i≤d2 by lia),
      if_pos (show d2 + 1 + i < d2 + 1 + dD by lia),Nat.add_sub_cancel_left]
    split_ifs <;> ring
  · refine sum_congr rfl fun c _ ↦ ?_
    simp only [A2f,if_neg (show ¬ d2 + 1 + dD + c≤d2 by lia),
      if_neg (show ¬ d2 + 1 + dD + c < d2 + 1 + dD by lia),Nat.add_sub_cancel_left]
def live (Θ d2 dD δ j:ℕ):Prop :=
  (j≤d2∧j + δ < Θ)∨(d2 < j∧j < d2 + 1 + dD∧j - (d2 + 1) < δ)
theorem zero_col {Θ d2 dD:ℕ} {X:ℕ→BF64} {Dk:BF64[X]} {Y:ℕ→ℕ→BF64} {q:ℕ}
    (hq:q < d2 + 1 + dD) (hnl : ¬ live Θ d2 dD Dk.natDegree q) (k:ℕ) :
    A2f Θ d2 dD X Dk Y k q=0:=by
  simp only [live,not_or,not_and,not_lt] at hnl
  simp only [A2f]
  split_ifs <;> first | rfl | (exfalso; lia)
theorem inj {Θ d2 dD nC:ℕ} {X:ℕ→BF64} {Dk:BF64[X]} {Y:ℕ→ℕ→BF64}
    (hX:Set.InjOn X ↑(range Θ)) (hm:Dk.Monic) (hδ:Dk.natDegree≤dD) (hΘ:dD < Θ)
    {w:ℕ→BF64} (hw : ∀ q,w q≠0→live Θ d2 dD Dk.natDegree q)
    (hk : ∀ k < Θ,Gauss.dot (d2 + 1 + dD + nC) (A2f Θ d2 dD X Dk Y k) w=0) : ∀ q,w q=0:=by
  have h64:=card_le hX
  obtain ⟨Q',hQ'⟩ : ∃ Q',Q' =
      ∑ j∈range (d2 + 1),C (if j + Dk.natDegree < Θ then w j else 0) * nov j:=⟨_,rfl⟩
  obtain ⟨R',hR'⟩ : ∃ R',R' =
      ∑ i∈range dD,C (if i < Dk.natDegree then w (d2 + 1 + i) else 0) * nov i:=⟨_,rfl⟩
  have hQd:Q'.degree < (Θ - Dk.natDegree:ℕ):=by
    rw [hQ']
    refine degree_sum_lt _ _ _ fun j _ h ↦ ?_
    by_cases h1:j + Dk.natDegree < Θ
    · lia
    · exact absurd (if_neg h1) h
  have hRd:R'.degree < Dk.natDegree:=by
    rw [hR']
    refine degree_sum_lt _ _ _ fun i _ h ↦ ?_
    by_cases h1:i < Dk.natDegree
    · lia
    · exact absurd (if_neg h1) h
  have hev : ∀ y∈(range Θ).image X,(Dk * Q' + R').eval y=0:=by
    intro y hy
    obtain ⟨k,hk',rfl⟩:=mem_image.1 hy
    have:=hk k (mem_range.1 hk')
    rw [dot_split,← hQ',← hR',sum_eq_zero (fun c _ ↦ by
      rw [show w (d2 + 1 + dD + c)=0 by
        by_contra h; have:=hw _ h; simp only [live] at this; lia,mul_zero]),add_zero] at this
    rw [eval_add,eval_mul]; exact this
  have hP:Dk * Q' + R'=0:=by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ hev ?_
    rw [card_image_of_injOn hX,card_range]
    have hQn:=natDeg_lt (by lia) hQd
    have hRn:=natDeg_lt (m:=Θ) (by lia) (lt_of_lt_of_le hRd (by exact_mod_cast (show Dk.natDegree≤Θ by lia)))
    have h1:=natDegree_mul_le (p:=Dk) (q:=Q')
    have h2:=natDegree_add_le (Dk * Q') R'
    lia
  have hu:=div_modByMonic_unique Q' R' hm ⟨(add_comm R' (Dk * Q')).trans hP,
    by rwa [degree_eq_natDegree hm.ne_zero]⟩
  rw [zero_divByMonic,zero_modByMonic] at hu
  have ha:=sum_nov_eq_zero (d2 + 1) (fun j ↦ if j + Dk.natDegree < Θ then w j else 0)
    (fun x _ h ↦ by
      by_cases h1:x + Dk.natDegree < Θ
      · lia
      · exact absurd (if_neg h1) h) (by rw [← hQ']; exact hu.1.symm)
  have hb:=sum_nov_eq_zero dD (fun i ↦ if i < Dk.natDegree then w (d2 + 1 + i) else 0)
    (fun x _ h ↦ by
      by_cases h1:x < Dk.natDegree
      · lia
      · exact absurd (if_neg h1) h) (by rw [← hR']; exact hu.2.symm)
  intro q
  by_contra hq0
  rcases hw q hq0 with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩
  · have:=ha q (by lia); simp only [if_pos h2] at this; exact hq0 this
  · have:=hb (q - (d2 + 1)) (by lia)
    simp only [if_pos h3,show d2 + 1 + (q - (d2 + 1))=q by lia] at this
    exact hq0 this
theorem gauss2_read {Θ d2 dD nC:ℕ} {X:ℕ→BF64} {Dk:BF64[X]} {Y:ℕ→ℕ→BF64}
    (hX:Set.InjOn X ↑(range Θ)) (hm:Dk.Monic) (hδ:Dk.natDegree≤dD) (hΘ:dD < Θ)
    {c:ℕ} (hc:c < nC) (hdeg:(pipeQ Θ X Dk (Y c)).natDegree≤d2) :
    pipeQ Θ X Dk (Y c) = ∑ x:Fin (d2 + 1),
      C (Gauss.kerVec (d2 + 1 + dD + nC) (Gauss.gauss (d2 + 1 + dD + nC) (A2f Θ d2 dD X Dk Y) Θ)
        (d2 + 1 + dD + c) x) * Lvm.Nb.novM (M:=BF64) Lvm6.Subfield32.point x:=by
  have h64:=card_le hX
  have hfN:d2 + 1 + dD + c < d2 + 1 + dD + nC:=by lia
  have hIdeg:(Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * Y c k)).degree < Θ:=by
    have:=Lagrange.degree_interpolate_lt (fun k ↦ Dk.eval (X k) * Y c k) hX
    rwa [card_range] at this
  set I:=Lagrange.interpolate (range Θ) X (fun k ↦ Dk.eval (X k) * Y c k) with hI
  have hQdef:pipeQ Θ X Dk (Y c)=I /ₘ Dk:=rfl
  have hQn:(I /ₘ Dk).natDegree < min (d2 + 1) (Θ - Dk.natDegree):=by
    have h1:=natDeg_lt (by lia) hIdeg
    have h2:=hdeg
    rw [hQdef] at h2
    rw [natDegree_divByMonic I hm] at h2 ⊢
    lia
  obtain ⟨q,hq0,hqQ⟩:=expand (P:=I /ₘ Dk) (m:=min (d2 + 1) (Θ - Dk.natDegree))
    (by lia) ((degree_le_natDegree).trans_lt (by exact_mod_cast hQn))
  have hRd:(I %ₘ Dk).degree < Dk.natDegree:=by
    have:=degree_modByMonic_lt I hm
    rwa [degree_eq_natDegree hm.ne_zero] at this
  obtain ⟨r,hr0,hrR⟩:=expand (P:=I %ₘ Dk) (m:=Dk.natDegree) (by lia) hRd
  have hdec:=modByMonic_add_div I Dk
  set f:=d2 + 1 + dD + c with hf
  set N:=d2 + 1 + dD + nC with hN
  set A:=A2f Θ d2 dD X Dk Y with hA
  set st:=Gauss.gauss N A Θ with hst
  let vs:ℕ→BF64:=fun j ↦
    if j≤d2 then q j else if j < d2 + 1 + dD then r (j - (d2 + 1)) else if j=f then 1 else 0
  have hvs_f:vs f=1:=by
    simp only [vs,if_neg (show ¬ f≤d2 by lia),if_neg (show ¬ f < d2 + 1 + dD by lia),
      ↓reduceIte]
  have hvs_supp : ∀ j,vs j≠0→live Θ d2 dD Dk.natDegree j∨j=f:=by
    intro j hj
    simp only [vs] at hj
    split_ifs at hj with h1 h2 h3
    · have:=hq0 j hj; left; left; lia
    · have:=hr0 _ hj; left; right; lia
    · right; exact h3
    · exact absurd rfl hj
  have hvs_ker : ∀ k < Θ,Gauss.dot N (A k) vs=0:=by
    intro k hk
    rw [hN,hA,dot_split]
    have e1 : ∑ j∈range (d2 + 1),C (if j + Dk.natDegree < Θ then vs j else 0) * nov j =
        I /ₘ Dk:=by
      rw [hqQ,sum_extend hq0 (min_le_left _ _)]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj':j≤d2:=by simp at hj; lia
      simp only [vs,if_pos hj']
      split_ifs with h
      · rfl
      · rw [show q j=0 by by_contra h0; have:=hq0 j h0; lia]
    have e2 : ∑ i∈range dD,C (if i < Dk.natDegree then vs (d2 + 1 + i) else 0) * nov i =
        I %ₘ Dk:=by
      rw [hrR,sum_extend hr0 hδ]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi':i < dD:=by simpa using hi
      simp only [vs,if_neg (show ¬ d2 + 1 + i≤d2 by lia),
        if_pos (show d2 + 1 + i < d2 + 1 + dD by lia),Nat.add_sub_cancel_left]
      split_ifs with h
      · rfl
      · rw [show r i=0 by by_contra h0; have:=hr0 i h0; lia]
    have e3 : ∑ c'∈range nC,Dk.eval (X k) * Y c' k * vs (d2 + 1 + dD + c') =
        Dk.eval (X k) * Y c k:=by
      rw [sum_eq_single c (fun c' _ hc' ↦ by
        simp only [vs,if_neg (show ¬ d2 + 1 + dD + c'≤d2 by lia),
          if_neg (show ¬ d2 + 1 + dD + c' < d2 + 1 + dD by lia),
          if_neg (show d2 + 1 + dD + c'≠f by lia),mul_zero])
        (fun h ↦ absurd (mem_range.2 hc) h),hvs_f,mul_one]
    rw [e1,e2,e3]
    have hnode:I.eval (X k)=Dk.eval (X k) * Y c k :=
      Lagrange.eval_interpolate_at_node _ hX (mem_range.2 hk)
    have hd:=congrArg (fun p ↦ p.eval (X k)) hdec
    simp only [eval_add,eval_mul] at hd
    have h2:Dk.eval (X k) * Y c k + Dk.eval (X k) * Y c k=0:=CharTwo.add_self_eq_zero _
    linear_combination hd + hnode + h2
  have hpiv_live : ∀ j,live Θ d2 dD Dk.natDegree j→st.piv j=true:=by
    intro j hj
    by_contra hjf
    have hjf':st.piv j=false:=by simpa using hjf
    have hjN:j < N:=by simp only [live] at hj; lia
    have hK:=Gauss.kerVec_ker hjN hjf'
    have hzero:=inj (nC:=nC) hX hm hδ hΘ (w:=Gauss.kerVec N st j) (fun q hq ↦ by
      by_cases hqj:q=j
      · rw [hqj]; exact hj
      by_cases hjq:j < q
      · exact absurd (Gauss.kerVec_above (Gauss.ech_gauss N A Θ) hjq) hq
      by_contra hnl
      have hqlt:q < d2 + 1 + dD:=by simp only [live] at hj; lia
      have hpq:st.piv q=false :=
        Gauss.piv_zero_col (by lia) fun i _ ↦ zero_col hqlt hnl i
      apply hq
      simp [Gauss.kerVec,hqj,hpq]) hK j
    simp [Gauss.kerVec] at hzero
  have hvs_np : ∀ q < N,st.piv q=false→q≠f→vs q=0:=by
    intro q _ hpq hqf
    by_contra h
    rcases hvs_supp q h with hl | hl
    · rw [hpiv_live q hl] at hpq; exact absurd hpq (by simp)
    · exact hqf hl
  have hf_free:st.piv f=false:=by
    by_contra hpf
    have hpf':st.piv f=true:=by simpa using hpf
    have:=Gauss.ker_piv_zero (c:=vs) hvs_ker (fun q hq hpq ↦ hvs_np q hq hpq (by
      rintro rfl; rw [hpf'] at hpq; exact absurd hpq (by simp)))
      (Gauss.mem_pivs.2 ⟨hfN,hpf'⟩)
    rw [hvs_f] at this; exact one_ne_zero this
  have hker_f:=Gauss.kerVec_ker hfN hf_free
  have hw_ker : ∀ i < Θ,Gauss.dot N (A i) (fun q ↦ Gauss.kerVec N st f q - vs q)=0:=by
    intro i hi
    rw [Gauss.dot_sub,hker_f i hi,hvs_ker i hi,sub_zero]
  have hw_np : ∀ q < N,st.piv q=false→Gauss.kerVec N st f q - vs q=0:=by
    intro q hq hpq
    by_cases hqf:q=f
    · rw [hqf,hvs_f]; simp [Gauss.kerVec]
    · rw [hvs_np q hq hpq hqf]; simp [Gauss.kerVec,hqf,hpq]
  have hw_all : ∀ q < N,Gauss.kerVec N st f q=vs q:=by
    intro q hq
    rw [← sub_eq_zero]
    by_cases hpq:st.piv q=true
    · exact Gauss.ker_piv_zero (c:=fun q ↦ Gauss.kerVec N st f q - vs q) hw_ker hw_np
        (Gauss.mem_pivs.2 ⟨hq,hpq⟩)
    · exact hw_np q hq (by simpa using hpq)
  rw [hQdef,hqQ,sum_extend hq0 (min_le_left _ _),
    ← Fin.sum_univ_eq_sum_range (fun x ↦ C (q x) * nov x)]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx:(x:ℕ)≤d2:=by lia
  rw [hw_all x (by lia)]
  simp [vs,if_pos hx,Lvm.Nb.novM]
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Finset Polynomial
def g1B (dD sB:ℕ):ℕ:=sB
def dBB (dD sB:ℕ):ℕ:=sB + (dD + 1) * (dD + 1) + 2 * (dD + 1)
def a2BB (dD sB:ℕ):ℕ:=dBB dD sB + (dD + 1)
def tabBB (Θ dD N2 sB:ℕ):ℕ:=a2BB dD sB + N2 * Θ
def g2B (Θ dD N2 sB:ℕ):ℕ:=tabBB Θ dD N2 sB + 512
def endB (Θ dD N2 sB:ℕ):ℕ:=g2B Θ dD N2 sB + N2 * N2 + 2 * N2
def x2P (lay:X2Lay) (Θ nC d2 sB:ℕ):XIR :=
  .seq (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB))
    (.seq (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB))
    (.seq (buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB)
      (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
    (.seq (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
      (outIR (d2 + 1 + lay.dD + nC) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (d2 + 1 + lay.dD) d2 nC
        lay.L2.colB lay.L2.str))))
structure LayOK (lay:X2Lay) (Θ nC d2 sB:ℕ):Prop where
  hΘ:lay.dD < Θ
  hΘs:Θ≤2 ^ 12
  hd2:d2 < 2 ^ 9
  hdD:lay.dD < 2 ^ 9
  hnC:nC≤2 ^ 6
  hnr:lay.nr < 2 ^ 20
  hlo:lay.lo≤sB
  hsB:256≤sB
  hend:endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB≤2 ^ 34
  hmA:256≤lay.mA
  hmAe:lay.mA + (lay.dD + 1) * lay.nr≤2 ^ 34
  hmAd:lay.mA + (lay.dD + 1) * lay.nr≤sB∨endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB≤lay.mA
  hmX:256≤lay.mX
  hmXe:lay.mX + Θ≤2 ^ 34
  hmXd:lay.mX + Θ≤sB∨endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB≤lay.mX
  hmY:256≤lay.mY
  hmYe:lay.mY + Θ * nC≤2 ^ 34
  hmYd:lay.mY + Θ * nC≤sB∨endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB≤lay.mY
  hstr:d2 + 1≤lay.L2.str
  hstr':lay.L2.str < 2 ^ 34
  hcol:lay.lo≤lay.L2.colB
  hcol':256≤lay.L2.colB
  hcole:lay.L2.colB + lay.L2.str * nC≤2 ^ 34
  hcold:lay.L2.colB + lay.L2.str * nC≤sB∨endB Θ lay.dD (d2 + 1 + lay.dD + nC) sB≤lay.L2.colB
theorem kerVec_low {N:ℕ} {st:Gauss.GS BF64} {f x:ℕ} (hx:x < f) (hxN:x < N) :
    Gauss.kerVec N st f x=(if st.piv x then (1:BF64) else 0) * st.T x f:=by
  simp only [Gauss.kerVec,if_neg (Nat.ne_of_lt hx),hxN,true_and]
  cases st.piv x
  · simp
  · simp [CharTwo.neg_eq]
theorem hasOutF_x2P (lay:X2Lay) (Θ nC d2 sB:ℕ):Lvm6.FD.hasOutF (x2P lay Θ nC d2 sB)=false:=by
  simp only [x2P,Lvm6.FD.hasOutF,hasOutF_buildIR,Bool.false_or]
  all_goals rfl
theorem solveSpecK_x2P (lay:X2Lay) (Θ nC d2 sB:ℕ) (hL:LayOK lay Θ nC d2 sB) :
    SolveSpecK (x2P lay Θ nC d2 sB) lay Θ nC d2:=by
  intro I s A X Y hM hsz hA hX hY hinj hker hdeg
  obtain ⟨hΘ,hΘs,hd2,hdD,hnC,hnr,hlo,hsB,hend,hmA,hmAe,hmAd,hmX,hmXe,hmXd,hmY,hmYe,hmYd,
    hstr,hstr',hcol,hcol',hcole,hcold⟩:=hL
  let N:=d2+1+lay.dD+nC
  let D:=dBB lay.dD sB
  let B:=a2BB lay.dD sB
  let T:=tabBB Θ lay.dD N sB
  let G:=g2B Θ lay.dD N sB
  let E:=endB Θ lay.dD N sB
  have sd:sB≤D:=(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have db:D≤B:=Nat.le_add_right _ _
  have bt:B≤T:=Nat.le_add_right _ _
  have tg:T≤G:=Nat.le_add_right _ _
  have ge:G≤E:=(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have sb:=sd.trans db
  have st:=sb.trans bt
  have sg:=st.trans tg
  have te:=tg.trans ge
  have be:=bt.trans te
  have de:=db.trans be
  have small:N<2^12:=by unfold N; clear * - hd2 hdD hnC; omega
  have small1:lay.dD+1<2^12:=Nat.lt_of_le_of_lt hdD (by decide)
  have outside {m n x:ℕ} (hm:256≤m) (he:m+n≤2^34) (hd:m+n≤sB ∨ E≤m)
      (hx:m≤x ∧ x<m+n) :
      256≤x ∧ x<2^34 ∧ (x<sB ∨ E≤x):=
    ⟨hm.trans hx.1,hx.2.trans_le he,hd.imp (fun h => hx.2.trans_le h) (fun h => h.trans hx.1)⟩
  have ranges (x:ℕ)
      (hx:(D≤x∧x≤D+lay.dD)∨(lay.mX≤x∧x<lay.mX+Θ)∨(lay.mY≤x∧x<lay.mY+Θ*nC)) :
      256≤x ∧ x<2^34 ∧ (x<B∨G≤x):=by
    rcases hx with hd|hxy
    · have h:x<B:=by change x<D+(lay.dD+1);rw [← Nat.add_assoc];exact Nat.lt_succ_of_le hd.2
      exact ⟨(hsB.trans sd).trans hd.1,h.trans_le (be.trans hend),Or.inl h⟩
    · have h:256≤x ∧ x<2^34 ∧ (x<sB ∨ E≤x):=
        hxy.elim (outside hmX hmXe hmXd) (outside hmY hmYe hmYd)
      exact ⟨h.1,h.2.1,h.2.2.imp (fun l => l.trans_le sb) (fun r => ge.trans r)⟩
  have ho:(semXIR I (x2P lay Θ nC d2 sB) s).o=s.o:=Lvm6.FD.sem_oF I _ s (hasOutF_x2P ..)
  simp only [x2P,Lvm.X.semXIR_seq] at ho ⊢
  obtain ⟨q1,q2,q3,-⟩:=gaussIR_sem I s hM (N:=(lay.dD + 1)) (rows:=lay.nr) (mA:=lay.mA) (gB:=g1B lay.dD sB)
    (A:=A) hsz (small1.trans (by decide)) hnr hsB (de.trans hend) hmA hmAe
    (hmAd.imp id (fun h => de.trans h)) (fun i hi j hj => hA i hi j (Nat.le_of_lt_succ hj))
  have z1:=size_sem I (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB)) s
  generalize semXIR I (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB)) s=s1 at ho q1 q2 q3 z1
  obtain ⟨j₀,hff,hj₀,-,-⟩:=Gauss.gauss_ker (lay.dD + 1) lay.nr A hker
  set st1:=Gauss.gauss (lay.dD + 1) A lay.nr
  obtain ⟨k1,k2,k3,k4,-⟩:=kerIR_sem I s1 q3 (N:=(lay.dD + 1)) (gB:=g1B lay.dD sB) (dB:=dBB lay.dD sB) (j₀:=j₀)
    (st:=st1) (by rw [z1];exact hsz) small1 hsB (de.trans hend)
    (hsB.trans sd) (be.trans hend) (Or.inr le_rfl) q1 hff
  have z2:=size_sem I (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB)) s1
  generalize semXIR I (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB)) s1=s2 at ho k1 k2 k3 k4 z2
  set Dk:=gaussD (lay.dD + 1) lay.nr A with hDk
  have eDk:Dk=Gauss.polyOf (lay.dD + 1) (Gauss.kerVec (lay.dD + 1) st1 j₀):=by rw [hDk,gaussD,hff,Option.getD_some]
  obtain ⟨hmon,hdeg0⟩:=Gauss.kerPoly_monic (Gauss.ech_gauss (lay.dD + 1) A lay.nr) hj₀
  rw [← eDk] at hmon hdeg0
  have hs12 : ∀ x,256≤x→(x < sB∨dBB lay.dD sB + (lay.dD + 1)≤x)→ rd s2.M x=rd s.M x:=fun x hx hx' => by
    rw [k3 x hx (hx'.imp (fun h => h.trans_le sd) id),
      q2 x hx (hx'.imp id (fun h => db.trans h))]
  have hsz2:2^34≤s2.M.size:=by rw [z2,z1];exact hsz
  obtain ⟨b1,b2,b3,-⟩:=buildIR_sem' I s2 k4 hsz2 (Θ:=Θ) (d2:=d2) (dD:=lay.dD) (nC:=nC)
    (dB:=dBB lay.dD sB) (mX:=lay.mX) (mY:=lay.mY) (a2B:=a2BB lay.dD sB) (tabB:=tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB)
    (X:=X) (Dk:=Dk) (Y:=Y) hΘ hΘs hd2 hdD hnC (hsB.trans sb)
    (te.trans hend) (hsB.trans st) (ge.trans hend) (Or.inl le_rfl)
    (fun x hx => by
      obtain ⟨_,he,h⟩:=ranges x hx
      exact ⟨he,h.imp id (fun r => tg.trans r),h.imp (fun l => l.trans_le bt) id⟩)
    (fun x hx => (ranges x hx).1)
    (fun j hj => by
      rw [k1 j (by lia),eDk,Gauss.coeff_polyOf,if_pos (by lia)])
    (by lia) (by rw [k2,hdeg0])
    (fun k hk => by
      have h:=outside hmX hmXe hmXd (x:=lay.mX+k) ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩
      rw [rdK_eq (hs12 _ h.1 (h.2.2.imp id (fun t => be.trans t))),hX k hk])
    (fun c hc k hk => by
      have h:=outside hmY hmYe hmYd (x:=lay.mY+Θ*c+k)
        ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),by
          rw [Nat.add_assoc]
          exact Nat.add_lt_add_left ((Nat.add_lt_add_left hk _).trans_le (col_le hc)) _⟩
      rw [rdK_eq (hs12 _ h.1 (h.2.2.imp id (fun t => be.trans t))),hY c hc k hk])
  have z3:=size_sem I (buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB) (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s2
  generalize semXIR I (buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB) (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s2=s3
    at ho b1 b2 b3 z3
  obtain ⟨r1,r2,r3,-⟩:=gaussIR_sem I s3 b3 (N:=(d2 + 1 + lay.dD + nC)) (rows:=Θ) (mA:=a2BB lay.dD sB)
    (gB:=g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (A:=A2f Θ d2 lay.dD X Dk Y)
    (by rw [z3];exact hsz2) (small.trans (by decide)) (Nat.lt_of_le_of_lt hΘs (by decide))
    (hsB.trans sg) hend (hsB.trans sb) (te.trans hend) (Or.inl tg) b1
  have z4:=size_sem I (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s3
  generalize semXIR I (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) s3=s4 at ho r1 r2 r3 z4
  set st2:=Gauss.gauss (d2 + 1 + lay.dD + nC) (A2f Θ d2 lay.dD X Dk Y) Θ
  obtain ⟨o1,o2,o3⟩:=outIR_sem I s4 r3 (N:=(d2 + 1 + lay.dD + nC)) (gB:=g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (f0:=d2 + 1 + lay.dD) (d2:=d2)
    (nC:=nC) (colB:=lay.L2.colB) (str:=lay.L2.str) (st:=st2) (by rw [z4,z3];exact hsz2) small
    (hsB.trans sg) hend
    (Nat.lt_of_succ_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    le_rfl (Nat.lt_of_le_of_lt hnC (by decide)) hstr hstr' hcol' hcole
    (hcold.imp (fun l => l.trans sg) id) r1
  refine ⟨fun c x ↦ Gauss.kerVec (d2 + 1 + lay.dD + nC) st2 (d2 + 1 + lay.dD + c) x,fun c hc => ?_,fun c hc x hx => ?_,o3,?_,
    fun x hx hx' => ?_⟩
  · exact gauss2_read hinj hmon (by rw [hdeg0]; lia) hΘ hc (hdeg c hc)
  · rw [o1 c hc x hx]; exact (kerVec_low (by lia) (by lia)).symm
  · exact ho
  · simp only [regs] at hx
    have h:x<sB:=hx'.trans_le hlo
    rw [o2 x hx (Or.inl (hx'.trans_le hcol)),r2 x hx (Or.inl (h.trans_le sg)),
      b2 x (Or.inr (Nat.le_trans (by decide : 140≤256) hx))
        (Or.inl (h.trans_le sb)) (Or.inl (h.trans_le st)),
      hs12 x hx (Or.inl h)]
end Lvm6.Whir.PQ.X13
end
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.X13
open RecursionFast Lvm.X Lvm6.Subfield32.Static Lvm6.Whir Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
theorem cost_seq0 (p q:XIR):cost (.seq p q) 0=cost p 0 + cost q 0 + 1:=rfl
theorem size_seq (p q:XIR):sizeIR (.seq p q)=sizeIR p + sizeIR q + 1:=rfl
theorem cost_gaussIR (N rows mA gB:ℕ) (h:rows < 2 ^ 64) :
    cost (gaussIR N rows mA gB) 0=cost (gaussIR N 0 0 0) 0 + rows * (cost (rowIR N N 0) 0 + 3):=by
  have e1:cost (rowIR N N gB) 0=cost (rowIR N N 0) 0:=rfl
  simp only [gaussIR,cost,toNat_toWord h,toNat_toWord (show 0 < 2 ^ 64 by decide),e1,List.length_cons,
    List.length_nil]
  ring
theorem size_gaussIR (N rows mA gB:ℕ):sizeIR (gaussIR N rows mA gB)=sizeIR (gaussIR N 0 0 0):=rfl
theorem cost_kerIR (N gB dB:ℕ):cost (kerIR N gB dB) 0=cost (kerIR N 0 0) 0:=rfl
theorem size_kerIR (N gB dB:ℕ):sizeIR (kerIR N gB dB)=sizeIR (kerIR N 0 0):=rfl
theorem cost_buildIR (Θ d2 dD nC dB mX mY a2B tabB:ℕ) :
    cost (buildIR Θ d2 dD nC dB mX mY a2B tabB) 0=cost (buildIR Θ d2 dD nC 0 0 0 0 0) 0:=rfl
theorem size_buildIR (Θ d2 dD nC dB mX mY a2B tabB:ℕ) :
    sizeIR (buildIR Θ d2 dD nC dB mX mY a2B tabB)=sizeIR (buildIR Θ d2 dD nC 0 0 0 0 0):=rfl
theorem cost_outIR (N gB f0 d2 nC colB str:ℕ) :
    cost (outIR N gB f0 d2 nC colB str) 0=cost (outIR N 0 f0 d2 nC 0 0) 0:=rfl
theorem size_outIR (N gB f0 d2 nC colB str:ℕ) :
    sizeIR (outIR N gB f0 d2 nC colB str)=sizeIR (outIR N 0 f0 d2 nC 0 0):=rfl
theorem x2P_numbers :
    cost (gaussIR 441 0 0 0) 0=8771521∧cost (rowIR 441 441 0) 0=17583816∧cost (kerIR 441 0 0) 0=20779 ∧
    cost (buildIR 696 259 440 32 0 0 0 0 0) 0=731516898∧cost (gaussIR 732 0 0 0) 0=24145051 ∧
    cost (rowIR 732 732 0) 0=48357066 ∧
    cost (outIR 732 0 700 259 32 0 0) 0=258798 ∧
    sizeIR (gaussIR 441 0 0 0)=1506∧sizeIR (kerIR 441 0 0)=103 ∧
    sizeIR (buildIR 696 259 440 32 0 0 0 0 0)=44300∧sizeIR (gaussIR 732 0 0 0)=1506 ∧
    sizeIR (outIR 732 0 700 259 32 0 0)=73:=by decide +kernel
theorem levelX2_numbers :
    5295559266667≤cost (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2)) 0 ∧
    62577≤sizeIR (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2)):=by decide +kernel
theorem wellFormed_x2P (lay:X2Lay) (Θ nC d2 sB:ℕ):wellFormed (x2P lay Θ nC d2 sB)=true:=by
  have hb:=(wellFormed_iff _).2 (wf_buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB)
    (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
  have sw : ∀ p q,wellFormed (.seq p q)=(wellFormed p && wellFormed q):=fun _ _ => rfl
  rw [x2P,sw,sw,sw,sw,hb,(wellFormed_iff _).2 (wf_gaussIR ..),(wellFormed_iff _).2 (wf_kerIR ..),
    (wellFormed_iff _).2 (wf_gaussIR ..),(wellFormed_iff _).2 (wf_outIR ..)]
  rfl
theorem fixed_x2P (lay:X2Lay) (Θ nC d2 sB:ℕ):fixed (x2P lay Θ nC d2 sB)=true:=by
  have hb:=(fixed_iff _).2 (noLoopT_buildIR Θ d2 lay.dD nC (dBB lay.dD sB) lay.mX lay.mY (a2BB lay.dD sB)
    (tabBB Θ lay.dD (d2 + 1 + lay.dD + nC) sB))
  have sf : ∀ p q,fixed (.seq p q)=(fixed p && fixed q):=fun _ _ => rfl
  rw [x2P,sf,sf,sf,sf,hb]
  have e1:fixed (gaussIR (lay.dD + 1) lay.nr lay.mA (g1B lay.dD sB))=true:=rfl
  have e2:fixed (kerIR (lay.dD + 1) (g1B lay.dD sB) (dBB lay.dD sB))=true:=rfl
  have e3:fixed (gaussIR (d2 + 1 + lay.dD + nC) Θ (a2BB lay.dD sB) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB)) =
    true:=rfl
  have e4:fixed (outIR (d2 + 1 + lay.dD + nC) (g2B Θ lay.dD (d2 + 1 + lay.dD + nC) sB) (d2 + 1 + lay.dD) d2 nC
    lay.L2.colB lay.L2.str)=true:=rfl
  rw [e1,e2,e3,e4]; rfl
theorem cost_x2P (lay:X2Lay) (sB:ℕ) (hdD:lay.dD=440) (hnr:lay.nr≤512) :
    cost (x2P lay 696 32 259 sB) 0≤500000000000:=by
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,-⟩:=x2P_numbers
  rw [x2P,hdD,cost_seq0,cost_seq0,cost_seq0,cost_seq0,cost_gaussIR 441 lay.nr _ _ (by lia),cost_kerIR,
    cost_buildIR,cost_gaussIR 732 696 _ _ (by norm_num),cost_outIR]
  norm_num only [n1,n2,n3,n4,n5,n6,n7]
  lia
theorem size_x2P (lay:X2Lay) (sB:ℕ) (hdD:lay.dD=440):sizeIR (x2P lay 696 32 259 sB)=47492:=by
  obtain ⟨-,-,-,-,-,-,-,s1,s2,s3,s4,s5⟩:=x2P_numbers
  rw [x2P,hdD,size_seq,size_seq,size_seq,size_seq,size_gaussIR 441,size_kerIR,size_buildIR,
    size_gaussIR 732,size_outIR]
  norm_num only [s1,s2,s3,s4,s5]
theorem x2Fuel_x2P (lay:X2Lay) (sB:ℕ) (hdD:lay.dD=440) (hnr:lay.nr≤512) :
    X2Fuel (x2P lay 696 32 259 sB) Lvm6.CompactB.fillIRBC (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep):=by
  obtain ⟨d1,d2,d3,d4,d5⟩:=Lvm6.Subfield32.descent_checked
  obtain ⟨l1,l2⟩:=levelX2_numbers
  have e:Lvm6.Subfield32.Desc.descBcC = .seq Lvm6.CompactB.fillIRBC
      (descPQ (Lvm6.Subfield32.Desc.levelX 2 (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2))
        (Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep) Lvm6.XB.finXB):=rfl
  have sw : ∀ p q,wellFormed (.seq p q)=(wellFormed p && wellFormed q):=fun _ _ => rfl
  have sf : ∀ p q,fixed (.seq p q)=(fixed p && fixed q):=fun _ _ => rfl
  have sh : ∀ p q,Lvm6.FD.hasOutF (.seq p q)=(Lvm6.FD.hasOutF p || Lvm6.FD.hasOutF q):=fun _ _ => rfl
  have sc : ∀ p q,cost (.seq p q) 0=cost p 0 + cost q 0 + 1:=fun _ _ => rfl
  have ss : ∀ p q,sizeIR (.seq p q)=sizeIR p + sizeIR q + 1:=fun _ _ => rfl
  rw [e] at d1 d2 d3 d4 d5
  simp only [descPQ,sw,sf,sh,sc,ss,Bool.and_eq_true,Bool.or_eq_false_iff] at d1 d2 d3 d4 d5
  unfold X2Fuel
  simp only [descPQ,sw,sf,sh,sc,ss,Bool.and_eq_true,Bool.or_eq_false_iff]
  have hc:=cost_x2P lay sB hdD hnr
  have hs:=size_x2P lay sB hdD
  refine ⟨⟨d1.1,wellFormed_x2P ..,d1.2.2⟩,⟨d2.1,fixed_x2P ..,d2.2.2⟩,⟨d3.1,hasOutF_x2P ..,d3.2.2⟩,
    by omega,by omega⟩
theorem x2StepF_x2P {WI:WtIface E2} {n ℓ ks:ℕ} (I:Array RecursionFast.Word) (lay:X2Lay) (d2 nO sB:ℕ)
    (V:FinPQ WI n ℓ ks) (hpost:V.N.post=id) (hd:V.N.dc + V.N.r₀≤d2)
    (hL:LayOK lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2 sB) :
    X2StepF I (x2P lay V.N.Θ (2 * 2 ^ (0 + ℓ)) d2 sB) lay.L2 d2 nO lay.lo V (In2PQ V lay) :=
  x2StepF_of_solveK I _ lay d2 nO V hpost hd (solveSpecK_x2P lay _ _ d2 sB hL)
def layEx (nr:ℕ):X2Lay :=
  ⟨1000000000,nr,440,2000000000,3000000000,Lvm6.Subfield32.Desc.LvB Lvm6.X.FDep 2,Lvm6.XGB.bDep⟩
theorem layOK_layEx:LayOK (layEx 512) 696 32 259 8300000000:=by
  constructor <;> decide +kernel
theorem not_layOK_low : ¬ LayOK (layEx 512) 696 32 259 1000:=fun h => by
  have:=h.hlo; revert this; decide +kernel
end Lvm6.Whir.PQ.X13
end
