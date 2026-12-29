import HPQ2Core
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
namespace Lvm6.Whir.PQ
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal
section Generic
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
section Trans
variable {n n' m':ℕ} (L:TailIface F n n' m')
noncomputable def coefQ0 (W:Tup F 0 →ₗ[F] F) (σ:F) (ps:Fin L.t→Fin n) (c:Fin L.t→F)
    (U:Tup F m'):Fin (L.t + 1)→F :=
  Fin.cons (W (L.φ U) - σ) fun k ↦ evx L.dom (ps k) (L.φ U) - c k
theorem glued0_sub (W:Tup F 0 →ₗ[F] F) (σ lam:F) (ps:Fin L.t→Fin n) (c:Fin L.t→F)
    (U:Tup F m') :
    glued0 L W lam ps U - gluedC0 σ lam c =
      ∑ j:Fin (L.t + 1),coefQ0 L W σ ps c U j * lam ^ (j:ℕ):=by
  rw [Fin.sum_univ_succ]
  simp only [glued0,gluedC0,coefQ0,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.coe_comp,Function.comp_apply,smul_eq_mul,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,
    Fin.val_succ,pow_zero,mul_one]
  have hs : ∑ x:Fin L.t,((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x:ℕ) + 1) =
      ∑ k:Fin L.t,lam ^ ((k:ℕ) + 1) * evx L.dom (ps k) (L.φ U) -
        ∑ k:Fin L.t,lam ^ ((k:ℕ) + 1) * c k:=by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring
theorem card_glued0_root_le (W:Tup F 0 →ₗ[F] F) (σ:F) (ps:Fin L.t→Fin n) (c:Fin L.t→F)
    (U:Tup F m') (hc:coefQ0 L W σ ps c U≠0) :
    (univ.filter fun lam ↦ glued0 L W lam ps U=gluedC0 σ lam c).card≤L.t + 2:=by
  have e:(univ.filter fun lam ↦ glued0 L W lam ps U=gluedC0 σ lam c) =
      univ.filter fun lam ↦ ∑ j:Fin (L.t + 1),coefQ0 L W σ ps c U j * lam ^ (j:ℕ)=0:=by
    ext lam
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,← glued0_sub,sub_eq_zero]
  rw [e]
  refine (LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le _ (Function.ne_iff.mp hc)).trans ?_
  omega
theorem pos_mem_agree_of_coef (f:Wd F n 0) (W:Tup F 0 →ₗ[F] F) (σ:F) (hi:List F)
    (U:Tup F m') (v:Fin (L.kq + 1)→F)
    (hc:coefQ0 L W σ (L.pos v) (qVals L f hi (L.pos v)) U=0) (k:Fin L.t) :
    L.pos v k∈agree L.dom (L.cand hi U) f:=by
  have:=congrFun hc k.succ
  simp only [coefQ0,Fin.cons_succ,Pi.zero_apply,sub_eq_zero,qVals,evx,
    LinearMap.coe_mk,AddHom.coe_mk] at this
  rw [mem_agree0]
  simp only [TailIface.cand,Pi.add_apply,Polynomial.eval_add,this]
  ring
omit [Field F] [DecidableEq F] in
theorem card_snoc_le {k:ℕ} (B:(Fin (k + 1)→F)→F→Prop) (P:(Fin (k + 1)→F)→Prop)
    [∀ v,DecidablePred (B v)] [DecidablePred P]
    {_:DecidablePred fun u:Fin (k + 2)→F ↦ B (Fin.init u) (u (Fin.last _))}
    (X:ℕ) (hB : ∀ v,¬ P v→(univ.filter fun lam ↦ B v lam).card≤X) :
    ((univ.filter fun u:Fin (k + 2)→F ↦ B (Fin.init u) (u (Fin.last _))).card:ℝ≥0∞) ≤
      (Fintype.card F:ℝ≥0∞) ^ (k + 1) * (X:ℝ≥0∞) +
        Fintype.card F * ((univ.filter P).card:ℝ≥0∞):=by
  have hsplit:(univ.filter fun u:Fin (k + 2)→F ↦ B (Fin.init u) (u (Fin.last _))).card =
      ∑ v:Fin (k + 1)→F,(univ.filter fun lam ↦ B v lam).card:=by
    rw [Finset.card_filter,← (Fin.snocEquiv fun _ ↦ F).sum_comp,Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv,Fin.init_snoc,Fin.snoc_last]
  have hlam : ∀ v,((univ.filter fun lam ↦ B v lam).card:ℝ≥0∞) ≤
      (X:ℝ≥0∞) + (if P v then (Fintype.card F:ℝ≥0∞) else 0):=by
    intro v
    by_cases hp:P v
    · simp only [hp,↓reduceIte]
      refine le_add_left ?_
      exact_mod_cast (Finset.card_le_univ _)
    · simp only [hp,↓reduceIte,add_zero]
      exact_mod_cast hB v hp
  rw [hsplit,Nat.cast_sum]
  calc ∑ v:Fin (k + 1)→F,((univ.filter fun lam ↦ B v lam).card:ℝ≥0∞)
      ≤ ∑ v:Fin (k + 1)→F,((X:ℝ≥0∞) + (if P v then (Fintype.card F:ℝ≥0∞) else 0)) :=
        Finset.sum_le_sum fun v _ ↦ hlam v
    _=_:=by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
          Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite,Finset.sum_const_zero,add_zero,
          Finset.sum_const,nsmul_eq_mul,mul_comm (Fintype.card F:ℝ≥0∞)]
        push_cast
        ring
end Trans
open Classical in
theorem cardQryBadPQ:CardQryBadPQ F:=by
  intro n n' m' L f W hWH σ A hi U hU hv
  set co:=fun v:Fin (L.kq + 1)→F ↦ coefQ0 L W σ (L.pos v) (qVals L f hi (L.pos v)) U
  refine (card_snoc_le (fun v lam ↦ QBadPQ L f W σ hi U v lam) (fun v ↦ co v=0) (L.t + 2) ?_).trans ?_
  · intro v hv
    refine le_trans (Finset.card_le_card ?_) (card_glued0_root_le L W σ _ _ U hv)
    intro lam hl
    simp only [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1,hl.2⟩
  gcongr
  by_cases h0:W (L.φ U)=σ
  · set S:=agree L.dom (L.cand hi U) f
    have hS:S.card≤A - 1:=by
      by_contra hlt
      have hA:A≤S.card:=by omega
      refine hv (L.cand hi U) (L.cand_deg U hi hU) hA trivial ?_
      simp only [TailIface.cand,map_add,hWH,add_zero,h0]
    calc _≤((univ.filter fun v ↦ ∀ k,L.pos v k∈S).card:ℝ≥0∞):=by
          refine Nat.cast_le.mpr (Finset.card_le_card fun v hv' ↦ ?_)
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hv' ⊢
          exact pos_mem_agree_of_coef L f W σ hi U v hv'
      _≤(Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * ((S.card:ℝ≥0∞) / n) ^ L.t:=L.card_pos S
      _≤_:=by gcongr
  · rw [Finset.filter_false_of_mem fun v _ hc ↦ h0 (by simpa [co,coefQ0,sub_eq_zero] using congrFun hc 0)]
    simp
open Classical in
theorem cardTBadPQ:CardTBadPQ F:=by
  intro n n' m' L f W σ A hi U
  set co:=fun v:Fin (L.kq + 1)→F ↦ coefQ0 L W σ (L.pos v) (qVals L f hi (L.pos v)) U
  set S:=agree L.dom (L.cand hi U) f
  refine (card_snoc_le (fun v lam ↦ ¬ TailBackPQ L f W σ A hi U (L.pos v) lam
    (∑ k:Fin L.t,lam ^ ((k:ℕ) + 1) * qVals L f hi (L.pos v) k)) (fun v ↦ co v=0∧S.card < A)
    (L.t + 2) ?_).trans ?_
  · intro v hv
    by_cases hc:co v=0
    · have hA:A≤S.card:=by
        by_contra h
        exact hv ⟨hc,by omega⟩
      have hW:W (L.φ U)=σ:=by
        simpa [co,coefQ0,sub_eq_zero] using congrFun hc 0
      rw [Finset.filter_false_of_mem fun lam _ hb ↦ hb fun _ ↦ ⟨hW,hA⟩]
      simp
    · refine le_trans (Finset.card_le_card ?_) (card_glued0_root_le L W σ (L.pos v) (qVals L f hi (L.pos v)) U hc)
      intro lam hl
      simp only [TailBackPQ,Finset.mem_filter,Finset.mem_univ,true_and,not_imp] at hl ⊢
      exact hl.1
  gcongr
  by_cases hS:S.card < A
  · calc _≤((univ.filter fun v ↦ ∀ k,L.pos v k∈S).card:ℝ≥0∞):=by
          refine Nat.cast_le.mpr (Finset.card_le_card fun v hv' ↦ ?_)
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hv' ⊢
          exact pos_mem_agree_of_coef L f W σ hi U v hv'.1
      _≤(Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * ((S.card:ℝ≥0∞) / n) ^ L.t:=L.card_pos S
      _≤_:=by gcongr; omega
  · rw [Finset.filter_false_of_mem fun v _ h ↦ hS h.2]
    simp
end Generic
section Ext
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Params17BS
variable {WI:WtIface E2} {εmax:ℝ≥0∞}
theorem midStepPQ (I:Array RecursionFast.Word) (i:ℕ) (L:LevelX) (s:St) {h ℓ n' ℓ' ks:ℕ}
    (nO lo:ℕ) (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) (a:ℕ) :
    MidStepPQ (εmax:=εmax) I i L s nO lo M V a:=by
  intro hok hdom hd1 w σ cs hw rs o hG htf D P hnm hUw hM
  obtain ⟨-,htb⟩:=htf
  rw [hok.den_wGlue w hw rs o] at hUw
  have hU:DegLE M.L.d' (V.N.rd D P):=fun r ↦
    (V.N.rd_deg D P (V.N.nm_bd _ _ _ D P hnm).2 r).trans hok.hd'
  obtain ⟨hq0,hA⟩:=htb D P hnm hUw
  have hWc:WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi (V.N.rd D P))=foldsC ℓ rs σ:=by
    rw [TailIface.cand,map_add,hok.hWH w hw rs o.hi,add_zero]
    exact hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb,tS,nc,Tc,hR,H⟩:=hM
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg _ o.hi hU) hA hWc
theorem finSemRead {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks):FinSemRead V:=by
  intro w σ s v cs l hw hF
  obtain ⟨b,l₁,l₂,-,-,-,hsound,γv,rv,l₃,l₄,l₅,-,-,-,hgood,hΘ⟩:=hF
  refine ⟨b,γv,rv,hΘ,fun S hS hc ↦ ?_⟩
  obtain ⟨D,P,hnm,-,hcl,hk,hmul⟩:=hgood rv S hS hc
  exact ⟨D,P,hnm,(V.N.nm_bd _ _ _ D P hnm).1,hsound hw D P hnm hcl,hk,hmul⟩
end Ext
end Lvm6.Whir.PQ
end
section
namespace Lvm6.Whir.PQ
open Lvm6.Params17BS
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal
section P78
variable {WI:WtIface E2} {εmax:ℝ≥0∞} {h ℓ ks:ℕ}
noncomputable def fvPQ (V:FinPQ WI (2 ^ h) ℓ ks) (hok:FinOKPQ εmax V) (R:E2[X]) :
    FinIface E2 (2 ^ h) where
  dom:=V.N.dom
  d:=R.natDegree
  nf:=0
  fpoly:=fun _ _ ↦ R
  fdeg:=fun _ _ ↦ le_rfl
  kq:=V.kq
  t:=V.t
  pos:=V.pos
  card_pos S:=by
    classical
    rw [hok.hpos_eq]
    convert card_posE2 hok.hc hok.hch hok.ht S using 2
theorem agree_eq_agreeSet {n:ℕ} (dom:Fin n ↪ E2) (R:E2[X]) (q:Fin n→E2) :
    agree dom (fun _:Fin 0→Bool ↦ R) (fun _ ↦ q)=agreeSet dom R q:=by
  ext x
  rw [mem_agree0]
  simp [agreeSet]
theorem gammaGood_name {n m:ℕ} {β:Type} (N:NamedIface E2 n m ks β) (g:Wd E2 n m) (s:Fin (ks + 1)→E2)
    (v:List E2) (b:β) (γ:Fin (N.kg + 1)→E2) (rv:List E2) (hG:GammaGood N g s v b γ)
    (hΘ:N.Θ≤(agreeSet N.dom (N.Resp rv) (N.qw g s v b γ)).card) :
    ∃ D P,N.nm g s v=some (D,P)∧N.ClF b D P:=by
  obtain ⟨S,hS,hcard⟩:=Finset.exists_subset_card_eq hΘ
  obtain ⟨D,P,hnm,-,hcl,-⟩:=hG rv S hS hcard
  exact ⟨D,P,hnm,hcl⟩
open Classical in
noncomputable def termQry (V:FinPQ WI (2 ^ h) ℓ ks) (hok:FinOKPQ εmax V) (s:Fin (ks + 1)→E2)
    (v:List E2) (b:V.β) (γ:Fin (V.N.kg + 1)→E2) (rv:List E2) (Pre:List Ev→Prop)
    (hpre : ∀ h₀,Pre h₀→(commits h₀).length=V.i + 1 ∧ ∃ wd0 Wc,(commits h₀)[V.i]? = some (h,wd0,Wc))
    (Post:Bool→List Ev→Prop)
    (hPost : ∀ h₀ l,Pre h₀→commits l=[] →
      V.N.Θ≤(agreeSet V.N.dom (V.N.Resp rv) (V.N.qw (V.word (commits h₀)) s v b γ)).card →
      Post true (h₀ ++ l)) :
    ASpecFam (chalE2T.grpT V.Tq V.kq >>= fun qv ↦
      queryOpenings V.i (List.ofFn fun k ↦ (V.pos (gv qv) k:ℕ)) >>= fun rows ↦
      if ∀ k,V.pv s v b γ (V.pos (gv qv)) rows k=(V.N.Resp rv).eval (V.N.dom (V.pos (gv qv) k)) then
        pure true
      else VerifierProgram.fail) Pre Post εmax :=
  finQryASpecθ_core (fvPQ V hok (V.N.Resp rv)) V.i V.Tq (mchgDrawC V.i) hok.hTq hok.hc hok.hch hok.ht rfl
    hok.hpos_eq (V.pv s v b γ) (fun _ ↦ V.N.Resp rv) (fun cs _ ↦ V.N.qw (V.word cs) s v b γ) V.N.Θ hok.hA
    (pure true) ⟨true,rfl⟩ Pre
    (fun h₀ hp ↦ by
      obtain ⟨hl,wd0,Wc,hc0⟩:=hpre h₀ hp
      exact ⟨wd0,Wc,hc0,fun ps rows r hr heq ↦ hok.hcom (commits h₀) wd0 Wc hl hc0 s v b γ ps rows r hr heq⟩)
    Post
    (fun h₀ b' l hp hret hcm hag ↦ by
      cases hret
      exact hPost h₀ l hp hcm (by rwa [← agree_eq_agreeSet]))
    εmax hok.heqT hok.hX hok.hM1
open Classical in
theorem grpTE_gamma_le (V:FinPQ WI (2 ^ h) ℓ ks) (g:Wd E2 (2 ^ h) (0 + ℓ)) (s:Fin (ks + 1)→E2)
    (v:List E2) (b:V.β) (hs:SmpGood V.N g s) (hb:V.N.adm b) (Q:Prop) (hQ:Q) :
    grpTE E2 V.Tγ V.N.kg (fun u ↦ ¬ (Q∧GammaGood V.N g s v b u))≤eSmpT E2 V.Tγ V.N.kg V.N.Nγ:=by
  refine le_trans (grpTE_mono E2 (Q:=fun u ↦ ¬ GammaGood V.N g s v b u) fun u hu hg ↦ hu ⟨hQ,hg⟩) ?_
  rw [grpTE_eq]
  exact mul_le_mul' le_rfl (ENNReal.div_le_div_right (hs v b hb) _)
variable (εmax) in
theorem finASpecPQ (V:FinPQ WI (2 ^ h) ℓ ks):FinASpecPQ εmax V:=by
  intro hok w σ s v hw
  obtain ⟨Sin⟩:=hok.hinner w σ s v hw
  have h0:(0:ℝ≥0∞)≤εmax:=bot_le
  refine ⟨Sin.bind' fun b ↦ ?_⟩
  let Inv:List (ℕ × ℕ × Word)→Prop:=fun cs ↦ cs.length=V.i + 1 ∧
    (∃ wd0 Wc,cs[V.i]? = some (h,wd0,Wc))∧SmpGood V.N (V.word cs) s∧V.N.adm b ∧
    ∀ D P,V.N.nm (V.word cs) s v=some (D,P) → ¬ V.N.ClF b D P
  unfold termPQ
  refine (ASpecFam.ofNoQuery (noQuery_grp6T V.Tγ V.N.kg) (reach_noGrind_zero (noGrind_grp6T V.Tγ V.N.kg))
    ((chalE2T.grpSpecT V.Tγ V.N.kg hok.hTγ Inv (fun u cs ↦ Inv cs∧GammaGood V.N (V.word cs) s v b u)
      (eSmpT E2 V.Tγ V.N.kg V.N.Nγ) hok.heγ fun cs hI ↦
        grpTE_gamma_le V (V.word cs) s v b hI.2.2.1 hI.2.2.2.1 _ hI).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) hok.heγT le_rfl le_rfl)).bind' fun γv ↦ ?_
  let Inv':List (ℕ × ℕ × Word)→Prop:=fun cs ↦ Inv cs∧GammaGood V.N (V.word cs) s v b (gv γv)
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.nr) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.nr))
    ((readFsSpec chalE2 (Inv:=Inv') (T:=0) h0 h0 V.N.nr).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun rv ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec Inv' εmax 0)).bind' fun _ ↦ ?_
  exact termQry V hok s v b (gv γv) rv (fun h₀ ↦ Inv' (commits h₀)) (fun _ hp ↦ ⟨hp.1.1,hp.1.2.1⟩)
    (fun b' _ ↦ b'=false) (fun h₀ _ hp _ hag ↦ by
      obtain ⟨D,P,hnm,hcl⟩:=gammaGood_name V.N _ s v b (gv γv) rv hp.2 hag
      exact absurd hcl (hp.1.2.2.2.2 D P hnm))
variable (εmax) in
theorem finASpecUPQ (V:FinPQ WI (2 ^ h) ℓ ks):FinASpecUPQ εmax V:=by
  intro hok w σ s v Nl
  obtain ⟨Sin⟩:=hok.hinnerU w σ s v Nl
  have h0:(0:ℝ≥0∞)≤εmax:=bot_le
  let Sm:List Ev→Prop:=fun h₀ ↦ V.i + 1≤(commits h₀).length ∧
    SmpGood V.N (V.word ((commits h₀).take (V.i + 1))) s
  have hSm : ∀ h₀ l,Sm h₀→Sm (h₀ ++ l):=fun h₀ l hj ↦
    ⟨le_commits_append hj.1 l,by simp only [take_commits_append hj.1 l]; exact hj.2⟩
  refine ⟨(((Sin.runRec Nl).frameAll Sm hSm).mono (fun h₀ hp ↦ ⟨⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,hp.2.2.1⟩,
    le_of_eq hp.1.symm,by rw [List.take_of_length_le (le_of_eq hp.1)]; exact hp.2.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun b ↦ ASpecFam.atLen fun N₁ ↦ ?_⟩
  let J1:List Ev→Prop:=fun h₀ ↦ Sm h₀∧RunAt (V.inner w σ s v) Nl N₁ b h₀∧V.N.adm b ∧
    (V.WOK w → ∀ D P,V.N.nm (V.word ((commits h₀).take (V.i + 1))) s v=some (D,P)→V.N.ClF b D P →
      WI.den w (V.N.rd D P)=σ)
  have hJ1 : ∀ h₀ l,J1 h₀→J1 (h₀ ++ l):=fun h₀ l hj ↦
    ⟨hSm h₀ l hj.1,hj.2.1.append l,hj.2.2.1,by simp only [take_commits_append hj.1.1 l]; exact hj.2.2.2⟩
  let Inv1:List (ℕ × ℕ × Word)→Prop:=fun cs ↦ cs.length=V.i + 1 ∧
    (∃ wd0 Wc,cs[V.i]? = some (h,wd0,Wc))∧SmpGood V.N (V.word cs) s∧V.N.adm b
  unfold termPQ
  refine ((((ASpecFam.ofNoQuery (noQuery_grp6T V.Tγ V.N.kg) (reach_noGrind_zero (noGrind_grp6T V.Tγ V.N.kg))
    ((chalE2T.grpSpecT V.Tγ V.N.kg hok.hTγ Inv1 (fun u cs ↦ Inv1 cs∧GammaGood V.N (V.word cs) s v b u)
      (eSmpT E2 V.Tγ V.N.kg V.N.Nγ) hok.heγ fun cs hI ↦
        grpTE_gamma_le V (V.word cs) s v b hI.2.2.1 hI.2.2.2 _ hI).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) hok.heγT le_rfl le_rfl)).runRec N₁).frameAll J1 hJ1).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨⟨hl,hc,-,hadm,hsnd⟩,hrun⟩,hsm⟩,hN⟩:=hp
      have ht:(commits h₀).take (V.i + 1)=commits h₀:=List.take_of_length_le (le_of_eq hl)
      refine ⟨⟨⟨hl,hc,?_,hadm⟩,hN⟩,hsm,hN ▸ hrun,hadm,?_⟩
      · have:=hsm.2; rwa [ht] at this
      · rw [ht]; exact hsnd)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun γv ↦ ASpecFam.atLen fun N₂ ↦ ?_
  let J2:List Ev→Prop:=fun h₀ ↦ J1 h₀∧RunAt (chalE2T.grpT V.Tγ V.N.kg) N₁ N₂ γv h₀ ∧
    GammaGood V.N (V.word ((commits h₀).take (V.i + 1))) s v b (gv γv)
  have hJ2 : ∀ h₀ l,J2 h₀→J2 (h₀ ++ l):=fun h₀ l hj ↦
    ⟨hJ1 h₀ l hj.1,hj.2.1.append l,by simp only [take_commits_append hj.1.1.1 l]; exact hj.2.2⟩
  let Inv2:List (ℕ × ℕ × Word)→Prop:=fun cs ↦ cs.length=V.i + 1 ∧
    ∃ wd0 Wc,cs[V.i]? = some (h,wd0,Wc)
  refine ((((ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.nr) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.nr))
    ((readFsSpec chalE2 (Inv:=Inv2) (T:=0) h0 h0 V.N.nr).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl (by split_ifs <;> simp) le_rfl)).runRec N₂).frameAll J2 hJ2).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨⟨hI,hgg⟩,hrun⟩,hj1⟩,hN⟩:=hp
      have ht:(commits h₀).take (V.i + 1)=commits h₀:=List.take_of_length_le (le_of_eq hI.1)
      exact ⟨⟨⟨hI.1,hI.2.1⟩,hN⟩,hj1,hN ▸ hrun,by rw [ht]; exact hgg⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun rv ↦ ASpecFam.atLen fun N₃ ↦ ?_
  let J3:List Ev→Prop:=fun h₀ ↦ J2 h₀∧RunAt (readFs chalE2 V.N.nr) N₂ N₃ rv h₀
  have hJ3 : ∀ h₀ l,J3 h₀→J3 (h₀ ++ l):=fun h₀ l hj ↦ ⟨hJ2 h₀ l hj.1,hj.2.append l⟩
  let PostR:Bool→List Ev→Prop:=fun b' h₀ ↦ b'=true →
    V.N.Θ≤(agreeSet V.N.dom (V.N.Resp rv)
      (V.N.qw (V.word ((commits h₀).take (V.i + 1))) s v b (gv γv))).card
  have Rem:=(ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec Inv2 εmax 0)).bind' fun _ ↦
      termQry V hok s v b (gv γv) rv (fun h₀ ↦ Inv2 (commits h₀)) (fun _ hp ↦ hp) PostR
        (fun h₀ l hp hcm hag _ ↦ by
          simp only [VerifierProgram.commits_app,hcm,List.append_nil,List.take_of_length_le (le_of_eq hp.1)]
          exact hag)
  refine (Rem.frameAll J3 hJ3).mono
    (fun h₀ hp ↦ by
      obtain ⟨⟨⟨hI,hrun⟩,hj2⟩,hN⟩:=hp
      exact ⟨hI,hj2,hN ▸ hrun⟩)
    (fun b' h₀ hp hbt ↦ ?_) le_rfl
  obtain ⟨hag,⟨⟨⟨-,hr1,hadm,hsnd⟩,hr2,hgg⟩,hr3⟩⟩:=hp
  obtain ⟨e1,a1⟩:=split_runs hr1
  obtain ⟨e2,a2⟩:=split_runs hr2
  obtain ⟨e3,a3⟩:=split_runs hr3
  exact ⟨b,_,_,e1,a1,hadm,hsnd,γv,rv,_,_,_,by rw [← e3]; exact e2,a2,a3,hgg,hag hbt⟩
end P78
end Lvm6.Whir.PQ
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ
namespace PT
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal
section Generic
variable {F:Type} [Field F] [Fintype F] [DecidableEq F] {n n' m':ℕ} (L:TailIface F n n' m')
noncomputable def coefQ0 (W:Tup F 0 →ₗ[F] F) (σ:F) (ps:Fin L.t→Fin n) (c:Fin L.t→F)
    (U:Tup F m'):Fin (L.t + 1)→F :=
  Fin.cons (W (L.φ U) - σ) fun k ↦ evx L.dom (ps k) (L.φ U) - c k
theorem glued0_sub (W:Tup F 0 →ₗ[F] F) (σ lam:F) (ps:Fin L.t→Fin n) (c:Fin L.t→F)
    (U:Tup F m') :
    glued0 L W lam ps U - gluedC0 σ lam c =
      ∑ j:Fin (L.t + 1),coefQ0 L W σ ps c U j * lam ^ (j:ℕ):=by
  rw [Fin.sum_univ_succ]
  simp only [glued0,gluedC0,coefQ0,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.coe_comp,Function.comp_apply,smul_eq_mul,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,
    Fin.val_succ,pow_zero,mul_one]
  have hs : ∑ x:Fin L.t,((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x:ℕ) + 1) =
      ∑ k:Fin L.t,lam ^ ((k:ℕ) + 1) * evx L.dom (ps k) (L.φ U) -
        ∑ k:Fin L.t,lam ^ ((k:ℕ) + 1) * c k:=by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring
end Generic
noncomputable section
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset Lvm.E2V Lvm6
  Lvm6.Params17BS
open scoped ENNReal NNReal
open Classical in
noncomputable def tailQryCore0 {h n' m':ℕ} (L:TailIface E2 (2 ^ h) n' m')
    (i TQ c:ℕ) (hTQ:TQ≤2 ^ 64) (hc:0 < c) (hch:c * h≤128) (ht:L.t≤(L.kq + 1) * c)
    (hc_eq:mchgDrawC i=c)
    (hpos_eq:L.pos=posE2 h c (L.kq + 1) L.t hc ht)
    (vals:List E2→(Fin L.t→Fin (2 ^ h))→List (List K)→Fin L.t→E2)
    (hi:List E2)
    (cur:List (ℕ × ℕ × Word)→Wd E2 (2 ^ h) 0)
    (W:Tup E2 0 →ₗ[E2] E2) (σv:E2) (A Lst:ℕ) (hA:2≤A)
    (Pre:List Ev→Prop)
    (Us:List Ev→Finset (Tup E2 m')) (hUs : ∀ h₀,Pre h₀→(Us h₀).card≤Lst)
    (hcom : ∀ h₀,Pre h₀ → ∃ wd Wc,(commits h₀)[i]? = some (h,wd,Wc) ∧
      ∀ ps rows (r:Fin L.t),rows.length=L.t→ rows.getD r.val []=Wc (ps r).val →
        vals hi ps rows r=qVals L (cur (commits h₀)) hi ps r)
    (Good:List Ev→List E2→List (List K)→Prop)
    (hGood_wit : ∀ h₀,Pre h₀ → ∃ S:Finset (Fin (2 ^ h)),S.card≤A - 1 ∧
      ∀ qv rows,qv.length=L.kq + 2→ rows.length=L.t → ¬ Good h₀ qv rows →
        ∃ U∈Us h₀,
          glued0 L W (qLam L qv) (qPos L qv) U=gluedC0 σv (qLam L qv) (vals hi (qPos L qv) rows) ∧
          (coefQ0 L W σv (qPos L qv) (vals hi (qPos L qv) rows) U=0 →
            ∀ r:Fin L.t,vals hi (qPos L qv) rows r=qVals L (cur (commits h₀)) hi (qPos L qv) r →
              qPos L qv r∈S))
    (Post:List E2 × List (List K)→List Ev→Prop)
    (hPost : ∀ h₀ qv rows l,Pre h₀→Good h₀ qv rows→commits l=[] →
      Post (qv,rows) (h₀ ++ l))
    (εmax:ENNReal) (heQ:eQry2Tθ L TQ (Lst) A 0 0≤εmax)
    (hX : ∀ x y,eQry2Tθ L TQ (Lst) A x y ≤
      eQry2Tθ L TQ (Lst) A 0 0 + mchgX (Function.update (fun _ => (0,0)) i (x,y)))
    (hM1 : ∀ θ θ':Amb,θ≤θ'→mchgM θ * ((A - 1 + (θ' i).1:ℕ):ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((A - 1 + (θ i).1:ℕ):ℝ≥0∞) ^ L.t)
    (hM2 : ∀ θ θ':Amb,θ≤θ'→mchgM θ * ((2 ^ h + (θ' i).2:ℕ):ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((2 ^ h + (θ i).2:ℕ):ℝ≥0∞) ^ L.t) :
    ASpecFam (grp6T TQ (L.kq + 1) >>= fun qv =>
        queryOpenings i (List.ofFn fun k => (qPos L qv k:ℕ)) >>= fun rows =>
        pure (qv,rows))
      Pre Post εmax:=by
  classical
  let done:ℕ→ℕ:=fun m => min L.t (m * c)
  let rem:ℕ→ℕ:=fun m => L.t - done m
  let dm:ℕ→ℕ:=fun m => done (m + 1) - done m
  let getW:List Ev→Word:=fun h₀ =>
    match (commits h₀)[i]? with | some (_,_,Wc) => Wc | none => fun _ => []
  let getS:List Ev→Finset (Fin (2 ^ h)):=fun h₀ =>
    if hp:Pre h₀ then (hGood_wit h₀ hp).choose else ∅
  let okPref:List Ev→List E2→List Snap→Prop:=fun h₀ xs σs =>
    ∀ r:Fin (done xs.length),
      drawDig h (xs.getD (r.val / c) 0) (r.val % c) ∈
        getS h₀∪ambigPos h (getW h₀) (σs.getD (r.val / c) (fun _ _ => ∅)) i
  let prodCard:List Ev→List E2→List Snap→ENNReal:=fun h₀ xs σs =>
    ∏ r:Fin (done xs.length),
      (((σs.getD (r.val / c) (fun _ _ => ∅)) i (drawDig h (xs.getD (r.val / c) 0) (r.val % c)).val).card:ENNReal)
  let lamCoef:ENNReal:=(((L.t + 2) * Lst:ℕ):ENNReal) / (Fintype.card E2:ENNReal)
  let pEff:Amb→ENNReal:=fun θ => (((A - 1 + (θ i).1:ℕ):ENNReal) / ((2 ^ h:ℕ):ENNReal))
  let pRow:Amb→ENNReal:=fun θ => (((2 ^ h + (θ i).2:ℕ):ENNReal) / ((2 ^ h:ℕ):ENNReal))
  let Φ:Amb→List Ev→List E2→List Snap→ENNReal:=fun θ h₀ xs σs =>
    if xs.length≤L.kq + 1 then
      (if okPref h₀ xs σs then pEff θ ^ rem xs.length else 0) +
      prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef
    else
      if ∃ rows,AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k:ℕ)) rows ∧ ¬ Good h₀ xs rows then 1 else 0
  let eQ:Amb→ENNReal:=fun θ => eQry2Tθ L TQ (Lst) A (θ i).1 (θ i).2
  have hqPos_eq : ∀ (xs:List E2) (r:Fin L.t),
      qPos L xs r=drawDig h (xs.getD (r.val / c) 0) (r.val % c):=fun xs r => by
    unfold qPos; rw [hpos_eq]; rfl
  have hdone_full:done (L.kq + 1)=L.t:=Nat.min_eq_left ht
  have hrem_full:rem (L.kq + 1)=0:=by simp [rem,hdone_full]
  have hΦ0 : ∀ θ h₀,Pre h₀→thrP TQ * Φ θ h₀ [] []≤eQ θ:=by
    intro θ h₀ hp
    have hdone0:done 0=0:=by simp [done]
    have hrem0:rem 0=L.t:=by simp [rem,hdone0]
    have hok0:okPref h₀ [] []:=fun r => absurd r.isLt (by simp [hdone0])
    have hprod0:prodCard h₀ [] []=1:=by
      unfold prodCard
      rw [Finset.prod_eq_one]
      intro r; exact absurd r.isLt (by simp [hdone0])
    simp only [Φ,List.length_nil,Nat.zero_le,↓reduceIte,hok0,hrem0,hprod0,one_mul]
    simp only [eQ,eQry2Tθ]
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    rw [add_comm,mul_comm]
  have hΦstep : ∀ θ h₀ xs σs σ,Pre h₀→xs.length≤L.kq + 1→σs.length=xs.length→SnapOKθ θ h₀ σ →
      (Fintype.card E2:ENNReal)⁻¹ * ∑ y:E2,Φ θ h₀ (xs ++ [y]) (σs ++ [σ])≤Φ θ h₀ xs σs:=by
    intro θ h₀ xs σs σ hp hle hlen hσ
    obtain ⟨wd,Wc,hcom_i,hvals_c⟩:=hcom h₀ hp
    have hgetW:getW h₀=Wc:=by simp [getW,hcom_i]
    have hScard:(getS h₀).card≤A - 1:=by simp only [getS,hp,↓reduceDIte]; exact (hGood_wit h₀ hp).choose_spec.1
    by_cases hlt:xs.length < L.kq + 1
    ·
      set m:=xs.length
      have hlen_y : ∀ y:E2,(xs ++ [y]).length=m + 1:=fun _ => by simp [m]
      have hle1 : ∀ y:E2,(xs ++ [y]).length≤L.kq + 1:=fun y => by rw [hlen_y y]; omega
      have hdm_le:dm m≤c:=by
        unfold dm done
        have:(m + 1) * c=m * c + c:=by ring
        omega
      have hdone_add:done (m + 1)=done m + dm m:=by
        unfold dm done
        have:(m + 1) * c=m * c + c:=by ring
        omega
      have hrem_add:rem m=dm m + rem (m + 1):=by
        unfold rem
        have h1:done (m + 1)≤L.t:=Nat.min_le_left _ _
        omega
      have hdone_eq_mc : ∀ r:ℕ,done m≤r→ r < done (m + 1)→ r / c=m∧r % c=r - done m:=by
        intro r hr1 hr2
        have hmul1:(m + 1) * c=m * c + c:=by ring
        have hlt_mc:m * c < L.t:=by
          by_contra hge
          have h1:done m=L.t:=Nat.min_eq_left (by omega)
          have h2:done (m + 1)=L.t:=Nat.min_eq_left (by omega)
          omega
        have hdm_eq:done m=m * c:=Nat.min_eq_right (by omega)
        have hdm1_le:done (m + 1)≤(m + 1) * c:=Nat.min_le_right _ _
        have hr_lo:m * c≤r:=by omega
        have hr_hi:r < m * c + c:=by omega
        have hdiv:r / c=m:=by
          have hr_eq:r=c * m + (r - m * c):=by rw [Nat.mul_comm c m]; omega
          rw [hr_eq,Nat.mul_add_div hc,Nat.div_eq_of_lt (by omega),add_zero]
        have hmod:r % c=r - m * c:=by
          have hda:=Nat.div_add_mod r c
          rw [hdiv,Nat.mul_comm c m] at hda; omega
        exact ⟨hdiv,by omega⟩
      have hget_old : ∀ (y:E2) (r:ℕ),r < done m →
          (xs ++ [y]).getD (r / c) 0=xs.getD (r / c) 0 ∧
          (σs ++ [σ]).getD (r / c) (fun _ _ => ∅)=σs.getD (r / c) (fun _ _ => ∅):=by
        intro y r hr
        have hr_mc:r < m * c:=lt_of_lt_of_le hr (Nat.min_le_right _ _)
        have hrc:r / c < m:=(Nat.div_lt_iff_lt_mul hc).mpr hr_mc
        have h1:r / c < xs.length:=hrc
        have h2:r / c < σs.length:=by omega
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h1,List.getElem?_append_left h2,and_self]
      have hget_new : ∀ (y:E2),
          (xs ++ [y]).getD m 0=y∧(σs ++ [σ]).getD m (fun _ _ => ∅)=σ:=by
        intro y
        have h1:(xs ++ [y]).getD m 0=y:=by
          rw [List.getD_eq_getElem?_getD,show m=xs.length from rfl,List.getElem?_concat_length]; rfl
        have h2:(σs ++ [σ]).getD m (fun _ _ => ∅)=σ:=by
          rw [List.getD_eq_getElem?_getD,show m=σs.length from hlen.symm,List.getElem?_concat_length]; rfl
        exact ⟨h1,h2⟩
      have hok_split : ∀ y:E2,okPref h₀ (xs ++ [y]) (σs ++ [σ]) ↔
          okPref h₀ xs σs ∧ ∀ u:Fin (dm m),drawDig h y u.val∈getS h₀∪ambigPos h Wc σ i:=by
        intro y
        have hdone_y:done (xs ++ [y]).length=done (m + 1):=by rw [hlen_y y]
        unfold okPref
        constructor
        · intro hall
          refine ⟨fun r => ?_,fun u => ?_⟩
          · have hrlt:r.val < done m:=r.isLt
            have hlt':r.val < done (xs ++ [y]).length:=by rw [hdone_y]; omega
            have h:=hall ⟨r.val,hlt'⟩
            have ho:=hget_old y r.val hrlt
            simpa only [ho.1,ho.2] using h
          · have hult:=u.isLt
            have hlt1:done m + u.val < done (m + 1):=by omega
            have hlt':done m + u.val < done (xs ++ [y]).length:=by rw [hdone_y]; exact hlt1
            have h:=hall ⟨done m + u.val,hlt'⟩
            obtain ⟨hdiv,hmod⟩:=hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) hlt1
            have hmod':(done m + u.val) % c=u.val:=by omega
            have hn:=hget_new y
            simpa only [hdiv,hmod',hn.1,hn.2,hgetW] using h
        · rintro ⟨hold,hnew⟩ r
          have hrlt:r.val < done (m + 1):=by rw [← hdone_y]; exact r.isLt
          by_cases hr:r.val < done m
          · have ho:=hget_old y r.val hr
            simpa only [ho.1,ho.2] using hold ⟨r.val,hr⟩
          · obtain ⟨hdiv,hmod⟩:=hdone_eq_mc r.val (by omega) hrlt
            have hu:r.val - done m < dm m:=by omega
            have hn:=hget_new y
            simpa only [hdiv,hmod,hn.1,hn.2,hgetW] using hnew ⟨r.val - done m,hu⟩
      have hprod_split : ∀ y:E2,prodCard h₀ (xs ++ [y]) (σs ++ [σ]) =
          prodCard h₀ xs σs * ∏ u:Fin (dm m),((σ i (drawDig h y u.val).val).card:ENNReal):=by
        intro y
        have hdone_y:done (xs ++ [y]).length=done m + dm m:=by rw [hlen_y y,hdone_add]
        unfold prodCard
        have hfin_eq:(∏ r:Fin (done (xs ++ [y]).length),
            ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
              (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card:ENNReal)) =
            (∏ r:Fin (done m + dm m),
              ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
                (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card:ENNReal)):=by
          refine Finset.prod_bij (fun r _ => ⟨r.val,by rw [← hdone_y]; exact r.isLt⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val,by rw [hdone_y]; exact r.isLt⟩,Finset.mem_univ _,Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hfin_eq,Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          have ho:=hget_old y r.val r.isLt
          simp only [Fin.val_castAdd,ho.1,ho.2]
        · refine Finset.prod_congr rfl fun u _ => ?_
          have hult:=u.isLt
          obtain ⟨hdiv,hmod⟩:=hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) (by omega)
          have hmod':(done m + u.val) % c=u.val:=by omega
          have hn:=hget_new y
          simp only [Fin.val_natAdd,hdiv,hmod',hn.1,hn.2]
      have hle_xs:xs.length≤L.kq + 1:=hle
      simp only [Φ,hle_xs,↓reduceIte,hle1]
      rw [Finset.sum_add_distrib,mul_add]
      refine add_le_add ?_ ?_
      ·
        by_cases hok:okPref h₀ xs σs
        · simp only [hok,↓reduceIte,hok_split,true_and]
          set S_eff:=getS h₀∪ambigPos h Wc σ i
          have hSeff_card:S_eff.card≤A - 1 + (θ i).1:=by
            have ha:=card_ambigPos_leθ hσ hcom_i
            have hu:=Finset.card_union_le (getS h₀) (ambigPos h Wc σ i)
            show (getS h₀∪ambigPos h Wc σ i).card≤A - 1 + (θ i).1
            omega
          have hite_prod : ∀ y:E2,(if ∀ u:Fin (dm m),drawDig h y u.val∈S_eff then pEff θ ^ rem (m + 1) else 0) =
              (∏ u:Fin (dm m),(if drawDig h y u.val∈S_eff then (1:ENNReal) else 0)) * pEff θ ^ rem (m + 1):=by
            intro y
            by_cases hall : ∀ u:Fin (dm m),drawDig h y u.val∈S_eff
            · rw [ite_eq_left hall,Finset.prod_eq_one (fun u _ => ite_eq_left (hall u)),one_mul]
            · rw [ite_eq_right hall]
              push Not at hall; obtain ⟨u0,hu0⟩:=hall
              rw [Finset.prod_eq_zero (Finset.mem_univ u0) (ite_eq_right hu0),zero_mul]
          simp_rw [hlen_y,hite_prod,← Finset.sum_mul,← mul_assoc]
          rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => if p∈S_eff then (1:ENNReal) else 0)]
          have hsum_ind : ∑ p:Fin (2 ^ h),(if p∈S_eff then (1:ENNReal) else 0)=(S_eff.card:ENNReal):=by
            rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
            congr 2; ext p; simp
          rw [hsum_ind,hrem_add,pow_add]
          refine mul_le_mul' (pow_le_pow_left' ?_ _) le_rfl
          exact ENNReal.div_le_div_right (by exact_mod_cast hSeff_card) _
        · simp only [hok,↓reduceIte,hok_split,false_and,Finset.sum_const_zero,mul_zero,le_rfl]
      ·
        simp_rw [hlen_y,hprod_split]
        have hfact : ∀ y:E2,
            prodCard h₀ xs σs * (∏ u:Fin (dm m),((σ i (drawDig h y u.val).val).card:ENNReal)) *
              pRow θ ^ rem (m + 1) * lamCoef =
            (∏ u:Fin (dm m),((σ i (drawDig h y u.val).val).card:ENNReal)) *
              (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef):=fun y => by ring
        simp_rw [hfact,← Finset.sum_mul,← mul_assoc]
        rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => ((σ i p.val).card:ENNReal))]
        have hsum_le:=sum_snap_card_leθ hσ hcom_i
        have hpow_le:((∑ p:Fin (2 ^ h),((σ i p.val).card:ENNReal)) / ((2 ^ h:ℕ):ENNReal)) ^ dm m ≤
            pRow θ ^ dm m:=pow_le_pow_left' (ENNReal.div_le_div_right hsum_le _) _
        calc ((∑ p:Fin (2 ^ h),((σ i p.val).card:ENNReal)) / ((2 ^ h:ℕ):ENNReal)) ^ dm m *
              prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef
            = ((∑ p:Fin (2 ^ h),((σ i p.val).card:ENNReal)) / ((2 ^ h:ℕ):ENNReal)) ^ dm m *
                (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef):=by ring
          _≤pRow θ ^ dm m * (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef):=mul_le_mul' hpow_le le_rfl
          _=prodCard h₀ xs σs * pRow θ ^ rem m * lamCoef:=by rw [hrem_add,pow_add]; ring
    ·
      have hlen_eq:xs.length=L.kq + 1:=by omega
      have hnot_le : ∀ y:E2,¬ (xs ++ [y]).length≤L.kq + 1:=fun _ => by simp; omega
      simp only [Φ,hnot_le,hlen_eq,le_rfl,↓reduceIte,hrem_full,pow_zero,mul_one]
      by_cases hok:okPref h₀ xs σs
      ·
        simp only [hok,↓reduceIte]
        refine le_trans ?_ le_self_add
        calc (Fintype.card E2:ENNReal)⁻¹ * ∑ y:E2,(if ∃ rows,_ then (1:ENNReal) else 0)
            ≤ (Fintype.card E2:ENNReal)⁻¹ * ∑ _y:E2,(1:ENNReal):=by
              gcongr with y; split_ifs <;> simp
          _=1:=by
              rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
                ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
      ·
        simp only [hok,↓reduceIte,zero_add]
        set ps:Fin L.t→Fin (2 ^ h):=fun r => drawDig h (xs.getD (r.val / c) 0) (r.val % c)
        have hps_eq : ∀ (y:E2) (r:Fin L.t),qPos L (xs ++ [y]) r=ps r:=fun y r => by
          rw [hqPos_eq]
          have hrc:r.val / c < xs.length:=by
            rw [hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
          simp only [ps,List.getD_eq_getElem?_getD,List.getElem?_append_left hrc]
        have hlam_eq : ∀ y:E2,qLam L (xs ++ [y])=y:=fun y => by
          unfold qLam
          rw [List.getD_eq_getElem?_getD,← hlen_eq,List.getElem?_concat_length]; rfl
        let validF:Finset (Fin L.t→List K) :=
          Fintype.piFinset fun r:Fin L.t => (σs.getD (r.val / c) (fun _ _ => ∅)) i (ps r).val
        have hcard_validF:(validF.card:ENNReal)=prodCard h₀ xs σs:=by
          have hdeq:done xs.length=L.t:=by rw [hlen_eq,hdone_full]
          rw [Fintype.card_piFinset,Nat.cast_prod]
          unfold prodCard
          refine Finset.prod_bij (fun r _ => ⟨r.val,by rw [hdeq]; exact r.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val,by have hr:=r.isLt; omega⟩,
              Finset.mem_univ _,Fin.ext rfl⟩)
            (fun _ _ => rfl)
        set Ls:=Us h₀
        let badL:(Fin L.t→List K) × Tup E2 m'→Finset E2:=fun pU =>
          Finset.univ.filter fun lam:E2 =>
            let co:=coefQ0 L W σv ps (vals hi ps (List.ofFn pU.1)) pU.2
            co≠0 ∧ ∑ j:Fin (L.t + 1),co j * lam ^ (j:ℕ)=0
        have hbad_sub:(Finset.univ.filter fun lam:E2 =>
            ∃ rows,AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k:ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows) ⊆ (validF ×ˢ Ls).biUnion badL:=by
          intro lam hlam
          obtain ⟨rows,hans,hng⟩:=(Finset.mem_filter.mp hlam).2
          obtain ⟨ht',wd',Wc',hc',hrlen,hr_mem⟩:=hans
          rw [hcom_i,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at hc'
          obtain ⟨rfl,rfl,rfl⟩:=hc'
          have hrlen':rows.length=L.t:=by simpa using hrlen
          let f:Fin L.t→List K:=fun r => rows[r.val]'(by omega)
          have hf_eq:List.ofFn f=rows:=List.ext_getElem (by simp [hrlen']) fun r h1 h2 => by simp [f]
          have hf_mem:f∈validF:=by
            rw [Fintype.mem_piFinset]
            intro r
            have hr':=hr_mem r.val (by simp)
            have hrc:r.val / c < σs.length:=by
              rw [hlen,hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
            rw [hc_eq,List.getElem?_append_left hrc] at hr'
            have hget:(σs.getD (r.val / c) (fun _ _ => ∅))=σs[r.val / c]'hrc:=by
              rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hrc]; rfl
            rw [hget]
            rw [List.getElem?_eq_getElem hrc] at hr'
            have hps_r:(List.ofFn fun k:Fin L.t => (qPos L (xs ++ [lam]) k:ℕ))[r.val]'(by simp) % 2 ^ h =
                (ps r).val:=by
              rw [List.getElem_ofFn,hps_eq lam r,Nat.mod_eq_of_lt (ps r).isLt]
            have hrow_r:rows.getD r.val []=f r :=
              List.getD_eq_getElem _ _ (by omega)
            simpa only [hrow_r,hps_r] using hr'
          obtain ⟨U,hU,hgl,hzero⟩:=(hGood_wit h₀ hp).choose_spec.2 (xs ++ [lam]) rows
            (by simp [hlen_eq]) hrlen' hng
          have hps_fun:qPos L (xs ++ [lam])=ps:=funext (hps_eq lam)
          rw [hps_fun,hlam_eq lam,← hf_eq] at hgl
          rw [hps_fun,← hf_eq] at hzero
          have hco_ne:coefQ0 L W σv ps (vals hi ps (List.ofFn f)) U≠0:=by
            intro hco0
            apply hok
            intro r
            have hdeq:done xs.length=L.t:=by rw [hlen_eq,hdone_full]
            have hr_lt:r.val < L.t:=by have hr:=r.isLt; omega
            let r':Fin L.t:=⟨r.val,hr_lt⟩
            by_cases hcan:f r'=Wc (ps r').val
            · have hget_f:(List.ofFn f).getD r'.val []=Wc (ps r').val:=by
                rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]; exact hcan
              have hv:=hvals_c ps (List.ofFn f) r' (by simp) hget_f
              refine Finset.mem_union_left _ ?_
              simp only [getS,hp,↓reduceDIte]
              exact hzero hco0 r' hv
            · refine Finset.mem_union_right _ ?_
              rw [hgetW]
              simp only [ambigPos,Finset.mem_filter,Finset.mem_univ,true_and]
              exact ⟨f r',Fintype.mem_piFinset.mp hf_mem r',hcan⟩
          refine Finset.mem_biUnion.mpr ⟨(f,U),Finset.mem_product.mpr ⟨hf_mem,hU⟩,?_⟩
          simp only [badL,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨hco_ne,by rw [← glued0_sub,hgl,sub_self]⟩
        have hbadL_card : ∀ pU∈validF ×ˢ Ls,(badL pU).card≤L.t + 2:=by
          intro pU _
          set co:=coefQ0 L W σv ps (vals hi ps (List.ofFn pU.1)) pU.2
          by_cases hco:co=0
          · have:badL pU = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1 hco
            rw [this]; simp
          · have hsub:badL pU ⊆ Finset.univ.filter fun lam:E2 => ∑ j:Fin (L.t + 1),co j * lam ^ (j:ℕ)=0:=by
              intro lam hlam
              simp only [badL,Finset.mem_filter,Finset.mem_univ,true_and] at hlam ⊢
              exact hlam.2
            exact ((Finset.card_le_card hsub).trans
              (LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le co (Function.ne_iff.mp hco))).trans (by omega)
        have hcard_le:((Finset.univ.filter fun lam:E2 =>
            ∃ rows,AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k:ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows).card:ENNReal) ≤
            prodCard h₀ xs σs * (((L.t + 2) * Lst:ℕ):ENNReal):=by
          have hnat:(Finset.univ.filter fun lam:E2 =>
              ∃ rows,AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k:ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card ≤
              validF.card * ((L.t + 2) * Lst):=by
            calc _≤((validF ×ˢ Ls).biUnion badL).card:=Finset.card_le_card hbad_sub
              _ ≤ ∑ pU∈validF ×ˢ Ls,(badL pU).card:=Finset.card_biUnion_le
              _ ≤ ∑ _pU∈validF ×ˢ Ls,(L.t + 2):=Finset.sum_le_sum hbadL_card
              _=validF.card * Ls.card * (L.t + 2):=by
                  rw [Finset.sum_const,Finset.card_product,smul_eq_mul]
              _≤validF.card * Lst * (L.t + 2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hUs h₀ hp))
              _=validF.card * ((L.t + 2) * Lst):=by ring
          calc _≤((validF.card * ((L.t + 2) * Lst):ℕ):ENNReal):=by exact_mod_cast hnat
            _=prodCard h₀ xs σs * (((L.t + 2) * Lst:ℕ):ENNReal):=by
                rw [Nat.cast_mul,hcard_validF]
        have hsum_ind : ∑ y:E2,(if ∃ rows,AnsOK h₀ (σs ++ [σ]) i
              (List.ofFn fun k => (qPos L (xs ++ [y]) k:ℕ)) rows ∧ ¬ Good h₀ (xs ++ [y]) rows
              then (1:ENNReal) else 0) =
            ((Finset.univ.filter fun lam:E2 =>
              ∃ rows,AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k:ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card:ENNReal):=by
          rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [hsum_ind]
        calc (Fintype.card E2:ENNReal)⁻¹ * _
            ≤ (Fintype.card E2:ENNReal)⁻¹ * (prodCard h₀ xs σs * (((L.t + 2) * Lst:ℕ):ENNReal)) :=
              mul_le_mul' le_rfl hcard_le
          _=prodCard h₀ xs σs * lamCoef:=by
              unfold lamCoef; rw [div_eq_mul_inv]; ring
  have hΦleaf : ∀ θ h₀ xs σs rows,Pre h₀→xs.length=L.kq + 1 + 1→σs.length=L.kq + 1 + 1 →
      AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k:ℕ)) rows → ¬ Good h₀ xs rows→1≤Φ θ h₀ xs σs:=by
    intro θ h₀ xs σs rows _ hxl _ hans hng
    have hnot : ¬ xs.length≤L.kq + 1:=by omega
    simp only [Φ,hnot,↓reduceIte]
    rw [ite_eq_left ⟨rows,hans,hng⟩]
  have hu1 : ∀ θ:Amb,A - 1 + (θ i).1≠0:=fun θ => by omega
  have hu2 : ∀ θ:Amb,2 ^ h + (θ i).2≠0:=fun θ => by positivity
  have he : ∀ θ,eQ θ≤εmax + mchgX θ:=fun θ =>
    (hX (θ i).1 (θ i).2).trans (add_le_add heQ (mchgX_mono (update_zero_le θ i le_rfl le_rfl)))
  have heraise : ∀ θ θ':Amb,θ≤θ'→mchgM θ * eQ θ'≤mchgM θ' * eQ θ:=by
    intro θ θ' hθ
    simp only [eQ,eQry2Tθ]
    rw [mul_left_comm,mul_left_comm (mchgM θ')]
    refine mul_le_mul' le_rfl ?_
    rw [mul_add,mul_add]
    refine add_le_add ?_ (ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) le_rfl (hM1 θ θ' hθ))
    rw [mul_left_comm,mul_left_comm (mchgM θ')]
    exact mul_le_mul' le_rfl (ratio_pow_le (hu2 θ) (Nat.add_le_add_left (hθ i).2 _) le_rfl (hM2 θ θ' hθ))
  have hΦraise : ∀ θ θ':Amb,θ≤θ' → ∀ h₀ xs σs,mchgM θ * Φ θ' h₀ xs σs≤mchgM θ' * Φ θ h₀ xs σs:=by
    intro θ θ' hθ h₀ xs σs
    simp only [Φ]
    split_ifs
    · rw [mul_add,mul_add]
      refine add_le_add ?_ ?_
      · exact ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) (Nat.sub_le _ _) (hM1 θ θ' hθ)
      · have hr:=ratio_pow_le (n:=2 ^ h) (r:=rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
          (Nat.sub_le _ _) (hM2 θ θ' hθ)
        calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
            = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length):=by ring
          _≤prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length):=mul_le_mul' le_rfl hr
          _=mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef):=by ring
    · rw [mul_add,mul_add]
      refine add_le_add (by simp) ?_
      have hr:=ratio_pow_le (n:=2 ^ h) (r:=rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
        (Nat.sub_le _ _) (hM2 θ θ' hθ)
      calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
          = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length):=by ring
        _≤prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length):=mul_le_mul' le_rfl hr
        _=mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef):=by ring
    all_goals exact mul_le_mul' (mchgM_mono hθ) le_rfl
  have hPost' : ∀ h₀ xs rows a l,Pre h₀→Good h₀ xs rows →
      VerifierProgram.ret (xs,rows)=VerifierProgram.ret a→commits l=[]→Post a (h₀ ++ l) :=
    fun h₀ xs rows a l hp hgd hret hcm => by
      simp only [VerifierProgram.ret.injEq] at hret; subst hret
      exact hPost h₀ xs rows l hp hgd hcm
  exact
    { S:=fun θ => grp6T_query_ASpecθ θ TQ (L.kq + 1) i hTQ
        (fun qv => List.ofFn fun k => (qPos L qv k:ℕ))
        (fun qv rows => VerifierProgram.ret (qv,rows))
        (fun qv rows => Or.inl ⟨_,rfl⟩)
        Pre Good Post (εmax + mchgX θ) (eQ θ) (he θ) (Φ θ) (hΦ0 θ) (hΦstep θ) (hΦleaf θ) hPost'
      D_eq:=fun θ θ' => by rw [grp6T_query_ASpecθ_D,grp6T_query_ASpecθ_D]
      raise:=fun θ θ' hθ h₀ l σs => by
        rw [grp6T_query_ASpecθ_V,grp6T_query_ASpecθ_V]
        exact grp6TV_raise (mchgM_mono hθ) (heraise θ θ' hθ) (hΦraise θ θ' hθ) h₀ l σs }
theorem pos_mem_agree_of_coef0 {h n' m':ℕ} (L:TailIface E2 (2 ^ h) n' m') (f:Wd E2 (2 ^ h) 0)
    (W:Tup E2 0 →ₗ[E2] E2) (σ:E2) (hi:List E2) (U:Tup E2 m') (ps:Fin L.t→Fin (2 ^ h))
    (c:Fin L.t→E2) (hc:coefQ0 L W σ ps c U=0) (k:Fin L.t) (hk:c k=qVals L f hi ps k) :
    ps k∈agree L.dom (L.cand hi U) f:=by
  have:=congrFun hc k.succ
  simp only [coefQ0,Fin.cons_succ,Pi.zero_apply,sub_eq_zero,hk,qVals,evx,
    LinearMap.coe_mk,AddHom.coe_mk] at this
  rw [mem_agree0]
  simp only [TailIface.cand,Pi.add_apply,Polynomial.eval_add,this]
  ring
noncomputable def namedU {WI:WtIface E2} {n' ℓ' ks:ℕ} (V:FinPQ WI n' ℓ' ks) (g:Wd E2 n' (0 + ℓ'))
    (s:Fin (ks + 1)→E2) (v:List E2):Finset (Tup E2 (0 + ℓ')) :=
  ((V.N.nm g s v).map fun DP ↦ V.N.rd DP.1 DP.2).toFinset
theorem card_namedU_le {WI:WtIface E2} {n' ℓ' ks:ℕ} (V:FinPQ WI n' ℓ' ks) (g:Wd E2 n' (0 + ℓ'))
    (s:Fin (ks + 1)→E2) (v:List E2):(namedU V g s v).card≤1:=by
  unfold namedU
  cases V.N.nm g s v <;> simp
theorem mem_namedU {WI:WtIface E2} {n' ℓ' ks:ℕ} {V:FinPQ WI n' ℓ' ks} {g:Wd E2 n' (0 + ℓ')}
    {s:Fin (ks + 1)→E2} {v:List E2} {U:Tup E2 (0 + ℓ')} :
    U∈namedU V g s v ↔ ∃ D P,V.N.nm g s v=some (D,P)∧V.N.rd D P=U:=by
  unfold namedU
  rcases V.N.nm g s v with _ | ⟨D,P⟩
  · simp
  · simp only [Option.map_some,Option.mem_toFinset,Option.mem_def,Option.some.injEq]
    exact ⟨fun e ↦ ⟨D,P,rfl,e⟩,fun ⟨D',P',e,e'⟩ ↦ by cases e; exact e'⟩
end
end PT
noncomputable section
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram
  Finset Lvm.E2V Lvm6 Lvm6.Params17BS PT
open scoped ENNReal NNReal
open Classical in
theorem tailASpecPQ {WI:WtIface E2} (εmax:ℝ≥0∞) {h ℓ n' ℓ' ks:ℕ}
    (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) (a:ℕ) :
    TailASpecPQ εmax M V a:=by
  intro hok hsmp w hw rs σ
  refine ⟨?_⟩
  have h0:(0:ℝ≥0∞)≤εmax:=bot_le
  set W:=WI.den (wFolds WI ℓ rs w) with hWdef
  set σv:=foldsC ℓ rs σ
  set A:=aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  let cur:List (ℕ × ℕ × Word)→Wd E2 (2 ^ h) 0:=fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)
  let D0:List (ℕ × ℕ × Word)→Prop:=fun cs ↦
    (cs.length=M.i + 1 ∧ ∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc)) ∧
      TViol M.L.dom (cur cs) W σv A M.L.d (fun _ ↦ True)
  let C1:List (ℕ × ℕ × Word)→Prop:=fun cs ↦
    cs.length=M.i + 2∧(∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc)) ∧
      (∃ wd1 Wc1,cs[M.i + 1]? = some (M.ht,wd1,Wc1))
  let D1:List (ℕ × ℕ × Word)→Prop:=fun cs ↦
    C1 cs∧TViol M.L.dom (cur cs) W σv A M.L.d (fun _ ↦ True)
  have hWH:=hok.hWH w hw rs
  unfold tailPQ
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 M.L.nh) (reach_noGrind_zero (noGrind_readFs_chalE2 M.L.nh))
    ((readFsSpec chalE2 (Inv:=D0) (T:=0) h0 h0 M.L.nh).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun hi ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_commit (noQuery_ret _)) (reach_noGrind_zero (noGrind_commit (noGrind_ret _)))
    (Spec.commitP (Post:=fun _ h ↦ D1 (commits h)) M.ht M.wd (fun h₀ word hP _ ↦ by
      rw [commits_append_commit]
      obtain ⟨⟨hl,wd0,Wc,hci⟩,hT⟩:=hP
      refine ⟨⟨by simp [hl],⟨wd0,Wc,by rw [List.getElem?_append_left (by omega)]; exact hci⟩,
        ⟨M.wd,word,by rw [List.getElem?_append_right (by omega),hl,Nat.sub_self]; rfl⟩⟩,?_⟩
      show TViol M.L.dom (foldsQ M.L.dom ℓ rs (M.word (commits h₀ ++ [(M.ht,M.wd,word)]))) W σv A M.L.d _
      rw [hok.hstab _ _ hl]
      exact hT) h0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec D1 εmax 0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_grp6T M.Ts ks) (reach_noGrind_zero (noGrind_grp6T M.Ts ks))
    ((chalE2T.grpSpecT M.Ts ks hok.hTs D1
      (fun u cs ↦ D1 cs∧(V.N.smpOK u=true→SmpGood V.N (V.word cs) u))
      (eSmpT E2 M.Ts ks V.N.N₁) hok.heS fun cs hI ↦ by
        refine le_trans (grpTE_mono E2
          (Q:=fun u ↦ V.N.smpOK u=true ∧ ¬ SmpGood V.N (V.word cs) u) fun u hu ↦ by
            by_contra hc
            exact hu ⟨hI,fun hk ↦ by by_contra hs; exact hc ⟨hk,hs⟩⟩) ?_
        rw [grpTE_eq]
        unfold eSmpT
        gcongr
        exact hsmp (V.word cs)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heST le_rfl le_rfl)).bind' fun sv ↦ ?_
  set s:=(gv sv:Fin (ks + 1)→E2)
  refine (ASpecFam.require (c:=V.N.smpOK s=true)
    (Post:=fun _ h₀ ↦ D1 (commits h₀)∧SmpGood V.N (V.word (commits h₀)) s)
    fun _ hp hc ↦ ⟨hp.1,hp.2 hc⟩).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.na) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.na))
    ((readFsSpec chalE2 (Inv:=fun cs ↦ D1 cs∧SmpGood V.N (V.word cs) s) (T:=0) h0 h0 V.N.na).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun v ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec (fun cs ↦ D1 cs∧SmpGood V.N (V.word cs) s) εmax 0)).bind' fun _ ↦ ?_
  let Us:List Ev→Finset (Tup E2 (0 + ℓ')):=fun h₀ ↦ namedU V (V.word (commits h₀)) s v
  let Gd:List Ev→List E2→List (List K)→Prop:=fun h₀ qv rows ↦
    ∀ U∈Us h₀,glued0 M.L W (qLam M.L qv) (qPos M.L qv) U ≠
      gluedC0 σv (qLam M.L qv) (M.vals rs hi (qPos M.L qv) rows)
  let Q2:List E2 × List (List K)→List (ℕ × ℕ × Word)→Prop:=fun qr cs ↦
    C1 cs∧SmpGood V.N (V.word cs) s ∧ ∀ U∈namedU V (V.word cs) s v,
      glued0 M.L W (qLam M.L qr.1) (qPos M.L qr.1) U ≠
        gluedC0 σv (qLam M.L qr.1) (M.vals rs hi (qPos M.L qr.1) qr.2)
  refine (tailQryCore0 M.L M.i M.TQ (mchgDrawC M.i) hok.hTQ hok.hc hok.hch hok.ht rfl hok.hpos_eq
    (M.vals rs) hi cur W σv A 1 hok.hA
    (fun h₀ ↦ D1 (commits h₀)∧SmpGood V.N (V.word (commits h₀)) s) Us
    (fun h₀ _ ↦ card_namedU_le V _ s v)
    (fun h₀ hp ↦ by
      obtain ⟨wd0,Wc,hc0⟩:=hp.1.1.2.1
      exact ⟨wd0,Wc,hc0,fun ps rows r hr heq ↦ hok.hcom rs (commits h₀) wd0 Wc hp.1.1.1 hc0 hi ps rows r hr heq⟩)
    Gd
    (fun h₀ hp ↦ by
      rcases hnm:V.N.nm (V.word (commits h₀)) s v with _ | ⟨D,P⟩
      · refine ⟨∅,by simp,fun qv rows _ _ hng ↦ False.elim (hng fun U hU ↦ ?_)⟩
        obtain ⟨D,P,he,-⟩:=mem_namedU.mp hU
        rw [hnm] at he; cases he
      · set U₀:=V.N.rd D P
        have hU₀:U₀∈Us h₀:=mem_namedU.mpr ⟨D,P,hnm,rfl⟩
        have hdeg:DegLE M.L.d' U₀:=fun r ↦
          ((V.N.rd_deg D P (V.N.nm_bd _ _ _ D P hnm).2) r).trans hok.hd'
        have hone : ∀ U∈Us h₀,U=U₀:=fun U hU ↦ by
          obtain ⟨D',P',he,rfl⟩:=mem_namedU.mp hU
          rw [hnm] at he; cases he; rfl
        by_cases hW₀:W (M.L.φ U₀)=σv
        · refine ⟨agree M.L.dom (M.L.cand hi U₀) (cur (commits h₀)),?_,fun qv rows _ _ hng ↦ ?_⟩
          · by_contra hlt
            exact hp.1.2 _ (M.L.cand_deg U₀ hi hdeg) (by simp only [TailIface.cand] at hlt; omega) trivial
              (by rw [map_add,hW₀,hWdef,hWH,add_zero])
          · simp only [Gd,not_forall,not_not,exists_prop] at hng
            obtain ⟨U,hU,hgl⟩:=hng
            obtain rfl:=hone U hU
            exact ⟨U₀,hU,hgl,fun hco0 r hvr ↦
              pos_mem_agree_of_coef0 M.L _ W σv hi U₀ _ _ hco0 r hvr⟩
        · refine ⟨∅,by simp,fun qv rows _ _ hng ↦ ?_⟩
          simp only [Gd,not_forall,not_not,exists_prop] at hng
          obtain ⟨U,hU,hgl⟩:=hng
          obtain rfl:=hone U hU
          refine ⟨U₀,hU,hgl,fun hco0 ↦ absurd ?_ hW₀⟩
          simpa [PT.coefQ0,sub_eq_zero] using congrFun hco0 0)
    (fun qr h₀ ↦ Q2 qr (commits h₀))
    (fun h₀ qv rows l hp hgd hcm ↦ by
      have hc_eq':commits (h₀ ++ l)=commits h₀:=by rw [VerifierProgram.commits_app,hcm,List.append_nil]
      show Q2 _ (commits (h₀ ++ l))
      rw [hc_eq']
      exact ⟨hp.1.1,hp.2,hgd⟩)
    εmax (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hok.heQT) hok.hX hok.hM1 hok.hM2).bind'
    fun qr ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv:=Q2 qr) h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun cSum ↦ ?_
  let TP:TailOutPQ E2 ks M.L.t (2 ^ h)→List Ev→Prop:=fun o h₀ ↦
    ((commits h₀).length=V.i + 1 ∧ ∃ wd0 Wc,(commits h₀)[V.i]? = some (M.ht,wd0,Wc)) ∧
      SmpGood V.N (V.word (commits h₀)) o.s ∧
      PinViol V.N (V.word (commits h₀)) o.s o.v (WI.den (M.wGlue (wFolds WI ℓ rs w) o))
        (gluedCSum0 (foldsC ℓ rs σ) o.cSum)
  refine (ASpecFam.require
    (c:=cSum = ∑ k:Fin M.L.t,(qLam M.L qr.1) ^ ((k:ℕ) + 1) * M.vals rs hi (qPos M.L qr.1) qr.2 k)
    (Post:=fun _ h₀ ↦ TP ⟨hi,s,v,qPos M.L qr.1,qLam M.L qr.1,cSum⟩ h₀)
    fun h₀ hp hEq ↦ ?_).bind' fun _ ↦ ASpecFam.ret (Post:=TP) _
  obtain ⟨⟨hl,-,hnx⟩,hsg,hgd⟩:=hp
  refine ⟨⟨by rw [hl,hok.hi'],by rw [hok.hi']; exact hnx⟩,hsg,fun D P hnm ↦ ?_⟩
  rw [hok.den_wGlue w hw rs]
  have:=hgd (V.N.rd D P) (mem_namedU.mpr ⟨D,P,hnm,rfl⟩)
  simpa only [gluedCSum0,gluedC0,hEq] using this
open Classical in
theorem tailASpecUPQ {WI:WtIface E2} (εmax:ℝ≥0∞) {h ℓ n' ℓ' ks:ℕ}
    (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) (a:ℕ) :
    TailASpecUPQ εmax M V a:=by
  intro hok hsmp w rs σ Nl
  refine ⟨?_⟩
  have h0:(0:ℝ≥0∞)≤εmax:=bot_le
  set W:=WI.den (wFolds WI ℓ rs w) with hWdef
  set σv:=foldsC ℓ rs σ
  set A:=aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  let cur:List (ℕ × ℕ × Word)→Wd E2 (2 ^ h) 0:=fun cs ↦ foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))
  let nxt:List (ℕ × ℕ × Word)→Wd E2 n' (0 + ℓ'):=fun cs ↦ V.word (cs.take (V.i + 1))
  let D0:List (ℕ × ℕ × Word)→Prop:=fun cs ↦ cs.length=M.i + 1 ∧ ∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc)
  let D1:List (ℕ × ℕ × Word)→Prop:=fun cs ↦
    cs.length=M.i + 2∧(∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc)) ∧
      (∃ wd1 Wc1,cs[M.i + 1]? = some (M.ht,wd1,Wc1))
  have hword : ∀ cs:List (ℕ × ℕ × Word),cs.length=M.i + 2→M.word cs=M.word (cs.take (M.i + 1)) :=
    fun cs hl ↦ by
      have hd:(cs.drop (M.i + 1)).length=1:=by simp [hl]
      obtain ⟨x,hx⟩:=List.length_eq_one_iff.mp hd
      have e:cs=cs.take (M.i + 1) ++ [x]:=by rw [← hx,List.take_append_drop]
      have hl1:(cs.take (M.i + 1)).length=M.i + 1:=by rw [List.length_take,hl]; omega
      conv_lhs => rw [e]
      exact hok.hstab _ x hl1
  let TF:TailOutPQ E2 ks M.L.t (2 ^ h)→List Ev→Prop:=fun o h₀ ↦
    ((commits h₀).length=V.i + 1 ∧ ∃ wd0 Wc,(commits h₀)[V.i]? = some (M.ht,wd0,Wc)) ∧
      TailFactsPQ M.L V (cur (commits h₀)) (nxt (commits h₀)) W σv A o
  suffices S:ASpecFam (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs))
      (fun h₀ ↦ D0 (commits h₀)) TF εmax by
    exact (S.frameAll (fun h₀ ↦ Nl≤h₀.length) fun h₀ l hj ↦ by simp; omega).mono
      (fun _ hp ↦ ⟨hp.1,le_of_eq hp.2.symm⟩) (fun _ _ hp ↦ ⟨hp.1.1,hp.2,hp.1.2⟩) le_rfl
  unfold tailPQ
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 M.L.nh) (reach_noGrind_zero (noGrind_readFs_chalE2 M.L.nh))
    ((readFsSpec chalE2 (Inv:=D0) (T:=0) h0 h0 M.L.nh).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun hi ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_commit (noQuery_ret _)) (reach_noGrind_zero (noGrind_commit (noGrind_ret _)))
    (Spec.commitP (Post:=fun _ h ↦ D1 (commits h)) M.ht M.wd (fun h₀ word hP _ ↦ by
      rw [commits_append_commit]
      obtain ⟨hl,wd0,Wc,hci⟩:=hP
      exact ⟨by simp [hl],⟨wd0,Wc,by rw [List.getElem?_append_left (by omega)]; exact hci⟩,
        ⟨M.wd,word,by rw [List.getElem?_append_right (by omega),hl,Nat.sub_self]; rfl⟩⟩) h0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec D1 εmax 0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_grp6T M.Ts ks) (reach_noGrind_zero (noGrind_grp6T M.Ts ks))
    ((chalE2T.grpSpecT M.Ts ks hok.hTs D1
      (fun u cs ↦ D1 cs∧(V.N.smpOK u=true→SmpGood V.N (nxt cs) u))
      (eSmpT E2 M.Ts ks V.N.N₁) hok.heS fun cs hI ↦ by
        refine le_trans (grpTE_mono E2
          (Q:=fun u ↦ V.N.smpOK u=true ∧ ¬ SmpGood V.N (nxt cs) u) fun u hu ↦ by
            by_contra hc
            exact hu ⟨hI,fun hk ↦ by by_contra hs; exact hc ⟨hk,hs⟩⟩) ?_
        rw [grpTE_eq]
        unfold eSmpT
        gcongr
        exact hsmp (nxt cs)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heST le_rfl le_rfl)).bind' fun sv ↦ ?_
  set s:=(gv sv:Fin (ks + 1)→E2)
  refine (ASpecFam.require (c:=V.N.smpOK s=true)
    (Post:=fun _ h₀ ↦ D1 (commits h₀)∧SmpGood V.N (nxt (commits h₀)) s)
    fun _ hp hc ↦ ⟨hp.1,hp.2 hc⟩).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 V.N.na) (reach_noGrind_zero (noGrind_readFs_chalE2 V.N.na))
    ((readFsSpec chalE2 (Inv:=fun cs ↦ D1 cs∧SmpGood V.N (nxt cs) s) (T:=0) h0 h0 V.N.na).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun v ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec (fun cs ↦ D1 cs∧SmpGood V.N (nxt cs) s) εmax 0)).bind' fun _ ↦ ?_
  let Us:List Ev→Finset (Tup E2 (0 + ℓ')):=fun h₀ ↦ namedU V (nxt (commits h₀)) s v
  let Gd:List Ev→List E2→List (List K)→Prop:=fun h₀ qv rows ↦
    ∀ U∈Us h₀,TailBackPQ M.L (cur (commits h₀)) W σv A hi U (qPos M.L qv) (qLam M.L qv)
      (∑ k:Fin M.L.t,(qLam M.L qv) ^ ((k:ℕ) + 1) * M.vals rs hi (qPos M.L qv) rows k)
  let Q2:List E2 × List (List K)→List (ℕ × ℕ × Word)→Prop:=fun qr cs ↦
    D1 cs∧SmpGood V.N (nxt cs) s ∧ ∀ U∈namedU V (nxt cs) s v,
      TailBackPQ M.L (cur cs) W σv A hi U (qPos M.L qr.1) (qLam M.L qr.1)
        (∑ k:Fin M.L.t,(qLam M.L qr.1) ^ ((k:ℕ) + 1) * M.vals rs hi (qPos M.L qr.1) qr.2 k)
  refine (tailQryCore0 M.L M.i M.TQ (mchgDrawC M.i) hok.hTQ hok.hc hok.hch hok.ht rfl hok.hpos_eq
    (M.vals rs) hi cur W σv A 1 hok.hA
    (fun h₀ ↦ D1 (commits h₀)∧SmpGood V.N (nxt (commits h₀)) s) Us
    (fun h₀ _ ↦ card_namedU_le V _ s v)
    (fun h₀ hp ↦ by
      obtain ⟨wd0,Wc,hc0⟩:=hp.1.2.1
      refine ⟨wd0,Wc,hc0,fun ps rows r hr heq ↦ ?_⟩
      rw [hok.hcom rs (commits h₀) wd0 Wc hp.1.1 hc0 hi ps rows r hr heq,hword _ hp.1.1])
    Gd
    (fun h₀ hp ↦ by
      rcases hnm:V.N.nm (nxt (commits h₀)) s v with _ | ⟨D,P⟩
      · refine ⟨∅,by simp,fun qv rows _ _ hng ↦ False.elim (hng fun U hU ↦ ?_)⟩
        obtain ⟨D,P,he,-⟩:=mem_namedU.mp hU
        rw [hnm] at he; cases he
      · set U₀:=V.N.rd D P
        have hone : ∀ U∈Us h₀,U=U₀:=fun U hU ↦ by
          obtain ⟨D',P',he,rfl⟩:=mem_namedU.mp hU
          rw [hnm] at he; cases he; rfl
        by_cases hc:W (M.L.φ U₀)=σv∧(agree M.L.dom (M.L.cand hi U₀) (cur (commits h₀))).card < A
        · refine ⟨agree M.L.dom (M.L.cand hi U₀) (cur (commits h₀)),by omega,fun qv rows _ _ hng ↦ ?_⟩
          simp only [Gd,not_forall,exists_prop] at hng
          obtain ⟨U,hU,hng⟩:=hng
          have hUe:=hone U hU
          subst hUe
          simp only [TailBackPQ,not_imp] at hng
          exact ⟨_,hU,hng.1,fun hco0 r hvr ↦ pos_mem_agree_of_coef0 M.L _ W σv hi _ _ _ hco0 r hvr⟩
        · refine ⟨∅,by simp,fun qv rows _ _ hng ↦ ?_⟩
          simp only [Gd,not_forall,exists_prop] at hng
          obtain ⟨U,hU,hng⟩:=hng
          have hUe:=hone U hU
          subst hUe
          simp only [TailBackPQ,not_imp] at hng
          refine ⟨_,hU,hng.1,fun hco0 ↦ False.elim ?_⟩
          have hW0:W (M.L.φ U₀)=σv:=by simpa [PT.coefQ0,sub_eq_zero] using congrFun hco0 0
          exact hng.2 ⟨hW0,by by_contra hlt; exact hc ⟨hW0,by omega⟩⟩)
    (fun qr h₀ ↦ Q2 qr (commits h₀))
    (fun h₀ qv rows l hp hgd hcm ↦ by
      have hc_eq':commits (h₀ ++ l)=commits h₀:=by rw [VerifierProgram.commits_app,hcm,List.append_nil]
      show Q2 _ (commits (h₀ ++ l))
      rw [hc_eq']
      exact ⟨hp.1,hp.2,hgd⟩)
    εmax (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hok.heQT) hok.hX hok.hM1 hok.hM2).bind'
    fun qr ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv:=Q2 qr) h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun cSum ↦ ?_
  refine (ASpecFam.require
    (c:=cSum = ∑ k:Fin M.L.t,(qLam M.L qr.1) ^ ((k:ℕ) + 1) * M.vals rs hi (qPos M.L qr.1) qr.2 k)
    (Post:=fun _ h₀ ↦ TF ⟨hi,s,v,qPos M.L qr.1,qLam M.L qr.1,cSum⟩ h₀)
    fun h₀ hp hEq ↦ ?_).bind' fun _ ↦ ASpecFam.ret (Post:=TF) _
  obtain ⟨⟨hl,-,hnx⟩,hsg,hgd⟩:=hp
  refine ⟨⟨by rw [hl,hok.hi'],by rw [hok.hi']; exact hnx⟩,hsg,fun D P hnm ↦ ?_⟩
  have:=hgd (V.N.rd D P) (mem_namedU.mpr ⟨D,P,hnm,rfl⟩)
  simpa only [hEq] using this
section Casts
variable {WI:WtIface E2} {εmax:ℝ≥0∞}
theorem cast_i {n n' ℓ ks:ℕ} (e:n=n') (V:FinPQ WI n ℓ ks):(e ▸ V).i=V.i:=by subst e; rfl
theorem cast_WOK {n n' ℓ ks:ℕ} (e:n=n') (V:FinPQ WI n ℓ ks):(e ▸ V).WOK=V.WOK:=by
  subst e; rfl
theorem smpCount_cast {n n' ℓ ks:ℕ} (e:n=n') (V:FinPQ WI n ℓ ks) :
    SmpCount (e ▸ V).N↔SmpCount V.N:=by subst e; rfl
theorem cast_smpGood {n n' ℓ ks:ℕ} (e:n=n') (V:FinPQ WI n ℓ ks) (cs:List (ℕ × ℕ × Word)) s :
    SmpGood (e ▸ V).N ((e ▸ V).word cs) s↔SmpGood V.N (V.word cs) s:=by subst e; rfl
theorem cast_pinViol {n n' ℓ ks:ℕ} (e:n=n') (V:FinPQ WI n ℓ ks) (cs:List (ℕ × ℕ × Word)) s v W σ :
    PinViol (e ▸ V).N ((e ▸ V).word cs) s v W σ↔PinViol V.N (V.word cs) s v W σ:=by subst e; rfl
theorem finSemPQ_cast {n n' ℓ ks:ℕ} (e:n=n') (V:FinPQ WI n ℓ ks) w σ s v cs l :
    FinSemPQ (e ▸ V) w σ s v cs l↔FinSemPQ V w σ s v cs l:=by subst e; rfl
theorem finPQP_cast {n n' ℓ ks:ℕ} (e:n=n') (V:FinPQ WI n ℓ ks) w σ s v :
    finPQP chalE2T (e ▸ V) w σ s v=finPQP chalE2T V w σ s v:=by subst e; rfl
def famOfEq {α:Type} {p q:VerifierProgram α} {Pre:List Ev→Prop} {Post:α→List Ev→Prop}
    {ε:ℝ≥0∞} (e:p=q) (S:ASpecFam p Pre Post ε):ASpecFam q Pre Post ε:=e ▸ S
end Casts
theorem composeLast2 {WI:WtIface E2} (εmax:ℝ≥0∞) {h ℓ n' ℓ' ks:ℕ}
    (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks):ComposeLast2 εmax M V:=by
  intro a hn' hT hF hok w σ hw
  have hM:MidOKPQ εmax M V a:=hok.1.2 rfl
  have hFO:=hok.2.2 hn'
  have hsmp:SmpCount V.N:=(smpCount_cast hn' V).1 hFO.hsmp
  have TS:=hT hM hsmp w hw
  refine ⟨?_⟩
  refine (ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    ((roundsSpecJT chalE2T M.L.dom (fun cs ↦ cs.length=M.i + 1 ∧ ∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc))
      M.Tf hM.hTf M.par ℓ M.t₀ hM.hpar hM.he hM.heT hM.hchain M.word (WI.den w) σ a hM.ha
      (fun _ _ ↦ True)).mono (fun _ hp ↦ ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
  have TSr:=(TS rs σ).some
  refine (TSr.mono (fun _ hp ↦ ⟨⟨hp.1.1,hp.1.2⟩,by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩)
    (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ?_
  have hw':(hn' ▸ V).WOK (M.wGlue (wFolds WI ℓ rs w) o):=by rw [cast_WOK]; exact hM.hglue w hw rs o
  have FS:=(hF hFO (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v hw').some
  refine (famOfEq (finPQP_cast hn' V _ _ _ _) FS).mono (fun h₀ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
  obtain ⟨⟨hl,hx⟩,hsg,hpv⟩:=hp
  refine ⟨by rw [cast_i]; exact hl,by rw [cast_i]; exact hx,(cast_smpGood hn' V _ _).2 hsg,
    (cast_pinViol hn' V _ _ _ _ _).2 hpv⟩
theorem composeLast2U {WI:WtIface E2} (εmax:ℝ≥0∞) {h ℓ n' ℓ' ks:ℕ}
    (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks):ComposeLast2U εmax M V:=by
  intro a hn' hT hF hok w σ N
  have hM:MidOKPQ εmax M V a:=hok.1.2 rfl
  have hFO:=hok.2.2 hn'
  have hsmp:SmpCount V.N:=(smpCount_cast hn' V).1 hFO.hsmp
  refine ⟨?_⟩
  let Qf:=fun cs:List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
  let Gd:=fun (rs:List (Rnd E2)) (cs:List (ℕ × ℕ × Word)) ↦
    GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
  refine ((ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ)
    (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    (roundsSpecUT chalE2T M.L.dom (fun cs ↦ cs.length=M.i + 1 ∧ ∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc))
      false M.Tf hM.hTf M.par ℓ M.t₀ hM.hpar hM.he hM.heT hM.hchain Qf (WI.den w) σ a hM.ha
      (fun _ _ ↦ True))).runRec N).mono
    (fun _ hp ↦ ⟨⟨⟨hp.1,hp.2.1⟩,fun hbf ↦ absurd hbf (by decide)⟩,hp.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpecFam.atLen fun N₁ ↦ ?_
  let J1:List Ev→Prop:=fun h₀ ↦ M.i + 1≤(commits h₀).length∧Gd rs (commits h₀) ∧
    RunAt (roundsPT chalE2T M.Tf ℓ) N N₁ rs h₀
  have hJ1 : ∀ h₀ l,J1 h₀→J1 (h₀ ++ l):=fun h₀ l hj ↦ ⟨le_commits_append hj.1 l,by
    simp only [Gd,Qf,take_commits_append hj.1 l]; exact hj.2.1,hj.2.2.append l⟩
  let cur:=fun cs:List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
  let nxt:=fun cs:List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
  let A:=aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
  have TS:=(hT hM hsmp w rs σ N₁).some
  refine (((TS.runRec N₁).frameAll J1 hJ1).mono
    (fun _ hp ↦ ⟨⟨⟨hp.1.1.1,hp.2⟩,hp.2⟩,le_of_eq hp.1.1.1.1.symm,hp.1.1.2.2,by
      rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ASpecFam.atLen fun N₂ ↦ ?_
  let J2:List Ev→Prop:=fun hh ↦ J1 hh∧V.i + 1≤(commits hh).length ∧
    TailFactsPQ M.L V (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A o ∧
    RunAt (tailPQ M.L chalE2T ks V.N.na M.ht M.wd M.i M.Ts M.TQ V.N.smpOK (M.vals rs)) N₁ N₂ o hh
  have hJ2 : ∀ hh l,J2 hh→J2 (hh ++ l):=fun hh l hj ↦ ⟨hJ1 hh l hj.1,le_commits_append hj.2.1 l,by
    simp only [cur,nxt,Qf,take_commits_append hj.2.1 l,
      take_commits_append hj.1.1 l]; exact hj.2.2.1,hj.2.2.2.append l⟩
  have FS:=(hF hFO (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum0 (foldsC ℓ rs σ) o.cSum) o.s o.v N₂).some
  refine (((famOfEq (finPQP_cast hn' V _ _ _ _) FS).frameAll J2 hJ2).mono (fun hh hp ↦ ?_)
    (fun b hh hp hbt ↦ ?_) le_rfl)
  · obtain ⟨⟨⟨⟨⟨hl,hx⟩,-,htf⟩,hr⟩,hj1⟩,hN⟩:=hp
    have hnx:nxt (commits hh)=V.word (commits hh):=by
      simp only [nxt,List.take_of_length_le (le_of_eq hl)]
    refine ⟨⟨by rw [cast_i]; exact hl,by rw [cast_i]; exact hx,hN,
      (cast_smpGood hn' V _ _).2 (by rw [← hnx]; exact htf.1)⟩,
      hj1,by rw [hl],htf,by rw [← hN]; exact hr⟩
  · obtain ⟨hq,⟨hl1,hg1,hr1⟩,-,htf,hr2⟩:=hp
    obtain ⟨e1,a1⟩:=split_runs hr1
    obtain ⟨e2,a2⟩:=split_runs hr2
    exact ⟨rs,_,_,e1,a1,hg1,o,_,_,e2,a2,htf,(finSemPQ_cast hn' V _ _ _ _ _ _).1 (hq hbt)⟩
theorem ladASpecPQ_mid {WI:WtIface E2} (εmax:ℝ≥0∞) {n ℓ n' ℓ':ℕ} (M:MidLvS E2 WI n ℓ n' ℓ')
    (rest:LadPQ E2 WI n' ℓ') (h a:ℕ) (hR:LadASpecPQ εmax rest M.ht M.A') :
    LadASpecPQ εmax (.mid M rest) h a:=by
  intro hok w σ hw
  have hn:n=2 ^ h:=hok.1.1
  subst hn
  have hM:=hok.1.2 rfl
  have hrest:=hok.2
  have hb:=hM.base
  refine ⟨?_⟩
  refine (ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    ((roundsSpecJT chalE2T M.L.dom (fun cs ↦ cs.length=M.i + 1 ∧ ∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc))
      M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain M.word (WI.den w) σ a hb.ha
      (fun _ _ ↦ True)).mono (fun _ hp ↦ ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
  refine ((tailASpecJ2 M.L M.ht M.wd M.i M.TO M.TQ (mchgDrawC M.i) hb.hTO hb.hTQ
    hM.hc hM.hch hM.ht rfl hM.hpos_eq (M.vals rs) (fun _ ↦ True)
    (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI.den (wFolds WI ℓ rs w))
    (hb.hWH w hw rs) (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' hM.hA
    (fun _ _ ↦ True)
    (fun cs c hl _ ↦ ⟨by rw [hb.hstab cs c hl],rfl,trivial⟩)
    (fun cs wd0 Wc hl _ hc0 hi ps rows r hr heq ↦ hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq)
    hb.hgap hb.heO hb.heOT (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hb.heQT) hM.hX hM.hM1 hM.hM2).mono
    (fun _ hp ↦ ⟨⟨hp.1.1,trivial,by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩,
      hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ?_
  refine ((hR hrest (M.wGlue (wFolds WI ℓ rs w) o)
    (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) (hb.hglue w hw rs o)).some).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
  obtain ⟨⟨hl,-,hnxt⟩,hT⟩:=hp
  refine ⟨by rw [hl,hb.hi'],by rw [hb.hi']; exact hnxt,?_⟩
  rw [hb.den_wGlue w hw rs o,hb.hdom',hb.hd']
  exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial
theorem ladASpecUPQ_mid {WI:WtIface E2} (εmax:ℝ≥0∞) {n ℓ n' ℓ':ℕ} (M:MidLvS E2 WI n ℓ n' ℓ')
    (rest:LadPQ E2 WI n' ℓ') (h a:ℕ) (hR:LadASpecUPQ εmax rest M.ht M.A') :
    LadASpecUPQ εmax (.mid M rest) h a:=by
  intro hok w σ N
  refine ⟨?_⟩
  have hn:n=2 ^ h:=hok.1.1
  subst hn
  have hM:=hok.1.2 rfl
  have hrest:=hok.2
  have hb:=hM.base
  let Qf:=fun cs:List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
  let Gd:=fun (rs:List (Rnd E2)) (cs:List (ℕ × ℕ × Word)) ↦
    GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
  refine ((ASpecFam.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ)
    (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
    (roundsSpecUT chalE2T M.L.dom (fun cs ↦ cs.length=M.i + 1 ∧ ∃ wd0 Wc,cs[M.i]? = some (h,wd0,Wc))
      false M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain Qf (WI.den w) σ a hb.ha
      (fun _ _ ↦ True))).runRec N).mono
    (fun _ hp ↦ ⟨⟨⟨hp.1,hp.2.1⟩,fun hbf ↦ absurd hbf (by decide)⟩,hp.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpecFam.atLen fun N₁ ↦ ?_
  let J1:List Ev→Prop:=fun h₀ ↦ M.i + 1≤(commits h₀).length∧Gd rs (commits h₀) ∧
    RunAt (roundsPT chalE2T M.Tf ℓ) N N₁ rs h₀
  have hJ1 : ∀ h₀ l,J1 h₀→J1 (h₀ ++ l):=fun h₀ l hj ↦ ⟨le_commits_append hj.1 l,by
    simp only [Gd,Qf,take_commits_append hj.1 l]; exact hj.2.1,hj.2.2.append l⟩
  let cur:=fun cs:List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
  let nxt:=fun cs:List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
  let A:=aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
  have hword : ∀ cs:List (ℕ × ℕ × Word),cs.length=M.i + 2→M.word cs=Qf cs:=fun cs hl ↦ by
    have hd:(cs.drop (M.i + 1)).length=1:=by simp [hl]
    obtain ⟨x,hx⟩:=List.length_eq_one_iff.mp hd
    have e:cs=cs.take (M.i + 1) ++ [x]:=by rw [← hx,List.take_append_drop]
    have hl1:(cs.take (M.i + 1)).length=M.i + 1:=by rw [List.length_take,hl]; omega
    rw [e,hb.hstab _ x hl1]
    simp only [Qf,List.take_append_of_le_length (le_of_eq hl1.symm),List.take_take,min_self]
  refine ((((tailASpecU2 M.L M.ht M.wd M.i M.TO M.TQ (mchgDrawC M.i) hb.hTO hb.hTQ
    hM.hc hM.hch hM.ht rfl hM.hpos_eq (M.vals rs) cur nxt
    (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' hM.hA
    (fun cs wd0 Wc hl hc0 hi ps rows r hr heq ↦ by
      rw [hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq,hword _ hl])
    hb.hgap hb.heO hb.heOT (by rw [eQry2Tθ_zero (pow_ne_zero _ two_ne_zero)]; exact hb.heQT) hM.hX hM.hM1 hM.hM2).runRec N₁).frameAll J1 hJ1).mono
    (fun _ hp ↦ ⟨⟨hp.1.1.1,hp.2⟩,le_of_eq hp.1.1.1.1.symm,hp.1.1.2.2,by
      rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ASpecFam.atLen fun N₂ ↦ ?_
  let J2:List Ev→Prop:=fun hh ↦ J1 hh∧M.i + 2≤(commits hh).length ∧
    TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
    RunAt (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs)) N₁ N₂ o hh
  have hJ2 : ∀ hh l,J2 hh→J2 (hh ++ l):=fun hh l hj ↦ ⟨hJ1 hh l hj.1,le_commits_append hj.2.1 l,by
    simp only [cur,nxt,Qf,take_commits_append hj.2.1 l,
      take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1,hj.2.2.2.append l⟩
  refine (((hR hrest (M.wGlue (wFolds WI ℓ rs w) o)
    (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).some).frameAll J2 hJ2).mono
    (fun _ hp ↦ ⟨⟨by rw [hp.1.1.1.1.1,hb.hi'],by rw [hb.hi']; exact hp.1.1.1.1.2,hp.2⟩,hp.1.2,
      le_of_eq hp.1.1.1.1.1.symm,hp.1.1.1.2,by rw [← hp.2]; exact hp.1.1.2⟩)
    (fun b hh hp hbt ↦ ?_) le_rfl
  obtain ⟨hq,⟨hl1,hg1,hr1⟩,-,htf,hr2⟩:=hp
  obtain ⟨e1,a1⟩:=split_runs hr1
  obtain ⟨e2,a2⟩:=split_runs hr2
  exact ⟨rs,_,_,e1,a1,hg1,o,_,_,e2,a2,htf,hq hbt⟩
end
section Comp
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram
  Finset Lvm.E2V Lvm6 Lvm6.Params17BS
open scoped ENNReal
theorem ladASpecPQ_last2 {WI:WtIface E2} (εmax:ℝ≥0∞) {h ℓ n' ℓ' ks:ℕ}
    (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) (a:ℕ) (hn':n'=2 ^ M.ht)
    (hF:FinASpecPQ εmax (hn' ▸ V)):LadASpecPQ εmax (.last2 M V:LadPQ E2 WI (2 ^ h) ℓ) h a :=
  composeLast2 εmax M V a hn' (tailASpecPQ εmax M V a) hF
theorem ladASpecUPQ_last2 {WI:WtIface E2} (εmax:ℝ≥0∞) {h ℓ n' ℓ' ks:ℕ}
    (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' ks) (V:FinPQ WI n' ℓ' ks) (a:ℕ) (hn':n'=2 ^ M.ht)
    (hF:FinASpecUPQ εmax (hn' ▸ V)):LadASpecUPQ εmax (.last2 M V:LadPQ E2 WI (2 ^ h) ℓ) h a :=
  composeLast2U εmax M V a hn' (tailASpecUPQ εmax M V a) hF
theorem ladASpecPQ_mid_last2 {WI:WtIface E2} (εmax:ℝ≥0∞) {n ℓ h₁ ℓ' n'' ℓ'' ks:ℕ}
    (M0:MidLvS E2 WI n ℓ (2 ^ h₁) ℓ') (M1:MidLvPQ WI (2 ^ h₁) ℓ' n'' ℓ'' ks) (V2:FinPQ WI n'' ℓ'' ks)
    (hh:M0.ht=h₁) (hn'':n''=2 ^ M1.ht) (hF:FinASpecPQ εmax (hn'' ▸ V2)) (h a:ℕ) :
    LadASpecPQ εmax (.mid M0 (.last2 M1 V2)) h a :=
  ladASpecPQ_mid εmax M0 _ h a (by rw [hh]; exact ladASpecPQ_last2 εmax M1 V2 M0.A' hn'' hF)
theorem ladASpecUPQ_mid_last2 {WI:WtIface E2} (εmax:ℝ≥0∞) {n ℓ h₁ ℓ' n'' ℓ'' ks:ℕ}
    (M0:MidLvS E2 WI n ℓ (2 ^ h₁) ℓ') (M1:MidLvPQ WI (2 ^ h₁) ℓ' n'' ℓ'' ks) (V2:FinPQ WI n'' ℓ'' ks)
    (hh:M0.ht=h₁) (hn'':n''=2 ^ M1.ht) (hF:FinASpecUPQ εmax (hn'' ▸ V2)) (h a:ℕ) :
    LadASpecUPQ εmax (.mid M0 (.last2 M1 V2)) h a :=
  ladASpecUPQ_mid εmax M0 _ h a (by rw [hh]; exact ladASpecUPQ_last2 εmax M1 V2 M0.A' hn'' hF)
end Comp
section Seams
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Subfield32.Deployed
open Lvm6.Params17BS
open Lvm6.PQFields
open scoped ENNReal
theorem composeDoom (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)):ComposeDoom lad:=by
  intro hS hok hst cl hma
  obtain ⟨hi,hdom,hd,hword,hWOK⟩:=hst
  have hw:lad.WOK (w₀B cl):=by rw [hWOK]; exact ⟨rfl,hma⟩
  obtain ⟨S⟩:=hS hok (w₀B cl) cl.2 hw
  have hB:Lvm6.Subfield32.Deployed.ladB.i + 1=1:=rfl
  have hi1:lad.i + 1=1:=by rw [hi]; exact hB
  have hi0:lad.i=0:=by omega
  refine ⟨S.mono (fun h hp ↦ ⟨by rw [hi1]; exact hp.1,by rw [hi0]; exact hp.2.1,?_⟩) (fun _ _ hp ↦ hp) le_rfl⟩
  rw [hdom,hword,hd]
  intro U hU hag _ hWU
  exact hp.2.2 (decDB U) ⟨U,⟨hU,hag⟩,rfl⟩ (hholdDB cl (commits h) U hU hag hWU)
theorem composeGood (lad:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6)):ComposeGood lad:=by
  intro hS hok hst cl
  have hB:Lvm6.Subfield32.Deployed.ladB.i + 1=1:=rfl
  have hi1:lad.i + 1=1:=by rw [hst.1]; exact hB
  have hi0:lad.i=0:=by omega
  refine ⟨ASpecFam.atLen fun N ↦ ?_⟩
  have hR : ∀ θ h₀ σs₀ l σs b,
      ((commits h₀).length=lad.i + 1∧(∃ wd0 Wc,(commits h₀)[lad.i]? = some (23,wd0,Wc)) ∧
        h₀.length=N) →
      AReachθ θ (whirPQ lad cl) h₀ σs₀ l σs→(whirPQ lad cl).after l=some (.ret b) →
      (whirPQ lad cl).after ((h₀ ++ l).drop N)=some (.ret b)∧(commits ((h₀ ++ l).take N)).length=1 :=
    fun _ h₀ _ l _ b hp _ ha ↦ by
      refine ⟨by rw [← hp.2.2]; simpa using ha,?_⟩
      rw [← hp.2.2]; simpa [hi1] using hp.1
  exact (((hS hok (w₀B cl) cl.2 N).some).traceAnd
    (fun b h ↦ (whirPQ lad cl).after (h.drop N)=some (.ret b)∧(commits (h.take N)).length=1)
    (fun θ h₀ σs₀ l σs b hp hr ha ↦ hR θ h₀ σs₀ l σs b hp hr ha)).mono
    (fun _ hp ↦ ⟨by rw [hi1]; exact hp.1.1,by simpa [hi0] using hp.1.2,hp.2⟩)
    (fun b h hp hb ↦ ⟨N,hp.2.2,hb ▸ hp.2.1,hp.1 hb⟩) le_rfl
end Seams
end Lvm6.Whir.PQ
end
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open scoped ENNReal
section MidV
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
section Steps
variable {WI:WtIface E2} {εmax:ℝ≥0∞}
theorem mid_step_v (I:Array RecursionFast.Word) (i:ℕ) (L:LevelX) (s:St) {h ℓ n' ℓ' nO lo:ℕ}
    (M:MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (ri:ℕ) (rdom:Fin n' ↪ E2) (rdg:ℕ)
    (rword:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)→Wd E2 n' (0 + ℓ')) (rWOK:WI.Wt (0 + ℓ')→Prop) {a:ℕ}
    (hok:MidOKS εmax M a ri rdom rdg rWOK)
    (hdom : ∀ j,M.L.dom j=algebraMap BF64 E2 (Lvm6.Subfield32.point j))
    (hd1:1≤M.L.d) (w:WI.Wt (0 + ℓ)) (σ:E2) (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (hw:M.WOK w) (rs:List (Rnd E2)) (o:TailOut2 E2 M.L.ko M.L.t (2 ^ h))
    (hG:GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf:TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rword (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U:Tup E2 (0 + ℓ')) (hU:DegLE rdg U)
    (hUa:M.A'≤(agree rdom U (rword (cs.take (ri + 1)))).card)
    (hUw:WI.den (M.wGlue (wFolds WI ℓ rs w) o) U=gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
    (hM : ∃ tb tS nc Tc,Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀:Tup E2 (0 + ℓ),DegLE M.L.d U₀∧a≤(agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀=σ ∧
      Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L M.L.d nO U₀ ∧
      Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o=s.o ∧
      ∀ x,regs≤x→x < lo→ rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x=rd s.M x:=by
  obtain ⟨-,htb⟩:=htf
  rw [hok.den_wGlue w hw rs o] at hUw
  have hi:ri + 1=M.i + 2:=by rw [hok.hi']
  rw [hi,hok.hdom'] at hUa
  rw [hok.hd'] at hU
  obtain ⟨hq0,hA⟩:=htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU,hUa⟩) hUw
  have hWc:WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U)=foldsC ℓ rs σ:=by
    rw [TailIface.cand,map_add,hok.hWH w hw rs o.hi,add_zero]
    exact hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb,tS,nc,Tc,hR,H⟩:=hM
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg U o.hi hU) hA hWc
end Steps
end MidV
section ChainProof
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X
open Lvm6.Params17BS
theorem chainComposePQ {n' ℓ' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n' ℓ' ks)
    (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (x2:XIR) (lay:X2Lay) (d2:ℕ) :
    ChainComposePQ M1 V2 x2 lay d2:=by
  intro hok hdom1 hd1 hmid hx2 I Lv n₀ b s₀ cl hma cs l hs hM
  obtain ⟨⟨-,k0⟩,⟨-,k1⟩,-⟩:=hok
  have k0:=k0 rfl
  have k1:=k1 rfl
  have hw0:Lvm6.Subfield32.XB.midB0.WOK (Lvm6.Subfield32.Deployed.w₀B cl) :=
    ⟨rfl,Lvm6.Subfield32.Deployed.MA_w₀B cl hma⟩
  obtain ⟨rs0,a0,b0,e0,hr0,hG0,o0,c0,l1,f0,ho0,htf0,hs1⟩:=hs
  obtain ⟨rs1,a1,b1,e1,hr1,hG1,o1,c1,l2,f1,ho1,htf1,hfs⟩:=hs1
  obtain ⟨bo,m1,m2,em,hinn,-,hsnd,γv,rv,m3,m4,m5,em2,hγ,hrv,hGG,hΘ⟩:=hfs
  obtain ⟨hb,hM⟩:=hM
  obtain ⟨hsys,hg1,hg0⟩:=hM rs0 o0 l1 rs1 o1 l2 ⟨a0,c0,by rw [e0,f0],hr0,ho0⟩
    ⟨a1,c1,by rw [e1,f1],hr1,ho1⟩
  obtain ⟨S,hS,hSc,hIn⟩:=hsys _ _ bo γv rv ⟨m1,m3,m4,m5,by rw [em,em2],hinn,hγ,hrv⟩ hΘ
  obtain ⟨D,P,hnm,-,hClF,hnz,hmul⟩:=hGG rv S hS hSc
  have hw1:=k0.base.hglue _ hw0 rs0 o0
  have hw2:=k1.hglue _ hw1 rs1 o1
  have hden:=hsnd hw2 D P hnm hClF
  obtain ⟨hR2,hI2,hO2,hF2⟩:=hx2 I s₀ _ S _ hIn hIn.1 hSc hnz D P (V2.N.nm_bd _ _ _ D P hnm).1 (V2.N.nm_bd _ _ _ D P hnm).2 hmul
  have g1:Agree s₀ (lvRunPQ I x2 Lv s₀ 1) b:=fun x hx hxb ↦ hF2 x hx (lt_of_lt_of_le hxb hb)
  obtain ⟨U1,hU1,hA1,hW1,hR1,hI1,hO1,hF1⟩:=hmid I (Lv 1) (lvRunPQ I x2 Lv s₀ 1) b k1 hdom1 hd1 _ _ cs
    hw1 rs1 o1 hG1 htf1 D P hnm hden (hg1 _ hR2 g1 hI2)
  have g2:Agree s₀ (lvRunPQ I x2 Lv s₀ 2) b:=g1.step hF1
  obtain ⟨U0,hU0,hA0,hW0,hR0,hI0,hO0,-⟩:=mid_step_v I 0 (Lv 0) (lvRunPQ I x2 Lv s₀ 2)
    Lvm6.Subfield32.XB.midB0 _ _ _ _ _ k0.base (fun _ ↦ rfl) (by show 1≤2 ^ (15 + 1) - 1 + 6; norm_num)
    (Lvm6.Subfield32.Deployed.w₀B cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1 hW1 (hg0 U1 hR1 g2 hI1)
  rw [Lvm6.Subfield32.XB.midB0_word_take cs] at hA0
  refine ⟨U0,hU0,?_,hW0,?_,?_,?_⟩
  · have e:(Lvm6.Subfield32.XB.midB0.L.dom)=Lvm6.Subfield32.Deployed.domE 23 (by norm_num):=rfl
    rw [← e]
    exact hA0
  · exact hR0
  · exact hI0
  · exact hO0.trans (hO1.trans hO2)
end ChainProof
end Lvm6.Whir.PQ
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.Int
open Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters LeanVM.Protocol.Compile
open scoped ENNReal
noncomputable abbrev ladPQD {n'' ℓ'' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks):LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) (0 + 6) :=
  LadPQ.mid Lvm6.Subfield32.XB.midB0 (LadPQ.last2 M1 V2)
variable {n'' ℓ'' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
  (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
theorem sameTop_D:SameTop (ladPQD M1 V2):=by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [LadPQ.i,LadPQ.dom,LadPQ.d,LadPQ.word,LadPQ.WOK,Lvm6.Whir.LadS.i,Lvm6.Whir.LadS.dom,
      Lvm6.Whir.LadS.d,Lvm6.Whir.LadS.word,Lvm6.Whir.LadS.WOK,Lvm6.Subfield32.Deployed.ladB,
      Lvm6.Subfield32.XB.midB0]
theorem midB0_ht_A':Lvm6.Subfield32.XB.midB0.ht=22∧Lvm6.Subfield32.XB.midB0.A'=133114 - 4 :=
  ⟨rfl,rfl⟩
theorem ladOK_D (hi:M1.i=1) (hdom:M1.L.dom=Lvm6.Subfield32.Deployed.domE 22 (by norm_num))
    (hd:M1.L.d=2 ^ 12 - 1 + 4) (hW:M1.WOK=Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2:LadOKPQ Lvm6.Params17BS.εIB_enn (LadPQ.last2 M1 V2:LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) (0 + 4))
      22 (133114 - 4)) :
    LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 23 (745553 - 6):=by
  refine ⟨⟨rfl,fun _ ↦ ?_⟩,?_⟩
  swap
  · rw [midB0_ht_A'.1,midB0_ht_A'.2]; exact h2
  simp only [LadPQ.i,LadPQ.dom,LadPQ.d,LadPQ.WOK,hi,hdom,hd,hW]
  exact Lvm6.Subfield32.Deployed.midB0L_ok_mchg
theorem seamDoom_D (hn:n''=2 ^ M1.ht)
    (hok:LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 23 (745553 - 6)) :
    SeamDoom (whirPQ (ladPQD M1 V2)) :=
  composeDoom (ladPQD M1 V2)
    (ladASpecPQ_mid_last2 Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.XB.midB0 M1 V2 rfl hn
      (finASpecPQ Lvm6.Params17BS.εIB_enn (hn ▸ V2)) 23 (745553 - 6))
    hok (sameTop_D M1 V2)
theorem seamGood_D (hn:n''=2 ^ M1.ht)
    (hok:LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 23 (745553 - 6)) :
    SeamGood (whirPQ (ladPQD M1 V2)) (GWPQ (ladPQD M1 V2)) :=
  composeGood (ladPQD M1 V2)
    (ladASpecUPQ_mid_last2 Lvm6.Params17BS.εIB_enn Lvm6.Subfield32.XB.midB0 M1 V2 rfl hn
      (finASpecUPQ Lvm6.Params17BS.εIB_enn (hn ▸ V2)) 23 (745553 - 6))
    hok (sameTop_D M1 V2)
theorem chain_D (x2:Lvm.X.XIR) (lay:X2Lay) (d2:ℕ)
    (hok:LadOKPQ Lvm6.Params17BS.εIB_enn (ladPQD M1 V2) 23 (745553 - 6))
    (hdom1 : ∀ j,M1.L.dom j=algebraMap BF64 E2 (Lvm6.Subfield32.point j)) (hd1:1≤M1.L.d)
    (hx2 : ∀ I,X2StepF I x2 lay.L2 d2 (2 * 2 ^ ℓ'') lay.lo V2 (In2PQ V2 lay)) :
    ChainPQF (ladPQD M1 V2) x2 (MachPQ M1 V2 x2 lay d2) :=
  chainComposePQ M1 V2 x2 lay d2 hok hdom1 hd1
    (fun I L s lo ↦ midStepPQ I 1 L s (2 * 2 ^ 4) lo M1 V2 Lvm6.Subfield32.XB.midB0.A') hx2
end Lvm6.Whir.PQ.Int
end
section
/-!
# H-PQ2 integration (CN-INT): the six-checkpoint spine over a level-2 opening `Pw`
`KBB.Four.rest`/`prog`/`adaptive` (`SixCheckpointAdaptive`) with the leader's opening `whirPB` replaced by any
`Pw`, its two seams (`SeamDoom Pw`, `SeamGood Pw G`) taken in place of the leader's `openASpecDB` / `openGoodA_B`,
and the post's good-history predicate `GWB` replaced by `G` (`RGBG G`; `RGBG GWB = RGB`). The proofs are the
leader's, verbatim up to these substitutions. `adaptivePQ` instantiates it at the deployed PQ ladder.
-/
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed Lvm6.Whir
open scoped ENNReal
noncomputable def restW (Pw:StackClaim6→VerifierProgram Bool) (Ti:TInst6) (x:Hdr) (y:E2)
    (c0 c1:StackClaim6):VerifierProgram Bool :=
  openingPhase Ti x y >>= fun o ↦
    ringPhaseB P17B o.1 (c0 :: c1 :: o.2) >>= fun cl ↦ Pw cl
noncomputable def progW (Pw:StackClaim6→VerifierProgram Bool) (Ti:TInst6) (bytes:List UInt8) :
    VerifierProgram Bool :=
  e2Read >>= fun y ↦ commitB >>= fun c ↦ restW Pw Ti (hdrView P17B bytes) y c.1 c.2
def RGBG (G:StackClaim6→List Ev→Prop) (h:List Ev):Prop :=
  ∃ cl:StackClaim6,cl.Multiaffine 22 ∧
    (∀ q∈Lvm6.Subfield32.Deployed.IDBc.ball h,cl.Holds 22 q→q∈Lvm6.Subfield32.Deployed.IDBc.cands h) ∧
    G cl h
theorem progW_whirPB:progW whirPB=prog:=rfl
theorem RGBG_GWB:RGBG GWB=RGB:=rfl
private def firstTreeW (h:List Ev):Prop :=
  ∃ wd0 Wc,(commits h)[0]? = some (23,wd0,Wc)
private theorem firstTreeW_append {h₀ l:List Ev} (hl:commits l=[]) (h:firstTreeW h₀):firstTreeW (h₀ ++ l):=by
  obtain ⟨wd0,Wc,hc⟩:=h
  refine ⟨wd0,Wc,?_⟩
  rw [VerifierProgram.commits_app,hl,List.append_nil]; exact hc
private noncomputable def liftFollowsW {α:Type} {p:VerifierProgram α} {os:List Op}
    {Pre:List Ev→Prop} {Post:α→List Ev→Prop} {εmax:ℝ≥0∞}
    (hF:Follows p os) (ho:noOpnB os=true) (S:Spec p Pre Post εmax 0 0) :
    ASpecFam p Pre Post εmax :=
  ASpecFam.ofNoQuery (noQuery_of_follows hF (noOpn_of os ho)) (reach_noGrind_zero hF.noGrind) S
private noncomputable def commitPinnedW :
    Spec ProgB.commitB (fun h ↦ commits h=[])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1 ∧
        firstTreeW h∧Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ firstTreeW h) fun h₀ l c hp _ ha ↦ by
    obtain ⟨W,b,x,ds,y,y',rfl,-,-⟩:=Lvm6.Subfield32.Deployed.commitB_run ha
    refine ⟨64,W,?_⟩
    simp [VerifierProgram.commits_app,hp,commits]).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1,hp.1.2.1,hp.2,hp.1.2.2⟩) le_rfl le_rfl le_rfl
open Classical in
noncomputable def doomAdaptiveW (Pw:StackClaim6→VerifierProgram Bool) (hDm:Lvm6.Whir.PQ.SeamDoom Pw) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (x:Hdr) (y:E2) (c0 c1:StackClaim6) (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1) (fun h ↦ JTB c0 c1 h∧firstTreeW h∧Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b=false) Params17BS.εIB_enn :=
  ((liftFollowsW (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((phaseSpec Ti hok hlay hc x y c0 c1).frame firstTreeW
      (fun _ _ hr hj ↦ firstTreeW_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).mono
    (fun _ hp ↦ ⟨⟨hp.1,hp.2.2⟩,hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦
  if hm:maLength o then
    ((liftFollowsW (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1∧firstTreeW h)
          (fun h₀ l hr hj ↦
            ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,
              by rw [VerifierProgram.commits_app,ringPhaseB_noCommit P17B _ _ h₀ l hr,List.append_nil]; exact hj.2.1,
              firstTreeW_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2.2⟩))).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.1.2.1,hp.1.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.1.2.2.2 hp.1.1.1).mono fun q hq ↦ by
            obtain ⟨hfinH,hst⟩:=hq
            exact ⟨⟨hst c0 (by simp),hst c1 (by simp)⟩,hfinH,fun c hc' ↦ hst c (by simp [hc'])⟩⟩,
          ⟨hp.1.1.2.1,hp.1.1.2.2.1,hp.1.2⟩⟩)
        (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl:cl.Multiaffine 22 then
        (hDm cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1,hp.2.2.2,hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl
open Classical in
noncomputable def foundAdaptiveW (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop)
    (hGd:Lvm6.Whir.PQ.SeamGood Pw G) (Ti:TInst6) (x:Hdr) (y:E2) (c0 c1:StackClaim6)
    (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1) (fun h ↦ foundT Ti x c0 c1 h∧firstTreeW h)
      (fun b h ↦ b=true→found Ti x h∧RGBG G h) Params17BS.εIB_enn :=
  (liftFollowsW (phaseFollows (levsB P17B) Ti x y) phaseNoOpen
    (((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).frame firstTreeW
      (fun _ _ hr hj ↦ firstTreeW_append (phaseNC Ti x y _ _ hr) hj)).retInv
      maLength (phaseMA Ti x y).ret)).bind' fun o ↦
  if hm:maLength o then
    ((liftFollowsW (ringPhaseB_follows P17B (levsB P17B) o.1 (c0 :: c1 :: o.2))
      ringNoOpen
      ((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
          (fun h ↦ foundT Ti x c0 c1 h∧firstTreeW h)
          fun h₀ l hr hj ↦ ⟨foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.1,
            firstTreeW_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1,hp.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      ((hGd cl).some.frameAll
        (fun h ↦ found Ti x h∧cl.Multiaffine 22 ∧
          ∀ q∈Lvm6.Subfield32.Deployed.IDBc.ball h,cl.Holds 22 q→q∈Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l h ↦ ⟨found_append l h.1,h.2.1,fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨⟨hp.2.1.2.1,hp.2.2⟩,hp.2.1.1,hp.1.1,fun q hq hcl ↦
          (hp.2.1.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp),(hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1,cl,hp.2.2.1,hp.2.2.2,hp.1 hb⟩) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl
noncomputable def restAdaptiveW (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop)
    (hDm:Lvm6.Whir.PQ.SeamDoom Pw) (hGd:Lvm6.Whir.PQ.SeamGood Pw G) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (x:Hdr) (y:E2) (c0 c1:StackClaim6) (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    ASpecFam (restW Pw Ti x y c0 c1)
      (fun h ↦ IDBc.pinned h∧(commits h).length=1∧firstTreeW h∧TiedB c0 c1 h)
      (fun b h ↦ b=true→found Ti x h∧RGBG G h) Params17BS.εIB_enn:=by
  classical
  refine (ASpecFam.exPre (ι:=Bool) (Pre:=casePre (fun h ↦ foundT Ti x c0 c1 h∧firstTreeW h)
    (fun h ↦ JTB c0 c1 h∧firstTreeW h∧Doomed IDBc.cands (eligibleStack Ti x y) h))
    fun j ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl
  · cases j
    · exact (doomAdaptiveW Pw hDm Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h)
        (fun _ _ hb ht ↦ by simp [hb] at ht) le_rfl
    · exact foundAdaptiveW Pw G hGd Ti x y c0 c1 h0 h1
  · by_cases hf:found Ti x h
    · exact ⟨true,⟨hf,hp.2.1,hp.2.2.2⟩,hp.2.2.1⟩
    · exact ⟨false,⟨hp.1,hp.2.1,hp.2.2.2⟩,hp.2.2.1,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩
open Classical in
noncomputable def adaptiveW (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop)
    (hDm:Lvm6.Whir.PQ.SeamDoom Pw) (hGd:Lvm6.Whir.PQ.SeamGood Pw G) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (bytes:List UInt8) :
    ASpecFam (progW Pw Ti bytes) (fun h ↦ h=[])
      (fun b h ↦ b=true→found Ti (hdrView P17B bytes) h∧RGBG G h) Params17BS.εIB_enn :=
  (liftFollowsW Ty.fp_e2Read.follows rfl
    ((e2ReadSpec0 (εmax:=Params17BS.εIB_enn) (fun h ↦ commits h=[])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
      (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)).bind' fun y ↦
  (liftFollowsW commitB_follows commitNoOpen
    ((commitPinnedW.retInv (fun c ↦ c.1.Multiaffine 22∧c.2.Multiaffine 22) commitB_ma.ret).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl)).bind' fun c ↦
  if hm:c.1.Multiaffine 22∧c.2.Multiaffine 22 then
    (restAdaptiveW Pw G hDm hGd Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl
/-! ### The non-adaptive spine (`KBB.Four.chain`), for `KBcompactG`'s non-adaptive `Spec`
`KBcompactG` (the B branch's `KCert` inside `K3`, whose `εB` enters `εFSMchg`) takes a non-adaptive `Spec` of the
program. The PQ interface states only the adaptive seams, so the non-adaptive ones are named here
(`SeamDoomS`, `SeamGoodS`: `openSpecDB`'s and `openGood_B`'s statements over `Pw`); the leader meets them. -/
/-- **The non-adaptive doom seam** (`openSpecDB`'s statement over `Pw`). -/
def SeamDoomS (Pw:StackClaim6→VerifierProgram Bool):Prop :=
  ∀ cl:StackClaim6,MA 22 (w₀B cl).2→Nonempty (Spec (Pw cl)
    (fun h ↦ (commits h).length=1∧Doomed ballDB (fun q ↦ cl.Holds 22 q) h)
    (fun b _ ↦ b=false) Lvm6.Params17BS.εIB_enn 0 0)
/-- **The non-adaptive good-history seam** (`openGood_B`'s statement over `Pw` and `G`). -/
def SeamGoodS (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop):Prop :=
  ∀ cl:StackClaim6,Nonempty (Spec (Pw cl) (fun h ↦ (commits h).length=1)
    (fun b h ↦ b=true→G cl h) Lvm6.Params17BS.εIB_enn 0 0)
/-- Control: the leader meets the non-adaptive doom seam. -/
theorem seamDoomS_leader:SeamDoomS whirPB:=fun cl hma ↦ openSpecDB cl hma
/-- Control: the leader meets the non-adaptive good-history seam. -/
theorem seamGoodS_leader:SeamGoodS whirPB GWB:=fun cl ↦ openGood_B cl
open Classical in
noncomputable def doomRestW (Pw:StackClaim6→VerifierProgram Bool) (hDm:SeamDoomS Pw) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (x:Hdr) (y:E2) (c0 c1:StackClaim6) (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    Spec (restW Pw Ti x y c0 c1) (fun h ↦ JTB c0 c1 h∧Doomed IDBc.cands (eligibleStack Ti x y) h)
      (fun b _ ↦ b=false) Params17BS.εIB_enn 0 0 :=
  ((phaseSpec Ti hok hlay hc x y c0 c1).retInv maLength (phaseMA Ti x y).ret).bind' fun o ↦
  if hm:maLength o then
    (((ringSpecBH P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
        (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h∧(commits h).length=1) (fun h₀ l hr hj ↦
          ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,by
            rw [VerifierProgram.commits_app,ringPhaseB_noCommit P17B _ _ h₀ l hr,List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.2.1,hp.1.2.2.1⟩,(Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.2.2.2 hp.1.1).mono
          fun q hq ↦ by
            obtain ⟨hfinH,hst⟩:=hq
            exact ⟨⟨hst c0 (by simp),hst c1 (by simp)⟩,hfinH,fun c hc' ↦ hst c (by simp [hc'])⟩⟩,⟨hp.1.2.1,hp.1.2.2.1⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl:cl.Multiaffine 22 then
        (hDm cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2,hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
open Classical in
noncomputable def foundRestW (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop)
    (hGd:SeamGoodS Pw G) (Ti:TInst6) (x:Hdr) (y:E2) (c0 c1:StackClaim6)
    (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    Spec (restW Pw Ti x y c0 c1) (foundT Ti x c0 c1)
      (fun b h ↦ b=true→found Ti x h∧RGBG G h) Params17BS.εIB_enn 0 0 :=
  ((foundTSpec _ (phaseNC Ti x y) Ti x c0 c1).retInv maLength (phaseMA Ti x y).ret).bind' fun o ↦
  if hm:maLength o then
    (((ringSpecBHU P17B o.1 (c0 :: c1 :: o.2) (batch_len hm c0 c1) hm.1 (batch_ma hm h0 h1)
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
        (foundT Ti x c0 c1) fun h₀ l hr hj ↦ foundT_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1,hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      ((hGd cl).some.frame
        (fun h ↦ found Ti x h∧cl.Multiaffine 22 ∧
          ∀ q∈Lvm6.Subfield32.Deployed.IDBc.ball h,cl.Holds 22 q→q∈Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l _ h ↦ ⟨found_append l h.1,h.2.1,fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨hp.2.2.1,hp.2.1,hp.1.1,fun q hq hcl ↦
          (hp.2.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp),(hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1,cl,hp.2.2.1,hp.2.2.2,hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
noncomputable def restSpecW (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop)
    (hDm:SeamDoomS Pw) (hGd:SeamGoodS Pw G) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (x:Hdr) (y:E2) (c0 c1:StackClaim6) (h0:c0.Multiaffine 22) (h1:c1.Multiaffine 22) :
    Spec (restW Pw Ti x y c0 c1) (JTB c0 c1) (fun b h ↦ b=true→found Ti x h∧RGBG G h)
      Params17BS.εIB_enn 0 0:=by
  classical
  refine (Spec.exPre (ι:=Bool) (Pre:=casePre (foundT Ti x c0 c1)
    (fun h ↦ JTB c0 c1 h∧Doomed IDBc.cands (eligibleStack Ti x y) h)) fun j ↦ ?_).mono (fun h hp ↦ ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases j
    · exact (doomRestW Pw hDm Ti hok hlay hc x y c0 c1 h0 h1).mono (fun _ h ↦ h) (fun _ _ hb ht ↦ by
        simp [hb] at ht) le_rfl le_rfl le_rfl
    · exact foundRestW Pw G hGd Ti x y c0 c1 h0 h1
  · by_cases hf:found Ti x h
    · exact ⟨true,hf,hp.2.1,hp.2.2⟩
    · exact ⟨false,hp,fun q hq hg ↦ hf ⟨hp.1,q,hq,y,hg⟩⟩
open Classical in
noncomputable def chainW (Pw:StackClaim6→VerifierProgram Bool) (G:StackClaim6→List Ev→Prop)
    (hDm:SeamDoomS Pw) (hGd:SeamGoodS Pw G) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (bytes:List UInt8) :
    Spec (progW Pw Ti bytes) (fun h ↦ h=[])
      (fun b h ↦ b=true→found Ti (hdrView P17B bytes) h∧RGBG G h) Params17BS.εIB_enn 0 0 :=
  ((e2ReadSpec0 (εmax:=Params17BS.εIB_enn) (fun h ↦ commits h=[])
      (fun h z hp ↦ by rw [VerifierProgram.commits_app,hp]; rfl)).mono
    (fun _ hp ↦ by subst hp; rfl) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun y ↦
  ((commitSpecB.retInv (fun c ↦ c.1.Multiaffine 22∧c.2.Multiaffine 22) commitB_ma.ret).mono
    (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) Params17BS.eps25_le_εIB le_rfl le_rfl).bind' fun c ↦
  if hm:c.1.Multiaffine 22∧c.2.Multiaffine 22 then
    (restSpecW Pw G hDm hGd Ti hok hlay hc _ y c.1 c.2 hm.1 hm.2).mono (fun _ hp ↦ hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hm hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
theorem chainW_leader (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti)
    (bytes:List UInt8) :
    chainW whirPB GWB seamDoomS_leader seamGoodS_leader Ti hok hlay hc bytes=chain Ti hok hlay hc bytes:=rfl
/-- **The adaptive spec of the deployed H-PQ2 program** `progW (whirPQ (ladPQD M1 V2))`: the leader's spine with
the PQ seams, from the ladder hypotheses alone (`n'' = 2^{M1.ht}` and P19's `LadOKPQ`). -/
noncomputable def adaptivePQ {n'' ℓ'' ks:ℕ}
    (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) (hn:n''=2 ^ M1.ht)
    (hok:Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.Int.ladPQD M1 V2) 23 (745553 - 6))
    (Ti:TInst6) (hok':Ti.Ok) (hlay:QD.TyLayOk Ti) (hc:PhB.ComRegOk Ti) (bytes:List UInt8) :
    ASpecFam (progW (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)) Ti bytes) (fun h ↦ h=[])
      (fun b h ↦ b=true→found Ti (hdrView P17B bytes) h ∧
        RGBG (Lvm6.Whir.PQ.GWPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)) h) Params17BS.εIB_enn :=
  adaptiveW _ _ (Lvm6.Whir.PQ.Int.seamDoom_D M1 V2 hn hok) (Lvm6.Whir.PQ.Int.seamGood_D M1 V2 hn hok)
    Ti hok' hlay hc bytes
/-- Control: at the leader's opening and seams, `adaptiveW` is the leader's `adaptive`. -/
theorem adaptiveW_leader (hL:LadBOkMchg) (Ti:TInst6) (hok:Ti.Ok) (hlay:QD.TyLayOk Ti)
    (hc:PhB.ComRegOk Ti) (bytes:List UInt8) :
    adaptiveW whirPB GWB (Lvm6.Whir.PQ.seamDoom_leader hL) (Lvm6.Whir.PQ.seamGood_leader hL) Ti hok hlay hc bytes =
      adaptive hL Ti hok hlay hc bytes:=rfl
end Lvm6.KBB.Four
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.Int.Top
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
theorem extractB_PQ (VS:SProg) (hB:V.staticOk6 V.base6=true) (vk:Digest) {c:Digest} {x:List UInt8} {h:List Ev}
    (hok:ok₂ vk c x=true) (hE:Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h) :
    Rel (accV (VScU3 VS) vk) c
      (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)):=by
  obtain ⟨hp,q,hq,y,hS,hKids⟩:=hE
  obtain ⟨hb,hc,hvk,hx⟩:=hdrB_of_ok hok
  have hpick:pick6 Lvm6.Subfield32.Deployed.IDB h=q:=Cert.pick6_eq (I:=Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact KBB.Four.node hB VS vk c hc hvk hb hS hKids
private theorem εIB_add_εL6_lt_one':Params17BS.εIB + εL6 < 1:=by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB,εL6]
  norm_num
private theorem εIB_lt_one':Params17BS.εIB < 1:=by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB]
  norm_num
set_option maxRecDepth 4000 in
noncomputable def KBcompactPQ (VS:SProg) (G:List Ev→Prop) (P:List UInt8→VerifierProgram Bool)
    (SI : ∀ x,Spec (P x) (fun h ↦ h=[])
      (fun b h ↦ b=true→Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧G h)
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞) 0 0)
    (hF : ∀ x,Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB:V.staticOk6 V.base6=true) (vk:Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VS) vk)) :=
  kcertOfInv (S:=schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (εI:=Params17BS.εIB) (εL:=εL6)
    (Ext:=fun x h ↦ Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧G h)
    SI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εIB_add_εL6_lt_one'
    (fun _ (x:List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_PQ VS hB vk
      ((ok_schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))
set_option maxRecDepth 4000 in
noncomputable def KMcompactPQ (VS:SProg) (G:List Ev→Prop) (P:List UInt8→VerifierProgram Bool)
    (SI : ∀ x,Spec (P x) (fun h ↦ h=[])
      (fun b h ↦ b=true→Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧G h)
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞) 0 0)
    (hSIM : ∀ x,ASpecFam (P x) (fun h ↦ h=[])
      (fun b h ↦ b=true→Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧G h)
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞))
    (hF : ∀ x,Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB:V.staticOk6 V.base6=true) (vk:Digest) :
    KCertMchg (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3
      (Rel (accV (VScU3 VS) vk)) :=
  { K0:=K3 hB VS P (ok₂ vk) vk (KBcompactPQ VS G P SI hF hB vk)
    εM:=Params17BS.εIB
    εM_lt_one:=by rw [← NNReal.coe_lt_coe]; push_cast [Params17BS.εIB]; norm_num
    PostM:=fun x b h => b=true →
      Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧G h
    specM:=fun x _ hmx => by
      have hxb:isBH x=true:=by
        unfold mode3 at hmx; cases hb:isBH x <;> simp [hb] at hmx ⊢
      have hP:(scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).P x=P x:=by
        show (if isBH x=true then P x else _)=_; rw [hxb]; rfl
      rw [hP]
      exact hSIM x
    extM:=fun _ x h => witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)
    extractM:=fun {c x h_act h_rep} hpre _ hmx hsnq hpost => by
      have hxb:isBH x=true:=by
        unfold mode3 at hmx; cases hb:isBH x <;> simp [hb] at hmx ⊢
      have hok0:(scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).ok c x=true :=
        (Bool.and_eq_true _ _ |>.mp hpre).1
      have hok:ok₂ vk c x=true:=by
        change (if isBH x=true then ok₂ vk c x else _)=true at hok0
        rwa [hxb,ite_eq_left rfl] at hok0
      have hE_act:Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_act :=
        (Lvm6.BipBridge.SameNQ.found_iff (hdrView P17B x) hsnq).mpr (hpost rfl).1
      exact extractB_PQ VS hB vk hok hE_act
    capOffs:=Lvm6.offsF
    capN:=Lvm6.capNF
    capOffs_le:=Lvm6.offsF_le
    capN_le:=by decide
    capsOK:=Lvm6.BipBridge.capsOK_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF
    capsMchg:=Lvm6.BipBridge.capsMchg_scheme3 _ (V.phasesFollow6 V.base6 hB) vk P (ok₂ vk) hF }
def ReplayB (VS:SProg) (decB:XIR) (G:List Ev→Prop) (P:List UInt8→VerifierProgram Bool):Prop :=
  ∀ (hB:V.staticOk6 V.base6=true) vk L c π,isS π=true→(VS vk c π).runLog L=some true → ¬ FullBad L →
    ∃ raw:Proof,Cert.isB raw=true ∧
      (VBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg) c raw).runLog L=some true ∧
      (¬ W.InDomW c π L→hdrKey6C π=X.hdrKey6 raw) ∧
      ∀ x h h_rep,ExBip (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (fun _ => .mchg)
          (fun _ x h => (x,h)) c raw L=some (x,h) →
        SameNQ h h_rep→(Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h_rep∧G h_rep)→W.InDomW c π L →
        EXU2C (accV (VScU3 VS)) DD decB c π L =
          some (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
set_option maxRecDepth 4000 in
/-- **Generic end-to-end `CertificateR`** for a two-shape submission `S` whose shape-B verifier is `VS`, whose
extractor's decoder is `decB`, whose shape-B program is `P` with post `found ∧ G`. The leader's
`certifiedCompactG` is the instance `VS = VSBcompact`, `decB = decBOfC frontAllBC descBcC`, `G = RGB`
(`certifiedCompact_ofPQG`); H-PQ2 instantiates it at its own verifier, decoder and `G = RGBG (GWPQ lad)`.
The hypotheses:
* `hS`: `S` is the two-shape submission of `VS` and `decB` (the leader's `submissionCompact_eq`);
* `hComp`, `hSize`: the extractor program computes `EXU2C` and fits `progCap` (`computesU2C`, `sizeU2C`);
* `hqVS`, `VS_off`: `VS`'s query bound and its off-guard value (`queries_VSBcompact`, `VSBcompact_off`);
* `hSIB`, `hSIBM`: the non-adaptive and adaptive specs of `P` (`SIB`, `SIBMchg`; for H-PQ2 `chainW`/`adaptiveW`);
* `hF`, `hProgAll`: `P` follows the leader's schedule and meets MCHG's program conditions;
* `hRepB`: the shape-B replay and descent (`ReplayB`; the leader's is `repB_leader`). -/
theorem certifiedPQG (S:Submission) (VS:SProg) (decB:XIR) (G:List Ev→Prop)
    (P:List UInt8→VerifierProgram Bool)
    (hS:S=XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp:Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize:(extXU2C DD decB).body.size≤progCap)
    (hqVS : ∀ H vk c π,((VS vk c π).queries H).length≤qVlvm)
    (VS_off : ¬ V.guard6=true→VS=W.VSoff)
    (hSIB : ∀ hB:V.staticOk6 V.base6=true,∀ x,
      Spec (P x) (fun h ↦ h=[])
        (fun b h ↦ b=true→Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧G h)
        ((Params17BS.εIB:ℝ≥0):ℝ≥0∞) 0 0)
    (hSIBM : ∀ hB:V.staticOk6 V.base6=true,∀ x,
      ASpecFam (P x) (fun h ↦ h=[])
        (fun b h ↦ b=true→Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧G h)
        ((Params17BS.εIB:ℝ≥0):ℝ≥0∞))
    (hF : ∀ x,Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hProgAll : ∀ (hB:V.staticOk6 V.base6=true) vk,
      MchgProgOK (scheme3 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode3)
    (hRepB:ReplayB VS decB G P) :
    CertificateR XB.declared6B S:=by
  rw [hS]
  set EX:=EXU2C (accV (VScU3 VS)) DD decB
  set extX:=extXU2C DD decB
  have hq : ∀ H vk c π,isS π=true→((VScU3 VS vk c π).queries H).length≤qVlvm :=
    fun H vk c π _ => Cert.queries_VScU3 VS hqVS H vk c π
  have hc:Computes extX EX XB.fuel6B:=hComp
  have hsz:extX.body.size≤progCap:=hSize
  have hEW : ∀ c π L,isS π=false→EX c π L=decode π:=wBranchU2C _ _ _
  refine ⟨⟨fun vk => ?_,fun vk => ?_,hc,?_⟩,?_⟩
  · by_cases hg:V.guard6=true
    · set KBc:=KBcompactPQ VS G P (hSIB hg) hF hg vk
      set KM:=KMcompactPQ VS G P (hSIB hg) (hSIBM hg) hF hg vk
      have hε:εFSMchg (S:=scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM≤2047 * (2:ℝ≥0)⁻¹ ^ 139:=by
        unfold εFSMchg
        have he1:KM.K0.ε=0:=by
          show max (K0 hg VS vk).ε KBc.ε=0
          rw [K0_ε_eq hg VS vk,show KBc.ε=0 from rfl,max_self]
        have he2:KM.K0.εB=Params17BS.εIB:=by
          show max (K0 hg VS vk).εB KBc.εB=_
          rw [K0_εB_eq hg VS vk,show KBc.εB=Params17BS.εIB + 0 from rfl,
            add_zero,max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast [εI6,Params17BS.εIB]; norm_num)]
          exact add_zero _
        have heM:KM.εM=Params17BS.εIB:=rfl
        rw [he1,he2,heM,zero_add,max_self]
        refine max_le ?_ (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
        rw [← NNReal.coe_le_coe]
        push_cast [Params17BS.εIB,fullBadCount]
        norm_num
      have hFC : ∀ x,isBH x=true →
          CommitsIn (fun ht w => Op.cap ht w∈opsOf (levsB P17B) (sched6B P17B)) (P x) :=
        fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
      have hNoFS:=noMerkleFS_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) hF
      have hProg:=hProgAll hg vk
      have hTag0:=commitsTagOK0_scheme3 (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
      change KS (Rel ((submissionOf (VScU3 VS) EX extX).acc vk))
        (Vwith (VScU3 VS) vk) EX
        (submissionOf (VScU3 VS) EX extX).ε
        qVlvm
      rw [submissionOf_acc,submissionOf_ε]
      refine ks_of_kcert_mchg (S:=scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hε
        (fun H c π => V_queries_le (VScU3 VS) H (hq H) vk c π) ?_
      intro L c π _ hoff hμ hacc
      obtain ⟨hbm,-,-⟩:=muMchg_lt_one (S:=scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 hoff hμ
      have hfb : ¬ FullBad L:=fun h => hbm (Or.inl h)
      have hp17 : ¬ BadP17 L:=fun h => hbm (Or.inr (Or.inl h))
      cases hS:isS π
      · obtain ⟨w,hw,hR⟩:=V_W_runLog (VScU3 VS) vk c π hS hacc
        exact ⟨w,by rw [hEW c π L hS,hw],hR⟩
      · rw [V_S (VScU3 VS) vk c π hS] at hacc
        cases hb:isB π
        · rw [VScU3_not_isB VS vk c π hb] at hacc
          obtain ⟨hszπ,haccP17⟩:=VSc6_replays hg vk c π L hacc
          let raw:=π.extract 0 rawBytes
          have hbRaw:isB raw=false:=by
            have h7:7 < rawBytes:=by decide
            have h7π:7 < π.size:=by rw [hszπ]; decide
            have h7ex:7 < (π.data.extract 0 rawBytes).size:=by
              rw [Array.size_extract]
              change 7 < min rawBytes π.size - 0
              omega
            unfold isB at hb ⊢
            rw [show raw.data=π.data.extract 0 rawBytes from ByteArray.data_extract,
              Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h7ex,Option.getD_some,
              Array.getElem_extract]
            simp only [Nat.zero_add]
            rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h7π,Option.getD_some] at hb
            exact hb
          have hacc3:(VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L=some true:=by
            rw [VBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk) c raw hbRaw]
            exact haccP17
          obtain ⟨x,h,hpre,-,hEx,hcase⟩ :=
            final_good_mchg (S:=scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp:ExBip (schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (fun _ => .tag228)
              (fun _ x h => (x,h)) c raw L=some (x,h) :=
            (ExBip3_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P (ok₂ vk)
              (fun (_:Digest) (x:List UInt8) (h:List Ev) => (x,h)) c raw L hbRaw).symm.trans
              (hEx (fun (_:Digest) (x:List UInt8) (h:List Ev) => (x,h)))
          have hxb:isBH x=false:=by
            rw [(ExBip_hdr hp).1,show V.hdrLen (toV P17)=824 from rfl,isBH_take raw 824 (by norm_num)]
            exact hbRaw
          have hmx:mode3 x = .tag228:=by simp [mode3,hxb]
          rcases hcase with ⟨_,hr,ha,hBd,hBp,hDp⟩ | ⟨hmchg,_⟩
          · have hok3:(scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)).ok c x=true :=
              (Bool.and_eq_true _ _ |>.mp hpre).1
            have hR:Rel (accV (VScU3 VS) vk) c (KM.K0.ext c x h) :=
              KM.K0.extract hok3 hr ha hBd hBp hDp
            rw [show KM.K0=K3 hg VS P (ok₂ vk) vk KBc from rfl,
                K3_ext_off hg VS P (ok₂ vk) vk KBc c x h hxb] at hR
            by_cases hD:W.InDomW c π L
            · have hG:X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hg x) q) x h:=by
                change (if isBH x=true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).Reachable h at hr
                change (if isBH x=true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk).P x)).after h=some (.ret true) at ha
                change ¬ (if isBH x=true then _ else (K0 hg VS vk).B x h) at hBd
                rw [hxb] at hr ha hBd
                simp only [Bool.false_eq_true,↓reduceIte] at hr ha hBd
                have hD0:(SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).D [] h:=by
                  by_contra hD0; exact hBd (Or.inl hD0)
                exact (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).post
                  (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
              obtain ⟨hI,hO,hH⟩:=descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg) hp
                hszπ hD.2.1 hD.2.2 hfb hp17 hG
              have hEq:=ex6F_some_memB (accV (VScU3 VS))
                decB (Whir.I6 P17) hS hszπ hD hp hI hO hH
              exact ⟨ExtSpec6F (Whir.I6 P17) c x h,hEq,hR⟩
            · have hkRaw:X.hdrKey6 raw=vk:=hdrKey6_of_ExBip hp
              have hkPi:hdrKey6C π=vk:=(hdrKey6C_eq_fallback hszπ).trans hkRaw
              change ∃ w,EX c π L=some w∧Rel (accV (VScU3 VS) vk) c w
              rw [show EX c π L=search (accV (VScU3 VS)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS,if_neg hD],hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_,hR⟩
          · rw [hmx] at hmchg; cases hmchg
        · rw [VScU3_isB VS vk c π hb] at hacc
          obtain ⟨raw,hBraw,haccBU,hkeyB,hdescB⟩:=hRepB hg vk L c π hS hacc hfb
          have hacc3:(VBip (scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 c raw).runLog L=some true:=by
            rw [VBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC c raw hBraw]
            exact haccBU
          obtain ⟨x,h,hpre,hvx,hEx,hcase⟩ :=
            final_good_mchg (S:=scheme3 (V.Φ6 V.base6 hg) vk P (ok₂ vk)) mode3 KM hNoFS hProg hTag0
              L c raw hoff hμ hacc3
          have hp:ExBip (schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk)) (fun _ => .mchg)
              (fun _ x h => (x,h)) c raw L=some (x,h) :=
            (ExBip3_on (V.Φ6 V.base6 hg) vk P (ok₂ vk) hFC
              (fun (_:Digest) (x:List UInt8) (h:List Ev) => (x,h)) c raw L hBraw).symm.trans
              (hEx (fun (_:Digest) (x:List UInt8) (h:List Ev) => (x,h)))
          have hxb:isBH x=true:=by
            rw [(exBip_runB _ _ _ _ hp).1,isBH_take raw 824 (by norm_num)]
            exact hBraw
          have hmx:mode3 x = .mchg:=by simp [mode3,hxb]
          rcases hcase with ⟨htag,_⟩ | ⟨_,h_rep,hsnq,hpost⟩
          · rw [hmx] at htag; cases htag
          · have hR:Rel (accV (VScU3 VS) vk) c
                (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) :=
              KM.extractM hpre hvx hmx hsnq hpost
            by_cases hD:W.InDomW c π L
            · exact ⟨_,hdescB x h h_rep hp hsnq (hpost rfl) hD,hR⟩
            · have hok:ok₂ vk c x=true :=
                (ok_schemeBU (V.Φ6 V.base6 hg) vk P (ok₂ vk) c x).symm.trans (ExBip_ok hp)
              have hkey:(hdrView P17 x).vk=vk:=(hdrB_of_ok hok).2.2.1
              have hkRaw:X.hdrKey6 raw=vk:=by
                have hx:x=raw.data.toList.take (hdrLen P17):=(exBip_runB _ _ _ _ hp).1
                rw [X.hdrKey6,← hx]; exact hkey
              have hkPi:hdrKey6C π=vk:=(hkeyB hD).trans hkRaw
              change ∃ w,EX c π L=some w∧Rel (accV (VScU3 VS) vk) c w
              rw [show EX c π L=search (accV (VScU3 VS)) (hdrKey6C π) c by
                unfold EX EXU2C; rw [if_pos hS,if_neg hD],hkPi]
              exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_,hR⟩
    · have hoff:VScU3 VS=W.VSoff :=
        Cert.VScU3_off VS hg (VS_off hg)
      have hS:=W.sSound_off EX vk
      rw [hoff]
      exact ks_subWith W.VSoff EX extX (fun H vk' c π _ => by simp [W.VSoff,OProg.queries]) hEW vk hS
  · rw [show (XB.submissionOfB (VScU3 VS) EX extX).δ=0 from
      submissionOf_δ (VScU3 VS) EX extX]
    exact complete (VScU3 VS) _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB (VScU3 VS) EX extX).ε=(2:ℝ≥0)⁻¹ ^ 128 from
        submissionOf_ε (VScU3 VS) EX extX]; rfl,
      by rw [show (XB.submissionOfB (VScU3 VS) EX extX).δ=0 from
        submissionOf_δ (VScU3 VS) EX extX]; exact zero_le,
      show qVlvm≤2 ^ 16 by decide,fun t => ?_,hsz⟩
    simp only [XB.submissionOfB,submissionOf,XB.fuel6B,extractorBudget]; omega
  · refine ⟨?_,by simp [XB.submissionOfB,submissionOf,XB.declared6B],le_rfl,fun t => ⟨le_of_eq ?_,?_⟩⟩
    · simp only [XB.submissionOfB,submissionOf,XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB,submissionOf,XB.declared6B,XB.fuel6B]
    · simp only [XB.declared6B,extractorBudget]; omega
theorem repB_leader (hO:Lvm6.Subfield32.Deployed.OpsDBEq) (hT:Lvm6.KBB.Four.LadBtB)
    (hR:Lvm6.CompactB.RegionsB) (hN0:Lvm6.Subfield32.XB.NDBEq) (hFk:Lvm6.XB.FillOKB) :
    ReplayB Lvm6.CombinedWire.VSBcompact (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) Lvm6.Subfield32.Snd.RGB P₂:=by
  intro hB vk L c π hS hacc hfb
  obtain ⟨hπsz,front,raw,hexp,-,hBraw,-,hFM,haccBU⟩ :=
    Lvm6.CombinedWire.VSBcompact_replays (V.Φ6 V.base6 hB) L vk c π hacc
  refine ⟨raw,hBraw,haccBU,fun _ ↦ hdrKey6C_eq_of_front hπsz hexp hFM,fun x h h_rep hp hsnq hpost hD ↦ ?_⟩
  obtain ⟨⟨hpin,-⟩,cl,hma,htie,hgw⟩:=hpost
  obtain ⟨hI,hO,hH⟩:=Lvm6.CombinedCert.descendsBC hR hN0 hFk (V.Φ6 V.base6 hB) vk P₂ (ok₂ vk) (followsP₂ hO x)
    ((qlenAll_P₂ hT).q x) hp hsnq hπsz hexp hFM hD hfb hpin hma htie hgw
  have hTape:=hdrTapeBC (c:=c) (L:=L) hπsz hexp hFM (exBip_runB _ _ _ _ hp).1
  exact extEqBC_tape (accV (VScU3 Lvm6.CombinedWire.VSBcompact)) DD
    (pick6 Lvm6.Subfield32.Deployed.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH
theorem certifiedCompact_ofPQG (hL:Lvm6.Subfield32.Deployed.LadBOkMchg) (hFS:Lvm6.BipBridge.FinBSubOK)
    (hO:Lvm6.Subfield32.Deployed.OpsDBEq) (hT:Lvm6.KBB.Four.LadBtB)
    (hR:Lvm6.CompactB.RegionsB) (hN0:Lvm6.Subfield32.XB.NDBEq) (hFk:Lvm6.XB.FillOKB) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  certifiedPQG _ Lvm6.CombinedWire.VSBcompact (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) Lvm6.Subfield32.Snd.RGB
    P₂ Lvm6.CombinedCert.submissionCompact_eq
    (Lvm6.CombinedCert.computesU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact))) Lvm6.CombinedCert.sizeU2C
    Lvm6.CombinedWire.queries_VSBcompact Lvm6.CombinedWire.VSBcompact_off SIB (SIBMchg hL) (followsP₂ hO)
    (fun hB vk ↦ mchgProgOK_scheme3 hFS hO (V.Φ6 V.base6 hB) vk (ok₂ vk)) (repB_leader hO hT hR hN0 hFk)
noncomputable abbrev P₂PQ {n'' ℓ'' ks:ℕ}
    (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks):List UInt8→VerifierProgram Bool :=
  Lvm6.KBB.Four.progW (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)) V.base6.Ti
abbrev GPQ {n'' ℓ'' ks:ℕ}
    (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks):List Ev→Prop :=
  Lvm6.KBB.Four.RGBG (Lvm6.Whir.PQ.GWPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2))
set_option maxRecDepth 4000 in
/-- **The H-PQ2 integration theorem**: `CertificateR XB.declared6B S` for the two-shape submission `S` of a
shape-B verifier `VS` and decoder `decB`, with the shape-B program `P₂PQ M1 V2` (the leader's spine with the PQ
opening of `.mid midB0 (.last2 M1 V2)`). The adaptive spec is proved (`adaptivePQ`: P5-P10 compositions, P7/P8);
the remaining obligations are the hypotheses:
* the deployed objects: `hS`, `hComp`, `hSize`, `hqVS`, `VS_off` (verifier, twin, extractor program);
* P19 at the deployed ladder, reduced to the last two levels (`ladOK_D`): `hn`, `hi`, `hdom`, `hd`, `hW`, `h2`;
* the non-adaptive seams `hDmS`, `hGdS` (`KBcompactG`'s non-adaptive `Spec`; not in the interface);
* the schedule: `hF` (`P₂PQ` follows `opsOf (levsB P17B) (sched6B P17B)`: holds only once `P17B`'s schedule is
  FORMAT-HPQ2's) and the opening's MCHG invariant `hsub` (`whirPB_subOK`'s analogue);
* the shape-B replay and descent `hRepB` (format, front, `x2` descent: `MachOfPQ`, `X2StepF`/`SolveSpecK`,
  `RunDetPQ` enter here, through `chain_D`). -/
theorem certifiedHPQ2 {n'' ℓ'' ks:ℕ}
    (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (S:Submission) (VS:SProg) (decB:XIR)
    (hS:S=XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp:Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize:(extXU2C DD decB).body.size≤progCap)
    (hqVS : ∀ H vk c π,((VS vk c π).queries H).length≤qVlvm)
    (VS_off : ¬ V.guard6=true→VS=W.VSoff)
    (hn:n''=2 ^ M1.ht) (hi:M1.i=1)
    (hdom:M1.L.dom=Lvm6.Subfield32.Deployed.domE 22 (by norm_num))
    (hd:M1.L.d=2 ^ 12 - 1 + 4) (hW:M1.WOK=Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2:Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn
      (Lvm6.Whir.PQ.LadPQ.last2 M1 V2:Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) (0 + 4))
      22 (133114 - 4))
    (hDmS:Lvm6.KBB.Four.SeamDoomS (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)))
    (hGdS:Lvm6.KBB.Four.SeamGoodS (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2))
      (Lvm6.Whir.PQ.GWPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2)))
    (hF : ∀ x,Follows (P₂PQ M1 V2 x) (opsOf (levsB P17B) (sched6B P17B)))
    (hsub : ∀ cl,Lvm6.BipBridge.MchgSubOK (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2) cl) 1)
    (hRepB:ReplayB VS decB (GPQ M1 V2) (P₂PQ M1 V2)) :
    CertificateR XB.declared6B S:=by
  have hok:=Lvm6.Whir.PQ.Int.ladOK_D M1 V2 hi hdom hd hW h2
  refine certifiedPQG S VS decB (GPQ M1 V2) (P₂PQ M1 V2) hS hComp hSize hqVS VS_off
    (fun hB x ↦ (Lvm6.KBB.Four.chainW _ _ hDmS hGdS V.base6.Ti (Lvm6.Subfield32.Snd.staticB hB x).ok (V.staticOk6_ok hB).tyLay
      (Lvm6.Subfield32.Snd.comRegOk_base6 hB) x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge le_rfl le_rfl)
    (fun hB x ↦ (Lvm6.KBB.Four.adaptivePQ M1 V2 hn hok V.base6.Ti (Lvm6.Subfield32.Snd.staticB hB x).ok (V.staticOk6_ok hB).tyLay
      (Lvm6.Subfield32.Snd.comRegOk_base6 hB) x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge)
    hF (fun hB vk ↦ Lvm6.BipBridge.mchgProgOK_scheme3G (V.Φ6 V.base6 hB) vk (P₂PQ M1 V2) (ok₂ vk) hF
      fun x ↦ Lvm6.BipBridge.progW_subOK _ hsub x) hRepB
end Lvm6.Whir.PQ.Int.Top
end
section
/-!
# CN-PD: the deployed level-2 objects of H-PQ2 and their proofs
Deployed objects (FORMAT-HPQ2 §2.3, §5, §7, with the approved changelog: 2-bit sumcheck grinds, `h₁₅`
sent, tree-2 widths):
* `eqAt r b`: `eq(r; b) = Π_i (bit i of b ? r_i : 1 + r_i)`, LSB first (`multilinear::eq_table`).
* `roundD`, `roundsD`: the 12 sumcheck rounds `E(2) G(2)`: message `(c0, c2)`, challenge `r_k` from a
  2-bit group (`T = 2^62`), claim `σ_k = c0 + r_k(σ_{k-1} + c2) + r_k² c2`.
* `wTil w r = Σ_b eq(r; b) w[b]`, with `w[b] = Φ(bits b)` (lane bits first, then coefficient bits).
* `Xp c' y`: `X'_{c'}(y) = Π_{k ∈ bits c'} P_k(y)`, `P_k` the normalized subspace polynomial of
  `span(γ'_0..γ'_{k-1})` at `γ'_k`, `γ'_j = Ŵ_4(β_{4+j})`.
* `innerD`: rounds; `E(16)` (`h`); the check `σ₁₂ = w̃(r)·Σ_{c'} eq(r_9..12; c') h_{c'}`; `G(5)` (`ζ`,
  refused unless `ζ.im ≠ 0`); `E(15)` (`V_0..V_14`); the refusal `r_5 r_6 r_7 r_8 ≠ 0`; `V_15` implied by
  `Σ_u eq(r_5..8; u) V_u = h(ζ)`. Output `OutD = (r, h, ζ, V)`, a function of the transcript.
Deviation from FORMAT §5 (sent to CN-N7 and main): crypto-notes' `Split` needs a monic `sg`; `Ŵ_4` is not
monic (`W_4(β_4) ≠ 1`), so the proofs use `sg = W_4` and the challenge `c·ζ`, `c = W_4(β_4)`; the ideal,
`Φ`, `Mu` and every verifier equation are unchanged. `ClFD` and `admD` take the basis `b` of `E2` over `B32` as
a parameter (FORMAT fixes `(1, x, y, xy)`; nothing here depends on the choice).
Proved here: the novel basis and `splitD`; the escapes of a sumcheck round (`round_esc_le`), the `ζ` group
(`zeta_esc_le`), the level-2 query group (`query_esc_le`), the sample group at `rowD` (`smp_esc_le`;
`smp_esc_rowOne_gt` shows why `rowOne`'s `ε₁ = 2^-128` fails) and the projection (`gam_esc_le`); P17a at the
deployed row and lane-numbered sample (`p17a_D`); P18c in the form `runDet_of_shp` + `shp_innerD`.
-/
namespace Lvm6.Whir.PQ.CNPD
open LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile Finset
open scoped ENNReal
def eqAt (r:List E2) (b:ℕ):E2 :=
  ∏ i∈range r.length,if b.testBit i then r.getD i 0 else 1 + r.getD i 0
def bitsE (b:ℕ):List E2:=(List.range 12).map fun i ↦ if b.testBit i then 1 else 0
noncomputable def wTil (Φ:List E2→E2) (r:List E2):E2 :=
  ∑ b∈range (2 ^ 12),eqAt r b * Φ (bitsE b)
noncomputable def gam' (j:ℕ):K :=
  Lvm6.Subfield32.Whir.normVanishingAt 4 (Lvm6.Subfield32.Whir.basisVec (4 + j))
noncomputable def spanPt (k v:ℕ):K := ∑ j∈range k,if v.testBit j then gam' j else 0
noncomputable def Pk (k:ℕ) (y:E2):E2 :=
  (∏ v∈range (2 ^ k),(y + algebraMap K E2 (spanPt k v))) /
    algebraMap K E2 (∏ v∈range (2 ^ k),(gam' k + spanPt k v))
noncomputable def Xp (c:ℕ) (y:E2):E2 := ∏ k∈range 4,if c.testBit k then Pk k y else 1
noncomputable def roundD (st:E2 × List E2):VerifierProgram (E2 × List E2) :=
  readFs chalE2T.toChalIface 2 >>= fun m ↦ chalE2T.grpT (2 ^ 62) 0 >>= fun rv ↦
    pure (m.getD 0 0 + gv (k:=1) rv 0 * (st.1 + m.getD 1 0) + gv (k:=1) rv 0 ^ 2 * m.getD 1 0,
      st.2 ++ [gv (k:=1) rv 0])
noncomputable def roundsD:ℕ→E2 × List E2→VerifierProgram (E2 × List E2)
  | 0,st => pure st
  | k + 1,st => roundD st >>= roundsD k
structure OutD where
  rs:List E2
  h:List E2
  ζ:E2
  V:List E2
def r58 (rs:List E2):E2:=rs.getD 4 0 * rs.getD 5 0 * rs.getD 6 0 * rs.getD 7 0
noncomputable def hAt (h:List E2) (ζ:E2):E2 := ∑ c∈range 16,h.getD c 0 * Xp c ζ
noncomputable def v15 (rs h V:List E2) (ζ:E2):E2 :=
  (hAt h ζ + ∑ u∈range 15,eqAt ((rs.drop 4).take 4) u * V.getD u 0) / r58 rs
noncomputable def innerD (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ:E2) (_s:Fin (159 + 1)→E2)
    (_v:List E2):VerifierProgram OutD :=
  roundsD 12 (σ,[]) >>= fun st ↦
  readFs chalE2T.toChalIface 16 >>= fun h ↦
  VerifierProgram.require
    (st.1=wTil w.2 st.2 * ∑ c∈range 16,eqAt (st.2.drop 8) c * h.getD c 0) >>= fun _ ↦
  chalE2T.grpT (2 ^ 59) 0 >>= fun zv ↦
  VerifierProgram.require ((gv (k:=1) zv 0).im≠0) >>= fun _ ↦
  readFs chalE2T.toChalIface 15 >>= fun V ↦
  VerifierProgram.require (r58 st.2≠0) >>= fun _ ↦
  pure ⟨st.2,h,gv (k:=1) zv 0,V ++ [v15 st.2 h V (gv (k:=1) zv 0)]⟩
/-! ## Specification: the split and the block fold over `B32` (crypto-notes' objects) -/
section Split
open Polynomial Lvm6.PQFields ProjQuotientTest
noncomputable def ptB (v:ℕ):B32:=domB 32 le_rfl ⟨v % 2 ^ 32,Nat.mod_lt _ (by positivity)⟩
noncomputable def vanB (i:ℕ):B32[X] := ∏ v∈range (2 ^ i),(X + C (ptB v))
noncomputable def cB (i:ℕ):B32:=(vanB i).eval (ptB (2 ^ i))
noncomputable def WhB (i:ℕ):B32[X]:=C (cB i)⁻¹ * vanB i
noncomputable def novelB (u:ℕ):B32[X] := ∏ i∈range 4,if u.testBit i then WhB i else 1
noncomputable def W4B:B32[X]:=vanB 4
end Split
section NovelAux
open Polynomial Lvm6.PQFields
theorem ptB_coe {v:ℕ} (hv:v < 2 ^ 32):((ptB v:B32):E2)=algebraMap K E2 (Lvm6.Subfield32.point v):=by
  rw [ptB,domB_coe]
  simp only [Nat.mod_eq_of_lt hv]
theorem vanB_monic (i:ℕ):(vanB i).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _
theorem natDegree_vanB (i:ℕ):(vanB i).natDegree=2 ^ i:=by
  rw [vanB,natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp
theorem cB_coe {i:ℕ} (hi:i≤4) :
    ((cB i:B32):E2)=algebraMap K E2 (Lvm6.Subfield32.Whir.vanishingAt i
      (Lvm6.Subfield32.Whir.basisVec i)):=by
  have h2:2 ^ i < 2 ^ 32:=Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [cB,vanB,eval_prod,Lvm6.Subfield32.Whir.vanishingAt,map_prod]
  push_cast
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv':v < 2 ^ 32:=lt_trans (Finset.mem_range.1 hv) h2
  simp only [eval_add,eval_X,eval_C]
  push_cast
  rw [ptB_coe h2,ptB_coe hv',Lvm6.Subfield32.Whir.basisVec]
theorem cB_ne_zero {i:ℕ} (hi:i≤4):cB i≠0:=by
  intro h
  have:=cB_coe hi
  rw [h] at this
  push_cast at this
  exact Lvm6.Subfield32.Whir.vanishingAt_basisVec_ne_zero (i:=i) (by omega)
    ((algebraMap K E2).injective (by rw [← this,map_zero]))
theorem natDegree_WhB {i:ℕ} (hi:i≤4):(WhB i).natDegree=2 ^ i:=by
  rw [WhB,natDegree_C_mul (inv_ne_zero (cB_ne_zero hi)),natDegree_vanB]
theorem WhB_ne_zero {i:ℕ} (hi:i≤4):WhB i≠0:=by
  rw [WhB]
  exact mul_ne_zero (by simpa using cB_ne_zero hi) (vanB_monic i).ne_zero
theorem novelB_ne_zero (u:ℕ):novelB u≠0:=by
  rw [novelB,Finset.prod_ne_zero_iff]
  intro i hi
  split_ifs
  · exact WhB_ne_zero (by simp at hi; omega)
  · exact one_ne_zero
theorem natDegree_novelB {u:ℕ} (hu:u < 16):(novelB u).natDegree=u:=by
  rw [novelB,natDegree_prod _ _ fun i hi ↦ by
    split_ifs
    · exact WhB_ne_zero (by simp at hi; omega)
    · exact one_ne_zero]
  have : ∀ i∈range 4,(if u.testBit i then WhB i else 1).natDegree =
      if u.testBit i then 2 ^ i else 0:=fun i hi ↦ by
    split_ifs
    · exact natDegree_WhB (by simp at hi; omega)
    · exact natDegree_one
  rw [Finset.sum_congr rfl this]
  interval_cases u <;> decide
theorem linIndep_of_natDegree {R:Type} [Field R] {n:ℕ} (f:Fin n→R[X]) (hf0 : ∀ i,f i≠0)
    (hdeg : ∀ i,(f i).natDegree=i):LinearIndependent R f:=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S:=univ.filter fun i ↦ g i≠0
  have hS:S.Nonempty:=by
    obtain ⟨i,hi⟩:=hne
    exact ⟨i,by simp [S,hi]⟩
  set m:=S.max' hS
  have hm:g m≠0:=by simpa [S] using S.max'_mem hS
  have hc:=congrArg (fun p ↦ p.coeff m) hg
  simp only [finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,coeff_zero] at hc
  rw [Finset.sum_eq_single m] at hc
  · rw [← hdeg m,coeff_natDegree] at hc
    exact mul_ne_zero hm (leadingCoeff_ne_zero.2 (hf0 m)) hc
  · intro j _ hjm
    rcases lt_or_gt_of_ne hjm with hj | hj
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg j]; exact hj),mul_zero]
    · have:g j=0:=by
        by_contra hg0
        exact absurd (S.le_max' j (by simp [S,hg0])) (not_le.2 hj)
      rw [this,zero_mul]
  · simp
theorem novelB_mem {u:ℕ} (hu:u < 16):novelB u∈degreeLT B32 16:=by
  rw [mem_degreeLT,degree_eq_natDegree (novelB_ne_zero u),natDegree_novelB hu]
  exact_mod_cast hu
theorem linIndep_novelB:LinearIndependent B32 fun u:Fin 16 ↦
    (⟨novelB u,novelB_mem u.isLt⟩:degreeLT B32 16):=by
  refine LinearIndependent.of_comp (degreeLT B32 16).subtype ?_
  exact linIndep_of_natDegree (fun u:Fin 16 ↦ novelB u) (fun u ↦ novelB_ne_zero u)
    (fun u ↦ natDegree_novelB u.isLt)
theorem finrank_degreeLT16:Module.finrank B32 (degreeLT B32 16)=16:=by
  rw [(degreeLTEquiv B32 16).finrank_eq,Module.finrank_fin_fun]
theorem mem_span_novelB : ∀ n:ℕ,n≤16 → ∀ p:B32[X],p.degree < (n:WithBot ℕ) →
    p∈Submodule.span B32 (Set.range fun u:Fin 16 ↦ novelB u):=by
  intro n
  induction n with
  | zero =>
    intro _ p hp
    have:p=0:=by
      rw [Nat.cast_zero] at hp
      exact Polynomial.degree_eq_bot.1 (WithBot.lt_coe_bot.1 hp |> fun h ↦ by simpa using hp)
    rw [this]; exact Submodule.zero_mem _
  | succ n ih =>
    intro hn p hp
    by_cases hlt:p.degree < n
    · exact ih (by omega) p hlt
    · have hp0:p≠0:=by rintro rfl; exact hlt (by simp)
      have hdeg:p.degree=n:=by
        have:p.degree≤n:=Order.le_of_lt_succ (by exact_mod_cast hp)
        exact le_antisymm this (not_lt.1 hlt)
      have hnd:(novelB n).degree=n:=by
        rw [degree_eq_natDegree (novelB_ne_zero n),natDegree_novelB (by omega)]
      set c:=p.leadingCoeff / (novelB n).leadingCoeff
      have hlc:(novelB n).leadingCoeff≠0:=leadingCoeff_ne_zero.2 (novelB_ne_zero n)
      have hc0:c≠0:=div_ne_zero (leadingCoeff_ne_zero.2 hp0) hlc
      have hq:(p - C c * novelB n).degree < n:=by
        have h1:(C c * novelB n).degree=p.degree:=by
          rw [degree_C_mul hc0,hnd,hdeg]
        have h2:(C c * novelB n).leadingCoeff=p.leadingCoeff:=by
          rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ hlc]
        rw [← hdeg]; exact degree_sub_lt_left h1.symm hp0 h2.symm
      have hmem:=ih (by omega) _ hq
      have hv:novelB n∈Submodule.span B32 (Set.range fun u:Fin 16 ↦ novelB u) :=
        Submodule.subset_span ⟨⟨n,by omega⟩,rfl⟩
      have:p=(p - C c * novelB n) + c • novelB n:=by rw [smul_eq_C_mul]; ring
      rw [this]
      exact Submodule.add_mem _ hmem (Submodule.smul_mem _ c hv)
theorem span_novelB : ⊤ ≤ Submodule.span B32 (Set.range fun u:Fin 16 ↦
    (⟨novelB u,novelB_mem u.isLt⟩:degreeLT B32 16)):=by
  rintro ⟨x,hx⟩ -
  have hx':=mem_span_novelB 16 le_rfl x (mem_degreeLT.1 hx)
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun B32).1 hx'
  refine (Submodule.mem_span_range_iff_exists_fun B32).2 ⟨c,Subtype.ext ?_⟩
  simp only [Submodule.coe_sum,Submodule.coe_smul,hc]
end NovelAux
section Split2
open Polynomial Lvm6.PQFields
noncomputable def basisNovel:Module.Basis (Fin 16) B32 (degreeLT B32 16) :=
  Module.Basis.mk linIndep_novelB span_novelB
noncomputable def splitD:PolyMultLevels.Split B32 B32 (Fin 16) 16 where
  sg:=W4B
  monic:=vanB_monic 4
  deg:=natDegree_vanB 4
  pos:=by norm_num
  b:=basisNovel
end Split2
section Fold
open Polynomial Lvm6.PQFields ProjQuotientTest
variable (b:Module.Basis (Fin 4) B32 E2)
def laneN (u:Fin 4→Bool):ℕ := ∑ i:Fin 4,if u i then 2 ^ (i:ℕ) else 0
noncomputable def cE:E2:=((cB 4:B32):E2)
noncomputable def zeta' (o:OutD):E2:=cE * o.ζ
noncomputable def y1 (o:OutD) (i:Row64):E2:=eqAt (o.rs.take 4) (laneN i.1) * b i.2
noncomputable def y2 (o:OutD) (u:Fin 16):E2:=eqAt ((o.rs.drop 4).take 4) u
open Classical in
noncomputable def gPre (z t:E2):B32[X]:=if h : ∃ G:B32[X],aeval z G=t then h.choose else 0
noncomputable def MuD (o:OutD) (i:Row64):B32[X]:=aeval W4B (gPre (zeta' o) (y1 b o i))
noncomputable def vD (o:OutD):FoldMod splitD (zeta' o) :=
  Ideal.Quotient.mk _ (∑ u:Fin 16,((basisNovel u:degreeLT B32 16):B32[X]) *
    aeval W4B (gPre (zeta' o) (o.V.getD u 0)))
noncomputable def PhiD (o:OutD) (p:B32[X]):E2 := ∑ u:Fin 16,y2 o u * aeval (zeta' o) (splitD.cmp p u)
def admD (o:OutD):Prop:=o.ζ.im≠0
/-- **The final claim on a fraction** (`∂'φ = 0` in `ℛ'`, crypto-notes `defect`): `(D, P)` is the lift along `b`
of a `B32`-vector `χ` with `Σ_i ψ'_i P_i = D·v'`, `ψ'_i = Mu_i`. -/
def ClFD (o:OutD) (D:E2[X]) (P:Tup E2 (0 + 4)):Prop :=
  ∃ χ:Vec B32 Row64,liftV b χ=(D,P) ∧
    defect (R:=FoldMod splitD (zeta' o)) (fun i ↦ Ideal.Quotient.mk _ (MuD b o i)) (vD o) χ=0
end Fold
section Num
open Lvm6.Params17BS
/-- `a·2^-p ≤ εIB` in `ℝ≥0∞` from `a·2^139 ≤ 2023·2^p` in `ℕ`. -/
theorem ennreal_le_εIB {a p:ℕ} (h:a * 2 ^ 139≤εIBU * 2 ^ p):(a:ℝ≥0∞) * 2⁻¹ ^ p≤εIB_enn:=by
  have hn:=ENNReal.coe_le_coe.mpr (nnreal_le_of h)
  simp only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.coe_natCast] at hn
  simpa [εIB_enn] using hn
theorem card_E2_enn:(Fintype.card E2:ℝ≥0∞)=2 ^ 128:=by rw [card_E2]; norm_num
theorem thrP_mul_div_card (T a:ℕ) :
    thrP T * ((a:ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞))=((a * T:ℕ):ℝ≥0∞) * 2⁻¹ ^ 192:=by
  rw [thrP_eq,card_E2_enn,div_eq_mul_inv,ENNReal.inv_pow,Nat.cast_mul,
    show (2:ℝ≥0∞)⁻¹ ^ 192=2⁻¹ ^ 64 * 2⁻¹ ^ 128 by rw [← pow_add]]
  ring
theorem round_esc_le:thrP (2 ^ 62) * ((2:ℕ) / (Fintype.card E2:ℝ≥0∞))≤εIB_enn:=by
  rw [thrP_mul_div_card]; exact ennreal_le_εIB (by norm_num)
theorem zeta_esc_le:thrP (2 ^ 59) * ((18:ℕ) / (Fintype.card E2:ℝ≥0∞))≤εIB_enn:=by
  rw [thrP_mul_div_card]; exact ennreal_le_εIB (by norm_num)
theorem query_esc_le:eTermθ (2 ^ 49) 9 (2 ^ 22) 696 0≤εIB_enn:=by
  have:eTermθ (2 ^ 49) 9 (2 ^ 22) 696 0=((695 ^ 9 * 2 ^ 49:ℕ):ℝ≥0∞) * 2⁻¹ ^ (64 + 198):=by
    rw [eTermθ,thrP_eq,div_eq_mul_inv,mul_pow,show 696 - 1 + 0=695 from rfl]
    simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
    rw [ENNReal.inv_pow,← pow_mul,pow_add]
    ring
  rw [this]; exact ennreal_le_εIB (Nat.le_of_ble_eq_true rfl)
end Num
section RowD
open ProjQuotientTest Lvm6.PQFields Polynomial
open scoped Classical
/-- **One-set twin of `namesAll_of_row`** (copied from CN-PI's `ProofsI`): `row_one_set` + `card_B32` +
`finrank_B32` ⇒ `NamesAll`. -/
theorem namesAll_of_row_one {ℓ w':ℕ} (b:Module.Basis (Fin 4) B32 E2) (𝒮:Short B32 E2 Row64 ℓ w')
    {ρ:Row} (O:Finset Row64) (h:ρ.Holds) (hQ:ρ.Q=2 ^ 32) (hn:2 ^ 22≤ρ.n) (hK:ρ.c=4)
    {a₀ a:ℕ} (hl:ρ.law = .one ℓ w' a₀) (hw:0 < w') (ha : ∀ l,(𝒮.A l).card=a) (h1:a₀≤a) :
    NamesAll b 𝒮 ρ O:=fun _ ↦
  row_one_set h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw
    ha h1
/-- **The deployed one-set row with `ε₁ = 2023·2^-139`**: CN-P1's `cnRowOne` with the sample target
`t₁ = (2023, 139)` in place of `(1, 128)` (at `(1, 128)` the sample group, `T = 2^64`, escapes `2^-128 > εIB`).
`n = 2^22`, `d = 255`, `Q = 2^32`, `s = 1`, `A = 512`, `c = 4`, `r₀ = 3`, `c' = 4`, `r = 209`, one set,
`ℓ = 80`, `w' = 16`; `εγ = 2^-125`, `εq = 2^-129`. -/
def rowD:Row :=
  ⟨4194304,255,32,1,696,4,3,4,193,.one 80 16 (2^128-2^65),.independent 4194304 11,(2023,139),(1,125),(1,129),
   (2935,150),(3757132090,157),1,387,411,409⟩
theorem rowD_check:rowD.check=true:=by decide +kernel
theorem rowD_holds:rowD.Holds:=Row.sound rowD_check
theorem rowD_114_rejected :
    (⟨4194304,255,32,1,696,4,3,4,193,.one 79 16 (2^128-2^65),.independent 4194304 11,(2023,139),(1,125),
      (1,129),(2935,150),(3757132090,157),1,387,411,409⟩:Row).check=false:=by decide +kernel
noncomputable def GensD:Finset E2:=univ.filter fun ξ:E2 ↦ ξ.im≠0
theorem mem_GensD {ξ:E2}:ξ∈GensD↔ξ.im≠0:=by
  rw [GensD,mem_filter]; exact and_iff_right (mem_univ _)
theorem card_GensD:GensD.card=2 ^ 128 - 2 ^ 64:=by
  rw [← card_gens_B32]
  congr 1
  ext ξ
  rw [mem_GensD,mem_filter,isGen_B32_iff]
  exact (and_iff_right (mem_univ _)).symm
theorem laneN_lt (u:Fin 4→Bool):laneN u < 16:=by
  unfold laneN
  have : ∀ i:Fin 4,(if u i then 2 ^ (i:ℕ) else 0)≤2 ^ (i:ℕ):=fun i ↦ by split_ifs <;> simp
  calc _ ≤ ∑ i:Fin 4,2 ^ (i:ℕ):=Finset.sum_le_sum fun i _ ↦ this i
    _ < 16:=by decide
theorem laneN_injective:Function.Injective laneN:=by
  intro u v h
  revert u v
  decide
noncomputable def shortD (b:Module.Basis (Fin 4) B32 E2):Short B32 E2 Row64 80 16 where
  A _:=GensD
  gen _ _ h:=(isGen_B32_iff _).2 (mem_GensD.1 h)
  ne _:=card_pos.1 (by rw [card_GensD]; norm_num)
  a i:=laneN i.1
  lt i:=laneN_lt i.1
  lam i:=b i.2
  ind t:=by
    have hinj:Function.Injective fun i:{i:Row64 // laneN i.1=t} ↦ i.1.2:=by
      intro i j e
      exact Subtype.ext (Prod.ext (laneN_injective (i.2.trans j.2.symm)) e)
    exact b.linearIndependent.comp _ hinj
theorem p17a_D (b:Module.Basis (Fin 4) B32 E2) (O:Finset Row64):NamesAll b (shortD b) rowD O :=
  namesAll_of_row_one b (shortD b) O rowD_holds rfl (by decide) rfl rfl (by norm_num) (fun _ ↦ card_GensD)
    (by norm_num)
end RowD
section NumRow
open ProjQuotientTest Lvm6.Params17BS
theorem eSmpT_ofReal (T k:ℕ) (q:ℝ) :
    eSmpT E2 T k (ENNReal.ofReal q * (Fintype.card E2:ℝ≥0∞) ^ (k + 1))=thrP T * ENNReal.ofReal q:=by
  rw [eSmpT,ENNReal.mul_div_cancel_right (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top (by simp))]
theorem ofReal_dy (m e:ℕ):ENNReal.ofReal (dy (m,e):ℝ)=(m:ℝ≥0∞) * 2⁻¹ ^ e:=by
  rw [dy]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,div_eq_mul_inv,ENNReal.inv_pow]
/-- **The sample group's escape** at `rowD` (`T = 2^64`, `N₁ = ε₁·|E2|^232`, `ε₁ = 2023·2^-139`) is `εIB`. -/
theorem smp_esc_le:eSmpT E2 (2 ^ 64) 159
    (ENNReal.ofReal (dy rowD.t₁) * (Fintype.card E2:ℝ≥0∞) ^ (159 + 1))≤εIB_enn:=by
  rw [eSmpT_ofReal,show rowD.t₁=(2023,139) from rfl,ofReal_dy,thrP_eq,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul]
theorem gam_esc_le:eSmpT E2 (2 ^ 60) 95
    (ENNReal.ofReal (dy rowD.tγ) * (Fintype.card E2:ℝ≥0∞) ^ (95 + 1))≤εIB_enn:=by
  rw [eSmpT_ofReal,show rowD.tγ=(1,125) from rfl,ofReal_dy,thrP_eq]
  have:((2 ^ 60:ℕ):ℝ≥0∞) * 2⁻¹ ^ 64 * ((1:ℕ) * 2⁻¹ ^ 125)=((2 ^ 60:ℕ):ℝ≥0∞) * 2⁻¹ ^ (64 + 125):=by
    rw [pow_add]; push_cast; ring
  rw [this]; exact ennreal_le_εIB (by norm_num)
theorem smp_esc_rowOne_gt:εIB_enn < eSmpT E2 (2 ^ 64) 159
    (ENNReal.ofReal (dy (1,128)) * (Fintype.card E2:ℝ≥0∞) ^ (159 + 1)):=by
  rw [eSmpT_ofReal,ofReal_dy,thrP_eq,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul,εIB_enn]
  have h:((1:ℕ):ℝ≥0∞) * 2⁻¹ ^ 128=(2048:ℝ≥0∞) * 2⁻¹ ^ 139:=by
    rw [show (139:ℕ)=11 + 128 from rfl,pow_add,← mul_assoc,
      show (2048:ℝ≥0∞)=2 ^ 11 by norm_num,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_pow,Nat.cast_one]
  rw [h]
  have h0:(2:ℝ≥0∞)⁻¹ ^ 139≠0:=by simp
  have ht:(2:ℝ≥0∞)⁻¹ ^ 139 ≠ ⊤ := by simp
  exact (ENNReal.mul_lt_mul_iff_left h0 ht).2 (by norm_num)
end NumRow
section Det
open VerifierProgram
variable {α β γ δ:Type}
inductive Shp (R:α→β→Prop):VerifierProgram α→VerifierProgram β→Prop
  | ret {a b}:R a b→Shp R (.ret a) (.ret b)
  | failL {q}:Shp R .fail q
  | failR {p}:Shp R p .fail
  | read {k k'}:(∀ x,Shp R (k x) (k' x))→Shp R (.read k) (.read k')
  | sample {k k'}:(∀ x,Shp R (k x) (k' x))→Shp R (.sample k) (.sample k')
  | grind {n k k'}:Shp R k k'→Shp R (.grind n k) (.grind n k')
  | commit {h w k k'}:Shp R k k'→Shp R (.commit h w k) (.commit h w k')
  | query {i ps k k'}:(∀ r,Shp R (k r) (k' r))→Shp R (.query i ps k) (.query i ps k')
theorem after_ret_cons {a:α} {e:Ev} {es:List Ev} {r:VerifierProgram α} :
    (VerifierProgram.ret a).after (e :: es)=some r→False:=by
  cases e <;> simp [after]
theorem after_fail {l:List Ev} {a:α}:(VerifierProgram.fail:VerifierProgram α).after l≠some (.ret a):=by
  cases l with
  | nil => simp [after]
  | cons e es => cases e <;> simp [after]
theorem Shp.unique {R:α→β→Prop} {p:VerifierProgram α} {q:VerifierProgram β} (hs:Shp R p q) :
    ∀ {l₁ l₂ r₁ r₂:List Ev} {a b},p.after l₁=some (.ret a)→q.after l₂=some (.ret b) →
      l₁ ++ r₁=l₂ ++ r₂→l₁=l₂∧R a b:=by
  induction hs with
  | ret hab =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 _
    cases l₁ with
    | cons e es => exact (after_ret_cons h1).elim
    | nil =>
      cases l₂ with
      | cons e es => exact (after_ret_cons h2).elim
      | nil => simp [after] at h1 h2; subst h1; subst h2; exact ⟨rfl,hab⟩
  | failL => intro _ _ _ _ _ _ h1; exact (after_fail h1).elim
  | failR => intro _ _ _ _ _ _ _ h2; exact (after_fail h2).elim
  | read _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after,reduceCtorEq] at h1 h2
        simp only [List.cons_append,List.cons.injEq,Ev.read.injEq] at he
        obtain ⟨rfl,he⟩:=he
        obtain ⟨h,hR⟩:=ih _ h1 h2 he
        exact ⟨by rw [h],hR⟩
  | sample _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after,reduceCtorEq] at h1 h2
        simp only [List.cons_append,List.cons.injEq,Ev.sample.injEq] at he
        obtain ⟨rfl,he⟩:=he
        obtain ⟨h,hR⟩:=ih _ h1 h2 he
        exact ⟨by rw [h],hR⟩
  | grind _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after,reduceCtorEq] at h1 h2
        rename_i b1 b2
        split_ifs at h1 h2 with hb1 hb2
        subst hb1; subst hb2
        simp only [List.cons_append,List.cons.injEq] at he
        obtain ⟨-,he⟩:=he
        obtain ⟨h,hR⟩:=ih h1 h2 he
        exact ⟨by rw [h],hR⟩
  | commit _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after,reduceCtorEq] at h1 h2
        split_ifs at h1 h2
        simp only [List.cons_append,List.cons.injEq] at he
        obtain ⟨he0,he⟩:=he
        obtain ⟨h,hR⟩:=ih h1 h2 he
        exact ⟨by rw [h,he0],hR⟩
  | query _ ih =>
    intro l₁ l₂ r₁ r₂ a b h1 h2 he
    cases l₁ with
    | nil => simp [after] at h1
    | cons e es =>
      cases l₂ with
      | nil => simp [after] at h2
      | cons e' es' =>
        cases e <;> cases e' <;> simp only [after,reduceCtorEq] at h1 h2
        simp only [List.cons_append,List.cons.injEq,Ev.query.injEq] at he
        obtain ⟨rfl,he⟩:=he
        obtain ⟨h,hR⟩:=ih _ h1 h2 he
        exact ⟨by rw [h],hR⟩
theorem Shp.refl (p:VerifierProgram α):Shp Eq p p:=by
  induction p with
  | ret a => exact .ret rfl
  | fail => exact .failL
  | read k ih => exact .read ih
  | sample k ih => exact .sample ih
  | grind b k ih => exact .grind ih
  | commit h w k ih => exact .commit ih
  | query i ps k ih => exact .query ih
theorem Shp.bind {R:α→β→Prop} {S:γ→δ→Prop} {p:VerifierProgram α} {q:VerifierProgram β}
    (hs:Shp R p q) {f:α→VerifierProgram γ} {g:β→VerifierProgram δ}
    (hf : ∀ a b,R a b→Shp S (f a) (g b)):Shp S (p >>= f) (q >>= g):=by
  induction hs with
  | ret hab => exact hf _ _ hab
  | failL => exact .failL
  | failR => exact .failR
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih
theorem Shp.require (c c':Prop) [Decidable c] [Decidable c'] :
    Shp (fun _ _ ↦ True) (VerifierProgram.require c) (VerifierProgram.require c'):=by
  unfold VerifierProgram.require
  split_ifs
  · exact .ret trivial
  · exact .failR
  · exact .failL
  · exact .failL
theorem shp_roundsD (k:ℕ) {st st':E2 × List E2} (h:st.2=st'.2) :
    Shp (fun x y ↦ x.2=y.2) (roundsD k st) (roundsD k st'):=by
  induction k generalizing st st' with
  | zero => exact .ret h
  | succ k ih =>
    refine Shp.bind (R:=fun x y ↦ x.2=y.2) ?_ fun a b hab ↦ ih hab
    refine Shp.bind (Shp.refl _) fun m m' hm ↦ ?_
    subst hm
    refine Shp.bind (Shp.refl _) fun r r' hr ↦ ?_
    subst hr
    exact .ret (by simp [h])
theorem shp_innerD (w w':Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ σ':E2) (s:Fin (159 + 1)→E2)
    (v:List E2):Shp Eq (innerD w σ s v) (innerD w' σ' s v):=by
  unfold innerD
  refine Shp.bind (R:=fun x y:E2 × List E2 ↦ x.2=y.2) (p:=roundsD 12 (σ,[]))
    (q:=roundsD 12 (σ',[])) (shp_roundsD 12 rfl) fun st st' hst ↦ ?_
  refine Shp.bind (Shp.refl _) fun h h' hh ↦ ?_
  subst hh
  refine Shp.bind (Shp.require _ _) fun _ _ _ ↦ ?_
  refine Shp.bind (Shp.refl _) fun z z' hz ↦ ?_
  subst hz
  refine Shp.bind (Shp.require _ _) fun _ _ _ ↦ ?_
  refine Shp.bind (Shp.refl _) fun V V' hV ↦ ?_
  subst hV
  refine Shp.bind (S:=Eq) (Shp.require _ _) fun _ _ _ ↦ ?_
  exact .ret (by rw [hst])
theorem runDet_of_shp {WI:Lvm6.Whir.WtIface E2} {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks)
    (h : ∀ w σ w' σ' s v,Shp Eq (V.inner w σ s v) (V.inner w' σ' s v)):RunDetPQ V:=by
  intro s v l w σ b γv rv w' σ' b' γv' rv' h1 h2
  obtain ⟨l₁,l₃,l₄,l₅,rfl,a1,a3,a4⟩:=h1
  obtain ⟨m₁,m₃,m₄,m₅,he,c1,c3,c4⟩:=h2
  obtain ⟨rfl,rfl⟩:=(h w σ w' σ' s v).unique a1 c1 he
  have he:=List.append_cancel_left he
  obtain ⟨rfl,rfl⟩:=(Shp.refl _).unique a3 c3 he
  have he:=List.append_cancel_left he
  obtain ⟨rfl,rfl⟩:=(Shp.refl _).unique a4 c4 he
  exact ⟨rfl,rfl,rfl⟩
end Det
end Lvm6.Whir.PQ.CNPD
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.Int.Fmt
open Lvm6 Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Subfield32.Deployed
open Lvm6.Whir.PQ.Int.Top Lvm6.Whir.PQ.CNPD
def rndOpsD:List Op:=[.rd,.rd] ++ (.rd :: List.replicate (0 + 1) .smp)
def innerOpsD:List Op :=
  (List.replicate 12 rndOpsD).flatten ++ (List.replicate 16 .rd ++ ((.rd :: List.replicate (0 + 1) .smp) ++
    List.replicate 15 .rd))
def tailOpsPQ (nh ht wd ks na kq i:ℕ):List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate (ks + 1) .smp) ++ ([] ++
    (List.replicate na .rd ++ ([.smp] ++ (((.rd :: List.replicate (kq + 1 + 1) .smp) ++ ([.opn i] ++ [])) ++
      ([.rd] ++ ([] ++ [])))))))))
def termOpsPQ (kg nr kq i:ℕ):List Op :=
  (.rd :: List.replicate (kg + 1) .smp) ++ (List.replicate nr .rd ++ ([.smp] ++
    ((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ []))))
def opsOpenPQ:List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps2 6 22 32 15 5 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailOpsPQ 4 22 32 159 80 4 1 ++
  (innerOpsD ++ termOpsPQ 95 128 1 2))))
theorem opsOpenPQ_eq:opsOf (levsB P17B) (openPartB P17B)=opsOpenPQ:=by decide +kernel
theorem follows_roundD (st:E2 × List E2):Follows (roundD st) rndOpsD:=by
  unfold roundD rndOpsD
  exact Follows.bind' (follows_readFs 2) fun _ ↦ Follows.bind' (o₂:=[]) (follows_grpT _ _) fun _ ↦ rfl
theorem follows_roundsD : ∀ (k:ℕ) (st:E2 × List E2),Follows (roundsD k st) (List.replicate k rndOpsD).flatten
  | 0,_ => rfl
  | k + 1,st => by
    rw [List.replicate_succ,List.flatten_cons]
    exact Follows.bind' (follows_roundD st) fun st' ↦ follows_roundsD k st'
theorem follows_innerD (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ:E2) (s:Fin (159 + 1)→E2) (v:List E2) :
    Follows (innerD w σ s v) innerOpsD:=by
  unfold innerD innerOpsD
  exact Follows.bind' (follows_roundsD 12 _) fun _ ↦ Follows.bind' (follows_readFs 16) fun _ ↦
    Follows.bind' (o₁:=[]) (follows_require _) fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
    Follows.bind' (o₁:=[]) (follows_require _) fun _ ↦ Follows.bind' (o₂:=[]) (follows_readFs 15) fun _ ↦
    Follows.bind' (o₁:=[]) (o₂:=[]) (follows_require _) fun _ ↦ rfl
theorem follows_tailPQ {n n' m':ℕ} (L:TailIface E2 n n' m') (ks na ht wd i Ts TQ:ℕ)
    (ok:(Fin (ks + 1)→E2)→Bool) (vals) :
    Follows (tailPQ L chalE2T ks na ht wd i Ts TQ ok vals) (tailOpsPQ L.nh ht wd ks na L.kq i):=by
  unfold tailPQ tailOpsPQ
  exact Follows.bind' (follows_readFs _) fun _ ↦ Follows.bind' ⟨rfl,rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (follows_readFs _) fun _ ↦
        Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦
        Follows.bind' (Follows.bind' (follows_grpT _ _) fun _ ↦ Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦ rfl) fun _ ↦
          Follows.bind' follows_readF fun _ ↦ Follows.bind' (follows_require _) fun _ ↦ rfl
theorem follows_termPQ {n ℓ ks:ℕ} (V:FinPQ Lvm6.Subfield32.Deployed.WtE n ℓ ks) (s:Fin (ks + 1)→E2) (v:List E2) (b:V.β) :
    Follows (termPQ chalE2T V s v b) (termOpsPQ V.N.kg V.N.nr V.kq V.i):=by
  unfold termPQ termOpsPQ
  exact Follows.bind' (follows_grpT _ _) fun _ ↦ Follows.bind' (follows_readFs _) fun _ ↦
    Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_grpT _ _) fun _ ↦
      Follows.bind' (o₁:=[Op.opn V.i])
        (show Follows (VerifierProgram.queryOpenings V.i _) [Op.opn V.i] from ⟨rfl,fun _ ↦ rfl⟩)
        fun _ ↦ follows_ite (fun _ ↦ rfl) (fun _ ↦ trivial)
structure FmtPQ {n'' ℓ'' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks):Prop where
  nh:M1.L.nh=4
  ht:M1.ht=22
  wd:M1.wd=32
  i1:M1.i=1
  ks:ks=159
  na:V2.N.na=80
  kq1:M1.L.kq=4
  kg:V2.N.kg=95
  nr:V2.N.nr=128
  kq2:V2.kq=1
  i2:V2.i=2
  inner : ∀ w σ s v,Follows (V2.inner w σ s v) innerOpsD
theorem follows_last2 {n'' ℓ'' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (hf:FmtPQ M1 V2) (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ:E2) :
    Follows (ladPQP Lvm6.Subfield32.Deployed.WtE chalE2T (.last2 M1 V2) w σ) ((List.replicate 4 roundOps).flatten ++
      (tailOpsPQ 4 22 32 159 80 4 1 ++ (innerOpsD ++ termOpsPQ 95 128 1 2))):=by
  obtain ⟨hnh,hht,hwd,hi1,rfl,hna,hkq1,hkg,hnr,hkq2,hi2,hin⟩:=hf
  rw [show tailOpsPQ 4 22 32 159 80 4 1=tailOpsPQ M1.L.nh M1.ht M1.wd 159 V2.N.na M1.L.kq M1.i by
      rw [hnh,hht,hwd,hna,hkq1,hi1],
    show termOpsPQ 95 128 1 2=termOpsPQ V2.N.kg V2.N.nr V2.kq V2.i by rw [hkg,hnr,hkq2,hi2]]
  rw [ladPQP]
  exact Follows.bind' (follows_roundsPT M1.Tf 4) fun rs ↦ Follows.bind' (follows_tailPQ _ _ _ _ _ _ _ _ _ _)
    fun o ↦ Follows.bind' (hin _ _ _ _) fun b ↦ follows_termPQ V2 _ _ b
theorem follows_whirPQ {n'' ℓ'' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (hf:FmtPQ M1 V2) (cl:StackClaim6) :
    Follows (whirPQ (ladPQD M1 V2) cl) (opsOf (levsB P17B) (openPartB P17B)):=by
  rw [opsOpenPQ_eq]
  unfold whirPQ ladPQD
  rw [ladPQP]
  exact Follows.bind' (follows_roundsPT Lvm6.Subfield32.XB.midB0.Tf 6) fun _ ↦
    Follows.bind' (follows_tailP2 _ _ _ _ _ _ _) fun _ ↦ follows_last2 M1 V2 hf _ _
theorem follows_P₂PQ {n'' ℓ'' ks:ℕ} (M1:MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks) (V2:FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (hf:FmtPQ M1 V2) (x:List UInt8) :
    Follows (P₂PQ M1 V2 x) (opsOf (levsB P17B) (sched6B P17B)):=by
  rw [Lvm6.KBB.Four.scheduleParts]
  unfold P₂PQ Lvm6.KBB.Four.progW Lvm6.KBB.Four.restW
  exact Follows.bind' (Ty.fp_e2Read.follows) fun _ ↦ Follows.bind' Lvm6.KBB.Four.commitB_follows fun c ↦
    Follows.bind' (Lvm6.KBB.Four.phaseFollows _ _ _ _) fun o ↦
    Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl ↦ follows_whirPQ M1 V2 hf cl
end Lvm6.Whir.PQ.Int.Fmt
end
section
/-!
# H-PQ2 integration (CN-INT): P19's escape fields at the deployed sample `rowD`
The escape fields of `MidOKPQ` (sample group, `heS`/`heST`) and `FinOKPQ` (projection `heγ`/`heγT`, query group
`heq`/`heqT`) at the deployed parameters, from CN-PD's `smp_esc_le`, `gam_esc_le`, `query_esc_le` (`ProofsD`) at
`rowD` (`ε₁ = 2023·2^-139`, `εγ = 2^-125`): what remains of these fields for the deployed `M1`, `V2` is that they
carry these thresholds, counts and named-array bounds.
-/
set_option autoImplicit false
namespace Lvm6.Whir.PQ.Int
open Lvm6.Whir Lvm6.Whir.PQ LeanVM.Parameters ProjQuotientTest
open scoped ENNReal
theorem midSmp_D {WI:WtIface E2} {h ℓ n' ℓ':ℕ} (M:MidLvPQ WI (2 ^ h) ℓ n' ℓ' 159) (V:FinPQ WI n' ℓ' 159)
    (hTs:M.Ts=2 ^ 64)
    (hN:V.N.N₁=ENNReal.ofReal (dy CNPD.rowD.t₁) * (Fintype.card E2:ℝ≥0∞) ^ (159 + 1)) :
    eSmpT E2 M.Ts 159 V.N.N₁ < 1∧eSmpT E2 M.Ts 159 V.N.N₁≤Lvm6.Params17BS.εIB_enn:=by
  rw [hTs,hN]
  exact ⟨lt_of_le_of_lt CNPD.smp_esc_le Lvm6.Params17BS.εIB_lt_one,CNPD.smp_esc_le⟩
theorem finGam_D {WI:WtIface E2} {n ℓ ks:ℕ} (V:FinPQ WI n ℓ ks) (hT:V.Tγ=2 ^ 60) (hk:V.N.kg=95)
    (hN:V.N.Nγ=ENNReal.ofReal (dy CNPD.rowD.tγ) * (Fintype.card E2:ℝ≥0∞) ^ (95 + 1)) :
    eSmpT E2 V.Tγ V.N.kg V.N.Nγ < 1∧eSmpT E2 V.Tγ V.N.kg V.N.Nγ≤Lvm6.Params17BS.εIB_enn:=by
  rw [hT,hk,hN]
  exact ⟨lt_of_le_of_lt CNPD.gam_esc_le Lvm6.Params17BS.εIB_lt_one,CNPD.gam_esc_le⟩
theorem finQry_D {WI:WtIface E2} {ℓ ks:ℕ} (V:FinPQ WI (2 ^ 22) ℓ ks) (hT:V.Tq=2 ^ 49) (ht:V.t=9)
    (hΘ:V.N.Θ=696) :
    eTermθ V.Tq V.t (2 ^ 22) V.N.Θ 0 < 1∧eTermθ V.Tq V.t (2 ^ 22) V.N.Θ 0≤Lvm6.Params17BS.εIB_enn:=by
  rw [hT,ht,hΘ]
  exact ⟨lt_of_le_of_lt CNPD.query_esc_le Lvm6.Params17BS.εIB_lt_one,CNPD.query_esc_le⟩
end Lvm6.Whir.PQ.Int
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ
open Polynomial Finset
section P2
variable {F:Type} [Field F]
theorem readT_monic_rep {m:ℕ} (D f:F[X]) (P:Lvm6.Whir.Tup F m) (hD:D.Monic)
    (hfD:(f * D).Monic):readT (f * D) (fun u ↦ f * P u)=readT D P:=by
  funext u
  simp only [readT]
  have hf:f≠0:=by rintro rfl; simp at hfD
  refine (div_modByMonic_unique (P u /ₘ D) (f * (P u %ₘ D)) hfD ⟨?_,?_⟩).1
  · conv_rhs => rw [← modByMonic_add_div (P u) D]
    ring
  · rw [degree_mul,degree_mul]
    by_cases hr:P u %ₘ D=0
    · rw [hr,degree_zero,WithBot.add_bot]
      exact WithBot.bot_lt_iff_ne_bot.2 (by
        rw [← degree_mul]; exact degree_ne_bot.2 hfD.ne_zero)
    · have:=degree_modByMonic_lt (P u) hD
      have hfb:f.degree ≠ ⊥ := degree_ne_bot.2 hf
      obtain ⟨a,ha⟩:=WithBot.ne_bot_iff_exists.1 hfb
      rw [← ha]
      exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) this
theorem readT_of_isMul {m:ℕ} {χ:F[X] × Lvm6.Whir.Tup F m} {D:F[X]} {P:Lvm6.Whir.Tup F m}
    (h:IsMul χ D P) (hD:D.Monic) (hχ:χ.1.Monic):readT χ.1 χ.2=readT D P:=by
  obtain ⟨f,rfl⟩:=h
  exact readT_monic_rep D f P hD hχ
end P2
section P16
open Lvm6.PQFields
private theorem sum_divByMonic_map {B E:Type} [Field B] [Field E] (φ:B →+* E) {ι:Type} (s:Finset ι)
    (c:ι→E) (p:ι→B[X]) {D:B[X]} (hD:D.Monic) :
    (∑ t∈s,C (c t) * (p t).map φ) /ₘ D.map φ = ∑ t∈s,C (c t) * ((p t /ₘ D).map φ):=by
  refine (div_modByMonic_unique _ (∑ t∈s,C (c t) * ((p t %ₘ D).map φ)) (hD.map φ) ⟨?_,?_⟩).1
  · rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    conv_rhs => rw [← modByMonic_add_div (p t) D]
    rw [Polynomial.map_add,Polynomial.map_mul]
    ring
  · rw [degree_map]
    have hbot:(⊥ : WithBot ℕ) < D.degree:=WithBot.bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hD.ne_zero)
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff hbot).2 fun t _ ↦ ?_)
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left degree_C_le _) ?_
    rw [zero_add,degree_map]
    exact degree_modByMonic_lt _ hD
/-- **P16.** The pin crossing from crypto-notes' `B32` side to the `E2` lanes. -/
theorem p16:BridgePin:=by
  intro m b g S D P dc r₀ hD hfit hbd
  refine ⟨⟨hD.map _,fun x hxS u ↦ ?_⟩,⟨natDegree_map_le.trans hbd.1,fun u ↦ ?_⟩,?_⟩
  · rw [domE_eq_domB 22 (by norm_num),eval_map,eval₂_at_apply,liftT,eval_finsetSum]
    conv_lhs => rw [leaf_eq_sum b g u x]
    rw [mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [eval_mul,eval_C,eval_map,eval₂_at_apply,← hfit x hxS (u,t)]
    simp only [rereadU,Algebra.smul_def,map_mul]
    ring
  · exact natDegree_sum_le_of_forall_le _ _ fun t _ ↦
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hbd.2 (u,t)))
  · funext u
    exact sum_divByMonic_map _ _ _ _ hD
end P16
namespace P17a
open ProjQuotientTest Lvm6.PQFields LeanVM.Parameters
open scoped Classical
def rowPQ:Row :=
  ⟨4194304,255,32,1,512,4,3,4,209,.unpacked 110 64 (110*2^121) (2^(121*110)),.independent 4194304 10,(1,128),(1,125),
   (1,129),(27955209,150),(17981240,157),1,419,257,257⟩
theorem rowPQ_check:rowPQ.check=true:=by decide +kernel
theorem rowPQ_holds:rowPQ.Holds:=Row.sound rowPQ_check
theorem rowPQ_109_rejected :
    (⟨4194304,255,32,1,512,4,3,4,209,.unpacked 109 64 (109*2^121) (2^(121*109)),.independent 4194304 10,(1,128),
      (1,125),(1,129),(27955209,150),(17981240,157),1,419,257,257⟩:Row).check=false:=by decide +kernel
@[irreducible] noncomputable def Gens:Finset E2:=univ.filter fun ξ:E2 ↦ PolyMultLevels.IsGenerator B32 ξ
theorem mem_Gens {ξ:E2}:ξ∈Gens↔PolyMultLevels.IsGenerator B32 ξ:=by
  rw [Gens,mem_filter]; exact and_iff_right (mem_univ _)
theorem card_Gens:Gens.card=2 ^ 128 - 2 ^ 64:=by
  rw [← card_gens_B32,Gens]; rfl
theorem natDegree_minpoly_of_gen {ξ:E2} (h:PolyMultLevels.IsGenerator B32 ξ) :
    (minpoly B32 ξ).natDegree=4:=by
  have hx:IsIntegral B32 ξ:=IsIntegral.of_finite B32 ξ
  have:=IntermediateField.adjoin.finrank hx
  rw [show IntermediateField.adjoin B32 {ξ} = ⊤ from h,IntermediateField.finrank_top',finrank_B32] at this
  exact this.symm
theorem gen_of_natDegree {ξ:E2} (h:(minpoly B32 ξ).natDegree=4):PolyMultLevels.IsGenerator B32 ξ:=by
  have hx:IsIntegral B32 ξ:=IsIntegral.of_finite B32 ξ
  refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
  rw [IntermediateField.adjoin.finrank hx,IntermediateField.finrank_top',finrank_B32,h]
@[irreducible] noncomputable def fib (p:Polynomial B32):Finset E2 :=
  Gens.filter fun ξ ↦ minpoly B32 ξ=p
theorem mem_fib {p:Polynomial B32} {ξ:E2} :
    ξ∈fib p↔PolyMultLevels.IsGenerator B32 ξ∧minpoly B32 ξ=p:=by
  rw [fib,mem_filter,mem_Gens]
theorem card_fib {ξ:E2} (h:PolyMultLevels.IsGenerator B32 ξ):(fib (minpoly B32 ξ)).card=4:=by
  have hx:IsIntegral B32 ξ:=IsIntegral.of_finite B32 ξ
  set p:=minpoly B32 ξ with hp
  have e:fib p=(p.rootSet E2).toFinset:=by
    ext ξ'
    rw [mem_fib,Set.mem_toFinset,mem_rootSet]
    constructor
    · rintro ⟨-,h'⟩
      exact ⟨minpoly.ne_zero hx,h' ▸ minpoly.aeval B32 ξ'⟩
    · rintro ⟨-,h'⟩
      have hq:p=minpoly B32 ξ' :=
        minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) h' (minpoly.monic hx)
      exact ⟨gen_of_natDegree (hq ▸ natDegree_minpoly_of_gen h),hq.symm⟩
  rw [e,Set.toFinset_card]
  rw [← natDegree_minpoly_of_gen h]
  convert card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable B32 ξ)
    (Normal.splits inferInstance ξ)
@[irreducible] noncomputable def Pols:Finset (Polynomial B32):=Gens.image (minpoly B32)
theorem mem_Pols {p:Polynomial B32}:p∈Pols ↔ ∃ ξ:E2,PolyMultLevels.IsGenerator B32 ξ∧minpoly B32 ξ=p:=by
  rw [Pols,mem_image]; simp only [mem_Gens]
theorem card_fib_of_mem {p:Polynomial B32} (hp:p∈Pols):(fib p).card=4:=by
  obtain ⟨ξ,hξ,rfl⟩:=mem_Pols.1 hp
  exact card_fib hξ
theorem card_Pols:4 * Pols.card=2 ^ 128 - 2 ^ 64:=by
  have h:=card_eq_sum_card_image (minpoly B32) Gens
  rw [card_Gens,← Pols] at h
  rw [h,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← card_fib_of_mem hp,fib]
theorem card_Pols_ge:110 * 2 ^ 119≤Pols.card:=by
  have:=card_Pols
  omega
noncomputable def slot:Fin 110 × Fin (2 ^ 119) ↪ Pols :=
  (Function.Embedding.nonempty_of_card_le (by simpa using card_Pols_ge)).some
@[irreducible] noncomputable def Acl (l:Fin 110):Finset E2:=univ.biUnion fun k ↦ fib (slot (l,k))
theorem mem_Acl {l:Fin 110} {ξ:E2}:ξ∈Acl l ↔ ∃ k,ξ∈fib (slot (l,k)):=by
  unfold Acl
  rw [mem_biUnion]
  exact ⟨fun ⟨k,_,h⟩ ↦ ⟨k,h⟩,fun ⟨k,h⟩ ↦ ⟨k,mem_univ _,h⟩⟩
theorem card_Acl (l:Fin 110):(Acl l).card=2 ^ 121:=by
  unfold Acl
  rw [card_biUnion]
  · have : ∀ k,(fib (slot (l,k))).card=4:=fun k ↦ card_fib_of_mem (slot (l,k)).2
    simp only [this,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    norm_num
  · intro k _ k' _ hk
    refine disjoint_left.2 fun ξ h h' ↦ hk ?_
    have e:=(mem_fib.1 h).2.symm.trans (mem_fib.1 h').2
    exact congrArg Prod.snd (slot.injective (Subtype.ext e))
theorem card_Row64:Fintype.card Row64=64:=by
  simp only [Row64,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  norm_num
noncomputable def eRow:Row64 ≃ Fin 64:=Fintype.equivFinOfCardEq card_Row64
noncomputable def shortPQ:Short B32 E2 Row64 110 64 where
  A:=Acl
  gen l ξ h:=by
    obtain ⟨k,hk⟩:=mem_Acl.1 h
    exact (mem_fib.1 hk).1
  ne l:=card_pos.1 (by rw [card_Acl]; positivity)
  a i:=eRow i
  lt i:=(eRow i).isLt
  lam _:=1
  ind t:=by
    have:Subsingleton {i:Row64 // (eRow i:ℕ)=t} :=
      ⟨fun i j ↦ Subtype.ext (eRow.injective (Fin.ext (i.2.trans j.2.symm)))⟩
    rcases isEmpty_or_nonempty {i:Row64 // (eRow i:ℕ)=t} with h | h
    · exact linearIndependent_empty_type
    · obtain ⟨i⟩:=h
      exact LinearIndependent.of_subsingleton i one_ne_zero
theorem shortPQ_classes:shortPQ.Classes:=by
  intro l l' hl ξ hξ ξ' hξ' e
  obtain ⟨k,hk⟩:=mem_Acl.1 (show ξ∈Acl l from hξ)
  obtain ⟨k',hk'⟩:=mem_Acl.1 (show ξ'∈Acl l' from hξ')
  have e':=(mem_fib.1 hk).2.symm.trans (e.trans (mem_fib.1 hk').2)
  exact hl (congrArg Prod.fst (slot.injective (Subtype.ext e')))
theorem shortPQ_unpacked:shortPQ.Unpacked:=fun _ _ h ↦ eRow.injective (Fin.ext h)
theorem shortPQ_sum : ∑ l,(shortPQ.A l).card≤110 * 2 ^ 121:=by
  simp [shortPQ,card_Acl]
theorem shortPQ_prod:2 ^ (121 * 110) ≤ ∏ l,(shortPQ.A l).card:=by
  simp only [shortPQ,card_Acl,prod_const,card_univ,Fintype.card_fin,← pow_mul]
  exact le_rfl
end P17a
open P17a Lvm6.PQFields LeanVM.Parameters in
theorem p17a (b:Module.Basis (Fin 4) B32 E2) (O:Finset Row64):NamesAll b shortPQ rowPQ O :=
  namesAll_of_row b shortPQ O rowPQ_holds rfl (by decide) rfl rfl (by norm_num) shortPQ_classes
    shortPQ_unpacked shortPQ_sum shortPQ_prod
end Lvm6.Whir.PQ
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ
open Polynomial Finset
namespace P17aOne
open ProjQuotientTest Lvm6.PQFields LeanVM.Parameters
open scoped Classical
theorem namesAll_of_row_one {ℓ w':ℕ} (b:Module.Basis (Fin 4) B32 E2) (𝒮:Short B32 E2 Row64 ℓ w')
    {ρ:Row} (O:Finset Row64) (h:ρ.Holds) (hQ:ρ.Q=2 ^ 32) (hn:2 ^ 22≤ρ.n) (hK:ρ.c=4)
    {a₀ a:ℕ} (hl:ρ.law = .one ℓ w' a₀) (hw:0 < w') (ha : ∀ l,(𝒮.A l).card=a) (h1:a₀≤a) :
    NamesAll b 𝒮 ρ O:=fun _ ↦
  row_one_set h (by rw [hQ]; convert card_B32) (by simpa using hn) O (by rw [hK]; exact finrank_B32) 𝒮 hl hw
    ha h1
def rowOne:Row :=
  ⟨4194304,255,32,1,512,4,3,4,209,.one 116 16 (2^128-2^65),.independent 4194304 10,(1,128),(1,125),(1,129),
   (27955209,150),(17981240,157),1,419,257,257⟩
theorem rowOne_check:rowOne.check=true:=by decide +kernel
theorem rowOne_holds:rowOne.Holds:=Row.sound rowOne_check
theorem rowOne_114_rejected :
    (⟨4194304,255,32,1,512,4,3,4,209,.one 114 16 (2^128-2^65),.independent 4194304 10,(1,128),(1,125),(1,129),
      (27955209,150),(17981240,157),1,419,257,257⟩:Row).check=false:=by decide +kernel
@[irreducible] noncomputable def GensIm:Finset E2:=univ.filter fun ξ:E2 ↦ ξ.im≠0
theorem mem_GensIm {ξ:E2}:ξ∈GensIm↔ξ.im≠0:=by
  rw [GensIm,mem_filter]; exact and_iff_right (mem_univ _)
theorem gen_of_mem_GensIm {ξ:E2} (h:ξ∈GensIm):PolyMultLevels.IsGenerator B32 ξ :=
  (isGen_B32_iff ξ).2 (mem_GensIm.1 h)
theorem card_GensIm:GensIm.card=2 ^ 128 - 2 ^ 64:=by
  rw [← card_gens_B32]
  congr 1
  ext ξ
  rw [mem_GensIm,mem_filter,isGen_B32_iff]
  exact (and_iff_right (mem_univ _)).symm
noncomputable def eLane:(Fin (0 + 4)→Bool) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by simp)
noncomputable def shortOne (b:Module.Basis (Fin 4) B32 E2):Short B32 E2 Row64 116 16 where
  A _:=GensIm
  gen _ _ h:=gen_of_mem_GensIm h
  ne _:=card_pos.1 (by rw [card_GensIm]; norm_num)
  a i:=eLane i.1
  lt i:=(eLane i.1).isLt
  lam i:=b i.2
  ind t:=by
    have hinj:Function.Injective fun i:{i:Row64 // (eLane i.1:ℕ)=t} ↦ i.1.2:=by
      intro i j e
      refine Subtype.ext (Prod.ext (eLane.injective (Fin.ext (i.2.trans j.2.symm))) e)
    exact b.linearIndependent.comp _ hinj
theorem shortOne_card (b:Module.Basis (Fin 4) B32 E2) (l:Fin 116) :
    ((shortOne b).A l).card=2 ^ 128 - 2 ^ 64:=card_GensIm
theorem shortOne_A (b:Module.Basis (Fin 4) B32 E2) (l:Fin 116) (ξ:E2) :
    ξ∈(shortOne b).A l↔ξ.im≠0:=mem_GensIm
theorem shortOne_not_classes (b:Module.Basis (Fin 4) B32 E2) : ¬ (shortOne b).Classes:=by
  intro h
  obtain ⟨ξ,hξ⟩:=(shortOne b).ne 0
  exact h 0 1 (by decide) ξ hξ ξ hξ rfl
end P17aOne
open P17aOne Lvm6.PQFields LeanVM.Parameters in
theorem p17a_one (b:Module.Basis (Fin 4) B32 E2) (O:Finset Row64):NamesAll b (shortOne b) rowOne O :=
  namesAll_of_row_one b (shortOne b) O rowOne_holds rfl (by decide) rfl rfl (by norm_num) (shortOne_card b)
    (by norm_num)
namespace P18
open ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram
open scoped Classical ENNReal
variable {I W:Type} [Fintype I] [Fintype W] {μ d r₀ e:ℕ} (σ:PolyMultLevels.Split B32 B32 I μ)
noncomputable def bfBad {φ:Vec B32 W} (hD:φ.1.Monic) (h:E2[X]) (y:W × I→E2[X]):Finset E2 :=
  univ.filter fun ζ:E2 ↦ ζ.im≠0∧(Psi σ hD h y).eval ζ=0
theorem card_bfBad_le {φ:Vec B32 W} (hD:φ.1.Monic) (hn:nrm d φ≤r₀) {h:E2[X]}
    {y:W × I→E2[X]} (hy : ∀ j,(y j).natDegree≤e) (hΨ:Psi σ hD h y≠0) :
    (bfBad σ hD h y).card≤r₀ + max h.natDegree (e + d / μ):=by
  have hE:=block_fold_error (σ:=σ) hD hn hy hΨ P17aOne.GensIm
  have hpos:(0:ℝ) < (P17aOne.GensIm.card:ℝ):=by
    rw [P17aOne.card_GensIm]; norm_num
  rw [PolyMultLevels.Pr,Fintype.card_coe,Module.finrank_self,one_mul,
    div_le_div_iff_of_pos_right hpos] at hE
  have e1:(univ.filter fun ζ:P17aOne.GensIm ↦ (Psi σ hD h y).eval ζ.1=0).card =
      (bfBad σ hD h y).card:=by
    refine Finset.card_bij (fun ζ _ ↦ ζ.1) (fun ζ hζ ↦ ?_) (fun _ _ _ _ e ↦ Subtype.ext e) (fun ζ hζ ↦ ?_)
    · simp only [mem_filter,mem_univ,true_and] at hζ
      simp only [bfBad,mem_filter,mem_univ,true_and]
      exact ⟨P17aOne.mem_GensIm.1 ζ.2,hζ⟩
    · simp only [bfBad,mem_filter,mem_univ,true_and] at hζ
      exact ⟨⟨ζ,P17aOne.mem_GensIm.2 hζ.1⟩,by simp [hζ.2],rfl⟩
  have hE':((univ.filter fun ζ:P17aOne.GensIm ↦ (Psi σ hD h y).eval ζ.1=0).card:ℝ) ≤
      ((r₀ + max h.natDegree (e + d / μ):ℕ):ℝ):=by convert hE
  rw [← e1]
  exact_mod_cast hE'
theorem grpTE_bf_le (T:ℕ) {φ:Vec B32 W} (hD:φ.1.Monic) (hn:nrm d φ≤r₀) {h:E2[X]}
    {y:W × I→E2[X]} (hy : ∀ j,(y j).natDegree≤e) (hΨ:Psi σ hD h y≠0) :
    grpTE E2 T 0 (fun u ↦ ¬ ((u 0).im≠0→(Psi σ hD h y).eval (u 0)≠0)) ≤
      thrP T * (((r₀ + max h.natDegree (e + d / μ):ℕ):ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞)):=by
  rw [grpTE,pow_one]
  gcongr
  have:(univ.filter fun u:Fin (0 + 1)→E2 ↦ ¬ ((u 0).im≠0→(Psi σ hD h y).eval (u 0)≠0)).card =
      (bfBad σ hD h y).card:=by
    refine Finset.card_bij (fun u _ ↦ u 0) (fun u hu ↦ ?_) (fun u _ u' _ e ↦ ?_) (fun ζ hζ ↦ ?_)
    · simp only [mem_filter,mem_univ,true_and,not_imp,not_not] at hu
      simp only [bfBad,mem_filter,mem_univ,true_and]
      exact hu
    · funext i
      have:i=0:=Fin.ext (by omega)
      rw [this]; exact e
    · simp only [bfBad,mem_filter,mem_univ,true_and] at hζ
      exact ⟨fun _ ↦ ζ,by simpa using hζ,rfl⟩
  calc _=(bfBad σ hD h y).card:=by convert this
    _≤_:=card_bfBad_le σ hD hn hy hΨ
noncomputable def bfGrpSpec (T:ℕ) (hT:T≤2 ^ 64) (Inv:List (ℕ × ℕ × Word)→Prop)
    (φ:List (ℕ × ℕ × Word)→Vec B32 W) (hD : ∀ cs,(φ cs).1.Monic) (h:List (ℕ × ℕ × Word)→E2[X])
    (y:List (ℕ × ℕ × Word)→W × I→E2[X]) (k:ℕ)
    (hgood : ∀ cs,Inv cs→nrm d (φ cs)≤r₀∧(∀ j,(y cs j).natDegree≤e) ∧
      Psi σ (hD cs) (h cs) (y cs)≠0∧r₀ + max (h cs).natDegree (e + d / μ)≤k)
    (he:thrP T * ((k:ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞)) < 1) :
    Spec (chalE2T.grpT T 0) (fun h₀ ↦ Inv (commits h₀))
      (fun v h₀ ↦ (gv (k:=1) v 0).im≠0 →
        (Psi σ (hD (commits h₀)) (h (commits h₀)) (y (commits h₀))).eval (gv (k:=1) v 0)≠0)
      (thrP T * ((k:ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞))) 0 0 :=
  chalE2T.grpSpecT T 0 hT Inv (fun u cs ↦ (u 0).im≠0→(Psi σ (hD cs) (h cs) (y cs)).eval (u 0)≠0) _ he
    fun cs hI ↦ by
      obtain ⟨hn,hy,hΨ,hk⟩:=hgood cs hI
      refine (grpTE_bf_le σ T (hD cs) hn hy hΨ).trans ?_
      gcongr
theorem bf_defect_ne {y:W × I→E2[X]} {Φ:B32[X]→E2} {Mu:W→B32[X]} {ζ:E2}
    (hF:Folding σ ζ y Φ Mu) {φ:Vec B32 W} (hD:φ.1.Monic) {h:E2[X]} (hΨ:(Psi σ hD h y).eval ζ≠0)
    {g:B32[X]} (hg:Φ g=h.eval ζ) :
    defect (R:=FoldMod σ ζ) (fun i ↦ Ideal.Quotient.mk _ (Mu i)) (Ideal.Quotient.mk _ g) φ≠0 :=
  block_fold_defect (σ:=σ) hF hD hΨ hg
theorem bf_gap {ζ:E2} (hζ:ζ.im≠0):Gap B32 (FoldMod σ ζ) 4:=by
  have:=block_fold_gap (L:=E2) (σ:=σ) (by simp) ((isGen_B32_iff ζ).2 hζ)
  rwa [finrank_B32] at this
end P18
/-! ## P17b, the two counting steps of `NamesBridge` (incomplete; see the report)
`NamesBridge` turns crypto-notes' `Pr` bounds into the counts of `SmpCount`. The two conversions are generic in
the encodings: a map `enc : A → C` with uniform fibres `c₀` on the accepted draws carries `Pr_C(bad) ≤ ε` to
`#{accepted a | bad (enc a)} ≤ ε · card A`. They serve both the sample (`coin`, FIX-B's fibre premise, `N₁`) and the
projection (`γ`'s encoding, `Nγ`). -/
namespace P17b
open scoped Classical ENNReal
theorem card_bad_le_of_fibres {A C:Type} [Fintype A] [Fintype C] (enc:A→C) (acc:A→Prop)
    (c₀:ℕ) (hfib : ∀ c,(Finset.univ.filter fun a ↦ acc a∧enc a=c).card=c₀) (bad:C→Prop)
    {ε:ℝ} (hε:PolyMultLevels.Pr bad≤ε) :
    ((Finset.univ.filter fun a ↦ acc a∧bad (enc a)).card:ℝ≥0∞) ≤
      ENNReal.ofReal ε * (Fintype.card A:ℝ≥0∞):=by
  have hsplit:(Finset.univ.filter fun a ↦ acc a∧bad (enc a)).card =
      c₀ * (Finset.univ.filter bad).card:=by
    rw [Finset.card_eq_sum_card_fiberwise (f:=enc) (t:=Finset.univ.filter bad)]
    · rw [Finset.sum_congr rfl fun c hc ↦ ?_,Finset.sum_const,smul_eq_mul,mul_comm]
      rw [← hfib c]
      congr 1
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hc ⊢
      constructor
      · rintro ⟨⟨h1,-⟩,h2⟩; exact ⟨h1,h2⟩
      · rintro ⟨h1,rfl⟩; exact ⟨⟨h1,hc⟩,rfl⟩
    · intro a ha
      simp only [Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq] at ha ⊢
      exact ha.2
  have hacc:c₀ * Fintype.card C≤Fintype.card A:=by
    have:(Finset.univ.filter fun a ↦ acc a).card=c₀ * Fintype.card C:=by
      rw [Finset.card_eq_sum_card_fiberwise (f:=enc) (t:=Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
        Finset.sum_congr rfl fun c _ ↦ ?_,Finset.sum_const,smul_eq_mul,mul_comm,Finset.card_univ]
      rw [← hfib c]
      congr 1
      ext a
      simp
    rw [← this]
    exact Finset.card_le_univ _
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have:(Finset.univ.filter bad).card=0:=by
      have:=Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [hsplit,this,mul_zero,Nat.cast_zero]; exact zero_le
  have hPr:((Finset.univ.filter bad).card:ℝ)≤ε * Fintype.card C:=by
    have:=hε
    rw [PolyMultLevels.Pr,div_le_iff₀ (by exact_mod_cast hC)] at this
    simpa using this
  have hε0:0≤ε:=le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rw [hsplit]
  have key:((c₀ * (Finset.univ.filter bad).card:ℕ):ℝ)≤ε * (Fintype.card A:ℝ):=by
    push_cast
    calc (c₀:ℝ) * (Finset.univ.filter bad).card≤c₀ * (ε * Fintype.card C):=by gcongr
      _=ε * ((c₀ * Fintype.card C:ℕ):ℝ):=by push_cast; ring
      _≤ε * Fintype.card A:=by gcongr
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast (Fintype.card A),
    ← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key
end P17b
end Lvm6.Whir.PQ
end
section
/-!
# CN-PD2: the deployed named array `V2.N`, P17b at `V2.N`, P18c at `V2`
Continues CN-PD's `ProofsD.lean` (FORMAT-HPQ2 §2.1, §2.3, §3, §5, §7).
**Deviation from FORMAT §7 (approved, extractor-internal):** `post = id`. FORMAT's reading is
`trunc_H ∘ (P /ₘ D)` per component. The level-2 weights (`WtE.den`, `denE 8`) read only the low part
`lowMsgF 8` (the remainder mod `W_8`), so `den w (id (readT D P))` is the claim on the low part of the
polynomial part; the extractor reads `readT D P` itself (`den_rd_liftV`: what is weighed is the novel low part
`(P/ₘD) mod W_8` of the lifted `B32` quotients).
Contents:
* **`V2.N`** (`N2`): `nm` (`nmD`, Theorem 1G's named fraction from `Names` at `rowD`, filtered to norm `≤ 3`,
  lifted by `liftV`), `qw` (`qwD`, the residue form `genc γ` on crypto-notes' `word`, values in `B32`), `ker`
  (`kerD`, the lift of `𝒩(S)`), `Resp` (`RespD`, `B32` coefficients in the novel basis, `code_255` unread), the
  counts `ε₁·|E2|^232`, `εγ·|E2|^132`; **`V2`** (`FinPQ`, `inner = innerD`, `WOK = wokE 8 4`).
* **P17b**: `smpCount_V2 : SmpCount (N2 b)` (and `namesBridge_V2`). The projection encoding `genc` is
  injective (`genc_inj`) into a space no larger than the draws (`card_hom_le`); the coin encoding is
  injective on accepted samples (`coinD_injOn`); `Found` at `genc γ` gives `GammaGood` (`gammaGood_of_found`).
* **P18c**: `runDet_V2 : RunDetPQ (V2 b)`.
* The cheap `FinOKPQ` fields at `V2`: `hcom_V2`, `hdom_V2`, `hc_V2`, `hch_V2`, `ht_V2`, `hpos_V2`, `hA_V2`,
  `hTγ_V2`, `hTq_V2`.
-/
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
namespace Lvm6.Whir.PQ.CNPD2
open Polynomial Finset ProjQuotientTest Lvm6.PQFields LeanVM.Parameters Lvm6.Whir Lvm6.Whir.PQ.CNPD
open scoped ENNReal
def ixi (l:Fin 80):Fin (159 + 1):=⟨2 * l,by omega⟩
def ixa (l:Fin 80):Fin (159 + 1):=⟨2 * l + 1,by omega⟩
@[irreducible] def smpOKD (s:Fin (159 + 1)→E2):Bool:=decide (∀ l:Fin 80,(s (ixi l)).im≠0)
noncomputable def gen0:(GensD:Finset E2):=⟨omega,mem_GensD.2 (by rw [omega_im]; exact one_ne_zero)⟩
variable (b:Module.Basis (Fin 4) B32 E2)
noncomputable def coinD (s:Fin (159 + 1)→E2):(shortD b).Coins:=fun l ↦
  (if h:(s (ixi l)).im≠0 then ⟨s (ixi l),mem_GensD.2 h⟩ else gen0,s (ixa l))
noncomputable def ansD (s:Fin (159 + 1)→E2) (v:List E2):(shortD b).Mod (coinD b s) :=
  Module.AEval.of B32 (Fin 80→E2) _ fun t ↦ v.getD t 0
theorem zeta'_im {o:OutD} (h:admD o):(zeta' o).im≠0:=by
  have hc:cE≠0:=by
    rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)
  have hre:cE=algebraMap K E2 cE.re:=eq_algebraMap_of_im (im_of_mem_B32 (cB 4).2)
  have hre0:cE.re≠0:=by
    intro h0; rw [h0,map_zero] at hre; exact hc hre
  rw [zeta',hre,← Algebra.smul_def,QuadraticAlgebra.im_smul,smul_eq_mul]
  exact mul_ne_zero hre0 h
noncomputable def fcD (bo:OutD) (ha:admD bo):FClaim rowD.c' where
  R:=FoldMod splitD (zeta' bo)
  gap:=P18.bf_gap splitD (zeta'_im ha)
  ψ' i:=Ideal.Quotient.mk _ (MuD b bo i)
  v':=vD bo
noncomputable def tau:E2 →ₗ[B32] B32:=b.coord 0
noncomputable def Nz (z:E2):E2[X]:=W4B.map (algebraMap B32 E2) - C z
theorem natDegree_W4map:(W4B.map (algebraMap B32 E2)).natDegree=16:=by
  rw [natDegree_map,W4B,natDegree_vanB]; norm_num
theorem W4B_monic:W4B.Monic:=vanB_monic 4
theorem Nz_monic (z:E2):(Nz z).Monic:=by
  refine Monic.sub_of_left (W4B_monic.map _) (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree (W4B_monic.map _).ne_zero,natDegree_W4map]; norm_num
theorem natDegree_Nz (z:E2):(Nz z).natDegree=16:=by
  rw [Nz,natDegree_sub_C,natDegree_W4map]
theorem Nz_dvd (z:E2) (G:B32[X]) :
    Nz z∣(aeval W4B G).map (algebraMap B32 E2) - C (aeval z G):=by
  obtain ⟨q,hq⟩:=X_sub_C_dvd_sub_C_eval (a:=z) (p:=G.map (algebraMap B32 E2))
  refine ⟨q.comp (W4B.map (algebraMap B32 E2)),?_⟩
  rw [← comp_eq_aeval,Polynomial.map_comp,← eval_map_algebraMap]
  calc (G.map (algebraMap B32 E2)).comp (W4B.map (algebraMap B32 E2)) -
        C ((G.map (algebraMap B32 E2)).eval z)
      = (G.map (algebraMap B32 E2) - C ((G.map (algebraMap B32 E2)).eval z)).comp
          (W4B.map (algebraMap B32 E2)):=by rw [sub_comp,C_comp]
    _=Nz z * q.comp (W4B.map (algebraMap B32 E2)):=by
        rw [hq,mul_comp,sub_comp,X_comp,C_comp]; rfl
noncomputable def lamT (z:E2) (g0:E2[X]):B32[X] →ₗ[B32] E2 where
  toFun p:=cE * ((g0 * p.map (algebraMap B32 E2)) %ₘ Nz z).coeff 15
  map_add' p q:=by rw [Polynomial.map_add,mul_add,add_modByMonic,coeff_add,mul_add]
  map_smul' c p:=by
    rw [smul_eq_C_mul,Polynomial.map_mul,map_C,RingHom.id_apply,Algebra.smul_def,
      show g0 * (C (algebraMap B32 E2 c) * p.map (algebraMap B32 E2)) =
        algebraMap B32 E2 c • (g0 * p.map (algebraMap B32 E2)) by rw [smul_eq_C_mul]; ring,
      smul_modByMonic,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    ring
theorem lamT_eq_zero (z:E2) (g0:E2[X]) {p:B32[X]} (h:Nz z∣p.map (algebraMap B32 E2)) :
    lamT z g0 p=0:=by
  show cE * _=0
  rw [(modByMonic_eq_zero_iff_dvd (Nz_monic z)).2 (dvd_mul_of_dvd_right h _),coeff_zero,mul_zero]
theorem lamT_ideal (z:E2) (g0:E2[X]) {p:B32[X]}
    (hp:p∈Ideal.span {aeval splitD.sg (minpoly B32 z)}):lamT z g0 p=0:=by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨r,rfl⟩:=hp
  refine lamT_eq_zero z g0 ?_
  rw [Polynomial.map_mul]
  refine dvd_mul_of_dvd_left ?_ _
  have:=Nz_dvd z (minpoly B32 z)
  rwa [minpoly.aeval,map_zero,sub_zero] at this
theorem lamT_congr {z:E2} {g0:E2[X]} {p q:B32[X]}
    (h:(Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 z)}) p)=Ideal.Quotient.mk _ q) :
    lamT z g0 p=lamT z g0 q:=by
  rw [Ideal.Quotient.eq] at h
  have:=lamT_ideal z g0 h
  rwa [map_sub,sub_eq_zero] at this
noncomputable def lamQ (z:E2) (g0:E2[X]):FoldMod splitD z →ₗ[B32] E2 where
  toFun m:=lamT z g0 (Quotient.out m)
  map_add' m m':=by
    rw [← map_add]
    exact lamT_congr (by rw [Ideal.Quotient.mk_out,map_add,Ideal.Quotient.mk_out,Ideal.Quotient.mk_out])
  map_smul' c m:=by
    rw [RingHom.id_apply,← map_smul]
    refine lamT_congr ?_
    rw [Ideal.Quotient.mk_out,← Ideal.Quotient.mkₐ_eq_mk B32,map_smul,Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.mk_out]
theorem lamQ_mk (z:E2) (g0:E2[X]) (p:B32[X]) :
    lamQ z g0 (Ideal.Quotient.mk _ p)=lamT z g0 p :=
  lamT_congr (Ideal.Quotient.mk_out _)
noncomputable def rfun (γ:Fin (95 + 1)→E2):(Fin 80→E2) →ₗ[B32] E2 where
  toFun m := ∑ t:Fin 80,γ ⟨t,by omega⟩ * m t
  map_add' m m':=by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c m:=by simp only [Pi.smul_apply,mul_smul_comm,← smul_sum,RingHom.id_apply]
noncomputable def gam0 (γ:Fin (95 + 1)→E2):E2[X] :=
  ∑ u:Fin 16,C (γ ⟨80 + u,by omega⟩) * (novelB u).map (algebraMap B32 E2)
/-- **The encoding of the projection draws** as crypto-notes' `γ : (ℛ × ℛ') × (O → B) →ₗ[B] B^s`
(`O = ∅`, `s = 1`). -/
noncomputable def genc (o:(shortD b).Coins) (bo:OutD) (γ:Fin (95 + 1)→E2) :
    ((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row64)→B32) →ₗ[B32]
      Fin 1→B32 :=
  LinearMap.pi fun _ ↦ tau b ∘ₗ
    (rfun γ ∘ₗ (Module.AEval.of B32 (Fin 80→E2) fun l ↦ (o l).1.1).symm.toLinearMap ∘ₗ
        LinearMap.fst B32 _ _ + lamQ (zeta' bo) (gam0 γ) ∘ₗ LinearMap.snd B32 _ _) ∘ₗ
      LinearMap.fst B32 _ _
theorem sum_testBit : ∀ (k c:ℕ),c < 2 ^ k → ∑ i∈range k,(if c.testBit i then 2 ^ i else 0)=c
  | 0,c,hc => by simp at hc; simp [hc]
  | k + 1,c,hc => by
    rw [sum_range_succ',Nat.testBit_zero]
    have ih:=sum_testBit k (c / 2) (by rw [pow_succ] at hc; omega)
    have e : ∀ i∈range k,(if c.testBit (i + 1) then 2 ^ (i + 1) else 0) =
        2 * (if (c / 2).testBit i then 2 ^ i else 0):=fun i _ ↦ by
      rw [Nat.testBit_succ]; split_ifs <;> ring
    rw [sum_congr rfl e,← mul_sum,ih]
    have:=Nat.div_add_mod c 2
    split_ifs with h <;> simp at h <;> omega
noncomputable def novel8 (c:ℕ):B32[X] := ∏ i∈range 8,if c.testBit i then WhB i else 1
theorem natDegree_novel8_le {c:ℕ} (hc:c < 2 ^ 8):(novel8 c).natDegree≤c:=by
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i∈range 8,(if c.testBit i then WhB i else 1).natDegree ≤
      if c.testBit i then 2 ^ i else 0:=fun i _ ↦ by
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans (natDegree_vanB i).le
    · simp
  exact (sum_le_sum this).trans (sum_testBit 8 c hc).le
noncomputable def codeAt (rv:List E2) (c:ℕ):ℕ :=
  if c % 2=0 then (rv.getD (c / 2) 0).re.toBitVec.toNat % 2 ^ 32
  else (rv.getD (c / 2) 0).re.toBitVec.toNat / 2 ^ 32 % 2 ^ 32
noncomputable def respB (rv:List E2):B32[X] := ∑ c∈range 255,C (ptB (codeAt rv c)) * novel8 c
theorem respB_degree (rv:List E2):(respB rv).degree < 255:=by
  have:(respB rv).natDegree≤254:=natDegree_sum_le_of_forall_le _ _ fun c hc ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novel8_le (by simp at hc; omega)).trans (by simp at hc; omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num:(254:ℕ) < 255))
/-- The response as crypto-notes' `g : Fin s → B[X]_{<d}` (`s = 1`, `d = 255`). -/
noncomputable def respG (rv:List E2):Fin 1→degreeLT B32 255 :=
  fun _ ↦ ⟨respB rv,mem_degreeLT.2 (respB_degree rv)⟩
noncomputable def RespD (rv:List E2):E2[X]:=(respB rv).map (algebraMap B32 E2)
theorem domB32_bijective:Function.Bijective (domB 32 le_rfl) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨domB_injective 32 le_rfl,by simp [card_B32]⟩
noncomputable def codeB (b:B32):ℕ:=((Equiv.ofBijective _ domB32_bijective).symm b:ℕ)
theorem codeB_lt (b:B32):codeB b < 2 ^ 32:=((Equiv.ofBijective _ domB32_bijective).symm b).isLt
theorem ptB_codeB (b:B32):ptB (codeB b)=b:=by
  have e:(⟨codeB b % 2 ^ 32,Nat.mod_lt _ (by positivity)⟩:Fin (2 ^ 32)) =
      (Equiv.ofBijective _ domB32_bijective).symm b:=Fin.ext (Nat.mod_eq_of_lt (codeB_lt b))
  rw [ptB,e]
  exact Equiv.ofBijective_apply_symm_apply _ domB32_bijective b
noncomputable def wordsOf (g:ℕ→B32):List E2 :=
  List.ofFn fun k:Fin 128 ↦ (⟨K.ofBits (codeB (g (2 * k)) + 2 ^ 32 * codeB (g (2 * k + 1))),0⟩:E2)
theorem codeAt_wordsOf (g:ℕ→B32) {c:ℕ} (hc:c < 256):codeAt (wordsOf g) c=codeB (g c):=by
  have hk:c / 2 < 128:=by omega
  have hw:(wordsOf g).getD (c / 2) 0 =
      (⟨K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1))),0⟩:E2):=by
    rw [wordsOf,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk),List.getElem_ofFn]
  have h0:=codeB_lt (g (2 * (c / 2)))
  have h1:=codeB_lt (g (2 * (c / 2) + 1))
  have hn:(K.ofBits (codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)))).toBitVec.toNat =
      codeB (g (2 * (c / 2))) + 2 ^ 32 * codeB (g (2 * (c / 2) + 1)):=by
    rw [K.ofBits,BF64.toBitVec_ofBitVec,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [codeAt,hw]
  dsimp only
  rw [hn]
  split_ifs with h
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0,show 2 * (c / 2)=c by omega]
  · rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h0,zero_add,Nat.mod_eq_of_lt h1,
      show 2 * (c / 2) + 1=c by omega]
theorem respD_wordsOf (g:ℕ→B32) :
    RespD (wordsOf g)=(∑ c∈range 255,C (g c) * novel8 c).map (algebraMap B32 E2):=by
  rw [RespD,respB]
  refine congrArg (Polynomial.map _) (sum_congr rfl fun c hc ↦ ?_)
  rw [codeAt_wordsOf g (by have:=mem_range.1 hc; omega),ptB_codeB]
/-- The final claim's quotient rows `ψ'_i = [μ_i]` in `FoldMod` (crypto-notes' `ℛ'`; the same as `fcD`'s). -/
noncomputable def psD (bo:OutD):Row64→FoldMod splitD (zeta' bo) :=
  fun i ↦ Ideal.Quotient.mk _ (MuD b bo i)
/-- **`qw`**: the residue form `γ` applied to the word's column at `x` (crypto-notes `Agrees`' right-hand
side; FORMAT §3's `τ(G_E(x))`), with values in `B32`. -/
noncomputable def qwD (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD)
    (γ:Fin (95 + 1)→E2) (x:Fin (2 ^ 22)):E2 :=
  ((genc b (coinD b s) bo γ (ProjQuotientTest.word (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i,psD b bo i)) (ansD b s v,vD bo) x) 0:B32):E2)
theorem qwD_col (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD)
    (γ:Fin (95 + 1)→E2) (x:Fin (2 ^ 22)) :
    qwD b g s v bo γ x=qwD b (fun u _ ↦ g u x) s v bo γ x:=by
  unfold qwD
  have e:rereadU b g x=rereadU b (fun u _ ↦ g u x) x:=rfl
  simp only [ProjQuotientTest.word,e]
open Classical in
def GoodPhi (g:Wd E2 (2 ^ 22) (0 + 4)) (o:(shortD b).Coins) (v:(shortD b).Mod o)
    (φs:Option (Vec B32 Row64)):Prop :=
  (∀ φ∈φs,Cand rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r φ) ∧
    ∀ (R':Type) [AddCommGroup R'] [Module B32 R'] [Module B32[X] R'] [IsScalarTower B32 B32[X] R']
      [Finite R'],Gap B32 R' rowD.c' → ∀ (ψ':Row64→R') (v':R'),
      PolyMultLevels.Pr (fun γ:((shortD b).Mod o × R') × ((∅ : Finset Row64)→B32) →ₗ[B32]
          Fin rowD.s→B32 ↦
        ¬ Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
          ((shortD b).psi o) v ψ' v' φs γ)≤dy rowD.tγ
open Classical in
noncomputable def nmD (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2) :
    Option (E2[X] × Tup E2 (0 + 4)) :=
  if h : ∃ φs,GoodPhi b g (coinD b s) (ansD b s v) φs then
    (h.choose.filter fun φ ↦ decide (nrm rowD.d φ≤rowD.r₀)).map (liftV b)
  else none
/-- **`ker`**: the lift of crypto-notes' `𝒩(S)` (of the final claim `(psD, vD)`); it returns only lifts of
`B32` vectors. -/
noncomputable def kerD (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD)
    (_γ:Fin (95 + 1)→E2) (S:Finset (Fin (2 ^ 22))):Set (E2[X] × Tup E2 (0 + 4)) :=
  liftV b '' (NS rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
    (fun i ↦ ((shortD b).psi (coinD b s) i,psD b bo i)) (ansD b s v,vD bo) S:Set (Vec B32 Row64))
theorem nmD_some {g:Wd E2 (2 ^ 22) (0 + 4)} {s:Fin (159 + 1)→E2} {v:List E2} {D:E2[X]}
    {P:Tup E2 (0 + 4)} (h:nmD b g s v=some (D,P)) :
    ∃ φs φ,GoodPhi b g (coinD b s) (ansD b s v) φs∧φs=some φ∧nrm rowD.d φ≤rowD.r₀ ∧
      liftV b φ=(D,P):=by
  unfold nmD at h
  split_ifs at h with hφ
  refine ⟨hφ.choose,?_⟩
  rcases e:hφ.choose with _ | φ
  · rw [e] at h; simp at h
  · rw [e] at h
    simp only [Option.filter,Option.map] at h
    split_ifs at h with hn
    · simp only [Option.some.injEq] at h
      exact ⟨φ,by rw [← e]; exact hφ.choose_spec,rfl,by simpa using hn,h⟩
theorem nmD_bd (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2) (D:E2[X])
    (P:Tup E2 (0 + 4)) (h:nmD b g s v=some (D,P)):D.Monic∧PinBounds 255 3 D P:=by
  obtain ⟨φs,φ,hG,rfl,hn,hl⟩:=nmD_some b h
  simp only [liftV,Prod.mk.injEq] at hl
  obtain ⟨rfl,rfl⟩:=hl
  have hc:=hG.1 φ rfl
  have hn':max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 255)≤3:=hn
  refine ⟨hc.1.1.map _,?_,?_⟩
  · rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective]
    exact (le_max_left _ _).trans hn'
  · refine degLE_liftT b fun i ↦ ?_
    have:=(Finset.le_sup (f:=fun i ↦ (φ.2 i).natDegree - 255) (mem_univ i)).trans
      ((le_max_right _ _).trans hn')
    omega
theorem natDegree_divByMonic_le' (p q:E2[X]):(p /ₘ q).natDegree≤p.natDegree:=by
  by_cases hq:q.Monic
  · rw [natDegree_divByMonic _ hq]; omega
  · rw [divByMonic_eq_of_not_monic _ hq,natDegree_zero]; omega
noncomputable def N2:NamedIface E2 (2 ^ 22) (0 + 4) 159 OutD where
  dom:=Lvm6.Subfield32.Deployed.domE 22 (by norm_num)
  dc:=255
  r₀:=3
  ms:=193
  Θ:=696
  d:=258
  na:=80
  kg:=95
  nr:=128
  post:=id
  rd_deg _ _ h u:=(natDegree_divByMonic_le' _ _).trans (h.2 u)
  smpOK:=smpOKD
  adm:=admD
  nm:=nmD b
  nm_bd:=nmD_bd b
  ClF:=ClFD b
  qw:=qwD b
  ker:=kerD b
  Resp:=RespD
  N₁:=ENNReal.ofReal (dy rowD.t₁) * (Fintype.card E2:ℝ≥0∞) ^ (159 + 1)
  Nγ:=ENNReal.ofReal (dy rowD.tγ) * (Fintype.card E2:ℝ≥0∞) ^ (95 + 1)
noncomputable def pvD (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD) (γ:Fin (95 + 1)→E2)
    (ps:Fin 9→Fin (2 ^ 22)) (rows:List (List K)) (k:Fin 9):E2 :=
  qwD b (fun u _ ↦ Lvm6.Subfield32.Deployed.laneVal false (Lvm6.Subfield32.Deployed.rowAt rows k)
    (Lvm6.Subfield32.Whir.bitsToNat u)) s v bo γ (ps k)
noncomputable def V2:FinPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 159 where
  β:=OutD
  N:=N2 b
  Tγ:=2 ^ 60
  Tq:=2 ^ 49
  i:=2
  inner:=innerD
  kq:=1
  t:=9
  pos:=posE2 22 (Lvm6.Params17BS.mchgDrawC 2) (1 + 1) 9 (by decide) (by decide)
  pv:=pvD b
  word:=Lvm6.Subfield32.Deployed.wordE false 2 (0 + 4) 22
  WOK:=Lvm6.Subfield32.Deployed.wokE 8 4
theorem runDet_V2:RunDetPQ (V2 b) :=
  runDet_of_shp (V2 b) fun w σ w' σ' s v ↦ shp_innerD w w' σ σ' s v
theorem tau_nondeg {δ:E2} (h : ∀ e,tau b (δ * e)=0):δ=0:=by
  by_contra hδ
  have:=h (δ⁻¹ * b 0)
  rw [← mul_assoc,mul_inv_cancel₀ hδ,one_mul,tau,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_eq_same] at this
  exact one_ne_zero this
theorem genc_r (o:(shortD b).Coins) (bo:OutD) (γ:Fin (95 + 1)→E2) (m:Fin 80→E2) :
    genc b o bo γ ((Module.AEval.of B32 (Fin 80→E2) (fun l ↦ (o l).1.1) m,0),0) 0 =
      tau b (rfun γ m):=by
  simp only [genc,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.fst_apply,
    LinearMap.snd_apply,map_zero,add_zero,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
theorem genc_q (o:(shortD b).Coins) (bo:OutD) (γ:Fin (95 + 1)→E2) (q:FoldMod splitD (zeta' bo)) :
    genc b o bo γ ((0,q),0) 0=tau b (lamQ (zeta' bo) (gam0 γ) q):=by
  simp only [genc,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.fst_apply,
    LinearMap.snd_apply,map_zero,zero_add]
theorem rfun_single (γ:Fin (95 + 1)→E2) (t:Fin 80) (e:E2) :
    rfun γ (Pi.single t e)=γ ⟨t,by omega⟩ * e:=by
  simp only [rfun,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single t (fun t' _ h ↦ by rw [Pi.single_eq_of_ne h,mul_zero])
    (fun h ↦ (h (mem_univ t)).elim),Pi.single_eq_same]
theorem lamT_sub (z:E2) (g0 g0':E2[X]) (p:B32[X]) :
    lamT z g0 p - lamT z g0' p=lamT z (g0 - g0') p:=by
  show cE * _ - cE * _=cE * _
  rw [sub_mul,sub_modByMonic,coeff_sub,mul_sub]
theorem modByMonic_congr {N a c:E2[X]} (hN:N.Monic) (h:N∣a - c):a %ₘ N=c %ₘ N:=by
  rw [← sub_eq_zero,← sub_modByMonic]
  exact (modByMonic_eq_zero_iff_dvd hN).2 h
theorem eq_zero_of_top {N δ:E2[X]} (hN:N.Monic) (hd:N.natDegree=16) (hδ:δ.degree < 16)
    (h : ∀ k,((δ * X ^ k) %ₘ N).coeff 15=0):δ=0:=by
  by_contra h0
  have hn:δ.natDegree≤15:=by
    have:=(degree_eq_natDegree h0) ▸ hδ
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hk:=h (15 - δ.natDegree)
  have hdeg:(δ * X ^ (15 - δ.natDegree)).degree < N.degree:=by
    rw [degree_eq_natDegree hN.ne_zero,hd,degree_mul,degree_X_pow,degree_eq_natDegree h0]
    exact_mod_cast (by omega:δ.natDegree + (15 - δ.natDegree) < 16)
  rw [(modByMonic_eq_self_iff hN).2 hdeg,coeff_mul_X_pow'] at hk
  simp only [show 15 - δ.natDegree≤15 from by omega,ite_true,
    show 15 - (15 - δ.natDegree)=δ.natDegree from by omega,coeff_natDegree] at hk
  exact h0 (leadingCoeff_eq_zero.1 hk)
theorem natDegree_novelB_map {u:ℕ} (hu:u < 16):((novelB u).map (algebraMap B32 E2)).natDegree=u:=by
  rw [natDegree_map_eq_of_injective (algebraMap B32 E2).injective,natDegree_novelB hu]
theorem degree_gam0_sub (γ γ':Fin (95 + 1)→E2):(gam0 γ - gam0 γ').degree < 16:=by
  have:(gam0 γ - gam0 γ').natDegree≤15:=by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by omega))
  exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast (by norm_num:(15:ℕ) < 16))
theorem gam0_inj {γ γ':Fin (95 + 1)→E2} (h:gam0 γ=gam0 γ') (u:Fin 16) :
    γ ⟨80 + u,by omega⟩=γ' ⟨80 + u,by omega⟩:=by
  have hli:=linIndep_of_natDegree (R:=E2) (fun u:Fin 16 ↦ (novelB u).map (algebraMap B32 E2))
    (fun u ↦ by
      intro h0
      have:=natDegree_novelB_map (u:=u) u.isLt
      rw [h0,natDegree_zero] at this
      exact novelB_ne_zero u (by
        have h1:(novelB u).map (algebraMap B32 E2)=0:=h0
        exact (Polynomial.map_eq_zero_iff (algebraMap B32 E2).injective).1 h1))
    (fun u ↦ natDegree_novelB_map u.isLt)
  rw [Fintype.linearIndependent_iff] at hli
  have:=hli (fun u ↦ γ ⟨80 + u,by omega⟩ - γ' ⟨80 + u,by omega⟩) (by
    rw [← sub_eq_zero] at h
    rw [← h,gam0,gam0,← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_C_mul,C_sub,sub_mul])
  exact sub_eq_zero.1 (this u)
theorem lamT_aeval_mul (z:E2) (δ:E2[X]) (G:B32[X]) (k:ℕ) :
    lamT z δ (aeval W4B G * X ^ k)=cE * (aeval z G * ((δ * X ^ k) %ₘ Nz z).coeff 15):=by
  simp only [lamT,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  have hd:Nz z∣δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) -
      C (aeval z G) * (δ * X ^ k):=by
    rw [show δ * ((aeval W4B G).map (algebraMap B32 E2) * X ^ k) - C (aeval z G) * (δ * X ^ k) =
      ((aeval W4B G).map (algebraMap B32 E2) - C (aeval z G)) * (δ * X ^ k) by ring]
    exact dvd_mul_of_dvd_left (Nz_dvd _ G) _
  rw [Polynomial.map_mul,Polynomial.map_pow,map_X,modByMonic_congr (Nz_monic _) hd,
    ← smul_eq_C_mul,smul_modByMonic,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
theorem mem_range_aeval {z e:E2} (hz:z.im≠0) : ∃ G:B32[X],aeval z G=e:=by
  have hgen:IntermediateField.adjoin B32 {z} = ⊤ := (isGen_B32_iff _).2 hz
  have he:e∈Algebra.adjoin B32 {z}:=by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _),hgen]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨G,rfl⟩:=he
  exact ⟨G,rfl⟩
theorem cE_ne_zero:cE≠0:=by rw [cE]; exact_mod_cast cB_ne_zero (le_refl 4)
theorem genc_inj (o:(shortD b).Coins) (bo:OutD) (ha:admD bo):Function.Injective (genc b o bo):=by
  intro γ γ' h
  have hz:=zeta'_im ha
  have hR : ∀ t:Fin 80,γ ⟨t,by omega⟩=γ' ⟨t,by omega⟩:=fun t ↦ by
    refine sub_eq_zero.1 (tau_nondeg b fun e ↦ ?_)
    have h1:=genc_r b o bo γ (Pi.single t e)
    have h2:=genc_r b o bo γ' (Pi.single t e)
    rw [h,h2,rfun_single,rfun_single] at h1
    rw [sub_mul,map_sub,h1,sub_self]
  have hQ:gam0 γ=gam0 γ':=by
    rw [← sub_eq_zero]
    refine eq_zero_of_top (Nz_monic (zeta' bo)) (natDegree_Nz _) (degree_gam0_sub γ γ') fun k ↦ ?_
    have hG : ∀ G:B32[X],tau b (cE * (aeval (zeta' bo) G *
        (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15))=0:=fun G ↦ by
      have h1:=genc_q b o bo γ
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      have h2:=genc_q b o bo γ'
        (Ideal.Quotient.mk (Ideal.span {aeval splitD.sg (minpoly B32 (zeta' bo))}) (aeval W4B G * X ^ k))
      rw [h,h2,lamQ_mk,lamQ_mk] at h1
      rw [← lamT_aeval_mul,← lamT_sub,map_sub,h1,sub_self]
    have h2:cE * (((gam0 γ - gam0 γ') * X ^ k) %ₘ Nz (zeta' bo)).coeff 15=0 :=
      tau_nondeg b fun e ↦ by
        obtain ⟨G,hGe⟩:=mem_range_aeval (e:=e) hz
        rw [← hGe]
        convert hG G using 2
        ring
    exact (mul_eq_zero.1 h2).resolve_left cE_ne_zero
  funext k
  by_cases hk:(k:ℕ) < 80
  · have:=hR ⟨k,hk⟩; simpa using this
  · have:=gam0_inj hQ ⟨k - 80,by omega⟩
    have e:(⟨80 + (k - 80),by omega⟩:Fin (95 + 1))=k:=Fin.ext (by simp; omega)
    simpa only [e] using this
theorem foldMod_monic (bo:OutD) (_ha:admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).Monic:=by
  rw [← comp_eq_aeval]
  exact (minpoly.monic (IsIntegral.of_finite B32 _)).comp W4B_monic
    (by rw [show splitD.sg=W4B from rfl,W4B,natDegree_vanB]; norm_num)
theorem foldMod_natDegree (bo:OutD) (ha:admD bo) :
    (aeval splitD.sg (minpoly B32 (zeta' bo))).natDegree=64:=by
  rw [← comp_eq_aeval,natDegree_comp,P17a.natDegree_minpoly_of_gen ((isGen_B32_iff _).2 (zeta'_im ha)),
    show splitD.sg=W4B from rfl,W4B,natDegree_vanB]
  norm_num
theorem finrank_foldMod (bo:OutD) (ha:admD bo) :
    Module.finrank B32 (FoldMod splitD (zeta' bo))=64:=by
  show Module.finrank B32 (AdjoinRoot (aeval splitD.sg (minpoly B32 (zeta' bo))))=64
  rw [(AdjoinRoot.powerBasis' (foldMod_monic bo ha)).finrank,AdjoinRoot.powerBasis'_dim,
    foldMod_natDegree bo ha]
theorem finrank_mod (o:(shortD b).Coins):Module.finrank B32 ((shortD b).Mod o)=320:=by
  rw [← (Module.AEval.of B32 (Fin 80→E2) fun l ↦ (o l).1.1).finrank_eq,Module.finrank_pi_fintype]
  simp [finrank_B32]
theorem card_hom_le (o:(shortD b).Coins) (bo:OutD) (ha:admD bo) :
    Fintype.card (((shortD b).Mod o × FoldMod splitD (zeta' bo)) × ((∅ : Finset Row64)→B32) →ₗ[B32]
      Fin 1→B32)≤Fintype.card (Fin (95 + 1)→E2):=by
  have:Module.Finite B32 ((shortD b).Mod o):=Module.Finite.of_finite
  have:Module.Finite B32 (FoldMod splitD (zeta' bo)):=Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K:=B32),Module.finrank_linearMap,Module.finrank_prod,
    Module.finrank_prod,finrank_mod,finrank_foldMod bo ha,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,card_B32,Fintype.card_fun,card_E2]
  have e0:Fintype.card (∅ : Finset Row64)=0:=by simp
  rw [e0,Fintype.card_fin,Fintype.card_fin,← pow_mul,← pow_mul]
open Classical in
theorem card_bad_le_of_inj {A C:Type} [Fintype A] [Fintype C] (enc:A→C)
    (hinj:Function.Injective enc) (hc:Fintype.card C≤Fintype.card A) (bad:C→Prop) {ε:ℝ}
    (hε:PolyMultLevels.Pr bad≤ε) :
    ((Finset.univ.filter fun a ↦ bad (enc a)).card:ℝ≥0∞)≤ENNReal.ofReal ε * (Fintype.card A:ℝ≥0∞):=by
  classical
  have h1:(Finset.univ.filter fun a ↦ bad (enc a)).card≤(Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha) hinj.injOn
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have:(Finset.univ.filter bad).card=0:=by
      have:=Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ bad (enc a)).card=0 by omega,Nat.cast_zero]; exact zero_le
  have hPr:((Finset.univ.filter bad).card:ℝ)≤ε * Fintype.card C:=by
    have:=hε
    rw [PolyMultLevels.Pr,div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have hε0:0≤ε:=le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  have key:((Finset.univ.filter fun a ↦ bad (enc a)).card:ℝ)≤ε * (Fintype.card A:ℝ) :=
    calc _≤((Finset.univ.filter bad).card:ℝ):=by exact_mod_cast h1
      _≤ε * Fintype.card C:=hPr
      _≤ε * Fintype.card A:=by gcongr
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast (Fintype.card A),← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key
theorem liftV_injective:Function.Injective (liftV b):=by
  intro χ χ' h
  simp only [liftV,Prod.mk.injEq] at h
  have h1:=Polynomial.map_injective _ (algebraMap B32 E2).injective h.1
  have h2:χ.2=χ'.2:=by
    rw [← coordTuple_liftT b χ.2,← coordTuple_liftT b χ'.2,h.2]
  exact Prod.ext h1 h2
theorem liftV_zero:liftV b 0=(0,0):=by
  simp only [liftV,Prod.fst_zero,Prod.snd_zero,Polynomial.map_zero,Prod.mk.injEq,true_and]
  funext r
  simp [liftT]
theorem liftV_smul (f:B32[X]) (φ:Vec B32 Row64) :
    liftV b (f • φ)=(f.map (algebraMap B32 E2) * (liftV b φ).1,
      fun u ↦ f.map (algebraMap B32 E2) * (liftV b φ).2 u):=by
  simp only [liftV,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Polynomial.map_mul,Prod.mk.injEq,
    true_and]
  funext r
  simp only [liftT,Pi.smul_apply,smul_eq_mul,Polynomial.map_mul,mul_sum]
  exact sum_congr rfl fun t _ ↦ by ring
theorem fitsAt_of_fits (g:Wd E2 (2 ^ 22) (0 + 4)) (φ:Vec B32 Row64) (hm:φ.1.Monic)
    (hn:nrm 255 φ≤3) (x:Fin (2 ^ 22)) (hx:Fits (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) φ x) :
    FitsAt (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) g (liftV b φ).1 (liftV b φ).2 x:=by
  have hn':max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 255)≤3:=hn
  have hb:φ.1.natDegree≤3 ∧ ∀ u,(φ.2 u).natDegree≤255 + 3:=⟨(le_max_left _ _).trans hn',fun u ↦ by
    have:=(Finset.le_sup (f:=fun i ↦ (φ.2 i).natDegree - 255) (mem_univ u)).trans
      ((le_max_right _ _).trans hn')
    omega⟩
  have:=(Lvm6.Whir.PQ.p16 b g {x} φ.1 φ.2 255 3 hm (fun y hy u ↦ by
    rw [Finset.mem_singleton] at hy; subst hy; exact hx u) hb).1.2 x (Finset.mem_singleton_self x)
  exact this
set_option maxRecDepth 8000 in
theorem agrees_of_agreeSet (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD)
    (γ:Fin (95 + 1)→E2) (rv:List E2) (p:Fin (2 ^ 22))
    (hp:p∈agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ)) :
    Agrees rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) ∅
      (fun i ↦ ((shortD b).psi (coinD b s) i,psD b bo i)) (ansD b s v,vD bo)
      (genc b (coinD b s) bo γ) (respG rv) p:=by
  rw [agreeSet,mem_filter] at hp
  have h:=hp.2
  rw [qwD,RespD,domE_eq_domB 22 (by norm_num),eval_map,
    eval₂_at_apply] at h
  intro a
  have ha0:a=0:=Subsingleton.elim _ _
  subst ha0
  apply Subtype.val_injective
  have e1:(respG rv 0:B32[X])=respB rv:=rfl
  rw [e1]
  exact h
attribute [local instance] FClaim.acg FClaim.modB FClaim.modX FClaim.tower FClaim.fin
set_option maxRecDepth 8000 in
theorem gammaGood_of_found (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD)
    (γ:Fin (95 + 1)→E2)
    (hg : ∃ φs,GoodPhi b g (coinD b s) (ansD b s v) φs)
    (hF:Found rowD.d (fun p ↦ domB 22 (by norm_num) p) (rereadU b g) rowD.A rowD.r rowD.r₀ ∅
      ((shortD b).psi (coinD b s)) (ansD b s v) (psD b bo) (vD bo) hg.choose
      (genc b (coinD b s) bo γ)) :
    GammaGood (N2 b) g s v bo γ:=by
  intro rv S hS hc
  have hS':S ⊆ agreeSet (Lvm6.Subfield32.Deployed.domE 22 (by norm_num)) (RespD rv) (qwD b g s v bo γ) :=
    hS
  obtain ⟨φ,hφ,⟨hn,hm⟩,hd,hne,hmul⟩:=hF (respG rv) S
    (fun p _ q _ h ↦ domB_injective 22 (by norm_num) h) hc
    (fun p hp ↦ agrees_of_agreeSet b g s v bo γ rv p (hS' hp))
  have hφs:hg.choose=some φ:=Option.mem_def.1 hφ
  have hcand:=hg.choose_spec.1 φ hφ
  have hnm:nmD b g s v=some (liftV b φ):=by
    rw [nmD,dif_pos hg,hφs]
    simp only [Option.filter,Option.map]
    rw [if_pos (by simpa using hn)]
  refine ⟨(liftV b φ).1,(liftV b φ).2,hnm,?_,⟨φ,rfl,hd⟩,?_,?_⟩
  · classical
    refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (le_trans (Nat.le_add_left _ _) hm)
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1,fun hfit ↦ hx.2 (fitsAt_of_fits b g φ hcand.1.1 hn x hfit)⟩
  · obtain ⟨χ,hχ,h0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨liftV b χ,?_,fun h ↦ h0 (liftV_injective b (h.trans (liftV_zero b).symm))⟩
    show liftV b χ∈kerD b g s v bo γ S
    exact ⟨χ,hχ,rfl⟩
  · intro χ hχ
    have hχ':χ∈kerD b g s v bo γ S:=hχ
    obtain ⟨χ',hχ',rfl⟩:=hχ'
    obtain ⟨f,rfl⟩:=hmul χ' hχ'
    exact ⟨f.map (algebraMap B32 E2),liftV_smul b f φ⟩
open Classical in
theorem card_le_of_injOn {A C:Type} [Fintype A] [Fintype C] (P:A→Prop) (enc:A→C)
    (hinj:Set.InjOn enc {a | P a}) (bad:C→Prop) {ε:ℝ} (hε:PolyMultLevels.Pr bad≤ε) {M:ℕ}
    (hc:Fintype.card C≤M) :
    ((Finset.univ.filter fun a ↦ P a∧bad (enc a)).card:ℝ≥0∞)≤ENNReal.ofReal ε * (M:ℝ≥0∞):=by
  have h1:(Finset.univ.filter fun a ↦ P a∧bad (enc a)).card≤(Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp at ha ⊢; exact ha.2)
      (fun a ha a' ha' h ↦ hinj (by simp at ha; exact ha.1) (by simp at ha'; exact ha'.1) h)
  have hε0:0≤ε:=le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have:(Finset.univ.filter bad).card=0:=by
      have:=Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show (Finset.univ.filter fun a ↦ P a∧bad (enc a)).card=0 by omega,Nat.cast_zero]
    exact zero_le
  have hPr:((Finset.univ.filter bad).card:ℝ)≤ε * Fintype.card C:=by
    have:=hε
    rw [PolyMultLevels.Pr,div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key:((Finset.univ.filter fun a ↦ P a∧bad (enc a)).card:ℝ)≤ε * (M:ℝ) :=
    calc _≤((Finset.univ.filter bad).card:ℝ):=by exact_mod_cast h1
      _≤ε * Fintype.card C:=hPr
      _≤ε * M:=by gcongr
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast M,← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key
theorem coinD_fst {s:Fin (159 + 1)→E2} (hs:smpOKD s=true) (l:Fin 80) :
    ((coinD b s l).1:E2)=s (ixi l):=by
  have hall : ∀ l:Fin 80,(s (ixi l)).im≠0:=by
    unfold smpOKD at hs; exact of_decide_eq_true hs
  show ((if h:(s (ixi l)).im≠0 then (⟨s (ixi l),mem_GensD.2 h⟩:(GensD:Finset E2)) else gen0 :
    (GensD:Finset E2)):E2)=s (ixi l)
  rw [dif_pos (hall l)]
theorem coinD_injOn:Set.InjOn (coinD b) {s | smpOKD s=true}:=by
  intro s hs s' hs' h
  funext k
  have hl:(k:ℕ) / 2 < 80:=by omega
  have h1:=congrArg (fun c ↦ ((c ⟨k / 2,hl⟩).1:E2)) h
  have h2:=congrArg (fun c ↦ (c ⟨k / 2,hl⟩).2) h
  rw [coinD_fst b hs,coinD_fst b hs'] at h1
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have e:ixi ⟨k / 2,hl⟩=k:=Fin.ext (by simp [ixi]; omega)
    rwa [e] at h1
  · have e:ixa ⟨k / 2,hl⟩=k:=Fin.ext (by simp [ixa]; omega)
    rw [← e]; exact h2
theorem card_coins_le:Fintype.card (shortD b).Coins≤Fintype.card E2 ^ (159 + 1):=by
  rw [Fintype.card_pi]
  have : ∀ l:Fin 80,Fintype.card (((shortD b).A l:Finset E2) × E2)≤Fintype.card E2 ^ 2 :=
    fun l ↦ by
      rw [Fintype.card_prod,Fintype.card_coe,sq]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  calc ∏ l:Fin 80,Fintype.card (((shortD b).A l:Finset E2) × E2)
      ≤ ∏ _l:Fin 80,Fintype.card E2 ^ 2:=Finset.prod_le_prod' fun l _ ↦ this l
    _=Fintype.card E2 ^ (159 + 1):=by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]
theorem card_le_of_injOn' {A C:Type} [Fintype A] [Fintype C] (T:Finset A) (enc:A→C)
    (hinj:Set.InjOn enc T) (bad:C→Prop) (hbad : ∀ a∈T,bad (enc a)) {ε:ℝ}
    (hε:PolyMultLevels.Pr bad≤ε) {M:ℕ} (hc:Fintype.card C≤M) :
    (T.card:ℝ≥0∞)≤ENNReal.ofReal ε * (M:ℝ≥0∞):=by
  classical
  have h1:T.card≤(Finset.univ.filter bad).card :=
    Finset.card_le_card_of_injOn enc (fun a ha ↦ by simp; exact hbad a ha) hinj
  have hε0:0≤ε:=le_trans (by unfold PolyMultLevels.Pr; positivity) hε
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
  · have:(Finset.univ.filter bad).card=0:=by
      have:=Finset.card_le_univ (Finset.univ.filter bad); omega
    rw [show T.card=0 by omega,Nat.cast_zero]
    exact zero_le
  have hPr:((Finset.univ.filter bad).card:ℝ)≤ε * Fintype.card C:=by
    have:=hε
    rw [PolyMultLevels.Pr,div_le_iff₀ (by exact_mod_cast hC)] at this
    convert this
  have key:(T.card:ℝ)≤ε * (M:ℝ) :=
    calc _≤((Finset.univ.filter bad).card:ℝ):=by exact_mod_cast h1
      _≤ε * Fintype.card C:=hPr
      _≤ε * M:=by gcongr
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast M,← ENNReal.ofReal_mul hε0]
  exact ENNReal.ofReal_le_ofReal key
theorem of_mem_filter' {α:Type} {p:α→Prop} {inst:DecidablePred p} {s:Finset α} {a:α}
    (h:a ∈ @Finset.filter α p inst s):p a :=
  ((@Finset.mem_filter α p inst s a).1 h).2
open Classical in
theorem smpGood_of (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2)
    (hgood : ∀ v:(shortD b).Mod (coinD b s),∃ φs,GoodPhi b g (coinD b s) v φs) :
    SmpGood (N2 b) g s:=by
  intro v bo ha
  have hg:=hgood (ansD b s v)
  have hP:=hg.choose_spec.2 (FoldMod splitD (zeta' bo)) (P18.bf_gap splitD (zeta'_im ha)) (psD b bo) (vD bo)
  have hc:Fintype.card (((shortD b).Mod (coinD b s) × FoldMod splitD (zeta' bo)) ×
      ((∅ : Finset Row64)→B32) →ₗ[B32] Fin 1→B32)≤Fintype.card E2 ^ (95 + 1) :=
    (card_hom_le b (coinD b s) bo ha).trans (by rw [Fintype.card_fun,Fintype.card_fin])
  refine (card_le_of_injOn' _ (fun γ ↦ genc b (coinD b s) bo γ) (fun γ _ γ' _ h ↦ genc_inj b _ bo ha h) _
    (fun γ hγ hF ↦ (of_mem_filter' hγ) (gammaGood_of_found b g s v bo γ hg hF)) hP hc).trans
    (le_of_eq ?_)
  push_cast
  rfl
open Classical in
theorem names_D (g:Wd E2 (2 ^ 22) (0 + 4)) :
    PolyMultLevels.Pr (fun o:(shortD b).Coins ↦ ¬ ∀ v:(shortD b).Mod o,∃ φs,GoodPhi b g o v φs) ≤
      dy rowD.t₁ :=
  p17a_D b ∅ g
theorem smpOK_N2:(N2 b).smpOK=smpOKD:=rfl
open Classical in
theorem smpCount_V2:SmpCount (N2 b):=by
  intro g
  refine (card_le_of_injOn' _ (coinD b)
    (fun s hs s' hs' h ↦ coinD_injOn b (smpOK_N2 b ▸ (of_mem_filter' hs).1) (smpOK_N2 b ▸ (of_mem_filter' hs').1) h)
    (fun o ↦ ¬ ∀ v:(shortD b).Mod o,∃ φs,GoodPhi b g o v φs)
    (fun s hs h ↦ (of_mem_filter' hs).2 (smpGood_of b g s h)) (names_D b g) (card_coins_le b)).trans
    (le_of_eq ?_)
  push_cast
  rfl
theorem namesBridge_V2:NamesBridge b (shortD b) rowD ∅ (N2 b) (coinD b) (ansD b) (fcD b) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ smpCount_V2 b
theorem pvD_eq (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (wd0:ℕ)
    (Wc:LeanVM.Protocol.Compile.Word) (hcs:cs[2]? = some (22,wd0,Wc)) (s:Fin (159 + 1)→E2)
    (v:List E2) (bo:OutD) (γ:Fin (95 + 1)→E2) (ps:Fin 9→Fin (2 ^ 22)) (rows:List (List K))
    (r:Fin 9) (hrow:rows.getD r.val []=Wc (ps r).val) :
    pvD b s v bo γ ps rows r=qwD b (Lvm6.Subfield32.Deployed.wordE false 2 (0 + 4) 22 cs) s v bo γ (ps r):=by
  refine Eq.trans ?_ (qwD_col b _ s v bo γ (ps r)).symm
  unfold pvD
  congr 1
  funext u _
  simp only [Lvm6.Subfield32.Deployed.wordE,hcs,Lvm6.Subfield32.Deployed.rowAt,hrow,
    Nat.mod_eq_of_lt (ps r).isLt]
set_option maxRecDepth 8000 in
theorem hcom_V2 : ∀ cs wd0 Wc,cs.length=(V2 b).i + 1→cs[(V2 b).i]? = some (22,wd0,Wc) →
    ∀ s v bo γ ps rows (r:Fin (V2 b).t),rows.length=(V2 b).t→ rows.getD r.val []=Wc (ps r).val →
      (V2 b).pv s v bo γ ps rows r=(V2 b).N.qw ((V2 b).word cs) s v bo γ (ps r) :=
  fun cs wd0 Wc _ hcs s v bo γ ps rows r _ hrow ↦ pvD_eq b cs wd0 Wc hcs s v bo γ ps rows r hrow
theorem hdom_V2 : ∀ j,(V2 b).N.dom j=algebraMap BF64 E2 (Lvm6.Subfield32.point j):=fun _ ↦ rfl
theorem hc_V2:0 < Lvm6.Params17BS.mchgDrawC (V2 b).i:=by show 0 < Lvm6.Params17BS.mchgDrawC 2; decide
theorem hch_V2:Lvm6.Params17BS.mchgDrawC (V2 b).i * 22≤128:=by
  show Lvm6.Params17BS.mchgDrawC 2 * 22≤128; decide
theorem ht_V2:(V2 b).t≤((V2 b).kq + 1) * Lvm6.Params17BS.mchgDrawC (V2 b).i:=by
  show 9≤(1 + 1) * Lvm6.Params17BS.mchgDrawC 2; decide
theorem hpos_V2:(V2 b).pos=posE2 22 (Lvm6.Params17BS.mchgDrawC (V2 b).i) ((V2 b).kq + 1) (V2 b).t
    (hc_V2 b) (ht_V2 b):=rfl
theorem hA_V2:2≤(V2 b).N.Θ:=by show 2≤696; norm_num
theorem hTγ_V2:(V2 b).Tγ≤2 ^ 64:=by show (2:ℕ) ^ 60≤2 ^ 64; norm_num
theorem hTq_V2:(V2 b).Tq≤2 ^ 64:=by show (2:ℕ) ^ 49≤2 ^ 64; norm_num
theorem lowMsgF_mod (κ:ℕ) (hκ:κ≤64) (P:E2[X]) :
    Lvm6.Subfield32.Deployed.lowMsgF κ (P %ₘ Lvm6.Subfield32.Deployed.vanF κ) =
      Lvm6.Subfield32.Deployed.lowMsgF κ P:=by
  apply Lvm6.Subfield32.Deployed.msgPolyF_injective hκ
  rw [Lvm6.Subfield32.Deployed.msgPolyF_lowMsgF hκ,Lvm6.Subfield32.Deployed.msgPolyF_lowMsgF hκ]
  exact (modByMonic_eq_self_iff (Lvm6.Subfield32.Deployed.vanF_monic κ)).2
    (degree_modByMonic_lt _ (Lvm6.Subfield32.Deployed.vanF_monic κ))
theorem den_mod (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (hκ:w.1≤64) (U:Tup E2 (0 + 4)) :
    Lvm6.Subfield32.Deployed.WtE.den w U =
      Lvm6.Subfield32.Deployed.WtE.den w (fun u ↦ U u %ₘ Lvm6.Subfield32.Deployed.vanF w.1):=by
  show Lvm6.Subfield32.Deployed.denE w.1 w.2 U=Lvm6.Subfield32.Deployed.denE w.1 w.2 _
  simp only [Lvm6.Subfield32.Deployed.denE,LinearMap.coe_mk,AddHom.coe_mk,lowMsgF_mod _ hκ]
theorem rd_liftV (φ:Vec B32 Row64) (hm:φ.1.Monic) (hn:nrm 255 φ≤3) :
    (N2 b).rd (liftV b φ).1 (liftV b φ).2=liftT b (fun u ↦ φ.2 u /ₘ φ.1):=by
  have hn':max φ.1.natDegree (univ.sup fun i ↦ (φ.2 i).natDegree - 255)≤3:=hn
  have hb:φ.1.natDegree≤3 ∧ ∀ u,(φ.2 u).natDegree≤255 + 3:=⟨(le_max_left _ _).trans hn',fun u ↦ by
    have:=(Finset.le_sup (f:=fun i ↦ (φ.2 i).natDegree - 255) (mem_univ u)).trans
      ((le_max_right _ _).trans hn')
    omega⟩
  exact (Lvm6.Whir.PQ.p16 b (fun _ _ ↦ (0:E2)) (∅ : Finset (Fin (2 ^ 22))) φ.1 φ.2 255 3 hm
    (fun _ hx ↦ absurd hx (Finset.notMem_empty _)) hb).2.2
/-- **Gap (b), at `V2`**: the weight of the named fraction's reading is the weight of the novel low part
`(P/ₘD) mod W_κ` of the lifted `B32` quotients (`post = id`; crypto-notes' `(P̃/Δ) %ₘ X^H` is not what `den`
consumes). -/
theorem den_rd_liftV (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (hκ:w.1≤64) (φ:Vec B32 Row64)
    (hm:φ.1.Monic) (hn:nrm 255 φ≤3) :
    Lvm6.Subfield32.Deployed.WtE.den w ((N2 b).rd (liftV b φ).1 (liftV b φ).2) =
      Lvm6.Subfield32.Deployed.WtE.den w
        (fun u ↦ liftT b (fun u ↦ φ.2 u /ₘ φ.1) u %ₘ Lvm6.Subfield32.Deployed.vanF w.1):=by
  rw [rd_liftV b φ hm hn,den_mod w hκ]
end Lvm6.Whir.PQ.CNPD2
end
section
set_option autoImplicit false
namespace Lvm6.PQM1
open Polynomial Finset Lvm6.PQFields LeanVM.Parameters Lvm6.Whir.PQ Lvm6.Subfield32.Deployed
open scoped ENNReal
noncomputable def wGlueE0 (κ' ℓ' ko t h ks:ℕ) (w:WtE.Wt 0) (o:TailOutPQ E2 ks t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ',fun y ↦ w.2 y + ∑ k:Fin t,o.lam ^ ((k:ℕ) + 1) * colL (ko + 1) (o.ps k) y)
theorem den_wGlueE0 (ko ℓ h κ' ℓ' h' kq t c ks:ℕ) (hκ:0 + ℓ' + κ'=ko + 1)
    (hko:ko + 1 < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64) (hh':h'≤64) (hc:0 < c)
    (hch:c * h≤128) (ht:t≤(kq + 1) * c) (w:WtE.Wt 0) (hw:w.1=ko + 1)
    (o:TailOutPQ E2 ks t (2 ^ h)) :
    WtE.den (wGlueE0 κ' ℓ' ko t h ks w o) =
      glued0 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.lam o.ps:=by
  obtain ⟨κw,Φ⟩:=w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U=_
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued0,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.coe_comp,
    Function.comp_apply,LinearMap.sum_apply,smul_eq_mul]
  show _=denE (m:=0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) +
    ∑ k:Fin t,o.lam ^ ((k:ℕ) + 1) * Lvm6.Whir.evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE0,add_mul,Finset.sum_mul]
  ring_nf
theorem hglue_E0 {ko ℓ κ' ℓ' t h ks:ℕ} (hκ:0 + ℓ' + κ'=ko + 1) (w:WtE.Wt (0 + ℓ))
    (hw:wokE (ko + 1) ℓ w) (rs:List (Lvm6.Whir.Rnd E2)) (o:TailOutPQ E2 ks t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE0 κ' ℓ' ko t h ks (Lvm6.Whir.wFolds WtE ℓ rs w) o):=by
  refine ⟨rfl,?_⟩
  have hn:ℓ' + κ'=ko + 1:=by omega
  rw [hn]
  have hΦ:Lvm6.Whir.MA (ko + 1) (Lvm6.Whir.wFolds (m:=0) WtE ℓ rs w).2:=MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add hΦ (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))
noncomputable def M1:MidLvPQ WtE (2 ^ 22) 4 (2 ^ 22) 4 159 where
  L:=tailE2 11 4 22 8 4 22 4 21 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  Tf:=5701365485713713
  Ts:=2 ^ 64
  TQ:=1567002504826
  ht:=22
  wd:=32
  i:=1
  t₀:=1
  par:=Lvm6.Whir.parOfB 3196 Lvm6.Params17BS.levels 1
  vals:=valsE false 22 4 12 (by norm_num)
  wGlue:=wGlueE0 8 4 11 21 22 159
  word:=wordE false 1 (0 + 4) 22
  WOK:=wokE 12 4
variable (b:Module.Basis (Fin 4) B32 E2)
noncomputable abbrev ladH:LadPQ E2 WtE (2 ^ 23) (0 + 6):=Lvm6.Whir.PQ.Int.ladPQD M1 (Lvm6.Whir.PQ.CNPD2.V2 b)
theorem ladH_eq:ladH b = .mid Lvm6.Subfield32.XB.midB0 (.last2 M1 (Lvm6.Whir.PQ.CNPD2.V2 b)):=rfl
theorem M1_i:M1.i=1:=rfl
theorem M1_dom:M1.L.dom=domE 22 (by norm_num):=rfl
theorem M1_d:M1.L.d=2 ^ 12 - 1 + 4:=rfl
theorem M1_WOK:M1.WOK=wokE 12 4:=rfl
theorem M1_hn:2 ^ 22=2 ^ M1.ht:=rfl
theorem M1_dom1 : ∀ j,M1.L.dom j=algebraMap BF64 E2 (Lvm6.Subfield32.point j):=fun j ↦ by
  rw [M1_dom]; rfl
theorem M1_d1:1≤M1.L.d:=by show 1≤2 ^ 12 - 1 + 4; norm_num
open Lvm6.Whir (aOut eQry2T eQry2Tθ mchgX mchgM Amb) in
def MidHX:Prop :=
  ∀ x y,eQry2Tθ M1.L M1.TQ 1 133114 x y ≤
    eQry2Tθ M1.L M1.TQ 1 133114 0 0 + mchgX (Function.update (fun _ => (0,0)) M1.i (x,y))
open Lvm6.Whir (aOut eQry2T eQry2Tθ mchgX mchgM Amb treeA treeW treeH lvOf levelCheckB) in
/-- **`MidOKPQ` at the deployed level 1** (`εIB = 2023·2^-139`, start agreement `133114 − 4`): the leader's
level-1 fold rounds (`slackChecks`), the sample escape at `rowD` (`midSmp_D`), the list-free query escape at
`queryT[1]`, the list-free glue into `V2 b`, the leader's MCHG positions and ratio laws at tree 1 (`hM1_at`,
`hM2_at`); the ledger row `hX` is the premise `MidHX`. -/
theorem midOK_M1 (hX:MidHX) :
    MidOKPQ Lvm6.Params17BS.εIB_enn M1 (Lvm6.Whir.PQ.CNPD2.V2 b) (133114 - 4):=by
  have hc:=Lvm6.Whir.slackChecks
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true] at hc
  obtain ⟨hc1,ha1⟩:=hc 1 (by norm_num)
  have hc1':levelCheckB Lvm6.Params17BS.levels 1 3196=true:=hc1
  have ha1':Lvm6.Params17BS.admitsT 3196 5701365485713713=true:=ha1
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=Lvm6.Whir.levelRounds_okOfB (F:=E2) card_E2 hc1' ha1'
  have hN:LeanVM.Protocol.Whir.AffineCombiner.roundN (lvOf Lvm6.Params17BS.levels 1).1 (lvOf Lvm6.Params17BS.levels 1).2.1=2 ^ 22:=by
    decide +kernel
  have hD:LeanVM.Protocol.Whir.AffineCombiner.roundD (lvOf Lvm6.Params17BS.levels 1).1 (lvOf Lvm6.Params17BS.levels 1).2.2.1 =
      2 ^ 12 - 1 + 4:=by decide +kernel
  have hk:(lvOf Lvm6.Params17BS.levels 1).2.2.1=4:=by decide +kernel
  have hA:(lvOf Lvm6.Params17BS.levels 1).2.2.2.1=133114:=by decide +kernel
  rw [hN,hD,hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  rw [hA] at h5 h6
  have hA':aOut (fun s ↦ (M1.par s).A) (133114 - 4) M1.t₀ 4=133114:=h6
  have hq:eQry2T M1.L M1.TQ 1 133114≤Lvm6.Params17BS.εIB_enn :=
    eQry2T_tailE2_le (ko:=11) (ℓ:=4) (h:=22) (κ':=8) (ℓ':=4) (h':=22) (kq:=4) (t:=21)
      (c:=5) (hκ:=by norm_num) (hko:=by norm_num) (hℓ:=by norm_num) (hℓ':=by norm_num)
      (hh:=by norm_num) (hh':=by norm_num) (hc:=by norm_num) (hch:=by norm_num) (ht:=by norm_num)
      _ _ _ (by
      show 2048 * 1567002504826 * ((133114 - 1) ^ 21 * 2 ^ 128 + (21 + 2) * 1 * (2 ^ 22) ^ 21) ≤
        Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ 22) ^ 21
      decide +kernel)
  have hS:=Lvm6.Whir.PQ.Int.midSmp_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) rfl rfl
  have eA1:treeA 1=133114:=by decide
  have eW1:treeW 1=21:=by decide
  have eH1:treeH 1=22:=by decide
  have hM1:=Lvm6.Whir.hM1_at (i:=1) (by norm_num)
  have hM2:=Lvm6.Whir.hM2_at (i:=1) (by norm_num)
  rw [eA1,eW1] at hM1
  rw [eH1,eW1] at hM2
  exact {
    hTf:=by norm_num [M1]
    hTs:=le_rfl
    hTQ:=by norm_num [M1]
    hpar:=h1
    he:=h2
    heT:=h3
    hchain:=h4
    ha:=h5
    hstab:=fun cs c hl ↦ wordE_append false 1 (0 + 4) 22 cs c hl
    heS:=hS.1
    heST:=hS.2
    heQ:=by rw [hA']; exact hq.trans_lt Lvm6.Params17BS.εIB_lt_one
    heQT:=by rw [hA']; exact hq
    hi':=rfl
    hdom':=rfl
    hd':=by show 258≤2 ^ 8 - 1 + 4; norm_num
    hWH:=fun w hw rs hi ↦ hWH_E (ko:=11) (by norm_num) w hw rs hi
    hglue:=fun w hw rs o ↦ hglue_E0 (ko:=11) (by norm_num) w hw rs o
    den_wGlue:=fun w hw rs o ↦ den_wGlueE0 11 4 22 8 4 22 4 21 5 159 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Lvm6.Whir.wFolds WtE 4 rs w) (by rw [wFolds_fst]; exact hw.1) o
    hc:=by decide
    hch:=by decide
    ht:=by decide
    hpos_eq:=rfl
    hA:=by rw [hA']; norm_num
    hX:=by rw [hA']; exact hX
    hM1:=by rw [hA']; exact hM1
    hM2:=hM2
    hcom:=fun rs cs wd0 Wc _ hc0 hi ps rows r _ heq ↦
      hcom_valsE false 1 22 4 12 (by norm_num) rs cs wd0 Wc hc0 hi ps rows r heq }
open Lvm6.Whir (mchgX) in
def FinHX:Prop :=
  ∀ x,eTermθ (2 ^ 49) 9 (2 ^ 22) 696 x ≤
    eTermθ (2 ^ 49) 9 (2 ^ 22) 696 0 + mchgX (Function.update (fun _ => (0,0)) 2 (x,0))
open Lvm6.Whir.PQ.CNPD2 in
open Lvm6.Whir (treeA treeW) in
/-- **`FinOKPQ` at the deployed level 2** (`εIB = 2023·2^-139`): CN-PD2's cheap fields and `SmpCount`
(P17b), the projection escape (`finGam_D`) and the query escape (`finQry_D`) at `rowD`, the ratio law at tree 2
(`hM1_at`, `treeA 2 = 696`, `treeW 2 = 9`); the N2 shapes and the ledger row `hX` are premises. -/
theorem finOK_V2 (hinner:InnerASpec Lvm6.Params17BS.εIB_enn (V2 b) 22)
    (hinnerU:InnerASpecU Lvm6.Params17BS.εIB_enn (V2 b) 22) (hX:FinHX) :
    FinOKPQ Lvm6.Params17BS.εIB_enn (V2 b):=by
  have hγ:=Lvm6.Whir.PQ.Int.finGam_D (V2 b) rfl rfl rfl
  have hq:=Lvm6.Whir.PQ.Int.finQry_D (V2 b) rfl rfl rfl
  have eA2:treeA 2=696:=by decide
  have eW2:treeW 2=9:=by decide
  have hM1:=Lvm6.Whir.hM1_at (i:=2) (by norm_num)
  rw [eA2,eW2] at hM1
  exact {
    hTγ:=hTγ_V2 b
    hTq:=hTq_V2 b
    hsmp:=smpCount_V2 b
    heγ:=hγ.1
    heγT:=hγ.2
    hinner:=hinner
    hinnerU:=hinnerU
    hc:=hc_V2 b
    hch:=hch_V2 b
    ht:=ht_V2 b
    hpos_eq:=hpos_V2 b
    hA:=hA_V2 b
    heq:=hq.1
    heqT:=hq.2
    hX:=hX
    hM1:=hM1
    hcom:=hcom_V2 b
    hdom:=hdom_V2 b }
theorem ladOK_last2 (hinner:InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm:MidHX) (hXf:FinHX) :
    LadOKPQ Lvm6.Params17BS.εIB_enn
      (LadPQ.last2 M1 (Lvm6.Whir.PQ.CNPD2.V2 b):LadPQ E2 WtE (2 ^ 22) (0 + 4)) 22 (133114 - 4) :=
  ⟨⟨rfl,fun _ ↦ midOK_M1 b hXm⟩,⟨rfl,fun _ ↦ finOK_V2 b hinner hinnerU hXf⟩⟩
theorem ladOK_ladH (hinner:InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm:MidHX) (hXf:FinHX) :
    LadOKPQ Lvm6.Params17BS.εIB_enn (ladH b) 23 (745553 - 6) :=
  Lvm6.Whir.PQ.Int.ladOK_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) M1_i M1_dom M1_d M1_WOK
    (ladOK_last2 b hinner hinnerU hXm hXf)
theorem seamDoom_ladH (hinner:InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm:MidHX) (hXf:FinHX) :
    SeamDoom (whirPQ (ladH b)) :=
  Lvm6.Whir.PQ.Int.seamDoom_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) M1_hn (ladOK_ladH b hinner hinnerU hXm hXf)
theorem seamGood_ladH (hinner:InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) (hXm:MidHX) (hXf:FinHX) :
    SeamGood (whirPQ (ladH b)) (GWPQ (ladH b)) :=
  Lvm6.Whir.PQ.Int.seamGood_D M1 (Lvm6.Whir.PQ.CNPD2.V2 b) M1_hn (ladOK_ladH b hinner hinnerU hXm hXf)
open Lvm6.Whir (eQry2Tθ mchgX mchgEps1 mchgEps2 mchgW1 mchgP2 treeA treeW treeH thrP) in
open Lvm6.Params17BS (nextList) in
theorem midHX_holds:MidHX:=by
  intro x y
  have eA:treeA 1=133114:=by decide
  have eW:treeW 1=21:=by decide
  have eH:treeH 1=22:=by decide
  have eT:Lvm6.Params17BS.mchgQT.getD 1 0=1567002504826:=by decide
  have hL:1≤nextList 1:=by decide +kernel
  have key : ∀ x,thrP 1567002504826 * (((133114 - 1 + x:ℕ):ℝ≥0∞) / ((2 ^ 22:ℕ):ℝ≥0∞)) ^ 21 =
      mchgEps1 1 * mchgW1 1 x:=by
    intro x
    have hne:((treeA 1 - 1:ℕ):ℝ≥0∞)≠0:=Lvm6.Whir.treeA_cast_ne_zero (by norm_num)
    unfold mchgEps1 mchgW1
    rw [eA] at hne ⊢
    rw [eW,eH,eT,mul_assoc,← mul_pow]
    congr 2
    simp only [div_eq_mul_inv]
    rw [show ∀ a b c d:ℝ≥0∞,a * b * (c * d)=c * b * (a * d) by intros; ring,
      ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _),mul_one]
  have eP : ∀ y,(((2 ^ 22 + y:ℕ):ℝ≥0∞) / ((2 ^ 22:ℕ):ℝ≥0∞)) ^ 21=mchgP2 1 y:=by
    intro y; unfold mchgP2; rw [eH,eW]
  have ha:thrP 1567002504826 * ((((21 + 2) * 1:ℕ):ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞))≤mchgEps2 1:=by
    unfold mchgEps2
    rw [eW,eT,card_E2,← mul_div_assoc]
    push_cast
    gcongr
    · exact_mod_cast (show (23:ℕ)≤23 * nextList 1 by omega)
    · norm_num
  show thrP 1567002504826 * ((((21 + 2) * 1:ℕ):ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞) *
      (((2 ^ 22 + y:ℕ):ℝ≥0∞) / ((2 ^ 22:ℕ):ℝ≥0∞)) ^ 21 +
      (((133114 - 1 + x:ℕ):ℝ≥0∞) / ((2 ^ 22:ℕ):ℝ≥0∞)) ^ 21) ≤
    thrP 1567002504826 * ((((21 + 2) * 1:ℕ):ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞) *
      (((2 ^ 22 + 0:ℕ):ℝ≥0∞) / ((2 ^ 22:ℕ):ℝ≥0∞)) ^ 21 +
      (((133114 - 1 + 0:ℕ):ℝ≥0∞) / ((2 ^ 22:ℕ):ℝ≥0∞)) ^ 21) +
    mchgX (Function.update (fun _ => (0,0)) 1 (x,y))
  rw [Lvm6.Whir.mchgX_update (by norm_num),mul_add,mul_add,key,key,eP,eP,Lvm6.Whir.mchgP2_zero,
    Lvm6.Whir.mchgW1_zero (by norm_num),← mul_assoc,← mul_assoc,mul_one,mul_one]
  generalize thrP 1567002504826 * ((((21 + 2) * 1:ℕ):ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞))=a at ha ⊢
  have hp:=Lvm6.Whir.one_le_mchgP2 1 y
  have hw:=Lvm6.Whir.one_le_mchgW1 (i:=1) (by norm_num) x
  generalize mchgP2 1 y=p at hp ⊢
  generalize mchgW1 1 x=w at hw ⊢
  rw [mul_one]
  calc a * p + mchgEps1 1 * w=a + mchgEps1 1 + mchgEps1 1 * (w - 1) + a * (p - 1):=by
        conv_lhs => rw [← add_tsub_cancel_of_le hp,← add_tsub_cancel_of_le hw]
        ring
    _≤a + mchgEps1 1 + (mchgEps1 1 * (w - 1) + mchgEps2 1 * (p - 1)):=by
        rw [add_assoc (a + mchgEps1 1)]
        gcongr
open Lvm6.Whir (mchgX mchgEps1 mchgW1 treeA treeW treeH thrP) in
theorem finHX_holds:FinHX:=by
  intro x
  have eA:treeA 2=696:=by decide
  have eW:treeW 2=9:=by decide
  have eH:treeH 2=22:=by decide
  have eT:Lvm6.Params17BS.mchgQT.getD 2 0=2 ^ 49:=by decide
  have key : ∀ x,eTermθ (2 ^ 49) 9 (2 ^ 22) 696 x=mchgEps1 2 * mchgW1 2 x:=by
    intro x
    have hne:((treeA 2 - 1:ℕ):ℝ≥0∞)≠0:=Lvm6.Whir.treeA_cast_ne_zero (by norm_num)
    unfold eTermθ mchgEps1 mchgW1
    rw [eA] at hne ⊢
    rw [eW,eH,eT,mul_assoc,← mul_pow]
    congr 2
    simp only [div_eq_mul_inv]
    rw [show ∀ a b c d:ℝ≥0∞,a * b * (c * d)=c * b * (a * d) by intros; ring,
      ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _),mul_one]
  refine le_of_eq ?_
  rw [key,key,Lvm6.Whir.mchgW1_zero (by norm_num),Lvm6.Whir.mchgX_update (by norm_num),
    Lvm6.Whir.mchgP2_zero,tsub_self,mul_zero,add_zero]
  conv_lhs => rw [← add_tsub_cancel_of_le (Lvm6.Whir.one_le_mchgW1 (i:=2) (by norm_num) x)]
  ring
theorem ladOK_ladH' (hinner:InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) :
    LadOKPQ Lvm6.Params17BS.εIB_enn (ladH b) 23 (745553 - 6) :=
  ladOK_ladH b hinner hinnerU midHX_holds finHX_holds
theorem seams_ladH (hinner:InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22) :
    SeamDoom (whirPQ (ladH b))∧SeamGood (whirPQ (ladH b)) (GWPQ (ladH b)) :=
  ⟨seamDoom_ladH b hinner hinnerU midHX_holds finHX_holds,seamGood_ladH b hinner hinnerU midHX_holds finHX_holds⟩
end Lvm6.PQM1
end
section
set_option autoImplicit false
namespace Lvm6.BipBridge.PQ
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Params17BS (mchgDrawC mchgDrawKq queryT mchgQT)
open Lvm6.Whir (drawDig)
open Lvm6.BipBridge
theorem mchgSubOK_of_noCapOpn {α:Type} {p:VerifierProgram α} {n0:ℕ} (hp:NoCapOpn p) :
    MchgSubOK p n0 :=
  ⟨fun _ l ht w k _ ha => absurd ha (hp.noCommit l ht w k),fun _ l i ps k _ ha => absurd ha (hp.noQuery l i ps k),
    fun l i ps k ha => absurd ha (hp.noQuery l i ps k)⟩
theorem noCapOpn_ite (c:Prop) [Decidable c] {α:Type} (a:α) :
    NoCapOpn (if c then VerifierProgram.ret a else (VerifierProgram.fail:VerifierProgram α)):=by
  split
  · exact noCapOpn_ret a
  · exact noCapOpn_fail
theorem mchgSubOK_grpQuery {β:Type} (TQ k i n0:ℕ) (pos:List E2→List ℕ)
    (afterQ:List E2→List (List K)→VerifierProgram β)
    (hi3:i < 3) (hin:i < n0) (hk:mchgDrawKq i≤k) (hTQ:TQ=mchgQT.getD i 0)
    (hlenP : ∀ qv,(pos qv).length≤(mchgDrawKq i + 1) * mchgDrawC i)
    (hpos : ∀ qv r (hr:r < (pos qv).length),(pos qv)[r] % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (qv.getD (r / mchgDrawC i) 0) (r % mchgDrawC i)).val)
    (hAfterSub : ∀ qv rows,MchgSubOK (afterQ qv rows) n0)
    (hshape : ∀ qv rows,(∃ k',afterQ qv rows = .read k')∨(∃ b,afterQ qv rows = .ret b) ∨
      afterQ qv rows = .fail)
    (hdet : ∀ qv rows₁ rows₂ e,(afterQ qv rows₁).after [Ev.read e]≠some .fail →
      (afterQ qv rows₂).after [Ev.read e]≠some .fail →
      (afterQ qv rows₁).after [Ev.read e]=(afterQ qv rows₂).after [Ev.read e]) :
    MchgSubOK (Lvm6.Whir.chalE2T.grpT TQ k >>= fun qv =>
      VerifierProgram.queryOpenings i (pos qv) >>= afterQ qv) n0:=by
  let cont:List E2→VerifierProgram β:=fun qv => VerifierProgram.queryOpenings i (pos qv) >>= afterQ qv
  change MchgSubOK (Lvm6.Whir.chalE2T.grpT TQ k >>= cont) n0
  refine ⟨?_,?_,?_⟩
  · intro h_pre l ht' w' k' hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q,hq,heq⟩ | ⟨qv,l₁,l₂,rfl,h1,hl2,h2⟩
    · cases q with
      | ret qv => simp [cont,VerifierProgram.queryOpenings,VerifierProgram.bind] at heq
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,VerifierProgram.after] at h2
          have hlen:(commits (h_pre ++ l₁ ++ [Ev.query rows])).length=n0:=by
            rw [VerifierProgram.commits_app,VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits,hn0]
          simpa [List.append_assoc] using
            (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k' hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,VerifierProgram.after] at h2
  · intro h_pre l i' ps k' hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q,hq,heq⟩ | ⟨qv,l₁,l₂,rfl,h1,hl2,h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc,x,c0,cs,hlen,hpow,rfl,rfl⟩:=grp6T_after_ret TQ k hq
        simp only [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨hi',rfl,-⟩:=heq
        have htr:trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample)=c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr,VerifierProgram.commits_app,hc,List.append_nil,hn0,hi']
        refine ⟨hi3,hin,hlenP _,by simp only [List.length_cons,hlen]; omega,by rwa [← hTQ],?_⟩
        intro r hr
        rw [hpos _ r hr]
        have hdiv:r / mchgDrawC i < mchgDrawKq i + 1:=by
          have hcpos:0 < mchgDrawC i:=by
            rcases (show i=0∨i=1∨i=2 by omega) with rfl | rfl | rfl <;> decide
          exact (Nat.div_lt_iff_lt_mul hcpos).mpr (lt_of_lt_of_le hr (hlenP _))
        have hgd:(e2OfE c0 :: cs.map e2OfE).getD (r / mchgDrawC i) 0 =
            e2OfE ((c0 :: cs).getD (r / mchgDrawC i) 0):=by
          cases hq':r / mchgDrawC i with
          | zero => rfl
          | succ m =>
            have hm:m < cs.length:=by omega
            simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_map,
              List.getElem?_eq_getElem hm,Option.map_some,Option.getD_some]
        rw [hgd]
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,VerifierProgram.after] at h2
          have hlen:(commits (h_pre ++ l₁ ++ [Ev.query rows])).length=n0:=by
            rw [VerifierProgram.commits_app,VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits,hn0]
          simpa [List.append_assoc] using
            (hAfterSub qv rows).hQuery (h_pre ++ l₁ ++ [Ev.query rows]) l₂' i' ps k' hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,VerifierProgram.after] at h2
  · intro l i' ps k' ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q,hq,heq⟩ | ⟨qv,_,l₂,_,_,hl2,h2⟩
    · cases q with
      | ret qv =>
        simp only [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-,-,rfl⟩:=heq
        exact ⟨fun rows => hshape qv rows,fun rows₁ rows₂ e => hdet qv rows₁ rows₂ e⟩
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,VerifierProgram.after] at h2
          exact (hAfterSub qv rows).hAfterQ l₂' i' ps k' h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont,VerifierProgram.queryOpenings,Bind.bind,VerifierProgram.bind,VerifierProgram.after] at h2
structure SubPQ {n ℓ n' ℓ' ks:ℕ} (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks):Prop where
  ht1:M1.ht=22
  wd1:M1.wd=32
  i1:M1.i=1
  TQ1:M1.TQ=mchgQT.getD 1 0
  kq1:mchgDrawKq 1≤M1.L.kq + 1
  t1:M1.L.t≤(mchgDrawKq 1 + 1) * mchgDrawC 1
  pos1 : ∀ (qv:List E2) (k:Fin M1.L.t),(Lvm6.Whir.qPos M1.L qv k:ℕ) % 2 ^ mchgTreeHt 1 =
    (drawDig (mchgTreeHt 1) (qv.getD (k.val / mchgDrawC 1) 0) (k.val % mchgDrawC 1)).val
  i2:V2.i=2
  Tq2:V2.Tq=mchgQT.getD 2 0
  kq2:mchgDrawKq 2≤V2.kq
  t2:V2.t≤(mchgDrawKq 2 + 1) * mchgDrawC 2
  pos2 : ∀ (qv:List E2) (k:Fin V2.t),(V2.pos (Lvm6.Whir.gv qv) k:ℕ) % 2 ^ mchgTreeHt 2 =
    (drawDig (mchgTreeHt 2) (qv.getD (k.val / mchgDrawC 2) 0) (k.val % mchgDrawC 2)).val
  inner : ∀ w σ s v,NoCapOpn (V2.inner w σ s v)
theorem shape_22_32:(2 < 3∧22=mchgTreeHt 2∧V.capOfL Cert.levs3 22 32=0 ∧
    8 * min (V.occL Cert.levs3 22 32) 32=mchgLeafBytes 2):=by
  decide +kernel
theorem termPQ_subOK {n' ℓ' ks:ℕ} (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks)
    (hi:V2.i=2) (hTq:V2.Tq=mchgQT.getD 2 0) (hkq:mchgDrawKq 2≤V2.kq)
    (ht:V2.t≤(mchgDrawKq 2 + 1) * mchgDrawC 2)
    (hpos : ∀ (qv:List E2) (k:Fin V2.t),(V2.pos (Lvm6.Whir.gv qv) k:ℕ) % 2 ^ mchgTreeHt 2 =
      (drawDig (mchgTreeHt 2) (qv.getD (k.val / mchgDrawC 2) 0) (k.val % mchgDrawC 2)).val)
    (s:Fin (ks + 1)→E2) (v:List E2) (b:V2.β) :
    MchgSubOK (Lvm6.Whir.PQ.termPQ Lvm6.Whir.chalE2T V2 s v b) 3:=by
  rw [Lvm6.Whir.PQ.termPQ,hi]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun γv =>
    mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun rv =>
      mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ =>
        mchgSubOK_grpQuery V2.Tq V2.kq 2 3 _ _ (by decide) (by decide) hkq hTq ?_ ?_ ?_ ?_ ?_
  · intro qv; simpa [List.length_ofFn] using ht
  · intro qv r hr
    simp only [List.length_ofFn] at hr
    simp only [List.getElem_ofFn]
    exact hpos qv ⟨r,hr⟩
  · intro qv rows
    exact mchgSubOK_of_noCapOpn (noCapOpn_ite _ _)
  · intro qv rows
    split_ifs
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inr (.inr rfl)
  · intro qv rows₁ rows₂ e _ _
    split_ifs <;> rfl
theorem last2_subOK {n ℓ n' ℓ' ks:ℕ} (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks) (hS:SubPQ M1 V2)
    (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ:E2) :
    MchgSubOK (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.last2 M1 V2) w σ) 2:=by
  rw [Lvm6.Whir.PQ.ladPQP]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs => ?_
  have hRetBind : ∀ {α β:Type} (a:α) (f:α→VerifierProgram β),
      VerifierProgram.bind (.ret a) f=f a:=fun _ _ => rfl
  unfold Lvm6.Whir.PQ.tailPQ
  simp only [Bind.bind,Pure.pure,VerifierProgram.bind_assoc,hRetBind]
  rw [hS.ht1,hS.wd1,hS.i1]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun hi =>
    mchgSubOK_commit_sep 22 32 2 _ shape_22_32 fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun sv =>
        mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
          mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun v =>
          mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ =>
            mchgSubOK_grpQuery M1.TQ (M1.L.kq + 1) 1 3 _ _ (by decide) (by decide) hS.kq1 hS.TQ1 ?_ ?_ ?_ ?_ ?_
  · intro qv; simpa [List.length_ofFn] using hS.t1
  · intro qv r hr
    simp only [List.length_ofFn] at hr
    simp only [List.getElem_ofFn]
    exact hS.pos1 qv ⟨r,hr⟩
  · intro qv rows
    refine mchgSubOK_bind_noCapOpn noCapOpn_readF fun cSum =>
      mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ => ?_
    unfold Lvm6.Whir.PQ.finPQP
    exact mchgSubOK_bind_noCapOpn (hS.inner _ _ _ _) fun b =>
      termPQ_subOK V2 hS.i2 hS.Tq2 hS.kq2 hS.t2 hS.pos2 _ _ b
  · intro qv rows
    exact .inl ⟨_,rfl⟩
  · intro qv rows₁ rows₂ e hne1 hne2
    simp only [Lvm6.Whir.readF,Lvm6.Whir.chalE2T,Lvm6.Whir.chalE2,VerifierProgram.readScalar,
      Bind.bind,Pure.pure,VerifierProgram.bind,VerifierProgram.after,VerifierProgram.require] at hne1 hne2 ⊢
    split_ifs at hne1 hne2 ⊢
    · rfl
    · exact absurd rfl hne2
    · exact absurd rfl hne1
    · exact absurd rfl hne1
theorem midPQ_subOK {n ℓ n' ℓ':ℕ}
    (M:Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest:Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE n' ℓ')
    (i:ℕ) (hi_eq:M.i=i) (hi3:i < 3) (hi1:i + 1 < 3)
    (hsh:M.ht=mchgTreeHt (i + 1)∧V.capOfL Cert.levs3 M.ht M.wd=0 ∧
      8 * min (V.occL Cert.levs3 M.ht M.wd) M.wd=mchgLeafBytes (i + 1))
    (hTQ:M.TQ=mchgQT.getD i 0) (hkq:M.L.kq=mchgDrawKq i)
    (htle:M.L.t≤(mchgDrawKq i + 1) * mchgDrawC i)
    (hpos : ∀ (qv:List E2) (k:Fin M.L.t),
      (Lvm6.Whir.qPos M.L qv k:ℕ) % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (qv.getD (k.val / mchgDrawC i) 0) (k.val % mchgDrawC i)).val)
    (hrest : ∀ w' σ',MchgSubOK (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w' σ') (i + 2))
    (w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ:E2) :
    MchgSubOK (Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) (i + 1):=by
  rw [Lvm6.Whir.PQ.ladPQP]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs => ?_
  have hAssoc:(Lvm6.Whir.tailP2 M.L Lvm6.Whir.chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs) >>= fun o =>
        Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w) o)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)) =
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.L.nh >>= fun hi =>
        VerifierProgram.readCommitment M.ht M.wd >>= fun _ =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        Lvm6.Whir.chalE2T.grpT M.TO ((M.L.ko + 1) + M.L.ko) >>= fun zv =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y' =>
        Lvm6.Whir.chalE2T.grpT M.TQ (M.L.kq + 1) >>= fun qv =>
        VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k:ℕ)) >>= fun rows =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun cSum =>
        VerifierProgram.require (cSum = ∑ k:Fin M.L.t,(Lvm6.Whir.qLam M.L qv) ^ ((k:ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k) >>= fun _ =>
        Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
            ⟨hi,(Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1,(Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
              y,y',Lvm6.Whir.qPos M.L qv,Lvm6.Whir.qLam M.L qv,cSum⟩)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' (Lvm6.Whir.qLam M.L qv) cSum)):=by
    unfold Lvm6.Whir.tailP2
    have hRetBind : ∀ {α β:Type} (a:α) (f:α→VerifierProgram β),
        VerifierProgram.bind (.ret a) f=f a:=fun _ _ => rfl
    simp only [Bind.bind,Pure.pure,VerifierProgram.bind_assoc,hRetBind]
  rw [hAssoc]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun hi =>
    mchgSubOK_commit_sep M.ht M.wd (i + 1) _ ⟨hi1,hsh⟩ fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun zv =>
        mchgSubOK_bind_noCapOpn noCapOpn_readF fun y =>
          mchgSubOK_bind_noCapOpn noCapOpn_readF fun y' => ?_
  let mkNext:List E2→E2→VerifierProgram Bool:=fun qv cSum =>
    Lvm6.Whir.PQ.ladPQP Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
      (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
        ⟨hi,(Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1,(Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
          y,y',Lvm6.Whir.qPos M.L qv,Lvm6.Whir.qLam M.L qv,cSum⟩)
      (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' (Lvm6.Whir.qLam M.L qv) cSum)
  let afterQ:List E2→List (List K)→VerifierProgram Bool:=fun qv rows =>
    Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun cSum =>
    VerifierProgram.require (cSum = ∑ k:Fin M.L.t,(Lvm6.Whir.qLam M.L qv) ^ ((k:ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k) >>= fun _ =>
    mkNext qv cSum
  let cont:List E2→VerifierProgram Bool:=fun qv =>
    VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k:ℕ)) >>= afterQ qv
  have hAfterSub : ∀ qv rows,MchgSubOK (afterQ qv rows) (i + 2):=fun qv rows =>
    mchgSubOK_bind_noCapOpn noCapOpn_readF fun cSum =>
      mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ => hrest _ _
  refine ⟨?_,?_,?_⟩
  · intro h_pre l ht' w' k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q,hq,heq⟩ | ⟨qv,l₁,l₂,rfl,h1,hl2,h2⟩
    · cases q with
      | ret qv => simp [cont,VerifierProgram.queryOpenings,VerifierProgram.bind] at heq
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,VerifierProgram.after] at h2
          have hlen:(commits (h_pre ++ l₁ ++ [Ev.query rows])).length=i + 2:=by
            rw [VerifierProgram.commits_app,VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits,hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,VerifierProgram.after] at h2
  · intro h_pre l i' ps k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q,hq,heq⟩ | ⟨qv,l₁,l₂,rfl,h1,hl2,h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc,x,c0,cs,hlen,hpow,rfl,rfl⟩:=grp6T_after_ret M.TQ (M.L.kq + 1) hq
        simp only [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨rfl,rfl,-⟩:=heq
        have htr:trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample)=c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr,VerifierProgram.commits_app,hc,List.append_nil,hn0,hi_eq]
        refine ⟨hi3,by omega,by simpa using htle,by simp [hlen,hkq],by rwa [← hTQ],?_⟩
        intro r hr
        simp only [List.length_ofFn] at hr
        simp only [List.getElem_ofFn]
        rw [hpos (e2OfE c0 :: cs.map e2OfE) ⟨r,hr⟩]
        have hdiv:r / mchgDrawC i < mchgDrawKq i + 1:=by
          have hcpos:0 < mchgDrawC i:=by
            rcases (show i=0∨i=1∨i=2 by omega) with rfl | rfl | rfl <;> decide
          exact (Nat.div_lt_iff_lt_mul hcpos).mpr (lt_of_lt_of_le hr htle)
        have hgd:(e2OfE c0 :: cs.map e2OfE).getD (r / mchgDrawC i) 0=e2OfE ((c0 :: cs).getD (r / mchgDrawC i) 0):=by
          cases hq':r / mchgDrawC i with
          | zero => rfl
          | succ m =>
            have hm:m < cs.length:=by omega
            simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_map,
              List.getElem?_eq_getElem hm,Option.map_some,Option.getD_some]
        rw [hgd]
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,VerifierProgram.after] at h2
          have hlen:(commits (h_pre ++ l₁ ++ [Ev.query rows])).length=i + 2:=by
            rw [VerifierProgram.commits_app,VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits,hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hQuery (h_pre ++ l₁ ++ [Ev.query rows]) l₂' i' ps k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,VerifierProgram.after] at h2
  · intro l i' ps k ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q,hq,heq⟩ | ⟨qv,_,l₂,_,_,hl2,h2⟩
    · cases q with
      | ret qv =>
        simp only [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-,-,rfl⟩:=heq
        refine ⟨fun rows => .inl ⟨_,rfl⟩,fun rows₁ rows₂ e hne1 hne2 => ?_⟩
        simp only [afterQ,Lvm6.Whir.readF,Lvm6.Whir.chalE2T,Lvm6.Whir.chalE2,VerifierProgram.readScalar,
          Bind.bind,Pure.pure,VerifierProgram.bind,VerifierProgram.after,VerifierProgram.require] at hne1 hne2 ⊢
        split_ifs at hne1 hne2 ⊢
        · rfl
        · exact absurd rfl hne2
        · exact absurd rfl hne1
        · exact absurd rfl hne1
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,VerifierProgram.after] at h2
          exact (hAfterSub qv rows).hAfterQ l₂' i' ps k h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont,VerifierProgram.queryOpenings,VerifierProgram.bind,VerifierProgram.after] at h2
theorem whirPQ_subOK {n'' ℓ'' ks:ℕ}
    (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks) (hS:SubPQ M1 V2) (cl:StackClaim6) :
    MchgSubOK (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2) cl) 1:=by
  unfold Lvm6.Whir.PQ.whirPQ Lvm6.Whir.PQ.Int.ladPQD
  refine midPQ_subOK Lvm6.Subfield32.XB.midB0 _ 0 rfl (by decide) (by decide)
    ⟨rfl,by decide +kernel,by decide +kernel⟩ rfl rfl (by decide) ?_ (fun w σ => last2_subOK M1 V2 hS w σ) _ _
  intro qv k
  simp only [Lvm6.Whir.qPos,Lvm6.Subfield32.XB.midB0,Lvm6.Subfield32.Deployed.midB0L,
    Lvm6.Subfield32.Deployed.midEOfWS,Lvm6.Subfield32.Deployed.tailE2,Lvm6.Whir.posE2,mchgTreeHt,mchgDrawC,
    drawDig]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
end Lvm6.BipBridge.PQ
end
section
/-!
# Adaptive to non-adaptive specifications (CN-SEAM)
An adaptive MCHG specification `ASpecAt θ p Pre Post ε` covers an adversary who, before every challenge, picks a
multi-valued row snapshot within the ambiguity budget `θ`, and opens rows from it. The non-adaptive `Spec` answers
every opening canonically from the committed words (`answer`). The canonical answer is the adversary who always
picks the *canonical snapshot* (`canon`: the committed row, a singleton), which is within every budget. So a
non-adaptive run is an adaptive run, as soon as every committed word is well-shaped (a snapshot row must have the
committed width, the canonical answer need not).
* `WSc h`: every commitment of `h` is well-shaped (every commitment made inside a run is, by `Reach.commit`).
* `Spec.ofASpecAt`: `ASpecAt θ p Pre Post ε` and `Pre ⇒ WSc` give `Spec p Pre Post ε 0 0`, at the same `ε`.
* `Spec.ofASpecFam`: the family's member at the zero budget (`mchgX_zero`) gives `Spec p Pre Post ε 0 0`.
* `Spec.ofASpecFamNil`: at `Pre h := h = []` (whole programs) the `WSc` premise is automatic.
-/
set_option autoImplicit false
namespace Lvm6.Whir.Conv
open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram Finset
open scoped ENNReal
def WSc (h:List Ev):Prop := ∀ c∈commits h,WellShaped c.2.1 c.2.2
theorem wsc_nil:WSc []:=fun c hc ↦ by simp [commits] at hc
noncomputable def canon (h:List Ev):Snap:=fun i p ↦
  match (commits h)[i]? with
  | some (_,wd,W) => if (W p).length=wd then {W p} else ∅
  | none => ∅
def nTr:List Ev→ℕ
  | [] => 0
  | Ev.sample _ :: es => nTr es + 1
  | Ev.query _ :: es => nTr es
  | _ :: _ => 0
noncomputable def cσ (h₀ l:List Ev):List Snap:=List.replicate (nTr l.reverse) (canon (h₀ ++ l))
theorem commits_snoc (h:List Ev) (e:Ev):commits (h ++ [e])=commits h ++ commits [e] :=
  VerifierProgram.commits_app h [e]
theorem canon_sample (h:List Ev) (c:E):canon (h ++ [Ev.sample c])=canon h:=by
  unfold canon; rw [commits_snoc]; simp [commits]
theorem canon_query (h:List Ev) (rows:List (List K)):canon (h ++ [Ev.query rows])=canon h:=by
  unfold canon; rw [commits_snoc]; simp [commits]
theorem cσ_nil (h₀:List Ev):cσ h₀ []=[]:=rfl
theorem cσ_read (h₀ l:List Ev) (x:E):cσ h₀ (l ++ [Ev.read x])=[]:=by simp [cσ,nTr]
theorem cσ_grind (h₀ l:List Ev) (b:ℕ):cσ h₀ (l ++ [Ev.grind b])=[]:=by simp [cσ,nTr]
theorem cσ_commit (h₀ l:List Ev) (ht w:ℕ) (word:LeanVM.Protocol.Compile.Word) :
    cσ h₀ (l ++ [Ev.commit ht w word])=[]:=by simp [cσ,nTr]
theorem cσ_sample (h₀ l:List Ev) (c:E) :
    cσ h₀ (l ++ [Ev.sample c])=cσ h₀ l ++ [canon (h₀ ++ l)]:=by
  unfold cσ
  rw [← List.append_assoc,canon_sample]
  simp [nTr,List.replicate_succ']
theorem cσ_query (h₀ l:List Ev) (rows:List (List K)):cσ h₀ (l ++ [Ev.query rows])=cσ h₀ l:=by
  unfold cσ
  rw [← List.append_assoc,canon_query]
  simp [nTr]
theorem cσ_endsMove (h₀:List Ev) {l:List Ev} (hne:l≠[]) (hm:EndsMove l):cσ h₀ l=[]:=by
  rcases List.eq_nil_or_concat l with rfl | ⟨L,b,rfl⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append]
    cases b with
    | read x => exact cσ_read h₀ L x
    | grind b => exact cσ_grind h₀ L b
    | commit ht w word => exact cσ_commit h₀ L ht w word
    | sample c => simp [EndsMove] at hm
    | query rows => simp [EndsMove] at hm
theorem snapOK_canon (θ:Amb) (h:List Ev):SnapOKθ θ h (canon h):=by
  intro i ht wd W hc
  have hσ : ∀ p,canon h i p=if (W p).length=wd then {W p} else ∅ := fun p ↦ by simp only [canon,hc]
  refine ⟨fun p r hr ↦ ?_,?_,?_⟩
  · rw [hσ] at hr
    split_ifs at hr with hw
    · rw [Finset.mem_singleton] at hr; subst hr; exact hw
    · simp at hr
  · refine le_trans (le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))) (Nat.zero_le _)
    rintro p - ⟨r,hr,hne⟩
    rw [hσ] at hr
    split_ifs at hr
    · rw [Finset.mem_singleton] at hr; exact hne hr
    · simp at hr
  · calc (∑ p∈Finset.range (2 ^ ht),(canon h i p).card) ≤ ∑ _p∈Finset.range (2 ^ ht),1 :=
          Finset.sum_le_sum fun p _ ↦ by rw [hσ]; split_ifs <;> simp
      _=2 ^ ht:=by simp
      _≤2 ^ ht + (θ i).2:=Nat.le_add_right _ _
theorem ansOK_canon {h:List Ev} (hw:WSc h) (n:ℕ) {i:ℕ} {ps:List ℕ} {rows:List (List K)}
    (ha:answer h i ps=some rows):AnsOK h (List.replicate n (canon h)) i ps rows:=by
  unfold answer at ha
  cases hc:(commits h)[i]? with
  | none => rw [hc] at ha; cases ha
  | some c =>
    obtain ⟨ht,wd,W⟩:=c
    rw [hc] at ha
    simp only [Option.map_some,Option.some.injEq] at ha
    subst ha
    have hW:WellShaped wd W:=hw _ (List.mem_of_getElem? hc)
    refine ⟨ht,wd,W,hc,by simp,fun r hr ↦ ?_⟩
    have hrow:(ps.map fun p ↦ W (p % 2 ^ ht)).getD r []=W (ps[r] % 2 ^ ht):=by
      simp [List.getD_eq_getElem?_getD,hr]
    rw [hrow]
    split
    · rename_i σ hσ
      rw [List.getElem?_replicate] at hσ
      split_ifs at hσ
      · cases hσ
        simp [canon,hc,hW (ps[r] % 2 ^ ht)]
    · rfl
theorem wsc_reach {α:Type} {p:VerifierProgram α} {h₀ l:List Ev} (hw:WSc h₀) (hr:p.Reach h₀ l) :
    WSc (h₀ ++ l):=by
  induction hr with
  | nil => simpa using hw
  | read x _ _ ih =>
    intro c hc; rw [← List.append_assoc,commits_snoc] at hc; simp only [commits,List.append_nil] at hc
    exact ih c hc
  | sample c _ _ ih =>
    intro c' hc; rw [← List.append_assoc,commits_snoc] at hc; simp only [commits,List.append_nil] at hc
    exact ih c' hc
  | grind _ _ ih =>
    intro c hc; rw [← List.append_assoc,commits_snoc] at hc; simp only [commits,List.append_nil] at hc
    exact ih c hc
  | commit word _ _ hws ih =>
    intro c hc; rw [← List.append_assoc,commits_snoc] at hc
    simp only [commits,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih c hc
    · exact hws
  | query _ _ _ ih =>
    intro c hc; rw [← List.append_assoc,commits_snoc] at hc; simp only [commits,List.append_nil] at hc
    exact ih c hc
/-- **A non-adaptive run is an adaptive run** with the canonical snapshots, at every budget. -/
theorem areach_canon (θ:Amb) {α:Type} {p:VerifierProgram α} {h₀ l:List Ev} (hw:WSc h₀)
    (hr:p.Reach h₀ l):AReachθ θ p h₀ [] l (cσ h₀ l):=by
  induction hr with
  | nil => exact .nil
  | read x _ ha ih => rw [cσ_read]; exact ih.read x ha
  | sample c hr' ha ih =>
    rw [cσ_sample]; exact ih.sample _ c ha (snapOK_canon θ _)
  | grind _ ha ih => rw [cσ_grind]; exact ih.grind ha
  | commit word _ ha hws ih => rw [cσ_commit]; exact ih.commit word ha hws
  | query hr' ha hans ih =>
    rw [cσ_query]; exact ih.query ha (ansOK_canon (wsc_reach hw hr') _ hans)
end Lvm6.Whir.Conv
namespace LeanVM.Protocol.Compile.Spec
open LeanVM.Parameters LeanVM.Protocol.Compile VerifierProgram Lvm6.Whir Lvm6.Whir.Conv
open scoped ENNReal
open Classical in
/-- **Adaptive ⇒ non-adaptive, at the same escape**: an adaptive specification at any budget `θ`, from a
precondition under which every commitment is well-shaped, is a non-adaptive specification at lead `0`, tail `0`.
Doom and potential are the adaptive ones at the canonical snapshots (`cσ`); where `h₀` has an ill-shaped
commitment, doom fails and the potential is `1`. -/
noncomputable def ofASpecAt {α:Type} {θ:Amb} {p:VerifierProgram α} {Pre:List Ev→Prop}
    {Post:α→List Ev→Prop} {ε:ℝ≥0∞} (A:ASpecAt θ p Pre Post ε) (hPre : ∀ h,Pre h→WSc h) :
    Spec p Pre Post ε 0 0 where
  D h₀ l:=WSc h₀∧A.D h₀ l (cσ h₀ l)
  V h₀ l:=if WSc h₀ then A.V h₀ l (cσ h₀ l) else 1
  le_one h₀ l:=by split_ifs; exacts [A.le_one _ _ _,le_rfl]
  start_D h₀ hp:=⟨hPre h₀ hp,A.start_D h₀ [] hp⟩
  start_V h₀ hp:=by rw [ite_eq_left (hPre h₀ hp)]; exact (A.start_V h₀ [] hp).le
  read x hr ha hD:=⟨hD.1,by rw [cσ_read]; exact A.read x (areach_canon θ hD.1 hr) ha hD.2⟩
  grind hr ha hD:=⟨hD.1,by rw [cσ_grind]; exact A.grind (areach_canon θ hD.1 hr) ha hD.2⟩
  commit word hr ha hw hD:=⟨hD.1,by rw [cσ_commit]; exact A.commit word (areach_canon θ hD.1 hr) ha hw hD.2⟩
  sample {h₀ l _} hr ha:=by
    by_cases hw:WSc h₀
    · simp only [ite_eq_left hw,cσ_sample]
      exact A.sample (canon (h₀ ++ l)) (areach_canon θ hw hr) ha (snapOK_canon θ _)
    · simp only [ite_eq_right hw]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query {h₀ l _ _ _ _} hr ha hans:=by
    by_cases hw:WSc h₀
    · simp only [ite_eq_left hw,cσ_query]
      exact A.query (areach_canon θ hw hr) ha (ansOK_canon (wsc_reach hw hr) _ hans)
    · simp only [ite_eq_right hw,le_refl]
  moveEnd {h₀ _ _} hr ha hm hD:=by
    by_cases hw:WSc h₀
    · rw [ite_eq_left hw]; exact A.moveEnd (areach_canon θ hw hr) ha hm fun h ↦ hD ⟨hw,h⟩
    · rw [ite_eq_right hw]
  retEnd {h₀ _ _} hr ha hD:=by
    by_cases hw:WSc h₀
    · rw [ite_eq_left hw]; exact A.retEnd (areach_canon θ hw hr) ha fun h ↦ hD ⟨hw,h⟩
    · rw [ite_eq_right hw]
  retDoom _ _ _:=by simp
  post hr ha hD:=A.post (areach_canon θ hD.1 hr) ha hD.2
  bound {h₀ l} hr hne hm hD:=by
    rw [ite_eq_left hD.1]
    have hc:cσ h₀ l=[]:=cσ_endsMove h₀ hne hm
    have hr':=areach_canon θ hD.1 hr
    rw [hc] at hr'
    have hb:=A.bound hr' hne hm (hc ▸ hD.2)
    rw [hc]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))).trans hb
/-- **Adaptive family ⇒ non-adaptive, at the same escape** (the zero-budget member, `mchgX_zero`). -/
noncomputable def ofASpecFam {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop}
    {Post:α→List Ev→Prop} {ε:ℝ≥0∞} (A:ASpecFam p Pre Post ε) (hPre : ∀ h,Pre h→WSc h) :
    Spec p Pre Post ε 0 0 :=
  ofASpecAt ((A.S fun _ ↦ (0,0)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) (by rw [mchgX_zero,add_zero])) hPre
/-- **Whole programs**: from the empty history, the adaptive family gives the non-adaptive specification. -/
noncomputable def ofASpecFamNil {α:Type} {p:VerifierProgram α} {Post:α→List Ev→Prop} {ε:ℝ≥0∞}
    (A:ASpecFam p (fun h ↦ h=[]) Post ε):Spec p (fun h ↦ h=[]) Post ε 0 0 :=
  ofASpecFam A fun _ hh ↦ hh ▸ wsc_nil
end LeanVM.Protocol.Compile.Spec
namespace Lvm6.Whir.Conv
open LeanVM.Protocol.Compile
theorem not_wsc_bad : ¬ WSc [Ev.commit 0 1 fun _ ↦ []]:=fun h ↦ by
  have:=h (0,1,fun _ ↦ []) (by simp [commits]) 0
  simp at this
theorem wsc_good:WSc [Ev.commit 0 0 fun _ ↦ []]:=fun c hc p ↦ by
  simp [commits] at hc; subst hc; rfl
end Lvm6.Whir.Conv
end
section
/-!
# H-PQ2 top theorem without the non-adaptive seams (CN-SEAM)
`certifiedHPQ2N`: `certifiedHPQ2` with `hDmS`/`hGdS` dropped; the non-adaptive spec that `KBcompactPQ` (the B branch's
`KCert` inside `K3`) needs is derived from the adaptive one by `Spec.ofASpecFamNil`.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.Int.Top
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
/-- **Control**: the leader's certificate through `certifiedPQG` with the non-adaptive spec derived from the adaptive
one (`Spec.ofASpecFamNil (SIBMchg hL …)` in place of `SIB`). -/
theorem certifiedCompact_ofPQG_conv (hL:Lvm6.Subfield32.Deployed.LadBOkMchg) (hFS:Lvm6.BipBridge.FinBSubOK)
    (hO:Lvm6.Subfield32.Deployed.OpsDBEq) (hT:Lvm6.KBB.Four.LadBtB)
    (hR:Lvm6.CompactB.RegionsB) (hN0:Lvm6.Subfield32.XB.NDBEq) (hFk:Lvm6.XB.FillOKB) :
    CertificateR XB.declared6B Lvm6.CombinedCert.submissionCompact :=
  certifiedPQG _ Lvm6.CombinedWire.VSBcompact (decBOfC frontAllBC Lvm6.CombinedCert.descBcC) Lvm6.Subfield32.Snd.RGB
    P₂ Lvm6.CombinedCert.submissionCompact_eq
    (Lvm6.CombinedCert.computesU2C (accV (VScU3 Lvm6.CombinedWire.VSBcompact))) Lvm6.CombinedCert.sizeU2C
    Lvm6.CombinedWire.queries_VSBcompact Lvm6.CombinedWire.VSBcompact_off
    (fun hB x ↦ LeanVM.Protocol.Compile.Spec.ofASpecFamNil (SIBMchg hL hB x)) (SIBMchg hL) (followsP₂ hO)
    (fun hB vk ↦ mchgProgOK_scheme3 hFS hO (V.Φ6 V.base6 hB) vk (ok₂ vk)) (repB_leader hO hT hR hN0 hFk)
set_option maxRecDepth 4000 in
/-- **`certifiedHPQ2` without the non-adaptive seams** (CN-SEAM). `certifiedHPQ2`'s hypotheses minus `hDmS`, `hGdS`:
`certifiedPQG`'s non-adaptive spec `hSIB` is the adaptive one (`adaptivePQ`) through `Spec.ofASpecFamNil`
(adaptive soundness gives non-adaptive soundness at the same escape; `SeamConv`). -/
theorem certifiedHPQ2N {n'' ℓ'' ks:ℕ}
    (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (S:Submission) (VS:SProg) (decB:XIR)
    (hS:S=XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp:Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize:(extXU2C DD decB).body.size≤progCap)
    (hqVS : ∀ H vk c π,((VS vk c π).queries H).length≤qVlvm)
    (VS_off : ¬ V.guard6=true→VS=W.VSoff)
    (hn:n''=2 ^ M1.ht) (hi:M1.i=1)
    (hdom:M1.L.dom=Lvm6.Subfield32.Deployed.domE 22 (by norm_num))
    (hd:M1.L.d=2 ^ 12 - 1 + 4) (hW:M1.WOK=Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2:Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn
      (Lvm6.Whir.PQ.LadPQ.last2 M1 V2:Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) (0 + 4))
      22 (133114 - 4))
    (hF : ∀ x,Follows (P₂PQ M1 V2 x) (opsOf (levsB P17B) (sched6B P17B)))
    (hsub : ∀ cl,Lvm6.BipBridge.MchgSubOK (Lvm6.Whir.PQ.whirPQ (Lvm6.Whir.PQ.Int.ladPQD M1 V2) cl) 1)
    (hRepB:ReplayB VS decB (GPQ M1 V2) (P₂PQ M1 V2)) :
    CertificateR XB.declared6B S
  := by
  have hok:=Lvm6.Whir.PQ.Int.ladOK_D M1 V2 hi hdom hd hW h2
  have hA : ∀ hB:V.staticOk6 V.base6=true,∀ x,
      ASpecFam (P₂PQ M1 V2 x) (fun h ↦ h=[])
        (fun b h ↦ b=true→Lvm6.KBB.Four.found V.base6.Ti (hdrView P17B x) h∧GPQ M1 V2 h)
        ((Params17BS.εIB:ℝ≥0):ℝ≥0∞):=fun hB x ↦
    (Lvm6.KBB.Four.adaptivePQ M1 V2 hn hok V.base6.Ti (Lvm6.Subfield32.Snd.staticB hB x).ok (V.staticOk6_ok hB).tyLay
      (Lvm6.Subfield32.Snd.comRegOk_base6 hB) x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge
  exact certifiedPQG S VS decB (GPQ M1 V2) (P₂PQ M1 V2) hS hComp hSize hqVS VS_off
    (fun hB x ↦ LeanVM.Protocol.Compile.Spec.ofASpecFamNil (hA hB x)) hA
    hF (fun hB vk ↦ Lvm6.BipBridge.mchgProgOK_scheme3G (V.Φ6 V.base6 hB) vk (P₂PQ M1 V2) (ok₂ vk) hF
      fun x ↦ Lvm6.BipBridge.progW_subOK _ hsub x) hRepB
end Lvm6.Whir.PQ.Int.Top
end
section
/-!
# H-PQ2 top theorem without the non-adaptive seams (CN-SEAM)
`certifiedHPQ2N`: `certifiedHPQ2` with `hDmS`/`hGdS` dropped; the non-adaptive spec that `KBcompactPQ` (the B branch's
`KCert` inside `K3`) needs is derived from the adaptive one by `Spec.ofASpecFamNil`.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.Int.Top
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
set_option maxRecDepth 4000 in
theorem certifiedHPQ2F {n'' ℓ'' ks:ℕ}
    (M1:Lvm6.Whir.PQ.MidLvPQ Lvm6.Subfield32.Deployed.WtE (2 ^ 22) 4 n'' ℓ'' ks)
    (V2:Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n'' ℓ'' ks)
    (S:Submission) (VS:SProg) (decB:XIR)
    (hS:S=XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp:Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize:(extXU2C DD decB).body.size≤progCap)
    (hqVS : ∀ H vk c π,((VS vk c π).queries H).length≤qVlvm)
    (VS_off : ¬ V.guard6=true→VS=W.VSoff)
    (hn:n''=2 ^ M1.ht) (hi:M1.i=1)
    (hdom:M1.L.dom=Lvm6.Subfield32.Deployed.domE 22 (by norm_num))
    (hd:M1.L.d=2 ^ 12 - 1 + 4) (hW:M1.WOK=Lvm6.Subfield32.Deployed.wokE 12 4)
    (h2:Lvm6.Whir.PQ.LadOKPQ Lvm6.Params17BS.εIB_enn
      (Lvm6.Whir.PQ.LadPQ.last2 M1 V2:Lvm6.Whir.PQ.LadPQ E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 22) (0 + 4))
      22 (133114 - 4))
    (hf:Lvm6.Whir.PQ.Int.Fmt.FmtPQ M1 V2) (hSub:Lvm6.BipBridge.PQ.SubPQ M1 V2)
    (hRepB:ReplayB VS decB (GPQ M1 V2) (P₂PQ M1 V2)) :
    CertificateR XB.declared6B S :=
  certifiedHPQ2N M1 V2 S VS decB hS hComp hSize hqVS VS_off hn hi hdom hd hW h2
    (Lvm6.Whir.PQ.Int.Fmt.follows_P₂PQ M1 V2 hf) (Lvm6.BipBridge.PQ.whirPQ_subOK M1 V2 hSub) hRepB
end Lvm6.Whir.PQ.Int.Top
end
section
set_option autoImplicit false
namespace Lvm6.PQM1.Inst
open Lvm6.PQFields LeanVM.Parameters Lvm6.Whir.PQ Lvm6.Subfield32.Deployed
open Lvm6.Params17BS (mchgDrawC mchgDrawKq mchgQT)
open Lvm6.Whir (drawDig)
variable (b:Module.Basis (Fin 4) B32 E2)
theorem fmt_H:Lvm6.Whir.PQ.Int.Fmt.FmtPQ M1 (Lvm6.Whir.PQ.CNPD2.V2 b) where
  nh:=rfl
  ht:=rfl
  wd:=rfl
  i1:=rfl
  ks:=rfl
  na:=rfl
  kq1:=rfl
  kg:=rfl
  nr:=rfl
  kq2:=rfl
  i2:=rfl
  inner:=fun w σ s v ↦ Lvm6.Whir.PQ.Int.Fmt.follows_innerD w σ s v
theorem sub_H:Lvm6.BipBridge.PQ.SubPQ M1 (Lvm6.Whir.PQ.CNPD2.V2 b) where
  ht1:=rfl
  wd1:=rfl
  i1:=rfl
  TQ1:=by decide
  kq1:=by decide
  t1:=by decide
  pos1:=by
    intro qv k
    simp only [Lvm6.Whir.qPos,M1,tailE2,Lvm6.Whir.posE2,Lvm.Bip.mchgTreeHt,mchgDrawC,drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  i2:=rfl
  Tq2:=show (2:ℕ) ^ 49=mchgQT.getD 2 0 by decide
  kq2:=show mchgDrawKq 2≤1 by decide
  t2:=show 9≤(mchgDrawKq 2 + 1) * mchgDrawC 2 by decide
  pos2:=by
    intro qv k
    simp only [Lvm6.Whir.PQ.CNPD2.V2,Lvm6.Whir.posE2,Lvm6.Whir.gv,Lvm.Bip.mchgTreeHt,mchgDrawC,drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  inner:=fun w σ s v ↦ Lvm6.BipBridge.noCapOpn_of_follows (Lvm6.Whir.PQ.Int.Fmt.follows_innerD w σ s v)
    (by decide +kernel)
end Lvm6.PQM1.Inst
end
section
/-!
# H-PQ2 top theorem without the non-adaptive seams (CN-SEAM)
`certifiedHPQ2N`: `certifiedHPQ2` with `hDmS`/`hGdS` dropped; the non-adaptive spec that `KBcompactPQ` (the B branch's
`KCert` inside `K3`) needs is derived from the adaptive one by `Spec.ofASpecFamNil`.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Lvm6.Whir.PQ.Int.Top
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Lvm.Bip (BadP17 BadOff ExBip VBip KCertMchg μMchg εFSMchg muMchg_lt_one final_good_mchg
  ks_of_kcert_mchg nodup_snd_of_not_fullBad NoMerkleFS MchgProgOK CommitsTagOK0 SameNQ)
open Lvm6.Whir (ASpecFam)
open Lvm6.BipBridge (mode3 rowsBMchg sepChainIdx sepIdxOf notStateHit_of_notFullBad front_histB_mchg
  exBip_runB VBip3_off ExBip3_off VBip3_on ExBip3_on ExBip_map_pair ExBip_hdr ExBip_ok
  hdrKey6_of_ExBip noMerkleFS_scheme3 mchgProgOK_scheme3 commitsTagOK0_scheme3 g6_of_avail3_mchg)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU3 scheme3 schemeBU K0 K3
  K3_ext_off K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU3_not_isB VScU3_isB VSc6_replays ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
set_option maxRecDepth 4000 in
theorem certifiedHPQ2H (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
    (hinner:Lvm6.Whir.PQ.InnerASpec Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (hinnerU:Lvm6.Whir.PQ.InnerASpecU Lvm6.Params17BS.εIB_enn (Lvm6.Whir.PQ.CNPD2.V2 b) 22)
    (S:Submission) (VS:SProg) (decB:XIR)
    (hS:S=XB.submissionOfB (VScU3 VS) (EXU2C (accV (VScU3 VS)) DD decB) (extXU2C DD decB))
    (hComp:Computes (extXU2C DD decB) (EXU2C (accV (VScU3 VS)) DD decB) XB.fuel6B)
    (hSize:(extXU2C DD decB).body.size≤progCap)
    (hqVS : ∀ H vk c π,((VS vk c π).queries H).length≤qVlvm)
    (VS_off : ¬ V.guard6=true→VS=W.VSoff)
    (hRepB:ReplayB VS decB (GPQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b)) (P₂PQ Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b))) :
    CertificateR XB.declared6B S :=
  certifiedHPQ2F Lvm6.PQM1.M1 (Lvm6.Whir.PQ.CNPD2.V2 b) S VS decB hS hComp hSize hqVS VS_off Lvm6.PQM1.M1_hn
    Lvm6.PQM1.M1_i Lvm6.PQM1.M1_dom Lvm6.PQM1.M1_d Lvm6.PQM1.M1_WOK
    (Lvm6.PQM1.ladOK_last2 b hinner hinnerU Lvm6.PQM1.midHX_holds Lvm6.PQM1.finHX_holds)
    (Lvm6.PQM1.Inst.fmt_H b) (Lvm6.PQM1.Inst.sub_H b) hRepB
end Lvm6.Whir.PQ.Int.Top
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD
theorem two_E2:(2:E2)=0:=CharP.cast_eq_zero E2 2
theorem add_self_E2 (x:E2):x + x=0:=by rw [← two_mul,two_E2,zero_mul]
theorem sum_range_two_mul {M:Type*} [AddCommMonoid M] (g:ℕ→M) :
    ∀ m:ℕ,∑ x∈range (2 * m),g x = ∑ x∈range m,(g (2 * x) + g (2 * x + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1)=2 * m + 1 + 1 by ring,sum_range_succ,sum_range_succ,
      sum_range_two_mul g m,sum_range_succ,add_assoc]
theorem eqAt_cons (r:E2) (rs:List E2) (a:ℕ) :
    eqAt (r :: rs) a=(if a.testBit 0 then r else 1 + r) * eqAt rs (a / 2):=by
  unfold eqAt
  rw [List.length_cons,prod_range_succ',mul_comm]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp [Nat.testBit_succ]
def fold1 (r:E2) (t:ℕ→E2) (b:ℕ):E2:=(1 + r) * t (2 * b) + r * t (2 * b + 1)
def ftab:List E2→(ℕ→E2)→ℕ→E2
  | [],t => t
  | r :: rs,t => ftab rs (fold1 r t)
theorem ftab_append (rs:List E2) (r:E2) : ∀ t,ftab (rs ++ [r]) t=fold1 r (ftab rs t):=by
  induction rs with
  | nil => intro t; rfl
  | cons r' rs ih => intro t; exact ih _
theorem ftab_eq (rs:List E2) : ∀ (t:ℕ→E2) (b:ℕ),
    ftab rs t b = ∑ a∈range (2 ^ rs.length),eqAt rs a * t (a + 2 ^ rs.length * b):=by
  induction rs with
  | nil => intro t b; simp [ftab,eqAt]
  | cons r rs ih =>
    intro t b
    rw [ftab,ih,List.length_cons,pow_succ,mul_comm (2 ^ rs.length) 2,sum_range_two_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [eqAt_cons,eqAt_cons]
    have h0:(2 * a).testBit 0=false:=by simp [Nat.testBit_zero]
    have h1:(2 * a + 1).testBit 0=true:=by simp [Nat.testBit_zero]
    rw [h0,h1,show 2 * a / 2=a by omega,show (2 * a + 1) / 2=a by omega,fold1]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [show 2 * (a + 2 ^ rs.length * b)=2 * a + 2 * 2 ^ rs.length * b by ring,
      show 2 * a + 1 + 2 * 2 ^ rs.length * b=2 * a + 2 * 2 ^ rs.length * b + 1 by ring]
    ring
def tsum (rs:List E2) (f w:ℕ→E2):E2 :=
  ∑ b∈range (2 ^ (12 - rs.length)),ftab rs f b * ftab rs w b
noncomputable def qpoly (rs:List E2) (f w:ℕ→E2):E2[X] :=
  ∑ b∈range (2 ^ (11 - rs.length)),
    (C (ftab rs f (2 * b)) + C (ftab rs f (2 * b) + ftab rs f (2 * b + 1)) * X) *
      (C (ftab rs w (2 * b)) + C (ftab rs w (2 * b) + ftab rs w (2 * b + 1)) * X)
theorem qpoly_eval (rs:List E2) (f w:ℕ→E2) (r:E2) (hl:rs.length < 12) :
    (qpoly rs f w).eval r=tsum (rs ++ [r]) f w:=by
  rw [tsum,qpoly,eval_finsetSum,List.length_append,List.length_singleton,
    show 12 - (rs.length + 1)=11 - rs.length by omega]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [ftab_append,ftab_append,fold1,fold1]
  simp only [eval_mul,eval_add,eval_C,eval_X]
  ring
theorem qpoly_sum (rs:List E2) (f w:ℕ→E2) (hl:rs.length < 12) :
    (qpoly rs f w).eval 0 + (qpoly rs f w).eval 1=tsum rs f w:=by
  rw [tsum,show 12 - rs.length=11 - rs.length + 1 by omega,pow_succ,mul_comm,
    sum_range_two_mul,qpoly,eval_finsetSum,eval_finsetSum,← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [eval_mul,eval_add,eval_C,eval_X,mul_zero,add_zero,mul_one]
  have e : ∀ x y:E2,x + (x + y)=y:=fun x y ↦ by rw [← add_assoc,add_self_E2,zero_add]
  rw [e,e]
theorem natDegree_qpoly (rs:List E2) (f w:ℕ→E2):(qpoly rs f w).natDegree≤2:=by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ ↦ (natDegree_mul_le).trans ?_
  have h : ∀ a c:E2,(C a + C c * X).natDegree≤1:=fun a c ↦
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have:=h (ftab rs f (2 * b)) (ftab rs f (2 * b) + ftab rs f (2 * b + 1))
  have:=h (ftab rs w (2 * b)) (ftab rs w (2 * b) + ftab rs w (2 * b + 1))
  omega
theorem card_round_bad (σ c0 c2:E2) (q:E2[X]) (hq:q.natDegree≤2)
    (hσ:σ≠q.eval 0 + q.eval 1) :
    (univ.filter fun r:E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2=q.eval r).card≤2:=by
  classical
  set p:E2[X]:=C c0 + C (σ + c2) * X + C c2 * X ^ 2
  have hpe : ∀ r,p.eval r=c0 + r * (σ + c2) + r ^ 2 * c2:=fun r ↦ by
    simp only [p,eval_add,eval_mul,eval_C,eval_X,eval_pow]; ring
  have hne:p - q≠0:=by
    intro h0
    have:=sub_eq_zero.1 h0
    apply hσ
    rw [← this,hpe,hpe]
    have e:=add_self_E2 c0
    have e2:=add_self_E2 c2
    linear_combination -e - e2
  have hdeg:(p - q).natDegree≤2:=by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hq)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))))) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc (univ.filter fun r:E2 ↦ c0 + r * (σ + c2) + r ^ 2 * c2=q.eval r).card
      ≤ (p - q).roots.toFinset.card:=by
        refine card_le_card fun r hr ↦ ?_
        rw [mem_filter] at hr
        rw [Multiset.mem_toFinset,mem_roots hne,IsRoot,eval_sub,hpe,hr.2,sub_self]
    _≤(p - q).roots.card:=Multiset.toFinset_card_le _
    _≤(p - q).natDegree:=card_roots' _
    _≤2:=hdeg
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir
theorem testBit_16mul_add (c a j:ℕ) (ha:a < 16) :
    (16 * c + a).testBit j=if j < 4 then a.testBit j else c.testBit (j - 4):=by
  have:=Nat.testBit_two_pow_mul_add c (b:=a) (i:=4) (by norm_num; omega) j
  rwa [show (2:ℕ) ^ 4=16 by norm_num] at this
theorem testBit_16mul (c j:ℕ):(16 * c).testBit j=if j < 4 then false else c.testBit (j - 4):=by
  have:=testBit_16mul_add c 0 j (by norm_num)
  simpa using this
theorem point_add16 (v a:ℕ) (ha:a < 16) :
    Lvm6.Subfield32.point (16 * v + a)=Lvm6.Subfield32.point (16 * v) + Lvm6.Subfield32.point a:=by
  have e:16 * v + a=(16 * v) ^^^ a:=by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,testBit_16mul_add v a j ha,testBit_16mul]
    split_ifs with hj
    · simp
    · have:a.testBit j=false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
          calc (16:ℕ)=2 ^ 4:=by norm_num
            _≤2 ^ j:=Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]
  rw [e,ofBits_xor]
theorem prod_range_mul' {M:Type*} [CommMonoid M] (f:ℕ→M) (m:ℕ) :
    ∀ n,∏ x∈range (n * m),f x = ∏ v∈range n,∏ a∈range m,f (m * v + a)
  | 0 => by simp
  | n + 1 => by
    rw [add_mul,one_mul,prod_range_add,prod_range_mul' f m n,prod_range_succ,mul_comm m n]
noncomputable def SK (k:ℕ):K[X] := ∏ v∈range (2 ^ k),(X + C (vanishingAt 4 (Lvm6.Subfield32.point (16 * v))))
theorem SK_comp (k:ℕ):(SK k).comp (vanishing 4)=vanishing (4 + k):=by
  conv_rhs => rw [vanishing,show 2 ^ (4 + k)=2 ^ k * 16 by rw [pow_add]; ring,prod_range_mul']
  rw [SK,Polynomial.prod_comp]
  refine prod_congr rfl fun v _ ↦ ?_
  have : ∏ a∈range 16,(X + C (Lvm6.Subfield32.point (16 * v + a))) =
      (vanishing 4).comp (X + C (Lvm6.Subfield32.point (16 * v))):=by
    rw [vanishing,Polynomial.prod_comp]
    refine prod_congr rfl fun a ha ↦ ?_
    rw [point_add16 v a (mem_range.1 ha)]
    simp only [add_comp,X_comp,C_comp,C_add]
    ring
  rw [this,vanishing_comp_add]
  simp only [add_comp,X_comp,C_comp]
theorem SK_monic (k:ℕ):(SK k).Monic:=monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _
theorem natDegree_SK (k:ℕ):(SK k).natDegree=2 ^ k:=by
  rw [SK,natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp
noncomputable def PKc (k:ℕ):K:=vanishingAt (4 + k) (basisVec (4 + k))
theorem SK_eval_beta (k:ℕ):(SK k).eval (vanishingAt 4 (basisVec (4 + k)))=PKc k:=by
  have:=congrArg (eval (basisVec (4 + k))) (SK_comp k)
  rwa [eval_comp,eval_vanishing,eval_vanishing] at this
theorem PKc_ne_zero {k:ℕ} (hk:k < 60):PKc k≠0:=vanishingAt_basisVec_ne_zero (by omega)
noncomputable def PK (k:ℕ):K[X]:=C (PKc k)⁻¹ * SK k
theorem PK_comp (k:ℕ):(PK k).comp (vanishing 4)=normVanishing (4 + k):=by
  rw [PK,mul_comp,C_comp,SK_comp,normVanishing,PKc]
theorem natDegree_PK {k:ℕ} (hk:k < 60):(PK k).natDegree=2 ^ k:=by
  rw [PK,natDegree_C_mul (inv_ne_zero (PKc_ne_zero hk)),natDegree_SK]
theorem PK_ne_zero {k:ℕ} (hk:k < 60):PK k≠0:=by
  intro h
  have:=natDegree_PK hk
  rw [h,natDegree_zero] at this
  exact (Nat.two_pow_pos k).ne this
noncomputable def XK (c:ℕ):K[X] := ∏ k∈range 4,if c.testBit k then PK k else 1
theorem testBit_16mul_lo (c:ℕ) {j:ℕ} (hj:j < 4):(16 * c).testBit j=false:=by
  rw [testBit_16mul,if_pos hj]
theorem testBit_16mul_hi (c j:ℕ):(16 * c).testBit (4 + j)=c.testBit j:=by
  rw [testBit_16mul,if_neg (by omega),show 4 + j - 4=j by omega]
theorem testBit_lt16 {c:ℕ} (hc:c < 16) {j:ℕ} (hj:4≤j):c.testBit j=false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
    calc (16:ℕ)=2 ^ 4:=by norm_num
      _≤2 ^ j:=Nat.pow_le_pow_right (by norm_num) hj))
theorem XK_comp {c:ℕ} (hc:c < 16):(XK c).comp (vanishing 4)=novel (16 * c):=by
  rw [XK,Polynomial.prod_comp,novel,show 64=4 + 60 from rfl,prod_range_add]
  have h1 : ∏ x∈range 4,(if (16 * c).testBit x then normVanishing x else 1)=1:=by
    refine prod_eq_one fun i hi ↦ ?_
    rw [testBit_16mul_lo c (mem_range.1 hi)]; rfl
  rw [h1,one_mul,show 60=4 + 56 from rfl,prod_range_add]
  have h2 : ∏ x∈range 56,(if (16 * c).testBit (4 + (4 + x)) then normVanishing (4 + (4 + x))
      else 1)=1:=by
    refine prod_eq_one fun i _ ↦ ?_
    rw [testBit_16mul_hi,testBit_lt16 hc (by omega)]; rfl
  rw [h2,mul_one]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [testBit_16mul_hi]
  split_ifs
  · exact PK_comp k
  · exact one_comp
theorem novel_16add (c u:ℕ) (hu:u < 16):novel (16 * c + u)=novel u * novel (16 * c):=by
  rw [novel,novel,novel,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [testBit_16mul_add c u i hu,testBit_16mul]
  by_cases hi:i < 4
  · rw [if_pos hi,if_pos hi]; simp
  · rw [if_neg hi,if_neg hi,testBit_lt16 hu (by omega)]
    simp
theorem XK_ne_zero (c:ℕ):XK c≠0:=by
  rw [XK,prod_ne_zero_iff]
  intro k hk
  split_ifs
  · exact PK_ne_zero (by simp at hk; omega)
  · exact one_ne_zero
theorem natDegree_XK {c:ℕ} (hc:c < 16):(XK c).natDegree=c:=by
  rw [XK,natDegree_prod _ _ fun k hk ↦ by
    split_ifs
    · exact PK_ne_zero (by simp at hk; omega)
    · exact one_ne_zero]
  have : ∀ k∈range 4,(if c.testBit k then PK k else 1).natDegree=if c.testBit k then 2 ^ k else 0 :=
    fun k hk ↦ by
      split_ifs
      · exact natDegree_PK (by simp at hk; omega)
      · exact natDegree_one
  rw [sum_congr rfl this]
  exact Lvm6.Whir.PQ.CNPD2.sum_testBit 4 c hc
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.Subfield32.Deployed
  Lvm6.PQFields
noncomputable def XE (c:ℕ):E2[X]:=(XK c).map (algebraMap K E2)
noncomputable def ZE:E2[X]:=(SK 4).map (algebraMap K E2)
theorem XE_comp {c:ℕ} (hc:c < 16):(XE c).comp (Lvm6.Subfield32.Deployed.vanF 4)=(Lvm6.Subfield32.Deployed.novelF (16 * c):E2[X]):=by
  rw [XE,Lvm6.Subfield32.Deployed.vanF,← Polynomial.map_comp,XK_comp hc]
theorem ZE_comp:ZE.comp (Lvm6.Subfield32.Deployed.vanF 4)=(Lvm6.Subfield32.Deployed.vanF 8:E2[X]):=by
  rw [ZE,Lvm6.Subfield32.Deployed.vanF,Lvm6.Subfield32.Deployed.vanF,← Polynomial.map_comp,SK_comp]
theorem natDegree_XE {c:ℕ} (hc:c < 16):(XE c).natDegree=c:=by
  rw [XE,natDegree_map,natDegree_XK hc]
theorem natDegree_ZE:ZE.natDegree=16:=by rw [ZE,natDegree_map,natDegree_SK]; norm_num
theorem XE_ne_zero (c:ℕ):XE c≠0:=by
  rw [XE,Ne,Polynomial.map_eq_zero_iff (algebraMap K E2).injective]; exact XK_ne_zero c
theorem ZE_ne_zero:ZE≠0:=by
  intro h; have:=natDegree_ZE; rw [h,natDegree_zero] at this; exact absurd this (by norm_num)
noncomputable def c4:K:=vanishingAt 4 (basisVec 4)
theorem c4_ne_zero:c4≠0:=vanishingAt_basisVec_ne_zero (by norm_num)
theorem cE_eq:cE=algebraMap K E2 c4:=cB_coe (le_refl 4)
noncomputable def W4A:K →+ K where
  toFun:=vanishingAt 4
  map_zero':=vanishingAt_zero 4
  map_add':=vanishingAt_add 4
theorem point_16mul {k v:ℕ} (hv:v < 2 ^ k) :
    Lvm6.Subfield32.point (16 * v) = ∑ j∈range k,if v.testBit j then basisVec (4 + j) else 0:=by
  rw [ofBits_eq_sum (i:=4 + k) (by rw [pow_add]; norm_num; omega),sum_range_add,
    sum_eq_zero (fun i hi ↦ by rw [testBit_16mul_lo _ (mem_range.1 hi)]; rfl),zero_add]
  exact sum_congr rfl fun j _ ↦ by rw [testBit_16mul_hi]
theorem spanPt_eq {k v:ℕ} (hv:v < 2 ^ k) :
    spanPt k v=c4⁻¹ * vanishingAt 4 (Lvm6.Subfield32.point (16 * v)):=by
  rw [spanPt,point_16mul hv,show vanishingAt 4 (∑ j∈range k,if v.testBit j then basisVec (4 + j) else 0) =
    W4A (∑ j∈range k,if v.testBit j then basisVec (4 + j) else 0) from rfl,map_sum,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [gam',normVanishingAt,c4]; show _=_ * vanishingAt 4 _; ring
  · simp
theorem PK_map_eval (k:ℕ) (y:E2):((PK k).map (algebraMap K E2)).eval y =
    (algebraMap K E2 (PKc k))⁻¹ * ∏ v∈range (2 ^ k),
      (y + algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point (16 * v)))):=by
  simp [PK,SK,Polynomial.map_prod,eval_prod,map_inv₀]
theorem Pk_eq {k:ℕ} (hk:k < 4) (ζ:E2):Pk k ζ=((PK k).map (algebraMap K E2)).eval (cE * ζ):=by
  have ha:algebraMap K E2 c4≠0:=(_root_.map_ne_zero _).2 c4_ne_zero
  have hnum : ∏ v∈range (2 ^ k),(ζ + algebraMap K E2 (spanPt k v)) =
      (algebraMap K E2 c4⁻¹) ^ (2 ^ k) * ∏ v∈range (2 ^ k),
        (cE * ζ + algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point (16 * v)))):=by
    rw [← card_range (2 ^ k),← prod_const,card_range,← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv),map_mul,cE_eq,map_inv₀]
    field_simp
  have hden : ∏ v∈range (2 ^ k),(gam' k + spanPt k v)=c4⁻¹ ^ (2 ^ k) * PKc k:=by
    rw [← SK_eval_beta,SK,eval_prod,← card_range (2 ^ k),← prod_const,card_range,
      ← prod_mul_distrib]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [spanPt_eq (mem_range.1 hv),gam',normVanishingAt]
    simp only [eval_add,eval_X,eval_C]
    rw [c4]; ring
  rw [PK_map_eval,Pk,hnum,hden,map_mul,map_pow]
  have hP:algebraMap K E2 (PKc k)≠0:=(_root_.map_ne_zero _).2 (PKc_ne_zero (by omega))
  have hb:algebraMap K E2 c4⁻¹≠0:=(_root_.map_ne_zero _).2 (inv_ne_zero c4_ne_zero)
  field_simp
theorem XE_eval {c:ℕ} (ζ:E2):(XE c).eval (cE * ζ)=Xp c ζ:=by
  rw [XE,XK,Polynomial.map_prod,eval_prod,Xp]
  refine prod_congr rfl fun k hk ↦ ?_
  split_ifs
  · rw [Pk_eq (mem_range.1 hk)]
  · simp
noncomputable def hP (hv:List E2):E2[X] := ∑ c∈range 16,C (hv.getD c 0) * XE c
theorem hP_eval (hv:List E2) (ζ:E2):(hP hv).eval (cE * ζ)=hAt hv ζ:=by
  rw [hP,eval_finsetSum,hAt]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [eval_mul,eval_C,XE_eval]
theorem natDegree_hP (hv:List E2):(hP hv).natDegree≤15 :=
  natDegree_sum_le_of_forall_le _ _ fun c hc ↦ (natDegree_C_mul_le _ _).trans
    ((natDegree_XE (mem_range.1 hc)).le.trans (by simp at hc; omega))
theorem map_vanB {i:ℕ} (hi:i≤32):(vanB i).map (algebraMap B32 E2)=(Lvm6.Subfield32.Deployed.vanF i:E2[X]):=by
  rw [vanB,Lvm6.Subfield32.Deployed.vanF,Lvm6.Subfield32.Whir.vanishing,Polynomial.map_prod,Polynomial.map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  have hv':v < 2 ^ 32:=lt_of_lt_of_le (mem_range.1 hv) (Nat.pow_le_pow_right (by norm_num) hi)
  simp only [Polynomial.map_add,map_X,map_C]
  rw [show algebraMap B32 E2 (ptB v)=((ptB v:B32):E2) from rfl,ptB_coe hv']
theorem map_W4B:W4B.map (algebraMap B32 E2)=(Lvm6.Subfield32.Deployed.vanF 4:E2[X]):=map_vanB (by norm_num)
theorem map_WhB {i:ℕ} (hi:i≤4) :
    (WhB i).map (algebraMap B32 E2)=(normVanishing i).map (algebraMap K E2):=by
  rw [WhB,normVanishing,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,map_vanB (by omega),
    Lvm6.Subfield32.Deployed.vanF,map_inv₀ (algebraMap B32 E2),map_inv₀ (algebraMap K E2),show algebraMap B32 E2 (cB i)=((cB i:B32):E2) from rfl,cB_coe hi]
theorem map_novelB {u:ℕ} (hu:u < 16):(novelB u).map (algebraMap B32 E2)=(Lvm6.Subfield32.Deployed.novelF u:E2[X]):=by
  rw [novelB,Lvm6.Subfield32.Deployed.novelF,Lvm6.Subfield32.Whir.novel,Polynomial.map_prod,Polynomial.map_prod,show 64=4 + 60 from rfl,
    prod_range_add]
  have h1 : ∏ x∈range 60,((if u.testBit (4 + x) then normVanishing (4 + x) else 1).map
      (algebraMap K E2))=1 :=
    prod_eq_one fun i _ ↦ by rw [testBit_lt16 hu (by omega)]; simp
  rw [h1,mul_one]
  refine prod_congr rfl fun i hi ↦ ?_
  split_ifs
  · exact map_WhB (by simp at hi; omega)
  · simp
theorem splitD_b (u:Fin 16):((splitD.b u:degreeLT B32 16):B32[X])=novelB u:=by
  show ((basisNovel u:degreeLT B32 16):B32[X])=novelB u
  rw [basisNovel,Module.Basis.mk_apply]
theorem map_asm (Q:B32[X]):Q.map (algebraMap B32 E2) =
    ∑ u:Fin 16,(Lvm6.Subfield32.Deployed.novelF u:E2[X]) * ((splitD.cmp Q u).map (algebraMap B32 E2)).comp (Lvm6.Subfield32.Deployed.vanF 4):=by
  conv_lhs => rw [← splitD.asm_cmp Q]
  rw [PolyMultLevels.Split.asm,Polynomial.map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Polynomial.map_mul,← comp_eq_aeval,Polynomial.map_comp,show splitD.sg=W4B from rfl,map_W4B,
    splitD_b,map_novelB u.isLt]
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields
section Psi
variable {I W:Type} [Fintype I] [Fintype W] {μ:ℕ} (σ:PolyMultLevels.Split B32 B32 I μ)
theorem cmp_add' (p q:B32[X]) (u:I):σ.cmp (p + q) u=σ.cmp p u + σ.cmp q u:=by
  obtain ⟨l,hl⟩:=σ.cmp_eq u
  rw [hl,hl,hl,σ.lamOf_add]
theorem cmp_semi' (f:B32[X]) (p:B32[X]) (u:I):σ.cmp (aeval σ.sg f * p) u=f * σ.cmp p u:=by
  obtain ⟨l,hl⟩:=σ.cmp_eq u
  rw [hl,hl,σ.lamOf_semi]
theorem psi_zero {φ:ProjQuotientTest.Vec B32 W} (hD:φ.1.Monic) (h:E2[X]) (y:W × I→E2)
    (hΨ:ProjQuotientTest.Psi σ hD h (fun j ↦ C (y j))=0) :
    h = ∑ j,C (y j) * (σ.cmp (φ.2 j.1 /ₘ φ.1) j.2).map (algebraMap B32 E2):=by
  classical
  obtain ⟨hΔm,-,hdvd⟩:=ProjQuotientTest.Delta_spec σ hD
  set Δ:=ProjQuotientTest.Delta σ hD with hΔ
  obtain ⟨K,hK⟩:=hdvd
  have hA0:aeval σ.sg Δ≠0:=σ.aeval_ne hΔm.ne_zero
  have hK0:K≠0:=by rintro rfl; rw [mul_zero] at hK; exact hA0 hK
  set e:W × I→B32[X]:=fun j ↦ σ.cmp (K * (φ.2 j.1 %ₘ φ.1)) j.2 with he
  set q:W × I→B32[X]:=fun j ↦ σ.cmp (φ.2 j.1 /ₘ φ.1) j.2 with hq
  have hP : ∀ j,ProjQuotientTest.Ptil σ hD j=Δ * q j + e j:=by
    intro j
    rw [ProjQuotientTest.Ptil,← hΔ,hK,mul_assoc,mul_divByMonic_cancel_left _ hD]
    conv_lhs => rw [← modByMonic_add_div (φ.2 j.1) φ.1]
    rw [mul_add,← mul_assoc,mul_comm K φ.1,← hK,cmp_add',cmp_semi',add_comm]
  have hdeg : ∀ j,(e j).degree < Δ.degree:=by
    intro j
    rw [degree_eq_natDegree hΔm.ne_zero]
    refine σ.cmp_deg ?_ j.2
    have h1:(K * (φ.2 j.1 %ₘ φ.1)).degree < (aeval σ.sg Δ).degree:=by
      by_cases hR:φ.2 j.1 %ₘ φ.1=0
      · rw [hR,mul_zero,degree_zero,bot_lt_iff_ne_bot,Ne,degree_eq_bot]; exact hA0
      · rw [hK,degree_mul,degree_mul,add_comm φ.1.degree]
        have h2:(φ.2 j.1 %ₘ φ.1).degree < φ.1.degree:=degree_modByMonic_lt _ hD
        have h3:K.degree ≠ ⊥ := by rwa [Ne,degree_eq_bot]
        exact WithBot.add_lt_add_left h3 h2
    rw [degree_eq_natDegree hA0,PolyMultLevels.natDegree_aeval,σ.deg,mul_comm Δ.natDegree μ] at h1
    exact h1
  set ΔE:=Δ.map (algebraMap B32 E2)
  set X':=h - ∑ j,C (y j) * (q j).map (algebraMap B32 E2)
  set EE := ∑ j,C (y j) * (e j).map (algebraMap B32 E2)
  have hEq:ΔE * X'=EE:=by
    have:ProjQuotientTest.Psi σ hD h (fun j ↦ C (y j))=ΔE * X' - EE:=by
      rw [ProjQuotientTest.Psi]
      simp only [hP,Polynomial.map_add,Polynomial.map_mul,mul_add,sum_add_distrib]
      simp only [X',EE,ΔE,mul_sub,mul_sum]
      rw [← hΔ]
      have : ∀ j,C (y j) * (Δ.map (algebraMap B32 E2) * (q j).map (algebraMap B32 E2)) =
          Δ.map (algebraMap B32 E2) * (C (y j) * (q j).map (algebraMap B32 E2)):=fun j ↦ by ring
      simp only [this]
      ring
    rw [this] at hΨ
    exact (sub_eq_zero.1 hΨ)
  have hΔE:ΔE.degree=Δ.degree:=degree_map _ _
  have hEE:EE.degree < ΔE.degree:=by
    rw [hΔE]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by rw [Ne,degree_eq_bot]; exact hΔm.ne_zero))]
    intro j _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (degree_map_le)) ?_
    rw [zero_add]; exact hdeg j
  by_contra hne
  have hX:X'≠0:=fun h0 ↦ hne (sub_eq_zero.1 h0)
  have:ΔE.degree≤(ΔE * X').degree:=by
    rw [degree_mul]; exact le_add_of_nonneg_right (zero_le_degree_iff.2 hX)
  rw [hEq] at this
  exact absurd hEE (not_lt.2 this)
end Psi
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields
theorem XE_mem (c:Fin 16):XE c∈degreeLT E2 16:=by
  rw [mem_degreeLT,degree_eq_natDegree (XE_ne_zero c),natDegree_XE c.isLt]; exact_mod_cast c.isLt
theorem linIndep_XE:LinearIndependent E2 fun c:Fin 16 ↦ (⟨XE c,XE_mem c⟩:degreeLT E2 16) :=
  LinearIndependent.of_comp (degreeLT E2 16).subtype
    (CNPD.linIndep_of_natDegree (fun c:Fin 16 ↦ XE c) (fun c ↦ XE_ne_zero c) (fun c ↦ natDegree_XE c.isLt))
theorem finrank_degreeLT16E:Module.finrank E2 (degreeLT E2 16)=16:=by
  rw [(degreeLTEquiv E2 16).finrank_eq,Module.finrank_fin_fun]
theorem span_XE_eq:Submodule.span E2
    (Set.range fun c:Fin 16 ↦ (⟨XE c,XE_mem c⟩:degreeLT E2 16)) = ⊤ :=
  LinearIndependent.span_eq_top_of_card_eq_finrank (K:=E2) (V:=degreeLT E2 16) linIndep_XE
    (by rw [Fintype.card_fin,finrank_degreeLT16E])
theorem span_XE : ⊤ ≤ Submodule.span E2
    (Set.range fun c:Fin 16 ↦ (⟨XE c,XE_mem c⟩:degreeLT E2 16)):=span_XE_eq.ge
noncomputable def basisXE:Module.Basis (Fin 16) E2 (degreeLT E2 16) :=
  Module.Basis.mk linIndep_XE span_XE
theorem basisXE_apply (c:Fin 16):(basisXE c:E2[X])=XE c:=by
  rw [basisXE,Module.Basis.mk_apply]
theorem ZE_monic:ZE.Monic:=(SK_monic 4).map _
theorem degree_ZE:ZE.degree=16:=by rw [degree_eq_natDegree ZE_ne_zero,natDegree_ZE]; rfl
theorem rem_mem (p:E2[X]):p %ₘ ZE∈degreeLT E2 16:=by
  rw [mem_degreeLT]
  have:=degree_modByMonic_lt p ZE_monic
  rwa [degree_ZE] at this
noncomputable def rem16:E2[X] →ₗ[E2] degreeLT E2 16 :=
  (modByMonicHom ZE).codRestrict (degreeLT E2 16) rem_mem
noncomputable def kap (c:Fin 16):E2[X] →ₗ[E2] E2:=basisXE.coord c ∘ₗ rem16
theorem rem_eq (p:E2[X]):p %ₘ ZE = ∑ c:Fin 16,C (kap c p) * XE c:=by
  have:=congrArg Subtype.val (basisXE.sum_repr (rem16 p))
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul,basisXE_apply,smul_eq_C_mul] at this
  exact this.symm
theorem kap_sum (a:Fin 16→E2) (c:Fin 16):kap c (∑ c':Fin 16,C (a c') * XE c')=a c:=by
  have hm:(∑ c':Fin 16,C (a c') * XE c')∈degreeLT E2 16 :=
    Submodule.sum_mem _ fun c' _ ↦ by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (XE_mem c')
  have h:rem16 (∑ c':Fin 16,C (a c') * XE c') = ∑ c',a c' • basisXE c':=by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul,basisXE_apply,smul_eq_C_mul]
    show _ %ₘ ZE=_
    rw [(modByMonic_eq_self_iff ZE_monic).2 (by rw [degree_ZE]; exact mem_degreeLT.1 hm)]
  simp only [kap,LinearMap.comp_apply,h,Module.Basis.coord_apply,Module.Basis.repr_sum_self]
theorem kap_hP (hv:List E2) (c:Fin 16):kap c (hP hv)=hv.getD c 0:=by
  have:hP hv = ∑ c':Fin 16,C (hv.getD c' 0) * XE c':=by
    rw [hP]; exact (Fin.sum_univ_eq_sum_range (fun c ↦ C (hv.getD c 0) * XE c) 16).symm
  rw [this,kap_sum]
theorem comp_vanF4 (g:E2[X]):g.comp (Lvm6.Subfield32.Deployed.vanF 4) =
    ∑ c:Fin 16,C (kap c g) * (Lvm6.Subfield32.Deployed.novelF (16 * c):E2[X]) +
      Lvm6.Subfield32.Deployed.vanF 8 * (g /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4):=by
  conv_lhs => rw [← modByMonic_add_div g ZE]
  rw [add_comp,mul_comp,ZE_comp,rem_eq,Polynomial.sum_comp]
  congr 1
  refine sum_congr rfl fun c _ ↦ ?_
  rw [mul_comp,C_comp,XE_comp c.isLt]
theorem novelF_mul16 (u c:ℕ) (hu:u < 16) :
    (Lvm6.Subfield32.Deployed.novelF u:E2[X]) * Lvm6.Subfield32.Deployed.novelF (16 * c) =
      Lvm6.Subfield32.Deployed.novelF (16 * c + u):=by
  simp only [Lvm6.Subfield32.Deployed.novelF]
  rw [← Polynomial.map_mul,novel_16add c u hu]
def bv8 (n:ℕ):Fin 8→Bool:=fun i ↦ n.testBit i
theorem bitsToNat_bv8 {n:ℕ} (hn:n < 256):bitsToNat (bv8 n)=n:=bitsToNat_testBit (κ:=8) hn
theorem lowMsgF_novelF {n:ℕ} (hn:n < 256) :
    Lvm6.Subfield32.Deployed.lowMsgF 8 (Lvm6.Subfield32.Deployed.novelF n:E2[X])=Pi.single (bv8 n) 1:=by
  have:=Lvm6.Subfield32.Deployed.lowMsgF_msgPolyF_add (F:=E2) (κ:=8) (by norm_num)
    (Pi.single (bv8 n) 1) 0
  rwa [mul_zero,add_zero,Lvm6.Subfield32.Deployed.msgPolyF_single,bitsToNat_bv8 hn] at this
theorem bv8_inj {n m:ℕ} (hn:n < 256) (hm:m < 256) (h:bv8 n=bv8 m):n=m:=by
  rw [← bitsToNat_bv8 hn,← bitsToNat_bv8 hm,h]
theorem low_mapQ (Q:B32[X]) (u c:Fin 16) :
    Lvm6.Subfield32.Deployed.lowMsgF 8 (Q.map (algebraMap B32 E2)) (bv8 (16 * c + u)) =
      kap c ((splitD.cmp Q u).map (algebraMap B32 E2)):=by
  rw [map_asm,Finset.sum_congr rfl (fun u' _ ↦ by rw [comp_vanF4])]
  simp only [mul_add,mul_sum,sum_add_distrib,map_add,map_sum]
  have h2 : ∀ u':Fin 16,Lvm6.Subfield32.Deployed.lowMsgF 8
      ((Lvm6.Subfield32.Deployed.novelF u':E2[X]) * (Lvm6.Subfield32.Deployed.vanF 8 *
        (((splitD.cmp Q u').map (algebraMap B32 E2)) /ₘ ZE).comp (Lvm6.Subfield32.Deployed.vanF 4)))=0 :=
    fun u' ↦ by
      rw [mul_left_comm]; exact Lvm6.Subfield32.Deployed.lowMsgF_vanF_mul (by norm_num) _
  simp only [h2,sum_const_zero,add_zero]
  have h1 : ∀ u' c':Fin 16,Lvm6.Subfield32.Deployed.lowMsgF 8
      ((Lvm6.Subfield32.Deployed.novelF u':E2[X]) * (C (kap c' ((splitD.cmp Q u').map (algebraMap B32 E2))) *
        Lvm6.Subfield32.Deployed.novelF (16 * c'))) =
      kap c' ((splitD.cmp Q u').map (algebraMap B32 E2)) • Pi.single (bv8 (16 * c' + u')) 1:=fun u' c' ↦ by
    rw [mul_left_comm,novelF_mul16 _ _ u'.isLt,← smul_eq_C_mul,map_smul,
      lowMsgF_novelF (by omega)]
  simp only [h1,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [Finset.sum_eq_single u,Finset.sum_eq_single c]
  · rw [if_pos rfl,mul_one]
  · intro c' _ hc'
    rw [if_neg,mul_zero]
    intro h
    exact hc' (Fin.ext (by have:=bv8_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ c) h
  · intro u' _ hu'
    refine sum_eq_zero fun c' _ ↦ ?_
    rw [if_neg,mul_zero]
    intro h
    exact hu' (Fin.ext (by have:=bv8_inj (by omega) (by omega) h; omega))
  · intro h; exact absurd (mem_univ u) h
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Subfield32.Whir Lvm6.PQFields
theorem sum_range_mul' {M:Type*} [AddCommMonoid M] (f:ℕ→M) (m:ℕ) :
    ∀ n,∑ x∈range (n * m),f x = ∑ v∈range n,∑ a∈range m,f (m * v + a)
  | 0 => by simp
  | n + 1 => by
    rw [add_mul,one_mul,sum_range_add,sum_range_mul' f m n,sum_range_succ,mul_comm m n]
theorem eqAt_append (r1 r2:List E2) {a:ℕ} (a':ℕ) (ha:a < 2 ^ r1.length) :
    eqAt (r1 ++ r2) (2 ^ r1.length * a' + a)=eqAt r1 a * eqAt r2 a':=by
  unfold eqAt
  rw [List.length_append,prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    have hi':=mem_range.1 hi
    rw [Nat.testBit_two_pow_mul_add a' ha i,if_pos hi',List.getD_append _ _ _ _ hi']
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [Nat.testBit_two_pow_mul_add a' ha (r1.length + i),
      if_neg (show ¬ (r1.length + i < r1.length) by omega),
      List.getD_append_right _ _ _ _ (by omega),show r1.length + i - r1.length=i by omega]
noncomputable def wtE (Φ:List E2→E2) (b:ℕ):E2:=Φ (bitsE b)
def lane4 (b:ℕ):Fin 4→Bool:=fun i ↦ b.testBit i
noncomputable def tabU (U:Lvm6.Whir.Tup E2 (0 + 4)) (b:ℕ):E2 :=
  Lvm6.Subfield32.Deployed.lowMsgF 8 (U (lane4 b)) (bv8 (b / 16))
theorem testBit_lt_of {n i:ℕ} (k:ℕ) (hn:n < 2 ^ k) (hi:k≤ i):n.testBit i=false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hi))
theorem bitsE_eq (u:Fin 4→Bool) (c:Fin 8→Bool) :
    Lvm6.Subfield32.Deployed.bl u ++ Lvm6.Subfield32.Deployed.bl c=bitsE (16 * bitsToNat c + bitsToNat u):=by
  have hu:=bitsToNat_lt u
  apply List.ext_getElem
  · simp [Lvm6.Subfield32.Deployed.bl,bitsE]
  · intro i h1 h2
    have hi:i < 12:=by simpa [bitsE] using h2
    simp only [bitsE,List.getElem_map,List.getElem_range]
    rw [testBit_16mul_add _ _ _ (by simpa using hu)]
    by_cases h4:i < 4
    · rw [List.getElem_append_left (by simpa [Lvm6.Subfield32.Deployed.bl] using h4),if_pos h4]
      simp only [Lvm6.Subfield32.Deployed.bl,List.getElem_ofFn]
      rw [show (bitsToNat u).testBit i=u ⟨i,h4⟩ from testBit_bitsToNat u ⟨i,h4⟩]
    · rw [List.getElem_append_right (by simpa [Lvm6.Subfield32.Deployed.bl] using h4),if_neg h4]
      simp only [Lvm6.Subfield32.Deployed.bl,List.getElem_ofFn,List.length_ofFn]
      rw [show (bitsToNat c).testBit (i - 4)=c ⟨i - 4,by omega⟩ from testBit_bitsToNat c ⟨i - 4,by omega⟩]
theorem denE_tab (Φ:List E2→E2) (U:Lvm6.Whir.Tup E2 (0 + 4)) :
    Lvm6.Subfield32.Deployed.denE 8 Φ U = ∑ b∈range (2 ^ 12),wtE Φ b * tabU U b:=by
  unfold Lvm6.Subfield32.Deployed.denE
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ 16 * bitsToNat x.2 + bitsToNat x.1) (fun b ↦ (lane4 b,bv8 (b / 16)))
    (fun x _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun x _ ↦ ?_) (fun b hb ↦ ?_) (fun x _ ↦ ?_)
  · have:=bitsToNat_lt x.1; have:=bitsToNat_lt x.2
    simp only [mem_range]; norm_num at *; omega
  · have hu:=bitsToNat_lt x.1
    have hu':bitsToNat x.1 < 16:=by simpa using hu
    ext i
    · simp only [lane4]
      rw [testBit_16mul_add _ _ _ hu',if_pos (by omega),testBit_bitsToNat]
    · simp only [bv8]
      rw [show (16 * bitsToNat x.2 + bitsToNat x.1) / 16=bitsToNat x.2 by omega,testBit_bitsToNat]
  · have hb':=mem_range.1 hb
    rw [bitsToNat_bv8 (by omega),show bitsToNat (lane4 b)=b % 16 from
      (bitsToNat_testBit (κ:=4) (j:=b % 16) (by omega)).symm ▸ by
        congr 1; funext i; simp only [lane4]
        rw [show (16:ℕ)=2 ^ 4 by norm_num,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]]
    omega
  · have hu:=bitsToNat_lt x.1
    have hu':bitsToNat x.1 < 16:=by simpa using hu
    simp only [wtE,tabU]
    rw [← bitsE_eq]
    have e1:lane4 (16 * bitsToNat x.2 + bitsToNat x.1)=x.1:=by
      funext i; simp only [lane4]
      rw [testBit_16mul_add _ _ _ hu',if_pos (by omega),testBit_bitsToNat]
    have e2:bv8 ((16 * bitsToNat x.2 + bitsToNat x.1) / 16)=x.2:=by
      funext i; simp only [bv8]
      rw [show (16 * bitsToNat x.2 + bitsToNat x.1) / 16=bitsToNat x.2 by omega,testBit_bitsToNat]
    rw [e1,e2]
theorem bitsToNat_lane4 {l:ℕ} (hl:l < 16):bitsToNat (lane4 l)=l:=bitsToNat_testBit (κ:=4) hl
theorem laneN_eq (u:Fin 4→Bool):laneN u=bitsToNat u:=by
  unfold laneN bitsToNat
  refine sum_congr rfl fun i _ ↦ ?_
  cases u i <;> simp
theorem lane4_16mul_add (v:ℕ) {l:ℕ} (hl:l < 16):lane4 (16 * v + l)=lane4 l:=by
  funext i; simp only [lane4]; rw [testBit_16mul_add _ _ _ hl,if_pos (by omega)]
theorem sum_lane {M:Type*} [AddCommMonoid M] (G:(Fin (0 + 4)→Bool)→M) :
    ∑ u,G u = ∑ l∈range 16,G (lane4 l):=by
  refine Finset.sum_nbij' (fun u ↦ bitsToNat u) lane4 (fun u _ ↦ ?_) (fun _ _ ↦ mem_univ _)
    (fun u _ ↦ ?_) (fun l hl ↦ bitsToNat_lane4 (mem_range.1 hl)) (fun u _ ↦ ?_)
  · have:=bitsToNat_lt u; simp only [mem_range]; simpa using this
  · funext i; simp only [lane4]; exact testBit_bitsToNat u i
  · congr 1; funext i; simp only [lane4]; exact (testBit_bitsToNat u i).symm
noncomputable def yv (bas:Module.Basis (Fin 4) B32 E2) (rs:List E2) (j:Row64 × Fin 16):E2 :=
  eqAt (rs.take 4) (laneN j.1.1) * bas j.1.2 * eqAt ((rs.drop 4).take 4) j.2
theorem eqAt_split (rs:List E2) (hl:rs.length=12) {l u:ℕ} (c:ℕ) (hl':l < 16) (hu:u < 16) :
    eqAt rs (16 * (16 * c + u) + l) =
      eqAt (rs.take 4) l * eqAt ((rs.drop 4).take 4) u * eqAt (rs.drop 8) c:=by
  have h4:(rs.take 4).length=4:=by rw [List.length_take]; omega
  have h4':((rs.drop 4).take 4).length=4:=by rw [List.length_take,List.length_drop]; omega
  conv_lhs => rw [← List.take_append_drop 4 rs]
  rw [show (16:ℕ)=2 ^ (rs.take 4).length by rw [h4]; norm_num]
  rw [eqAt_append _ _ _ (by rw [h4]; omega)]
  conv_lhs => rw [← List.take_append_drop 4 (rs.drop 4)]
  rw [show 2 ^ (rs.take 4).length=2 ^ ((rs.drop 4).take 4).length by rw [h4,h4'],
    eqAt_append _ _ _ (by rw [h4']; omega),List.drop_drop,mul_assoc]
theorem ftil_eq (bas:Module.Basis (Fin 4) B32 E2) (Q:Row64→B32[X]) (rs:List E2) (hl:rs.length=12) :
    ∑ b∈range (2 ^ 12),eqAt rs b * tabU (liftT bas Q) b =
      ∑ c∈range 16,eqAt (rs.drop 8) c * ∑ j:Row64 × Fin 16,yv bas rs j *
        Lvm6.Subfield32.Deployed.lowMsgF 8 ((Q j.1).map (algebraMap B32 E2)) (bv8 (16 * c + j.2)):=by
  rw [show 2 ^ 12=(16 * 16) * 16 by norm_num,sum_range_mul' _ 16 (16 * 16)]
  rw [sum_range_mul' _ 16 16]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_lane]
  simp only [mul_sum]
  conv_rhs => enter [2,l]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun u ↦ ∑ l∈range 16,eqAt rs (16 * (16 * c + u) + l) *
    tabU (liftT bas Q) (16 * (16 * c + u) + l)) 16]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun l hl' ↦ ?_
  have hl'':=mem_range.1 hl'
  rw [eqAt_split rs hl c hl'' u.isLt,tabU,lane4_16mul_add _ hl'',
    show (16 * (16 * c + u) + l) / 16=16 * c + u by omega,liftT]
  simp only [map_sum,Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← smul_eq_C_mul,map_smul,Pi.smul_apply,smul_eq_mul,yv,laneN_eq,bitsToNat_lane4 hl'']
  ring
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18
theorem core_psi (bas:Module.Basis (Fin 4) B32 E2) (φ:Vec B32 Row64) (hD:φ.1.Monic) (hv:List E2)
    (rs:List E2) (hl:rs.length=12)
    (hΨ:Psi splitD hD (hP hv) (fun j ↦ C (yv bas rs j))=0) :
    ∑ c∈range 16,eqAt (rs.drop 8) c * hv.getD c 0 =
      ∑ b∈range (2 ^ 12),eqAt rs b * tabU (liftT bas fun i ↦ φ.2 i /ₘ φ.1) b:=by
  rw [ftil_eq bas _ rs hl]
  have hh:=psi_zero splitD hD (hP hv) (yv bas rs) hΨ
  refine sum_congr rfl fun c hc ↦ ?_
  have hc':=mem_range.1 hc
  have key:=kap_hP hv ⟨c,hc'⟩
  rw [hh,map_sum] at key
  have key2:hv.getD c 0 = ∑ j:Row64 × Fin 16,yv bas rs j *
      Lvm6.Subfield32.Deployed.lowMsgF 8 (((fun i ↦ φ.2 i /ₘ φ.1) j.1).map (algebraMap B32 E2))
        (bv8 (16 * c + j.2)):=by
    rw [← key]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul,map_smul,smul_eq_mul,low_mapQ _ j.2 ⟨c,hc'⟩]
  rw [key2]
theorem gPre_spec {z t:E2} (hz:z.im≠0):aeval z (gPre z t)=t:=by
  have h:=mem_range_aeval (e:=t) hz
  unfold gPre
  rw [dif_pos h]
  exact h.choose_spec
theorem eqAt_15 (rs:List E2) (hl:rs.length=12):eqAt ((rs.drop 4).take 4) 15=r58 rs:=by
  have h4:((rs.drop 4).take 4).length=4:=by rw [List.length_take,List.length_drop]; omega
  have hb : ∀ i∈range 4,Nat.testBit 15 i=true:=by decide
  rw [eqAt,h4,prod_congr rfl (fun i hi ↦ by rw [if_pos (hb i hi)])]
  simp only [prod_range_succ,prod_range_zero,one_mul,r58]
  simp [List.getD_eq_getElem?_getD]
theorem sum_V' (rs h V:List E2) (ζ:E2) (hl:rs.length=12) (hV:V.length=15) (hr:r58 rs≠0) :
    ∑ u:Fin 16,eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0=hAt h ζ:=by
  rw [Fin.sum_univ_eq_sum_range (fun u ↦ eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0) 16,
    sum_range_succ,eqAt_15 rs hl,List.getD_append_right _ _ _ _ (by omega),hV]
  have e : ∀ u∈range 15,eqAt ((rs.drop 4).take 4) u * (V ++ [v15 rs h V ζ]).getD u 0 =
      eqAt ((rs.drop 4).take 4) u * V.getD u 0:=fun u hu ↦ by
    rw [List.getD_append _ _ _ _ (by rw [hV]; exact mem_range.1 hu)]
  rw [sum_congr rfl e,Nat.sub_self,v15]
  simp only [List.getD_cons_zero]
  rw [mul_div_cancel₀ _ hr,← add_assoc,add_right_comm,add_self_E2,zero_add]
theorem not_ClFD (bas:Module.Basis (Fin 4) B32 E2) (φ:Vec B32 Row64) (hD:φ.1.Monic)
    (rs h V:List E2) (ζ:E2) (hl:rs.length=12) (hV:V.length=15) (hr:r58 rs≠0) (hζ:ζ.im≠0)
    (hΨ:(Psi splitD hD (hP h) (fun j ↦ C (yv bas rs j))).eval (cE * ζ)≠0) :
    ¬ ClFD bas ⟨rs,h,ζ,V ++ [v15 rs h V ζ]⟩ (liftV bas φ).1 (liftV bas φ).2:=by
  rintro ⟨χ,hχ,hd⟩
  have hχφ:χ=φ:=liftV_injective bas hχ
  subst hχφ
  set o:OutD:=⟨rs,h,ζ,V ++ [v15 rs h V ζ]⟩ with ho
  have hz:(zeta' o).im≠0:=zeta'_im (o:=o) hζ
  have hF:Folding splitD (zeta' o) (fun j ↦ C (yv bas rs j)) (PhiD o) (MuD bas o) :=
    folding_product (σ:=splitD) (f:=fun i ↦ gPre (zeta' o) (y1 bas o i)) (y'':=y2 o) fun i u ↦ by
      rw [eval_C,gPre_spec hz]; rfl
  refine bf_defect_ne (σ:=splitD) hF hD (h:=hP h) hΨ
    (g := ∑ u:Fin 16,((basisNovel u:degreeLT B32 16):B32[X]) * aeval W4B (gPre (zeta' o) (o.V.getD u 0)))
    ?_ hd
  have hasm:(∑ u:Fin 16,((basisNovel u:degreeLT B32 16):B32[X]) *
      aeval W4B (gPre (zeta' o) (o.V.getD u 0)))=splitD.asm fun u ↦ gPre (zeta' o) (o.V.getD u 0):=rfl
  rw [hasm,PhiD]
  simp only [splitD.cmp_asm,gPre_spec hz]
  rw [show zeta' o=cE * ζ from rfl,hP_eval]
  exact sum_V' rs h V ζ hl hV hr
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal
structure Ctx where
  bas:Module.Basis (Fin 4) B32 E2
  w:Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)
  σ:E2
  s:Fin (159 + 1)→E2
  v:List E2
variable (X:Ctx)
noncomputable def Ctx.U (φ:Vec B32 Row64):Lvm6.Whir.Tup E2 (0 + 4):=liftT X.bas fun i ↦ φ.2 i /ₘ φ.1
def Ctx.Bad (cs:List (ℕ × ℕ × Word)) (φ:Vec B32 Row64):Prop :=
  φ.1.Monic∧nrm 255 φ≤3∧(N2 X.bas).nm ((V2 X.bas).word cs) X.s X.v=some (liftV X.bas φ) ∧
    X.w.1=8∧Lvm6.Subfield32.Deployed.denE 8 X.w.2 (X.U φ)≠X.σ
open Classical in
noncomputable def Ctx.nphi (cs:List (ℕ × ℕ × Word)):Option (Vec B32 Row64) :=
  if h : ∃ φ,X.Bad cs φ then some h.choose else none
variable {X}
theorem Ctx.nphi_bad {cs:List (ℕ × ℕ × Word)} {φ:Vec B32 Row64} (h:X.nphi cs=some φ):X.Bad cs φ:=by
  unfold Ctx.nphi at h
  split_ifs at h with hb
  · cases h; exact hb.choose_spec
theorem Ctx.nphi_of_bad {cs:List (ℕ × ℕ × Word)} {φ:Vec B32 Row64} (h:X.Bad cs φ):X.nphi cs=some φ:=by
  have hb : ∃ φ,X.Bad cs φ:=⟨φ,h⟩
  unfold Ctx.nphi
  rw [dif_pos hb]
  congr 1
  have h1:=hb.choose_spec.2.2.1
  rw [h.2.2.1,Option.some.injEq] at h1
  exact liftV_injective X.bas h1.symm
theorem Ctx.nphi_monic {cs:List (ℕ × ℕ × Word)} {φ:Vec B32 Row64} (h:X.nphi cs=some φ):φ.1.Monic :=
  (X.nphi_bad h).1
variable (X)
noncomputable def Ctx.tab (φ:Vec B32 Row64):ℕ→E2:=tabU (X.U φ)
noncomputable def Ctx.wt:ℕ→E2:=wtE X.w.2
def RInv (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (cs:List (ℕ × ℕ × Word)):Prop :=
  J cs ∧ ∀ φ,X.nphi cs=some φ→st.1≠tsum st.2 (X.tab φ) X.wt
def newS (m:List E2) (st:E2 × List E2) (r:E2):E2:=m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0
def GoodR (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (m:List E2) (u:Fin (0 + 1)→E2)
    (cs:List (ℕ × ℕ × Word)):Prop :=
  J cs ∧ ∀ φ,X.nphi cs=some φ→newS m st (u 0)≠tsum (st.2 ++ [u 0]) (X.tab φ) X.wt
theorem fin1_ext {u u':Fin (0 + 1)→E2} (h:u 0=u' 0):u=u':=by
  funext i; rw [show i=0 from Fin.ext (by omega)]; exact h
open Classical in
theorem round_esc (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (m:List E2) (hl:st.2.length < 12)
    (cs:List (ℕ × ℕ × Word)) (hI:RInv X J st cs) :
    grpTE E2 (2 ^ 62) 0 (fun u ↦ ¬ GoodR X J st m u cs)≤thrP (2 ^ 62) * ((2:ℕ) / (Fintype.card E2:ℝ≥0∞)):=by
  rw [grpTE_eq,show (Fintype.card E2:ℝ≥0∞) ^ (0 + 1)=Fintype.card E2 from pow_one _]
  gcongr
  obtain ⟨hJ,hR⟩:=hI
  rcases hφ:X.nphi cs with _ | φ
  · have:(univ.filter fun u:Fin (0 + 1)→E2 ↦ ¬ GoodR X J st m u cs) = ∅ := by
      refine filter_false_of_mem fun u _ ↦ ?_
      exact not_not.2 ⟨hJ,fun φ h ↦ by rw [hφ] at h; cases h⟩
    rw [this,card_empty]; norm_num
  · set q:=qpoly st.2 (X.tab φ) X.wt
    have hσ:st.1≠q.eval 0 + q.eval 1:=by rw [qpoly_sum _ _ _ hl]; exact hR φ hφ
    have hb:=card_round_bad st.1 (m.getD 0 0) (m.getD 1 0) q (natDegree_qpoly _ _ _) hσ
    have hle:(univ.filter fun u:Fin (0 + 1)→E2 ↦ ¬ GoodR X J st m u cs).card ≤
        (univ.filter fun r:E2 ↦ m.getD 0 0 + r * (st.1 + m.getD 1 0) + r ^ 2 * m.getD 1 0=q.eval r).card:=by
      refine card_le_card_of_injOn (fun u ↦ u 0) (fun u hu ↦ ?_) (fun u _ u' _ h ↦ fin1_ext h)
      simp only [coe_filter,mem_univ,true_and,Set.mem_setOf_eq,GoodR,not_and,not_forall,
        not_not] at hu ⊢
      obtain ⟨φ',hφ',he⟩:=hu hJ
      rw [hφ,Option.some.injEq] at hφ'
      subst hφ'
      rw [qpoly_eval _ _ _ _ hl]
      exact he
    exact_mod_cast hle.trans hb
noncomputable def readsA (Inv:List (ℕ × ℕ × Word)→Prop) (k:ℕ) :
    ASpecFam (readFs chalE2 k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εIB_enn :=
  ASpecFam.ofNoQuery (noQuery_readFs_chalE2 k) (reach_noGrind_zero (noGrind_readFs_chalE2 k))
    ((readFsSpec chalE2 (Inv:=Inv) (T:=0) bot_le bot_le k).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by split_ifs <;> simp) le_rfl)
noncomputable def readsL (Inv:List (ℕ × ℕ × Word)→Prop):(k:ℕ) →
    ASpecFam (readFs chalE2 k) (fun h ↦ Inv (commits h)) (fun xs h ↦ Inv (commits h)∧xs.length=k) εIB_enn
  | 0 => (ASpecFam.ret (Post:=fun (xs:List E2) h ↦ Inv (commits h)∧xs.length=0) []).mono
      (fun _ hp ↦ ⟨hp,rfl⟩) (fun _ _ h ↦ h) le_rfl
  | k + 1 => (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
      (readFSpec chalE2 (Inv:=Inv) (T:=0) bot_le)).bind' fun x ↦
      (readsL Inv k).bind' fun xs ↦
        (ASpecFam.ret (Post:=fun (ys:List E2) h ↦ Inv (commits h)∧ys.length=k + 1) (x :: xs)).mono
          (fun _ hp ↦ ⟨hp.1,by simp [hp.2]⟩) (fun _ _ h ↦ h) le_rfl
noncomputable def grpA (T:ℕ) (hT:T≤2 ^ 64) (Inv:List (ℕ × ℕ × Word)→Prop)
    (Good:(Fin (0 + 1)→E2)→List (ℕ × ℕ × Word)→Prop) (e:ℝ≥0∞) (he:e≤εIB_enn)
    (hesc : ∀ cs,Inv cs→grpTE E2 T 0 (fun u ↦ ¬ Good u cs)≤e) :
    ASpecFam (chalE2T.grpT T 0) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) εIB_enn :=
  (ASpecFam.ofNoQuery (noQuery_grp6T T 0) (reach_noGrind_zero (noGrind_grp6T T 0))
    (chalE2T.grpSpecT T 0 hT Inv Good e (lt_of_le_of_lt he εIB_lt_one) hesc)).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) he
noncomputable def roundA (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (hl:st.2.length < 12) :
    ASpecFam (roundD st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h)∧st'.2.length=st.2.length + 1) εIB_enn:=by
  unfold roundD
  refine (readsA (RInv X J st) 2).bind' fun m ↦ ?_
  refine (grpA (2 ^ 62) (by norm_num) (RInv X J st) (GoodR X J st m) _ round_esc_le
    (round_esc X J st m hl)).bind' fun rv ↦ ?_
  exact (ASpecFam.ret (Post:=fun (st':E2 × List E2) h ↦ RInv X J st' (commits h) ∧
      st'.2.length=st.2.length + 1) _).mono
    (fun _ hp ↦ ⟨⟨hp.1,fun φ hφ ↦ hp.2 φ hφ⟩,by simp⟩) (fun _ _ h ↦ h) le_rfl
noncomputable def roundsA (J:List (ℕ × ℕ × Word)→Prop):(k:ℕ)→(st:E2 × List E2) →
    st.2.length + k=12 →
    ASpecFam (roundsD k st) (fun h ↦ RInv X J st (commits h))
      (fun st' h ↦ RInv X J st' (commits h)∧st'.2.length=12) εIB_enn
  | 0,st,hl => (ASpecFam.ret (Post:=fun (st':E2 × List E2) h ↦ RInv X J st' (commits h) ∧
      st'.2.length=12) st).mono (fun _ hp ↦ ⟨hp,by omega⟩) (fun _ _ h ↦ h) le_rfl
  | k + 1,st,hl => (roundA X J st (by omega)).bind' fun st' ↦
      if hst:st'.2.length=st.2.length + 1 then
        (roundsA J k st' (by omega)).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ (hst hp.2).elim) (fun _ _ h ↦ h) le_rfl
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal
variable (X:Ctx)
theorem tsum_nil (f w:ℕ→E2):tsum [] f w = ∑ b∈range (2 ^ 12),f b * w b:=rfl
theorem tsum_full (rs:List E2) (hl:rs.length=12) (f w:ℕ→E2) :
    tsum rs f w=(∑ b∈range (2 ^ 12),eqAt rs b * f b) * (∑ b∈range (2 ^ 12),eqAt rs b * w b):=by
  rw [tsum,hl,Nat.sub_self,pow_zero,sum_range_one,ftab_eq,ftab_eq,hl]
  simp
def Inv2 (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (hv:List E2) (cs:List (ℕ × ℕ × Word)) :
    Prop :=
  J cs∧st.2.length=12 ∧ ∀ φ (hφ:X.nphi cs=some φ),
    Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv X.bas st.2 j))≠0
def GoodZ (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (hv:List E2) (u:Fin (0 + 1)→E2)
    (cs:List (ℕ × ℕ × Word)):Prop :=
  J cs∧st.2.length=12 ∧ ∀ φ (hφ:X.nphi cs=some φ),(u 0).im≠0 →
    (Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv X.bas st.2 j))).eval (cE * u 0)≠0
def Inv3 (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (hv:List E2) (ζ:E2)
    (cs:List (ℕ × ℕ × Word)):Prop :=
  J cs∧st.2.length=12∧ζ.im≠0 ∧ ∀ φ (hφ:X.nphi cs=some φ),
    (Psi splitD (Ctx.nphi_monic hφ) (hP hv) (fun j ↦ C (yv X.bas st.2 j))).eval (cE * ζ)≠0
def CorePost (J:List (ℕ × ℕ × Word)→Prop) (o:OutD) (h₀:List Ev):Prop :=
  J (commits h₀)∧admD o ∧ ∀ D P,(N2 X.bas).nm ((V2 X.bas).word (commits h₀)) X.s X.v=some (D,P) →
    X.w.1=8→Lvm6.Subfield32.Deployed.WtE.den X.w ((N2 X.bas).rd D P)≠X.σ → ¬ ClFD X.bas o D P
theorem check_step (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (hv:List E2)
    (cs:List (ℕ × ℕ × Word)) (hI:RInv X J st cs∧st.2.length=12)
    (hc:st.1=wTil X.w.2 st.2 * ∑ c∈range 16,eqAt (st.2.drop 8) c * hv.getD c 0):Inv2 X J st hv cs:=by
  obtain ⟨⟨hJ,hR⟩,hl⟩:=hI
  refine ⟨hJ,hl,fun φ hφ hΨ ↦ hR φ hφ ?_⟩
  rw [tsum_full _ hl,hc,core_psi X.bas φ _ hv st.2 hl hΨ,mul_comm]
  rfl
open Classical in
theorem zeta_esc (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (hv:List E2)
    (cs:List (ℕ × ℕ × Word)) (hI:Inv2 X J st hv cs) :
    grpTE E2 (2 ^ 59) 0 (fun u ↦ ¬ GoodZ X J st hv u cs) ≤
      thrP (2 ^ 59) * ((18:ℕ) / (Fintype.card E2:ℝ≥0∞)):=by
  rw [grpTE_eq,show (Fintype.card E2:ℝ≥0∞) ^ (0 + 1)=Fintype.card E2 from pow_one _]
  gcongr
  obtain ⟨hJ,hl,hΨ⟩:=hI
  rcases hφ:X.nphi cs with _ | φ
  · have:(univ.filter fun u:Fin (0 + 1)→E2 ↦ ¬ GoodZ X J st hv u cs) = ∅ := by
      refine filter_false_of_mem fun u _ ↦ ?_
      exact not_not.2 ⟨hJ,hl,fun φ h ↦ by rw [hφ] at h; cases h⟩
    rw [this,card_empty]; norm_num
  · have hm:=Ctx.nphi_monic hφ
    have hn:=(X.nphi_bad hφ).2.1
    have hle:(univ.filter fun u:Fin (0 + 1)→E2 ↦ ¬ GoodZ X J st hv u cs).card ≤
        (bfBad splitD hm (hP hv) (fun j ↦ C (yv X.bas st.2 j))).card:=by
      refine card_le_card_of_injOn (fun u ↦ cE * u 0) (fun u hu ↦ ?_)
        (fun u _ u' _ h ↦ fin1_ext (mul_left_cancel₀ cE_ne_zero h))
      simp only [coe_filter,mem_univ,true_and,Set.mem_setOf_eq,GoodZ,not_and,not_forall,
        not_not] at hu
      obtain ⟨φ',hφ',hζ,he⟩:=hu hJ hl
      rw [hφ,Option.some.injEq] at hφ'
      subst hφ'
      simp only [bfBad,coe_filter,mem_univ,true_and,Set.mem_setOf_eq]
      exact ⟨zeta'_im (o:=⟨[],[],u 0,[]⟩) hζ,he⟩
    have hb:=card_bfBad_le (d:=255) (r₀:=3) (e:=0) splitD hm hn (h:=hP hv)
      (y:=fun j ↦ C (yv X.bas st.2 j)) (fun j ↦ by simp) (hΨ φ hφ)
    have h15:=natDegree_hP hv
    have:3 + max (hP hv).natDegree (0 + 255 / 16)≤18:=by
      rw [show 0 + 255 / 16=15 by norm_num,max_eq_right h15]
    exact_mod_cast hle.trans (hb.trans this)
theorem final_step (J:List (ℕ × ℕ × Word)→Prop) (st:E2 × List E2) (hv:List E2) (ζ:E2) (V:List E2)
    (h₀:List Ev) (h3:Inv3 X J st hv ζ (commits h₀)) (hV:V.length=15) (hr:r58 st.2≠0) :
    CorePost X J ⟨st.2,hv,ζ,V ++ [v15 st.2 hv V ζ]⟩ h₀:=by
  obtain ⟨hJ,hl,hζ,hΨ⟩:=h3
  refine ⟨hJ,hζ,fun D P hnm hw hden ↦ ?_⟩
  obtain ⟨φs,φ,hG,rfl,hn,hlift⟩:=nmD_some X.bas hnm
  have hm:φ.1.Monic:=(hG.1 φ rfl).1.1
  have hD':D=(liftV X.bas φ).1:=by rw [hlift]
  have hP':P=(liftV X.bas φ).2:=by rw [hlift]
  subst hD' hP'
  have hbad:X.Bad (commits h₀) φ:=by
    refine ⟨hm,hn,hnm,hw,?_⟩
    have e:Lvm6.Subfield32.Deployed.WtE.den X.w ((N2 X.bas).rd (liftV X.bas φ).1 (liftV X.bas φ).2) =
        Lvm6.Subfield32.Deployed.denE 8 X.w.2 (X.U φ):=by
      rw [rd_liftV X.bas φ hm hn]
      show Lvm6.Subfield32.Deployed.denE X.w.1 X.w.2 _=_
      rw [hw]; rfl
    rw [← e]; exact hden
  have hφ:=Ctx.nphi_of_bad hbad
  exact not_ClFD X.bas φ hm st.2 hv V ζ hl hV hr hζ (hΨ φ hφ)
noncomputable def innerCore (J:List (ℕ × ℕ × Word)→Prop) :
    ASpecFam (innerD X.w X.σ X.s X.v) (fun h ↦ RInv X J (X.σ,[]) (commits h)) (CorePost X J) εIB_enn:=by
  unfold innerD
  refine (roundsA X J 12 (X.σ,[]) rfl).bind' fun st ↦ ?_
  refine (readsA (fun cs ↦ RInv X J st cs∧st.2.length=12) 16).bind' fun hv ↦ ?_
  refine (ASpecFam.require (Post:=fun _ h ↦ Inv2 X J st hv (commits h))
    fun h₀ hp hc ↦ check_step X J st hv _ hp hc).bind' fun _ ↦ ?_
  refine (grpA (2 ^ 59) (by norm_num) (Inv2 X J st hv) (GoodZ X J st hv) _ zeta_esc_le
    (zeta_esc X J st hv)).bind' fun zv ↦ ?_
  refine (ASpecFam.require (Post:=fun _ h ↦ Inv3 X J st hv (gv (k:=1) zv 0) (commits h))
    fun h₀ hp hc ↦ ⟨hp.1,hp.2.1,hc,fun φ hφ ↦ hp.2.2 φ hφ hc⟩).bind' fun _ ↦ ?_
  refine (readsL (Inv3 X J st hv (gv (k:=1) zv 0)) 15).bind' fun V ↦ ?_
  refine (ASpecFam.require (Post:=fun _ h ↦ Inv3 X J st hv (gv (k:=1) zv 0) (commits h)∧V.length=15 ∧
    r58 st.2≠0) fun h₀ hp hc ↦ ⟨hp.1,hp.2,hc⟩).bind' fun _ ↦ ?_
  exact (ASpecFam.ret (Post:=CorePost X J) _).mono
    (fun h₀ hp ↦ final_step X J st hv _ V h₀ hp.1 hp.2.1 hp.2.2) (fun _ _ h ↦ h) le_rfl
theorem start_inv (J:List (ℕ × ℕ × Word)→Prop) (cs:List (ℕ × ℕ × Word)) (hJ:J cs) :
    RInv X J (X.σ,[]) cs:=by
  refine ⟨hJ,fun φ hφ ↦ ?_⟩
  have hb:=X.nphi_bad hφ
  intro he
  apply hb.2.2.2.2
  rw [denE_tab]
  simp only at he
  rw [he,tsum_nil]
  exact sum_congr rfl fun b _ ↦ mul_comm _ _
end Lvm6.Whir.PQ.CNP18
set_option autoImplicit false
namespace Lvm6.Whir.PQ.CNP18
open Polynomial Finset LeanVM.Parameters Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Subfield32.Whir
  Lvm6.PQFields ProjQuotientTest Lvm6.Whir.PQ.P18 Lvm6.Whir LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm6.Params17BS
open scoped ENNReal
theorem innerASpec_V2_le (b:Module.Basis (Fin 4) B32 E2) {εmax:ℝ≥0∞} (hε:εIB_enn≤εmax) (h2:ℕ) :
    InnerASpec εmax (V2 b) h2:=by
  intro w σ s v hw
  let X:Ctx:=⟨b,w,σ,s,v⟩
  let J:List (ℕ × ℕ × Word)→Prop:=fun cs ↦ cs.length=(V2 b).i + 1 ∧
    (∃ wd0 Wc,cs[(V2 b).i]? = some (h2,wd0,Wc))∧SmpGood (V2 b).N ((V2 b).word cs) s ∧
    PinViol (V2 b).N ((V2 b).word cs) s v (Lvm6.Subfield32.Deployed.WtE.den w) σ
  exact ⟨(innerCore X J).mono (fun h hp ↦ start_inv X J (commits h) hp)
    (fun o h hp ↦ ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2.1,
      fun D P hnm ↦ hp.2.2 D P hnm hw.1 (hp.1.2.2.2 D P hnm)⟩) hε⟩
theorem innerASpecU_V2_le (b:Module.Basis (Fin 4) B32 E2) {εmax:ℝ≥0∞} (hε:εIB_enn≤εmax) (h2:ℕ) :
    InnerASpecU εmax (V2 b) h2:=by
  intro w σ s v Nl
  let X:Ctx:=⟨b,w,σ,s,v⟩
  let J:List (ℕ × ℕ × Word)→Prop:=fun cs ↦ cs.length=(V2 b).i + 1 ∧
    (∃ wd0 Wc,cs[(V2 b).i]? = some (h2,wd0,Wc))
  exact ⟨((innerCore X J).frameAll (fun h ↦ Nl≤h.length)
    (fun h l hh ↦ le_trans hh (by simp))).mono
    (fun h hp ↦ ⟨start_inv X J (commits h) ⟨hp.1,hp.2.1⟩,hp.2.2.ge⟩)
    (fun o h hp ↦ ⟨hp.1.1.1,hp.1.1.2,hp.2,hp.1.2.1,fun hw D P hnm hcl ↦ by
      by_contra hne
      exact hp.1.2.2 D P hnm hw.1 hne hcl⟩) hε⟩
theorem innerASpec_V2 (b:Module.Basis (Fin 4) B32 E2):InnerASpec εIB_enn (V2 b) 22 :=
  innerASpec_V2_le b le_rfl 22
theorem innerASpecU_V2 (b:Module.Basis (Fin 4) B32 E2):InnerASpecU εIB_enn (V2 b) 22 :=
  innerASpecU_V2_le b le_rfl 22
end Lvm6.Whir.PQ.CNP18
end
