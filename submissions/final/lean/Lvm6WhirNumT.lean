import Lvm6WhirLevel
import Lvm6WhirNum2
import Lvm6Params17BS

-- Lvm6WhirOod2.lean
section
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
variable {n n' m':ℕ} (L:TailIface F n n' m')
def OodOK2 (z z':Fin (L.ko + 1)→F) (g:Wd F n' m') (A':ℕ):Prop :=
  ∀ U∈tupleList L.dom' g A' L.d',∀ V∈tupleList L.dom' g A' L.d',L.key U≠L.key V →
    L.ood z U≠L.ood z V∨L.ood z' U≠L.ood z' V
open Classical in
theorem card_ood2Bad_le (g:Wd F n' m') (A':ℕ) (hgap:n' * L.d' < A' * A') :
    (univ.filter fun zz:(Fin (L.ko + 1)→F) × (Fin (L.ko + 1)→F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2:=by
  set Ls:=tupleList L.dom' g A' L.d'
  let agreeAt:Tup F m'→Tup F m'→Finset (Fin (L.ko + 1)→F):=fun U V ↦
    univ.filter fun z ↦ L.ood z U=L.ood z V
  let bad:Finset (Tup F m')→Finset ((Fin (L.ko + 1)→F) × (Fin (L.ko + 1)→F)):=fun s ↦
    univ.filter fun zz ↦ ∃ U∈s,∃ V∈s,L.key U≠L.key V∧L.ood zz.1 U=L.ood zz.1 V ∧
      L.ood zz.2 U=L.ood zz.2 V
  have hsub:(univ.filter fun zz:(Fin (L.ko + 1)→F) × (Fin (L.ko + 1)→F) ↦ ¬ OodOK2 L zz.1 zz.2 g A') ⊆
      (Ls.powersetCard 2).biUnion bad:=by
    intro zz hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,OodOK2,not_forall,not_or,not_not,
      exists_prop] at hz
    obtain ⟨U,hU,V,hV,hk,he,he'⟩:=hz
    have hne:U≠V:=fun h ↦ hk (h ▸ rfl)
    refine Finset.mem_biUnion.mpr ⟨{U,V},Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hU (Finset.singleton_subset_iff.mpr hV),Finset.card_pair hne⟩,?_⟩
    simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨U,by simp,V,by simp,hk,he,he'⟩
  have hbad : ∀ s∈Ls.powersetCard 2,(bad s).card≤(L.δ * Fintype.card F ^ L.ko) ^ 2:=by
    intro s hs
    obtain ⟨hsL,hs2⟩:=Finset.mem_powersetCard.mp hs
    obtain ⟨U,V,hne,rfl⟩:=Finset.card_eq_two.mp hs2
    have hU:=(mem_tupleList _ _ _ _ U).mp (hsL (by simp))
    have hV:=(mem_tupleList _ _ _ _ V).mp (hsL (by simp))
    by_cases hk:L.key U=L.key V
    · refine (Finset.card_eq_zero.mpr ?_).trans_le (Nat.zero_le _)
      refine Finset.filter_eq_empty_iff.mpr fun z _ ⟨a,ha,b,hb,hab,_⟩ ↦ hab ?_
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hk]
    · have hsep:=L.ood_sep U V hU.1 hV.1 hk
      have hsub2:bad {U,V} ⊆ agreeAt U V ×ˢ agreeAt U V:=by
        intro zz hzz
        simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and] at hzz
        obtain ⟨a,ha,b,hb,hab,he,he'⟩:=hzz
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
        simp only [agreeAt,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨he,he'⟩
        · exact ⟨he.symm,he'.symm⟩
        · exact absurd rfl hab
      calc (bad {U,V}).card≤(agreeAt U V ×ˢ agreeAt U V).card:=Finset.card_le_card hsub2
        _=(agreeAt U V).card * (agreeAt U V).card:=Finset.card_product _ _
        _≤(L.δ * Fintype.card F ^ L.ko) * (L.δ * Fintype.card F ^ L.ko):=Nat.mul_le_mul hsep hsep
        _=_:=(sq _).symm
  calc (univ.filter fun zz:(Fin (L.ko + 1)→F) × (Fin (L.ko + 1)→F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card
      ≤ ((Ls.powersetCard 2).biUnion bad).card:=Finset.card_le_card hsub
    _ ≤ ∑ s∈Ls.powersetCard 2,(bad s).card:=Finset.card_biUnion_le
    _ ≤ ∑ _s∈Ls.powersetCard 2,(L.δ * Fintype.card F ^ L.ko) ^ 2:=Finset.sum_le_sum hbad
    _=Ls.card.choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2:=by
        rw [Finset.sum_const,Finset.card_powersetCard,smul_eq_mul]
    _≤(jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_tupleList_le_jl L.dom' g A' L.d' hgap))
theorem oodOK2_same (z:Fin (L.ko + 1)→F) (g:Wd F n' m') (A':ℕ):OodOK2 L z z g A'↔OodOK L z g A':=by
  simp only [OodOK2,OodOK,or_self]
def ood2Split (u:Fin ((L.ko + 1) + (L.ko + 1))→F):(Fin (L.ko + 1)→F) × (Fin (L.ko + 1)→F) :=
  (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).symm u
open Classical in
theorem card_ood2BadG_le (g:Wd F n' m') (A':ℕ) (hgap:n' * L.d' < A' * A') :
    (univ.filter fun u:Fin ((L.ko + 1) + (L.ko + 1))→F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2:=by
  have e:(univ.filter fun u:Fin ((L.ko + 1) + (L.ko + 1))→F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A') =
      (univ.filter fun zz:(Fin (L.ko + 1)→F) × (Fin (L.ko + 1)→F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').map
        (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).toEmbedding:=by
    ext u
    simp [ood2Split]
  rw [e,Finset.card_map]
  exact card_ood2Bad_le L g A' hgap
noncomputable def glued2 (W:Tup F 0 →ₗ[F] F) (z z':Fin (L.ko + 1)→F) (lam:F)
    (ps:Fin L.t→Fin n):Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + lam • L.ood z + lam ^ 2 • L.ood z' + ∑ k:Fin L.t,lam ^ ((k:ℕ) + 3) • (evx L.dom (ps k) ∘ₗ L.φ)
def gluedC2 {t:ℕ} (σ y y' lam:F) (c:Fin t→F):F :=
  σ + lam * y + lam ^ 2 * y' + ∑ k:Fin t,lam ^ ((k:ℕ) + 3) * c k
noncomputable def coefQ2 (W:Tup F 0 →ₗ[F] F) (σ y y':F) (z z':Fin (L.ko + 1)→F) (ps:Fin L.t→Fin n)
    (c:Fin L.t→F) (U:Tup F m'):Fin (L.t + 3)→F :=
  Fin.cons (W (L.φ U) - σ) (Fin.cons (L.ood z U - y) (Fin.cons (L.ood z' U - y')
    fun k ↦ evx L.dom (ps k) (L.φ U) - c k))
theorem glued2_sub (W:Tup F 0 →ₗ[F] F) (σ y y' lam:F) (z z':Fin (L.ko + 1)→F)
    (ps:Fin L.t→Fin n) (c:Fin L.t→F) (U:Tup F m') :
    glued2 L W z z' lam ps U - gluedC2 σ y y' lam c =
      ∑ j:Fin (L.t + 3),coefQ2 L W σ y y' z z' ps c U j * lam ^ (j:ℕ):=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [glued2,gluedC2,coefQ2,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.coe_comp,Function.comp_apply,smul_eq_mul,Fin.cons_zero,
    Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,zero_add,pow_one]
  have hs : ∑ x:Fin L.t,((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x:ℕ) + 1 + 1 + 1) =
      ∑ k:Fin L.t,lam ^ ((k:ℕ) + 3) * evx L.dom (ps k) (L.φ U) -
        ∑ k:Fin L.t,lam ^ ((k:ℕ) + 3) * c k:=by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring
theorem coefQ2_last (W:Tup F 0 →ₗ[F] F) (σ y y':F) (z z':Fin (L.ko + 1)→F) (ps:Fin L.t→Fin n)
    (c:Fin L.t→F) (U:Tup F m') (k:Fin L.t) :
    coefQ2 L W σ y y' z z' ps c U k.succ.succ.succ=evx L.dom (ps k) (L.φ U) - c k:=rfl
def QBad2 (f:Wd F n 0) (g:Wd F n' m') (W:Tup F 0 →ₗ[F] F) (σ y y':F) (A A':ℕ)
    (B:Tup F 0→Prop) (hi:List F) (z z':Fin (L.ko + 1)→F) (v:Fin (L.kq + 1)→F)
    (lam:F):Prop :=
  ¬ TViol L.dom' g (glued2 L W z z' lam (L.pos v)) (gluedC2 σ y y' lam (qVals L f hi (L.pos v))) A' L.d'
    (nextB L A f B hi)
open Classical in
theorem card_qryBad2_le (f:Wd F n 0) (g:Wd F n' m') (W:Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi,W (L.hp hi)=0) (σ y y':F) (A A':ℕ) (B:Tup F 0→Prop) (hi:List F)
    (z z':Fin (L.ko + 1)→F) (hv:TViol L.dom f W σ A L.d B) (hood:OodOK2 L z z' g A')
    (hgap:n' * L.d' < A' * A') :
    ((univ.filter fun u:Fin (L.kq + 2)→F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card:ℝ≥0∞) ≤
      (Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d':ℕ):ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) *
          (((A - 1:ℕ):ℝ≥0∞) / n) ^ L.t):=by
  set Ls:=tupleList L.dom' g A' L.d'
  set co:=fun (v:Fin (L.kq + 1)→F) (U:Tup F m') ↦
    coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U
  let PosBad:(Fin (L.kq + 1)→F)→Prop:=fun v ↦
    ∃ U∈Ls,nextB L A f B hi U∧co v U=0
  have hwit : ∀ v lam,QBad2 L f g W σ y y' A A' B hi z z' v lam →
      ∃ U∈Ls,nextB L A f B hi U ∧ ∑ j:Fin (L.t + 3),co v U j * lam ^ (j:ℕ)=0:=by
    intro v lam hb
    simp only [QBad2,TViol,not_forall,not_not,exists_prop] at hb
    obtain ⟨U,hU,hag,hB,he⟩:=hb
    refine ⟨U,(mem_tupleList _ _ _ _ U).mpr ⟨hU,hag⟩,hB,?_⟩
    rw [← glued2_sub,he,sub_self]
  have hlam : ∀ v,((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card:ℝ≥0∞) ≤
      (((L.t + 2) * jl n' A' L.d':ℕ):ℝ≥0∞) + (if PosBad v then (Fintype.card F:ℝ≥0∞) else 0):=by
    intro v
    let R:Tup F m'→Finset F:=fun U ↦
      univ.filter fun lam ↦ ∑ j:Fin (L.t + 3),co v U j * lam ^ (j:ℕ)=0
    have hsub:(univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam) ⊆
        ((Ls.filter fun U ↦ co v U≠0).biUnion R)∪(if PosBad v then univ else ∅):=by
      intro lam hl
      obtain ⟨U,hU,hB,hz⟩:=hwit v lam (Finset.mem_filter.mp hl).2
      by_cases hc:co v U=0
      · have hp:PosBad v:=⟨U,hU,hB,hc⟩
        simp [hp]
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U,Finset.mem_filter.mpr ⟨hU,hc⟩,?_⟩)
        simp only [R,Finset.mem_filter,Finset.mem_univ,true_and]
        exact hz
    have hR : ∀ U∈Ls.filter fun U ↦ co v U≠0,(R U).card≤L.t + 2:=by
      intro U hU
      exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le (co v U)
        (Function.ne_iff.mp (Finset.mem_filter.mp hU).2)
    have h1:((Ls.filter fun U ↦ co v U≠0).biUnion R).card≤(L.t + 2) * jl n' A' L.d' :=
      calc _ ≤ ∑ U∈Ls.filter fun U ↦ co v U≠0,(R U).card:=Finset.card_biUnion_le
        _ ≤ ∑ _U∈Ls.filter fun U ↦ co v U≠0,(L.t + 2):=Finset.sum_le_sum hR
        _=(Ls.filter fun U ↦ co v U≠0).card * (L.t + 2):=by rw [Finset.sum_const,smul_eq_mul]
        _≤jl n' A' L.d' * (L.t + 2):=Nat.mul_le_mul_right _
            ((Finset.card_filter_le _ _).trans (card_tupleList_le_jl L.dom' g A' L.d' hgap))
        _=_:=by ring
    calc ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card:ℝ≥0∞)
        ≤ (((Ls.filter fun U ↦ co v U≠0).biUnion R∪(if PosBad v then univ else ∅)).card:ℝ≥0∞):=by
          exact_mod_cast Finset.card_le_card hsub
      _≤(((Ls.filter fun U ↦ co v U≠0).biUnion R).card:ℝ≥0∞) +
            ((if PosBad v then univ else ∅ : Finset F).card:ℝ≥0∞):=by
          exact_mod_cast Finset.card_union_le _ _
      _≤_:=add_le_add (by exact_mod_cast h1) (by split_ifs <;> simp)
  have hpos:((univ.filter PosBad).card:ℝ≥0∞) ≤
      (Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * (((A - 1:ℕ):ℝ≥0∞) / n) ^ L.t:=by
    by_cases h0 : ∃ U₀∈Ls,nextB L A f B hi U₀∧W (L.φ U₀)=σ∧L.ood z U₀=y∧L.ood z' U₀=y'
    · obtain ⟨U₀,hU₀,hB₀,hW₀,hy₀,hy₀'⟩:=h0
      set S:=agree L.dom (L.cand hi U₀) f
      have hU₀':=(mem_tupleList _ _ _ _ U₀).mp hU₀
      have hS:S.card≤A - 1:=by
        by_contra hlt
        have hA:A≤S.card:=by omega
        refine hv _ (L.cand_deg U₀ hi hU₀'.1) hA (hB₀ hA) ?_
        simp only [map_add,hWH,add_zero,hW₀]
      have hsub:univ.filter PosBad ⊆ univ.filter fun v ↦ ∀ k,L.pos v k∈S:=by
        intro v hv'
        obtain ⟨U,hU,_,hc⟩:=(Finset.mem_filter.mp hv').2
        have hkey:L.key U=L.key U₀:=by
          by_contra hk
          have e1:=congrFun hc (Fin.succ 0)
          have e2:=congrFun hc (Fin.succ (Fin.succ 0))
          simp only [co,coefQ2,Fin.cons_succ,Fin.cons_zero,Pi.zero_apply,sub_eq_zero] at e1 e2
          rcases hood U hU U₀ hU₀ hk with h | h
          · exact h (e1.trans hy₀.symm)
          · exact h (e2.trans hy₀'.symm)
        have hφ:=L.φ_key U U₀ hkey
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        intro k
        have:=congrFun hc k.succ.succ.succ
        simp only [co,coefQ2,Fin.cons_succ,Pi.zero_apply,sub_eq_zero,qVals,evx,
          LinearMap.coe_mk,AddHom.coe_mk] at this
        rw [mem_agree0]
        simp only [TailIface.cand,Pi.add_apply,Polynomial.eval_add,← hφ,this]
        ring
      calc ((univ.filter PosBad).card:ℝ≥0∞)
          ≤ ((univ.filter fun v ↦ ∀ k,L.pos v k∈S).card:ℝ≥0∞):=by
            exact_mod_cast Finset.card_le_card hsub
        _≤(Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * ((S.card:ℝ≥0∞) / n) ^ L.t:=L.card_pos S
        _≤_:=by gcongr
    · have:univ.filter PosBad = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun v _ ⟨U,hU,hB,hc⟩ ↦ h0 ⟨U,hU,hB,?_,?_,?_⟩
        · simpa [co,coefQ2,sub_eq_zero] using congrFun hc 0
        · simpa [co,coefQ2,sub_eq_zero] using congrFun hc (Fin.succ 0)
        · simpa only [co,coefQ2,Fin.cons_succ,Fin.cons_zero,Pi.zero_apply,sub_eq_zero] using
            congrFun hc (Fin.succ (Fin.succ 0))
      rw [this]
      simp
  have hsplit:(univ.filter fun u:Fin (L.kq + 2)→F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card =
      ∑ v:Fin (L.kq + 1)→F,(univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card:=by
    rw [Finset.card_filter,← (Fin.snocEquiv fun _ ↦ F).sum_comp,Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv,Fin.init_snoc,Fin.snoc_last]
  rw [hsplit,Nat.cast_sum]
  calc ∑ v:Fin (L.kq + 1)→F,
        ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card:ℝ≥0∞)
      ≤ ∑ v:Fin (L.kq + 1)→F,((((L.t + 2) * jl n' A' L.d':ℕ):ℝ≥0∞) +
          (if PosBad v then (Fintype.card F:ℝ≥0∞) else 0)):=Finset.sum_le_sum fun v _ ↦ hlam v
    _=(Fintype.card F:ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d':ℕ):ℝ≥0∞) +
          Fintype.card F * ((univ.filter PosBad).card:ℝ≥0∞):=by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
          Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite,Finset.sum_const_zero,add_zero,
          Finset.sum_const,nsmul_eq_mul,mul_comm (Fintype.card F:ℝ≥0∞)]
        push_cast
        ring
    _≤_:=by gcongr
end Lvm6.Whir
end

-- Lvm6WhirNumT.lean
section
/-!
# The slack ladder's escapes (numeric bridges)
* `thrP T = T/2^64`, the probability that a uniform 64-bit lane is `< T`; `thrP_two_pow`: `2^-g` at `T = 2^(64−g)`.
* Rounds: `parOfB b` (`parOf` with numerator `b·2^128`), `eRoundT` (`eRound` with `thrP T` for `2^-g`,
  `eRoundT_two_pow`), `levelCheckB` (every round's witness at budget `b`), **`levelRounds_okOfB`** (the ladder's round
  hypotheses at `εI` from `levelCheckB` and `admitsT b T`).
* Pair OOD: `eOod2T`; **`ood2_escape_le`** (the bad groups' share times `thrP T` is at most `eOod2T`, from
  `card_ood2BadG_le`); **`eOod2T_tailE2_le`** (`≤ εI` from `oodPairOK` at `μ = δ = ko + 1`).
* Query after two OOD claims: `eQry2T`; **`qry2_escape_le`** (from `card_qryBad2_le`); **`eQry2T_tailE2_le`** (from
  the `queryMsgOKG 1 1 1 1` row with `s = 2`). Final level: `eFinT`, `eFinT_finE2_le`.
* Deployed (`Params17BS`): `slackRounds_ok`, **`slackOod2_le`**, **`slackQry2_le`**, `slackFin_le`: every slack
  ladder row, read from the ledger's data, bounds its group's escape by `εI = 7·2^-131`.
* Controls: `levelCheckB_pred_fails` (each level's rounds fail at need `b − 1`), `eRoundT_zero` /
  `eOod2T_two_pow_64` / `eQry2T_zero` (the threshold factor is read: `0` at `T = 0`, the bare pair bound at
  `T = 2^64`), `eQry2T_two_pow` (`eQry2T` is `eQry` plus one `2^-g·L'/|F|`: the second claim's term is read). The
  one-sample OOD row's failure at the slack lists is `Params17BS.oodSingle_grind0_fails`.
* The deployed bridges consume `slackChecks` (a kernel check of its own, through `Lvm6.Params.foldRoundOK`),
  `slackLists` and `slackQueries` (both derived from `Params17BS.whir_okS`).
-/
set_option autoImplicit false
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner Finset
open scoped ENNReal NNReal
noncomputable def thrP (T:ℕ):ℝ≥0∞ := (T:ℝ≥0∞) / 2 ^ 64
theorem thrP_eq (T:ℕ):thrP T=(T:ℝ≥0∞) * 2⁻¹ ^ 64:=by
  rw [thrP,div_eq_mul_inv,ENNReal.inv_pow]
theorem thrP_two_pow {g:ℕ} (hg:g≤64):thrP (2 ^ (64 - g))=2⁻¹ ^ g:=by
  rw [thrP_eq,Nat.cast_pow,Nat.cast_ofNat,
    show (2:ℝ≥0∞)⁻¹ ^ 64=2⁻¹ ^ g * 2⁻¹ ^ (64 - g) by rw [← pow_add,Nat.add_sub_cancel' hg],
    mul_comm ((2:ℝ≥0∞)⁻¹ ^ g),← mul_assoc,two_pow_mul_inv_pow,one_mul]
def parOfB (b:ℕ) (pl:PLv) (i s:ℕ):RoundPar :=
  ⟨roundA (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 s,(wOf pl i s).1,(wOf pl i s).2.1,(wOf pl i s).2.2,
    b * 2 ^ 128⟩
theorem parOfB_ten (pl:PLv) (i s:ℕ) :
    parOfB (Lvm6.Params.foldBudget (Lvm6.Params17.foldGrindAt i)) pl i s=parOf pl i s:=rfl
noncomputable def eRoundT (F:Type) [Fintype F] (T:ℕ) (p:RoundPar):ℝ≥0∞ :=
  thrP T * (p.N:ℝ≥0∞) / (Fintype.card F:ℝ≥0∞) ^ 2
theorem eRoundT_two_pow (F:Type) [Fintype F] {g:ℕ} (hg:g≤64) (p:RoundPar) :
    eRoundT F (2 ^ (64 - g)) p=eRound F g p:=by
  rw [eRoundT,eRound,thrP_two_pow hg]
theorem eRoundT_zero (F:Type) [Fintype F] (p:RoundPar):eRoundT F 0 p=0:=by
  simp [eRoundT,thrP]
/-- **A round at budget `b` admitted at `T`** (`admitsT b T`) has escape at most `εIB = 2023·2^-139 (`εIBU`)`. -/
theorem eRoundT_parOfB_le {F:Type} [Fintype F] (hF:Fintype.card F=2 ^ 128) {b T:ℕ}
    (h:Params17BS.admitsT b T=true) (pl:PLv) (i s:ℕ) :
    eRoundT F T (parOfB b pl i s)≤Params17BS.εIB_enn:=by
  have hn:=Params17BS.groupT_le_εI h
  have hc:((((b * T:ℕ):ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 192:ℝ≥0):ℝ≥0∞) ≤
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞):=ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc
  simp only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc
  refine le_of_eq_of_le ?_ hc
  simp only [eRoundT,parOfB,thrP_eq,hF,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_eq_mul_inv,← pow_mul,ENNReal.inv_pow]
  calc (T:ℝ≥0∞) * 2⁻¹ ^ 64 * ((b:ℝ≥0∞) * 2 ^ 128) * 2⁻¹ ^ (128 * 2)
      = (b:ℝ≥0∞) * T * ((2:ℝ≥0∞) ^ 128 * 2⁻¹ ^ 128) * 2⁻¹ ^ 192:=by ring
    _=(b:ℝ≥0∞) * T * 2⁻¹ ^ 192:=by rw [two_pow_mul_inv_pow,mul_one]
def levelCheckB (pl:PLv) (i b:ℕ):Bool :=
  decide (1≤(lvOf pl i).2.2.1) && decide ((lvOf pl i).2.2.1≤(lvOf pl i).2.2.2.1) &&
    (List.range (lvOf pl i).2.2.1).all fun j ↦
      Lvm6.Params.foldRoundOK (lvOf pl i).1 (lvOf pl i).2.1 (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 (j + 1)
        (wOf pl i (j + 1)).1 (wOf pl i (j + 1)).2.1 (wOf pl i (j + 1)).2.2 b
theorem levelRounds_okOfB {F:Type} [Fintype F] (hF:Fintype.card F=2 ^ 128) {pl:PLv} {i b T:ℕ}
    (hpl:levelCheckB pl i b=true) (hadm:Params17BS.admitsT b T=true) :
    (∀ s,1≤s→s < 1 + (lvOf pl i).2.2.1→RoundOK (Fintype.card F)
      (roundN (lvOf pl i).1 (lvOf pl i).2.1) (roundD (lvOf pl i).1 (lvOf pl i).2.2.1) (parOfB b pl i s)) ∧
    (∀ s,1≤s→s < 1 + (lvOf pl i).2.2.1→eRoundT F T (parOfB b pl i s) < 1) ∧
    (∀ s,1≤s→s < 1 + (lvOf pl i).2.2.1→eRoundT F T (parOfB b pl i s)≤Params17BS.εIB_enn) ∧
    (∀ s,1≤s→s + 1 < 1 + (lvOf pl i).2.2.1→(parOfB b pl i s).A≤(parOfB b pl i (s + 1)).A - 1) ∧
    (0 < (lvOf pl i).2.2.1→(lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1≤(parOfB b pl i 1).A - 1) ∧
    aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1) 1 (lvOf pl i).2.2.1 =
      (lvOf pl i).2.2.2.1:=by
  unfold levelCheckB at hpl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hpl
  obtain ⟨⟨hk1,hkA⟩,hall⟩:=hpl
  refine ⟨fun s h1 h2 ↦ hF ▸ ?_,fun s _ _ ↦ (eRoundT_parOfB_le hF hadm pl i s).trans_lt Params17BS.εIB_lt_one,
    fun s _ _ ↦ eRoundT_parOfB_le hF hadm pl i s,fun s _ h2 ↦ ?_,fun _ ↦ ?_,?_⟩
  · have h':=List.all_eq_true.mp hall (s - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h1] at h'
    exact roundOK_of_foldRoundOK h'
  · simp only [parOfB,roundA]
    omega
  · simp only [parOfB,roundA]
    omega
  · rw [aOut_pos _ _ _ _ (by omega)]
    simp only [parOfB,roundA]
    omega
section Tail
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
variable {n n' m':ℕ} (L:TailIface F n n' m')
noncomputable def eOod2T (T Lst:ℕ):ℝ≥0∞ :=
  thrP T * ((Lst.choose 2 * L.δ ^ 2:ℕ):ℝ≥0∞) / (Fintype.card F:ℝ≥0∞) ^ 2
theorem card_pos_ne (F:Type) [Field F] [Fintype F]:(Fintype.card F:ℝ≥0∞)≠0:=by
  exact_mod_cast Fintype.card_ne_zero
open Classical in
theorem ood2_escape_le (T:ℕ) (g:Wd F n' m') (A':ℕ) (hgap:n' * L.d' < A' * A') :
    thrP T * (((univ.filter fun u:Fin ((L.ko + 1) + (L.ko + 1))→F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A').card:ℝ≥0∞) /
        (Fintype.card F:ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)))≤eOod2T L T (jl n' A' L.d'):=by
  rw [eOod2T,mul_div_assoc]
  refine mul_le_mul' le_rfl ?_
  have hq:=card_pos_ne F
  have hc:=card_ood2BadG_le L g A' hgap
  set C:=(jl n' A' L.d').choose 2
  have e:((C * (L.δ * Fintype.card F ^ L.ko) ^ 2:ℕ):ℝ≥0∞) =
      (Fintype.card F:ℝ≥0∞) ^ (L.ko + L.ko) * ((C * L.δ ^ 2:ℕ):ℝ≥0∞):=by
    push_cast; ring
  have e2:(Fintype.card F:ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)) =
      (Fintype.card F:ℝ≥0∞) ^ (L.ko + L.ko) * (Fintype.card F:ℝ≥0∞) ^ 2:=by
    rw [← pow_add]; congr 1; omega
  calc _≤((C * (L.δ * Fintype.card F ^ L.ko) ^ 2:ℕ):ℝ≥0∞) /
        (Fintype.card F:ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)):=by gcongr
    _=_:=by
      rw [e,e2]
      exact ENNReal.mul_div_mul_left _ _ (pow_ne_zero _ hq) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
noncomputable def eQry2T (T Lst A:ℕ):ℝ≥0∞ :=
  thrP T * ((((L.t + 2) * Lst:ℕ):ℝ≥0∞) / (Fintype.card F:ℝ≥0∞) + (((A - 1:ℕ):ℝ≥0∞) / n) ^ L.t)
theorem eQry2T_two_pow {g:ℕ} (hg:g≤64) (Lst A:ℕ) :
    eQry2T L (2 ^ (64 - g)) Lst A =
      eQry L g Lst A + (2:ℝ≥0∞)⁻¹ ^ g * ((Lst:ℝ≥0∞) / (Fintype.card F:ℝ≥0∞)):=by
  rw [eQry2T,eQry,thrP_two_pow hg]
  push_cast
  simp only [div_eq_mul_inv]
  ring
theorem eQry2T_zero (Lst A:ℕ):eQry2T L 0 Lst A=0:=by
  rw [eQry2T,thrP,Nat.cast_zero,ENNReal.zero_div,zero_mul]
open Classical in
theorem qry2_escape_le (T:ℕ) (f:Wd F n 0) (g:Wd F n' m') (W:Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi,W (L.hp hi)=0) (σ y y':F) (A A':ℕ) (B:Tup F 0→Prop) (hi:List F)
    (z z':Fin (L.ko + 1)→F) (hv:TViol L.dom f W σ A L.d B) (hood:OodOK2 L z z' g A')
    (hgap:n' * L.d' < A' * A') :
    thrP T * (((univ.filter fun u:Fin (L.kq + 2)→F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card:ℝ≥0∞) /
        (Fintype.card F:ℝ≥0∞) ^ (L.kq + 2))≤eQry2T L T (jl n' A' L.d') A:=by
  rw [eQry2T]
  refine mul_le_mul' le_rfl ?_
  have hq:=card_pos_ne F
  have hq':(Fintype.card F:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc:=card_qryBad2_le L f g W hWH σ y y' A A' B hi z z' hv hood hgap
  set q:=(Fintype.card F:ℝ≥0∞)
  set X:=(((L.t + 2) * jl n' A' L.d':ℕ):ℝ≥0∞)
  set Y:=(((A - 1:ℕ):ℝ≥0∞) / n) ^ L.t
  have hP:q ^ (L.kq + 2)=q ^ (L.kq + 1) * q:=pow_succ _ _
  have hP0:q ^ (L.kq + 1)≠0:=pow_ne_zero _ hq
  have hPt:q ^ (L.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top hq'
  calc _≤(q ^ (L.kq + 1) * X + q * (q ^ (L.kq + 1) * Y)) / q ^ (L.kq + 2):=by gcongr
    _=q ^ (L.kq + 1) * X / (q ^ (L.kq + 1) * q) + (q ^ (L.kq + 1) * q) * Y / (q ^ (L.kq + 1) * q):=by
      rw [ENNReal.add_div,hP]; ring_nf
    _=X / q + Y:=by
      rw [ENNReal.mul_div_mul_left _ _ hP0 hPt,mul_comm (q ^ (L.kq + 1) * q) Y,
        ENNReal.mul_div_cancel_right (mul_ne_zero hP0 hq) (ENNReal.mul_ne_top hPt hq')]
end Tail
/-- `2048·T·(B^w·2^128 + a·n^w) ≤ εIBU·2^64·n^w` bounds `T/2^64 · (a/2^128 + (B/n)^w)` by `εIB = 2023·2^-139 (`εIBU`)`
(`qry_le` at a threshold, any coefficient `a`). -/
theorem qryT_le {n w a B T:ℕ} (hn:0 < n) (h:2048 * T * (B ^ w * 2 ^ 128 + a * n ^ w)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * n ^ w) :
    thrP T * ((a:ℝ≥0∞) / ((2 ^ 128:ℕ):ℝ≥0∞) + ((B:ℝ≥0∞) / n) ^ w)≤Params17BS.εIB_enn:=by
  have hcast:(2048:ℝ) * T * ((B:ℝ) ^ w * 2 ^ 128 + a * (n:ℝ) ^ w)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (n:ℝ) ^ w:=by
    exact_mod_cast h
  have hnR:(0:ℝ) < n:=by exact_mod_cast hn
  have hnR0:(n:ℝ)≠0:=hnR.ne'
  have key:(T:ℝ) / 2 ^ 64 * ((a:ℝ) / 2 ^ 128 + ((B:ℝ) / n) ^ w)≤(Lvm6.Params17BS.εIBU:ℝ) * (2:ℝ)⁻¹ ^ 139:=by
    have e:(T:ℝ) / 2 ^ 64 * ((a:ℝ) / 2 ^ 128 + ((B:ℝ) / n) ^ w) =
        (2048 * T * ((B:ℝ) ^ w * 2 ^ 128 + a * (n:ℝ) ^ w)) * ((2:ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n:ℝ) ^ w)):=by
      rw [div_pow]
      field_simp
      ring
    have e':Lvm6.Params17BS.εIBU * 2 ^ 64 * (n:ℝ) ^ w * ((2:ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n:ℝ) ^ w))=(Lvm6.Params17BS.εIBU:ℝ) * (2:ℝ)⁻¹ ^ 139:=by
      field_simp
    rw [e,← e']
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  have hn0:(n:ℝ≥0∞)≠0:=by exact_mod_cast hn.ne'
  have hfin:thrP T * ((a:ℝ≥0∞) / ((2 ^ 128:ℕ):ℝ≥0∞) + ((B:ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (ENNReal.add_ne_top.mpr ⟨?_,?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [thrP,Params17BS.εIB_enn,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    ENNReal.toReal_div,ENNReal.toReal_natCast]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact key
theorem eOod2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c:ℕ} {hκ:0 + ℓ' + κ'=ko + 1}
    {hko:ko + 1 < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64} {hh':h'≤64} {hc:0 < c}
    {hch:c * h≤128} {ht:t≤(kq + 1) * c} (T Lst:ℕ)
    (hadm:Params17BS.oodPairOK Lst (ko + 1) T=true) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn:=by
  have hn:=Params17BS.oodPair_le_εI hadm
  have hc':((((Lst.choose 2 * (ko + 1) ^ 2 * T:ℕ):ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 320:ℝ≥0):ℝ≥0∞) ≤
      ((Params17BS.εIB:ℝ≥0):ℝ≥0∞):=ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc'
  simp only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2:ℕ):ℝ≥0∞) / (Fintype.card E2:ℝ≥0∞) ^ 2=_
  simp only [card_E2,thrP_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  rw [div_eq_mul_inv,← pow_mul,ENNReal.inv_pow]
  ring
theorem eQry2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c:ℕ} {hκ:0 + ℓ' + κ'=ko + 1}
    {hko:ko + 1 < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64} {hh':h'≤64} {hc:0 < c}
    {hch:c * h≤128} {ht:t≤(kq + 1) * c} (T Lst A:ℕ)
    (hq:2048 * T * ((A - 1) ^ t * 2 ^ 128 + (t + 2) * Lst * (2 ^ h) ^ t)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst A ≤
      Params17BS.εIB_enn:=by
  have:=qryT_le (n:=2 ^ h) (a:=(t + 2) * Lst) (by positivity) hq
  unfold eQry2T
  rw [card_E2]
  exact this
noncomputable def eFinT {F:Type} [Field F] [Fintype F] [DecidableEq F] {n:ℕ} (Fv:FinIface F n)
    (T A:ℕ):ℝ≥0∞ :=
  thrP T * (((A - 1:ℕ):ℝ≥0∞) / n) ^ Fv.t
theorem eFinT_two_pow {F:Type} [Field F] [Fintype F] [DecidableEq F] {n:ℕ} (Fv:FinIface F n) {g:ℕ}
    (hg:g≤64) (A:ℕ):eFinT Fv (2 ^ (64 - g)) A=eFin Fv g A:=by
  rw [eFinT,eFin,thrP_two_pow hg]
theorem eFinT_finE2_le {κ ℓ h kq t c:ℕ} {hκ:κ < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64} {hh:h≤64}
    {hc:0 < c} {hch:c * h≤128} {ht:t≤(kq + 1) * c} (T A:ℕ)
    (hq:2048 * T * ((A - 1) ^ t * 2 ^ 128)≤Lvm6.Params17BS.εIBU * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T A≤Params17BS.εIB_enn:=by
  have:=qryT_le (n:=2 ^ h) (a:=0) (by positivity) (by simpa only [zero_mul,add_zero] using hq)
  simp only [Nat.cast_zero,ENNReal.zero_div,zero_add] at this
  exact this
section Deployed
open Params17BS
/-- **Every level of the slack ladder passes at its fold need** (`levelCheckB` at `foldNeed`), and every fold row
is admitted at its threshold. A check of its own, not derived from `whir_okS`: `levelCheckB` reads the rounds through
`Lvm6.Params.foldRoundOK` (with `lvOf`/`wOf`, as `levelRounds_okOfB` consumes them), `whirOKS` through `Params17B`'s
mirror in `levelRoundsOKB`. The soundness bridges below consume this, `slackLists` and `slackQueries`; the latter two
are derived from `whir_okS`. -/
theorem slackChecks:(List.range 3).all (fun i ↦ levelCheckB levels i (foldNeed.getD i 0) &&
    admitsT (foldNeed.getD i 0) (foldT.getD i 0))=true:=by
  decide +kernel
theorem levelCheckB_pred_fails:(List.range 3).all (fun i ↦
    !levelCheckB levels i (foldNeed.getD i 0 - 1))=true:=by
  decide +kernel
theorem slackRounds_ok {F:Type} [Fintype F] (hF:Fintype.card F=2 ^ 128) {i:ℕ} (hi:i < 3) :
    (∀ s,1≤s→s < 1 + (lvOf levels i).2.2.1→RoundOK (Fintype.card F)
      (roundN (lvOf levels i).1 (lvOf levels i).2.1) (roundD (lvOf levels i).1 (lvOf levels i).2.2.1)
      (parOfB (foldNeed.getD i 0) levels i s)) ∧
    (∀ s,1≤s→s < 1 + (lvOf levels i).2.2.1 →
      eRoundT F (foldT.getD i 0) (parOfB (foldNeed.getD i 0) levels i s) < 1) ∧
    (∀ s,1≤s→s < 1 + (lvOf levels i).2.2.1 →
      eRoundT F (foldT.getD i 0) (parOfB (foldNeed.getD i 0) levels i s)≤Params17BS.εIB_enn) ∧
    (∀ s,1≤s→s + 1 < 1 + (lvOf levels i).2.2.1 →
      (parOfB (foldNeed.getD i 0) levels i s).A≤(parOfB (foldNeed.getD i 0) levels i (s + 1)).A - 1) ∧
    (0 < (lvOf levels i).2.2.1 →
      (lvOf levels i).2.2.2.1 - (lvOf levels i).2.2.1≤(parOfB (foldNeed.getD i 0) levels i 1).A - 1) ∧
    aOut (fun s ↦ (parOfB (foldNeed.getD i 0) levels i s).A) ((lvOf levels i).2.2.2.1 - (lvOf levels i).2.2.1) 1
      (lvOf levels i).2.2.1=(lvOf levels i).2.2.2.1:=by
  have h:=List.all_eq_true.mp slackChecks i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h
  exact levelRounds_okOfB hF h.1 h.2
theorem levelOKS_of_whir {i:ℕ} (hi:i < 3):levelOKS stackedClaims oodSamples i=true:=by
  have h:=whir_okS
  simp only [whirOKS,whirOKSAt,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
theorem slackLists:(List.range 3).all (fun i ↦
    decide (roundN (lvAt i).1 (lvAt i).2.1 * roundD (lvAt i).1 (lvAt i).2.2.1 <
      ((lvAt i).2.2.2.1 - (lvAt i).2.2.1) * ((lvAt i).2.2.2.1 - (lvAt i).2.2.1)) &&
    oodPairOK (Params17B.listOf (lvAt i)) ((lvAt i).1 + (lvAt i).2.2.1) (oodT.getD i 0))=true:=by
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  have h:=levelOKS_of_whir (List.mem_range.mp hi)
  simp only [levelOKS,listOKS,Bool.and_eq_true] at h
  simp only [Bool.and_eq_true,Params17B.listOf]
  exact ⟨h.1.2.1.1,h.1.2.1.2⟩
open Classical in
theorem slackOod2_le {j:ℕ} (hj:j < 3) {ko ℓ h kq t c:ℕ}
    {hκ:0 + (lvAt j).2.2.1 + (lvAt j).1=ko + 1} {hko:ko + 1 < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64}
    {hh:h≤64} {hh':(lvAt j).1 + (lvAt j).2.1≤64} {hc:0 < c} {hch:c * h≤128}
    {ht:t≤(kq + 1) * c}
    (g:Wd E2 (2 ^ ((lvAt j).1 + (lvAt j).2.1)) (0 + (lvAt j).2.2.1)) :
    let L:=tailE2 ko ℓ h (lvAt j).1 (lvAt j).2.2.1 ((lvAt j).1 + (lvAt j).2.1) kq t c hκ hko hℓ hℓ' hh hh'
      hc hch ht
    thrP (oodT.getD j 0) * (((univ.filter fun u:Fin ((L.ko + 1) + (L.ko + 1))→E2 ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g ((lvAt j).2.2.2.1 - (lvAt j).2.2.1)).card:ℝ≥0∞) /
        (Fintype.card E2:ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)))≤Params17BS.εIB_enn:=by
  intro L
  have h:=List.all_eq_true.mp slackLists j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hgap,hood⟩:=h
  have hμ:(lvAt j).1 + (lvAt j).2.2.1=ko + 1:=by omega
  rw [hμ] at hood
  refine (ood2_escape_le L _ g _ hgap).trans ?_
  exact eOod2T_tailE2_le _ _ hood
theorem slackQueries:(List.range 3).all (fun i ↦
    queryMsgOKG 1 1 1 1 (lvAt i).1 (lvAt i).2.1 (lvAt i).2.2.2.1 (queries.getD i 0) oodSamples (nextList i)
      (queryT.getD i 0))=true:=by
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  have h:=levelOKS_of_whir (List.mem_range.mp hi)
  simp only [levelOKS,queryOKTG,Bool.and_eq_true] at h
  exact h.2.1.1
open Classical in
theorem slackQry2_le {i:ℕ} (hi:i < 2) {ko ℓ kq c:ℕ}
    {hκ:0 + (lvAt (i + 1)).2.2.1 + (lvAt (i + 1)).1=ko + 1} {hko:ko + 1 < 64} {hℓ:1≤ℓ}
    {hℓ':ℓ≤64} {hh:(lvAt i).1 + (lvAt i).2.1≤64} {hh':(lvAt (i + 1)).1 + (lvAt (i + 1)).2.1≤64}
    {hc:0 < c} {hch:c * ((lvAt i).1 + (lvAt i).2.1)≤128} {ht:queries.getD i 0≤(kq + 1) * c}
    (f:Wd E2 (2 ^ ((lvAt i).1 + (lvAt i).2.1)) 0)
    (g:Wd E2 (2 ^ ((lvAt (i + 1)).1 + (lvAt (i + 1)).2.1)) (0 + (lvAt (i + 1)).2.2.1))
    (W:Tup E2 0 →ₗ[E2] E2) (σ y y':E2) (B:Tup E2 0→Prop) (hi':List E2)
    (z z':Fin (ko + 1)→E2) :
    let L:=tailE2 ko ℓ ((lvAt i).1 + (lvAt i).2.1) (lvAt (i + 1)).1 (lvAt (i + 1)).2.2.1
      ((lvAt (i + 1)).1 + (lvAt (i + 1)).2.1) kq (queries.getD i 0) c hκ hko hℓ hℓ' hh hh' hc hch ht
    (∀ hi,W (L.hp hi)=0)→TViol L.dom f W σ (lvAt i).2.2.2.1 L.d B →
    OodOK2 L z z' g ((lvAt (i + 1)).2.2.2.1 - (lvAt (i + 1)).2.2.1) →
    thrP (queryT.getD i 0) * (((univ.filter fun u:Fin (L.kq + 2)→E2 ↦
        QBad2 L f g W σ y y' (lvAt i).2.2.2.1 ((lvAt (i + 1)).2.2.2.1 - (lvAt (i + 1)).2.2.1) B hi' z z'
          (Fin.init u) (u (Fin.last _))).card:ℝ≥0∞) /
        (Fintype.card E2:ℝ≥0∞) ^ (L.kq + 2))≤Params17BS.εIB_enn:=by
  intro L hWH hv hood
  have hl:=List.all_eq_true.mp slackLists (i + 1) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hl
  have hq:=List.all_eq_true.mp slackQueries i (List.mem_range.mpr (by omega))
  have hnext:nextList i=Params17B.listOf (lvAt (i + 1)):=by simp [nextList,show i + 1 < 3 by omega]
  rw [hnext] at hq
  simp only [queryMsgOKG,Params17B.roundN,Params17B.qE,oodSamples,one_mul,mul_one,decide_eq_true_eq] at hq
  exact (qry2_escape_le L _ f g W hWH σ y y' _ _ B hi' z z' hv hood hl.1).trans
    (eQry2T_tailE2_le _ _ _ hq)
theorem slackFin_le {κ ℓ kq c:ℕ} {hκ:κ < 64} {hℓ:1≤ℓ} {hℓ':ℓ≤64}
    {hh:(lvAt 2).1 + (lvAt 2).2.1≤64} {hc:0 < c} {hch:c * ((lvAt 2).1 + (lvAt 2).2.1)≤128}
    {ht:queries.getD 2 0≤(kq + 1) * c} :
    eFinT (finE2 κ ℓ ((lvAt 2).1 + (lvAt 2).2.1) kq (queries.getD 2 0) c hκ hℓ hℓ' hh hc hch ht)
      (queryT.getD 2 0) (lvAt 2).2.2.2.1≤Params17BS.εIB_enn:=by
  have hq:=List.all_eq_true.mp slackQueries 2 (List.mem_range.mpr (by omega))
  simp only [queryMsgOKG,nextList,show ¬ (2 + 1 < 3) by omega,ite_false,mul_zero,zero_mul,add_zero,
    Params17B.qE,Params17B.roundN,one_mul,mul_one,decide_eq_true_eq] at hq
  exact eFinT_finE2_le _ _ hq
end Deployed
theorem eOod2T_two_pow_64 {F:Type} [Field F] [Fintype F] [DecidableEq F] {n n' m':ℕ}
    (L:TailIface F n n' m') (Lst:ℕ) :
    eOod2T L (2 ^ 64) Lst=((Lst.choose 2 * L.δ ^ 2:ℕ):ℝ≥0∞) / (Fintype.card F:ℝ≥0∞) ^ 2:=by
  rw [eOod2T,show (2 ^ 64:ℕ)=2 ^ (64 - 0) from rfl,thrP_two_pow (by norm_num),pow_zero,one_mul]
noncomputable section
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner VerifierProgram Finset Lvm.E2V Lvm6 Lvm6.Params17BS
open scoped ENNReal
noncomputable def eQry2Tθ {F:Type} [Field F] [Fintype F] [DecidableEq F] {n n' m':ℕ}
    (L:TailIface F n n' m') (T Lst A x y:ℕ):ℝ≥0∞ :=
  thrP T * (((L.t + 2) * Lst:ℕ) / (Fintype.card F:ℝ≥0∞) * (((n + y:ℕ):ℝ≥0∞) / n) ^ L.t +
    (((A - 1 + x:ℕ):ℝ≥0∞) / n) ^ L.t)
noncomputable def eFinTθ {F:Type} [Field F] [Fintype F] [DecidableEq F] {n:ℕ} (Fv:FinIface F n)
    (T A x:ℕ):ℝ≥0∞ :=
  thrP T * (((A - 1 + x:ℕ):ℝ≥0∞) / n) ^ Fv.t
def treeH (i:ℕ):ℕ:=(lvAt i).1 + (lvAt i).2.1
def treeA (i:ℕ):ℕ:=mchgAT.getD i 0
def treeW (i:ℕ):ℕ:=mchgWT.getD i 0
noncomputable def mchgEps1 (i:ℕ):ℝ≥0∞ :=
  thrP (mchgQT.getD i 0) * (((treeA i - 1:ℕ):ℝ≥0∞) / (2 ^ treeH i:ℕ)) ^ treeW i
noncomputable def mchgEps2 (i:ℕ):ℝ≥0∞ :=
  thrP (mchgQT.getD i 0) * (((treeW i + 2) * nextList i:ℕ):ℝ≥0∞) / 2 ^ 128
theorem eQry2Tθ_zero {F:Type} [Field F] [Fintype F] [DecidableEq F] {n n' m':ℕ} (hn:n≠0)
    (L:TailIface F n n' m') (T Lst A:ℕ):eQry2Tθ L T Lst A 0 0=eQry2T L T Lst A:=by
  unfold eQry2Tθ eQry2T
  simp only [Nat.add_zero,ENNReal.div_self (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n),one_pow,mul_one]
theorem eFinTθ_zero {F:Type} [Field F] [Fintype F] [DecidableEq F] {n:ℕ} (Fv:FinIface F n) (T A:ℕ) :
    eFinTθ Fv T A 0=eFinT Fv T A:=by
  unfold eFinTθ eFinT
  simp only [Nat.add_zero]
end
end Lvm6.Whir
end
