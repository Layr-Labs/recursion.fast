import Lvm6AffParams
import Lvm6AffExcluded
import Lvm6AffReduction
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Lvm6AffFold

-- Lvm6AffDeployed.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerDeployed.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerDeployed
  A Boolean check of one fold round's interpolation parameters, as the Rust's `combiner_within`
  checks them, and its soundness: the parameters are admissible and the round's escape count
  `q · nAff + 2 L q²` is at most `budget · q²`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset
section
abbrev qE:ℕ:=2 ^ 128
def roundN (κ R:ℕ):ℕ:=2 ^ (κ + R)
def roundD (κ k:ℕ):ℕ:=2 ^ κ - 1 + k
def roundA (k Aend j:ℕ):ℕ:=Aend - (k - j)
def sixSum (c d e N:ℕ):ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)
theorem six_mul_sum_eq (c d e N:ℕ) (hc:d * N≤c) (he:N≤e) :
    6 * ((∑ j∈range (N + 1),(c - d * j) * (e - j):ℕ):ℤ)=sixSum c d e N:=by
  induction N with
  | zero => simp [sixSum]; ring
  | succ N ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (le_trans (Nat.mul_le_mul_left _
      (Nat.le_succ N)) hc) (by omega),Nat.cast_mul,Nat.cast_sub hc,Nat.cast_sub he]
    simp only [sixSum]
    push_cast
    ring
def admissibleFast (n d A m D B:ℕ):Bool :=
  let M:=bigM d A m D
  decide (1≤d) && decide (A≤n) && decide (1≤m) && decide (1≤M) &&
    decide ((n:ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)
theorem admissible_of_fast {n d A m D B:ℕ} (h:admissibleFast n d A m D B=true) :
    Admissible n d A m D B:=by
  simp only [admissibleFast,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hAn⟩,hm⟩,hM⟩,hineq⟩,hB1⟩,hBA⟩,hB2⟩:=h
  refine ⟨hd,hAn,hm,hM,?_,hB1,hBA,hB2⟩
  set M:=bigM d A m D
  have hMD:M≤D:=min_le_left _ _
  have hdM:d * M≤m * A - D:=by
    have:M≤(m * A - D - 1) / d:=min_le_right _ _
    have h2:=Nat.mul_le_mul_left d this
    have h3:=Nat.mul_div_le (m * A - D - 1) d
    omega
  have hU:6 * ((unknowns d A m D:ℕ):ℤ)=sixSum (m * A - D) d (D + 1) M:=by
    have hs:unknowns d A m D =
        ∑ j∈range (M + 1),(m * A - D - d * j) * (D + 1 - j):=by
      refine sum_congr rfl fun j hj ↦ ?_
      have:j≤D:=(Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hMD
      congr 1
      omega
    rw [hs]
    exact six_mul_sum_eq _ _ _ _ hdM (by omega)
  set N:=min (m - 1) M
  have hNM:N≤M:=min_le_right _ _
  have hE:6 * ((equations n d A m D:ℕ):ℤ)=n * sixSum m 1 (D + 1) N:=by
    have hs : ∑ s∈range (N + 1),(m - s) * (D - s + 1) =
        ∑ s∈range (N + 1),(m - 1 * s) * (D + 1 - s):=by
      refine sum_congr rfl fun s hs ↦ ?_
      have:s≤D:=(Nat.lt_succ_iff.mp (mem_range.mp hs)).trans (hNM.trans hMD)
      rw [one_mul]
      congr 1
      omega
    rw [equations,Nat.cast_mul,← mul_assoc,mul_comm 6,mul_assoc,hs,
      six_mul_sum_eq _ _ _ _ (by have:=min_le_left (m - 1) M; omega) (by omega)]
  have:6 * ((equations n d A m D:ℕ):ℤ) < 6 * ((unknowns d A m D:ℕ):ℤ):=by
    rw [hU,hE]; exact hineq
  exact_mod_cast (lt_of_mul_lt_mul_left this (by norm_num))
def foldRoundOK (κ R k Aend j m D B budget:ℕ):Bool :=
  let n:=roundN κ R
  let d:=roundD κ k
  let A:=roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2≤qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d≤budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)
theorem foldRoundOK_sound {κ R k Aend j m D B budget:ℕ}
    (h:foldRoundOK κ R k Aend j m D B budget=true) :
    Admissible (roundN κ R) (roundD κ k) (roundA k Aend j) m D B ∧
      roundN κ R * roundD κ k < (roundA k Aend j - 1) * (roundA k Aend j - 1) ∧
      (qE:ℚ) * nAff qE (roundN κ R) (roundD κ k) (roundA k Aend j) m D B +
          2 * jl (roundN κ R) (roundA k Aend j - 1) (roundD κ k) * (qE:ℚ) ^ 2 ≤
        budget * (qE:ℚ) ^ 2:=by
  simp only [foldRoundOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hfast,hgap⟩,hchoose⟩,hbud⟩,hcomb⟩:=h
  have hadm:=admissible_of_fast hfast
  set n:=roundN κ R
  set d:=roundD κ k
  set A:=roundA k Aend j
  set M:=bigM d A m D
  set lB:=jl n B (d + 1)
  set lA:=jl n (A - 1) d
  refine ⟨hadm,hgap,?_⟩
  have hBA:B < A:=hadm.2.2.2.2.2.2.1
  have hmax:max qE (n.choose 2)=qE:=by
    rw [Nat.choose_two_right]; exact max_eq_left hchoose
  have hAB:(0:ℚ) < ((A - B:ℕ):ℚ):=by exact_mod_cast Nat.sub_pos_of_lt hBA
  have hrest:nAffRest n d A m D B≤((budget - lB - 2 * lA:ℕ):ℚ) * qE:=by
    unfold nAffRest
    have hc:((D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * n ^ 2:ℕ):ℚ) ≤
        (((budget - lB - 2 * lA) * qE * (A - B) ^ 2:ℕ):ℚ):=by exact_mod_cast hcomb
    push_cast at hc
    rw [div_pow,← sub_nonneg]
    have key:((budget - lB - 2 * lA:ℕ):ℚ) * (qE:ℚ) - ((D:ℚ) ^ 2 +
        4 * (d:ℚ) ^ 2 * (M:ℚ) ^ 2 * (D:ℚ) ^ 3 * ((n:ℚ) ^ 2 / ((A - B:ℕ):ℚ) ^ 2)) =
        (((budget - lB - 2 * lA:ℕ):ℚ) * (qE:ℚ) * ((A - B:ℕ):ℚ) ^ 2 -
          ((D:ℚ) ^ 2 * ((A - B:ℕ):ℚ) ^ 2 + 4 * (d:ℚ) ^ 2 * (M:ℚ) ^ 2 * (D:ℚ) ^ 3 *
            (n:ℚ) ^ 2)) / ((A - B:ℕ):ℚ) ^ 2:=by
      field_simp
    rw [key]
    exact div_nonneg (by push_cast; linarith only [hc]) (sq_nonneg _)
  have hsub:((budget - lB - 2 * lA:ℕ):ℚ)=(budget:ℚ) - lB - 2 * lA:=by
    rw [Nat.sub_sub,Nat.cast_sub hbud]; push_cast; ring
  rw [hsub] at hrest
  unfold nAff nAffPersistent
  rw [hmax]
  have hq:(0:ℚ)≤(qE:ℚ):=Nat.cast_nonneg _
  have hmul:=mul_le_mul_of_nonneg_left hrest hq
  push_cast at hmul ⊢
  linear_combination hmul
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffLemma43.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerLemma43
  [CWYZ26], Lemma 4.3 with (4.6) and (4.7): every interpolant over the algebraic closure
  of a finite field has an excluded factorization, so the affine MCA and fold-round bounds hold
  unconditionally. Candidate for ArkLib.
-/



namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
section L43
open Classical in
theorem card_lines_le {F L:Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {c:L[X][X]} (hc:c≠0) :
    (univ.filter fun ab:F × F ↦
      c.eval (C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X)=0).card≤c.natDegree:=by
  classical
  let line:F × F→ L[X]:=fun ab ↦ C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X
  calc _≤c.roots.toFinset.card:=by
        refine card_le_card_of_injOn line (fun ab hab ↦ ?_) fun ab _ ab' _ heq ↦ ?_
        · rw [mem_coe,Multiset.mem_toFinset,mem_roots hc]
          exact (mem_filter.mp hab).2
        · have c0:=congrArg (AddMonoidAlgebra.coeff · 0) heq
          have c1:=congrArg (AddMonoidAlgebra.coeff · 1) heq
          simp only [line,coeff_add,coeff_C_mul,coeff_X_zero,coeff_X_one,mul_zero,add_zero,
            mul_one,coeff_C,one_ne_zero,↓reduceIte,zero_add] at c0 c1
          exact Prod.ext ((algebraMap F L).injective c0) ((algebraMap F L).injective c1)
    _≤c.roots.card:=Multiset.toFinset_card_le _
    _≤c.natDegree:=card_roots' c
variable {F:Type*} [Field F] [Fintype F] {p:ℕ} [hp:Fact p.Prime] [CharP F p]
theorem lemma43 (D M:ℕ):Lemma43 F p D M:=by
  classical
  intro Q hQ hsupp
  set L:=AlgebraicClosure F
  have:CharP L p:=charP_of_injective_algebraMap (algebraMap F L).injective p
  set nf:=UniqueFactorizationMonoid.factors Q
  set s:=nf.toFinset
  have hirr : ∀ q∈s,Irreducible q:=fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
  have hne : ∀ q∈s,q≠0:=fun q hq ↦ (hirr q hq).ne_zero
  have hassoc:=UniqueFactorizationMonoid.factors_prod hQ
  have hsdvd : ∏ q∈s,q∣Q:=by
    have h1 : ∏ q∈s,q∣nf.prod:=by
      rw [prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.map_id']
      exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le nf)
    exact h1.trans hassoc.dvd
  set sZ:=s.filter fun q ↦ MvPolynomial.degreeOf 2 q=0
  set sP:=s.filter fun q ↦ ¬ MvPolynomial.degreeOf 2 q=0
  have hred : ∀ q∈sP,∃ (R:MvPolynomial (Fin 3) L) (κ:ℕ),Irreducible R ∧
      MvPolynomial.pderiv 2 R≠0∧1≤yzDeg R∧yzDeg R≤yzDeg q ∧
      p ^ κ≤MvPolynomial.degreeOf 2 q ∧
      ∀ (α β:L) (P:L[X]),MvPolynomial.aeval ![X,C α + C β * X,P] q=0 →
        ∀ α' β':L,α' ^ p ^ κ=α→β' ^ p ^ κ=β →
          MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ κ)] R=0:=by
    intro q hq
    obtain ⟨hqs,hq0⟩:=mem_filter.mp hq
    exact exists_reducedFactor q (hirr q hqs) (Nat.pos_of_ne_zero hq0)
  choose! Rf κf hRirr hRd hR1 hRle hκ hcov using hred
  set r:=sP.card
  set eq:=sP.equivFin
  set Cf := ∏ q∈sZ,q
  have hCf0:Cf≠0:=prod_ne_zero_iff.mpr fun q hq ↦ hne q (mem_filter.mp hq).1
  have hCfZ:MvPolynomial.degreeOf 2 Cf=0:=by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le 2 _ _).trans ?_)
    exact (sum_eq_zero fun q hq ↦ (mem_filter.mp hq).2).le
  set c0:=(trivEquiv L Cf).coeff 0
  have hCt:trivEquiv L Cf=C c0:=by
    refine eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr ?_)
    refine degree_le_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
    ext j k
    have h:=coeff_trivEquiv Cf (tri k j i)
    simp only [tri_zero,tri_one,tri_two] at h
    rw [h]
    simp only [coeff_zero]
    by_contra hc
    have:=MvPolynomial.monomial_le_degreeOf 2 (MvPolynomial.mem_support_iff.mpr hc)
    simp only [tri_two] at this
    have:0 < i:=hi
    omega
  have hc0:c0≠0:=fun h ↦ hCf0 ((trivEquiv L).injective (by rw [hCt,h,C_0,map_zero]))
  have hCeval (y z:L[X]):MvPolynomial.aeval ![X,y,z] Cf=c0.eval y:=by
    rw [← trivEval_trivEquiv,hCt,trivEval_X_eq]; simp only [map_C,coe_evalRingHom,eval_C]
  set cpoly:MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0] Cf
  have hcpoly (y:L[X]):MvPolynomial.aeval ![X,y] cpoly=c0.eval y:=by
    have:MvPolynomial.aeval ![X,y] cpoly=MvPolynomial.aeval ![X,y,0] Cf:=by
      have hf:(fun i ↦ MvPolynomial.aeval ![X,y]
          (![MvPolynomial.X 0,MvPolynomial.X 1,0] i:MvPolynomial (Fin 2) L)) = ![X,y,0]:=by
        funext i; fin_cases i <;> simp only [Nat.succ_eq_add_one,Nat.reduceAdd,Fin.isValue,
            Fin.zero_eta,Matrix.cons_val_zero,MvPolynomial.aeval_X,Fin.mk_one,
            Matrix.cons_val_one,Matrix.cons_val_fin_one,Fin.reduceFinMk,Matrix.cons_val,
            map_zero]
      rw [show cpoly=MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0] Cf from rfl,
        ← AlgHom.comp_apply,MvPolynomial.comp_aeval,hf]
    rw [this,hCeval]
  have hcY:c0.natDegree≤yzDeg Cf:=by
    have:=add_natDegree_coeff_le Cf 0 (by rw [hCt,coeff_C_zero]; exact hc0)
    simpa only [ge_iff_le,zero_add,c0] using this
  have hQD:yzDeg Q≤D:=yzDeg_le_iff.mpr fun m hm ↦ (hsupp m hm).1
  have hQM:MvPolynomial.degreeOf 2 Q≤M:=by
    rw [MvPolynomial.degreeOf_le_iff]; exact fun m hm ↦ (hsupp m hm).2
  have hdegZ : ∀ q∈s,MvPolynomial.degreeOf 2 q≤MvPolynomial.degreeOf 2 Q:=by
    intro q hq
    obtain ⟨c,hc⟩:=(dvd_prod_of_mem (fun q ↦ q) hq).trans hsdvd
    have hc0:c≠0:=by rintro rfl; rw [mul_zero] at hc; exact hQ hc
    rw [hc,MvPolynomial.degreeOf_mul_eq (hne q hq) hc0]
    omega
  have hsum:yzDeg Cf + ∑ q∈sP,yzDeg q≤D:=by
    rw [yzDeg_prod _ _ fun q hq ↦ hne q (mem_filter.mp hq).1,sum_filter_add_sum_filter_not,
      ← yzDeg_prod _ _ hne]
    exact (yzDeg_le_of_dvd hsdvd hQ).trans hQD
  refine ⟨{
    r:=r
    R:=fun i ↦ Rf (eq.symm i)
    κ:=fun i ↦ κf (eq.symm i)
    h:=fun i ↦ yzDeg (Rf (eq.symm i))
    cpoly:=cpoly
    cY:=c0.natDegree
    deg_R:=fun i m hm ↦ le_yzDeg hm
    one_le_h:=fun i ↦ hR1 _ (eq.symm i).2
    e_le:=fun i ↦ ((hκ _ (eq.symm i).2).trans (hdegZ _ (mem_filter.mp (eq.symm i).2).1)).trans
      hQM
    deg_sum := ?_
    cover := ?_
    card_line := ?_
    card_excluded:=fun i ↦ card_excludedLines_le _ (hRirr _ (eq.symm i).2)
      (hRd _ (eq.symm i).2) _ }⟩
  · calc c0.natDegree + ∑ i,yzDeg (Rf (eq.symm i))
        ≤ yzDeg Cf + ∑ q∈sP,yzDeg q:=by
          refine add_le_add hcY ?_
          rw [Equiv.sum_comp eq.symm (fun x ↦ yzDeg (Rf x)),← sum_coe_sort sP]
          exact sum_le_sum fun x _ ↦ hRle _ x.2
      _≤D:=hsum
  · intro α β P hQP
    obtain ⟨u,hu⟩:=hassoc
    have hprod:MvPolynomial.aeval ![X,C α + C β * X,P] nf.prod=0:=by
      have:=congrArg (MvPolynomial.aeval ![X,C α + C β * X,P]) hu
      rw [map_mul,hQP] at this
      exact (mul_eq_zero.mp this).resolve_right (u.isUnit.map _).ne_zero
    rw [map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hprod
    obtain ⟨q,hqnf,hq0⟩:=hprod
    have hqs:q∈s:=Multiset.mem_toFinset.mpr hqnf
    by_cases hZq:MvPolynomial.degreeOf 2 q=0
    · left
      rw [hcpoly,← hCeval _ P,map_prod]
      exact prod_eq_zero (mem_filter.mpr ⟨hqs,hZq⟩) hq0
    · right
      have hqP:q∈sP:=mem_filter.mpr ⟨hqs,hZq⟩
      refine ⟨eq ⟨q,hqP⟩,(iterateFrobeniusEquiv L p (κf q)).symm α,
        (iterateFrobeniusEquiv L p (κf q)).symm β,?_,?_,?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β
      · simp only [Equiv.symm_apply_apply]
        exact hcov q hqP α β P hq0 _ _ ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α)
          ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β)
  · simp only [hcpoly]
    exact card_lines_le hc0
end L43
section Final
variable {F:Type*} [Field F] [Fintype F] {ι ρ:Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
theorem card_excSet_le_nAff' (p:ℕ) [Fact p.Prime] [CharP F p] (dom:ι ↪ F) {d A m D B:ℕ}
    (hadm:Admissible (Fintype.card ι) d A m D B) (f g:ρ→ι→F) :
    ((excSet dom f g d A).card:ℚ)≤nAff (Fintype.card F) (Fintype.card ι) d A m D B :=
  card_excSet_le_nAff_of_lemma43 dom hadm (lemma43 (p:=p) D _) f g
theorem card_foldBad_le_nAff' [DecidableEq F] (p:ℕ) [Fact p.Prime] [CharP F p] (dom:ι ↪ F) (f g:ρ→ι→F) {d A m D B:ℕ}
    (hgap:Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm:Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c:F)
    (hviol : ∀ q∈pairList dom f g (A - 1) d,Λ₀ q.1 + Λ₁ q.2≠c) (u₀ v c₀ c₁:F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card:ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ) :=
  card_foldBad_le_nAff_of_lemma43 dom f g hgap hadm (lemma43 (p:=p) D _) Λ₀ Λ₁ c hviol
    u₀ v c₀ c₁
end Final
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffFoldRel.lean
section
-- Vendored for lvm6 (WP M1) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFoldRel.lean` @ fdb317982 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerFoldRel
  The fold round's escape count relativised to a predicate on pairs of tuples, pulled back to the
  fold's tuples through the pairs near them.
-/


namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {F:Type*} [Field F] [Fintype F] {ι ρ:Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
open Classical in
def NearPair (dom:ι ↪ F) (f g:ρ→ι→F) (d:ℕ) (S:Finset ι)
    (p:(ρ→F[X]) × (ρ→F[X])):Prop :=
  DegLE d p.1∧DegLE d p.2 ∧
    (S.filter fun x ↦ ∃ r,(p.1 r).eval (dom x)≠f r x∨(p.2 r).eval (dom x)≠g r x).card≤1
open Classical in
noncomputable def foldBadR (dom:ι ↪ F) (f g:ρ→ι→F) (A d:ℕ)
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c u₀ v c₀ c₁:F)
    (Bp:(ρ→F[X]) × (ρ→F[X])→Prop):Finset (F × F) :=
  univ.filter fun t ↦ ∃ P∈tupleList dom (foldW dom f g t.1 t.2) A d,
    (∀ p,NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p→Bp p) ∧
      ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ P
variable [DecidableEq F] (dom:ι ↪ F) (f g:ρ→ι→F) {A d:ℕ}
theorem card_foldBadR_le (hgap:Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c:F) (Bp:(ρ→F[X]) × (ρ→F[X])→Prop)
    (hviol : ∀ p∈pairList dom f g (A - 1) d,Bp p→Λ₀ p.1 + Λ₁ p.2≠c) (u₀ v c₀ c₁:F) :
    (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F:=by
  classical
  set pairs:=(pairList dom f g (A - 1) d).filter Bp
  let B2:(ρ→F[X]) × (ρ→F[X])→Finset (F × F):=fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p∈pairs,(B2 p).card≤2 * Fintype.card F:=by
    intro p hp
    obtain ⟨hp,hBp⟩:=mem_filter.mp hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht:=(mem_filter.mp ht).2
      simp only [ClaimHolds,map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _,by linear_combination ht⟩
    · rintro ⟨ha₀,ha₁,-,-,-⟩
      apply hviol p hp hBp
      linear_combination ha₁ + ha₀
  have hsub:foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆
      excSet dom g f d A∪pairs.biUnion B2:=by
    intro t ht
    obtain ⟨P,hP,hpull,hclaim⟩:=(mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE:IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U,V,hU,hV,hPUV,hloss⟩ : ∃ U V,IsWitness dom g f d t.1 t.2 P U V:=by
      by_contra hw
      exact hE ⟨P,hP.1,hP.2,hw⟩
    let p:(ρ→F[X]) × (ρ→F[X]):=(V,U)
    set S:=agree dom P (comb dom g f t.1 t.2) with hS
    have hagr:S.filter (fun x ↦ ¬ ∃ r,(U r).eval (dom x)≠g r x ∨
        (V r).eval (dom x)≠f r x) ⊆ agree dom p.1 f∩agree dom p.2 g:=by
      intro x hx
      obtain ⟨-,hx⟩:=mem_filter.mp hx
      simp only [not_exists,not_or,not_not] at hx
      exact mem_inter.mpr ⟨(mem_agree _ _ _ _).mpr fun r ↦ (hx r).2,
        (mem_agree _ _ _ _).mpr fun r ↦ (hx r).1⟩
    have hcardS:A≤S.card:=hP.2
    have hsplit:=card_filter_add_card_filter_not (s:=S) (fun x ↦ ∃ r,
      (U r).eval (dom x)≠g r x∨(V r).eval (dom x)≠f r x)
    have hloss':(S.filter fun x ↦ ∃ r,(U r).eval (dom x)≠g r x ∨
        (V r).eval (dom x)≠f r x).card≤1:=by
      convert hloss
    have hA1:A - 1≤(agree dom p.1 f∩agree dom p.2 g).card :=
      le_trans (by omega) (card_le_card hagr)
    have hdV:DegLE d V:=fun r ↦ (hV r).trans (Nat.sub_le _ _)
    have hnear:NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p:=by
      refine ⟨hdV,hU,le_trans (le_of_eq (congrArg Finset.card ?_)) hloss'⟩
      ext x
      simp only [mem_filter,hS,foldW]
      exact and_congr_right fun _ ↦ exists_congr fun r ↦ or_comm
    have hp:p∈pairs :=
      mem_filter.mpr ⟨(mem_pairList _ _ _ _ _ _).mpr ⟨hdV,hU,hA1⟩,hpull p hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
    have hPeq:(fun r ↦ p.2 r + lin t.1 t.2 * p.1 r)=P:=by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _≤(excSet dom g f d A).card + pairs.card * (2 * Fintype.card F):=by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _≤(excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F):=by
        gcongr
        exact (card_filter_le _ _).trans (card_pairList_le_jl dom f g (A - 1) d hgap)
    _=_:=by ring
theorem card_foldBadR_le_nAff' (p:ℕ) [Fact p.Prime] [CharP F p] {m D B:ℕ}
    (hgap:Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm:Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c:F) (Bp:(ρ→F[X]) × (ρ→F[X])→Prop)
    (hviol : ∀ q∈pairList dom f g (A - 1) d,Bp q→Λ₀ q.1 + Λ₁ q.2≠c) (u₀ v c₀ c₁:F) :
    ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card:ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ):=by
  have h:=card_foldBadR_le dom f g hgap Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
  have hmca:=card_excSet_le_nAff' p dom hadm g f
  calc ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card:ℚ)
      ≤ ((excSet dom g f d A).card:ℚ) +
          2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ):=by exact_mod_cast h
    _≤_:=by gcongr
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6Aff.lean
section
-- New for lvm6 (WP M1). The affine MCA (CWYZ26) in the form the affine opening (WP W1) consumes.
-- Paper: Chiesa–Weissenberg–Yogev–Zheng, "Affine Combiners for Reed–Solomon Proximity Gaps", cited as
-- CWYZ26. The proofs are the vendored leanVM `AffineCombiner*` files (`Lvm6Aff*`, Apache-2.0, see
-- `LICENSE-leanVM`, `LICENSE-ArkLib`, `LICENSE-CompPoly`); this module only removes the characteristic
-- argument (`p := ringChar F`) and names the three statements for lvm6.


/-!
# The affine MCA for lvm6 (BLUEPRINT T3)
Fix a finite field `F`, an evaluation domain `dom : ι ↪ F` of `n = |ι|` points, the two halves
`f g : ρ → ι → F` of an interleaved word (lanes `ρ`), a degree `d`, an agreement `A` with
`(A − 1)² > n d`, and interpolation parameters `(m, D, B)` with `Admissible n d A m D B`. Write
`L = jl n (A − 1) d` (the Johnson list bound at `A − 1`) and `q = |F|`.
* `card_excSet_le_nAff`: **affine MCA** (CWYZ26 Thm 1.1/4.10, Annex B `thm:mca-affine`). At most
  `nAff q n d A m D B = q² · ε_aff` pairs `(α, β)` are exceptional for the combiner `f + (α + β x) g`.
* `card_foldBad_le_nAff`: **one affine fold round** (Annex B `lem:fold-list`). If every pair of
  `lst(f, g; A − 1, d)` violates the running claim `Λ₀ F + Λ₁ G = c`, then at most
  `nAff + 2 L q` challenges `(α, β)` let a tuple of `lst(g + (α + β x) f; A, d)` satisfy the folded
  claim. Over `q²` challenges this is the escape `ε_aff + 2L/q` of BLUEPRINT §4's fold group
  (numerator `q · ε_aff + 2L` over `q`).
* `card_foldBadR_le_nAff`: the same, **relativised** to a predicate `Bp` on pairs, the form the
  agreement-set extractor's descent invariant uses (leanVM `Whir/Sound/FoldRoundCwyz`, which calls
  it at `p = 2`): only pairs satisfying `Bp` must violate the claim, and only fold tuples all of
  whose near pairs satisfy `Bp` are counted. With `Bp = True` it is `card_foldBad_le_nAff`.
No hypothesis on the characteristic: a finite field has prime characteristic `ringChar F`.
-/
namespace Lvm6.Aff
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner
variable {F:Type*} [Field F] [Fintype F] {ι ρ:Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
theorem card_excSet_le_nAff (dom:ι ↪ F) {d A m D B:ℕ}
    (hadm:Admissible (Fintype.card ι) d A m D B) (f g:ρ→ι→F) :
    ((excSet dom f g d A).card:ℚ)≤nAff (Fintype.card F) (Fintype.card ι) d A m D B:=by
  have:=ringChar.charP F
  have:Fact (ringChar F).Prime:=⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_excSet_le_nAff' (ringChar F) dom hadm f g
theorem card_foldBad_le_nAff [DecidableEq F] (dom:ι ↪ F) (f g:ρ→ι→F) {d A m D B:ℕ}
    (hgap:Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm:Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c:F)
    (hviol : ∀ q∈pairList dom f g (A - 1) d,Λ₀ q.1 + Λ₁ q.2≠c) (u₀ v c₀ c₁:F) :
    ((foldBad dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁).card:ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ):=by
  have:=ringChar.charP F
  have:Fact (ringChar F).Prime:=⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_foldBad_le_nAff' (ringChar F) dom f g hgap hadm Λ₀ Λ₁ c hviol u₀ v c₀ c₁
theorem card_foldBadR_le_nAff [DecidableEq F] (dom:ι ↪ F) (f g:ρ→ι→F) {d A m D B:ℕ}
    (hgap:Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm:Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁:(ρ→F[X]) →ₗ[F] F) (c:F) (Bp:(ρ→F[X]) × (ρ→F[X])→Prop)
    (hviol : ∀ q∈pairList dom f g (A - 1) d,Bp q→Λ₀ q.1 + Λ₁ q.2≠c) (u₀ v c₀ c₁:F) :
    ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card:ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F:ℚ):=by
  have:=ringChar.charP F
  have:Fact (ringChar F).Prime:=⟨CharP.char_is_prime F (ringChar F)⟩
  exact card_foldBadR_le_nAff' dom f g (ringChar F) hgap hadm Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
end Lvm6.Aff
end

-- Lvm6WhirTuple.lean
section
-- New for lvm6 (WP W1, first slice). The fold round of the affine WHIR opening against the
-- agreement-set descent invariant, field-generic. Ported from leanVM `formal/lean_vm/LeanVM/Protocol/
-- Whir/Sound/{Tuple,FoldRound,FoldRoundCwyz}.lean` @ fdb317982 (Apache-2.0, see `LICENSE-leanVM`):
-- `TViol`, `foldQ`, `joinT`, `NearT`, `pullT`, `foldEsc` and `card_foldEsc_le` keep leanVM's
-- shape. Changed: the field is any finite field `F` (leanVM: its `E`), and a claim is a linear
-- functional on tuples (leanVM: `tclaim κ Φ`, a weight read through the novel basis's low part),
-- so the module needs neither the novel basis nor multiaffinity; `foldFn` is leanVM's
-- `tclaim_head`/`tclaim_joinT` taken as the definition of the folded weight.

/-!
# The fold round in descent form (BLUEPRINT T3, W1)
A level's word on `m` lane variables is `Q : (Fin m → Bool) → Fin n → F` over the evaluation
domain `dom : Fin n ↪ F`; a tuple is `U : (Fin m → Bool) → F[X]`; a claim is a pair `(W, σ)`,
`W` a linear functional on tuples.
* `TViol dom Q W σ a d B`: **the descent invariant** (leanVM's `TViol`, Annex B `thm:rbr`
  relativised): every tuple of degree `≤ d` agreeing with `Q` on `≥ a` columns and satisfying `B`
  violates `W U = σ`. With `B` true it is the Annex's invariant; the agreement-set extractor
  takes `B` = "the tuple's descent is bad", so `TViol` is the "`Bad = ∅`" invariant.
* `foldQ dom α β Q`: the affine fold `G + (α + β x) F` of the halves (`F` lanes with first bit
  `0`, `G` with first bit `1`), M1's `foldW`.
* `foldFn W α`: the folded weight `(1 − α) W(·, 0) + α W(0, ·)`; `foldClaim`: the verifier's next
  claim value (the Annex's form, characteristic free).
* `pullT dom Q A d α β B`: `B` pulled back through the fold (leanVM's `pullT`): if `U` agrees with
  the fold on `≥ A` columns, every near tuple (`NearT`, agreement loss one) of that agreement set
  satisfies `B`.
* **`card_foldEsc_le`**: from `TViol` at `A − 1`, at most `nAff + 2 jl n (A − 1) d |F|` pairs
  `(α, β)` break `TViol` at `A` for the fold with `pullT B` (M1's `card_foldBadR_le_nAff`).
* `tupleList`, `card_tupleList_le_jl`: the list and its Johnson count, for the level's tail.
-/
namespace Lvm6.Whir
open Finset Polynomial LeanVM.Protocol.Whir.AffineCombiner
section
variable {F:Type*} [Field F] {n m:ℕ}
abbrev Tup (F:Type*) [Field F] (m:ℕ):Type _:=(Fin m→Bool)→F[X]
abbrev Wd (F:Type*) (n m:ℕ):Type _:=(Fin m→Bool)→Fin n→F
def TViol (dom:Fin n ↪ F) (Q:Wd F n m) (W:Tup F m→F) (σ:F) (a d:ℕ)
    (B:Tup F m→Prop):Prop :=
  ∀ U:Tup F m,DegLE d U→a≤(agree dom U Q).card→B U→W U≠σ
theorem TViol.mono {dom:Fin n ↪ F} {Q:Wd F n m} {W:Tup F m→F} {σ:F} {a a' d d':ℕ}
    {B B':Tup F m→Prop} (h:TViol dom Q W σ a d B) (ha:a≤a') (hd:d'≤d)
    (hB : ∀ U,B' U→B U):TViol dom Q W σ a' d' B' :=
  fun U hU hag hb ↦ h U (fun r ↦ (hU r).trans hd) (ha.trans hag) (hB U hb)
def foldQ (dom:Fin n ↪ F) (α β:F) (Q:Wd F n (m + 1)):Wd F n m :=
  fun u x ↦ Q (Fin.cons true u) x + (α + β * dom x) * Q (Fin.cons false u) x
def foldClaim (σ α β u₀ w c₀ c₁:F):F :=
  u₀ + α * (σ - u₀) + α ^ 2 * w + β * c₀ + α * β * (c₁ - c₀)
noncomputable def joinT (P G:Tup F m):Tup F (m + 1) :=
  fun v ↦ if v 0 then G (Fin.tail v) else P (Fin.tail v)
@[simp] theorem joinT_false (P G:Tup F m) (u:Fin m→Bool) :
    joinT P G (Fin.cons false u)=P u:=by simp [joinT]
@[simp] theorem joinT_true (P G:Tup F m) (u:Fin m→Bool) :
    joinT P G (Fin.cons true u)=G u:=by simp [joinT]
theorem joinT_add (P G P' G':Tup F m):joinT (P + P') (G + G')=joinT P G + joinT P' G':=by
  funext v; simp only [joinT,Pi.add_apply]; split <;> rfl
theorem joinT_smul (c:F) (P G:Tup F m):joinT (c • P) (c • G)=c • joinT P G:=by
  funext v; simp only [joinT,Pi.smul_apply]; split <;> rfl
noncomputable def inlT:Tup F m →ₗ[F] Tup F (m + 1) where
  toFun P:=joinT P 0
  map_add' P P':=by rw [← joinT_add,add_zero]
  map_smul' c P:=by rw [RingHom.id_apply,← joinT_smul,smul_zero]
noncomputable def inrT:Tup F m →ₗ[F] Tup F (m + 1) where
  toFun G:=joinT 0 G
  map_add' G G':=by rw [← joinT_add,add_zero]
  map_smul' c G:=by rw [RingHom.id_apply,← joinT_smul,smul_zero]
theorem joinT_eq (P G:Tup F m):joinT P G=inlT P + inrT G:=by
  simp only [inlT,inrT,LinearMap.coe_mk,AddHom.coe_mk,← joinT_add,add_zero,zero_add]
noncomputable def foldFn (W:Tup F (m + 1) →ₗ[F] F) (α:F):Tup F m →ₗ[F] F :=
  (1 - α) • (W ∘ₗ inlT) + α • (W ∘ₗ inrT)
theorem foldFn_apply (W:Tup F (m + 1) →ₗ[F] F) (α:F) (P:Tup F m) :
    foldFn W α P=(1 - α) * W (inlT P) + α * W (inrT P):=by
  simp [foldFn]
theorem map_joinT (W:Tup F (m + 1) →ₗ[F] F) (P G:Tup F m) :
    W (joinT P G)=W (inlT P) + W (inrT G):=by
  rw [joinT_eq,map_add]
section Near
variable (dom:Fin n ↪ F)
theorem degLE_joinT {P G:Tup F m} {d:ℕ} (hF:DegLE d P) (hG:DegLE d G) :
    DegLE d (joinT P G):=fun v ↦ by
  unfold joinT
  split
  · exact hG _
  · exact hF _
theorem forall_cube_succ {P:(Fin (m + 1)→Bool)→Prop} :
    (∀ v,P v)↔(∀ u,P (Fin.cons false u)) ∧ ∀ u,P (Fin.cons true u):=by
  refine ⟨fun h ↦ ⟨fun u ↦ h _,fun u ↦ h _⟩,fun h v ↦ ?_⟩
  rw [← Fin.cons_self_tail v]
  cases v 0
  · exact h.1 _
  · exact h.2 _
theorem exists_cube_succ {P:(Fin (m + 1)→Bool)→Prop} :
    (∃ v,P v) ↔ ∃ u,P (Fin.cons false u)∨P (Fin.cons true u):=by
  refine ⟨fun ⟨v,hv⟩ ↦ ?_,fun ⟨u,hu⟩ ↦ hu.elim (fun h ↦ ⟨_,h⟩) fun h ↦ ⟨_,h⟩⟩
  rw [← Fin.cons_self_tail v] at hv
  cases h0:v 0
  · exact ⟨Fin.tail v,Or.inl (by rwa [h0] at hv)⟩
  · exact ⟨Fin.tail v,Or.inr (by rwa [h0] at hv)⟩
theorem agree_joinT (P G:Tup F m) (Q:Wd F n (m + 1)) :
    agree dom (joinT P G) Q =
      agree dom P (fun u ↦ Q (Fin.cons false u))∩agree dom G (fun u ↦ Q (Fin.cons true u)):=by
  ext x
  simp only [mem_agree,Finset.mem_inter]
  rw [forall_cube_succ]
  simp
open Classical in
def NearT (Q:Wd F n (m + 1)) (d:ℕ) (S:Finset (Fin n)) (T:Tup F (m + 1)):Prop :=
  DegLE d T∧(S.filter fun x ↦ ∃ v,(T v).eval (dom x)≠Q v x).card≤1
def pullT (Q:Wd F n (m + 1)) (A d:ℕ) (α β:F) (B:Tup F (m + 1)→Prop) :
    Tup F m→Prop :=
  fun U ↦ A≤(agree dom U (foldQ dom α β Q)).card →
    ∀ T,NearT dom Q d (agree dom U (foldQ dom α β Q)) T→B T
theorem nearT_joinT {Q:Wd F n (m + 1)} {d:ℕ} {S:Finset (Fin n)} {P G:Tup F m}
    (h:NearPair dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) d S (P,G)) :
    NearT dom Q d S (joinT P G):=by
  classical
  obtain ⟨hF,hG,hloss⟩:=h
  refine ⟨degLE_joinT hF hG,le_trans (le_of_eq (congrArg Finset.card ?_)) hloss⟩
  ext x
  simp only [Finset.mem_filter,exists_cube_succ,joinT_false,joinT_true]
theorem foldQ_eq (α β:F) (Q:Wd F n (m + 1)) :
    foldQ dom α β Q=foldW dom (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u)) α β :=
  rfl
end Near
section Round
variable [Fintype F] [DecidableEq F] (dom:Fin n ↪ F)
open Classical in
noncomputable def foldEsc (Q:Wd F n (m + 1)) (W:Tup F (m + 1) →ₗ[F] F) (σ:F) (A d:ℕ)
    (B:Tup F (m + 1)→Prop) (u₀ w c₀ c₁:F):Finset (F × F) :=
  univ.filter fun t ↦ ¬ TViol dom (foldQ dom t.1 t.2 Q) (foldFn W t.1)
    (foldClaim σ t.1 t.2 u₀ w c₀ c₁) A d (pullT dom Q A d t.1 t.2 B)
/-- **A fold round in descent form** (Annex B `lem:fold-list` with CWYZ26's MCA, leanVM's
`card_foldEsc_le` + `foldRoundBound_of_admissible`): from the invariant at `(A − 1, d)`, every table
leaves at most `nAff + 2 jl n (A − 1) d |F|` escaping pairs `(α, β)`. -/
theorem card_foldEsc_le (Q:Wd F n (m + 1)) (W:Tup F (m + 1) →ₗ[F] F) (σ:F)
    {A d mm D Bb:ℕ} (hgap:n * d < (A - 1) * (A - 1)) (hadm:Admissible n d A mm D Bb)
    {B:Tup F (m + 1)→Prop} (hv:TViol dom Q W σ (A - 1) d B) (u₀ w c₀ c₁:F) :
    ((foldEsc dom Q W σ A d B u₀ w c₀ c₁).card:ℚ) ≤
      nAff (Fintype.card F) n d A mm D Bb + 2 * jl n (A - 1) d * (Fintype.card F:ℚ):=by
  classical
  have hn:Fintype.card (Fin n)=n:=Fintype.card_fin n
  have h:=Lvm6.Aff.card_foldBadR_le_nAff dom (fun u ↦ Q (Fin.cons false u))
    (fun u ↦ Q (Fin.cons true u)) (d:=d) (A:=A) (m:=mm) (D:=D) (B:=Bb)
    (by rwa [hn]) (by rwa [hn]) (W ∘ₗ inlT) (W ∘ₗ inrT) σ (fun p ↦ B (joinT p.1 p.2))
    (fun p hp hb ↦ by
      rw [mem_pairList] at hp
      have:=hv (joinT p.1 p.2) (degLE_joinT hp.1 hp.2.1) (by rw [agree_joinT]; exact hp.2.2) hb
      rwa [map_joinT] at this) u₀ w c₀ c₁
  rw [hn] at h
  refine le_trans ?_ h
  refine Nat.cast_le.mpr (Finset.card_le_card fun t ht ↦ ?_)
  rw [foldEsc,Finset.mem_filter] at ht
  simp only [TViol,not_forall,not_not,exists_prop] at ht
  obtain ⟨P,hP,hag,hpull,hc⟩:=ht.2
  rw [foldBadR,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,P,?_,fun p hnear ↦ ?_,?_⟩
  · rw [mem_tupleList]
    exact ⟨hP,hag⟩
  · exact hpull hag _ (nearT_joinT dom (P:=p.1) (G:=p.2) hnear)
  · rw [ClaimHolds,← foldClaim,← hc,foldFn_apply]
    simp only [LinearMap.coe_comp,Function.comp_apply]
end Round
section Lists
variable [Fintype F] (dom:Fin n ↪ F)
omit [Fintype F] in
theorem card_agree_inter_le {d:ℕ} {U V:Tup F m} (hU:DegLE d U) (hV:DegLE d V)
    (hne:U≠V) (Q:Wd F n m):(agree dom U Q∩agree dom V Q).card≤d:=by
  classical
  obtain ⟨r,hr⟩ : ∃ r,U r≠V r:=by
    by_contra h
    exact hne (funext fun r ↦ not_not.mp ((not_exists.mp h) r))
  have hD:U r - V r≠0:=sub_ne_zero.mpr hr
  calc (agree dom U Q∩agree dom V Q).card
      ≤ (U r - V r).roots.toFinset.card :=
        Finset.card_le_card_of_injOn dom (fun x hx ↦ by
          rw [Finset.mem_coe,Finset.mem_inter,mem_agree,mem_agree] at hx
          rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hD,IsRoot,eval_sub,
            hx.1 r,hx.2 r,sub_self]) dom.injective.injOn
    _≤(U r - V r).roots.card:=Multiset.toFinset_card_le _
    _≤(U r - V r).natDegree:=card_roots' _
    _≤d:=(natDegree_sub_le _ _).trans (max_le (hU r) (hV r))
theorem card_tupleList_le_jl (Q:Wd F n m) (a d:ℕ) (hgap:n * d < a * a) :
    (tupleList dom Q a d).card≤jl n a d:=by
  classical
  have h:=card_le_jl (tupleList dom Q a d) (fun U ↦ agree dom U Q) a d
    (fun U hU ↦ ((mem_tupleList dom Q a d U).mp hU).2)
    (fun U hU V hV hne ↦ card_agree_inter_le dom ((mem_tupleList dom Q a d U).mp hU).1
      ((mem_tupleList dom Q a d V).mp hV).1 hne Q) (by simpa using hgap)
  simpa using h
end Lists
end
end Lvm6.Whir
end
