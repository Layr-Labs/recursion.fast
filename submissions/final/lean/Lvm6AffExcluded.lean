import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Lvm6AffPolyFrob
import Lvm6AffPolyFracRes
import Lvm6AffPolyResDeg
import Lvm6AffPolyResSpec
import Mathlib.FieldTheory.Perfect

-- Lvm6AffTrivariate.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerTrivariate.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerTrivariate
  `L[X, Y, Z]` as nested polynomials `L[X][Y][Z]`: the algebra equivalence, its coefficients,
  evaluation along a line, and the `Z`-derivative. Candidate for ArkLib.
-/



namespace LeanVM.Protocol.Whir.AffineCombiner
open Polynomial
section
variable (L:Type*) [Field L]
noncomputable def triv1:MvPolynomial (Fin 1) L ≃ₐ[L] L[X] :=
  (MvPolynomial.finSuccEquiv L 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv L (Fin 0)))
noncomputable def triv2:MvPolynomial (Fin 2) L ≃ₐ[L] L[X][X] :=
  (MvPolynomial.finSuccEquiv L 1).trans (Polynomial.mapAlgEquiv (triv1 L))
noncomputable def trivEquiv:MvPolynomial (Fin 3) L ≃ₐ[L] L[X][X][X] :=
  (MvPolynomial.renameEquiv L (Equiv.swap 0 2)).trans
    ((MvPolynomial.finSuccEquiv L 2).trans (Polynomial.mapAlgEquiv (triv2 L)))
variable {L}
@[simp] theorem triv1_X:triv1 L (MvPolynomial.X 0)=X:=by
  rw [triv1,AlgEquiv.trans_apply,MvPolynomial.finSuccEquiv_X_zero,coe_mapAlgEquiv,map_X]
@[simp] theorem trivEquiv_X_two:trivEquiv L (MvPolynomial.X 2)=X:=by
  rw [trivEquiv,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
    Equiv.swap_apply_right,AlgEquiv.trans_apply,MvPolynomial.finSuccEquiv_X_zero,
    coe_mapAlgEquiv,map_X]
@[simp] theorem triv2_X_zero:triv2 L (MvPolynomial.X 0)=X:=by
  rw [triv2,AlgEquiv.trans_apply,MvPolynomial.finSuccEquiv_X_zero,coe_mapAlgEquiv,map_X]
@[simp] theorem triv2_X_one:triv2 L (MvPolynomial.X 1)=C X:=by
  rw [triv2,AlgEquiv.trans_apply,show (1:Fin 2)=Fin.succ 0 from rfl,
    MvPolynomial.finSuccEquiv_X_succ,coe_mapAlgEquiv,map_C]
  exact congrArg C triv1_X
@[simp] theorem trivEquiv_X_one:trivEquiv L (MvPolynomial.X 1)=C X:=by
  have h:(Equiv.swap (0:Fin 3) 2) 1=Fin.succ 0:=by decide
  rw [trivEquiv,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,h,
    AlgEquiv.trans_apply,MvPolynomial.finSuccEquiv_X_succ,coe_mapAlgEquiv,map_C]
  exact congrArg C triv2_X_zero
@[simp] theorem trivEquiv_X_zero:trivEquiv L (MvPolynomial.X 0)=C (C X):=by
  have h:(Equiv.swap (0:Fin 3) 2) 0=Fin.succ 1:=by decide
  rw [trivEquiv,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,h,
    AlgEquiv.trans_apply,MvPolynomial.finSuccEquiv_X_succ,coe_mapAlgEquiv,map_C]
  exact congrArg C triv2_X_one
@[simp] theorem trivEquiv_C (c:L):trivEquiv L (MvPolynomial.C c)=C (C (C c)):=by
  rw [← MvPolynomial.algebraMap_eq,AlgEquiv.commutes]; rfl
theorem trivEquiv_monomial (m:Fin 3 →₀ ℕ) (c:L) :
    trivEquiv L (MvPolynomial.monomial m c) =
      C (C (C c * X ^ m 0) * X ^ m 1) * X ^ m 2:=by
  rw [MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow,trivEquiv_C,
    trivEquiv_X_zero,trivEquiv_X_one,trivEquiv_X_two]
  simp only [C_mul,C_pow]
  ring
theorem coeff_trivEquiv (Q:MvPolynomial (Fin 3) L) (m:Fin 3 →₀ ℕ) :
    (((trivEquiv L Q).coeff (m 2)).coeff (m 1)).coeff (m 0)=Q.coeff m:=by
  induction Q using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [trivEquiv_monomial,MvPolynomial.coeff_monomial,coeff_C_mul_X_pow,
      apply_ite (fun p:L[X][X] ↦ p.coeff (m 1)),coeff_C_mul_X_pow,coeff_zero,
      apply_ite (fun p:L[X] ↦ p.coeff (m 0)),apply_ite (fun p:L[X] ↦ p.coeff (m 0)),
      coeff_C_mul_X_pow]
    have hiff:n=m↔(m 2=n 2∧m 1=n 1∧m 0=n 0) :=
      ⟨fun h ↦ by subst h; simp only [Fin.isValue,
          and_self],fun ⟨a,b,c⟩ ↦ by ext i; fin_cases i <;> simp [a,b,c]⟩
    by_cases h:n=m
    · obtain ⟨a,b,c'⟩:=hiff.mp h
      simp only [Fin.isValue,a,h,↓reduceIte,b,c']
    · have:=mt hiff.mpr h
      split_ifs <;> simp_all only [Fin.isValue,and_self,iff_true,and_false,not_false_eq_true,
          false_and,coeff_zero]
  | add p q hp hq => simp only [map_add,Fin.isValue,coeff_add,hp,hq,AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add,Pi.add_apply]
noncomputable def trivEval (x y z:L[X]):L[X][X][X] →+* L[X] :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom C x) y) z
theorem trivEval_trivEquiv (x y z:L[X]) (Q:MvPolynomial (Fin 3) L) :
    trivEval x y z (trivEquiv L Q)=MvPolynomial.aeval ![x,y,z] Q:=by
  have:(trivEval x y z).comp (trivEquiv L).toRingHom =
      (MvPolynomial.aeval (R:=L) ![x,y,z]).toRingHom:=by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp only [trivEval,RingEquiv.toRingHom_eq_coe,AlgEquiv.toRingEquiv_toRingHom,
        RingHom.coe_comp,coe_eval₂RingHom,RingHom.coe_coe,Function.comp_apply,trivEquiv_C,
        eval₂_C,Nat.succ_eq_add_one,Nat.reduceAdd,AlgHom.toRingHom_eq_coe,MvPolynomial.algHom_C,
        algebraMap_eq]
    · fin_cases i <;> simp only [trivEval,RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingEquiv_toRingHom,Fin.zero_eta,Fin.isValue,RingHom.coe_comp,
        coe_eval₂RingHom,RingHom.coe_coe,Function.comp_apply,trivEquiv_X_zero,eval₂_C,eval₂_X,
        Nat.succ_eq_add_one,Nat.reduceAdd,AlgHom.toRingHom_eq_coe,MvPolynomial.aeval_X,
        Matrix.cons_val_zero,Fin.mk_one,trivEquiv_X_one,Matrix.cons_val_one,Fin.reduceFinMk,
        trivEquiv_X_two,Matrix.cons_val]
  exact congrArg (fun φ:MvPolynomial (Fin 3) L →+* L[X] ↦ φ Q) this
theorem trivEquiv_pderiv (Q:MvPolynomial (Fin 3) L) :
    trivEquiv L (MvPolynomial.pderiv 2 Q)=derivative (trivEquiv L Q):=by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [Fin.isValue,MvPolynomial.derivation_C,map_zero,trivEquiv_C,derivative_C]
  | add p q hp hq => simp only [Fin.isValue,map_add,hp,hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hp,map_mul,
      derivative_mul]
    fin_cases i <;> simp only [Fin.isValue,Fin.zero_eta,MvPolynomial.pderiv_X,ne_eq,
        Fin.reduceEq,not_false_eq_true,Pi.single_eq_of_ne,map_zero,mul_zero,trivEquiv_X_zero,
        zero_add,derivative_C,add_zero,Fin.mk_one,trivEquiv_X_one,Fin.reduceFinMk,
        Pi.single_eq_same,map_one,mul_one,trivEquiv_X_two,derivative_X] <;> ring
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffYZDegree.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerYZDegree.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerYZDegree
  The `(Y, Z)`-degree of a trivariate polynomial, its additivity over products, and monotonicity
  under divisibility. Candidate for ArkLib.
-/


namespace LeanVM.Protocol.Whir.AffineCombiner
open Polynomial
section
variable {L:Type*} [Field L]
noncomputable def tri (a b c:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![a,b,c]
@[simp] theorem tri_zero (a b c:ℕ):tri a b c 0=a:=rfl
@[simp] theorem tri_one (a b c:ℕ):tri a b c 1=b:=rfl
@[simp] theorem tri_two (a b c:ℕ):tri a b c 2=c:=rfl
theorem tri_eq (m:Fin 3 →₀ ℕ):tri (m 0) (m 1) (m 2)=m:=by
  ext i; fin_cases i <;> rfl
noncomputable def yzDeg (Q:MvPolynomial (Fin 3) L):ℕ:=Q.support.sup fun m ↦ m 1 + m 2
theorem le_yzDeg {Q:MvPolynomial (Fin 3) L} {m:Fin 3 →₀ ℕ} (hm:m∈Q.support) :
    m 1 + m 2≤yzDeg Q :=
  Finset.le_sup (f:=fun m:Fin 3 →₀ ℕ ↦ m 1 + m 2) hm
theorem yzDeg_le_iff {Q:MvPolynomial (Fin 3) L} {D:ℕ} :
    yzDeg Q≤D ↔ ∀ m∈Q.support,m 1 + m 2≤D:=Finset.sup_le_iff
noncomputable def yzSplit:MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 2) L[X] :=
  MvPolynomial.aeval ![MvPolynomial.C X,MvPolynomial.X 0,MvPolynomial.X 1]
noncomputable def duo (b c:ℕ):Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![b,c]
theorem coeff_yzSplit (Q:MvPolynomial (Fin 3) L) (n:Fin 2 →₀ ℕ) (k:ℕ) :
    ((yzSplit Q).coeff n).coeff k=Q.coeff (tri k (n 0) (n 1)):=by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    have himg:yzSplit (MvPolynomial.monomial m c) =
        MvPolynomial.monomial (duo (m 1) (m 2)) (C c * X ^ m 0):=by
      rw [yzSplit,MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons,← MvPolynomial.C_pow]
      rw [MvPolynomial.monomial_eq,MvPolynomial.C_mul,Finsupp.prod_fintype _ _
        (fun _ ↦ pow_zero _)]
      simp only [MvPolynomial.algebraMap_apply,algebraMap_eq,Fin.isValue,MvPolynomial.C_pow,duo,
          Finsupp.equivFunOnFinite_symm_apply_apply,Fin.prod_univ_two,Matrix.cons_val_zero,
          Matrix.cons_val_one,Matrix.cons_val_fin_one]
      ring
    rw [himg,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
    have hiff:duo (m 1) (m 2)=n∧m 0=k↔m=tri k (n 0) (n 1):=by
      constructor
      · rintro ⟨h,rfl⟩
        rw [← tri_eq m]
        congr 1
        · exact congrArg (· 0) h
        · exact congrArg (· 1) h
      · rintro rfl
        refine ⟨?_,rfl⟩
        ext i; fin_cases i <;> rfl
    by_cases hm:m=tri k (n 0) (n 1)
    · have hd:duo (n 0) (n 1)=n:=by ext i; fin_cases i <;> rfl
      subst hm
      simp only [Fin.isValue,tri_one,tri_two,hd,↓reduceIte,tri_zero,coeff_C_mul,coeff_X_pow,
          mul_one]
    · have hn : ¬ (duo (m 1) (m 2)=n∧m 0=k):=mt hiff.mp hm
      by_cases h1:duo (m 1) (m 2)=n
      · have h0:m 0≠k:=fun h0 ↦ hn ⟨h1,h0⟩
        simp only [Fin.isValue,h1,↓reduceIte,coeff_C_mul,coeff_X_pow,Ne.symm h0,mul_zero,hm]
      · simp only [Fin.isValue,h1,↓reduceIte,coeff_zero,hm]
  | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.coe_add,Pi.add_apply,
      coeff_add,hp,Fin.isValue,hq]
theorem yzSplit_ne_zero {Q:MvPolynomial (Fin 3) L} (hQ:Q≠0):yzSplit Q≠0:=by
  obtain ⟨m,hm⟩:=MvPolynomial.ne_zero_iff.mp hQ
  intro h
  apply hm
  have:=coeff_yzSplit Q (duo (m 1) (m 2)) (m 0)
  rw [h] at this
  simp only [AddMonoidAlgebra.coeff_zero,Fin.isValue,Finsupp.coe_zero,Pi.zero_apply,
      coeff_zero] at this
  rw [← tri_eq m]
  exact this.symm
theorem totalDegree_yzSplit (Q:MvPolynomial (Fin 3) L):(yzSplit Q).totalDegree=yzDeg Q:=by
  apply le_antisymm
  · refine Finset.sup_le fun n hn ↦ ?_
    obtain ⟨k,hk⟩ : ∃ k,((yzSplit Q).coeff n).coeff k≠0:=by
      by_contra hc
      push Not at hc
      exact MvPolynomial.mem_support_iff.mp hn (Polynomial.ext fun k ↦ by simp only [hc k,
          coeff_zero])
    rw [coeff_yzSplit] at hk
    have:=le_yzDeg (MvPolynomial.mem_support_iff.mpr hk)
    simp only [tri_one,tri_two] at this
    simpa only [implies_true,Finsupp.sum_fintype,Fin.sum_univ_two,Fin.isValue,
        ge_iff_le] using this
  · refine Finset.sup_le fun m hm ↦ ?_
    have hc:((yzSplit Q).coeff (duo (m 1) (m 2))).coeff (m 0)≠0:=by
      rw [coeff_yzSplit]
      have:tri (m 0) (duo (m 1) (m 2) 0) (duo (m 1) (m 2) 1)=m:=tri_eq m
      rw [this]
      exact MvPolynomial.mem_support_iff.mp hm
    have hmem:duo (m 1) (m 2)∈(yzSplit Q).support :=
      MvPolynomial.mem_support_iff.mpr (fun h ↦ hc (by rw [h]; simp only [Fin.isValue,coeff_zero]))
    have:=MvPolynomial.le_totalDegree hmem
    simpa only [Fin.isValue,ge_iff_le,duo,implies_true,Finsupp.sum_fintype,
        Finsupp.equivFunOnFinite_symm_apply_apply,Fin.sum_univ_two,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_fin_one] using this
theorem yzDeg_mul {P Q:MvPolynomial (Fin 3) L} (hP:P≠0) (hQ:Q≠0) :
    yzDeg (P * Q)=yzDeg P + yzDeg Q:=by
  rw [← totalDegree_yzSplit,← totalDegree_yzSplit,← totalDegree_yzSplit,map_mul,
    MvPolynomial.totalDegree_mul_of_isDomain (yzSplit_ne_zero hP) (yzSplit_ne_zero hQ)]
theorem yzDeg_le_of_dvd {P Q:MvPolynomial (Fin 3) L} (h:P∣Q) (hQ:Q≠0) :
    yzDeg P≤yzDeg Q:=by
  obtain ⟨c,rfl⟩:=h
  rw [yzDeg_mul (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)]
  omega
theorem yzDeg_prod {ι:Type*} (s:Finset ι) (f:ι→MvPolynomial (Fin 3) L)
    (hf : ∀ i∈s,f i≠0):yzDeg (∏ i∈s,f i) = ∑ i∈s,yzDeg (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [yzDeg,Finset.prod_empty,MvPolynomial.support_one,Fin.isValue,
      Finset.sup_singleton,Finsupp.coe_zero,Pi.zero_apply,add_zero,Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,yzDeg_mul (hf a (by simp only [
        Finset.mem_insert,true_or]))
      (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (by simp only [Finset.mem_insert,hi,or_true])),
      ih fun i hi ↦ hf i (by simp only [Finset.mem_insert,hi,or_true])]
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffReducedFactor.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerReducedFactor.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`, ArkLib `Data.Polynomial.*` -> `Lvm6AffPoly*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerReducedFactor
  [CWYZ26], Lemma 4.3 for one irreducible factor: its Frobenius reduction `R` (the
  paper's `R_i`, `Q_i(X^e, Y^e, Z) = R_i^e`), and the bound `h (h - 1)` on the lines along which
  `R` and `∂_Z R` have a common root. Candidate for ArkLib.
-/






/-!
# The Frobenius reduction of a factor
Let `L` be a perfect field of characteristic `p` and `q ∈ L[X, Y, Z]` irreducible with positive
`Z`-degree. In the nested form `L[X][Y][Z]`, ArkLib's Frobenius contraction writes
`q = G(X, Y, Z^e)`, `e = p^κ`, with `G` irreducible and `∂_Z G ≠ 0`. The reduced factor `R` is
`G` with every coefficient replaced by its `e`-th root (`exists_reducedFactor`):
* `R` is irreducible, `∂_Z R ≠ 0`, `1 ≤ yzDeg R ≤ yzDeg q` and `e ≤ deg_Z q`;
* if `q(X, α + β X, P) = 0` and `α'^e = α`, `β'^e = β`, then `R(X, α' + β' X, P(X^e)) = 0`, as
  `R(X, α' + β' X, P(X^e))^e = q(X, α + β X, P)(X^e)`.
`card_excludedLines_le`: for an irreducible `R` with `∂_Z R ≠ 0`, at most `h (h - 1)` pairs
`(α, β) ∈ F²` (`h = yzDeg R`) have a root `P(X^e)` of `R(X, α' + β' X, Z)` at which
`∂_Z R(X, α' + β' X, Z)` also vanishes: the resultant `Res_Z(R, ∂_Z R) ∈ L[X][Y]` is nonzero
(ArkLib's `resultant_derivative_ne_zero_of_irreducible`), vanishes at `Y = α' + β' X` there
(`map_resultant_eq_zero_of_common_root`), and has `Y`-degree at most `(2b - 1)h - b² ≤ h (h - 1)`
(`natDegree_resultant_derivative_padded_le_of_coeff_add_le`).
-/
namespace LeanVM.Protocol.Whir.AffineCombiner
open Polynomial
section
variable {L:Type*} [Field L]
theorem nested_ringHom_ext {S:Type*} [Semiring S] {f g:L[X][X][X] →+* S}
    (h0 : ∀ c:L,f (C (C (C c)))=g (C (C (C c)))) (h1:f (C (C X))=g (C (C X)))
    (h2:f (C X)=g (C X)) (h3:f X=g X):f=g:=by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) h3
  have hC:f.comp C=g.comp C:=by
    refine Polynomial.ringHom_ext (fun b ↦ ?_) h2
    have:(f.comp C).comp C=(g.comp C).comp C :=
      Polynomial.ringHom_ext (fun c ↦ h0 c) h1
    exact congrArg (fun φ:L[X] →+* S ↦ φ b) this
  exact congrArg (fun φ:L[X][X] →+* S ↦ φ a) hC
theorem trivEval_X_eq (y z:L[X]) (A:L[X][X][X]) :
    trivEval X y z A=(A.map (evalRingHom y)).eval z:=by
  rw [eval_map]
  have:eval₂RingHom (eval₂RingHom (C:L →+* L[X]) X) y=evalRingHom y:=by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) (by simp only [coe_eval₂RingHom,eval₂_X,
        coe_evalRingHom,eval_X])
    simp only [coe_eval₂RingHom,eval₂_C,eval₂_C_X,coe_evalRingHom,eval_C]
  simp only [trivEval,coe_eval₂RingHom,this]
theorem map_trivEval (φ:L[X] →+* L[X]) (hφ : ∀ c,φ (C c)=C c) (x y z:L[X])
    (A:L[X][X][X]):φ (trivEval x y z A)=trivEval (φ x) (φ y) (φ z) A:=by
  have:φ.comp (trivEval x y z)=trivEval (φ x) (φ y) (φ z) :=
    nested_ringHom_ext (fun c ↦ by simp only [trivEval,RingHom.coe_comp,coe_eval₂RingHom,
        Function.comp_apply,eval₂_C,hφ]) (by simp [trivEval])
      (by simp only [trivEval,RingHom.coe_comp,coe_eval₂RingHom,Function.comp_apply,eval₂_C,
          eval₂_X]) (by simp [trivEval])
  exact congrArg (fun ψ:L[X][X][X] →+* L[X] ↦ ψ A) this
theorem trivEval_expand (x y z:L[X]) (e:ℕ) (A:L[X][X][X]) :
    trivEval x y z (expand _ e A)=trivEval x y (z ^ e) A:=by
  simp only [trivEval,coe_eval₂RingHom,expand_eq_comp_X_pow,eval₂_comp,eval₂_X_pow]
variable {p:ℕ} [Fact p.Prime] [CharP L p] [PerfectRing L p]
theorem exists_reducedFactor (q:MvPolynomial (Fin 3) L) (hq:Irreducible q)
    (hZ:0 < MvPolynomial.degreeOf 2 q) :
    ∃ (R:MvPolynomial (Fin 3) L) (κ:ℕ),Irreducible R∧MvPolynomial.pderiv 2 R≠0 ∧
      1≤yzDeg R∧yzDeg R≤yzDeg q∧p ^ κ≤MvPolynomial.degreeOf 2 q ∧
      ∀ (α β:L) (P:L[X]),MvPolynomial.aeval ![X,C α + C β * X,P] q=0 →
        ∀ α' β':L,α' ^ p ^ κ=α→β' ^ p ^ κ=β →
          MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ p ^ κ)] R=0:=by
  classical
  set A:=trivEquiv L q with hA
  have hAirr:Irreducible A:=(MulEquiv.irreducible_iff (trivEquiv L).toMulEquiv).mpr hq
  have hApos:0 < A.natDegree:=by
    obtain ⟨m,hm,hm2⟩ : ∃ m∈q.support,0 < m 2:=by
      by_contra h
      push Not at h
      have:MvPolynomial.degreeOf 2 q≤0:=by
        rw [MvPolynomial.degreeOf_le_iff]; intro m hm; exact h m hm
      omega
    have hc:((A.coeff (m 2)).coeff (m 1)).coeff (m 0)≠0:=by
      rw [hA,coeff_trivEquiv]; exact MvPolynomial.mem_support_iff.mp hm
    exact lt_of_lt_of_le hm2 (le_natDegree_of_ne_zero (fun h ↦ hc (by rw [h]; simp only [
        Fin.isValue,coeff_zero])))
  obtain ⟨κ,G,hGd,hGA,-,hGpos,hGirr⟩ :=
    exists_irreducible_frobeniusContraction_expChar p hApos hAirr
  set e:=p ^ κ with he
  have he0:0 < e:=pow_pos (Fact.out:p.Prime).pos κ
  set σ:L ≃+* L:=(iterateFrobeniusEquiv L p κ).symm
  set Ψ:L[X][X][X] ≃+* L[X][X][X]:=mapEquiv (mapEquiv (mapEquiv σ))
  set R:=(trivEquiv L).symm (Ψ G) with hRdef
  have hRt:trivEquiv L R=Ψ G:=by simp only [hRdef,AlgEquiv.apply_symm_apply]
  have hcoeffR : ∀ m,R.coeff m=σ (((G.coeff (m 2)).coeff (m 1)).coeff (m 0)):=by
    intro m
    rw [← coeff_trivEquiv,hRt]
    simp only [mapEquiv_apply,Fin.isValue,coeff_map,RingHom.coe_coe,Ψ]
  have hcoeffq : ∀ i j k,q.coeff (tri k j (e * i))=((G.coeff i).coeff j).coeff k:=by
    intro i j k
    rw [← coeff_trivEquiv,tri_two,tri_one,tri_zero,← hA,← hGA,coeff_expand_mul' he0]
  have hσ : ∀ c,σ c=0↔c=0:=fun c ↦ map_eq_zero_iff σ σ.injective
  refine ⟨R,κ,?_,?_,?_,?_,?_,?_⟩
  · rw [hRdef]
    exact (MulEquiv.irreducible_iff (trivEquiv L).symm.toMulEquiv).mpr
      ((MulEquiv.irreducible_iff Ψ.toMulEquiv).mpr hGirr)
  · intro h0
    apply hGd
    have:=congrArg (trivEquiv L) h0
    rw [trivEquiv_pderiv,hRt,map_zero] at this
    have hΨd:derivative (Ψ G)=Ψ (derivative G):=by
      simp only [mapEquiv_apply,derivative_map,Ψ]
    rw [hΨd] at this
    exact (map_eq_zero_iff Ψ Ψ.injective).mp this
  ·
    obtain ⟨j,hj⟩ : ∃ j,(G.coeff G.natDegree).coeff j≠0:=by
      by_contra h; push Not at h
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hGpos)) (Polynomial.ext h)
    obtain ⟨k,hk⟩ : ∃ k,((G.coeff G.natDegree).coeff j).coeff k≠0:=by
      by_contra h; push Not at h
      exact hj (Polynomial.ext h)
    have hmem:tri k j G.natDegree∈R.support:=by
      rw [MvPolynomial.mem_support_iff,hcoeffR]
      simpa only [Fin.isValue,tri_two,coeff_natDegree,tri_one,tri_zero,ne_eq,hσ] using hk
    have:=le_yzDeg hmem
    simp only [tri_one,tri_two] at this
    omega
  · rw [yzDeg_le_iff]
    intro m hm
    have hc:((G.coeff (m 2)).coeff (m 1)).coeff (m 0)≠0:=by
      have:=MvPolynomial.mem_support_iff.mp hm
      rwa [hcoeffR,Ne,hσ] at this
    have hmq:tri (m 0) (m 1) (e * m 2)∈q.support:=by
      rw [MvPolynomial.mem_support_iff,hcoeffq]; exact hc
    have:=le_yzDeg hmq
    simp only [tri_one,tri_two] at this
    have:m 2≤e * m 2:=Nat.le_mul_of_pos_left _ he0
    omega
  · obtain ⟨j,hj⟩ : ∃ j,(G.coeff G.natDegree).coeff j≠0:=by
      by_contra h; push Not at h
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hGpos)) (Polynomial.ext h)
    obtain ⟨k,hk⟩ : ∃ k,((G.coeff G.natDegree).coeff j).coeff k≠0:=by
      by_contra h; push Not at h
      exact hj (Polynomial.ext h)
    have hmq:tri k j (e * G.natDegree)∈q.support:=by
      rw [MvPolynomial.mem_support_iff,hcoeffq]; exact hk
    have:=MvPolynomial.monomial_le_degreeOf 2 hmq
    simp only [tri_two] at this
    exact le_trans (Nat.le_mul_of_pos_right _ hGpos) this
  ·
    intro α β P hqP α' β' hα hβ
    set frob:L[X] →+* L[X]:=iterateFrobenius L[X] p κ
    have hfrob (x:L[X]):frob x=x ^ e:=rfl
    set cmp:L[X] →+* L[X]:=compRingHom (X ^ e)
    have hRfrob:frob (MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R) =
        trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) G:=by
      rw [← trivEval_trivEquiv,hRt]
      have:frob.comp ((trivEval X (C α' + C β' * X) (P.comp (X ^ e))).comp Ψ.toRingHom) =
          trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e):=by
        refine nested_ringHom_ext (fun c ↦ ?_) ?_ ?_ ?_
        · simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,Ψ,
            mapEquiv_apply,map_C,trivEval,coe_eval₂RingHom,eval₂_C,hfrob]
          rw [← C_pow,show σ c ^ e=c from (iterateFrobeniusEquiv L p κ).apply_symm_apply c]
        · simp only [trivEval,RingEquiv.toRingHom_eq_coe,RingHom.coe_comp,coe_eval₂RingHom,
            RingHom.coe_coe,Function.comp_apply,mapEquiv_apply,map_C,map_X,eval₂_C,eval₂_X,
            hfrob,Ψ]
        · simp only [trivEval,he,RingEquiv.toRingHom_eq_coe,RingHom.coe_comp,coe_eval₂RingHom,
            RingHom.coe_coe,Function.comp_apply,mapEquiv_apply,map_C,map_X,eval₂_C,eval₂_X,
            hfrob,add_pow_char_pow,← C_pow,hα,mul_pow,hβ,Ψ]
        · simp only [trivEval,RingEquiv.toRingHom_eq_coe,RingHom.coe_comp,coe_eval₂RingHom,
            RingHom.coe_coe,Function.comp_apply,mapEquiv_apply,map_X,eval₂_X,hfrob,Ψ]
      exact congrArg (fun φ:L[X][X][X] →+* L[X] ↦ φ G) this
    have hqfrob:cmp (MvPolynomial.aeval ![X,C α + C β * X,P] q) =
        trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) G:=by
      rw [← trivEval_trivEquiv,← hA,← hGA,trivEval_expand,map_trivEval cmp
        (fun c ↦ by simp only [coe_compRingHom,C_comp,cmp])]
      simp only [coe_compRingHom,X_comp,add_comp,C_comp,mul_comp,pow_comp,cmp]
    rw [hqP,map_zero,← hRfrob,hfrob] at hqfrob
    exact pow_eq_zero_iff he0.ne' |>.mp hqfrob.symm
end
end LeanVM.Protocol.Whir.AffineCombiner
end

-- Lvm6AffExcluded.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- Vendored for lvm2 (WP AC-THM) from leanEthereum/leanVM
-- `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerExcluded.lean` @ f5f3672 (Apache License 2.0, see
-- `LICENSE-leanVM`). Changed: module system stripped (`module`, `public import`, `@[expose] public section`); imports
-- renamed `AffineCombiner*` -> `Lvm6Aff*`; nothing else.
/-
  LeanVM.Protocol.ToArkLib.Whir.AffineCombinerExcluded
  [CWYZ26], Lemma 4.3, the excluded pairs of one factor: at most `h (h - 1)` lines carry a
  common root of `R` and `∂_Z R`. Candidate for ArkLib.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner
open Finset Polynomial
section
variable {L:Type*} [Field L]
theorem add_natDegree_coeff_le (R:MvPolynomial (Fin 3) L) (i:ℕ)
    (hi:(trivEquiv L R).coeff i≠0) :
    i + ((trivEquiv L R).coeff i).natDegree≤yzDeg R:=by
  set j:=((trivEquiv L R).coeff i).natDegree
  obtain ⟨k,hk⟩ : ∃ k,(((trivEquiv L R).coeff i).coeff j).coeff k≠0:=by
    by_contra h; push Not at h
    exact (leadingCoeff_ne_zero.mpr hi) (Polynomial.ext h)
  have hmem:tri k j i∈R.support:=by
    rw [MvPolynomial.mem_support_iff,← coeff_trivEquiv]; simpa using hk
  have:=le_yzDeg hmem
  simp only [tri_one,tri_two] at this
  omega
open Classical in
theorem card_excludedLines_le {F:Type*} [Field F] [Fintype F] [Algebra F L]
    (R:MvPolynomial (Fin 3) L) (hR:Irreducible R) (hd:MvPolynomial.pderiv 2 R≠0)
    (e:ℕ) :
    (univ.filter fun ab:F × F ↦ ∃ (P:L[X]) (α' β':L),
      α' ^ e=algebraMap F L ab.1∧β' ^ e=algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R=0 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)]
        (MvPolynomial.pderiv 2 R)=0).card≤yzDeg R * (yzDeg R - 1):=by
  classical
  set Rt:=trivEquiv L R with hRt
  set b:=Rt.natDegree
  set h:=yzDeg R
  have hirr:Irreducible Rt:=(MulEquiv.irreducible_iff (trivEquiv L).toMulEquiv).mpr hR
  have hder:derivative Rt≠0:=by
    rw [hRt,← trivEquiv_pderiv]
    exact (map_ne_zero_iff _ (trivEquiv L).injective).mpr hd
  have hb:b≠0:=fun h0 ↦ hder (derivative_of_natDegree_zero h0)
  have hRt0:Rt≠0:=fun h0 ↦ hder (by rw [h0,derivative_zero])
  have hbh:b≤h:=by
    have:=add_natDegree_coeff_le R b (leadingCoeff_ne_zero.mpr hRt0)
    omega
  have htri : ∀ i≤b,i + (Rt.coeff i).natDegree≤h:=by
    intro i hi
    by_cases hc:Rt.coeff i=0
    · rw [hc,natDegree_zero]; omega
    · exact add_natDegree_coeff_le R i hc
  set Res:=resultant Rt (derivative Rt) b (b - 1)
  have hRes:Res≠0:=resultant_derivative_ne_zero_of_irreducible Rt hirr hder
  have hResdeg:Res.natDegree≤h * (h - 1):=by
    refine (natDegree_resultant_derivative_padded_le_of_coeff_add_le Rt b h htri).trans ?_
    have hb1:1≤b:=Nat.one_le_iff_ne_zero.mpr hb
    rw [Nat.sub_le_iff_le_add]
    zify [(by omega:1≤2 * b),(by omega:1≤h)]
    linear_combination sq_nonneg ((h:ℤ) - b)
  set S:=univ.filter fun ab:F × F ↦ ∃ (P:L[X]) (α' β':L),
    α' ^ e=algebraMap F L ab.1∧β' ^ e=algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R=0 ∧
    MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] (MvPolynomial.pderiv 2 R)=0
  have hex : ∀ ab∈S,∃ (P:L[X]) (α' β':L),
      α' ^ e=algebraMap F L ab.1∧β' ^ e=algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)] R=0 ∧
      MvPolynomial.aeval ![X,C α' + C β' * X,P.comp (X ^ e)]
        (MvPolynomial.pderiv 2 R)=0:=fun ab hab ↦ (mem_filter.mp hab).2
  choose! P α' β' hα hβ h1 h2 using hex
  let line:F × F→ L[X]:=fun ab ↦ C (α' ab) + C (β' ab) * X
  have hroot : ∀ ab∈S,line ab∈Res.roots.toFinset:=by
    intro ab hab
    rw [Multiset.mem_toFinset,mem_roots hRes,IsRoot.def,← coe_evalRingHom]
    refine map_resultant_eq_zero_of_common_root (evalRingHom (line ab)) Rt (derivative Rt)
      le_rfl (natDegree_derivative_le Rt) (Or.inl hb) ((P ab).comp (X ^ e)) ?_ ?_
    · rw [← trivEval_X_eq,hRt,trivEval_trivEquiv]; exact h1 ab hab
    · rw [← trivEval_X_eq,hRt,← trivEquiv_pderiv,trivEval_trivEquiv]; exact h2 ab hab
  have hinj:Set.InjOn line S:=by
    intro ab hab ab' hab' heq
    have c0:=congrArg (AddMonoidAlgebra.coeff · 0) heq
    have c1:=congrArg (AddMonoidAlgebra.coeff · 1) heq
    simp only [line,coeff_add,coeff_C_mul,coeff_X_zero,coeff_X_one,
      mul_zero,add_zero,mul_one,coeff_C,one_ne_zero,↓reduceIte,zero_add] at c0 c1
    refine Prod.ext ((algebraMap F L).injective ?_) ((algebraMap F L).injective ?_)
    · rw [← hα ab hab,← hα ab' hab',c0]
    · rw [← hβ ab hab,← hβ ab' hab',c1]
  calc S.card≤Res.roots.toFinset.card:=card_le_card_of_injOn line hroot hinj
    _≤Res.roots.card:=Multiset.toFinset_card_le _
    _≤Res.natDegree:=card_roots' Res
    _≤h * (h - 1):=hResdeg
end
end LeanVM.Protocol.Whir.AffineCombiner
end
