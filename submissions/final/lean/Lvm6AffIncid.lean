import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

-- Lvm6AffHF.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- New for lvm2 (WP AC-THM, AC-THM-INC-A). Affine Hilbert functions over a field, by linear algebra
-- only (no Hilbert polynomials), for `Lvm6AffIncidSat`. Generic in the variables `σ`.



namespace LeanVM.Protocol.Whir.AffineCombiner.HF
open MvPolynomial Module
variable {σ K:Type*} [Field K]
noncomputable def low (I:Ideal (MvPolynomial σ K)) (s:ℕ):Submodule K (MvPolynomial σ K) :=
  I.restrictScalars K ⊓ restrictTotalDegree σ K s
theorem mem_low {I:Ideal (MvPolynomial σ K)} {s:ℕ} {p:MvPolynomial σ K} :
    p∈low I s↔p∈I∧p.totalDegree≤s:=by
  rw [low,Submodule.mem_inf,Submodule.restrictScalars_mem,mem_restrictTotalDegree]
theorem low_le (I:Ideal (MvPolynomial σ K)) (s:ℕ):low I s≤restrictTotalDegree σ K s :=
  inf_le_right
def sat {R:Type*} [CommSemiring R] (I:Ideal R) (f:R):Ideal R where
  carrier:={y | ∃ N:ℕ,f ^ N * y∈I}
  add_mem':=by
    rintro x y ⟨N,hN⟩ ⟨M,hM⟩
    refine ⟨N + M,?_⟩
    rw [pow_add,mul_add,mul_comm (f ^ N),mul_assoc,mul_assoc]
    exact I.add_mem (I.mul_mem_left _ hN) (by rw [mul_left_comm]; exact I.mul_mem_left _ hM)
  zero_mem':=⟨0,by rw [mul_zero]; exact I.zero_mem⟩
  smul_mem':=by
    rintro c y ⟨N,hN⟩
    exact ⟨N,by rw [smul_eq_mul,mul_left_comm]; exact I.mul_mem_left c hN⟩
theorem mem_sat {R:Type*} [CommSemiring R] {I:Ideal R} {f y:R} :
    y∈sat I f ↔ ∃ N:ℕ,f ^ N * y∈I :=
  Iff.rfl
theorem exists_indicator (S:Finset (σ→K)) {p:σ→K} (hp:p∈S) :
    ∃ f:MvPolynomial σ K,f.totalDegree≤S.card - 1∧eval p f=1 ∧
      ∀ q∈S,q≠p→eval q f=0:=by
  classical
  have hne : ∀ q∈S.erase p,∃ i,p i≠q i:=fun q hq =>
    Function.ne_iff.mp (Finset.ne_of_mem_erase hq).symm
  choose i hi using hne
  refine ⟨∏ q∈(S.erase p).attach,
    C (p (i q.1 q.2) - q.1 (i q.1 q.2))⁻¹ * (X (i q.1 q.2) - C (q.1 (i q.1 q.2))),?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    rw [← Finset.card_erase_of_mem hp,← Finset.card_attach]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans (by rw [smul_eq_mul,mul_one])
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  · rw [eval_prod]
    refine Finset.prod_eq_one fun q _ => ?_
    rw [eval_mul,eval_C,eval_sub,eval_X,eval_C]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (hi q.1 q.2))
  · intro q hq hqp
    rw [eval_prod]
    refine Finset.prod_eq_zero (i:=⟨q,Finset.mem_erase.mpr ⟨hqp,hq⟩⟩) (Finset.mem_attach _ _) ?_
    simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero]
theorem mulLeft_injective {G:MvPolynomial σ K} (hG:G≠0) :
    Function.Injective (LinearMap.mulLeft K G) :=
  fun _ _ h => mul_left_cancel₀ hG h
theorem low_span_singleton {r:MvPolynomial σ K} (hr:r≠0) {t:ℕ} (ht:r.totalDegree≤t) :
    low (Ideal.span {r}) t =
      (restrictTotalDegree σ K (t - r.totalDegree)).map (LinearMap.mulLeft K r):=by
  ext x
  rw [mem_low,Ideal.mem_span_singleton',Submodule.mem_map]
  constructor
  · rintro ⟨⟨y,rfl⟩,hx⟩
    refine ⟨y,(mem_restrictTotalDegree _ _ _).2 ?_,mul_comm _ _⟩
    rcases eq_or_ne y 0 with rfl | hy
    · rw [totalDegree_zero]; exact Nat.zero_le _
    · rw [totalDegree_mul_of_isDomain hy hr] at hx; exact Nat.le_sub_of_add_le hx
  · rintro ⟨y,hy,rfl⟩
    rw [mem_restrictTotalDegree] at hy
    exact ⟨⟨y,mul_comm _ _⟩,
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left hy _).trans (Nat.add_sub_of_le ht).le)⟩
theorem finrank_low_span_singleton {r:MvPolynomial σ K} (hr:r≠0) {t:ℕ}
    (ht:r.totalDegree≤t) :
    finrank K (low (Ideal.span {r}) t) =
      finrank K (restrictTotalDegree σ K (t - r.totalDegree)):=by
  rw [low_span_singleton hr ht]
  exact (Submodule.equivMapOfInjective _ (mulLeft_injective hr) _).finrank_eq.symm
variable [Finite σ]
instance (I:Ideal (MvPolynomial σ K)) (s:ℕ):FiniteDimensional K (low I s) :=
  Submodule.finiteDimensional_of_le (low_le I s)
theorem finrank_low_le (I:Ideal (MvPolynomial σ K)) (s:ℕ) :
    finrank K (low I s)≤finrank K (restrictTotalDegree σ K s) :=
  Submodule.finrank_mono (low_le I s)
theorem finrank_low_mono {I J:Ideal (MvPolynomial σ K)} (h:I≤J) (s:ℕ) :
    finrank K (low I s)≤finrank K (low J s) :=
  Submodule.finrank_mono fun _ hx => mem_low.2 ⟨h (mem_low.1 hx).1,(mem_low.1 hx).2⟩
theorem card_add_finrank_low_le (I:Ideal (MvPolynomial σ K)) (S:Finset (σ→K))
    (hS : ∀ x∈S,∀ y∈I,eval x y=0) {s:ℕ} (hs:S.card≤s + 1) :
    S.card + finrank K (low I s)≤finrank K (restrictTotalDegree σ K s):=by
  classical
  let ev:restrictTotalDegree σ K s →ₗ[K] (S→K) :=
    { toFun:=fun f x => eval x.1 f.1
      map_add':=fun f g => funext fun x => by
        rw [Submodule.coe_add,eval_add,Pi.add_apply]
      map_smul':=fun c f => funext fun x => by
        rw [Submodule.coe_smul,smul_eval,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_comm] }
  have hsurj:LinearMap.range ev = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ?_
    have hind : ∀ x:S,∃ f∈restrictTotalDegree σ K s,
        eval x.1 f=1 ∧ ∀ y:S,y≠x→eval y.1 f=0:=by
      intro x
      obtain ⟨f,hdeg,h1,h0⟩:=exists_indicator S x.2
      exact ⟨f,(mem_restrictTotalDegree _ _ _).2 (hdeg.trans (Nat.sub_le_iff_le_add.2 hs)),h1,
        fun y hy => h0 y.1 y.2 fun e => hy (Subtype.ext e)⟩
    choose f hf hf1 hf0 using hind
    refine ⟨∑ x,c x • ⟨f x,hf x⟩,funext fun y => ?_⟩
    change eval y.1 (↑(∑ x,c x • (⟨f x,hf x⟩:restrictTotalDegree σ K s)))=c y
    rw [Submodule.coe_sum,eval_sum,Finset.sum_eq_single y]
    · rw [Submodule.coe_smul,smul_eval,hf1,mul_one]
    · intro x _ hxy
      rw [Submodule.coe_smul,smul_eval,hf0 x y (Ne.symm hxy),mul_zero]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hker:Submodule.comap (restrictTotalDegree σ K s).subtype (low I s)≤LinearMap.ker ev :=
    fun f hf => funext fun x => hS x.1 x.2 f.1 (mem_low.1 hf).1
  have h1:=LinearMap.finrank_range_add_finrank_ker ev
  rw [hsurj,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h1
  have h2:=Submodule.finrank_mono hker
  rw [(Submodule.comapSubtypeEquivOfLe (low_le I s)).finrank_eq] at h2
  exact (Nat.add_le_add_left h2 _).trans h1.le
theorem finrank_low_sup_span (I:Ideal (MvPolynomial σ K)) {G:MvPolynomial σ K} (hG:G≠0)
    {b s:ℕ} (hb:G.totalDegree≤b) (hbs:b≤s) (hreg : ∀ y,G * y∈I→y∈I) :
    finrank K (low I s) + finrank K (restrictTotalDegree σ K (s - b)) ≤
      finrank K (low (I ⊔ Ideal.span {G}) s) + finrank K (low I (s - b)):=by
  let m:=LinearMap.mulLeft K G
  have hB:(restrictTotalDegree σ K (s - b)).map m≤restrictTotalDegree σ K s:=by
    rintro _ ⟨y,hy,rfl⟩
    rw [SetLike.mem_coe,mem_restrictTotalDegree] at hy
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hb hy).trans (Nat.add_sub_of_le hbs).le)
  have:FiniteDimensional K ((restrictTotalDegree σ K (s - b)).map m) :=
    Submodule.finiteDimensional_of_le hB
  have hsup:low I s ⊔ (restrictTotalDegree σ K (s - b)).map m≤low (I ⊔ Ideal.span {G}) s:=by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · exact mem_low.2 ⟨Ideal.mem_sup_left (mem_low.1 hx).1,(mem_low.1 hx).2⟩
    · exact mem_low.2 ⟨by
        obtain ⟨y,-,rfl⟩:=hx
        exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self G)),
        (mem_restrictTotalDegree _ _ _).1 (hB hx)⟩
  have hinf:low I s ⊓ (restrictTotalDegree σ K (s - b)).map m≤(low I (s - b)).map m:=by
    rintro x ⟨hxA,y,hy,rfl⟩
    exact ⟨y,mem_low.2 ⟨hreg y (mem_low.1 hxA).1,(mem_restrictTotalDegree _ _ _).1 hy⟩,rfl⟩
  have e1 :=
    Submodule.finrank_sup_add_finrank_inf_eq (low I s) ((restrictTotalDegree σ K (s - b)).map m)
  have e2:=(Submodule.equivMapOfInjective m (mulLeft_injective hG) (restrictTotalDegree σ K (s - b))).finrank_eq
  have e3:=(Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le m (low I (s - b)))
  have e4:=Submodule.finrank_mono hsup
  rw [e2,← e1]
  exact Nat.add_le_add e4 e3
theorem card_le_of_hilbert {n c b' s₁:ℕ} (D dJ dJ':ℕ→ℕ) (hJ : ∀ s,dJ s≤D s)
    (hreg : ∀ s,b'≤s→dJ s + D (s - b')≤dJ' s + dJ (s - b'))
    (hlin : ∀ s,s₁≤s→D s≤dJ s + c * (s + 2))
    (hpts : ∀ s,n≤s + 1→n + dJ' s≤D s):n≤c * b':=by
  refine Nat.le_of_not_lt fun hn => ?_
  have key : ∀ t,t * (c * b' + 1) + dJ (n + s₁ + t * b')≤D (n + s₁ + t * b'):=by
    intro t
    induction t with
    | zero => rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero]; exact hJ _
    | succ t ih =>
      have hu:n≤n + s₁ + t * b':=Nat.le_add_right_of_le (Nat.le_add_right n s₁)
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc (n + s₁) (t * b') b']
      generalize n + s₁ + t * b'=u at ih hu ⊢
      have h1:=hreg (u + b') (Nat.le_add_left b' u)
      rw [Nat.add_sub_cancel] at h1
      have h2:=hpts (u + b') (Nat.le_succ_of_le (Nat.le_add_right_of_le hu))
      have h3:t * (c * b' + 1) + dJ (u + b')≤dJ' (u + b') :=
        Nat.le_of_add_le_add_right (b:=dJ u) <|
          ((Nat.add_right_comm _ _ _).trans (Nat.add_comm _ _)).trans_le
            ((Nat.add_le_add_left ih _).trans h1)
      exact ((congrArg (· + dJ (u + b')) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _)).trans_le
        ((Nat.add_le_add (Nat.succ_le_of_lt hn) h3).trans h2)
  have h1:=key (c * (n + s₁ + 2) + 1)
  have h2:=hlin (n + s₁ + (c * (n + s₁ + 2) + 1) * b')
    (Nat.le_add_right_of_le (Nat.le_add_left s₁ n))
  have e1:(c * (n + s₁ + 2) + 1) * (c * b' + 1) =
      c * b' * (c * (n + s₁ + 2) + 1) + (c * (n + s₁ + 2) + 1):=by ring
  have e2:c * (n + s₁ + (c * (n + s₁ + 2) + 1) * b' + 2) =
      c * b' * (c * (n + s₁ + 2) + 1) + c * (n + s₁ + 2):=by ring
  rw [e1] at h1
  rw [e2] at h2
  have h:=h1.trans h2
  generalize c * b' * (c * (n + s₁ + 2) + 1)=X at h
  generalize c * (n + s₁ + 2)=Y at h
  exact Nat.not_succ_le_self Y
    (Nat.le_of_add_le_add_left (Nat.le_of_add_le_add_right (h.trans_eq (Nat.add_comm _ _))))
end LeanVM.Protocol.Whir.AffineCombiner.HF
end

-- Lvm6AffIncidIso.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- New for lvm2 (WP AC-THM). STATEMENT FROZEN 2026-11-13; proved [AC-THM-INC-B].
-- Not imported by any submission root until the integration roll. Part of the bespoke replacement for
-- ArkLib's incidence count; see `Lvm6AffIncid` and docs/lvm2/stages/AC-THM.md §2.





namespace LeanVM.Protocol.Whir.AffineCombiner.Incid
open MvPolynomial Finset
variable {K:Type*} [Field K]
section Jet
variable {σ:Type*} {R:Type*} [CommRing R] [Algebra K R]
theorem aeval_sub_algebraMap_mem (I:Ideal R) (x:σ→K) (f:σ→R)
    (hf : ∀ j,f j - algebraMap K R (x j)∈I) (q:MvPolynomial σ K) :
    aeval f q - algebraMap K R (eval x q)∈I:=by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C,eval_C,sub_self,zero_mem]
  | add p q hp hq =>
    have h:=add_mem hp hq
    simp only [map_add]
    convert h using 1
    ring
  | mul_X p j hp =>
    have h:=add_mem (Ideal.mul_mem_right (f j) _ hp)
      (Ideal.mul_mem_left _ (algebraMap K R (eval x p)) (hf j))
    simp only [map_mul,aeval_X,eval_X]
    convert h using 1
    ring
variable [DecidableEq σ]
theorem aeval_update_add (p:MvPolynomial σ K) (f:σ→R) (i:σ) (δ:R) :
    ∃ q:R,aeval (Function.update f i (f i + δ)) p =
      aeval f p + δ * aeval f (pderiv i p) + δ ^ 2 * q:=by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp only [aeval_C,pderiv_C,map_zero]; ring⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩:=hp
    obtain ⟨b,hb⟩:=hq
    exact ⟨a + b,by simp only [map_add,ha,hb]; ring⟩
  | mul_X p j hp =>
    obtain ⟨a,ha⟩:=hp
    by_cases hj:j=i
    · subst hj
      refine ⟨aeval f (pderiv j p) + a * f j + a * δ,?_⟩
      simp only [map_mul,map_add,aeval_X,Function.update_self,pderiv_mul,pderiv_X,
        Pi.single_eq_same,map_one,ha]
      ring
    · refine ⟨a * f j,?_⟩
      simp only [map_mul,map_add,aeval_X,Function.update_of_ne hj,pderiv_mul,pderiv_X,
        Pi.single_eq_of_ne hj,map_zero,ha]
      ring
theorem exists_jet (I:Ideal R) (x:σ→K) (f:σ→R)
    (hf : ∀ j,f j - algebraMap K R (x j)∈I) (p:MvPolynomial σ K) (i:σ)
    (hp:eval x p=0) (hd:eval x (pderiv i p)≠0) (n:ℕ) :
    ∃ ζ,ζ - f i∈I∧aeval (Function.update f i ζ) p∈I ^ (n + 1):=by
  induction n with
  | zero =>
    refine ⟨f i,by simp only [sub_self,zero_mem],?_⟩
    rw [Function.update_eq_self,zero_add,pow_one]
    simpa only [hp,map_zero,sub_zero] using aeval_sub_algebraMap_mem I x f hf p
  | succ n ih =>
    obtain ⟨ζ,hζ,hρ⟩:=ih
    set f':=Function.update f i ζ with hf'def
    have hf' : ∀ j,f' j - algebraMap K R (x j)∈I:=by
      intro j
      by_cases hj:j=i
      · subst hj
        have h:=add_mem hζ (hf j)
        rw [sub_add_sub_cancel] at h
        simpa only [f',Function.update_self] using h
      · simpa only [f',Function.update_of_ne hj] using hf j
    set ρ:=aeval f' p with hρdef
    set c:=algebraMap K R (eval x (pderiv i p))⁻¹ with hcdef
    set d:=aeval f' (pderiv i p) with hddef
    obtain ⟨q,hq⟩:=aeval_update_add p f' i (-(c * ρ))
    have hρI:ρ∈I:=Ideal.pow_le_self (Nat.succ_ne_zero n) hρ
    refine ⟨ζ + -(c * ρ),?_,?_⟩
    · have h:=add_mem hζ (neg_mem (Ideal.mul_mem_left I c hρI))
      convert h using 1
      ring
    · have hupd:Function.update f i (ζ + -(c * ρ))=Function.update f' i (f' i + -(c * ρ)):=by
        simp only [f',Function.update_idem,Function.update_self]
      rw [hupd,hq]
      have hcd:1 - c * d∈I:=by
        have h1:=Ideal.mul_mem_left I (-c) (aeval_sub_algebraMap_mem I x f' hf' (pderiv i p))
        have h2:c * algebraMap K R (eval x (pderiv i p))=1:=by
          rw [hcdef,← map_mul,inv_mul_cancel₀ hd,map_one]
        convert h1 using 1
        linear_combination -h2
      have h:=add_mem (Ideal.mul_mem_mul hρ hcd)
        (Ideal.mul_mem_mul hρ (Ideal.mul_mem_right (c ^ 2 * q) I hρI))
      rw [← pow_succ] at h
      convert h using 1
      ring
end Jet
theorem coeff_zero_eq_mul_of_X_pow_dvd {D:Type*} [CommRing D] [IsDomain D]
    {u b g:Polynomial D} {N:ℕ} (hg:g.coeff 0≠0)
    (h:Polynomial.X ^ (N + 1)∣Polynomial.X ^ N * u - b * g) :
    ∃ e:D,u.coeff 0=e * g.coeff 0:=by
  have hc:=Polynomial.X_pow_dvd_iff.mp h
  have key : ∀ k≤N,Polynomial.X ^ k∣b:=by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero]; exact one_dvd b
    | succ k ih =>
      intro hk
      obtain ⟨b',hb'⟩:=ih (by omega)
      have hk':=hc k (by omega)
      rw [hb',Polynomial.coeff_sub,Polynomial.coeff_X_pow_mul',ite_eq_right (by omega),
        mul_assoc,Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
        Polynomial.mul_coeff_zero,zero_sub,neg_eq_zero] at hk'
      have h0:b'.coeff 0=0:=(mul_eq_zero.mp hk').resolve_right hg
      rw [hb',pow_succ]
      exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.mpr h0)
  obtain ⟨b',hb'⟩:=key N le_rfl
  have hN:=hc N (by omega)
  rw [hb',mul_assoc,← mul_sub,Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    Polynomial.coeff_sub,Polynomial.mul_coeff_zero,sub_eq_zero] at hN
  exact ⟨b'.coeff 0,hN⟩
theorem map_aeval_of_algebraMap {σ:Type*} {A B:Type*} [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (π:A →+* B) (hπ : ∀ a:K,π (algebraMap K A a)=algebraMap K B a)
    (g:σ→A) (q:MvPolynomial σ K):π (aeval g q)=aeval (fun i ↦ π (g i)) q:=by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C,hπ]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,hp,aeval_X]
theorem aeval_eq_of_vfree {A:Type*} [CommRing A] [Algebra K A] {p:MvPolynomial (Fin 3) K}
    (hV : ∀ m∈p.support,m 1=0) {g g':Fin 3→A} (h : ∀ i,i≠1→g i=g' i) :
    aeval g p=aeval g' p:=by
  rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom]
  refine eval₂Hom_congr' rfl (fun i hi _ ↦ h i ?_) rfl
  rintro rfl
  obtain ⟨m,hm,him⟩:=(mem_vars_iff_mem_support 1).mp hi
  exact Finsupp.mem_support_iff.mp him (hV m hm)
theorem exists_ne_of_isolated [IsAlgClosed K] (r G H:MvPolynomial (Fin 3) K)
    (hV : ∀ m∈r.support,m 1=0) (x:Fin 3→K) (hr:eval x r=0)
    (hrZ:eval x (pderiv 2 r)≠0) (hG:eval x G=0) (hH:eval x H≠0) :
    ∃ y:Fin 3→K,y≠x∧eval y r=0∧eval y G=0∧eval y H≠0:=by
  by_contra hne
  push Not at hne
  have hnull : ∀ j:Fin 3,∃ N:ℕ,((X j - C (x j)) * H) ^ N∈Ideal.span {r,G}:=by
    intro j
    have hmem:(X j - C (x j)) * H∈vanishingIdeal K (zeroLocus K (Ideal.span {r,G})):=by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [mem_zeroLocus_iff] at hy
      have hyr:=hy r (Ideal.subset_span (Set.mem_insert r {G}))
      have hyG:=hy G (Ideal.subset_span (Set.mem_insert_of_mem r rfl))
      rw [aeval_eq_eval] at hyr hyG ⊢
      by_cases hyx:y=x
      · subst hyx
        simp only [map_mul,map_sub,eval_X,eval_C,sub_self,zero_mul]
      · simp only [map_mul,hne y hyx hyr hyG,mul_zero]
    rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
    exact Ideal.mem_radical_iff.mp hmem
  obtain ⟨N,hN⟩:=hnull 0
  obtain ⟨N',hN'⟩:=hnull 1
  obtain ⟨c,d,hcd⟩:=Ideal.mem_span_pair.mp hN
  obtain ⟨c',d',hcd'⟩:=Ideal.mem_span_pair.mp hN'
  let f:Fin 3→Polynomial (Polynomial K) :=
    ![Polynomial.C (Polynomial.C (x 0)) + Polynomial.X,Polynomial.C (Polynomial.C (x 1)),
      Polynomial.C (Polynomial.C (x 2))]
  have hf : ∀ j,f j - algebraMap K _ (x j) ∈
      Ideal.span {(Polynomial.X:Polynomial (Polynomial K))}:=by
    intro j
    fin_cases j <;> simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Polynomial.algebraMap_apply,
      Polynomial.algebraMap_eq,add_sub_cancel_left,sub_self,Submodule.mem_span_singleton_self,
      zero_mem,f]
  obtain ⟨ζ,hζ,hjet⟩:=exists_jet _ x f hf r 2 hr hrZ N
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hjet
  have hζ0:ζ.coeff 0=Polynomial.C (x 2):=by
    have:=(Polynomial.X_dvd_iff (R:=Polynomial K)).mp (Ideal.mem_span_singleton.mp hζ)
    simpa only [Fin.isValue,Matrix.cons_val,Polynomial.coeff_sub,Polynomial.coeff_C_zero,
      sub_eq_zero,f] using this
  let φ:MvPolynomial (Fin 3) K →ₐ[K] Polynomial (Polynomial K) :=
    aeval ![Polynomial.C (Polynomial.C (x 0)) + Polynomial.X,
      Polynomial.C (Polynomial.C (x 1) + Polynomial.X),ζ]
  let ψ:MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    aeval ![Polynomial.C (x 0),Polynomial.C (x 1) + Polynomial.X,Polynomial.C (x 2)]
  have hφψ : ∀ q,(φ q).coeff 0=ψ q:=by
    intro q
    have h:=map_aeval_of_algebraMap (K:=K) Polynomial.constantCoeff
      (fun a ↦ by simp only [Polynomial.algebraMap_apply,Polynomial.algebraMap_eq,
        Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero])
      (![Polynomial.C (Polynomial.C (x 0)) + Polynomial.X,
        Polynomial.C (Polynomial.C (x 1) + Polynomial.X),ζ]:Fin 3→Polynomial (Polynomial K)) q
    rw [← Polynomial.constantCoeff_apply]
    refine h.trans (congrArg (aeval · q) ?_)
    funext i
    fin_cases i <;> simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,map_add,
      Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero,Polynomial.coeff_X_zero,add_zero,
      hζ0]
  have hψx : ∀ q,(ψ q).eval 0=eval x q:=by
    intro q
    have h:=map_aeval_of_algebraMap (K:=K) (Polynomial.evalRingHom 0)
      (fun a ↦ by simp only [Polynomial.algebraMap_eq,Polynomial.coe_evalRingHom,
        Polynomial.eval_C,Algebra.algebraMap_self,RingHom.id_apply])
      (![Polynomial.C (x 0),Polynomial.C (x 1) + Polynomial.X,
        Polynomial.C (x 2)]:Fin 3→Polynomial K) q
    rw [← Polynomial.coe_evalRingHom,h,aeval_eq_eval]
    refine congrArg (fun v ↦ eval v q) (funext fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Polynomial.coe_evalRingHom,
      Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,add_zero]
  have hφr:Polynomial.X ^ (N + 1)∣φ r:=by
    have h:φ r=aeval (Function.update f 2 ζ) r:=by
      refine aeval_eq_of_vfree hV (fun i hi ↦ ?_)
      fin_cases i
      · simp only [Fin.isValue,Fin.zero_eta,Matrix.cons_val_zero,ne_eq,Fin.reduceEq,
          not_false_eq_true,Function.update_of_ne,f]
      · exact absurd rfl hi
      · simp only [Fin.isValue,Fin.reduceFinMk,Matrix.cons_val,Function.update_self]
    rw [h]
    exact hjet
  have hψr:ψ r=0:=by
    rw [← hφψ]
    exact Polynomial.X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero N)).trans hφr)
  have hψH:ψ H≠0:=fun h ↦ hH (by rw [← hψx,h,Polynomial.eval_zero])
  have hψG:ψ G≠0:=by
    intro h0
    have hX:ψ (X 1 - C (x 1))=Polynomial.X:=by
      simp only [Fin.isValue,map_sub,aeval_X,Matrix.cons_val_one,Matrix.cons_val_zero,algHom_C,
        Polynomial.algebraMap_eq,add_sub_cancel_left,ψ]
    have h:=congrArg ψ hcd'
    rw [map_add,map_mul,map_mul,hψr,h0,mul_zero,mul_zero,add_zero,map_pow,map_mul,
      hX] at h
    exact pow_ne_zero N' (mul_ne_zero Polynomial.X_ne_zero hψH) h.symm
  have hX0:φ (X 0 - C (x 0))=Polynomial.X:=by
    simp only [Fin.isValue,map_add,map_sub,aeval_X,Matrix.cons_val_zero,algHom_C,
      Polynomial.algebraMap_apply,Polynomial.algebraMap_eq,add_sub_cancel_left,φ]
  have hdiv:Polynomial.X ^ (N + 1)∣Polynomial.X ^ N * (φ H) ^ N - φ d * φ G:=by
    have h:=congrArg φ hcd
    rw [map_add,map_mul,map_mul,map_pow,map_mul,hX0,mul_pow] at h
    rw [← h,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right hφr _
  obtain ⟨e,he⟩:=coeff_zero_eq_mul_of_X_pow_dvd (by rw [hφψ]; exact hψG) hdiv
  rw [← map_pow,hφψ,hφψ] at he
  have h:=congrArg (Polynomial.eval 0) he
  rw [hψx,Polynomial.eval_mul,hψx,hG,mul_zero,map_pow] at h
  exact pow_ne_zero N hH h
end LeanVM.Protocol.Whir.AffineCombiner.Incid
end

-- Lvm6AffIncidSat.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- New for lvm2 (WP AC-THM). STATEMENT FROZEN 2026-11-13; proved [AC-THM-INC-A] with `Lvm6AffHF`.
-- Not imported by any submission root until the integration roll. Part of the bespoke replacement for
-- ArkLib's incidence count; see `Lvm6AffIncid` and docs/lvm2/stages/AC-THM.md §2.







namespace LeanVM.Protocol.Whir.AffineCombiner.Incid
open MvPolynomial Finset
variable {K:Type*} [Field K]
theorem six_mul_finrank_restrictTotalDegree (t:ℕ) :
    6 * Module.finrank K (restrictTotalDegree (Fin 3) K t)=(t + 1) * (t + 2) * (t + 3):=by
  classical
  have hcard:Module.finrank K (restrictTotalDegree (Fin 3) K t) =
      Nat.card {n:Fin 3 →₀ ℕ | (n.sum fun _ e => e)≤t} :=
    Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
  have hset:{n:Fin 3 →₀ ℕ | (n.sum fun _ e => e)≤t} =
      ↑((range (t + 1)).biUnion fun u => (univ:Finset (Fin 3)).finsuppAntidiag u):=by
    ext n
    simp only [Set.mem_ofPred_eq,coe_biUnion,coe_range,Set.mem_iUnion,Set.mem_Iio,mem_coe,
      mem_finsuppAntidiag,subset_univ,and_true,exists_prop,exists_eq_right',
      Finsupp.sum_fintype n (fun _ e => e) (fun _ => rfl),Nat.lt_succ_iff]
  have hsum:Module.finrank K (restrictTotalDegree (Fin 3) K t) =
      ∑ u∈range (t + 1),(u + 2).choose u:=by
    rw [hcard,hset,Nat.card_coe_set_eq,Set.ncard_coe_finset,card_biUnion]
    · refine sum_congr rfl fun u _ => ?_
      rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,Nat.add_comm 3 u]
      rfl
    · intro u _ v _ huv
      refine disjoint_left.2 fun f hu hv => huv ?_
      rw [mem_finsuppAntidiag] at hu hv
      exact hu.1.symm.trans hv.1
  rw [hsum]
  clear hcard hset hsum
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sum_range_succ,Nat.mul_add,ih,Nat.choose_symm_add]
    have h:=Nat.add_one_mul_choose_eq (t + 2) 1
    rw [Nat.choose_one_right] at h
    have h6:6 * (t + 1 + 2).choose 2=3 * ((t + 2 + 1) * (t + 2)):=by
      rw [h]; ring_nf
    rw [h6]
    ring
theorem finrank_restrictTotalDegree_second_diff {a b s:ℕ} (h:a + b≤s) :
    Module.finrank K (restrictTotalDegree (Fin 3) K s) +
        Module.finrank K (restrictTotalDegree (Fin 3) K (s - b - a)) ≤
      Module.finrank K (restrictTotalDegree (Fin 3) K (s - a)) +
        Module.finrank K (restrictTotalDegree (Fin 3) K (s - b)) + a * b * (s + 2):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  have e3:a + b + k - b=a + k:=by rw [Nat.add_right_comm,Nat.add_sub_cancel]
  have e1:a + b + k - b - a=k:=by rw [e3,Nat.add_sub_cancel_left]
  have e2:a + b + k - a=b + k:=by rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rw [e1,e2,e3]
  have h0:=six_mul_finrank_restrictTotalDegree (K:=K) (a + b + k)
  have h1:=six_mul_finrank_restrictTotalDegree (K:=K) k
  have h2:=six_mul_finrank_restrictTotalDegree (K:=K) (b + k)
  have h3:=six_mul_finrank_restrictTotalDegree (K:=K) (a + k)
  have key:(a + b + k + 1) * (a + b + k + 2) * (a + b + k + 3) + (k + 1) * (k + 2) * (k + 3) +
      3 * (a * b * (a + b))=(b + k + 1) * (b + k + 2) * (b + k + 3) +
      (a + k + 1) * (a + k + 2) * (a + k + 3) + 6 * (a * b * (a + b + k + 2)):=by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 5)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,h0,h1,h2,h3,← key]
  exact Nat.le_add_right _ _
theorem card_le_of_sat (r G G':MvPolynomial (Fin 3) K) (hr:Irreducible r) (hrG : ¬ r∣G)
    {a b b':ℕ} (ha:r.totalDegree≤a) (hb:G.totalDegree≤b) (hb':G'.totalDegree≤b')
    (S:Finset (Fin 3→K))
    (hS : ∀ x∈S,eval x G'=0 ∧
      ∀ y:MvPolynomial (Fin 3) K,(∃ N:ℕ,G' ^ N * y∈Ideal.span {r,G})→eval x y=0) :
    S.card≤a * b * b':=by
  classical
  by_cases hG'0:G'=0
  · have hS0:S = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have:=(hS x hx).2 1 ⟨1,by rw [hG'0,pow_one,zero_mul]; exact Ideal.zero_mem _⟩
      rw [RingHom.map_one] at this
      exact one_ne_zero this
    rw [hS0,card_empty]
    exact Nat.zero_le _
  have hr0:r≠0:=hr.ne_zero
  have hG0:G≠0:=fun h => hrG (h ▸ dvd_zero r)
  have hrp:Prime r:=hr.prime
  have hregG : ∀ y,G * y∈Ideal.span {r}→y∈Ideal.span {r}:=by
    intro y hy
    rw [Ideal.mem_span_singleton] at hy ⊢
    exact (hrp.dvd_or_dvd hy).resolve_left hrG
  have hregG' :
      ∀ y,G' * y∈HF.sat (Ideal.span {r,G}) G'→y∈HF.sat (Ideal.span {r,G}) G':=by
    rintro y ⟨N,hN⟩
    exact ⟨N + 1,by rw [pow_succ,mul_assoc]; exact hN⟩
  have hIJ:Ideal.span {r,G}≤HF.sat (Ideal.span {r,G}) G':=fun y hy =>
    ⟨0,by rw [pow_zero,one_mul]; exact hy⟩
  refine HF.card_le_of_hilbert (s₁:=r.totalDegree + b)
    (fun t => Module.finrank K (restrictTotalDegree (Fin 3) K t))
    (fun t => Module.finrank K (HF.low (HF.sat (Ideal.span {r,G}) G') t))
    (fun t => Module.finrank K (HF.low (HF.sat (Ideal.span {r,G}) G' ⊔ Ideal.span {G'}) t))
    (fun t => HF.finrank_low_le _ t)
    (fun t ht => HF.finrank_low_sup_span _ hG'0 hb' ht hregG') (fun s hs => ?_) (fun s hs => ?_)
  ·
    have h1:=HF.finrank_low_sup_span (Ideal.span {r}) hG0 hb (s:=s)
      ((Nat.le_add_left b _).trans hs) hregG
    rw [← Ideal.span_insert,
      HF.finrank_low_span_singleton hr0 (t:=s) ((Nat.le_add_right _ b).trans hs),
      HF.finrank_low_span_singleton hr0 (t:=s - b) (Nat.le_sub_of_add_le hs)] at h1
    have h2:=HF.finrank_low_mono hIJ s
    have h3:=finrank_restrictTotalDegree_second_diff (K:=K) (a:=r.totalDegree) (b:=b) hs
    have h4:r.totalDegree * b * (s + 2)≤a * b * (s + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    exact Nat.le_of_add_le_add_right (h3.trans ((Nat.add_le_add_right h1 _).trans
      ((Nat.add_le_add (Nat.add_le_add_right h2 _) h4).trans_eq (Nat.add_right_comm _ _ _))))
  ·
    refine HF.card_add_finrank_low_le _ S (fun x hx y hy => ?_) hs
    obtain ⟨y₁,hy₁,y₂,hy₂,rfl⟩:=Submodule.mem_sup.1 hy
    obtain ⟨c,rfl⟩:=Ideal.mem_span_singleton'.1 hy₂
    rw [eval_add,eval_mul,(hS x hx).1,mul_zero,add_zero]
    exact (hS x hx).2 y₁ hy₁
end LeanVM.Protocol.Whir.AffineCombiner.Incid
end

-- Lvm6AffIncid.lean
section
-- lvm6 (WP M1): taken from season 1's branch lvm2/AC-THM (858ab301), files LvmMcaAff* renamed Lvm6Aff*.
-- New for lvm2 (WP AC-THM). STATEMENT FROZEN 2026-11-13; proved [AC-THM-INC-B].
-- Not imported by any submission root until the integration roll.
-- Bespoke replacement for ArkLib's `MvPolynomial.card_le_of_agreement_off_excluded_of_hypersurface`
-- (`ArkLib/ToMathlib/RingTheory/Nullstellensatz/AgreementIncidence.lean`), which the vendored
-- `Lvm6AffFactorCount` (from leanEthereum/leanVM `AffineCombinerFactorCount`) used for the incidence
-- count of CWYZ26 Claim 4.8. ArkLib is not importable (AC-G0 §5), and vendoring its Hilbert-polynomial
-- closure costs 7.2 k lines and 50 non-precompiled Mathlib modules. Here the count is proved only in
-- the chart of CWYZ26 Claim 4.9: a surface `g(Y, Z) = 0` in `K³` (coordinates `Y, V, Z` = `0, 1, 2`)
-- that does not involve `V`, and cuts of bounded degree, with affine Hilbert functions instead of
-- Hilbert polynomials (design: docs/lvm2/stages/AC-THM.md §2).



namespace LeanVM.Protocol.Whir.AffineCombiner.Incid
open MvPolynomial Finset
variable {K:Type*} [Field K]
theorem mul_card_le_sum_card_filter {α β:Type*} (s:Finset α) (t:Finset β) (R:α→β→Prop)
    [∀ a b,Decidable (R a b)] {c:ℕ} (h : ∀ a∈s,c≤(t.filter (R a)).card) :
    c * s.card ≤ ∑ b∈t,(s.filter (R · b)).card:=by
  calc c * s.card = ∑ _a∈s,c:=by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ a∈s,(t.filter (R a)).card:=sum_le_sum h
    _ = ∑ b∈t,(s.filter (R · b)).card:=by simp only [card_filter]; exact sum_comm
theorem totalDegree_multiset_prod_eq {σ:Type*} (s:Multiset (MvPolynomial σ K))
    (h:(0:MvPolynomial σ K)∉s):s.prod.totalDegree=(s.map totalDegree).sum:=by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.prod_zero,totalDegree_one,Multiset.map_zero,Multiset.sum_zero]
  | cons a s ih =>
    have ha:a≠0:=fun h0 ↦ h (h0 ▸ Multiset.mem_cons_self 0 s)
    have hs:(0:MvPolynomial σ K)∉s:=fun h0 ↦ h (Multiset.mem_cons_of_mem h0)
    rw [Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,
      totalDegree_mul_of_isDomain ha (Multiset.prod_ne_zero hs),ih hs]
theorem vfree_of_dvd {g r:MvPolynomial (Fin 3) K} (hg:g≠0) (hV : ∀ m∈g.support,m 1=0)
    (h:r∣g) : ∀ m∈r.support,m 1=0:=by
  obtain ⟨q,rfl⟩:=h
  have h0:degreeOf 1 (r * q)≤0:=degreeOf_le_iff.mpr fun m hm ↦ (hV m hm).le
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at h0
  intro m hm
  exact Nat.le_zero.mp (degreeOf_le_iff.mp (by omega:degreeOf 1 r≤0) m hm)
theorem eval_eq_zero_of_dvd {r p:MvPolynomial (Fin 3) K} (h:r∣p) {x:Fin 3→K}
    (hx:eval x r=0):eval x p=0:=by
  obtain ⟨q,rfl⟩:=h
  rw [RingHom.map_mul,hx,zero_mul]
theorem eval_pderiv_ne_zero_of_dvd {g r:MvPolynomial (Fin 3) K} (h:r∣g) {x:Fin 3→K}
    (hx:eval x r=0) (hg:eval x (pderiv 2 g)≠0):eval x (pderiv 2 r)≠0:=by
  obtain ⟨q,rfl⟩:=h
  rw [pderiv_mul,RingHom.map_add,RingHom.map_mul,RingHom.map_mul,hx,zero_mul,add_zero] at hg
  exact left_ne_zero_of_mul hg
def OnSat (r G G':MvPolynomial (Fin 3) K) (x:Fin 3→K):Prop :=
  ∀ y:MvPolynomial (Fin 3) K,(∃ N:ℕ,G' ^ N * y∈Ideal.span {r,G})→eval x y=0
open Classical in
/-- **Agreement incidences on a cylinder surface** (CWYZ26 Claim 4.8, in the chart of Claim 4.9)
[AC-THM-INC-B]. `g ≠ 0` does not involve `V`, `deg g ≤ v`, every cut has degree at most `b`, and
`B < A`. Let every point of `S` lie on `g = 0`, off `∂_Z g = 0`, and on at least `A` cuts, and let no
point `y ≠ x` of `g = 0` off `∂_Z g = 0` share more than `B` cuts with a point `x ∈ S`. Then
`|S| ≤ v (n b / (A − B))²`, `n` the number of cuts. This is the conclusion that
`Lvm6AffFactorCount` drew from ArkLib's `card_le_of_agreement_off_excluded_of_hypersurface` with
`L = B + 1`, `highCuts = []`, `s = ∂_Z g` and two-point rigidity in place of its prime-ideal
hypothesis. -/
theorem card_le_of_cuts_of_rigid [IsAlgClosed K] {ι:Type*} [Fintype ι]
    (g:MvPolynomial (Fin 3) K) (hg:g≠0) (hV : ∀ m∈g.support,m 1=0)
    (cuts:ι→MvPolynomial (Fin 3) K) {v b A B:ℕ} (hv:g.totalDegree≤v)
    (hb : ∀ i,(cuts i).totalDegree≤b) (hBA:B < A) (S:Finset (Fin 3→K))
    (hS : ∀ x∈S,eval x g=0∧eval x (pderiv 2 g)≠0 ∧
      A≤(univ.filter fun i ↦ eval x (cuts i)=0).card)
    (hrig : ∀ x∈S,∀ y:Fin 3→K,y≠x→eval y g=0→eval y (pderiv 2 g)≠0 →
      ∀ C:Finset ι,B < C.card→(∀ i∈C,eval x (cuts i)=0∧eval y (cuts i)=0)→False) :
    (S.card:ℚ)≤v * (((Fintype.card ι * b:ℕ):ℚ) / ((A - B:ℕ):ℚ)) ^ 2:=by
  have hfac : ∀ r:MvPolynomial (Fin 3) K,Irreducible r→ r∣g →
      (A - B) * ((A - B) * (S.filter fun x ↦ eval x r=0).card) ≤
        Fintype.card ι * (Fintype.card ι * (r.totalDegree * b * b)):=by
    intro r hr hrg
    have hVr:=vfree_of_dvd hg hV hrg
    have hsurf : ∀ x∈S.filter (fun x ↦ eval x r=0),
        A - B≤(univ.filter fun i ↦ eval x (cuts i)=0 ∧ ¬ r∣cuts i).card:=by
      intro x hx
      obtain ⟨hxS,hxr⟩:=mem_filter.mp hx
      obtain ⟨-,hxgZ,hxA⟩:=hS x hxS
      have hrZ:=eval_pderiv_ne_zero_of_dvd hrg hxr hxgZ
      have hdiv:(univ.filter fun i ↦ r∣cuts i).card≤B:=by
        by_contra hlt
        obtain ⟨z,hzx,hzr,-,hzH⟩ :=
          exists_ne_of_isolated r 0 (pderiv 2 g) hVr x hxr hrZ (map_zero _) hxgZ
        exact hrig x hxS z hzx (eval_eq_zero_of_dvd hrg hzr) hzH _ (not_le.mp hlt) fun i hi ↦
          ⟨eval_eq_zero_of_dvd (mem_filter.mp hi).2 hxr,
            eval_eq_zero_of_dvd (mem_filter.mp hi).2 hzr⟩
      have hsub:(univ.filter fun i ↦ eval x (cuts i)=0) ⊆
          (univ.filter fun i ↦ eval x (cuts i)=0 ∧ ¬ r∣cuts i) ∪
            (univ.filter fun i ↦ r∣cuts i):=by
        intro i hi
        simp only [mem_union,mem_filter,mem_univ,true_and] at hi ⊢
        by_cases h:r∣cuts i
        · exact Or.inr h
        · exact Or.inl ⟨hi,h⟩
      have:=(card_le_card hsub).trans (card_union_le _ _)
      omega
    have hcurve : ∀ x∈S.filter (fun x ↦ eval x r=0),∀ i,eval x (cuts i)=0 →
        A - B≤(univ.filter fun j ↦ eval x (cuts j)=0∧OnSat r (cuts i) (cuts j) x).card:=by
      intro x hx i hxi
      obtain ⟨hxS,hxr⟩:=mem_filter.mp hx
      obtain ⟨-,hxgZ,hxA⟩:=hS x hxS
      have hrZ:=eval_pderiv_ne_zero_of_dvd hrg hxr hxgZ
      have hbad:(univ.filter fun j ↦ eval x (cuts j)=0 ∧ ¬ OnSat r (cuts i) (cuts j) x).card
          ≤ B:=by
        by_contra hlt
        have hw : ∀ j∈univ.filter (fun j ↦ eval x (cuts j)=0 ∧ ¬ OnSat r (cuts i) (cuts j) x),
            ∃ y,(∃ N:ℕ,cuts j ^ N * y∈Ideal.span {r,cuts i})∧eval x y≠0:=by
          intro j hj
          have h:=(mem_filter.mp hj).2.2
          simp only [OnSat,not_forall,exists_prop] at h
          exact h
        choose! w hwN hwx using hw
        obtain ⟨z,hzx,hzr,hzi,hzH⟩:=exists_ne_of_isolated r (cuts i)
          ((∏ j∈univ.filter (fun j ↦ eval x (cuts j)=0 ∧ ¬ OnSat r (cuts i) (cuts j) x),w j) *
            pderiv 2 g) hVr x hxr hrZ hxi
          (by rw [RingHom.map_mul,map_prod]; exact mul_ne_zero (prod_ne_zero_iff.mpr hwx) hxgZ)
        rw [RingHom.map_mul,map_prod] at hzH
        have hzw:=prod_ne_zero_iff.mp (left_ne_zero_of_mul hzH)
        refine hrig x hxS z hzx (eval_eq_zero_of_dvd hrg hzr) (right_ne_zero_of_mul hzH) _
          (not_le.mp hlt) fun j hj ↦ ⟨(mem_filter.mp hj).2.1,?_⟩
        obtain ⟨N,hN⟩:=hwN j hj
        obtain ⟨a,a',ha⟩:=Ideal.mem_span_pair.mp hN
        have h:=congrArg (eval z) ha
        rw [RingHom.map_add,RingHom.map_mul,RingHom.map_mul,hzr,hzi,mul_zero,mul_zero,
          add_zero,RingHom.map_mul,RingHom.map_pow] at h
        by_contra hne
        exact mul_ne_zero (pow_ne_zero N hne) (hzw j hj) h.symm
      have hsub:(univ.filter fun j ↦ eval x (cuts j)=0) ⊆
          (univ.filter fun j ↦ eval x (cuts j)=0∧OnSat r (cuts i) (cuts j) x) ∪
            (univ.filter fun j ↦ eval x (cuts j)=0 ∧ ¬ OnSat r (cuts i) (cuts j) x):=by
        intro j hj
        simp only [mem_union,mem_filter,mem_univ,true_and] at hj ⊢
        by_cases h:OnSat r (cuts i) (cuts j) x
        · exact Or.inl ⟨hj,h⟩
        · exact Or.inr ⟨hj,h⟩
      have:=(card_le_card hsub).trans (card_union_le _ _)
      omega
    have hi : ∀ i,(A - B) * ((S.filter fun x ↦ eval x r=0).filter
        fun x ↦ eval x (cuts i)=0 ∧ ¬ r∣cuts i).card ≤
          Fintype.card ι * (r.totalDegree * b * b):=by
      intro i
      by_cases hri:r∣cuts i
      · simp only [hri,not_true_eq_false,and_false,filter_false,card_empty,mul_zero,
          zero_le]
      calc (A - B) * ((S.filter fun x ↦ eval x r=0).filter
            fun x ↦ eval x (cuts i)=0 ∧ ¬ r∣cuts i).card
          ≤ ∑ j,(((S.filter fun x ↦ eval x r=0).filter
              fun x ↦ eval x (cuts i)=0 ∧ ¬ r∣cuts i).filter
                fun x ↦ eval x (cuts j)=0∧OnSat r (cuts i) (cuts j) x).card :=
            mul_card_le_sum_card_filter _ _ _ fun x hx ↦
              hcurve x (mem_filter.mp hx).1 i (mem_filter.mp hx).2.1
        _ ≤ ∑ _j:ι,r.totalDegree * b * b:=sum_le_sum fun j _ ↦
            card_le_of_sat r (cuts i) (cuts j) hr hri le_rfl (hb i) (hb j) _ fun x hx ↦
              (mem_filter.mp hx).2
        _=Fintype.card ι * (r.totalDegree * b * b):=by rw [sum_const,card_univ,smul_eq_mul]
    calc (A - B) * ((A - B) * (S.filter fun x ↦ eval x r=0).card)
        ≤ (A - B) * ∑ i,((S.filter fun x ↦ eval x r=0).filter
            fun x ↦ eval x (cuts i)=0 ∧ ¬ r∣cuts i).card :=
          Nat.mul_le_mul_left _ (mul_card_le_sum_card_filter _ _ _ hsurf)
      _ = ∑ i,(A - B) * ((S.filter fun x ↦ eval x r=0).filter
            fun x ↦ eval x (cuts i)=0 ∧ ¬ r∣cuts i).card:=mul_sum _ _ _
      _ ≤ ∑ _i:ι,Fintype.card ι * (r.totalDegree * b * b):=sum_le_sum fun i _ ↦ hi i
      _=Fintype.card ι * (Fintype.card ι * (r.totalDegree * b * b)):=by
        rw [sum_const,card_univ,smul_eq_mul]
  have hcover:S ⊆ (UniqueFactorizationMonoid.factors g).toFinset.biUnion
      fun r ↦ S.filter fun x ↦ eval x r=0:=by
    intro x hx
    rw [mem_biUnion]
    have hprod:eval x (UniqueFactorizationMonoid.factors g).prod=0:=by
      obtain ⟨w,hw⟩:=(UniqueFactorizationMonoid.factors_prod hg).symm.dvd
      rw [hw,RingHom.map_mul,(hS x hx).1,zero_mul]
    rw [map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hprod
    obtain ⟨r,hr,hr0⟩:=hprod
    exact ⟨r,Multiset.mem_toFinset.mpr hr,mem_filter.mpr ⟨hx,hr0⟩⟩
  have hdeg : ∑ r∈(UniqueFactorizationMonoid.factors g).toFinset,r.totalDegree≤v:=by
    have hne:(0:MvPolynomial (Fin 3) K)∉UniqueFactorizationMonoid.factors g:=fun h ↦
      (UniqueFactorizationMonoid.irreducible_of_factor _ h).ne_zero rfl
    calc ∑ r∈(UniqueFactorizationMonoid.factors g).toFinset,r.totalDegree
        ≤ ((UniqueFactorizationMonoid.factors g).map totalDegree).sum:=by
          rw [Finset.sum_multiset_map_count]
          exact sum_le_sum fun r hr ↦ by
            rw [smul_eq_mul]
            exact Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))
      _=(UniqueFactorizationMonoid.factors g).prod.totalDegree :=
          (totalDegree_multiset_prod_eq _ hne).symm
      _≤g.totalDegree :=
          totalDegree_le_of_dvd_of_isDomain (UniqueFactorizationMonoid.factors_prod hg).dvd hg
      _≤v:=hv
  have hmain:S.card * (A - B) ^ 2≤v * (Fintype.card ι * b) ^ 2:=by
    calc S.card * (A - B) ^ 2=(A - B) * ((A - B) * S.card):=by ring
      _≤(A - B) * ((A - B) * ∑ r∈(UniqueFactorizationMonoid.factors g).toFinset,
            (S.filter fun x ↦ eval x r=0).card) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le))
      _ = ∑ r∈(UniqueFactorizationMonoid.factors g).toFinset,
            (A - B) * ((A - B) * (S.filter fun x ↦ eval x r=0).card):=by
          rw [mul_sum,mul_sum]
      _ ≤ ∑ r∈(UniqueFactorizationMonoid.factors g).toFinset,
            Fintype.card ι * (Fintype.card ι * (r.totalDegree * b * b)):=sum_le_sum fun r hr ↦
          hfac r (UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toFinset.mp hr))
            (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hr))
      _=(∑ r∈(UniqueFactorizationMonoid.factors g).toFinset,r.totalDegree) *
            (Fintype.card ι * b) ^ 2:=by
          rw [sum_mul]
          exact sum_congr rfl fun r _ ↦ by ring
      _≤v * (Fintype.card ι * b) ^ 2:=Nat.mul_le_mul_right _ hdeg
  have hAB:(0:ℚ) < ((A - B:ℕ):ℚ):=by exact_mod_cast Nat.sub_pos_of_lt hBA
  rw [div_pow,mul_div_assoc',le_div_iff₀ (pow_pos hAB 2)]
  exact_mod_cast hmain
end LeanVM.Protocol.Whir.AffineCombiner.Incid
end
