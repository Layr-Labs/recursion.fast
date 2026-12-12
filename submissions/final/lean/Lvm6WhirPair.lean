-- Shape B only. The unmodified single-point program remains the recursive child verifier.
import Lvm6WhirGW
import Lvm6WhirProgH
import Lvm6FormatP17B

namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The two halves of a single uninterrupted group of 2(k+1) challenges. -/
def leftPt {k : ℕ} (u : Fin (k+1+k+1) → F) : Fin (k+1) → F := fun i ↦ u (Fin.castAdd (k+1) i)
def rightPt {k : ℕ} (u : Fin (k+1+k+1) → F) : Fin (k+1) → F := fun i ↦ u (Fin.natAdd (k+1) i)

def separates {k : ℕ} (P : (Fin (k+1) → F) → Prop) (u : Fin (k+1+k+1) → F) : Prop :=
  P (leftPt u) ∨ P (rightPt u)

noncomputable def pairErr (q g c : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * (c : ℝ≥0∞) ^ 2 / (q : ℝ≥0∞) ^ 2

open Classical in
/-- Failure implies membership in the Cartesian square of the single-point bad set.
The two collisions may involve different pairs of list members. -/
theorem pairGrp_le {k c g : ℕ} (P : (Fin (k+1) → F) → Prop)
    (h : (univ.filter fun u ↦ ¬ P u).card ≤ c * Fintype.card F ^ k)
    {D : Prop} (hd : D) :
    grpE F g (k+1+k) (fun u ↦ ¬ (D ∧ separates P u)) ≤ pairErr (Fintype.card F) g c := by
  let B := univ.filter fun u ↦ ¬ P u
  let A := univ.filter fun u ↦ ¬ (D ∧ separates P u)
  have hin : Function.Injective (fun u : Fin (k+1+k+1) → F ↦ (leftPt u, rightPt u)) := by
    intro u v e
    funext i
    refine Fin.addCases (m := (k+1)) (n := (k+1)) (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact congrFun (congrArg Prod.fst e) _
    · exact congrFun (congrArg Prod.snd e) _
  have hc : A.card ≤ (c * Fintype.card F ^ k) ^ 2 := by
    calc A.card ≤ (B ×ˢ B).card := by
            refine Finset.card_le_card_of_injOn (fun u ↦ (leftPt u, rightPt u)) ?_ hin.injOn
            intro u hu
            simpa [A, B, separates, hd, not_or] using hu
      _ = B.card ^ 2 := by rw [Finset.card_product, sq]
      _ ≤ _ := Nat.pow_le_pow_left h 2
  unfold grpE pairErr
  calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ g * ((c : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞) ^ k) ^ 2 /
        (Fintype.card F : ℝ≥0∞) ^ (k+1+k+1) := by
          gcongr
          have he : (A.card : ℝ≥0∞) ≤ ((c * Fintype.card F ^ k : ℕ) : ℝ≥0∞) ^ 2 := by
            rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hc
          push_cast at he
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := A) fun u hu ↦ ?_)) he
          simpa only [A, Finset.mem_filter] using hu
    _ = _ := by
      rw [show k+1+k+1 = 2 + k * 2 by omega, pow_add, pow_mul, mul_pow, ← mul_assoc,
        ENNReal.mul_div_mul_right _ _ (by simp [Fintype.card_ne_zero]) (by simp)]

theorem pairErr_le {c g : ℕ} (h : Lvm6.Params17B.pairAdmits c g = true) :
    pairErr (2 ^ 128) g c ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  have hn : 8 * c ^ 2 ≤ 7 * 2 ^ g * 2 ^ 128 := of_decide_eq_true h
  have hr : (8 : ℝ) * (c : ℝ)^2 ≤ 7 * 2 ^ g * 2 ^ 128 := by exact_mod_cast hn
  unfold pairErr
  rw [← ENNReal.toReal_le_toReal (ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_pow, inv_pow]
  field_simp
  linarith

variable {n n' m' : ℕ} (L : TailIface F n n' m')
noncomputable def gluedPair (W : Tup F 0 →ₗ[F] F) (z : Fin (L.ko + 1 + L.ko + 1) → F) (lam : F)
    (ps : Fin L.t → Fin n) : Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + lam • L.ood (leftPt z) + lam ^ 2 • L.ood (rightPt z) + ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) • (evx L.dom (ps k) ∘ₗ L.φ)

/-- **The next level's claim**: `σ + λ y₁ + λ² y₂ + Σ_k λ^(k+3) c_k`. -/
def gluedCPair {t : ℕ} (σ : F) (y : F × F) (lam : F) (c : Fin t → F) : F :=
  σ + lam * y.1 + lam ^ 2 * y.2 + ∑ k : Fin t, lam ^ ((k : ℕ) + 3) * c k

/-- The interface's output. -/
structure TailOutPair (F : Type) (ko t n : ℕ) where
  hi : List F
  z : Fin (ko + 1 + ko + 1) → F
  y : F × F
  ps : Fin t → Fin n
  lam : F
  c : Fin t → F

section Program
variable (I : ChalIface F)

def tailPPair (ht wd i gO gQ : ℕ)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (TailOutPair F L.ko L.t n) :=
  readFs I L.nh >>= fun hi ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grp gO (L.ko + 1 + L.ko) >>= fun zv ↦ readF I >>= fun y₁ ↦ readF I >>= fun y₂ ↦
  I.grp gQ (L.kq + 1) >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦
  pure ⟨hi, gv zv, (y₁,y₂), qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩

/-- The OOD group's escape: `2^-gO · (C(L', 2) δ / |F|)²`. -/
noncomputable def eOodPair (g Lst : ℕ) : ℝ≥0∞ :=
  pairErr (Fintype.card F) g (Lst.choose 2 * L.δ)

/-- The query message's escape: `2^-gQ ((t + 2) L' / |F| + ((A − 1)/n)^t)`. -/
noncomputable def eQryPair (g Lst A : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * ((((L.t + 2) * Lst : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
    (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)

end Program

/-- The coefficients of the glued claim's discrepancy as a polynomial in `λ`. -/
noncomputable def coefQPair (W : Tup F 0 →ₗ[F] F) (σ : F) (y : F × F) (z : Fin (L.ko + 1 + L.ko + 1) → F) (ps : Fin L.t → Fin n)
    (c : Fin L.t → F) (U : Tup F m') : Fin (L.t + 3) → F :=
  Fin.cons (W (L.φ U) - σ) (Fin.cons (L.ood (leftPt z) U - y.1) (Fin.cons (L.ood (rightPt z) U - y.2) fun k ↦ evx L.dom (ps k) (L.φ U) - c k))

/-- The glued claim's discrepancy is the polynomial `Σ_j coefQ_j λ^j`. -/
theorem glued_subPair (W : Tup F 0 →ₗ[F] F) (σ : F) (y : F × F) (lam : F) (z : Fin (L.ko + 1 + L.ko + 1) → F)
    (ps : Fin L.t → Fin n) (c : Fin L.t → F) (U : Tup F m') :
    gluedPair L W z lam ps U - gluedCPair σ y lam c =
      ∑ j : Fin (L.t + 3), coefQPair L W σ y z ps c U j * lam ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [gluedPair, gluedCPair, coefQPair, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, zero_add, pow_one]
  have hs : ∑ x : Fin L.t, ((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x : ℕ) + 1 + 1 + 1) =
      ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * evx L.dom (ps k) (L.φ U) -
        ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * c k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring

def TailBackPair (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (y : F × F) (A A' : ℕ) (hi : List F)
    (z : Fin (L.ko + 1 + L.ko + 1) → F) (v : Fin (L.kq + 1) → F) (lam : F) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d',
    gluedPair L W z lam (L.pos v) U = gluedCPair σ y lam (qVals L f hi (L.pos v)) →
    coefQPair L W σ y z (L.pos v) (qVals L f hi (L.pos v)) U = 0 ∧
      A ≤ (agree L.dom (L.cand hi U) f).card

open Classical in
/-- **The transition's bad values** (no doom; the OOD group's `OodOK` only): at most `card_qryBad_le`'s count. A
member with a nonzero discrepancy has at most `t + 2` roots `λ`; members with zero discrepancy share both OOD
values, hence (by separation) the message and the candidate, so the positions of a bad pair all fall in one agreement
set of size `< A`. -/
theorem card_tbad_lePair (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (y : F × F) (A A' : ℕ) (hi : List F)
    (z : Fin (L.ko + 1 + L.ko + 1) → F) (hood : separates (fun v ↦ OodOK L v g A') z) (hgap : n' * L.d' < A' * A') :
    ((univ.filter fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBackPair L f g W σ y A A' hi z (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
          (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) := by
  set Ls := tupleList L.dom' g A' L.d'
  set co := fun (v : Fin (L.kq + 1) → F) (U : Tup F m') ↦
    coefQPair L W σ y z (L.pos v) (qVals L f hi (L.pos v)) U
  let PosBad : (Fin (L.kq + 1) → F) → Prop := fun v ↦
    ∃ U ∈ Ls, co v U = 0 ∧ (agree L.dom (L.cand hi U) f).card < A
  have hwit : ∀ v lam, ¬ TailBackPair L f g W σ y A A' hi z v lam →
      ∃ U ∈ Ls, ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0 ∧
        ¬ (co v U = 0 ∧ A ≤ (agree L.dom (L.cand hi U) f).card) := by
    intro v lam hb
    simp only [TailBackPair, not_forall, exists_prop] at hb
    obtain ⟨U, hU, he, hn⟩ := hb
    exact ⟨U, hU, by rw [← glued_subPair, he, sub_self], hn⟩
  have hlam : ∀ v, ((univ.filter fun lam ↦ ¬ TailBackPair L f g W σ y A A' hi z v lam).card : ℝ≥0∞) ≤
      (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0) := by
    intro v
    let R : Tup F m' → Finset F := fun U ↦
      univ.filter fun lam ↦ ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0
    have hsub : (univ.filter fun lam ↦ ¬ TailBackPair L f g W σ y A A' hi z v lam) ⊆
        ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R) ∪ (if PosBad v then univ else ∅) := by
      intro lam hl
      obtain ⟨U, hU, hz, hn⟩ := hwit v lam (Finset.mem_filter.mp hl).2
      by_cases hc : co v U = 0
      · have hp : PosBad v := ⟨U, hU, hc, by
          by_contra hlt
          exact hn ⟨hc, by omega⟩⟩
        simp [hp]
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hc⟩, ?_⟩)
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz
    have hR : ∀ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card ≤ L.t + 2 := by
      intro U hU
      have hne : ∃ j, co v U j ≠ 0 := by
        by_contra hall
        simp only [not_exists, ne_eq, not_not] at hall
        exact (Finset.mem_filter.mp hU).2 (funext hall)
      exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le (co v U) hne
    have h1 : ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card ≤ (L.t + 2) * jl n' A' L.d' :=
      calc _ ≤ ∑ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card := Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ Ls.filter fun U ↦ co v U ≠ 0, (L.t + 2) := Finset.sum_le_sum hR
        _ = (Ls.filter fun U ↦ co v U ≠ 0).card * (L.t + 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ jl n' A' L.d' * (L.t + 2) := Nat.mul_le_mul_right _
            ((Finset.card_filter_le _ _).trans (card_tupleList_le_jl L.dom' g A' L.d' hgap))
        _ = _ := by ring
    calc ((univ.filter fun lam ↦ ¬ TailBackPair L f g W σ y A A' hi z v lam).card : ℝ≥0∞)
        ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R ∪ (if PosBad v then univ else ∅)).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card : ℝ≥0∞) +
            ((if PosBad v then univ else ∅ : Finset F).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := add_le_add (by exact_mod_cast h1) (by split_ifs <;> simp)
  have hpos : ((univ.filter PosBad).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
    by_cases h0 : ∃ U₀ ∈ Ls, (L.ood (leftPt z) U₀ = y.1 ∧ L.ood (rightPt z) U₀ = y.2) ∧ (agree L.dom (L.cand hi U₀) f).card < A
    · obtain ⟨U₀, hU₀, hy₀, hlt₀⟩ := h0
      set S := agree L.dom (L.cand hi U₀) f
      have hS : S.card ≤ A - 1 := by omega
      have hsub : univ.filter PosBad ⊆ univ.filter fun v ↦ ∀ k, L.pos v k ∈ S := by
        intro v hv'
        obtain ⟨U, hU, hc, -⟩ := (Finset.mem_filter.mp hv').2
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have h₂ := congrFun hc (Fin.succ (Fin.succ 0))
          have := congrFun hc (Fin.succ 0)
          simp only [co, coefQPair, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at this h₂
          rcases hood with h | h
          · exact h U hU U₀ hU₀ hk (this.trans hy₀.1.symm)
          · exact h U hU U₀ hU₀ hk (h₂.trans hy₀.2.symm)
        have hφ := L.φ_key U U₀ hkey
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        have := congrFun hc k.succ.succ.succ
        simp only [co, coefQPair, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
          LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [mem_agree0]
        simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, ← hφ, this]
        ring
      calc ((univ.filter PosBad).card : ℝ≥0∞)
          ≤ ((univ.filter fun v ↦ ∀ k, L.pos v k ∈ S).card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((S.card : ℝ≥0∞) / n) ^ L.t := L.card_pos S
        _ ≤ _ := by gcongr
    · have : univ.filter PosBad = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun v _ ⟨U, hU, hc, hlt⟩ ↦ h0 ⟨U, hU, ?_, hlt⟩
        constructor
        · simpa only [co, coefQPair, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using congrFun hc (Fin.succ 0)
        · simpa only [co, coefQPair, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using congrFun hc (Fin.succ (Fin.succ 0))
      rw [this]
      simp
  have hsplit : (univ.filter fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBackPair L f g W σ y A A' hi z (Fin.init u) (u (Fin.last _))).card =
      ∑ v : Fin (L.kq + 1) → F, (univ.filter fun lam ↦ ¬ TailBackPair L f g W σ y A A' hi z v lam).card := by
    rw [Finset.card_filter, ← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv, Fin.init_snoc, Fin.snoc_last]
  rw [hsplit, Nat.cast_sum]
  calc ∑ v : Fin (L.kq + 1) → F,
        ((univ.filter fun lam ↦ ¬ TailBackPair L f g W σ y A A' hi z v lam).card : ℝ≥0∞)
      ≤ ∑ v : Fin (L.kq + 1) → F, ((((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0)) := Finset.sum_le_sum fun v _ ↦ hlam v
    _ = (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          Fintype.card F * ((univ.filter PosBad).card : ℝ≥0∞) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm (Fintype.card F : ℝ≥0∞)]
        push_cast
        ring
    _ ≤ _ := by gcongr


end Lvm6.Whir
