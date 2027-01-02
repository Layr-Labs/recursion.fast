import PackedBundle0145
import Lvm6WhirProg
import PackedBundle0171Part1
import PackedBundle0116
import Lvm6FDCost
import PackedBundle0176
section
section ScopeLvm6WhirSR
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
open Classical in
noncomputable def grpTE (F : Type) [Fintype F] (T k : ℕ) (P : (Fin (k + 1) → F) → Prop) : ℝ≥0∞ :=
  thrP T * (((univ.filter P).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ (k + 1))
theorem grpTE_eq (F : Type) [Fintype F] (T k : ℕ) (P : (Fin (k + 1) → F) → Prop) [DecidablePred P] :
    grpTE F T k P = thrP T * (((univ.filter P).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ (k + 1)) := by
  unfold grpTE
  congr 4
  exact Finset.filter_congr_decidable _ _ _
theorem grpTE_mono (F : Type) [Fintype F] {T k : ℕ} {P Q : (Fin (k + 1) → F) → Prop} (h : ∀ u, P u → Q u) :
    grpTE F T k P ≤ grpTE F T k Q := by
  classical
  unfold grpTE
  refine mul_le_mul' le_rfl (ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ ?_)) _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact h u hu
structure ChalIfaceT (F : Type) [Field F] [Fintype F] [DecidableEq F] extends ChalIface F where
  grpT : ℕ → ℕ → VerifierProgram (List F)
  grpSpecT : ∀ (T k : ℕ), T ≤ 2 ^ 64 → ∀ (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (k + 1) → F) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞), e < 1 →
    (∀ cs, Inv cs → grpTE F T k (fun u ↦ ¬ Good u cs) ≤ e) →
    Spec (grpT T k) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) e 0 0
theorem grpET_eq_grpTE (T k : ℕ) (P : (Fin (k + 1) → E2) → Prop) : grpET T k P = grpTE E2 T k P := by
  classical
  rw [grpET, grpTE, thrP_eq, mul_div_assoc]
noncomputable def chalE2T : ChalIfaceT E2 :=
  { chalE2 with
    grpT := grp6T
    grpSpecT := fun T k hT Inv Good e he hesc ↦
      grp6TSpec T k hT Inv Good e he fun cs hI ↦ (grpET_eq_grpTE T k _).le.trans (hesc cs hI) }
theorem chalE2T_toChal : chalE2T.toChalIface = chalE2 := rfl
section Rounds
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (I : ChalIfaceT F) {n m : ℕ} (dom : Fin n ↪ F)
  {εmax : ℝ≥0∞}
def roundPT (T : ℕ) : VerifierProgram (Rnd F) :=
  readF I.toChalIface >>= fun u₀ ↦ readF I.toChalIface >>= fun w ↦ readF I.toChalIface >>= fun c₀ ↦ readF I.toChalIface >>= fun c₁ ↦
    I.grpT T 1 >>= fun v ↦ pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩
def roundsPT (T : ℕ) : ℕ → VerifierProgram (List (Rnd F))
  | 0 => pure []
  | j + 1 => roundPT I T >>= fun r ↦ roundsPT T j >>= fun rs ↦ pure (r :: rs)
noncomputable def roundSpecJT (J : List (ℕ × ℕ × Word) → Prop) (T : ℕ) (hT : T ≤ 2 ^ 64) {d : ℕ}
    {p : RoundPar} (hp : RoundOK (Fintype.card F) n d p) (he : eRoundT F T p < 1)
    (heT : eRoundT F T p ≤ εmax) (Qf : List (ℕ × ℕ × Word) → Wd F n (m + 1))
    (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (B : List (ℕ × ℕ × Word) → Tup F (m + 1) → Prop) :
    Spec (roundPT I T)
      (fun h ↦ J (commits h) ∧ TViol dom (Qf (commits h)) W σ (p.A - 1) d (B (commits h)))
      (fun r h ↦ J (commits h) ∧ roundPost dom Qf W σ p.A d B r (commits h)) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  set Inv : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    J cs ∧ TViol dom (Qf cs) W σ (p.A - 1) d (B cs)
  unfold roundPT
  refine (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun u₀ ↦ (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun w ↦
    (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun c₀ ↦ (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun c₁ ↦ ?_
  refine ((I.grpSpecT T 1 hT Inv (fun u cs ↦ J cs ∧ TViol dom (foldQ dom (u 0) (u 1) (Qf cs))
      (foldFn W (u 0)) (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d
      (pullT dom (Qf cs) p.A d (u 0) (u 1) (B cs))) (eRoundT F T p) he fun cs hI ↦ ?_).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) heT le_rfl le_rfl).bind' fun v ↦ ?_
  · unfold grpTE eRoundT
    rw [mul_div_assoc]
    gcongr
    refine le_trans (Finset.card_le_card (t := univ.filter fun u : Fin 2 → F ↦ ¬ TViol dom
      (foldQ dom (u 0) (u 1) (Qf cs)) (foldFn W (u 0)) (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁)
      p.A d (pullT dom (Qf cs) p.A d (u 0) (u 1) (B cs))) fun u hu ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact fun h ↦ hu ⟨hI.1, h⟩
    · exact card_roundBad_le dom hp _ W σ _ hI.2 u₀ w c₀ c₁
  · exact (Spec.ret (Post := fun r h ↦ J (commits h) ∧ roundPost dom Qf W σ p.A d B r (commits h))
      ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩).mono (fun h hG ↦ hG) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
noncomputable def roundsSpecJT (J : List (ℕ × ℕ × Word) → Prop) (T : ℕ) (hT : T ≤ 2 ^ 64) {d : ℕ}
    (par : ℕ → RoundPar) :
    (j t : ℕ) → (∀ s, t ≤ s → s < t + j → RoundOK (Fintype.card F) n d (par s)) →
      (∀ s, t ≤ s → s < t + j → eRoundT F T (par s) < 1) →
      (∀ s, t ≤ s → s < t + j → eRoundT F T (par s) ≤ εmax) →
      (∀ s, t ≤ s → s + 1 < t + j → (par s).A ≤ (par (s + 1)).A - 1) →
      (Qf : List (ℕ × ℕ × Word) → Wd F n (m + j)) → (W : Tup F (m + j) →ₗ[F] F) →
      (σ : F) → (a : ℕ) → (0 < j → a ≤ (par t).A - 1) →
      (B : List (ℕ × ℕ × Word) → Tup F (m + j) → Prop) →
      Spec (roundsPT I T j)
        (fun h ↦ J (commits h) ∧ TViol dom (Qf (commits h)) W σ a d (B (commits h)))
        (fun rs h ↦ J (commits h) ∧ roundsPost dom par d j t Qf W σ a B rs (commits h)) εmax 0 0
  | 0, t, _, _, _, _, Qf, W, σ, a, _, B =>
    Spec.ret (Post := fun rs h ↦ J (commits h) ∧ roundsPost dom par d 0 t Qf W σ a B rs (commits h)) []
  | j + 1, t, hpar, he, heT, hchain, Qf, W, σ, a, ha, B =>
    ((roundSpecJT I dom J T hT (hpar t le_rfl (by omega)) (he t le_rfl (by omega))
        (heT t le_rfl (by omega)) Qf W σ B).mono
        (fun _ hv ↦ ⟨hv.1, hv.2.mono (ha (by omega)) le_rfl fun _ h ↦ h⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl).bind'
      fun r ↦ ((roundsSpecJT J T hT par j (t + 1)
          (fun s h1 h2 ↦ hpar s (by omega) (by omega)) (fun s h1 h2 ↦ he s (by omega) (by omega))
          (fun s h1 h2 ↦ heT s (by omega) (by omega)) (fun s h1 h2 ↦ hchain s (by omega) (by omega))
          (fun cs ↦ foldQ dom r.α r.β (Qf cs)) (foldFn W r.α)
          (foldClaim σ r.α r.β r.u₀ r.w r.c₀ r.c₁) (par t).A
          (fun hj ↦ hchain t le_rfl (by omega))
          (fun cs ↦ pullT dom (Qf cs) (par t).A d r.α r.β (B cs))).mono
          (fun _ hv ↦ hv) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rs ↦
        Spec.ret (Post := fun rs h ↦ J (commits h) ∧
            roundsPost dom par d (j + 1) t Qf W σ a B rs (commits h))
          (r :: rs) |>.mono (fun _ hv ↦ hv) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
noncomputable def roundSpecUT (J : List (ℕ × ℕ × Word) → Prop) (b : Bool) (T : ℕ) (hT : T ≤ 2 ^ 64) {d : ℕ}
    {p : RoundPar} (hp : RoundOK (Fintype.card F) n d p) (he : eRoundT F T p < 1)
    (heT : eRoundT F T p ≤ εmax) (Qf : List (ℕ × ℕ × Word) → Wd F n (m + 1))
    (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (B : List (ℕ × ℕ × Word) → Tup F (m + 1) → Prop) :
    Spec (roundPT I T)
      (fun h ↦ J (commits h) ∧ (b = true → TViol dom (Qf (commits h)) W σ (p.A - 1) d (B (commits h))))
      (fun r h ↦ J (commits h) ∧ (b = true → roundPost dom Qf W σ p.A d B r (commits h)) ∧
        RGood dom (Qf (commits h)) W σ p.A d r) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  set Inv : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    J cs ∧ (b = true → TViol dom (Qf cs) W σ (p.A - 1) d (B cs))
  unfold roundPT
  refine (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun u₀ ↦ (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun w ↦
    (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun c₀ ↦ (readFSpec I.toChalIface (Inv := Inv) h0).bind' fun c₁ ↦ ?_
  refine ((I.grpSpecT T 1 hT Inv (fun u cs ↦ J cs ∧ (b = true → TViol dom (foldQ dom (u 0) (u 1) (Qf cs))
      (foldFn W (u 0)) (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d
      (pullT dom (Qf cs) p.A d (u 0) (u 1) (B cs))) ∧ RGood dom (Qf cs) W σ p.A d ⟨u₀, w, c₀, c₁, u 0, u 1⟩)
      (eRoundT F T p) he fun cs hI ↦ ?_).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) heT le_rfl le_rfl).bind' fun v ↦ ?_
  · unfold grpTE eRoundT
    rw [mul_div_assoc]
    gcongr
    refine le_trans (Finset.card_le_card (t := univ.filter fun u : Fin 2 → F ↦ ¬ ((b = true → TViol dom
      (foldQ dom (u 0) (u 1) (Qf cs)) (foldFn W (u 0)) (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁)
      p.A d (pullT dom (Qf cs) p.A d (u 0) (u 1) (B cs))) ∧
      RGood dom (Qf cs) W σ p.A d ⟨u₀, w, c₀, c₁, u 0, u 1⟩)) fun u hu ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact fun h ↦ hu ⟨hI.1, h⟩
    · exact card_rbad_le dom hp b _ W σ _ hI.2 u₀ w c₀ c₁
  · exact (Spec.ret (Post := fun r h ↦ J (commits h) ∧ (b = true → roundPost dom Qf W σ p.A d B r (commits h)) ∧
        RGood dom (Qf (commits h)) W σ p.A d r)
      ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩).mono (fun h hG ↦ hG) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
noncomputable def roundsSpecUT (J : List (ℕ × ℕ × Word) → Prop) (b : Bool) (T : ℕ) (hT : T ≤ 2 ^ 64) {d : ℕ}
    (par : ℕ → RoundPar) :
    (j t : ℕ) → (∀ s, t ≤ s → s < t + j → RoundOK (Fintype.card F) n d (par s)) →
      (∀ s, t ≤ s → s < t + j → eRoundT F T (par s) < 1) →
      (∀ s, t ≤ s → s < t + j → eRoundT F T (par s) ≤ εmax) →
      (∀ s, t ≤ s → s + 1 < t + j → (par s).A ≤ (par (s + 1)).A - 1) →
      (Qf : List (ℕ × ℕ × Word) → Wd F n (m + j)) → (W : Tup F (m + j) →ₗ[F] F) →
      (σ : F) → (a : ℕ) → (0 < j → a ≤ (par t).A - 1) →
      (B : List (ℕ × ℕ × Word) → Tup F (m + j) → Prop) →
      Spec (roundsPT I T j)
        (fun h ↦ J (commits h) ∧ (b = true → TViol dom (Qf (commits h)) W σ a d (B (commits h))))
        (fun rs h ↦ J (commits h) ∧ (b = true → roundsPost dom par d j t Qf W σ a B rs (commits h)) ∧
          GoodRs dom (fun s ↦ (par s).A) d j t rs (Qf (commits h)) W σ) εmax 0 0
  | 0, t, _, _, _, _, Qf, W, σ, a, _, B =>
    (Spec.ret (Post := fun rs h ↦ J (commits h) ∧
        (b = true → roundsPost dom par d 0 t Qf W σ a B rs (commits h)) ∧
        GoodRs dom (fun s ↦ (par s).A) d 0 t rs (Qf (commits h)) W σ) []).mono
      (fun _ hv ↦ ⟨hv.1, hv.2, trivial⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | j + 1, t, hpar, he, heT, hchain, Qf, W, σ, a, ha, B =>
    ((roundSpecUT I dom J b T hT (hpar t le_rfl (by omega)) (he t le_rfl (by omega))
        (heT t le_rfl (by omega)) Qf W σ B).mono
        (fun _ hv ↦ ⟨hv.1, fun hb ↦ (hv.2 hb).mono (ha (by omega)) le_rfl fun _ h ↦ h⟩) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl).bind'
      fun r ↦ ((roundsSpecUT (fun cs ↦ J cs ∧ RGood dom (Qf cs) W σ (par t).A d r) b T hT par j (t + 1)
          (fun s h1 h2 ↦ hpar s (by omega) (by omega)) (fun s h1 h2 ↦ he s (by omega) (by omega))
          (fun s h1 h2 ↦ heT s (by omega) (by omega)) (fun s h1 h2 ↦ hchain s (by omega) (by omega))
          (fun cs ↦ foldQ dom r.α r.β (Qf cs)) (foldFn W r.α)
          (foldClaim σ r.α r.β r.u₀ r.w r.c₀ r.c₁) (par t).A
          (fun hj ↦ hchain t le_rfl (by omega))
          (fun cs ↦ pullT dom (Qf cs) (par t).A d r.α r.β (B cs))).mono
          (fun _ hv ↦ ⟨⟨hv.1, hv.2.2⟩, hv.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rs ↦
        (Spec.ret (Post := fun rs h ↦ J (commits h) ∧
            (b = true → roundsPost dom par d (j + 1) t Qf W σ a B rs (commits h)) ∧
            GoodRs dom (fun s ↦ (par s).A) d (j + 1) t rs (Qf (commits h)) W σ)
          (r :: rs)).mono (fun _ hv ↦ ⟨hv.1.1, hv.2.1, (goodRs_succ dom _ d j t (r :: rs) _ W σ).2
            ⟨hv.1.2, hv.2.2⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Rounds
end Lvm6.Whir
end ScopeLvm6WhirSR
end
section
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
structure TailOut2 (F : Type) (ko t n : ℕ) where
  hi : List F
  z : Fin (ko + 1) → F
  z' : Fin (ko + 1) → F
  y : F
  y' : F
  ps : Fin t → Fin n
  lam : F
  cSum : F
def gluedCSum (σ y y' lam cSum : F) : F :=
  σ + lam * y + lam ^ 2 * y' + cSum
omit [Fintype F] [DecidableEq F] in
theorem gluedCSum_eq {t : ℕ} (σ y y' lam : F) (c : Fin t → F) :
    gluedCSum σ y y' lam (∑ k : Fin t, lam ^ ((k : ℕ) + 3) * c k) = gluedC2 σ y y' lam c := rfl
section Trans
variable {n n' m' : ℕ} (L : TailIface F n n' m')
open Classical in
theorem posBadJ_escape_le (T : ℕ) (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ y y' : F) (A A' : ℕ) (B : Tup F 0 → Prop) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (hv : TViol L.dom f W σ A L.d B) (hood : OodOK2 L z z' g A') :
    grpTE F T L.kq (fun v : Fin (L.kq + 1) → F ↦
        ¬ (∀ U ∈ tupleList L.dom' g A' L.d', nextB L A f B hi U →
            coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U ≠ 0)) ≤
      ePosT L T A := by
  rw [grpTE_eq, ePosT]
  refine mul_le_mul' le_rfl ?_
  set Ls := tupleList L.dom' g A' L.d'
  have hq : (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) ≠ 0 := pow_ne_zero _ (card_pos_ne F)
  have hqt : (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hcard : ((univ.filter fun v : Fin (L.kq + 1) → F ↦
      ¬ (∀ U ∈ Ls, nextB L A f B hi U →
          coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U ≠ 0)).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
    by_cases h0 : ∃ U₀ ∈ Ls, nextB L A f B hi U₀ ∧ W (L.φ U₀) = σ ∧ L.ood z U₀ = y ∧ L.ood z' U₀ = y'
    · obtain ⟨U₀, hU₀, hB₀, hW₀, hy₀, hy₀'⟩ := h0
      set S := agree L.dom (L.cand hi U₀) f
      have hS : S.card ≤ A - 1 := by
        have hU₀' := (mem_tupleList _ _ _ _ U₀).mp hU₀
        by_contra hlt
        have hAg : A ≤ S.card := by omega
        exact hv _ (L.cand_deg U₀ hi hU₀'.1) hAg (hB₀ hAg) (by simp only [map_add, hWH, add_zero, hW₀])
      have hsub : (univ.filter fun v : Fin (L.kq + 1) → F ↦
          ¬ (∀ U ∈ Ls, nextB L A f B hi U →
              coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U ≠ 0)) ⊆
          univ.filter fun v ↦ ∀ k, L.pos v k ∈ S := by
        intro v hv'
        have hne := (Finset.mem_filter.mp hv').2
        simp only [not_forall, not_not, exists_prop] at hne
        obtain ⟨U, hU, -, hc⟩ := hne
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have h1 := congrFun hc (Fin.succ 0)
          have h2 := congrFun hc (Fin.succ (Fin.succ 0))
          simp only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at h1 h2
          rcases hood U hU U₀ hU₀ hk with h | h
          · exact h (h1.trans hy₀.symm)
          · exact h (h2.trans hy₀'.symm)
        have hφ := L.φ_key U U₀ hkey
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        have ek := congrFun hc k.succ.succ.succ
        simp only [coefQ2, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
          LinearMap.coe_mk, AddHom.coe_mk] at ek
        rw [mem_agree0]
        simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, ← hφ, ek]
        ring
      calc _ ≤ ((univ.filter fun v ↦ ∀ k, L.pos v k ∈ S).card : ℝ≥0∞) := by
              exact_mod_cast Finset.card_le_card hsub
        _ ≤ (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((S.card : ℝ≥0∞) / n) ^ L.t := L.card_pos S
        _ ≤ _ := by gcongr
    · have hempty : (univ.filter fun v : Fin (L.kq + 1) → F ↦
          ¬ (∀ U ∈ Ls, nextB L A f B hi U →
              coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U ≠ 0)) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun v _ hne ↦ ?_
        simp only [not_forall, not_not, exists_prop] at hne
        obtain ⟨U, hU, hB, hc⟩ := hne
        refine h0 ⟨U, hU, hB, ?_, ?_, ?_⟩
        · simpa [coefQ2, sub_eq_zero] using congrFun hc 0
        · simpa [coefQ2, sub_eq_zero] using congrFun hc (Fin.succ 0)
        · simpa only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using
            congrFun hc (Fin.succ (Fin.succ 0))
      rw [hempty]; simp
  calc _ ≤ ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) /
        (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) := by gcongr
    _ = _ := by rw [mul_comm]; exact ENNReal.mul_div_cancel_right hq hqt
open Classical in
theorem posBadU_escape_le (T : ℕ) (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (σ y y' : F) (A A' : ℕ) (hi : List F) (z z' : Fin (L.ko + 1) → F) (hood : OodOK2 L z z' g A') :
    grpTE F T L.kq (fun v : Fin (L.kq + 1) → F ↦
        ¬ (∀ U ∈ tupleList L.dom' g A' L.d',
            coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U = 0 →
            A ≤ (agree L.dom (L.cand hi U) f).card)) ≤
      ePosT L T A := by
  rw [grpTE_eq, ePosT]
  refine mul_le_mul' le_rfl ?_
  set Ls := tupleList L.dom' g A' L.d'
  have hq : (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) ≠ 0 := pow_ne_zero _ (card_pos_ne F)
  have hqt : (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hcard : ((univ.filter fun v : Fin (L.kq + 1) → F ↦
      ¬ (∀ U ∈ Ls, coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U = 0 →
          A ≤ (agree L.dom (L.cand hi U) f).card)).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
    by_cases h0 : ∃ U₀ ∈ Ls, L.ood z U₀ = y ∧ L.ood z' U₀ = y' ∧ (agree L.dom (L.cand hi U₀) f).card < A
    · obtain ⟨U₀, hU₀, hy₀, hy₀', hlt₀⟩ := h0
      set S := agree L.dom (L.cand hi U₀) f
      have hS : S.card ≤ A - 1 := by omega
      have hsub : (univ.filter fun v : Fin (L.kq + 1) → F ↦
          ¬ (∀ U ∈ Ls, coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U = 0 →
              A ≤ (agree L.dom (L.cand hi U) f).card)) ⊆
          univ.filter fun v ↦ ∀ k, L.pos v k ∈ S := by
        intro v hv'
        have hne := (Finset.mem_filter.mp hv').2
        simp only [not_forall, exists_prop] at hne
        obtain ⟨U, hU, hc, -⟩ := hne
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have h1 := congrFun hc (Fin.succ 0)
          have h2 := congrFun hc (Fin.succ (Fin.succ 0))
          simp only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at h1 h2
          rcases hood U hU U₀ hU₀ hk with h | h
          · exact h (h1.trans hy₀.symm)
          · exact h (h2.trans hy₀'.symm)
        have hφ := L.φ_key U U₀ hkey
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        have ek := congrFun hc k.succ.succ.succ
        simp only [coefQ2, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
          LinearMap.coe_mk, AddHom.coe_mk] at ek
        rw [mem_agree0]
        simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, ← hφ, ek]
        ring
      calc _ ≤ ((univ.filter fun v ↦ ∀ k, L.pos v k ∈ S).card : ℝ≥0∞) := by
              exact_mod_cast Finset.card_le_card hsub
        _ ≤ (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((S.card : ℝ≥0∞) / n) ^ L.t := L.card_pos S
        _ ≤ _ := by gcongr
    · have hempty : (univ.filter fun v : Fin (L.kq + 1) → F ↦
          ¬ (∀ U ∈ Ls, coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U = 0 →
              A ≤ (agree L.dom (L.cand hi U) f).card)) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun v _ hne ↦ ?_
        simp only [not_forall, exists_prop] at hne
        obtain ⟨U, hU, hc, hlt⟩ := hne
        refine h0 ⟨U, hU, ?_, ?_, by omega⟩
        · simpa [coefQ2, sub_eq_zero] using congrFun hc (Fin.succ 0)
        · simpa only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using
            congrFun hc (Fin.succ (Fin.succ 0))
      rw [hempty]; simp
  calc _ ≤ ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) /
        (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) := by gcongr
    _ = _ := by rw [mul_comm]; exact ENNReal.mul_div_cancel_right hq hqt
open Classical in
theorem lamBad_escape_le (T : ℕ) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A' : ℕ)
    (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n) (qs : Fin L.t → F)
    (hgap : n' * L.d' < A' * A') :
    grpTE F T 0 (fun u : Fin 1 → F ↦
        ¬ (∀ U ∈ tupleList L.dom' g A' L.d',
            coefQ2 L W σ y y' z z' ps qs U ≠ 0 →
            glued2 L W z z' (u 0) ps U ≠ gluedC2 σ y y' (u 0) qs)) ≤
      eLamT L T (jl n' A' L.d') := by
  rw [grpTE, eLamT]
  refine mul_le_mul' le_rfl ?_
  rw [pow_one]
  refine ENNReal.div_le_div_right ?_ _
  set Ls := tupleList L.dom' g A' L.d'
  let R : Tup F m' → Finset F := fun U ↦
    univ.filter fun lam ↦ ∑ j : Fin (L.t + 3), coefQ2 L W σ y y' z z' ps qs U j * lam ^ (j : ℕ) = 0
  have hR : ∀ U ∈ Ls.filter fun U ↦ coefQ2 L W σ y y' z z' ps qs U ≠ 0, (R U).card ≤ L.t + 2 := by
    intro U hU
    exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le _ (Function.ne_iff.mp (Finset.mem_filter.mp hU).2)
  have hcard_u : (univ.filter fun u : Fin 1 → F ↦
      ¬ (∀ U ∈ Ls, coefQ2 L W σ y y' z z' ps qs U ≠ 0 →
          glued2 L W z z' (u 0) ps U ≠ gluedC2 σ y y' (u 0) qs)).card ≤
      ((Ls.filter fun U ↦ coefQ2 L W σ y y' z z' ps qs U ≠ 0).biUnion R).card := by
    refine Finset.card_le_card_of_injOn (fun u : Fin 1 → F ↦ u 0) (fun u hu ↦ ?_) (fun u1 _ u2 _ heq ↦ ?_)
    · have hne := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      simp only [not_forall, not_not, exists_prop] at hne
      obtain ⟨U, hU, hco, hgl⟩ := hne
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hco⟩, ?_⟩)
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← glued2_sub, hgl, sub_self]
    · ext j; fin_cases j; exact heq
  have h1 : ((Ls.filter fun U ↦ coefQ2 L W σ y y' z z' ps qs U ≠ 0).biUnion R).card ≤
      (L.t + 2) * jl n' A' L.d' :=
    calc _ ≤ ∑ U ∈ Ls.filter fun U ↦ coefQ2 L W σ y y' z z' ps qs U ≠ 0, (R U).card := Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ Ls.filter fun U ↦ coefQ2 L W σ y y' z z' ps qs U ≠ 0, (L.t + 2) := Finset.sum_le_sum hR
      _ = (Ls.filter fun U ↦ coefQ2 L W σ y y' z z' ps qs U ≠ 0).card * (L.t + 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ jl n' A' L.d' * (L.t + 2) := Nat.mul_le_mul_right _
          ((Finset.card_filter_le _ _).trans (card_tupleList_le_jl L.dom' g A' L.d' hgap))
      _ = _ := by ring
  exact_mod_cast hcard_u.trans h1
def TailBackP2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n) (lam cSum : F) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', glued2 L W z z' lam ps U = gluedCSum σ y y' lam cSum →
    W (L.φ U) = σ ∧ A ≤ (agree L.dom (L.cand hi U) f).card
def TailFacts2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (o : TailOut2 F L.ko L.t n) : Prop :=
  OodOK2 L o.z o.z' g A' ∧ TailBackP2 L f g W σ o.y o.y' A A' o.hi o.z o.z' o.ps o.lam o.cSum
end Trans
section Prog
variable {n n' m' : ℕ} (L : TailIface F n n' m') (I : ChalIfaceT F)
def tailP2 (ht wd i TO TQ TLam nBind : ℕ)
    (rowBind : List (List K) → List F)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (TailOut2 F L.ko L.t n) :=
  readFs I.toChalIface L.nh >>= fun hi ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grpT TO ((L.ko + 1) + L.ko) >>= fun zv ↦ readF I.toChalIface >>= fun y ↦ readF I.toChalIface >>= fun y' ↦
  (I.grpT TQ L.kq >>= fun qv ↦
    queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦
    pure (qv, rows)) >>= fun qr ↦
  readFs I.toChalIface nBind >>= fun rb ↦
  VerifierProgram.require (rb = rowBind qr.2 ∧ qr.2.length = L.t ∧ qr.2.all (fun r ↦ r.length == 32)) >>= fun _ ↦
  I.sep >>= fun _ ↦
  I.grpT TLam 0 >>= fun lv ↦
  let lam := lv.getD 0 0
  let cSum := ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k
  pure ⟨hi, (ood2Split L (gv zv)).1, (ood2Split L (gv zv)).2, y, y', qPos L qr.1, lam, cSum⟩
def tailPost2 (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ) (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (o : TailOut2 F L.ko L.t n) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol L.dom' (nxt cs) (glued2 L W o.z o.z' o.lam o.ps) (gluedCSum σ o.y o.y' o.lam o.cSum) A' L.d'
    (nextB L A (cur cs) (B cs) o.hi)
variable {εmax : ℝ≥0∞}
noncomputable def tailSpecU2 (ht wd i TO TQ TLam nBind : ℕ) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (hTLam : TLam ≤ 2 ^ 64) (rowBind : List (List K) → List F)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (hread : ∀ h, (commits h).length = i + 2 → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod2T L TO (jl n' A' L.d') < 1) (heOT : eOod2T L TO (jl n' A' L.d') ≤ εmax)
    (heP : ePosT L TQ A < 1) (hePT : ePosT L TQ A ≤ εmax)
    (heL : eLamT L TLam (jl n' A' L.d') < 1) (heLT : eLamT L TLam (jl n' A' L.d') ≤ εmax) :
    Spec (tailP2 L I ht wd i TO TQ TLam nBind rowBind vals) (fun h ↦ (commits h).length = i + 1)
      (fun o h ↦ (commits h).length = i + 2 ∧
        TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' o) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = i + 2
  unfold tailP2
  refine ((readFsSpec I.toChalIface (Inv := fun cs ↦ cs.length = i + 1) (T := 0) h0 h0 L.nh).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi ↦ ?_
  refine (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd
    (fun h₀ word hP _ ↦ ?_) h0).bind' fun _ ↦ ?_
  · rw [commits_append_commit]
    simp [D1, hP]
  refine (I.sepSpec D1 εmax 0).bind' fun _ ↦ ?_
  refine ((I.grpSpecT TO ((L.ko + 1) + L.ko) hTO D1
    (fun u cs ↦ D1 cs ∧ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
    (eOod2T L TO (jl n' A' L.d')) heO fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heOT le_rfl
    le_rfl).bind' fun zv ↦ ?_
  · refine le_trans (grpTE_mono F (Q := fun u ↦ ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
      fun u hu h ↦ hu ⟨hI, h⟩) ?_
    rw [grpTE_eq]
    exact ood2_escape_le L TO (nxt cs) A' hgap
  set zz := ood2Split L (gv (k := (L.ko + 1) + (L.ko + 1)) zv)
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y ↦ ?_
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y' ↦ ?_
  let InvQR : List F × List (List K) → List (ℕ × ℕ × Word) → Prop := fun qr cs ↦
    cs.length = i + 2 ∧ OodOK2 L zz.1 zz.2 (nxt cs) A' ∧
      ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d',
        coefQ2 L W σ y y' zz.1 zz.2 (qPos L qr.1) (vals hi (qPos L qr.1) qr.2) U = 0 →
        A ≤ (agree L.dom (L.cand hi U) (cur cs)).card
  let Sqr : Spec (I.grpT TQ L.kq >>= fun qv ↦
      queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦ pure (qv, rows))
      (fun h ↦ D1 (commits h) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h)) A')
      (fun qr h ↦ InvQR qr (commits h)) εmax 0 0 := by
    refine ((I.grpSpecT TQ L.kq hTQ (fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A')
      (fun v cs ↦ (D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') ∧
        ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d',
          coefQ2 L W σ y y' zz.1 zz.2 (L.pos v) (qVals L (cur cs) hi (L.pos v)) U = 0 →
          A ≤ (agree L.dom (L.cand hi U) (cur cs)).card)
      (ePosT L TQ A) heP fun cs hI ↦ ?_).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) hePT le_rfl le_rfl).bind' fun qv ↦ ?_
    · refine le_trans (grpTE_mono F (fun v hv h ↦ hv ⟨hI, h⟩)) ?_
      exact posBadU_escape_le L TQ (cur cs) (nxt cs) W σ y y' A A' hi zz.1 zz.2 hI.2
    · refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
        (Pre := fun h ↦ (D1 (commits h) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h)) A') ∧
          ∀ U ∈ tupleList L.dom' (nxt (commits h)) A' L.d',
            coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur (commits h)) hi (qPos L qv)) U = 0 →
            A ≤ (agree L.dom (L.cand hi U) (cur (commits h))).card)
        (Post := fun rows h ↦ InvQR (qv, rows) (commits h)) (T := 0)
        (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
        (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦
          Spec.ret (Post := fun qr h ↦ InvQR qr (commits h)) (qv, rows)
      unfold escRet
      rw [retExp_queryP]
      split
      · rename_i rows hans
        rw [List.append_nil] at hans
        have hv := hread h₀ hP.1.1 (qPos L qv) rows hans hi
        have hpost : InvQR (qv, rows) (commits (h₀ ++ [] ++ [Ev.query rows])) := by
          rw [List.append_nil, commits_append_query]
          refine ⟨hP.1.1, hP.1.2, fun U hU hco ↦ ?_⟩
          rw [hv] at hco; exact hP.2 U hU hco
        simp only [List.append_nil] at hpost
        simp [hpost]
      · exact le_rfl
  refine Sqr.bind' fun qr ↦ ?_
  refine ((readFsSpec I.toChalIface (Inv := InvQR qr) (T := 0) h0 h0 nBind).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun rb ↦ ?_
  refine (Spec.require (c := rb = rowBind qr.2 ∧ qr.2.length = L.t ∧ qr.2.all (fun r ↦ r.length == 32))
    (Post := fun _ h ↦ InvQR qr (commits h)) (fun _ hP _ ↦ hP)).bind' fun _ ↦ ?_
  refine (I.sepSpec (InvQR qr) εmax 0).bind' fun _ ↦ ?_
  refine ((I.grpSpecT TLam 0 hTLam (InvQR qr)
    (fun u cs ↦ InvQR qr cs ∧ ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d',
      coefQ2 L W σ y y' zz.1 zz.2 (qPos L qr.1) (vals hi (qPos L qr.1) qr.2) U ≠ 0 →
      glued2 L W zz.1 zz.2 (u 0) (qPos L qr.1) U ≠ gluedC2 σ y y' (u 0) (vals hi (qPos L qr.1) qr.2))
    (eLamT L TLam (jl n' A' L.d')) heL fun cs hI ↦
      (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans
        (lamBad_escape_le L TLam (nxt cs) W σ y y' A' zz.1 zz.2 (qPos L qr.1) (vals hi (qPos L qr.1) qr.2) hgap)).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) heLT le_rfl le_rfl).bind' fun lv ↦ ?_
  exact (Spec.ret (Post := fun o h ↦ (commits h).length = i + 2 ∧
    TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' o)
    ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, lv.getD 0 0,
      ∑ k : Fin L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k⟩).mono
    (fun h hp ↦ ⟨hp.1.1, hp.1.2.1, fun U hU hgl ↦ by
      rw [gluedCSum_eq] at hgl
      have hco0 : coefQ2 L W σ y y' zz.1 zz.2 (qPos L qr.1) (vals hi (qPos L qr.1) qr.2) U = 0 := by
        by_contra hne
        exact hp.2 U hU hne hgl
      have hq0 := congrFun hco0 0
      simp only [coefQ2, Fin.cons_zero, Pi.zero_apply] at hq0
      exact ⟨sub_eq_zero.mp hq0, hp.1.2.2 U hU hco0⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Prog
section Adaptive
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound VerifierProgram Finset Lvm.E2V Lvm6 Lvm6.Params17BS
open scoped ENNReal
namespace ASpec
end ASpec
def drawDig (h : ℕ) (y : E2) (u : ℕ) : Fin (2 ^ h) :=
  ⟨e2Nat y / (2 ^ h) ^ u % 2 ^ h, Nat.mod_lt _ (by positivity)⟩
theorem noGrind_after {α : Type} : ∀ {p : VerifierProgram α} {l : List Ev} {q : VerifierProgram α},
    p.NoGrind → p.after l = some q → q.NoGrind
  | p, [], q, hng, ha => by simp [after] at ha; subst ha; exact hng
  | p, e :: es, q, hng, ha => by
    cases p with
    | ret _ => simp [after] at ha
    | fail => simp [after] at ha
    | read k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (hng _) ha
    | sample k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (hng _) ha
    | grind _ _ => exact False.elim hng
    | commit ht w k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (p := k) hng ha.2
    | query _ _ k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (hng _) ha
theorem reach_noGrind_zero {α : Type} {p : VerifierProgram α} (hng : p.NoGrind)
    (h₀ l : List Ev) (hr : p.Reach h₀ l) : grindBits l = 0 := by
  induction hr with
  | nil => rfl
  | read _ _ _ ih => simp [grindBits, ih]
  | sample _ _ _ ih => simp [grindBits, ih]
  | commit _ _ _ _ ih => simp [grindBits, ih]
  | query _ _ _ ih => simp [grindBits, ih]
  | grind _ ha _ => exact False.elim (noGrind_after hng ha)
theorem noGrind_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : p.NoGrind) (hf : ∀ a, (f a).NoGrind) : (p.bind f).NoGrind := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => intro x; exact ih x (hp x)
  | sample k ih => intro c; exact ih c (hp c)
  | grind _ _ => exact False.elim hp
  | commit _ _ k ih => exact ih hp
  | query _ _ k ih => intro r; exact ih r (hp r)
end Adaptive
end Lvm6.Whir
end
