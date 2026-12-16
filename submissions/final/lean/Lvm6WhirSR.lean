-- New for L14 (the slack package on shape B, B_FRAC): the challenge field's group rule at a PoW threshold `T` (a
-- ground draw passes iff its 64-bit lane is `< T`, probability `thrP T = T/2^64`), and a WHIR level's fold rounds at a
-- threshold: `Lvm6WhirRound`'s `roundP`/`roundSpecJ`/`roundsSpecJ` and `Lvm6WhirExc`'s `roundSpecU`/`roundsSpecU`
-- with the group `I.grpT T 1` and the escape `eRoundT F T p` (`Lvm6WhirNumT`) in place of `I.grp g 1` and `eRound F g p`.
import Lvm6WhirExc
import Lvm6WhirNumT
import Lvm6FSGroupT

/-!
# Groups and fold rounds at a threshold (B_FRAC)

* `grpTE F T k P`: **a threshold group's escape** for the bad values `P ⊆ F^(k+1)`: `thrP T · |P| / |F|^(k+1)`;
  `grpTE_two_pow`: at `T = 2^(64−g)` it is `grpE F g k P`.
* `ChalIfaceT F`: a `ChalIface` with a threshold group `grpT T k` and its rule `grpSpecT` (from an invariant of the
  commitments to good values, escape `e` whenever `grpTE` of the bad values is at most `e`, for `T ≤ 2^64`).
* `chalE2T`: the deployed instance (`chalE2` with `grp6T`, `grp6TSpec`).
* `roundPT I T`, `roundsPT I T j`: a fold round (four reads, a threshold group of two values) and `j` of them;
  **`roundSpecJT`**, **`roundsSpecJT`** (doom), **`roundSpecUT`**, **`roundsSpecUT`** (the extractor's `GoodRs`
  unconditionally): `roundSpecJ`, `roundsSpecJ`, `roundSpecU`, `roundsSpecU` with escape `eRoundT F T (par s)`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

/-! ## The threshold group rule -/

open Classical in
/-- **A threshold group's escape** for the bad values `P ⊆ F^(k+1)`: `thrP T · |P| / |F|^(k+1)`. -/
noncomputable def grpTE (F : Type) [Fintype F] (T k : ℕ) (P : (Fin (k + 1) → F) → Prop) : ℝ≥0∞ :=
  thrP T * (((univ.filter P).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ (k + 1))

/-- `grpTE` with any decidability instance of the bad set. -/
theorem grpTE_eq (F : Type) [Fintype F] (T k : ℕ) (P : (Fin (k + 1) → F) → Prop) [DecidablePred P] :
    grpTE F T k P = thrP T * (((univ.filter P).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ (k + 1)) := by
  unfold grpTE
  congr 4
  exact Finset.filter_congr_decidable _ _ _

/-- `grpTE` is monotone in the bad set. -/
theorem grpTE_mono (F : Type) [Fintype F] {T k : ℕ} {P Q : (Fin (k + 1) → F) → Prop} (h : ∀ u, P u → Q u) :
    grpTE F T k P ≤ grpTE F T k Q := by
  classical
  unfold grpTE
  refine mul_le_mul' le_rfl (ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ ?_)) _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact h u hu

/-- At `T = 2^(64−g)` the threshold escape is the `g`-bit one. -/
theorem grpTE_two_pow (F : Type) [Fintype F] {g : ℕ} (hg : g ≤ 64) (k : ℕ) (P : (Fin (k + 1) → F) → Prop) :
    grpTE F (2 ^ (64 - g)) k P = grpE F g k P := by
  rw [grpTE, grpE, thrP_two_pow hg, mul_div_assoc]

/-- **The challenge field with threshold groups**: a `ChalIface` and the group `grpT T k` (`k + 1` values, the ground
draw's lane `< T`) with its rule. -/
structure ChalIfaceT (F : Type) [Field F] [Fintype F] [DecidableEq F] extends ChalIface F where
  /-- The group at threshold `T`: its `k + 1` values. -/
  grpT : ℕ → ℕ → VerifierProgram (List F)
  /-- **The threshold group rule**: from an invariant of the commitments, the values are good, escape `e`. -/
  grpSpecT : ∀ (T k : ℕ), T ≤ 2 ^ 64 → ∀ (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (k + 1) → F) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞), e < 1 →
    (∀ cs, Inv cs → grpTE F T k (fun u ↦ ¬ Good u cs) ≤ e) →
    Spec (grpT T k) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) e 0 0

/-- `Lvm6FSGroupT.grpET` is `grpTE` over `E2`. -/
theorem grpET_eq_grpTE (T k : ℕ) (P : (Fin (k + 1) → E2) → Prop) : grpET T k P = grpTE E2 T k P := by
  classical
  rw [grpET, grpTE, thrP_eq, mul_div_assoc]

/-- **The deployed challenge field with threshold groups**: `chalE2` and F1's `grp6T`/`grp6TSpec`. -/
noncomputable def chalE2T : ChalIfaceT E2 :=
  { chalE2 with
    grpT := grp6T
    grpSpecT := fun T k hT Inv Good e he hesc ↦
      grp6TSpec T k hT Inv Good e he fun cs hI ↦ (grpET_eq_grpTE T k _).le.trans (hesc cs hI) }

theorem chalE2T_toChal : chalE2T.toChalIface = chalE2 := rfl

/-- Control: the threshold rule is not vacuous: at `T = 0` every group escapes with `0`, at `T = 2^64` (every lane
passes) the full value set escapes with `1`. -/
theorem grpTE_zero_full (k : ℕ) : grpTE E2 0 k (fun _ ↦ True) = 0 ∧ grpTE E2 (2 ^ 64) k (fun _ ↦ True) = 1 := by
  rw [← grpET_eq_grpTE, ← grpET_eq_grpTE]
  exact grpET_zero_full k

/-! ## The fold rounds at a threshold -/

section Rounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (I : ChalIfaceT F) {n m : ℕ} (dom : Fin n ↪ F)
  {εmax : ℝ≥0∞}

/-- **A fold round**: `u₀, w, c₀, c₁`, then `(α, β)` as one ground group at PoW threshold `T` (`lane < T`). -/
def roundPT (T : ℕ) : VerifierProgram (Rnd F) :=
  readF I.toChalIface >>= fun u₀ ↦ readF I.toChalIface >>= fun w ↦ readF I.toChalIface >>= fun c₀ ↦ readF I.toChalIface >>= fun c₁ ↦
    I.grpT T 1 >>= fun v ↦ pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩


/-- `j` fold rounds. -/
def roundsPT (T : ℕ) : ℕ → VerifierProgram (List (Rnd F))
  | 0 => pure []
  | j + 1 => roundPT I T >>= fun r ↦ roundsPT T j >>= fun rs ↦ pure (r :: rs)


/-- One fold round, framed by an invariant `J` of the commitments (the rounds commit nothing). -/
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


/-- The fold rounds of a level, framed by an invariant `J` of the commitments. Only the rounds run,
`s ∈ [t, t + j)`, carry hypotheses. -/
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


/-- **One fold round with the extractor's conjunct** (`b = true`: `roundSpecJ`'s doom as well): from `J` (and,
when `b`, `TViol` at `A − 1`) to `J`, (when `b`) the doom at `A`, and **`RGood` unconditionally**; the escape
is `eRound g p`, as `roundSpecJ`'s. -/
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


/-- **The fold rounds of a level with the extractor's conjunct**: `roundsSpecJ` with its doom under `b = true`,
and `GoodRs` at W1's thresholds `(par s).A` **unconditionally**; escapes as `roundsSpecJ`'s. -/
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
