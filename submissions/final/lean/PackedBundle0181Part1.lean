import PackedBundle0145
import PackedBundle0178
import PackedBundle0171Part1
import PackedBundle0116
import PackedBundle0111
import PackedBundle0176

section ScopeLvm6WhirSR
-- New for L14 (the slack package on shape B, B_FRAC): the challenge field's group rule at a PoW threshold `T` (a
-- ground draw passes iff its 64-bit lane is `< T`, probability `thrP T = T/2^64`), and a WHIR level's fold rounds at a
-- threshold: `Lvm6WhirRound`'s `roundP`/`roundSpecJ`/`roundsSpecJ` and `Lvm6WhirExc`'s `roundSpecU`/`roundsSpecU`
-- with the group `I.grpT T 1` and the escape `eRoundT F T p` (`Lvm6WhirNumT`) in place of `I.grp g 1` and `eRound F g p`.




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

end ScopeLvm6WhirSR

section ScopeSubfield32XDesc




set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.X
open Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner

section

variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι] (b : Module.Basis ι BF64 F)

/-! ## One lane over an extension of `K` -/

/-- A `K`-component of a codeword is the codeword of the components. -/
theorem encN_coord (i : ι) {k : ℕ} (c : Fin k → F) (j : ℕ) :
    b.coord i (encN Lvm6.Subfield32.point c j) = encN Lvm6.Subfield32.point (fun x ↦ b.coord i (c x)) j := by
  have h : ∀ (w : BF64) (z : F), z * algebraMap BF64 F w = w • z := fun w z ↦ by
    rw [Algebra.smul_def, mul_comm]
  simp only [encN, map_sum, h, LinearMap.map_smul, smul_eq_mul, Algebra.algebraMap_self_apply]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- **The extractor's lane decoder over `F`**: FD1 on each `K`-component, recombined in the basis. -/
noncomputable def fd1F (N ℓ : ℕ) (S : List ℕ) (v : ℕ → F) (x : ℕ) : F :=
  ∑ i, Lvm6.Subfield32.FD.fd1 N ℓ S (fun j ↦ b.coord i (v j)) x • b i

/-- **FD1 over `F`**: one error on `S` of an `F`-valued codeword is corrected in every component. -/
theorem fd1F_correct {N ℓ k : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) {S : List ℕ} {v : ℕ → F}
    {c : Fin k → F} (hnd : S.Nodup) (hlen : S.length = k + 2) (hS : ∀ j ∈ S, j < 2 ^ ℓ)
    (he : ∃ e, ∀ j ∈ S, j ≠ e → v j = encN Lvm6.Subfield32.point c j) :
    ∀ x < 2 ^ ℓ, fd1F b N ℓ S v x = if hx : x < k then c ⟨x, hx⟩ else 0 := by
  obtain ⟨e, he⟩ := he
  intro x hx
  have h1 : ∀ i, Lvm6.Subfield32.FD.fd1 N ℓ S (fun j ↦ b.coord i (v j)) x =
      if hx : x < k then b.coord i (c ⟨x, hx⟩) else 0 := fun i ↦
    Lvm6.Subfield32.FD.fd1_correct (c := fun x ↦ b.coord i (c x)) hN hN64 ⟨hnd, hlen, hS, e, fun j hj hje ↦ by
      show b.coord i (v j) = _
      rw [he j hj hje, encN_coord]⟩ x hx
  simp only [fd1F, h1]
  split_ifs with hk
  · simp only [Module.Basis.coord_apply]
    exact b.sum_repr _
  · simp

/-! ## Tuples as Lvm6.Subfield32.Whir.novel-basis codewords -/

/-- A polynomial of degree `≤ d < 2^ℓ` has Lvm6.Subfield32.Whir.novel-basis coefficients. -/
theorem exists_novel {ℓ d : ℕ} (hℓ : ℓ ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ) (P : F[X]) (hP : P.natDegree ≤ d) :
    ∃ c : Fin (d + 1) → F, P = ∑ x : Fin (d + 1), C (c x) * novM Lvm6.Subfield32.point x :=
  novel_expand (Lvm6.Subfield32.point_injOn_N hℓ) (d + 1) hd P (by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    have : d + 1 ≤ j := by exact_mod_cast hj
    exact coeff_eq_zero_of_natDegree_lt (by omega))

/-- A word on `Fin n` read at position `j : ℕ` (zero outside). -/
def wAtN {n : ℕ} (w : Fin n → F) (j : ℕ) : F := if h : j < n then w ⟨j, h⟩ else 0

variable {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}

theorem eval_dom (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) {k : ℕ} (c : Fin k → F)
    (j : Fin (2 ^ ℓ)) : (∑ x : Fin k, C (c x) * novM Lvm6.Subfield32.point x).eval (dom j) = encN Lvm6.Subfield32.point c j := by
  rw [hdom, encN_eq_eval]

/-! ## One round -/

open Classical in
/-- The witness's loss set: agreement columns of `P` where a half disagrees with `Q`. -/
noncomputable def lossSet {m : ℕ} (dom : Fin (2 ^ ℓ) ↪ F) (Q : Wd F (2 ^ ℓ) (m + 1)) (α β : F)
    (P U V : Tup F m) : Finset (Fin (2 ^ ℓ)) :=
  (agree dom P (foldQ dom α β Q)).filter fun x ↦
    ∃ r, (U r).eval (dom x) ≠ Q (Fin.cons true r) x ∨ (V r).eval (dom x) ≠ Q (Fin.cons false r) x

theorem eval_joinT_of_good {m : ℕ} {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P U V : Tup F m}
    {x : Fin (2 ^ ℓ)} (hx : x ∈ agree dom P (foldQ dom α β Q)) (hb : x ∉ lossSet dom Q α β P U V) :
    ∀ v, (joinT V U v).eval (dom x) = Q v x := by
  classical
  simp only [lossSet, Finset.mem_filter, not_and, not_exists, not_or, ne_eq, not_not] at hb
  have h := hb hx
  exact forall_cube_succ.2 ⟨fun u ↦ by rw [joinT_false]; exact (h u).2,
    fun u ↦ by rw [joinT_true]; exact (h u).1⟩

/-- **One error on `S`**: off the witness's loss column, the unfolded word is the codeword of the halves. -/
theorem oneErr_of_witness (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) {d m : ℕ}
    {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P U V : Tup F m}
    (hw : IsWitness dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d α β P U V)
    {S : List ℕ} (hS : ∀ j ∈ S, ∃ h : j < 2 ^ ℓ, (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q))
    (v : Fin (m + 1) → Bool) {k : ℕ} {c : Fin k → F}
    (hc : joinT V U v = ∑ x : Fin k, C (c x) * novM Lvm6.Subfield32.point x) :
    ∃ e, ∀ j ∈ S, j ≠ e → wAtN (Q v) j = encN Lvm6.Subfield32.point c j := by
  classical
  have hl : (lossSet dom Q α β P U V).card ≤ 1 := hw.2.2.2
  have tail : ∀ j (h : j < 2 ^ ℓ), (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q) →
      (⟨j, h⟩ : Fin (2 ^ ℓ)) ∉ lossSet dom Q α β P U V → wAtN (Q v) j = encN Lvm6.Subfield32.point c j := by
    intro j h hA hb
    rw [wAtN, dite_cond_eq_true (eq_true h), ← eval_joinT_of_good hA hb v, hc, eval_dom hdom]
  by_cases hne : (lossSet dom Q α β P U V).Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    refine ⟨x0.val, fun j hj hje ↦ ?_⟩
    obtain ⟨h, hA⟩ := hS j hj
    exact tail j h hA fun hm ↦ hje (congrArg Fin.val (Finset.card_le_one.1 hl _ hm _ hx0))
  · refine ⟨0, fun j hj _ ↦ ?_⟩
    obtain ⟨h, hA⟩ := hS j hj
    exact tail j h hA fun hm ↦ hne ⟨_, hm⟩

/-- **`descend6`, one round**: on the first `d + 3` agreement positions of the decoded folded tuple,
FD1 returns the Lvm6.Subfield32.Whir.novel-basis coefficients of the MCA witness's halves, lane by lane. -/
theorem descend6 {N d m : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64)
    (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F}
    {P U V : Tup F m}
    (hw : IsWitness dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d α β P U V)
    {S : List ℕ} (hnd : S.Nodup) (hlen : S.length = d + 3)
    (hS : ∀ j ∈ S, ∃ h : j < 2 ^ ℓ, (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q))
    (v : Fin (m + 1) → Bool) {c : Fin (d + 1) → F}
    (hc : joinT V U v = ∑ x : Fin (d + 1), C (c x) * novM Lvm6.Subfield32.point x) :
    ∀ x < 2 ^ ℓ, fd1F b N ℓ S (wAtN (Q v)) x = if hx : x < d + 1 then c ⟨x, hx⟩ else 0 :=
  fd1F_correct b hN hN64 hnd (by omega) (fun j hj ↦ (hS j hj).1) (oneErr_of_witness hdom hw hS v hc)

/-- **The decoded tuple re-enters W1's invariant** one column lower: degree `≤ d`, agreement
`≥ A − 1` with the unfolded word, and the pulled-back predicate holds for it. -/
theorem descend6_inv {d m A : ℕ} {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P U V : Tup F m}
    (hw : IsWitness dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d α β P U V)
    (hA : A ≤ (agree dom P (foldQ dom α β Q)).card) {B : Tup F (m + 1) → Prop} :
    DegLE d (joinT V U) ∧ A - 1 ≤ (agree dom (joinT V U) Q).card ∧
      (pullT dom Q A d α β B P → B (joinT V U)) := by
  classical
  obtain ⟨hU, hV, -, hl⟩ := hw
  have hV' : DegLE d V := fun r ↦ (hV r).trans (Nat.sub_le d 1)
  refine ⟨degLE_joinT hV' hU, ?_, fun hp ↦ hp hA _ (nearT_joinT dom ⟨hV', hU, ?_⟩)⟩
  · have hsub : agree dom P (foldQ dom α β Q) ⊆ agree dom (joinT V U) Q ∪ lossSet dom Q α β P U V := by
      intro x hx
      by_cases hb : x ∈ lossSet dom Q α β P U V
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ ((mem_agree dom _ _ _).2 (eval_joinT_of_good hx hb))
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hl' : (lossSet dom Q α β P U V).card ≤ 1 := hl
    omega
  · refine le_trans (le_of_eq (congrArg Finset.card ?_)) hl
    ext x
    simp only [Finset.mem_filter]
    exact and_congr Iff.rfl (exists_congr fun r ↦ or_comm)

/-- **Consistency with W1's invariant**: under `TViol` at `A − 1`, the decoded tuple violates the claim. -/
theorem descend6_viol {d m A : ℕ} {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P U V : Tup F m}
    (hw : IsWitness dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d α β P U V)
    (hA : A ≤ (agree dom P (foldQ dom α β Q)).card) {W : Tup F (m + 1) → F} {σ : F}
    {B : Tup F (m + 1) → Prop} (hv : TViol dom Q W σ (A - 1) d B) (hp : pullT dom Q A d α β B P) :
    W (joinT V U) ≠ σ :=
  let h := descend6_inv hw hA (B := B)
  hv _ h.1 h.2.1 (h.2.2 hp)

/-- **The witness exists** outside W1's exceptional pairs (the escape `card_foldEsc_le` prices). -/
theorem witness_of_good [Fintype F] {d A m : ℕ} {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F}
    (hg : (α, β) ∉ excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d A)
    {P : Tup F m} (hP : DegLE d P) (hA : A ≤ (agree dom P (foldQ dom α β Q)).card) :
    ∃ U V, IsWitness dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d α β P U V := by
  by_contra h
  exact hg ((mem_excSet _ _ _ _ _ _).2 ⟨P, hP, hA, h⟩)

/-! ## The agreement set -/

open Classical in
/-- **The extractor's `S`**: the first `k + 2` positions `j < 2^ℓ` where `good` holds. -/
noncomputable def agreeS (ℓ k : ℕ) (good : ℕ → Prop) : List ℕ :=
  ((List.range (2 ^ ℓ)).filter fun j ↦ decide (good j)).take (k + 2)

theorem agreeS_spec {k m : ℕ} {good : ℕ → Prop} {T : Tup F m} {w : Wd F (2 ^ ℓ) m}
    (hg : ∀ j (h : j < 2 ^ ℓ), good j ↔ (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom T w)
    (hA : k + 2 ≤ (agree dom T w).card) :
    (agreeS ℓ k good).Nodup ∧ (agreeS ℓ k good).length = k + 2 ∧
      ∀ j ∈ agreeS ℓ k good, ∃ h : j < 2 ^ ℓ, (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom T w := by
  classical
  have hmem : ∀ j, j ∈ (List.range (2 ^ ℓ)).filter (fun j ↦ decide (good j)) ↔
      ∃ h : j < 2 ^ ℓ, (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom T w := by
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hg j h1).1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (hg j h1).2 h2⟩⟩
  have hcard : (agree dom T w).card ≤ ((List.range (2 ^ ℓ)).filter (fun j ↦ decide (good j))).length := by
    rw [← Finset.card_map Fin.valEmbedding]
    refine (Finset.card_le_card fun x hx ↦ ?_).trans (List.toFinset_card_le _)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    exact List.mem_toFinset.2 ((hmem a).2 ⟨a.2, ha⟩)
  refine ⟨((List.nodup_range).filter _).sublist (List.take_sublist _ _), ?_,
    fun j hj ↦ (hmem j).1 (List.mem_of_mem_take hj)⟩
  rw [agreeS, List.length_take]
  convert min_eq_left (hA.trans hcard)

/-! ## A level: the rounds last to first -/

/-- The word folded by the challenges `ch`, first round first (W1's `foldsQ` on the pairs `(α, β)`). -/
def foldsQX {n m : ℕ} (dom : Fin n ↪ F) : (j : ℕ) → List (F × F) → Wd F n (m + j) → Wd F n m
  | 0, _, Q => Q
  | j + 1, ch, Q => foldsQX dom j ch.tail (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q)

/-- A decoded tuple as the extractor holds it: Lvm6.Subfield32.Whir.novel-basis coefficients per lane. -/
abbrev CT (F : Type) (m : ℕ) : Type := (Fin m → Bool) → ℕ → F

/-- `Tc` holds the coefficients of `T` (degree `≤ d`). -/
def RepT {m : ℕ} (d : ℕ) (Tc : CT F m) (T : Tup F m) : Prop :=
  ∀ u, T u = ∑ x : Fin (d + 1), C (Tc u x) * novM Lvm6.Subfield32.point x

/-- The positions where the tuple's values (from its coefficients) agree with the word `w`. -/
def goodAt {m : ℕ} (d : ℕ) (Tc : CT F m) (w : Wd F (2 ^ ℓ) m) (j : ℕ) : Prop :=
  ∀ u, encN Lvm6.Subfield32.point (fun x : Fin (d + 1) ↦ Tc u x) j = wAtN (w u) j

/-- **One descent round** of the extractor: `S` = the first `d + 3` positions where the decoded tuple
agrees with the folded word, then FD1 on every lane of the unfolded word. -/
noncomputable def stepD {m : ℕ} (N d : ℕ) (dom : Fin (2 ^ ℓ) ↪ F) (Q : Wd F (2 ^ ℓ) (m + 1))
    (ch : F × F) (Tc : CT F m) : CT F (m + 1) :=
  fun v x ↦ fd1F b N ℓ (agreeS ℓ (d + 1) (goodAt d Tc (foldQ dom ch.1 ch.2 Q))) (wAtN (Q v)) x

/-- **A level's descent**: `j` rounds, the last round decoded first. -/
noncomputable def descD {m : ℕ} (N d : ℕ) (dom : Fin (2 ^ ℓ) ↪ F) :
    (j : ℕ) → List (F × F) → Wd F (2 ^ ℓ) (m + j) → CT F m → CT F (m + j)
  | 0, _, _, Tc => Tc
  | j + 1, ch, Q, Tc => stepD b N d dom Q (ch.headD (0, 0))
      (descD N d dom j ch.tail (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q) Tc)

/-- **The MCA conditions of a level** at start agreement `a`: round `s` (of `j`) is outside W1's
exceptional pairs at threshold `a − (j − 1 − s)`. -/
def GoodL [Fintype F] {m : ℕ} (d : ℕ) (dom : Fin (2 ^ ℓ) ↪ F) :
    (j : ℕ) → List (F × F) → Wd F (2 ^ ℓ) (m + j) → ℕ → Prop
  | 0, _, _, _ => True
  | j + 1, ch, Q, a =>
      GoodL d dom j ch.tail (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q) a ∧
        ch.headD (0, 0) ∉ excSet dom (fun u ↦ Q (Fin.cons true u)) (fun u ↦ Q (Fin.cons false u)) d (a - j)

/-- **`descend6` over a level**: from a tuple `T` of degree `≤ d` held as coefficients, agreeing with the
level's word folded by all `j` rounds on `a ≥ d + 3 + j` columns, and the rounds' MCA conditions, the
descent outputs the coefficients of a tuple `T₀` of degree `≤ d` agreeing with the level's committed word
on `a − j` columns. -/
theorem descD_correct [Fintype F] {m N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) :
    ∀ (j : ℕ) (ch : List (F × F)) (Q : Wd F (2 ^ ℓ) (m + j)) (a : ℕ) (Tc : CT F m)
      (T : Tup F m), d + 3 + j ≤ a → GoodL d dom j ch Q a → RepT d Tc T → DegLE d T →
      a ≤ (agree dom T (foldsQX dom j ch Q)).card →
      ∃ T₀ : Tup F (m + j), RepT d (descD b N d dom j ch Q Tc) T₀ ∧ DegLE d T₀ ∧
        a - j ≤ (agree dom T₀ Q).card
  | 0, _, _, _, _, T, _, _, hR, hT, hA => ⟨T, hR, hT, by simpa [foldsQX] using hA⟩
  | j + 1, ch, Q, a, Tc, T, hj, hG, hR, hT, hA => by
    classical
    obtain ⟨T₁, hR₁, hT₁, hA₁⟩ := descD_correct hN hN64 hd hdom j ch.tail
      (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q) a Tc T (by omega) hG.1 hR hT hA
    obtain ⟨U, V, hw⟩ := witness_of_good hG.2 hT₁ hA₁
    obtain ⟨hT₀, hA₀, -⟩ := descend6_inv hw hA₁ (B := fun _ ↦ True)
    refine ⟨joinT V U, fun v ↦ ?_, hT₀, by omega⟩
    obtain ⟨c, hc⟩ := exists_novel (by omega) hd (joinT V U v) (hT₀ v)
    obtain ⟨hnd, hlen, hS⟩ := agreeS_spec (k := d + 1)
      (good := goodAt d (descD b N d dom j ch.tail (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q) Tc)
        (foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q)) (dom := dom)
      (w := foldQ dom (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 Q) (T := T₁) (fun i h ↦ by
          have hR₁' : ∀ u, T₁ u = _ := hR₁
          simp only [goodAt, mem_agree, hR₁', eval_dom hdom, wAtN, h, ↓reduceDIte]) (by omega)
    have hdec := descend6 b hN hN64 hdom hw hnd hlen hS v hc
    rw [hc]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := hdec x (by omega)
    simp only [x.2, ↓reduceDIte] at hx
    simp only [descD, stepD, hx]

end

end Lvm6.Subfield32.X

end ScopeSubfield32XDesc
