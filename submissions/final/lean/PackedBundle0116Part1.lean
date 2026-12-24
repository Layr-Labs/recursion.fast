import PackedBundle0116
import PackedBundle0102
import PackedBundle0002
import PackedBundle0059

section ScopeLvm6WhirRound
-- New for lvm6 (WP W1, first slice). The fold rounds of one WHIR level as a specification of the
-- verifier language (season 1's `Spec` calculus), after leanVM `formal/lean_vm/LeanVM/Protocol/Whir/
-- Sound/{Folds,FoldRoundCwyz}.lean` @ fdb317982: four scalars `u₀, w, c₀, c₁`, then the pair
-- `(α, β)` as one ground group (`I.grp g 1`; F1's `grp6` when deployed, `Lvm6WhirE2`) in place of leanVM's
-- `grind` + two draws; the doom is the descent invariant `TViol` of `Lvm6WhirTuple`.




/-!
# The fold rounds of a level (W1)

* `Rnd F`: a round's message `(u₀, w, c₀, c₁)` and challenges `(α, β)`.
* `roundP I g`: the round's program: four reads (`readF`), a group of two values (`I.grp g 1`).
* `RoundPar`, `RoundOK q n d p`: a round's threshold `A`, CWYZ26 witness `(m, D, B)` and escape
  numerator `N` with `nAff + 2 jl n (A − 1) d q ≤ N`; `eRound g p = 2^-g N / |F|²`.
* **`roundSpec`**: one round, from `TViol` at `A − 1` to `TViol` at `A` for the fold, the folded
  weight and claim, and the pulled-back predicate; the ground pair's escape is `eRound`.
* `roundsP I g j`, **`roundsSpec`**: `j` rounds, round `t` at `par t`, the thresholds chained
  (`A_t ≤ A_{t+1} − 1`); `foldsQ`, `foldsW`, `foldsC`, `pulls`, `aOut` thread the word, weight,
  claim, predicate and threshold.
* `roundOK_of_foldRoundOK`: PARAM's `foldRoundOK` (leanVM's bodies) gives `RoundOK` at
  `q = 2^128`, `N = budget · 2^128` (M1's `foldRoundOK_sound`; `params_foldRoundOK` is `rfl`).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (I : ChalIface F)

/-! ## Reads -/

/-- One scalar, read as a value of `F`. -/
def readF : VerifierProgram F := VerifierProgram.readScalar >>= fun x ↦ pure (I.rd x)

/-- `k` scalars. -/
def readFs : ℕ → VerifierProgram (List F)
  | 0 => pure []
  | k + 1 => readF I >>= fun x ↦ readFs k >>= fun xs ↦ pure (x :: xs)

variable {εmax : ℝ≥0∞}

/-- A read keeps an invariant of the commitments. -/
noncomputable def readFSpec {Inv : List (ℕ × ℕ × Word) → Prop} {T : ℝ≥0∞} (hT : T ≤ εmax) :
    Spec (readF I) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax 0 T :=
  (Spec.readE (Post := fun _ h ↦ Inv (commits h))
      (fun h₀ x hI ↦ by rwa [commits_append_read]) hT).bind' fun x ↦
    Spec.ret (Post := fun (_ : F) h ↦ Inv (commits h)) (I.rd x)

/-- Reads keep an invariant of the commitments. -/
noncomputable def readFsSpec {Inv : List (ℕ × ℕ × Word) → Prop} {T : ℝ≥0∞} (hT : T ≤ εmax)
    (h0 : (0 : ℝ≥0∞) ≤ εmax) :
    (k : ℕ) → Spec (readFs I k) (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax
      (if k = 0 then T else 0) T
  | 0 => Spec.ret (Post := fun (_ : List F) h ↦ Inv (commits h)) []
  | k + 1 => by
    refine ((readFSpec I (Inv := Inv) (T := if k = 0 then T else 0) ?_).bind' fun x ↦
      (readFsSpec hT h0 k).bind' fun xs ↦
        Spec.ret (Post := fun (_ : List F) h ↦ Inv (commits h)) (x :: xs)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
    split_ifs
    · exact hT
    · exact h0

/-! ## One round -/

/-- A fold round's message and challenges. -/
structure Rnd (F : Type) where
  u₀ : F
  w : F
  c₀ : F
  c₁ : F
  α : F
  β : F

instance : Inhabited (Rnd F) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- **A fold round**: `u₀, w, c₀, c₁`, then `(α, β)` as one ground group of `g` bits. -/
def roundP (g : ℕ) : VerifierProgram (Rnd F) :=
  readF I >>= fun u₀ ↦ readF I >>= fun w ↦ readF I >>= fun c₀ ↦ readF I >>= fun c₁ ↦
    I.grp g 1 >>= fun v ↦ pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩

/-- A round's parameters: threshold, CWYZ26 witness, escape numerator. -/
structure RoundPar where
  A : ℕ
  mm : ℕ
  D : ℕ
  Bb : ℕ
  N : ℕ

/-- The round's hypotheses at field size `q`, `n` columns and degree `d`. -/
def RoundOK (q n d : ℕ) (p : RoundPar) : Prop :=
  n * d < (p.A - 1) * (p.A - 1) ∧ Admissible n d p.A p.mm p.D p.Bb ∧
    nAff q n d p.A p.mm p.D p.Bb + 2 * jl n (p.A - 1) d * (q : ℚ) ≤ p.N

/-- The ground pair's escape: `2^-g · N / |F|²`. -/
noncomputable def eRound (F : Type) [Fintype F] (g : ℕ) (p : RoundPar) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * (p.N : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 2

variable {n m : ℕ} (dom : Fin n ↪ F)

/-- The doom after a round, for the round `r`. -/
def roundPost (Qf : List (ℕ × ℕ × Word) → Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F)
    (A d : ℕ) (B : List (ℕ × ℕ × Word) → Tup F (m + 1) → Prop) (r : Rnd F)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol dom (foldQ dom r.α r.β (Qf cs)) (foldFn W r.α) (foldClaim σ r.α r.β r.u₀ r.w r.c₀ r.c₁) A d
    (pullT dom (Qf cs) A d r.α r.β (B cs))

open Classical in
/-- The round's bad pairs are at most `N`. -/
theorem card_roundBad_le {d : ℕ} {p : RoundPar} (hp : RoundOK (Fintype.card F) n d p)
    (Q : Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (B : Tup F (m + 1) → Prop)
    (hv : TViol dom Q W σ (p.A - 1) d B) (u₀ w c₀ c₁ : F) :
    (univ.filter fun u : Fin 2 → F ↦ ¬ TViol dom (foldQ dom (u 0) (u 1) Q) (foldFn W (u 0))
        (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d (pullT dom Q p.A d (u 0) (u 1) B)).card
      ≤ p.N := by
  classical
  have h := card_foldEsc_le dom Q W σ hp.1 hp.2.1 hv u₀ w c₀ c₁
  have hN : ((foldEsc dom Q W σ p.A d B u₀ w c₀ c₁).card : ℚ) ≤ p.N := h.trans hp.2.2
  have hinj : (univ.filter fun u : Fin 2 → F ↦ ¬ TViol dom (foldQ dom (u 0) (u 1) Q) (foldFn W (u 0))
        (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d (pullT dom Q p.A d (u 0) (u 1) B)).card ≤
      (foldEsc dom Q W σ p.A d B u₀ w c₀ c₁).card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ (u 0, u 1)) (fun u hu ↦ ?_) (fun u _ v _ huv ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [foldEsc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hu
    · simp only [Prod.mk.injEq] at huv
      funext i
      fin_cases i
      · exact huv.1
      · exact huv.2
  exact_mod_cast (Nat.cast_le.mpr hinj).trans hN

/-- One fold round, framed by an invariant `J` of the commitments (the rounds commit nothing). -/
noncomputable def roundSpecJ (J : List (ℕ × ℕ × Word) → Prop) (g : ℕ) (hg : g ≤ I.gmax) {d : ℕ}
    {p : RoundPar} (hp : RoundOK (Fintype.card F) n d p) (he : eRound F g p < 1)
    (heT : eRound F g p ≤ εmax) (Qf : List (ℕ × ℕ × Word) → Wd F n (m + 1))
    (W : Tup F (m + 1) →ₗ[F] F) (σ : F) (B : List (ℕ × ℕ × Word) → Tup F (m + 1) → Prop) :
    Spec (roundP I g)
      (fun h ↦ J (commits h) ∧ TViol dom (Qf (commits h)) W σ (p.A - 1) d (B (commits h)))
      (fun r h ↦ J (commits h) ∧ roundPost dom Qf W σ p.A d B r (commits h)) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  set Inv : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    J cs ∧ TViol dom (Qf cs) W σ (p.A - 1) d (B cs)
  unfold roundP
  refine (readFSpec I (Inv := Inv) h0).bind' fun u₀ ↦ (readFSpec I (Inv := Inv) h0).bind' fun w ↦
    (readFSpec I (Inv := Inv) h0).bind' fun c₀ ↦ (readFSpec I (Inv := Inv) h0).bind' fun c₁ ↦ ?_
  refine ((I.grpSpec g 1 hg Inv (fun u cs ↦ J cs ∧ TViol dom (foldQ dom (u 0) (u 1) (Qf cs))
      (foldFn W (u 0)) (foldClaim σ (u 0) (u 1) u₀ w c₀ c₁) p.A d
      (pullT dom (Qf cs) p.A d (u 0) (u 1) (B cs))) (eRound F g p) he fun cs hI ↦ ?_).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) heT le_rfl le_rfl).bind' fun v ↦ ?_
  · unfold grpE eRound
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

/-- **One fold round** (BLUEPRINT T3 in the doom calculus): from the descent invariant at
`A − 1`, the round returns `r` with the invariant at `A` for the fold by `(r.α, r.β)`, the folded
weight, the claim `foldClaim`, and `B` pulled back; the ground pair escapes within
`eRound g p ≤ εmax`. -/
noncomputable def roundSpec (g : ℕ) (hg : g ≤ I.gmax) {d : ℕ} {p : RoundPar}
    (hp : RoundOK (Fintype.card F) n d p) (he : eRound F g p < 1) (heT : eRound F g p ≤ εmax)
    (Qf : List (ℕ × ℕ × Word) → Wd F n (m + 1)) (W : Tup F (m + 1) →ₗ[F] F) (σ : F)
    (B : List (ℕ × ℕ × Word) → Tup F (m + 1) → Prop) :
    Spec (roundP I g) (fun h ↦ TViol dom (Qf (commits h)) W σ (p.A - 1) d (B (commits h)))
      (fun r h ↦ roundPost dom Qf W σ p.A d B r (commits h)) εmax 0 0 :=
  (roundSpecJ I dom (fun _ ↦ True) g hg hp he heT Qf W σ B).mono (fun _ h ↦ ⟨trivial, h⟩)
    (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

/-! ## The rounds of a level -/

/-- `j` fold rounds. -/
def roundsP (g : ℕ) : ℕ → VerifierProgram (List (Rnd F))
  | 0 => pure []
  | j + 1 => roundP I g >>= fun r ↦ roundsP g j >>= fun rs ↦ pure (r :: rs)

/-- The word folded by `j` rounds, first round first. -/
def foldsQ : (j : ℕ) → List (Rnd F) → Wd F n (m + j) → Wd F n m
  | 0, _, Q => Q
  | j + 1, rs, Q => foldsQ j rs.tail (foldQ dom (rs.headD default).α (rs.headD default).β Q)

/-- The weight folded by `j` rounds. -/
noncomputable def foldsW : (j : ℕ) → List (Rnd F) → (Tup F (m + j) →ₗ[F] F) → (Tup F m →ₗ[F] F)
  | 0, _, W => W
  | j + 1, rs, W => foldsW j rs.tail (foldFn W (rs.headD default).α)

/-- The claim after `j` rounds. -/
def foldsC : (j : ℕ) → List (Rnd F) → F → F
  | 0, _, σ => σ
  | j + 1, rs, σ =>
    let r := rs.headD default
    foldsC j rs.tail (foldClaim σ r.α r.β r.u₀ r.w r.c₀ r.c₁)

/-- The predicate pulled back through `j` rounds, round `t` at threshold `Ar t`. -/
def pulls (Ar : ℕ → ℕ) (d : ℕ) : (t j : ℕ) → List (Rnd F) → Wd F n (m + j) →
    (Tup F (m + j) → Prop) → Tup F m → Prop
  | _, 0, _, _, B => B
  | t, j + 1, rs, Q, B =>
    let r := rs.headD default
    pulls Ar d (t + 1) j rs.tail (foldQ dom r.α r.β Q) (pullT dom Q (Ar t) d r.α r.β B)

/-- The threshold after `j` rounds from `a`, round `t` producing `Ar t`. -/
def aOut (Ar : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | a, _, 0 => a
  | _, t, j + 1 => aOut Ar (Ar t) (t + 1) j

/-- The doom after `j` rounds. -/
def roundsPost (par : ℕ → RoundPar) (d : ℕ) (j t : ℕ) (Qf : List (ℕ × ℕ × Word) → Wd F n (m + j))
    (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ) (B : List (ℕ × ℕ × Word) → Tup F (m + j) → Prop)
    (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol dom (foldsQ dom j rs (Qf cs)) (foldsW j rs W) (foldsC j rs σ) (aOut (fun s ↦ (par s).A) a t j) d
    (pulls dom (fun s ↦ (par s).A) d t j rs (Qf cs) (B cs))

/-- The fold rounds of a level, framed by an invariant `J` of the commitments. Only the rounds run,
`s ∈ [t, t + j)`, carry hypotheses. -/
noncomputable def roundsSpecJ (J : List (ℕ × ℕ × Word) → Prop) (g : ℕ) (hg : g ≤ I.gmax) {d : ℕ}
    (par : ℕ → RoundPar) :
    (j t : ℕ) → (∀ s, t ≤ s → s < t + j → RoundOK (Fintype.card F) n d (par s)) →
      (∀ s, t ≤ s → s < t + j → eRound F g (par s) < 1) →
      (∀ s, t ≤ s → s < t + j → eRound F g (par s) ≤ εmax) →
      (∀ s, t ≤ s → s + 1 < t + j → (par s).A ≤ (par (s + 1)).A - 1) →
      (Qf : List (ℕ × ℕ × Word) → Wd F n (m + j)) → (W : Tup F (m + j) →ₗ[F] F) →
      (σ : F) → (a : ℕ) → (0 < j → a ≤ (par t).A - 1) →
      (B : List (ℕ × ℕ × Word) → Tup F (m + j) → Prop) →
      Spec (roundsP I g j)
        (fun h ↦ J (commits h) ∧ TViol dom (Qf (commits h)) W σ a d (B (commits h)))
        (fun rs h ↦ J (commits h) ∧ roundsPost dom par d j t Qf W σ a B rs (commits h)) εmax 0 0
  | 0, t, _, _, _, _, Qf, W, σ, a, _, B =>
    Spec.ret (Post := fun rs h ↦ J (commits h) ∧ roundsPost dom par d 0 t Qf W σ a B rs (commits h)) []
  | j + 1, t, hpar, he, heT, hchain, Qf, W, σ, a, ha, B =>
    ((roundSpecJ I dom J g hg (hpar t le_rfl (by omega)) (he t le_rfl (by omega))
        (heT t le_rfl (by omega)) Qf W σ B).mono
        (fun _ hv ↦ ⟨hv.1, hv.2.mono (ha (by omega)) le_rfl fun _ h ↦ h⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl).bind'
      fun r ↦ ((roundsSpecJ J g hg par j (t + 1)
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

/-- **The fold rounds of a level**: `j` rounds from round index `t`, each round `s ∈ [t, t + j)` at
`par s` (`RoundOK`, escape `eRound g (par s) ≤ εmax`), thresholds chained; from `TViol` at
`a ≤ A_t − 1` to `TViol` at `aOut` for the folded word, weight and claim, with the predicate pulled
back through every round. Lead `0`. -/
noncomputable def roundsSpec (g : ℕ) (hg : g ≤ I.gmax) {d : ℕ} (par : ℕ → RoundPar) (j t : ℕ)
    (hpar : ∀ s, t ≤ s → s < t + j → RoundOK (Fintype.card F) n d (par s))
    (he : ∀ s, t ≤ s → s < t + j → eRound F g (par s) < 1)
    (heT : ∀ s, t ≤ s → s < t + j → eRound F g (par s) ≤ εmax)
    (hchain : ∀ s, t ≤ s → s + 1 < t + j → (par s).A ≤ (par (s + 1)).A - 1)
    (Qf : List (ℕ × ℕ × Word) → Wd F n (m + j)) (W : Tup F (m + j) →ₗ[F] F)
    (σ : F) (a : ℕ) (ha : 0 < j → a ≤ (par t).A - 1)
    (B : List (ℕ × ℕ × Word) → Tup F (m + j) → Prop) :
    Spec (roundsP I g j) (fun h ↦ TViol dom (Qf (commits h)) W σ a d (B (commits h)))
      (fun rs h ↦ roundsPost dom par d j t Qf W σ a B rs (commits h)) εmax 0 0 :=
  (roundsSpecJ I dom (fun _ ↦ True) g hg par j t hpar he heT hchain Qf W σ a ha B).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

/-! ## PARAM's round check -/

/-- PARAM's `foldRoundOK` is M1's (leanVM's body, both). -/
theorem params_foldRoundOK : Lvm6.Params.foldRoundOK = foldRoundOK := rfl

/-- **A round of PARAM's table gives `RoundOK`** at `q = 2^128`, with numerator `budget · 2^128`. -/
theorem roundOK_of_foldRoundOK {κ R k Aend j mm D Bb budget : ℕ}
    (h : Lvm6.Params.foldRoundOK κ R k Aend j mm D Bb budget = true) :
    RoundOK (2 ^ 128) (roundN κ R) (roundD κ k) ⟨roundA k Aend j, mm, D, Bb, budget * 2 ^ 128⟩ := by
  rw [params_foldRoundOK] at h
  obtain ⟨hadm, hgap, hbud⟩ := foldRoundOK_sound h
  refine ⟨hgap, hadm, ?_⟩
  have hq : (0 : ℚ) < (2 : ℚ) ^ 128 := by positivity
  have hb : (qE : ℚ) = 2 ^ 128 := by norm_num [qE]
  rw [hb] at hbud
  push_cast
  have := (div_le_div_iff_of_pos_right (c := (2 : ℚ) ^ 128) hq).mpr hbud
  have e1 : ((2 : ℚ) ^ 128 * nAff (2 ^ 128) (roundN κ R) (roundD κ k) (roundA k Aend j) mm D Bb +
      2 * (jl (roundN κ R) (roundA k Aend j - 1) (roundD κ k) : ℚ) * (2 ^ 128) ^ 2) / 2 ^ 128 =
      nAff (2 ^ 128) (roundN κ R) (roundD κ k) (roundA k Aend j) mm D Bb +
        2 * (jl (roundN κ R) (roundA k Aend j - 1) (roundD κ k) : ℚ) * 2 ^ 128 := by
    field_simp
  have e2 : (budget : ℚ) * (2 ^ 128) ^ 2 / 2 ^ 128 = budget * 2 ^ 128 := by field_simp
  rw [e1, e2] at this
  exact_mod_cast this

end Lvm6.Whir

end ScopeLvm6WhirRound

section ScopeLvm6WhirLevel
-- New for lvm6 (WP W1, first slice). The interface of a WHIR level with a next one, after leanVM
-- `formal/lean_vm/LeanVM/Protocol/Whir/Sound/{LevelMid,Escape}.lean` @ fdb317982: the next
-- commitment, the folded lane's high part, the out-of-domain point (a ground group), its value, the
-- query message (positions and `λ`, one ground group), the openings, and the glued claim on the next
-- word. The code facts (domains, message map, OOD separation, positions) are the parameters
-- `TailIface` (the second half of `OpeningIface`); the doom is the descent invariant `TViol`.



/-!
# A level's interface (W1)

`TailIface F n n' m'`: the current level's domain `dom` (`n` columns) and degree `d` (every round's),
the next level's domain `dom'`, degree `d'` and `m'` lanes; a next tuple's message `key U`; its
polynomial on the current level `φ U` (the message part, linear, a function of `key U`); the high
part's polynomial `hp hi`; the candidate `cand hi U = φ U + hp hi` of degree `≤ d`; the OOD point
(`ko + 1` challenges) and its functional `ood z`, a function of `key`, separating distinct messages
at all but `δ |F|^ko` points; the positions `pos v` (`t` of them) from `kq + 1` challenges, with
`card_pos`: they all fall in `S` with probability `≤ (|S|/n)^t`.

* `glued L W z λ ps`, `gluedC σ y λ c`: the next level's weight and claim, `λ⁰` for the running
  claim, `λ¹` for the OOD claim, `λ^(k+2)` for the `k`-th consistency claim (leanVM's `gluedW`,
  `gluedV`).
* `nextB L A f B hi`: the descent predicate handed to the next level: if the candidate agrees with
  the folded word `f` on `≥ A` columns, it satisfies `B`.
* `tailP`: the program. **`tailSpec`**: from `TViol` for the folded word at `(A, d)` (the end of the
  level's fold rounds) to `TViol` for the next word at `(A', d')` with the glued weight and claim
  and `nextB`; the OOD group escapes within `eOod = 2^-gO C(L', 2) δ / |F|`, the query message
  within `eQry = 2^-gQ ((t + 1) L' / |F| + ((A − 1)/n)^t)`, `L' = jl n' A' d'`. Lead `0`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The one lane of a single-lane word. -/
def lane0 : Fin 0 → Bool := fun i ↦ i.elim0

theorem lane0_eq (r : Fin 0 → Bool) : r = lane0 := funext fun i ↦ i.elim0

/-- Evaluation of a single-lane tuple at a column. -/
noncomputable def evx {n : ℕ} (dom : Fin n ↪ F) (x : Fin n) : Tup F 0 →ₗ[F] F where
  toFun U := (U lane0).eval (dom x)
  map_add' U V := by simp
  map_smul' c U := by simp

/-- **The code facts of a level's interface.** -/
structure TailIface (F : Type) [Field F] [Fintype F] [DecidableEq F] (n n' m' : ℕ) where
  dom : Fin n ↪ F
  dom' : Fin n' ↪ F
  /-- The degree of the level's rounds and of the next level's. -/
  d : ℕ
  d' : ℕ
  /-- The message of a next tuple (the low parts every claim weighs). -/
  Msg : Type
  msgDec : DecidableEq Msg
  key : Tup F m' → Msg
  /-- A next tuple's polynomial on the current level, message part. -/
  φ : Tup F m' →ₗ[F] Tup F 0
  φ_key : ∀ U V, key U = key V → φ U = φ V
  /-- The high part: `nh` scalars, polynomial `hp hi`. -/
  nh : ℕ
  hp : List F → Tup F 0
  cand_deg : ∀ U hi, DegLE d' U → DegLE d (φ U + hp hi)
  /-- The OOD point, `ko + 1` challenges, and its functional. -/
  ko : ℕ
  ood : (Fin (ko + 1) → F) → Tup F m' →ₗ[F] F
  ood_key : ∀ z U V, key U = key V → ood z U = ood z V
  δ : ℕ
  ood_sep : ∀ U V, DegLE d' U → DegLE d' V → key U ≠ key V →
    (univ.filter fun z ↦ ood z U = ood z V).card ≤ δ * Fintype.card F ^ ko
  /-- The positions: `t` columns from `kq + 1` challenges. -/
  kq : ℕ
  t : ℕ
  pos : (Fin (kq + 1) → F) → Fin t → Fin n
  card_pos : ∀ S : Finset (Fin n), ((univ.filter fun v ↦ ∀ k, pos v k ∈ S).card : ℝ≥0∞) ≤
    (Fintype.card F : ℝ≥0∞) ^ (kq + 1) * ((S.card : ℝ≥0∞) / n) ^ t

variable {n n' m' : ℕ} (L : TailIface F n n' m')

/-- The candidate on the current level of a next tuple. -/
noncomputable def TailIface.cand (hi : List F) (U : Tup F m') : Tup F 0 := L.φ U + L.hp hi

/-- **The next level's weight**: `W ∘ φ + λ ood_z + Σ_k λ^(k+2) ev_{x_k} ∘ φ`. -/
noncomputable def glued (W : Tup F 0 →ₗ[F] F) (z : Fin (L.ko + 1) → F) (lam : F)
    (ps : Fin L.t → Fin n) : Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + lam • L.ood z + ∑ k : Fin L.t, lam ^ ((k : ℕ) + 2) • (evx L.dom (ps k) ∘ₗ L.φ)

/-- **The next level's claim**: `σ + λ y + Σ_k λ^(k+2) c_k`. -/
def gluedC {t : ℕ} (σ y lam : F) (c : Fin t → F) : F :=
  σ + lam * y + ∑ k : Fin t, lam ^ ((k : ℕ) + 2) * c k

/-- **The descent predicate handed to the next level.** -/
def nextB (A : ℕ) (f : Wd F n 0) (B : Tup F 0 → Prop) (hi : List F) : Tup F m' → Prop :=
  fun U ↦ A ≤ (agree L.dom (L.cand hi U) f).card → B (L.cand hi U)

/-- The interface's output. -/
structure TailOut (F : Type) (ko t n : ℕ) where
  hi : List F
  z : Fin (ko + 1) → F
  y : F
  ps : Fin t → Fin n
  lam : F
  c : Fin t → F

variable (I : ChalIface F)

/-- The query message's positions and `λ`. -/
def qPos (qv : List F) : Fin L.t → Fin n := L.pos fun k ↦ qv.getD k 0

def qLam (qv : List F) : F := qv.getD (L.kq + 1) 0

/-- **A level's interface** (FORMAT6 v2.2.1 §6.6 order): the high part, the next commitment
`(ht, wd)`, a bind, the OOD group (`gO` bits), its value, the query message (`gQ` bits: positions,
then `λ`), the openings of commitment `i`, and the values `vals` the verifier derives from the
opened rows. -/
def tailP (ht wd i gO gQ : ℕ)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (TailOut F L.ko L.t n) :=
  readFs I L.nh >>= fun hi ↦ I.sep >>= fun _ ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grp gO L.ko >>= fun zv ↦ readF I >>= fun y ↦
  I.grp gQ (L.kq + 1) >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦
  pure ⟨hi, gv zv, y, qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩

/-- The OOD group's escape: `2^-gO · C(L', 2) δ / |F|`. -/
noncomputable def eOod (g Lst : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * ((Lst.choose 2 * L.δ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)

/-- The query message's escape: `2^-gQ ((t + 1) L' / |F| + ((A − 1)/n)^t)`. -/
noncomputable def eQry (g Lst A : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * ((((L.t + 1) * Lst : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
    (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)

/-- The doom at the start of the interface. -/
def tailPre (i : ℕ) (Rd : List (ℕ × ℕ × Word) → Prop) (cur : List (ℕ × ℕ × Word) → Wd F n 0)
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A : ℕ) (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  cs.length = i + 1 ∧ Rd cs ∧ TViol L.dom (cur cs) W σ A L.d (B cs)

/-- The doom at the end of the interface: the next level's. -/
def tailPost (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ) (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (o : TailOut F L.ko L.t n) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol L.dom' (nxt cs) (glued L W o.z o.lam o.ps) (gluedC σ o.y o.lam o.c) A' L.d'
    (nextB L A (cur cs) (B cs) o.hi)

/-! ## The two groups' counts -/

/-- **OOD separation**: members of the next list with distinct messages differ at `z`. -/
def OodOK (z : Fin (L.ko + 1) → F) (g : Wd F n' m') (A' : ℕ) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', ∀ V ∈ tupleList L.dom' g A' L.d', L.key U ≠ L.key V →
    L.ood z U ≠ L.ood z V

open Classical in
/-- **The OOD group's bad points**: at most `C(L', 2) δ |F|^ko`. -/
theorem card_oodBad_le (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    (univ.filter fun z ↦ ¬ OodOK L z g A').card ≤
      (jl n' A' L.d').choose 2 * L.δ * Fintype.card F ^ L.ko := by
  set Ls := tupleList L.dom' g A' L.d'
  let bad : Finset (Tup F m') → Finset (Fin (L.ko + 1) → F) := fun s ↦
    univ.filter fun z ↦ ∃ U ∈ s, ∃ V ∈ s, L.key U ≠ L.key V ∧ L.ood z U = L.ood z V
  have hsub : (univ.filter fun z ↦ ¬ OodOK L z g A') ⊆ (Ls.powersetCard 2).biUnion bad := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OodOK, not_forall, not_not,
      exists_prop] at hz
    obtain ⟨U, hU, V, hV, hk, he⟩ := hz
    have hne : U ≠ V := fun h ↦ hk (h ▸ rfl)
    refine Finset.mem_biUnion.mpr ⟨{U, V}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hU
      · rw [Finset.mem_singleton.mp hx]; exact hV
    · exact Finset.card_pair hne
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨U, by simp, V, by simp, hk, he⟩
  have hbad : ∀ s ∈ Ls.powersetCard 2, (bad s).card ≤ L.δ * Fintype.card F ^ L.ko := by
    intro s hs
    obtain ⟨hsL, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨U, V, hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hU := (mem_tupleList _ _ _ _ U).mp (hsL (by simp))
    have hV := (mem_tupleList _ _ _ _ V).mp (hsL (by simp))
    by_cases hk : L.key U = L.key V
    · refine le_trans (le_of_eq (Finset.card_eq_zero.mpr ?_)) (Nat.zero_le _)
      refine Finset.filter_eq_empty_iff.mpr fun z _ ⟨a, ha, b, hb, hab, _⟩ ↦ hab ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hk]
    · refine le_trans (Finset.card_le_card fun z hz ↦ ?_) (L.ood_sep U V hU.1 hV.1 hk)
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨a, ha, b, hb, hab, he⟩ := hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact he
      · exact he.symm
      · exact absurd rfl hab
  calc (univ.filter fun z ↦ ¬ OodOK L z g A').card
      ≤ ((Ls.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Ls.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Ls.powersetCard 2, L.δ * Fintype.card F ^ L.ko := Finset.sum_le_sum hbad
    _ = Ls.card.choose 2 * (L.δ * Fintype.card F ^ L.ko) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_tupleList_le_jl L.dom' g A' L.d' hgap))
    _ = _ := by ring

omit [Fintype F] [DecidableEq F] in
theorem mem_agree0 {dom : Fin n ↪ F} {P : Tup F 0} {f : Wd F n 0} {x : Fin n} :
    x ∈ agree dom P f ↔ (P lane0).eval (dom x) = f lane0 x := by
  rw [mem_agree]
  exact ⟨fun h ↦ h lane0, fun h r ↦ by rw [lane0_eq r]; exact h⟩

/-- The coefficients of the glued claim's discrepancy as a polynomial in `λ`. -/
noncomputable def coefQ (W : Tup F 0 →ₗ[F] F) (σ y : F) (z : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n)
    (c : Fin L.t → F) (U : Tup F m') : Fin (L.t + 2) → F :=
  Fin.cons (W (L.φ U) - σ) (Fin.cons (L.ood z U - y) fun k ↦ evx L.dom (ps k) (L.φ U) - c k)

/-- The glued claim's discrepancy is the polynomial `Σ_j coefQ_j λ^j`. -/
theorem glued_sub (W : Tup F 0 →ₗ[F] F) (σ y lam : F) (z : Fin (L.ko + 1) → F)
    (ps : Fin L.t → Fin n) (c : Fin L.t → F) (U : Tup F m') :
    glued L W z lam ps U - gluedC σ y lam c =
      ∑ j : Fin (L.t + 2), coefQ L W σ y z ps c U j * lam ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [glued, gluedC, coefQ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, zero_add, pow_one]
  have hs : ∑ x : Fin L.t, ((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x : ℕ) + 1 + 1) =
      ∑ k : Fin L.t, lam ^ ((k : ℕ) + 2) * evx L.dom (ps k) (L.φ U) -
        ∑ k : Fin L.t, lam ^ ((k : ℕ) + 2) * c k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring

/-- The query message's semantic claim values: the folded word minus the high part. -/
noncomputable def qVals (f : Wd F n 0) (hi : List F) (ps : Fin L.t → Fin n) : Fin L.t → F :=
  fun k ↦ f lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k))

/-- The query message's bad values `(positions' challenges, λ)`. -/
def QBad (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y : F) (A A' : ℕ)
    (B : Tup F 0 → Prop) (hi : List F) (z : Fin (L.ko + 1) → F) (v : Fin (L.kq + 1) → F)
    (lam : F) : Prop :=
  ¬ TViol L.dom' g (glued L W z lam (L.pos v)) (gluedC σ y lam (qVals L f hi (L.pos v))) A' L.d'
    (nextB L A f B hi)

open Classical in
/-- **The query message's bad values**: at most `|F|^(kq+1) (t + 1) L' + |F| |F|^(kq+1) ((A − 1)/n)^t`
pairs (positions' challenges, `λ`): a list member with a nonzero discrepancy polynomial has at most
`t + 1` roots `λ`; a member with zero discrepancy is the one message consistent with the OOD answer,
of agreement `< A` with the folded word, and all positions fall in its agreement set. -/
theorem card_qryBad_le (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ y : F) (A A' : ℕ) (B : Tup F 0 → Prop) (hi : List F)
    (z : Fin (L.ko + 1) → F) (hv : TViol L.dom f W σ A L.d B) (hood : OodOK L z g A')
    (hgap : n' * L.d' < A' * A') :
    ((univ.filter fun u : Fin (L.kq + 2) → F ↦
        QBad L f g W σ y A A' B hi z (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 1) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
          (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) := by
  set Ls := tupleList L.dom' g A' L.d'
  set co := fun (v : Fin (L.kq + 1) → F) (U : Tup F m') ↦
    coefQ L W σ y z (L.pos v) (qVals L f hi (L.pos v)) U
  let PosBad : (Fin (L.kq + 1) → F) → Prop := fun v ↦
    ∃ U ∈ Ls, nextB L A f B hi U ∧ co v U = 0
  -- a witness of a bad pair
  have hwit : ∀ v lam, QBad L f g W σ y A A' B hi z v lam →
      ∃ U ∈ Ls, nextB L A f B hi U ∧ ∑ j : Fin (L.t + 2), co v U j * lam ^ (j : ℕ) = 0 := by
    intro v lam hb
    simp only [QBad, TViol, not_forall, not_not, exists_prop] at hb
    obtain ⟨U, hU, hag, hB, he⟩ := hb
    refine ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩, hB, ?_⟩
    rw [← glued_sub, he, sub_self]
  -- per positions: at most (t + 1) |Ls| + |F| [PosBad v] values λ
  have hlam : ∀ v, ((univ.filter fun lam ↦ QBad L f g W σ y A A' B hi z v lam).card : ℝ≥0∞) ≤
      (((L.t + 1) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0) := by
    intro v
    let R : Tup F m' → Finset F := fun U ↦
      univ.filter fun lam ↦ ∑ j : Fin (L.t + 2), co v U j * lam ^ (j : ℕ) = 0
    have hsub : (univ.filter fun lam ↦ QBad L f g W σ y A A' B hi z v lam) ⊆
        ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R) ∪ (if PosBad v then univ else ∅) := by
      intro lam hl
      obtain ⟨U, hU, hB, hz⟩ := hwit v lam (Finset.mem_filter.mp hl).2
      by_cases hc : co v U = 0
      · have hp : PosBad v := ⟨U, hU, hB, hc⟩
        simp [hp]
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hc⟩, ?_⟩)
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz
    have hR : ∀ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card ≤ L.t + 1 := by
      intro U hU
      have hne : ∃ j, co v U j ≠ 0 := by
        by_contra hall
        simp only [not_exists, ne_eq, not_not] at hall
        exact (Finset.mem_filter.mp hU).2 (funext hall)
      exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le (co v U) hne
    have h1 : ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card ≤ (L.t + 1) * jl n' A' L.d' :=
      calc _ ≤ ∑ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card := Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ Ls.filter fun U ↦ co v U ≠ 0, (L.t + 1) := Finset.sum_le_sum hR
        _ = (Ls.filter fun U ↦ co v U ≠ 0).card * (L.t + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ jl n' A' L.d' * (L.t + 1) := Nat.mul_le_mul_right _
            ((Finset.card_filter_le _ _).trans (card_tupleList_le_jl L.dom' g A' L.d' hgap))
        _ = _ := by ring
    calc ((univ.filter fun lam ↦ QBad L f g W σ y A A' B hi z v lam).card : ℝ≥0∞)
        ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R ∪ (if PosBad v then univ else ∅)).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card : ℝ≥0∞) +
            ((if PosBad v then univ else ∅ : Finset F).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := add_le_add (by exact_mod_cast h1) (by split_ifs <;> simp)
  -- the positions with a zero-discrepancy member all fall in one agreement set of size < A
  have hpos : ((univ.filter PosBad).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
    by_cases h0 : ∃ U₀ ∈ Ls, nextB L A f B hi U₀ ∧ W (L.φ U₀) = σ ∧ L.ood z U₀ = y
    · obtain ⟨U₀, hU₀, hB₀, hW₀, hy₀⟩ := h0
      set S := agree L.dom (L.cand hi U₀) f
      have hU₀' := (mem_tupleList _ _ _ _ U₀).mp hU₀
      have hS : S.card ≤ A - 1 := by
        by_contra hlt
        have hA : A ≤ S.card := by omega
        refine hv _ (L.cand_deg U₀ hi hU₀'.1) hA (hB₀ hA) ?_
        simp only [map_add, hWH, add_zero, hW₀]
      have hsub : univ.filter PosBad ⊆ univ.filter fun v ↦ ∀ k, L.pos v k ∈ S := by
        intro v hv'
        obtain ⟨U, hU, _, hc⟩ := (Finset.mem_filter.mp hv').2
        have hc0 := congrFun hc 0
        have hc1 := congrFun hc 1
        simp only [co, coefQ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at hc0
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have := congrFun hc (Fin.succ 0)
          simp only [co, coefQ, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at this
          exact hood U hU U₀ hU₀ hk (this.trans hy₀.symm)
        have hφ := L.φ_key U U₀ hkey
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        have := congrFun hc k.succ.succ
        simp only [co, coefQ, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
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
        refine Finset.filter_eq_empty_iff.mpr fun v _ ⟨U, hU, hB, hc⟩ ↦ h0 ⟨U, hU, hB, ?_, ?_⟩
        · have := congrFun hc 0
          simpa [co, coefQ, sub_eq_zero] using this
        · have := congrFun hc (Fin.succ 0)
          simpa [co, coefQ, sub_eq_zero] using this
      rw [this]
      simp
  -- sum over the positions' challenges
  have hsplit : (univ.filter fun u : Fin (L.kq + 2) → F ↦
        QBad L f g W σ y A A' B hi z (Fin.init u) (u (Fin.last _))).card =
      ∑ v : Fin (L.kq + 1) → F, (univ.filter fun lam ↦ QBad L f g W σ y A A' B hi z v lam).card := by
    rw [Finset.card_filter, ← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv, Fin.init_snoc, Fin.snoc_last]
  rw [hsplit, Nat.cast_sum]
  calc ∑ v : Fin (L.kq + 1) → F,
        ((univ.filter fun lam ↦ QBad L f g W σ y A A' B hi z v lam).card : ℝ≥0∞)
      ≤ ∑ v : Fin (L.kq + 1) → F, ((((L.t + 1) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0)) := Finset.sum_le_sum fun v _ ↦ hlam v
    _ = (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 1) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          Fintype.card F * ((univ.filter PosBad).card : ℝ≥0∞) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm (Fintype.card F : ℝ≥0∞)]
        push_cast
        ring
    _ ≤ _ := by gcongr

omit [Field F] [DecidableEq F] in
/-- A commitment appends its word. -/
theorem commits_append_commit (h : List Ev) (ht w : ℕ) (word : Word) :
    commits (h ++ [Ev.commit ht w word]) = commits h ++ [(ht, w, word)] := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

theorem ennr_div_pow (q : ℕ) (hq : q ≠ 0) (k : ℕ) (a : ℝ≥0∞) :
    a * (q : ℝ≥0∞) ^ k / (q : ℝ≥0∞) ^ (k + 1) = a / q := by
  rw [pow_succ, mul_comm ((q : ℝ≥0∞) ^ k) (q : ℝ≥0∞),
    ENNReal.mul_div_mul_right _ _ (by simp [hq]) (by simp)]

theorem ennr_div_pow' (q : ℕ) (hq : q ≠ 0) (k : ℕ) (a b : ℝ≥0∞) :
    ((q : ℝ≥0∞) ^ (k + 1) * a + q * ((q : ℝ≥0∞) ^ (k + 1) * b)) / (q : ℝ≥0∞) ^ (k + 2) =
      a / q + b := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by simp [hq]
  have hqt : (q : ℝ≥0∞) ≠ ⊤ := by simp
  have hk0 : (q : ℝ≥0∞) ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
  have hkt : (q : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := ENNReal.pow_ne_top hqt
  rw [ENNReal.add_div, show (q : ℝ≥0∞) ^ (k + 2) = (q : ℝ≥0∞) ^ (k + 1) * q from pow_succ _ _,
    ENNReal.mul_div_mul_left _ _ hk0 hkt, ← mul_assoc, mul_comm (q : ℝ≥0∞),
    mul_comm (_ * _) b, ENNReal.mul_div_cancel_right (mul_ne_zero hk0 hq0) (ENNReal.mul_ne_top hkt hqt)]

variable {εmax : ℝ≥0∞}

/-- **A WHIR level's interface, keeping its frame**: `tailSpec` with the commitments' length
`i + 2` and `Rd` also in the postcondition (as `roundSpecJ` keeps `J`), for the ladder. -/
noncomputable def tailSpecJ (ht wd i gO gQ : ℕ) (hgO : gO ≤ I.gmax) (hgQ : gQ ≤ I.gmax)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (Rd : List (ℕ × ℕ × Word) → Prop) (cur : List (ℕ × ℕ × Word) → Wd F n 0)
    (nxt : List (ℕ × ℕ × Word) → Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ : F) (A A' : ℕ)
    (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (hstab : ∀ cs c, cs.length = i + 1 → Rd cs →
      cur (cs ++ [c]) = cur cs ∧ B (cs ++ [c]) = B cs ∧ Rd (cs ++ [c]))
    (hread : ∀ h, (commits h).length = i + 2 → Rd (commits h) → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod L gO (jl n' A' L.d') < 1) (heOT : eOod L gO (jl n' A' L.d') ≤ εmax)
    (heQ : eQry L gQ (jl n' A' L.d') A < 1) (heQT : eQry L gQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailP L I ht wd i gO gQ vals) (fun h ↦ tailPre L i Rd cur W σ A B (commits h))
      (fun o h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
        tailPost L cur nxt W σ A A' B o (commits h)) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = i + 2 ∧ Rd cs ∧ TViol L.dom (cur cs) W σ A L.d (B cs)
  unfold tailP
  refine ((readFsSpec I (Inv := fun cs ↦ tailPre L i Rd cur W σ A B cs) (T := 0) h0 h0 L.nh).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi ↦ ?_
  refine (I.sepSpec (tailPre L i Rd cur W σ A B) εmax 0).bind' fun _ ↦ ?_
  refine (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd
    (fun h₀ word hP _ ↦ ?_) h0).bind' fun _ ↦ ?_
  · rw [commits_append_commit]
    obtain ⟨hl, hR, hT⟩ := hP
    obtain ⟨hc, hb, hr⟩ := hstab _ (ht, wd, word) hl hR
    exact ⟨by simp [hl], hr, by rw [hc, hb]; exact hT⟩
  refine (I.sepSpec D1 εmax 0).bind' fun _ ↦ ?_
  -- the OOD group
  refine ((I.grpSpec gO L.ko hgO D1 (fun u cs ↦ D1 cs ∧ OodOK L u (nxt cs) A')
    (eOod L gO (jl n' A' L.d')) heO fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heOT le_rfl
    le_rfl).bind' fun zv ↦ ?_
  · unfold grpE
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ gO * ((((jl n' A' L.d').choose 2 * L.δ : ℕ) : ℝ≥0∞) *
            (Fintype.card F : ℝ≥0∞) ^ L.ko) / (Fintype.card F : ℝ≥0∞) ^ (L.ko + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
            (t := univ.filter fun z ↦ ¬ OodOK L z (nxt cs) A') fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hI, h⟩
          · exact_mod_cast card_oodBad_le L (nxt cs) A' hgap
      _ = eOod L gO (jl n' A' L.d') := by rw [← mul_assoc, ennr_div_pow _ hq, eOod]
  -- its value
  refine ((readFSpec I (Inv := fun cs ↦ D1 cs ∧ OodOK L (gv zv) (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y ↦ ?_
  -- the query message
  refine ((I.grpSpec gQ (L.kq + 1) hgQ (fun cs ↦ D1 cs ∧ OodOK L (gv zv) (nxt cs) A')
    (fun u cs ↦ D1 cs ∧ ¬ QBad L (cur cs) (nxt cs) W σ y A A' (B cs) hi (gv zv) (Fin.init u)
      (u (Fin.last (L.kq + 1)))) (eQry L gQ (jl n' A' L.d') A) heQ fun cs hI ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) heQT le_rfl le_rfl).bind' fun qv ↦ ?_
  · unfold grpE
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ gQ * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
            (((L.t + 1) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + Fintype.card F *
              ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)) /
            (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
            (t := univ.filter fun u : Fin (L.kq + 2) → F ↦ QBad L (cur cs) (nxt cs)
              W σ y A A' (B cs) hi (gv zv) (Fin.init u) (u (Fin.last (L.kq + 1))))
            fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            by_contra hn
            exact hu ⟨hI.1, hn⟩
          · exact card_qryBad_le L (cur cs) (nxt cs) W hWH σ y A A' (B cs) hi (gv zv) hI.1.2.2
              hI.2 hgap
      _ = eQry L gQ (jl n' A' L.d') A := by
          rw [mul_div_assoc, ennr_div_pow' _ hq, eQry]
  -- the openings
  let o : List (List K) → TailOut F L.ko L.t n := fun rows ↦
    ⟨hi, gv zv, y, qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
    (Pre := fun h ↦ D1 (commits h) ∧ ¬ QBad L (cur (commits h)) (nxt (commits h)) W σ y A A'
      (B (commits h)) hi (gv zv) (Fin.init (gv (k := L.kq + 2) qv)) (gv (k := L.kq + 2) qv (Fin.last (L.kq + 1))))
    (Post := fun rows h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
      tailPost L cur nxt W σ A A' B (o rows) (commits h)) (T := 0)
    (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
    (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 hP.1.2.1 (qPos L qv) rows hans hi
      have hpost : ((commits (h₀ ++ [] ++ [Ev.query rows])).length = i + 2 ∧
          Rd (commits (h₀ ++ [] ++ [Ev.query rows]))) ∧
          tailPost L cur nxt W σ A A' B (o rows) (commits (h₀ ++ [] ++ [Ev.query rows])) := by
        rw [List.append_nil, commits_append_query]
        refine ⟨⟨hP.1.1, hP.1.2.1⟩, ?_⟩
        have hq := hP.2
        simp only [QBad, not_not] at hq
        simp only [tailPost, o, hv]
        exact hq
      simp only [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  · exact Spec.ret (Post := fun o h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
      tailPost L cur nxt W σ A A' B o (commits h)) (o rows)

/-- **A WHIR level's interface** (Annex B `thm:rbr`, "The level interface", in the doom calculus):
from the descent invariant for the folded word `cur` at `(A, d)`, the program returns with the
descent invariant for the next word `nxt` at `(A', d')`, the glued weight and claim, and the
predicate `nextB`. Hypotheses: `Rd` and `cur`, `B` survive the next commitment; `vals` reads the
folded word minus the high part at the queried columns (`hread`); the weight ignores the high
part (`hWH`); the Johnson gap at the next level; the two groups' escapes below `1` and `εmax`. -/
noncomputable def tailSpec (ht wd i gO gQ : ℕ) (hgO : gO ≤ I.gmax) (hgQ : gQ ≤ I.gmax)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (Rd : List (ℕ × ℕ × Word) → Prop) (cur : List (ℕ × ℕ × Word) → Wd F n 0)
    (nxt : List (ℕ × ℕ × Word) → Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ : F) (A A' : ℕ)
    (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (hstab : ∀ cs c, cs.length = i + 1 → Rd cs →
      cur (cs ++ [c]) = cur cs ∧ B (cs ++ [c]) = B cs ∧ Rd (cs ++ [c]))
    (hread : ∀ h, (commits h).length = i + 2 → Rd (commits h) → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod L gO (jl n' A' L.d') < 1) (heOT : eOod L gO (jl n' A' L.d') ≤ εmax)
    (heQ : eQry L gQ (jl n' A' L.d') A < 1) (heQT : eQry L gQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailP L I ht wd i gO gQ vals) (fun h ↦ tailPre L i Rd cur W σ A B (commits h))
      (fun o h ↦ tailPost L cur nxt W σ A A' B o (commits h)) εmax 0 0 :=
  (tailSpecJ L I ht wd i gO gQ hgO hgQ vals Rd cur nxt W hWH σ A A' B hstab hread hgap heO heOT
    heQ heQT).mono (fun _ h ↦ h) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

end Lvm6.Whir

end ScopeLvm6WhirLevel

section ScopeLvm6WhirSum
-- New for lvm6 (WP W1). The final level's tail sumcheck (FORMAT6 v2.2.1 §6.6, `i = 4`: three plain
-- rounds `R(2, 2)`, each `E(2)` then `G(2)`) and its terminal check, over any field with the group
-- rule of `ChalIface`, after leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Tail.lean`
-- (`TailInv`, `card_tailBad_le`, `tailSpec`, `tailDone_ne`) @ fdb317982 and season 1's
-- `LvmWhirLevelFinal` (its `tailSpec`). The claim is `Σ_{x ∈ {0,1}^n} Φ(τ ++ x)·M(τ ++ x) = c` for
-- functions `Φ`, `M` affine in each remaining variable; a round's polynomial is `c₀ + c₁X + c₂X²`
-- with `c₁ = c − 2c₀ − c₂` (in characteristic 2: FORMAT6's `c₁ = claim + c₂`).


/-!
# The tail sumcheck (W1)

* `cubeSum n f`: the sum of `f` over `{0,1}^n` (first variable first). `MA n f`: `f` is affine in
  each of its first `n` arguments.
* `sumP I g Φ M n τ c`: `n` rounds (two reads, one `g`-bit value `r`, the claim `s(r)`), then the
  terminal check `Φ(τ) M(τ) = c`.
* `card_sumBad_le`: a round with a false claim keeps it false except at `≤ 2` values.
* **`sumSpec`**: from `cubeSum n (Φ·M)(τ ++ ·) ≠ c` the program returns `false`; each round's group
  escapes within `eSum g = 2^-g · 2/|F|`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  Polynomial
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Sums over the cube and multiaffinity -/

/-- The sum over `{0,1}^n`, first variable first. -/
def cubeSum : ℕ → (List F → F) → F
  | 0, f => f []
  | n + 1, f => cubeSum n (fun x ↦ f (0 :: x)) + cubeSum n (fun x ↦ f (1 :: x))

/-- `f` is affine in each of its first `n` arguments. -/
def MA : ℕ → (List F → F) → Prop
  | 0, _ => True
  | n + 1, f => (∀ X x, f (X :: x) = (1 - X) * f (0 :: x) + X * f (1 :: x)) ∧
      ∀ X, MA n fun x ↦ f (X :: x)

theorem cubeSum_add (n : ℕ) (f g : List F → F) :
    cubeSum n (fun x ↦ f x + g x) = cubeSum n f + cubeSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [ih (fun x ↦ f (0 :: x)) (fun x ↦ g (0 :: x)), ih (fun x ↦ f (1 :: x)) (fun x ↦ g (1 :: x))]
    ring

/-- The cube sum of polynomials. -/
noncomputable def cubeSumP : ℕ → (List F → F[X]) → F[X]
  | 0, f => f []
  | n + 1, f => cubeSumP n (fun x ↦ f (0 :: x)) + cubeSumP n (fun x ↦ f (1 :: x))

theorem eval_cubeSumP (r : F) : ∀ (n : ℕ) (f : List F → F[X]),
    (cubeSumP n f).eval r = cubeSum n fun x ↦ (f x).eval r
  | 0, _ => rfl
  | n + 1, f => by
    simp only [cubeSumP, cubeSum, eval_add, eval_cubeSumP r n]

theorem natDegree_cubeSumP_le {d : ℕ} : ∀ (n : ℕ) (f : List F → F[X]),
    (∀ x, (f x).natDegree ≤ d) → (cubeSumP n f).natDegree ≤ d
  | 0, _, h => h []
  | n + 1, f, h => (natDegree_add_le _ _).trans (max_le (natDegree_cubeSumP_le n _ fun x ↦ h _)
      (natDegree_cubeSumP_le n _ fun x ↦ h _))

/-- The affine polynomial through `a` at `0` and `b` at `1`. -/
noncomputable def affP (a b : F) : F[X] := C a + X * C (b - a)

theorem eval_affP (a b r : F) : (affP a b).eval r = (1 - r) * a + r * b := by
  simp [affP]; ring

theorem natDegree_affP_le (a b : F) : (affP a b).natDegree ≤ 1 := by
  unfold affP
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  simp

/-! ## One round -/

/-- The prover's round polynomial `c₀ + c₁ X + c₂ X²` with `c₁ = c − 2c₀ − c₂`. -/
def roundPoly (c c₀ c₂ r : F) : F := c₀ + (c - 2 * c₀ - c₂) * r + c₂ * r ^ 2

noncomputable def roundPolyP (c c₀ c₂ : F) : F[X] := C c₀ + C (c - 2 * c₀ - c₂) * X + C c₂ * X ^ 2

theorem eval_roundPolyP (c c₀ c₂ r : F) : (roundPolyP c c₀ c₂).eval r = roundPoly c c₀ c₂ r := by
  simp [roundPolyP, roundPoly]

theorem natDegree_roundPolyP_le (c c₀ c₂ : F) : (roundPolyP c c₀ c₂).natDegree ≤ 2 := by
  unfold roundPolyP
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  · exact natDegree_C_mul_le _ _ |>.trans (by simp)
  · exact natDegree_C_mul_le _ _ |>.trans (by simp)

/-- The doom of the tail at prefix `τ` with `n` variables left. -/
def SumBad (Φ M : List F → F) (n : ℕ) (τ : List F) (c : F) : Prop :=
  cubeSum n (fun x ↦ Φ (τ ++ x) * M (τ ++ x)) ≠ c

open Classical in
/-- **A round's bad values**: at most two. -/
theorem card_sumBad_le {Φ M : List F → F} {n : ℕ} {τ : List F} {c : F}
    (hΦ : MA (n + 1) fun x ↦ Φ (τ ++ x)) (hM : MA (n + 1) fun x ↦ M (τ ++ x))
    (hb : SumBad Φ M (n + 1) τ c) (c₀ c₂ : F) :
    (univ.filter fun r ↦ ¬ SumBad Φ M n (τ ++ [r]) (roundPoly c c₀ c₂ r)).card ≤ 2 := by
  -- the true round polynomial
  let tP : F[X] := cubeSumP n fun x ↦ affP (Φ (τ ++ 0 :: x)) (Φ (τ ++ 1 :: x)) *
    affP (M (τ ++ 0 :: x)) (M (τ ++ 1 :: x))
  have ht : ∀ r, tP.eval r = cubeSum n (fun x ↦ Φ (τ ++ [r] ++ x) * M (τ ++ [r] ++ x)) := by
    intro r
    rw [eval_cubeSumP]
    congr 1
    funext x
    have h1 := hΦ.1 r x
    have h2 := hM.1 r x
    simp only at h1 h2
    rw [eval_mul, eval_affP, eval_affP, List.append_assoc, List.singleton_append, h1, h2]
  have hdeg : tP.natDegree ≤ 2 := natDegree_cubeSumP_le n _ fun x ↦ by
    have h1 := natDegree_affP_le (Φ (τ ++ 0 :: x)) (Φ (τ ++ 1 :: x))
    have h2 := natDegree_affP_le (M (τ ++ 0 :: x)) (M (τ ++ 1 :: x))
    exact natDegree_mul_le.trans (by omega)
  set D := roundPolyP c c₀ c₂ - tP
  have hD : D ≠ 0 := by
    intro h0
    have e0 := congrArg (eval 0) h0
    have e1 := congrArg (eval 1) h0
    simp only [D, eval_sub, eval_zero, sub_eq_zero, eval_roundPolyP, ht] at e0 e1
    apply hb
    show cubeSum n (fun x ↦ Φ (τ ++ 0 :: x) * M (τ ++ 0 :: x)) +
      cubeSum n (fun x ↦ Φ (τ ++ 1 :: x) * M (τ ++ 1 :: x)) = c
    have h0' : cubeSum n (fun x ↦ Φ (τ ++ 0 :: x) * M (τ ++ 0 :: x)) = roundPoly c c₀ c₂ 0 := by
      rw [e0]; simp only [List.append_assoc, List.singleton_append]
    have h1' : cubeSum n (fun x ↦ Φ (τ ++ 1 :: x) * M (τ ++ 1 :: x)) = roundPoly c c₀ c₂ 1 := by
      rw [e1]; simp only [List.append_assoc, List.singleton_append]
    rw [h0', h1']
    simp only [roundPoly]; ring
  have hsub : (univ.filter fun r ↦ ¬ SumBad Φ M n (τ ++ [r]) (roundPoly c c₀ c₂ r)) ⊆
      D.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SumBad, not_not] at hr
    rw [Multiset.mem_toFinset, mem_roots hD]
    show eval r (roundPolyP c c₀ c₂ - tP) = 0
    rw [eval_sub, eval_roundPolyP, ht, hr, sub_self]
  calc _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := card_roots' _
    _ ≤ 2 := (natDegree_sub_le _ _).trans (max_le (natDegree_roundPolyP_le c c₀ c₂) hdeg)

/-! ## The program and its specification -/

variable (I : ChalIface F)

/-- **The tail sumcheck**: `n` rounds, then the terminal check `Φ(τ) M(τ) = c`. -/
def sumP (g : ℕ) (Φ M : List F → F) : (n : ℕ) → List F → F → VerifierProgram Bool
  | 0, τ, c => pure (decide (Φ τ * M τ = c))
  | n + 1, τ, c => readF I >>= fun c₀ ↦ readF I >>= fun c₂ ↦ I.grp g 0 >>= fun v ↦
      sumP g Φ M n (τ ++ [v.getD 0 0]) (roundPoly c c₀ c₂ (v.getD 0 0))

/-- A tail round's escape: `2^-g · 2/|F|`. -/
noncomputable def eSum (F : Type) [Fintype F] (g : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * 2 / (Fintype.card F : ℝ≥0∞)

variable {εmax : ℝ≥0∞}

/-- **The tail sumcheck rejects a false claim** (leanVM `tailSpec` + `tailDone_ne`): from
`SumBad Φ M n τ c`, with `Φ`, `M` affine in each remaining variable, the program returns `false`;
each round's group escapes within `eSum g ≤ εmax`. -/
noncomputable def sumSpec (g : ℕ) (hg : g ≤ I.gmax) (he : eSum F g < 1) (heT : eSum F g ≤ εmax)
    (Φ M : List F → F) : (n : ℕ) → (τ : List F) → (c : F) →
      (MA n fun x ↦ Φ (τ ++ x)) → (MA n fun x ↦ M (τ ++ x)) →
      Spec (sumP I g Φ M n τ c) (fun _ ↦ SumBad Φ M n τ c) (fun b _ ↦ b = false) εmax 0 0
  | 0, τ, c, _, _ =>
    (Spec.ret (Post := fun b (_ : List Ev) ↦ b = false) (decide (Φ τ * M τ = c))).mono
      (fun _ hb ↦ by simp only [SumBad, cubeSum, List.append_nil] at hb; simp [hb])
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, τ, c, hΦ, hM => by
    classical
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    refine ((readFSpec I (Inv := fun _ ↦ SumBad Φ M (n + 1) τ c) h0).mono (fun _ h ↦ h)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c₀ ↦ ?_
    refine ((readFSpec I (Inv := fun _ ↦ SumBad Φ M (n + 1) τ c) h0).mono (fun _ h ↦ h)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c₂ ↦ ?_
    refine ((I.grpSpec g 0 hg (fun _ ↦ SumBad Φ M (n + 1) τ c)
      (fun u _ ↦ SumBad Φ M n (τ ++ [u 0]) (roundPoly c c₀ c₂ (u 0))) (eSum F g) he
      fun _ hb ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heT le_rfl le_rfl).bind' fun v ↦ ?_
    · unfold grpE eSum
      have hq : (Fintype.card F : ℝ≥0∞) ^ (0 + 1) = Fintype.card F := by simp
      rw [hq]
      gcongr
      have hc := card_sumBad_le hΦ hM hb c₀ c₂
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun u ↦ u 0)
        (t := univ.filter fun r ↦ ¬ SumBad Φ M n (τ ++ [r]) (roundPoly c c₀ c₂ r))
        (fun u hu ↦ ?_) (fun u _ u' _ h ↦ funext fun i ↦ by fin_cases i; exact h))) ?_
      · simpa using hu
      · exact_mod_cast hc
    · exact (sumSpec g hg he heT Φ M n (τ ++ [v.getD 0 0]) _
        (by simpa [List.append_assoc] using hΦ.2 (v.getD 0 0))
        (by simpa [List.append_assoc] using hM.2 (v.getD 0 0))).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.Whir

end ScopeLvm6WhirSum

section ScopeLvm6Whir
-- New for lvm6 (WP W1, first slice). One WHIR level with a next one as a specification of the
-- verifier language: the level's fold rounds (`Lvm6WhirRound.roundsSpecJ`) then its interface
-- (`Lvm6WhirLevel.tailSpec`), after leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Spec.lean`
-- `levelsSpec` (its `level :: next :: rest` case, one step) @ fdb317982.


/-!
# One level of the affine WHIR opening (W1, first slice)

`levelP I L g gO gQ ht wd i ℓ vals`: `ℓ` fold rounds (`g`-bit pairs), then the next commitment, the
high part, the OOD group (`gO` bits), its value, the query message (`gQ` bits) and the openings of
commitment `i`. **`levelSpec`**: from the descent invariant for the level's word at `a`, the program
returns `(rounds, interface)` with the descent invariant for the next word at `A'`: the word folded
by the rounds, the weight folded and glued, the claim folded and glued, and the predicate pulled
back through the rounds and handed over by `nextB`. Every group escapes within `εmax`: the fold
pairs `eRound g (par s)`, the OOD point `eOod`, the query message `eQry`. Lead `0`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (I : ChalIface F) {n n' m' : ℕ}
  (L : TailIface F n n' m')

/-- **One WHIR level with a next one**: its `ℓ` fold rounds, then its interface. -/
def levelP (g gO gQ ht wd i ℓ : ℕ)
    (vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (List (Rnd F) × TailOut F L.ko L.t n) :=
  roundsP I g ℓ >>= fun rs ↦ tailP L I ht wd i gO gQ (vals rs) >>= fun o ↦ pure (rs, o)

/-- The doom after the level: the next level's descent invariant. -/
def levelPost (par : ℕ → RoundPar) (ℓ t : ℕ) (Qf : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ))
    (W : Tup F (0 + ℓ) →ₗ[F] F) (σ : F) (a A' : ℕ)
    (B : List (ℕ × ℕ × Word) → Tup F (0 + ℓ) → Prop) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (ro : List (Rnd F) × TailOut F L.ko L.t n) (cs : List (ℕ × ℕ × Word)) : Prop :=
  tailPost L (fun cs ↦ foldsQ L.dom ℓ ro.1 (Qf cs)) nxt (foldsW ℓ ro.1 W) (foldsC ℓ ro.1 σ)
    (aOut (fun s ↦ (par s).A) a t ℓ) A'
    (fun cs ↦ pulls L.dom (fun s ↦ (par s).A) L.d t ℓ ro.1 (Qf cs) (B cs)) ro.2 cs

variable {εmax : ℝ≥0∞}

/-- **One level of the affine WHIR opening, with the descent invariant** (BLUEPRINT T3, W1's
first slice): the level's fold rounds (round `s` at `par s`, chained thresholds, from `a` at round
`t`) and its interface (`tailSpec`), every group within `εmax`. -/
noncomputable def levelSpec (g gO gQ ht wd i ℓ t : ℕ) (hg : g ≤ I.gmax) (hgO : gO ≤ I.gmax)
    (hgQ : gQ ≤ I.gmax) (par : ℕ → RoundPar)
    (hpar : ∀ s, t ≤ s → s < t + ℓ → RoundOK (Fintype.card F) n L.d (par s))
    (he : ∀ s, t ≤ s → s < t + ℓ → eRound F g (par s) < 1)
    (heT : ∀ s, t ≤ s → s < t + ℓ → eRound F g (par s) ≤ εmax)
    (hchain : ∀ s, t ≤ s → s + 1 < t + ℓ → (par s).A ≤ (par (s + 1)).A - 1)
    (Qf : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)) (W : Tup F (0 + ℓ) →ₗ[F] F) (σ : F) (a : ℕ)
    (ha : 0 < ℓ → a ≤ (par t).A - 1) (B : List (ℕ × ℕ × Word) → Tup F (0 + ℓ) → Prop)
    (vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (Rd : List (ℕ × ℕ × Word) → Prop) (nxt : List (ℕ × ℕ × Word) → Wd F n' m') (A' : ℕ)
    (hWH : ∀ rs hi, foldsW ℓ rs W (L.hp hi) = 0)
    (hstab : ∀ cs c, cs.length = i + 1 → Rd cs →
      Qf (cs ++ [c]) = Qf cs ∧ B (cs ++ [c]) = B cs ∧ Rd (cs ++ [c]))
    (hread : ∀ rs h, (commits h).length = i + 2 → Rd (commits h) → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals rs hi ps rows = fun k ↦ foldsQ L.dom ℓ rs (Qf (commits h)) lane0 (ps k) -
          (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod L gO (jl n' A' L.d') < 1) (heOT : eOod L gO (jl n' A' L.d') ≤ εmax)
    (heQ : eQry L gQ (jl n' A' L.d') (aOut (fun s ↦ (par s).A) a t ℓ) < 1)
    (heQT : eQry L gQ (jl n' A' L.d') (aOut (fun s ↦ (par s).A) a t ℓ) ≤ εmax) :
    Spec (levelP I L g gO gQ ht wd i ℓ vals)
      (fun h ↦ (commits h).length = i + 1 ∧ Rd (commits h) ∧
        TViol L.dom (Qf (commits h)) W σ a L.d (B (commits h)))
      (fun ro h ↦ levelPost L par ℓ t Qf W σ a A' B nxt ro (commits h)) εmax 0 0 :=
  ((roundsSpecJ I L.dom (fun cs ↦ cs.length = i + 1 ∧ Rd cs) g hg par ℓ t hpar he heT hchain Qf W σ
      a ha B).mono (fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
    fun rs ↦ ((tailSpec L I ht wd i gO gQ hgO hgQ (vals rs) Rd (fun cs ↦ foldsQ L.dom ℓ rs (Qf cs))
        nxt (foldsW ℓ rs W) (hWH rs) (foldsC ℓ rs σ) (aOut (fun s ↦ (par s).A) a t ℓ) A'
        (fun cs ↦ pulls L.dom (fun s ↦ (par s).A) L.d t ℓ rs (Qf cs) (B cs))
        (fun cs c hl hR ↦ by
          obtain ⟨hQ, hB, hR'⟩ := hstab cs c hl hR
          exact ⟨by rw [hQ], by rw [hQ, hB], hR'⟩)
        (hread rs) hgap heO heOT heQ heQT).mono (fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl).bind' fun o ↦
      Spec.ret (Post := fun ro h ↦ levelPost L par ℓ t Qf W σ a A' B nxt ro (commits h)) (rs, o)

/-- **Non-vacuity of the round hypotheses**: PARAM's level-0 round 1 at `M = 24` (`κ = 18`, `R = 2`, six
folds, `A_end = 526,656`, witness `(110, 9008, 526,635)`, fold grind 10) meets `RoundOK` at
`|E2| = 2^128` with numerator `foldBudget 10 · 2^128`, i.e. `eRound = 7·2^-131 = εI`. -/
theorem roundOK_L0R1 : RoundOK (2 ^ 128) (roundN 18 2) (roundD 18 6)
    ⟨roundA 6 526656 1, 110, 9008, 526635, Lvm6.Params.foldBudget 10 * 2 ^ 128⟩ :=
  roundOK_of_foldRoundOK (by decide +kernel)

end Lvm6.Whir

end ScopeLvm6Whir

section ScopeLvm6WhirOod2
-- New for L13 (B_OOD2, `fs6::params::B_OOD2`): a WHIR level's interface with two independent OOD points.
-- The counts behind the two rows B_OOD2 changes, for any level interface `TailIface` (`Lvm6WhirLevel`): the pair
-- OOD group (two distinct list members agree at two independent points at most `C(L', 2)·(δ |F|^ko)²` times out of
-- `|F|^(2(ko+1))`), and the query message after two OOD claims (the glued claim has degree `t + 2` in `λ`, so the
-- bad `λ` are `(t + 2)·L'` per positions, not `(t + 1)·L'`). The second point's claim is the prover's `λ²·y'`, the
-- queries `λ³·Σ_q λ^q·(…)` (refv `whir::verify` under B_OOD2).


/-!
# Two OOD points per level (B_OOD2)

* `OodOK2 L z z' g A'`: members of the next list with distinct messages differ at `z` or at `z'`.
  **`card_ood2Bad_le`**: the bad pairs `(z, z')` are at most `C(L', 2)·(δ·|F|^ko)²`; **`card_ood2BadG_le`**: the
  same for the group's `2(ko + 1)` values drawn as one list (`z` the first `ko + 1`, `z'` the rest).
* `glued2`, `gluedC2`: the next level's weight and claim with the two OOD claims at `λ`, `λ²` and the `k`-th
  consistency claim at `λ^(k+3)`; `coefQ2`, **`glued2_sub`**: the discrepancy is a polynomial of degree `t + 2`
  in `λ`.
* `QBad2`, **`card_qryBad2_le`**: the query message's bad values (positions' challenges, `λ`) are at most
  `|F|^(kq+1)·(t + 2)·L' + |F|·|F|^(kq+1)·((A − 1)/n)^t`.
* Controls: `oodOK2_same` (the same point twice separates exactly as one point: the pair bound needs the second
  point to be drawn independently), `coefQ2_last` (the `λ^(t+2)` coefficient is the last query's discrepancy).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n n' m' : ℕ} (L : TailIface F n n' m')

/-! ## The pair OOD group -/

/-- **Two-point OOD separation**: members of the next list with distinct messages differ at `z` or at `z'`. -/
def OodOK2 (z z' : Fin (L.ko + 1) → F) (g : Wd F n' m') (A' : ℕ) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', ∀ V ∈ tupleList L.dom' g A' L.d', L.key U ≠ L.key V →
    L.ood z U ≠ L.ood z V ∨ L.ood z' U ≠ L.ood z' V

open Classical in
/-- **The pair OOD group's bad pairs**: at most `C(L', 2)·(δ·|F|^ko)²`: a bad pair `(z, z')` has two list members with
distinct messages and equal values at both, and per such pair of members the `z` and the `z'` are each among the
`δ·|F|^ko` points where the two agree (`ood_sep`), independently. -/
theorem card_ood2Bad_le (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
  set Ls := tupleList L.dom' g A' L.d'
  let agreeAt : Tup F m' → Tup F m' → Finset (Fin (L.ko + 1) → F) := fun U V ↦
    univ.filter fun z ↦ L.ood z U = L.ood z V
  let bad : Finset (Tup F m') → Finset ((Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F)) := fun s ↦
    univ.filter fun zz ↦ ∃ U ∈ s, ∃ V ∈ s, L.key U ≠ L.key V ∧ L.ood zz.1 U = L.ood zz.1 V ∧
      L.ood zz.2 U = L.ood zz.2 V
  have hsub : (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A') ⊆
      (Ls.powersetCard 2).biUnion bad := by
    intro zz hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OodOK2, not_forall, not_or, not_not,
      exists_prop] at hz
    obtain ⟨U, hU, V, hV, hk, he, he'⟩ := hz
    have hne : U ≠ V := fun h ↦ hk (h ▸ rfl)
    refine Finset.mem_biUnion.mpr ⟨{U, V}, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hU (Finset.singleton_subset_iff.mpr hV), Finset.card_pair hne⟩, ?_⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨U, by simp, V, by simp, hk, he, he'⟩
  have hbad : ∀ s ∈ Ls.powersetCard 2, (bad s).card ≤ (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
    intro s hs
    obtain ⟨hsL, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨U, V, hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hU := (mem_tupleList _ _ _ _ U).mp (hsL (by simp))
    have hV := (mem_tupleList _ _ _ _ V).mp (hsL (by simp))
    by_cases hk : L.key U = L.key V
    · refine (Finset.card_eq_zero.mpr ?_).trans_le (Nat.zero_le _)
      refine Finset.filter_eq_empty_iff.mpr fun z _ ⟨a, ha, b, hb, hab, _⟩ ↦ hab ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hk]
    · have hsep := L.ood_sep U V hU.1 hV.1 hk
      have hsub2 : bad {U, V} ⊆ agreeAt U V ×ˢ agreeAt U V := by
        intro zz hzz
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hzz
        obtain ⟨a, ha, b, hb, hab, he, he'⟩ := hzz
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        simp only [agreeAt, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨he, he'⟩
        · exact ⟨he.symm, he'.symm⟩
        · exact absurd rfl hab
      calc (bad {U, V}).card ≤ (agreeAt U V ×ˢ agreeAt U V).card := Finset.card_le_card hsub2
        _ = (agreeAt U V).card * (agreeAt U V).card := Finset.card_product _ _
        _ ≤ (L.δ * Fintype.card F ^ L.ko) * (L.δ * Fintype.card F ^ L.ko) := Nat.mul_le_mul hsep hsep
        _ = _ := (sq _).symm
  calc (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').card
      ≤ ((Ls.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Ls.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Ls.powersetCard 2, (L.δ * Fintype.card F ^ L.ko) ^ 2 := Finset.sum_le_sum hbad
    _ = Ls.card.choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_tupleList_le_jl L.dom' g A' L.d' hgap))

/-- Control: the same point twice separates exactly as one point (`OodOK`), so `card_ood2Bad_le`'s squared bound
comes from drawing `z'` independently of `z`. -/
theorem oodOK2_same (z : Fin (L.ko + 1) → F) (g : Wd F n' m') (A' : ℕ) : OodOK2 L z z g A' ↔ OodOK L z g A' := by
  simp only [OodOK2, OodOK, or_self]

/-- The two points of a group of `2(ko + 1)` values: `z` the first `ko + 1`, `z'` the rest. -/
def ood2Split (u : Fin ((L.ko + 1) + (L.ko + 1)) → F) : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) :=
  (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).symm u

open Classical in
/-- **The pair OOD group drawn as one list of `2(ko + 1)` values**: at most `C(L', 2)·(δ·|F|^ko)²` bad lists. -/
theorem card_ood2BadG_le (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    (univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A').card ≤
      (jl n' A' L.d').choose 2 * (L.δ * Fintype.card F ^ L.ko) ^ 2 := by
  have e : (univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A') =
      (univ.filter fun zz : (Fin (L.ko + 1) → F) × (Fin (L.ko + 1) → F) ↦ ¬ OodOK2 L zz.1 zz.2 g A').map
        (Fin.appendEquiv (L.ko + 1) (L.ko + 1)).toEmbedding := by
    ext u
    simp [ood2Split]
  rw [e, Finset.card_map]
  exact card_ood2Bad_le L g A' hgap

/-! ## The glue after two OOD claims -/

/-- **The next level's weight with two OOD points**: `W ∘ φ + λ ood_z + λ² ood_z' + Σ_k λ^(k+3) ev_{x_k} ∘ φ`. -/
noncomputable def glued2 (W : Tup F 0 →ₗ[F] F) (z z' : Fin (L.ko + 1) → F) (lam : F)
    (ps : Fin L.t → Fin n) : Tup F m' →ₗ[F] F :=
  W ∘ₗ L.φ + lam • L.ood z + lam ^ 2 • L.ood z' + ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) • (evx L.dom (ps k) ∘ₗ L.φ)

/-- **The next level's claim with two OOD answers**: `σ + λ y + λ² y' + Σ_k λ^(k+3) c_k`. -/
def gluedC2 {t : ℕ} (σ y y' lam : F) (c : Fin t → F) : F :=
  σ + lam * y + lam ^ 2 * y' + ∑ k : Fin t, lam ^ ((k : ℕ) + 3) * c k

/-- The coefficients of the glued claim's discrepancy as a polynomial in `λ` (degree `t + 2`). -/
noncomputable def coefQ2 (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n)
    (c : Fin L.t → F) (U : Tup F m') : Fin (L.t + 3) → F :=
  Fin.cons (W (L.φ U) - σ) (Fin.cons (L.ood z U - y) (Fin.cons (L.ood z' U - y')
    fun k ↦ evx L.dom (ps k) (L.φ U) - c k))

/-- **The glued claim's discrepancy is the polynomial `Σ_j coefQ2_j λ^j`.** -/
theorem glued2_sub (W : Tup F 0 →ₗ[F] F) (σ y y' lam : F) (z z' : Fin (L.ko + 1) → F)
    (ps : Fin L.t → Fin n) (c : Fin L.t → F) (U : Tup F m') :
    glued2 L W z z' lam ps U - gluedC2 σ y y' lam c =
      ∑ j : Fin (L.t + 3), coefQ2 L W σ y y' z z' ps c U j * lam ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [glued2, gluedC2, coefQ2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, zero_add, pow_one]
  have hs : ∑ x : Fin L.t, ((evx L.dom (ps x)) (L.φ U) - c x) * lam ^ ((x : ℕ) + 1 + 1 + 1) =
      ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * evx L.dom (ps k) (L.φ U) -
        ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * c k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  ring

/-- Control: the top coefficient (`λ^(t+2)`) of a level with `t ≥ 1` queries is the last query's discrepancy, so the
glue's degree is `t + 2` exactly when that discrepancy is nonzero. -/
theorem coefQ2_last (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n)
    (c : Fin L.t → F) (U : Tup F m') (k : Fin L.t) :
    coefQ2 L W σ y y' z z' ps c U k.succ.succ.succ = evx L.dom (ps k) (L.φ U) - c k := rfl

/-- The query message's bad values `(positions' challenges, λ)` after two OOD claims. -/
def QBad2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ)
    (B : Tup F 0 → Prop) (hi : List F) (z z' : Fin (L.ko + 1) → F) (v : Fin (L.kq + 1) → F)
    (lam : F) : Prop :=
  ¬ TViol L.dom' g (glued2 L W z z' lam (L.pos v)) (gluedC2 σ y y' lam (qVals L f hi (L.pos v))) A' L.d'
    (nextB L A f B hi)

open Classical in
/-- **The query message's bad values after two OOD claims**: at most
`|F|^(kq+1)·(t + 2)·L' + |F|·|F|^(kq+1)·((A − 1)/n)^t` pairs (positions' challenges, `λ`): a list member with a
nonzero discrepancy polynomial (degree `t + 2`) has at most `t + 2` roots `λ`; a member with zero discrepancy
answers both OOD points as the claims say, so (by `OodOK2`) it has the one message of such members, agreement `< A`
with the folded word, and all positions fall in its agreement set. -/
theorem card_qryBad2_le (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ y y' : F) (A A' : ℕ) (B : Tup F 0 → Prop) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (hv : TViol L.dom f W σ A L.d B) (hood : OodOK2 L z z' g A')
    (hgap : n' * L.d' < A' * A') :
    ((univ.filter fun u : Fin (L.kq + 2) → F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
          (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) := by
  set Ls := tupleList L.dom' g A' L.d'
  set co := fun (v : Fin (L.kq + 1) → F) (U : Tup F m') ↦
    coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U
  let PosBad : (Fin (L.kq + 1) → F) → Prop := fun v ↦
    ∃ U ∈ Ls, nextB L A f B hi U ∧ co v U = 0
  have hwit : ∀ v lam, QBad2 L f g W σ y y' A A' B hi z z' v lam →
      ∃ U ∈ Ls, nextB L A f B hi U ∧ ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0 := by
    intro v lam hb
    simp only [QBad2, TViol, not_forall, not_not, exists_prop] at hb
    obtain ⟨U, hU, hag, hB, he⟩ := hb
    refine ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩, hB, ?_⟩
    rw [← glued2_sub, he, sub_self]
  have hlam : ∀ v, ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card : ℝ≥0∞) ≤
      (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0) := by
    intro v
    let R : Tup F m' → Finset F := fun U ↦
      univ.filter fun lam ↦ ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0
    have hsub : (univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam) ⊆
        ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R) ∪ (if PosBad v then univ else ∅) := by
      intro lam hl
      obtain ⟨U, hU, hB, hz⟩ := hwit v lam (Finset.mem_filter.mp hl).2
      by_cases hc : co v U = 0
      · have hp : PosBad v := ⟨U, hU, hB, hc⟩
        simp [hp]
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hc⟩, ?_⟩)
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz
    have hR : ∀ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card ≤ L.t + 2 := by
      intro U hU
      exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le (co v U)
        (Function.ne_iff.mp (Finset.mem_filter.mp hU).2)
    have h1 : ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card ≤ (L.t + 2) * jl n' A' L.d' :=
      calc _ ≤ ∑ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card := Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ Ls.filter fun U ↦ co v U ≠ 0, (L.t + 2) := Finset.sum_le_sum hR
        _ = (Ls.filter fun U ↦ co v U ≠ 0).card * (L.t + 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ jl n' A' L.d' * (L.t + 2) := Nat.mul_le_mul_right _
            ((Finset.card_filter_le _ _).trans (card_tupleList_le_jl L.dom' g A' L.d' hgap))
        _ = _ := by ring
    calc ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card : ℝ≥0∞)
        ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R ∪ (if PosBad v then univ else ∅)).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card : ℝ≥0∞) +
            ((if PosBad v then univ else ∅ : Finset F).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := add_le_add (by exact_mod_cast h1) (by split_ifs <;> simp)
  have hpos : ((univ.filter PosBad).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
    by_cases h0 : ∃ U₀ ∈ Ls, nextB L A f B hi U₀ ∧ W (L.φ U₀) = σ ∧ L.ood z U₀ = y ∧ L.ood z' U₀ = y'
    · obtain ⟨U₀, hU₀, hB₀, hW₀, hy₀, hy₀'⟩ := h0
      set S := agree L.dom (L.cand hi U₀) f
      have hU₀' := (mem_tupleList _ _ _ _ U₀).mp hU₀
      have hS : S.card ≤ A - 1 := by
        by_contra hlt
        have hA : A ≤ S.card := by omega
        refine hv _ (L.cand_deg U₀ hi hU₀'.1) hA (hB₀ hA) ?_
        simp only [map_add, hWH, add_zero, hW₀]
      have hsub : univ.filter PosBad ⊆ univ.filter fun v ↦ ∀ k, L.pos v k ∈ S := by
        intro v hv'
        obtain ⟨U, hU, _, hc⟩ := (Finset.mem_filter.mp hv').2
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have e1 := congrFun hc (Fin.succ 0)
          have e2 := congrFun hc (Fin.succ (Fin.succ 0))
          simp only [co, coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at e1 e2
          rcases hood U hU U₀ hU₀ hk with h | h
          · exact h (e1.trans hy₀.symm)
          · exact h (e2.trans hy₀'.symm)
        have hφ := L.φ_key U U₀ hkey
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        have := congrFun hc k.succ.succ.succ
        simp only [co, coefQ2, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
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
        refine Finset.filter_eq_empty_iff.mpr fun v _ ⟨U, hU, hB, hc⟩ ↦ h0 ⟨U, hU, hB, ?_, ?_, ?_⟩
        · simpa [co, coefQ2, sub_eq_zero] using congrFun hc 0
        · simpa [co, coefQ2, sub_eq_zero] using congrFun hc (Fin.succ 0)
        · simpa only [co, coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using
            congrFun hc (Fin.succ (Fin.succ 0))
      rw [this]
      simp
  have hsplit : (univ.filter fun u : Fin (L.kq + 2) → F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card =
      ∑ v : Fin (L.kq + 1) → F, (univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card := by
    rw [Finset.card_filter, ← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv, Fin.init_snoc, Fin.snoc_last]
  rw [hsplit, Nat.cast_sum]
  calc ∑ v : Fin (L.kq + 1) → F,
        ((univ.filter fun lam ↦ QBad2 L f g W σ y y' A A' B hi z z' v lam).card : ℝ≥0∞)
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

end ScopeLvm6WhirOod2
