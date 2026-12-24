import PackedBundle0145
import PackedBundle0200
import PackedBundle0202
import PackedBundle0204
import PackedBundle0191
import PackedBundle0178
import PackedBundle0152
import Lvm6RingMap
import PackedBundle0156Part1
import PackedBundle0197

section ScopeLvm6WhirGW
-- New for lvm6 (WP W2, second slice). The opening's unconditional specification for the extractor (ASM's
-- `Stmt.openGood6` on `lvm6/W2-asm`): from one commitment, on acceptance the history carries every level's
-- facts — the rounds' `GoodRs` (`Lvm6WhirExc`), the transitions' `OodOK`/`TailBackP`/values, the final
-- polynomial's agreement and claim — each attached to the run of its piece in the history (`OpenSem`). The
-- groups' escapes are the doom specification's (`eRound`, `eOod`, `eQry`, `eFin`, the terminal check's).



/-!
# The opening for the extractor (W2)

* `RunAt p N N' a h`: `p` ran on the events `[N, N')` of `h`, returning `a` (stable under extension);
  `ret_run_unique`: two returning runs of `p` that prefix the same list coincide (so `OpenSem`'s
  existential decomposition is the run's).
* `Spec.runRec`, `Spec.atLen`, `Spec.frameAll`, `specKeep`, `chkU`: plumbing.
* `TailBackP`, `TailFacts` (a level's transition, on the tail's output `o`), **`tailSpecU`**.
* **`OpenSem I lad w σ a cs l`**: the facts on the opening's local events `l` with the final commitments
  `cs`: per level an existential decomposition of `l` into the runs of `roundsP`, `tailP` (mid) or
  `roundsP`, `readFs` (final) with their values, and the facts on those values.
* **`ladSpecU`**: the ladder from `(commits h).length = lad.i + 1` and `h.length = N` to
  `b = true → OpenSem … (commits h) (h.drop N)`; **`openGood_W1`**: the deployed instance, the
  unfolded `Stmt.openGood6 GWD (whirAt whirP)`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

/-! ## Runs in a history -/

section Runs

variable {α : Type}

/-- **`p` ran on the events `[N, N')` of `h`**, returning `a`. -/
def RunAt (p : VerifierProgram α) (N N' : ℕ) (a : α) (h : List Ev) : Prop :=
  N ≤ N' ∧ N' ≤ h.length ∧ p.after ((h.drop N).take (N' - N)) = some (.ret a)

theorem RunAt.append {p : VerifierProgram α} {N N' : ℕ} {a : α} {h : List Ev} (r : RunAt p N N' a h)
    (l : List Ev) : RunAt p N N' a (h ++ l) := by
  obtain ⟨h1, h2, h3⟩ := r
  refine ⟨h1, by simp; omega, ?_⟩
  rwa [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem after_ret_append {p : VerifierProgram α} {l : List Ev} {a : α} (h : p.after l = some (.ret a))
    (e : Ev) (es : List Ev) : p.after (l ++ e :: es) = none := by
  rw [VerifierProgram.after_append, h]
  cases e <;> simp [VerifierProgram.after]

/-- **Returning runs are prefix-free**: two returning runs of `p` that prefix the same list coincide. -/
theorem ret_run_unique {p : VerifierProgram α} {l₁ l₂ l₁' l₂' : List Ev} {a a' : α}
    (h1 : p.after l₁ = some (.ret a)) (h1' : p.after l₁' = some (.ret a')) (he : l₁ ++ l₂ = l₁' ++ l₂') :
    l₁ = l₁' ∧ a = a' := by
  rcases List.append_eq_append_iff.mp he with ⟨c, rfl, -⟩ | ⟨c, rfl, -⟩
  · rcases c with _ | ⟨e, es⟩
    · simp only [List.append_nil] at h1 h1' ⊢
      rw [h1] at h1'
      simpa using h1'
    · rw [after_ret_append h1 e es] at h1'
      exact absurd h1' (by simp)
  · rcases c with _ | ⟨e, es⟩
    · simp only [List.append_nil] at h1 h1' ⊢
      rw [h1] at h1'
      simpa using h1'
    · rw [after_ret_append h1' e es] at h1
      exact absurd h1 (by simp)

variable {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {ε L T : ℝ≥0∞}

/-- **Record the run**: from start length `N`, the postcondition also gives the run on `[N, |h|)`. -/
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.runRec (S : Spec p Pre Post ε L T) (N : ℕ) :
    Spec p (fun h ↦ Pre h ∧ h.length = N) (fun a h ↦ Post a h ∧ RunAt p N h.length a h) ε L T :=
  (S.mono (fun _ h ↦ h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).traceAnd
    (fun a h ↦ RunAt p N h.length a h) fun h₀ l a hp _ ha ↦ by
      have e : ((h₀ ++ l).drop N).take ((h₀ ++ l).length - N) = l := by
        rw [← hp.2]; simp
      refine ⟨by simp [← hp.2], le_rfl, ?_⟩
      rw [e]; exact ha

/-- **Fix the start length**. -/
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.atLen
    (S : ∀ N, Spec p (fun h ↦ Pre h ∧ h.length = N) Post ε L T) : Spec p Pre Post ε L T :=
  (Spec.exPre (ι := ℕ) (Pre := fun N h ↦ Pre h ∧ h.length = N) S).mono
    (fun h hp ↦ ⟨h.length, hp, rfl⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **Frame a fact every extension keeps.** -/
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.frameAll (S : Spec p Pre Post ε L T)
    (J : List Ev → Prop) (hJ : ∀ h l, J h → J (h ++ l)) :
    Spec p (fun h ↦ Pre h ∧ J h) (fun a h ↦ Post a h ∧ J h) ε L T :=
  S.frame J fun h₀ l _ hj ↦ hJ h₀ l hj

/-- Any program, doom everywhere, potential `0` (ASM's `specTriv`). -/
def specKeep (p : VerifierProgram α) {εmax : ℝ≥0∞} :
    Spec p (fun _ ↦ True) (fun _ _ ↦ True) εmax 0 0 where
  D _ _ := True
  V _ _ := 0
  le_one _ _ := zero_le_one
  start_D _ _ := trivial
  start_V _ _ := le_rfl
  read _ _ _ _ := trivial
  grind _ _ _ := trivial
  commit _ _ _ _ _ := trivial
  sample _ _ := by simp
  query _ _ _ := le_rfl
  moveEnd _ _ _ hD := (hD trivial).elim
  retEnd _ _ hD := (hD trivial).elim
  retDoom _ _ _ := by simp
  post _ _ _ := trivial
  bound _ _ _ _ := by simp

open Classical in
/-- **A terminal check, unconditionally**: from its doom form under `P`, on acceptance `P → Q`. -/
noncomputable def chkU (q : VerifierProgram Bool) (P Q : Prop) {εmax : ℝ≥0∞}
    (hq : P → Nonempty (Spec q (fun _ ↦ ¬ Q) (fun b _ ↦ b = false) εmax 0 0)) :
    Spec q (fun _ ↦ True) (fun b _ ↦ b = true → P → Q) εmax 0 0 :=
  if hP : P then
    if hQ : Q then (specKeep q).mono (fun _ h ↦ h) (fun _ _ _ _ _ ↦ hQ) le_rfl le_rfl le_rfl
    else (hq hP).some.mono (fun _ _ ↦ hQ) (fun b _ hb hb' ↦ by simp [hb] at hb') le_rfl le_rfl le_rfl
  else (specKeep q).mono (fun _ h ↦ h) (fun _ _ _ _ hp ↦ absurd hp hP) le_rfl le_rfl le_rfl

theorem take_commits_append {k : ℕ} {h : List Ev} (hk : k ≤ (commits h).length) (l : List Ev) :
    (commits (h ++ l)).take k = (commits h).take k := by
  rw [commits_app, List.take_append_of_le_length hk]

theorem le_commits_append {k : ℕ} {h : List Ev} (hk : k ≤ (commits h).length) (l : List Ev) :
    k ≤ (commits (h ++ l)).length := by
  rw [commits_app, List.length_append]; omega

end Runs

/-! ## A level's transition -/

section Tail

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ} (L : TailIface F n n' m')

/-- `TailBack` at the positions `ps` and `λ` (`TailBack L … v lam = TailBackP L … (L.pos v) lam`). -/
def TailBackP (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y : F) (A A' : ℕ) (hi : List F)
    (z : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n) (lam : F) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', glued L W z lam ps U = gluedC σ y lam (qVals L f hi ps) →
    coefQ L W σ y z ps (qVals L f hi ps) U = 0 ∧ A ≤ (agree L.dom (L.cand hi U) f).card

/-- **A transition's facts** on the tail's output: OOD separation of the next list, `TailBackP`, and the
verifier's values are the folded word minus the high part at the positions. -/
def TailFacts (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (o : TailOut F L.ko L.t n) : Prop :=
  OodOK L o.z g A' ∧ TailBackP L f g W σ o.y A A' o.hi o.z o.ps o.lam ∧ o.c = qVals L f o.hi o.ps

variable (I : ChalIface F) {εmax : ℝ≥0∞}

/-- **A level's interface, unconditionally**: from `i + 1` commitments, the tail returns with `i + 2` and
`TailFacts` for the folded word `cur` and the next word `nxt`; the OOD group's escape `eOod`, the query
group's `eQry` (`card_oodBad_le`, `card_tbad_le`: no doom). -/
noncomputable def tailSpecU (ht wd i gO gQ : ℕ) (hgO : gO ≤ I.gmax) (hgQ : gQ ≤ I.gmax)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (hread : ∀ h, (commits h).length = i + 2 → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod L gO (jl n' A' L.d') < 1) (heOT : eOod L gO (jl n' A' L.d') ≤ εmax)
    (heQ : eQry L gQ (jl n' A' L.d') A < 1) (heQT : eQry L gQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailP L I ht wd i gO gQ vals) (fun h ↦ (commits h).length = i + 1)
      (fun o h ↦ (commits h).length = i + 2 ∧
        TailFacts L (cur (commits h)) (nxt (commits h)) W σ A A' o) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = i + 2
  unfold tailP
  refine ((readFsSpec I (Inv := fun cs ↦ cs.length = i + 1) (T := 0) h0 h0 L.nh).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi ↦ ?_
  refine (I.sepSpec (fun cs ↦ cs.length = i + 1) εmax 0).bind' fun _ ↦ ?_
  refine (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd
    (fun h₀ word hP _ ↦ ?_) h0).bind' fun _ ↦ ?_
  · rw [commits_append_commit]
    simp [D1, hP]
  refine (I.sepSpec D1 εmax 0).bind' fun _ ↦ ?_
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
  refine ((readFSpec I (Inv := fun cs ↦ D1 cs ∧ OodOK L (gv zv) (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y ↦ ?_
  refine ((I.grpSpec gQ (L.kq + 1) hgQ (fun cs ↦ D1 cs ∧ OodOK L (gv zv) (nxt cs) A')
    (fun u cs ↦ (D1 cs ∧ OodOK L (gv zv) (nxt cs) A') ∧ TailBack L (cur cs) (nxt cs) W σ y A A' hi (gv zv)
      (Fin.init u) (u (Fin.last (L.kq + 1)))) (eQry L gQ (jl n' A' L.d') A) heQ fun cs hI ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) heQT le_rfl le_rfl).bind' fun qv ↦ ?_
  · unfold grpE
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ gQ * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
            (((L.t + 1) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + Fintype.card F *
              ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)) /
            (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
            (t := univ.filter fun u : Fin (L.kq + 2) → F ↦ ¬ TailBack L (cur cs) (nxt cs)
              W σ y A A' hi (gv zv) (Fin.init u) (u (Fin.last (L.kq + 1))))
            fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hI, h⟩
          · exact card_tbad_le L (cur cs) (nxt cs) W σ y A A' hi (gv zv) hI.2 hgap
      _ = eQry L gQ (jl n' A' L.d') A := by
          rw [mul_div_assoc, ennr_div_pow' _ hq, eQry]
  let o : List (List K) → TailOut F L.ko L.t n := fun rows ↦
    ⟨hi, gv zv, y, qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
    (Pre := fun h ↦ (D1 (commits h) ∧ OodOK L (gv zv) (nxt (commits h)) A') ∧
      TailBack L (cur (commits h)) (nxt (commits h)) W σ y A A' hi (gv zv)
        (Fin.init (gv (k := L.kq + 2) qv)) (gv (k := L.kq + 2) qv (Fin.last (L.kq + 1))))
    (Post := fun rows h ↦ (commits h).length = i + 2 ∧
      TailFacts L (cur (commits h)) (nxt (commits h)) W σ A A' (o rows)) (T := 0)
    (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
    (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 (qPos L qv) rows hans hi
      have hpost : (commits (h₀ ++ [] ++ [Ev.query rows])).length = i + 2 ∧
          TailFacts L (cur (commits (h₀ ++ [] ++ [Ev.query rows])))
            (nxt (commits (h₀ ++ [] ++ [Ev.query rows]))) W σ A A' (o rows) := by
        rw [List.append_nil, commits_append_query]
        exact ⟨hP.1.1, hP.1.2, hP.2, hv⟩
      simp only [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  · exact Spec.ret (Post := fun o h ↦ (commits h).length = i + 2 ∧
      TailFacts L (cur (commits h)) (nxt (commits h)) W σ A A' o) (o rows)

end Tail

/-! ## The ladder -/

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) (I : ChalIface F)

/-- **The opening's facts for the extractor** on its local events `l`, the final commitments `cs`, from the
first level's weight `w`, claim `σ` and start agreement `a`: per level, `l` splits into the runs of the level's
pieces with their values, and the facts hold on them (rounds `GoodRs`; mid: `TailFacts`; final: the final
polynomial's agreement with the folded word and, for an admitted weight, its claim). -/
def OpenSem : {n ℓ : ℕ} → Lad F WI n ℓ → WI.Wt (0 + ℓ) → F → ℕ → List (ℕ × ℕ × Word) → List Ev → Prop
  | _, ℓ, .fin V, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsP I V.g ℓ).after l₁ = some (.ret rs) ∧
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ ∧
      ∃ s l₃ l₄, l₂ = l₃ ++ l₄ ∧ (readFs I V.Fv.nf).after l₃ = some (.ret s) ∧
        aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤ (agree V.Fv.dom (V.Fv.fpoly s)
          (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card ∧
        (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
  | _, ℓ, .mid M rest, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsP I M.g ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧ (tailP M.L I M.ht M.wd M.i M.gO M.gQ (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFacts M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSem rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedC (foldsC ℓ rs σ) o.y o.lam o.c) M.A' cs l₄

variable {WI I} {εmax : ℝ≥0∞}

theorem split_runs {α : Type} {p : VerifierProgram α} {N N' : ℕ} {a : α} {h : List Ev}
    (r : RunAt p N N' a h) :
    h.drop N = (h.drop N).take (N' - N) ++ h.drop N' ∧ p.after ((h.drop N).take (N' - N)) = some (.ret a) := by
  obtain ⟨h1, -, h3⟩ := r
  refine ⟨?_, h3⟩
  conv_lhs => rw [← List.take_append_drop (N' - N) (h.drop N)]
  rw [List.drop_drop, show N + (N' - N) = N' by omega]

/-- **The ladder, unconditionally** (W2): from `lad.i + 1` commitments at length `N`, on acceptance the
opening's facts `OpenSem` hold on the events from `N`; every group escapes within `εmax` (`LadOK`). -/
noncomputable def ladSpecU : {n ℓ : ℕ} → (lad : Lad F WI n ℓ) → (a : ℕ) → LadOK I εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → (N : ℕ) →
    Spec (ladP I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSem WI I lad w σ a (commits h) (h.drop N)) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, N => by
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecU I V.Fv.dom (fun cs ↦ cs.length = V.i + 1) false V.g hok.hg V.par ℓ V.t₀ hok.hpar
      hok.he hok.heT hok.hchain Qf (WI.den w) σ a hok.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsP I V.g ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine (((((readFsSpec I (Inv := fun cs ↦ cs.length = V.i + 1) (T := 0) h0 h0 V.Fv.nf).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).runRec N₁).frameAll J1
      hJ1).mono (fun h hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun s ↦
      Spec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h ↦ J1 h ∧ RunAt (readFs I V.Fv.nf) N₁ N₂ s h
    have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, hj.2.append l⟩
    let Ag : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧
      A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h))).card
    have hAg : ∀ h l, Ag h → Ag (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [cur, Qf, take_commits_append hj.1 l]; exact hj.2⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : Spec (I.sep >>= fun _ ↦ I.grp V.gq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail) (fun h ↦ (commits h).length = V.i + 1)
        (fun b h ↦ (b = true → V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ) ∧ Ag h)
        εmax 0 0 := by
      classical
      refine (I.sepSpec (fun cs ↦ cs.length = V.i + 1) εmax 0).bind' fun _ ↦ ?_
      refine ((I.grpSpec V.gq V.Fv.kq hok.hgq (fun cs ↦ cs.length = V.i + 1)
        (fun u cs ↦ cs.length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
        (eFin V.Fv V.gq A) hok.heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heFT le_rfl
        le_rfl).bind' fun qv ↦ ?_
      · unfold grpE
        calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ V.gq * ((Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) *
                (((A - 1 : ℕ) : ℝ≥0∞) / _) ^ V.Fv.t) / (Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) := by
              gcongr
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
                (t := univ.filter fun u ↦ ¬ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
                fun u hu ↦ ?_)) (card_posBad_le V.Fv A _ _)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact fun h ↦ hu ⟨hI, h⟩
          _ = eFin V.Fv V.gq A := by
              have hQ0 : (Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) ≠ 0 := pow_ne_zero _ (by simp [hq])
              have hQt : (Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
              rw [mul_comm ((Fintype.card F : ℝ≥0∞) ^ (V.Fv.kq + 1)), ← mul_assoc,
                ENNReal.mul_div_cancel_right hQ0 hQt, eFin]
      let ps := fPos V.Fv qv
      let Post : List (List K) → List Ev → Prop := fun rows h ↦
        ((commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv)) ∧
          V.fv rs ps rows = fun k ↦ cur (commits h) lane0 (ps k)
      refine ((Spec.ofNoMove (p := queryOpenings V.i (List.ofFn fun k ↦ (ps k : ℕ)))
        (Pre := fun h ↦ (commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv))
        (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
      · unfold escRet
        rw [retExp_queryP]
        split
        · rename_i rows hans
          rw [List.append_nil] at hans
          have hv := hok.hread h₀ hP.1 rs ps rows hans
          have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
            simp only [Post, List.append_nil, commits_append_query]
            refine ⟨hP, ?_⟩
            rw [hv]
            simp only [cur, hQ _ hP.1]
          rw [List.append_nil] at hpost
          simp [hpost]
        · exact le_rfl
      · refine Spec.ite (c := ∀ k, V.fv rs ps rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (ps k)))
          (fun hc ↦ ((chkU (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (V.WOK w)
            (WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
            (fun hw ↦ ⟨(Classical.choice (hok.hchk w σ hw rs s)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl⟩)).frameAll Ag hAg).mono (fun h hp ↦ ⟨trivial, ?_⟩) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl) (fun _ ↦ Spec.fail)
        obtain ⟨⟨hl, hpos⟩, hv⟩ := hp
        refine ⟨le_of_eq hl.symm, ?_⟩
        exact agree_of_posOK hpos fun k ↦ by rw [mem_agree0]; exact (hc k).symm.trans (congrFun hv k)
    refine (Rem.frameAll J2 hJ2).mono (fun h hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b h hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨⟨hcl, -, hag⟩, ⟨-, hg1, hr1⟩, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, s, _, _, e2, a2, hag, hcl hb⟩
  | _, ℓ, .mid M rest, a, hok, w, σ, N => by
    obtain ⟨h, hrest⟩ := hok
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecU I M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.g h.hg M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain Qf (WI.den w) σ a h.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsP I M.g ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      rw [e, h.hstab _ x hl1]
      simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
    refine ((((tailSpecU M.L I M.ht M.wd M.i M.gO M.gQ h.hgO h.hgQ (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A'
      (fun h' hl ps rows hans hi ↦ by
        rw [h.hread rs h' hl ps rows hans hi, hword _ hl]) h.hgap h.heO h.heOT h.heQ h.heQT).runRec N₁).frameAll
      J1 hJ1).mono (fun hh hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦
      Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP M.L I M.ht M.wd M.i M.gO M.gQ (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladSpecU rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedC (foldsC ℓ rs σ) o.y o.lam o.c) N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ⟨⟨by rw [hp.1.1.1.1, h.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
        rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hb⟩

end Ladder

/-! ## The deployed instance -/

/-- **The extractor's facts at a shape** (ASM's `GW` of `Stmt.openGood6`): at `P17`'s opening constants, the
history splits at `N₀` after one commitment, the rest is an accepting run of `whirP cl` for some claim
`cl`, and `OpenSem` holds on it (level 0 from W1's start agreement `750014 − 6`); elsewhere `True`. -/
def GWD (sh : Shape) (h : List Ev) : Prop :=
  openKey sh = true → ∃ N₀ cl, (commits (h.take N₀)).length = 1 ∧
    (whirP cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem WtE chalE2 ladD (w₀ cl) cl.2 (532601 - 5) (commits h) (h.drop N₀)

/-- **`Stmt.openGood6 GWD (whirAt whirP)`** (unfolded; ASM's `Stmt.openGood6` is on `lvm6/W2-asm`): from
one commitment the deployed opening accepts only on histories with `GWD`, each group's escape at most `εI`. -/
theorem openGood_W1 : ∀ sh cl, Nonempty (Spec (whirAt whirP sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWD sh h) Lvm6.εI 0 0) := by
  intro sh cl
  by_cases hk : openKey sh = true
  · have e : whirAt whirP sh cl = whirP cl := ite_eq_left hk
    rw [e]
    refine ⟨Spec.atLen fun N ↦ ?_⟩
    have hR : ∀ h₀ l b, ((commits h₀).length = ladD.i + 1 ∧ h₀.length = N) →
        (whirP cl).Reach h₀ l → (whirP cl).after l = some (.ret b) →
        (whirP cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
      fun h₀ l b hp _ ha ↦ by
        refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
        have hi : ladD.i + 1 = 1 := rfl
        rw [← hp.2]; simpa [hi] using hp.1
    exact (((ladSpecU ladD (532601 - 5) ladD_ok (w₀ cl) cl.2 N).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirP cl).after (h.drop N) = some (.ret b) ∧
        (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
          (fun b h hp hb _ ↦ ⟨N, cl, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl
  · have e : whirAt whirP sh cl = .fail := ite_eq_right hk
    rw [e]
    exact ⟨Spec.fail⟩

/-- **`GWD` at a given claim** (RG's F-RG-1): the opening's facts for the claim `cl` it was run on, so that the
extractor can match them with the ring phase's batched claim (ASM's `Stmt.openGoodC`). -/
def GWDc (sh : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  openKey sh = true → ∃ N₀, (commits (h.take N₀)).length = 1 ∧
    (whirP cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem WtE chalE2 ladD (w₀ cl) cl.2 (532601 - 5) (commits h) (h.drop N₀)

theorem GWDc.gwD {sh : Shape} {cl : StackClaim6} {h : List Ev} (hc : GWDc sh cl h) : GWD sh h :=
  fun hk ↦ let ⟨N, h1, h2, h3⟩ := hc hk; ⟨N, cl, h1, h2, h3⟩

/-- **`Stmt.openGoodC GWDc (whirAt whirP)`** (unfolded): `openGood_W1` with the claim as a parameter. -/
theorem openGood_W1C : ∀ sh cl, Nonempty (Spec (whirAt whirP sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWDc sh cl h) Lvm6.εI 0 0) := by
  intro sh cl
  by_cases hk : openKey sh = true
  · have e : whirAt whirP sh cl = whirP cl := ite_eq_left hk
    rw [e]
    refine ⟨Spec.atLen fun N ↦ ?_⟩
    have hR : ∀ h₀ l b, ((commits h₀).length = ladD.i + 1 ∧ h₀.length = N) →
        (whirP cl).Reach h₀ l → (whirP cl).after l = some (.ret b) →
        (whirP cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
      fun h₀ l b hp _ ha ↦ by
        refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
        have hi : ladD.i + 1 = 1 := rfl
        rw [← hp.2]; simpa [hi] using hp.1
    exact (((ladSpecU ladD (532601 - 5) ladD_ok (w₀ cl) cl.2 N).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp)
      le_rfl le_rfl le_rfl).traceAnd (fun b h ↦ (whirP cl).after (h.drop N) = some (.ret b) ∧
        (commits (h.take N)).length = 1) hR).mono (fun _ hp ↦ hp)
          (fun b h hp hb _ ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl
  · have e : whirAt whirP sh cl = .fail := ite_eq_right hk
    rw [e]
    exact ⟨Spec.fail⟩

end Lvm6.Whir

end ScopeLvm6WhirGW

section ScopeLvm6QKHead
-- New for lvm6 (Strike 2B): zero-midstate tree head in the node circuit (`D = 24, S = 1`):
-- `δ`, `ρ`, `D⁰ D¹`, `u`, `o₄ … o₂₄`, `r_lane` (`G(3) D(4)`), and `firstClaimT` (no `r_seg`, no `c_st`).


set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-! ## The program's head -/

/-- The raw values of §6.2 rows 1–6: `δ`, `ρ`, `D⁰ D¹`, `u`, `o₄ … o₂₄`, `r_lane` (`5` coords). -/
abbrev HeadV : Type := List K × List E2 × List E2 × E2 × List E2 × List E2

/-- **`treeProg`'s reads up to the 24 layers.** -/
def treeHeadProg (κ : ℕ) : VerifierProgram HeadV :=
  kReads 4 >>= fun δ ↦ gPoint gRho (κ - 2) >>= fun ρ ↦ e2Reads 8 >>= fun dd ↦ e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦ gPoint gSeg 4 >>= fun lanes ↦ pure (δ, ρ, dd, u, o', lanes)

/-- The rest of `treeProg` after its head (24 `16:1` RMFE layers + input end; no middle-state opening). -/
def treeRest (κ : ℕ) (v : HeadV) : VerifierProgram Lvm6.K.TreeOut :=
  layers6 κ (List.range 24)
    (firstClaimT (v.2.2.2.1 :: v.2.1) v.2.2.2.2.2 (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)) >>= fun claim ↦
  treeEnd6 κ claim >>= fun en ↦
  pure ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1,
    ⟨v.2.2.2.2.2, claim⟩, en⟩

/-- **`treeProg κ` is its head followed by the rest.** -/
theorem treeProg_head (κ : ℕ) : treeProg κ = treeHeadProg κ >>= treeRest κ := by
  simp only [treeProg, treeHeadProg, treeRest, kHead6, bind_assoc, pure_bind]

/-- The items of the zero-midstate head. -/
def headItems (κ : ℕ) : List Item :=
  [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++ ([.E 21] ++ [.G 3, .D 4]))))

theorem treeItems_head (κ : ℕ) : ∃ rest, treeItems κ = headItems κ ++ rest := by
  refine ⟨?_, ?_⟩
  rotate_left
  simp only [treeItems, Shape.treePart, ↓reduceIte, Shape.keccakCoreTape, headItems,
    List.cons_append, List.nil_append, List.append_assoc, show κ - 1 - 1 = κ - 2 by omega]
  rfl

/-! ## Lanes -/

/-- After `δ`. -/
def hA1 (a : ℕ) : ℕ := a + 4
/-- After `ρ` (`D(κ−2)`). -/
def hA2 (κ a : ℕ) : ℕ := hA1 a + 10 + 9 * (κ - 2)
/-- After `D⁰ D¹`. -/
def hA3 (κ a : ℕ) : ℕ := hA2 κ a + 16
/-- After `u`. -/
def hA4 (κ a : ℕ) : ℕ := hA3 κ a + 10
/-- After `o₄ … o₂₄`. -/
def hA5 (κ a : ℕ) : ℕ := hA4 κ a + 42

/-- The values the head reads, from the stream. -/
def headVals (M : Mem) (κ a : ℕ) : HeadV :=
  (words M a 4, ev2 M (ld2 (hA1 a + 1)) :: draws M (hA1 a + 10) (κ - 2), scal M (hA2 κ a) 8,
    ev2 M (ld2 (hA3 κ a + 1)), scal M (hA4 κ a) 21,
    ev2 M (ld2 (hA5 κ a + 1)) :: draws M (hA5 κ a + 10) 4)

theorem runs_e2Reads' (M : Mem) (n a : ℕ) :
    Runs M (layItems [.E n] a) (e2Reads n) (· = scal M a n) := by
  simpa [layItems] using runs_e2Reads M n a

theorem runs_kReads' (M : Mem) (n a : ℕ) :
    Runs M (layItems [.K n] a) (kReads n) (· = words M a n) := by
  simpa [layItems] using runs_kReads M n a

theorem runs_e2Read' (M : Mem) (a : ℕ) : Runs M (layItems [.E 1] a) e2Read (· = ev2 M (ld2 a)) := by
  simpa [layItems] using runs_e2Read M a

theorem runs_e2Sample' (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    Runs M (layItems [.G g] a) (e2Sample g) (· = ev2 M (ld2 (a + 1))) := by
  simpa [layItems] using runs_e2Sample M hg a

/-- **The head runs on the stream** to `headVals`. -/
theorem runs_treeHead (M : Mem) (κ a : ℕ) :
    Runs M (layItems (headItems κ) a) (treeHeadProg κ) (· = headVals M κ a) := by
  unfold headItems treeHeadProg
  simp only [layItems_append]
  refine runs_bind (runs_kReads' M 4 a) fun δ hδ ↦ runs_bind (runs_gPoint M (by norm_num) _ _)
    fun ρ hρ ↦ runs_bind (runs_e2Reads' M 8 _) fun dd hdd ↦ runs_bind (runs_e2Sample' M
      (by norm_num) _) fun u hu ↦ runs_bind (runs_e2Reads' M 21 _) fun o' ho ↦ ?_
  rw [show ∀ x, layItems [V.Item.G 3, .D 4] x = layItems [V.Item.G 3, .D 4] x ++ []
    from fun _ ↦ (List.append_nil _).symm]
  refine runs_bind (runs_gPoint M (by norm_num) _ _) fun rlane hrl ↦ runs_pure ?_
  rw [hδ, hρ, hdd, hu, ho, hrl]
  rfl

/-! ## The gadget -/

/-- **What the zero-midstate head gadget hands on.** -/
structure HeadC where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  o : List C2
  rlane : List C2
  lanes : List C2
  mu : List C2
  value : C2

/-- `o_m = (1+u)·D⁰_m + u·D¹_m`. -/
def oLowG (z u u1 : C2) (dd : List C2) (m : ℕ) : BM C2 :=
  g2Mul u (dd.getD (4 + m) default) z >>= fun t ↦ g2Mul u1 (dd.getD m default) t

/-- The cells of `D⁰ D¹`. -/
def ddL (κ a : ℕ) : List C2 := (List.range 8).map fun i ↦ ld2 (hA2 κ a + 2 * i)

/-- **The zero-midstate `16:1` RMFE head gadget** for `2^κ` rows, lanes from `a`. -/
def treeHeadG (κ a : ℕ) : BM HeadC :=
  let δ := (List.range 4).map fun i ↦ kc (a + i)
  let ρ := ld2 (hA1 a + 1) :: (List.range (κ - 2)).map fun i ↦ ld2 (hA1 a + 10 + 9 * i)
  let dd := ddL κ a
  let u := ld2 (hA3 κ a + 1)
  let o' := (List.range 21).map fun i ↦ ld2 (hA4 κ a + 2 * i)
  let rlane := ld2 (hA5 κ a + 1) :: (List.range 4).map fun i ↦ ld2 (hA5 κ a + 10 + 9 * i)
  g2Zero u >>= fun z ↦ g2One z >>= fun one ↦ g2One u >>= fun u1 ↦
  mapB (oLowG z u u1 dd) (List.range 4) >>= fun ol ↦
  g2EqTab z [one] rlane >>= fun lanes ↦
  g2EqTab z [one] ((u :: ρ).take 4) >>= fun mu ↦
  g2Dot z ((lanes.take 25).zip (ol ++ o')) >>= fun value ↦
  pure ⟨δ, ρ, dd, u, ol ++ o', rlane, lanes, mu, value⟩

/-! ## Algebra -/

theorem foldl_add_eq_sum : ∀ (l : List E2) (s : E2), l.foldl (· + ·) s = s + l.sum
  | [], s => by simp
  | x :: l, s => by rw [List.foldl_cons, foldl_add_eq_sum l, List.sum_cons, add_assoc]

/-- The table fold through `toE2` is `eqKernelF`'s. -/
theorem map_toE2_eqFold : ∀ (pt tab : List FE2),
    (pt.foldl eqStep2 tab).map FE2.toE2 =
      (pt.map FE2.toE2).foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) (tab.map FE2.toE2)
  | [], tab => rfl
  | r :: rs, tab => by
    rw [List.foldl_cons, map_toE2_eqFold rs, List.map_cons, List.foldl_cons]
    congr 1
    simp only [eqStep2, List.map_append, List.map_map]
    congr 1 <;> exact List.map_congr_left fun x _ ↦ by
      simp [Function.comp_apply, FE2.fe2_mul_eq, FE2.toE2_add, FE2.toE2_one]

theorem eqTab_ev2 {one : C2} {tab : List C2} (hone : one.val M = 1) (pt : List C2)
    (h : tab.map (C2.val M) = (pt.map (C2.val M)).foldl eqStep2 ([one].map (C2.val M))) :
    tab.map (ev2 M) = eqKernelF (pt.map (ev2 M)) := by
  have : tab.map (ev2 M) = (tab.map (C2.val M)).map FE2.toE2 := by simp [ev2, List.map_map]
  rw [this, h, map_toE2_eqFold, eqKernelF, List.map_map]
  simp [hone, Function.comp_def]
  rfl

/-- **The head gadget's cells represent the head's values and the unpacked first claim.** -/
def HeadRep (M : Mem) (o : HeadC) (v : HeadV) : Prop :=
  o.δ.map (kv M) = v.1 ∧ o.ρ.map (ev2 M) = v.2.1 ∧ o.dd.map (ev2 M) = v.2.2.1 ∧ ev2 M o.u = v.2.2.2.1 ∧
    o.o.map (ev2 M) = oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1 ∧ o.rlane.map (ev2 M) = v.2.2.2.2.2 ∧
    o.lanes.map (ev2 M) = eqKernelF v.2.2.2.2.2 ∧
    o.mu.map (ev2 M) = (firstClaimT (v.2.2.2.1 :: v.2.1) v.2.2.2.2.2
      (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)).mu ∧
    ev2 M o.value = (firstClaimT (v.2.2.2.1 :: v.2.1) v.2.2.2.2.2
      (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)).value

theorem zip_map_mul (f : C2 → E2) : ∀ (xs ys : List C2),
    ((xs.zip ys).map fun e ↦ f e.1 * f e.2) = List.zipWith (· * ·) (xs.map f) (ys.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_map_mul f xs ys]

theorem ev2_sum (l : List FE2) : FE2.toE2 l.sum = (l.map FE2.toE2).sum := by
  exact map_list_sum FE2.ringEquivE2 l

/-- **The head gadget re-executes the head of `treeProg`**, and its cells carry `firstClaimT`. -/
theorem treeHead_runs (κ a : ℕ) :
    Hs c M (treeHeadG κ a) fun o ↦ Runs M (layItems (headItems κ) a) (treeHeadProg κ) (HeadRep M o) := by
  unfold treeHeadG
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2One z) fun one hone ↦
    hs_bind (hs_g2One _) fun u1 hu1 ↦ ?_
  rw [hz, add_zero] at hone
  refine hs_bind (hs_mapB _ (fun m ↦ u1.val M * ((ddL κ a).getD m default).val M +
      (ld2 (hA3 κ a + 1)).val M * ((ddL κ a).getD (4 + m) default).val M)
    (fun m ↦ hs_bind (hs_g2Mul _ _ _) fun t ht ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
      rw [hr, ht, hz, add_zero]) _) fun ol hol ↦ ?_
  refine hs_bind (hs_g2EqTab hz [one] _) fun lanes hlanes ↦
    hs_bind (hs_g2EqTab hz [one] _) fun mu hmu ↦
    hs_bind (hs_g2Dot _ _) fun value hvalue ↦
    hs_pure (runs_mono (runs_treeHead M κ a) fun v hv ↦ ?_)
  subst hv
  have hlan := eqTab_ev2 hone _ hlanes
  have hmu' := eqTab_ev2 hone _ hmu
  have hol' : ol.map (ev2 M) = oLow (ev2 M (ld2 (hA3 κ a + 1))) (scal M (hA2 κ a) 8) := by
    have : ol.map (ev2 M) = (ol.map (C2.val M)).map FE2.toE2 := by simp [ev2, List.map_map]
    rw [this, hol]
    simp only [oLow, scal, ddL, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true,
      List.cons_append]
    simp only [ev2, hu1, FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
    norm_num
  have hrl : (ld2 (hA5 κ a + 1) :: List.map (fun i ↦ ld2 (hA5 κ a + 10 + 9 * i))
      (List.range 4)).map (ev2 M) = (headVals M κ a).2.2.2.2.2 := by
    simp [headVals, draws, List.map_map]
  have hρe : (ld2 (hA1 a + 1) :: List.map (fun i ↦ ld2 (hA1 a + 10 + 9 * i))
      (List.range (κ - 2))).map (ev2 M) = (headVals M κ a).2.1 := by
    simp [headVals, draws, List.map_map]
  refine ⟨?_, hρe, ?_, rfl, ?_, hrl, ?_, ?_, ?_⟩
  · simp [lk, List.map_map]; rfl
  · simp [scal, List.map_map]; rfl
  · rw [List.map_append, hol']
    simp [scal, List.map_map]; rfl
  · rw [hlan, hrl]
  · dsimp only [firstClaimT]
    rw [hmu', List.map_take, List.map_cons, hρe]
    exact congrArg (fun x ↦ eqKernelF (List.take 4 (x :: (headVals M κ a).2.1))) rfl
  · rw [ev2, hvalue, hz, zero_add, ev2_sum, List.map_map]
    simp only [firstClaimT, dotF]
    rw [foldl_add_eq_sum, zero_add]
    have hm : (FE2.toE2 ∘ fun e : C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2 := by
      funext e; simp [ev2, FE2.fe2_mul_eq]
    have ho : (List.map (fun i ↦ ld2 (hA4 κ a + 2 * i)) (List.range 21)).map (ev2 M) =
        scal M (hA4 κ a) 21 := by simp [scal, List.map_map]
    rw [hm, zip_map_mul, List.map_take, hlan, hrl, List.map_append, hol', ho]
    rfl

end Lvm6.QK

end ScopeLvm6QKHead

section ScopeLvm6QCRun
-- New for lvm6 (WP CC). The `V` side of CC's HARs: CB's `Runs` over the opening slots (`RunsO`),
-- its composition, the lift of CB's slots, and the reading primitives of W1's programs at `chalE2`
-- (scalars, ground groups, the bind, a commitment, an opening) and of RS's ring group.




/-!
# Running a DSL program on the opening slots (`RunsO`)

`RunsO M lay p P` is CB's `Runs` over `OEv`: with the grinds of the slots passing, every event list
matching the slots makes `p` return a value with `P`; `HarO gate g prog lay Rep` is `HsA` of it
(`harO_iff`). `runsO_bind`, `runsO_pure`, `runsO_mono`; `runsO_lift` takes any CB `Runs` fact to the
`.b` slots, and `harO_map_b` says CB's `Har` is `HarO` on them, so CB's and CC's gadgets compose.
Primitives: `runsO_readFs` (W1's `readFs chalE2 = e2Reads`), `runsO_ground` (a ground group
`G(g) D(k)`: the answers' values are the lanes, the grind holds by `PowLayO`), `runsO_sep`,
`runsO_commit`, `runsO_query` (the rows are the slot's words), `runsO_ringProg`.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

/-! ## Slots -/

theorem bl_append (l₁ l₂ : List LEv) : bl (l₁ ++ l₂) = bl l₁ ++ bl l₂ := List.map_append

theorem oevMatch_append {M : Mem} : ∀ {l₁ l₂ : List OEv} {evs : List Ev},
    OEvMatch M (l₁ ++ l₂) evs → ∃ e₁ e₂, evs = e₁ ++ e₂ ∧ OEvMatch M l₁ e₁ ∧ OEvMatch M l₂ e₂
  | [], _, evs, h => ⟨[], evs, rfl, List.Forall₂.nil, h⟩
  | x :: l₁, l₂, evs, h => by
    cases h with
    | cons hx hr =>
      obtain ⟨e₁, e₂, rfl, h1, h2⟩ := oevMatch_append hr
      exact ⟨_ :: e₁, e₂, rfl, List.Forall₂.cons hx h1, h2⟩

theorem powLayO_append {M : Mem} {l₁ l₂ : List OEv} (h : PowLayO M (l₁ ++ l₂)) :
    PowLayO M l₁ ∧ PowLayO M l₂ :=
  ⟨fun a g hm ↦ h a g (List.mem_append_left _ hm), fun a g hm ↦ h a g (List.mem_append_right _ hm)⟩

theorem oevMatch_bl {M : Mem} : ∀ {l : List LEv} {evs : List Ev},
    OEvMatch M (bl l) evs ↔ EvMatch M l evs
  | [], evs => by cases evs <;> simp [OEvMatch, EvMatch, bl]
  | x :: l, evs => by
    cases evs with
    | nil => simp [OEvMatch, EvMatch, bl]
    | cons e es =>
      have ih := @oevMatch_bl M l es
      simp only [OEvMatch, EvMatch, bl, List.map_cons, List.forall₂_cons, OEvM] at ih ⊢
      rw [ih]

theorem powLayO_bl {M : Mem} {l : List LEv} : PowLayO M (bl l) ↔ PowLay M l := by
  simp only [PowLayO, PowLay, bl, List.mem_map, OEv.b.injEq]
  exact ⟨fun h a g hm ↦ h a g ⟨_, hm, rfl⟩, fun h a g ⟨_, hm, he⟩ ↦ by subst he; exact h a g hm⟩

/-! ## `RunsO` -/

/-- **`p` runs on the slots `lay`** to a value with `P`. -/
def RunsO {β : Type} (M : Mem) (lay : List OEv) (p : VerifierProgram β) (P : β → Prop) : Prop :=
  PowLayO M lay → ∀ evs, OEvMatch M lay evs → ∃ out, p.after evs = some (.ret out) ∧ P out

theorem harO_iff {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List OEv)
    (Rep : Mem → α → β → Prop) :
    HarO gate g prog lay Rep ↔ ∀ c M, gate.val M = 1 → HsA c M g fun o ↦ RunsO M lay prog (Rep M o) :=
  Iff.rfl

/-- **CB's slots lift**: a `Runs` fact is a `RunsO` fact on the `.b` slots. -/
theorem runsO_lift {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P : β → Prop}
    (h : Runs M lay p P) : RunsO M (bl lay) p P := fun hp evs he ↦
  h (powLayO_bl.mp hp) evs (oevMatch_bl.mp he)

/-- **CB's `Har` is `HarO` on the `.b` slots.** -/
theorem harO_map_b {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List LEv)
    (Rep : Mem → α → β → Prop) : Har gate g prog lay Rep ↔ HarO gate g prog (bl lay) Rep := by
  constructor
  · intro h c M hg
    exact hsA_mono (h c M hg) fun o ho hp evs he ↦ ho (powLayO_bl.mp hp) evs (oevMatch_bl.mp he)
  · intro h c M hg
    exact hsA_mono (h c M hg) fun o ho hp evs he ↦ ho (powLayO_bl.mpr hp) evs (oevMatch_bl.mpr he)

theorem runsO_mono {β : Type} {M : Mem} {lay : List OEv} {p : VerifierProgram β} {P Q : β → Prop}
    (h : RunsO M lay p P) (hPQ : ∀ b, P b → Q b) : RunsO M lay p Q := fun hp evs he ↦ by
  obtain ⟨out, h1, h2⟩ := h hp evs he
  exact ⟨out, h1, hPQ _ h2⟩

theorem runsO_pure {β : Type} {M : Mem} {b : β} {P : β → Prop} (h : P b) :
    RunsO M [] (pure b : VerifierProgram β) P := fun _ evs he ↦ by
  cases he
  exact ⟨b, rfl, h⟩

theorem runsO_bind {β γ : Type} {M : Mem} {l₁ l₂ : List OEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hp : RunsO M l₁ p P)
    (hf : ∀ b, P b → RunsO M l₂ (f b) Q) : RunsO M (l₁ ++ l₂) (p >>= f) Q := fun hpw evs he ↦ by
  obtain ⟨hw1, hw2⟩ := powLayO_append hpw
  obtain ⟨e₁, e₂, rfl, h1, h2⟩ := oevMatch_append he
  obtain ⟨b, hb, hPb⟩ := hp hw1 e₁ h1
  obtain ⟨out, ho, hQ⟩ := hf b hPb hw2 e₂ h2
  refine ⟨out, ?_, hQ⟩
  show (p.bind f).after (e₁ ++ e₂) = _
  rw [VerifierProgram.after_bind_append f hb e₂, ho]

/-- `runsO_bind` with the slots given as one list. -/
theorem runsO_bind' {β γ : Type} {M : Mem} {l₁ l₂ l : List OEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hl : l = l₁ ++ l₂)
    (hp : RunsO M l₁ p P) (hf : ∀ b, P b → RunsO M l₂ (f b) Q) : RunsO M l (p >>= f) Q :=
  hl ▸ runsO_bind hp hf

/-! ## Primitives -/

/-- W1's reads at `chalE2` are K1's `E2` reads. -/
theorem readFs_eq : ∀ n, Whir.readFs Whir.chalE2 n = e2Reads n
  | 0 => rfl
  | n + 1 => by
    show (Whir.readF Whir.chalE2 >>= fun x ↦ Whir.readFs Whir.chalE2 n >>= fun xs ↦ pure (x :: xs)) = _
    rw [readFs_eq n]
    rfl

theorem runsO_readFs (M : Mem) (n a : ℕ) :
    RunsO M (bl (layItems [.E n] a)) (Whir.readFs Whir.chalE2 n) (· = scal M a n) := by
  rw [readFs_eq]
  simp only [layItems, List.append_nil]
  exact runsO_lift (runs_e2Reads M n a)

theorem runsO_readF (M : Mem) (a : ℕ) :
    RunsO M (bl (layItems [.E 1] a)) (Whir.readF Whir.chalE2) (· = ev2 M (ld2 a)) := by
  simp only [layItems, List.append_nil, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero,
    Nat.add_zero]
  exact runsO_lift (runs_e2Read M a)

/-- One draw: its value is the answer's lanes 0–1. -/
theorem runsO_sample (M : Mem) (a g : ℕ) :
    RunsO M [.b (.d a g)] VerifierProgram.sampleChallenge (fun x ↦ e2OfE x = ev2 M (ld2 a) ∧
      x.limb 2 = lk M (a + 2)) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | sample x =>
      obtain ⟨h0, h1, h2⟩ := hx
      exact ⟨x, rfl, by rw [ev2_ld2, e2OfE, h0, h1], h2⟩
    | _ => exact absurd hx (by simp [OEvM, EvM])

/-- The values of `k` draws from lane `a` (9 lanes apart). -/
theorem runsO_samples (M : Mem) : ∀ (k a : ℕ),
    RunsO M (bl ((List.range k).map fun i ↦ LEv.d (a + 9 * i) 0)) (VerifierProgram.sampleChallenges k)
      (fun cs ↦ cs.map e2OfE = draws M a k)
  | 0, a => runsO_pure rfl
  | k + 1, a => by
    rw [layD_succ]
    refine runsO_bind' (l₁ := [_]) rfl (runsO_sample M a 0) fun x hx ↦ runsO_bind' (l₂ := [])
      (List.append_nil _).symm (runsO_samples M k (a + 9)) fun xs hxs ↦ runsO_pure ?_
    rw [draws_succ, List.map_cons, hx.1, hxs]

theorem runsO_require {M : Mem} {c : Prop} [Decidable c] (hc : c) :
    RunsO M [] (VerifierProgram.require c) fun _ ↦ True :=
  fun _ evs he ↦ by
    cases he
    exact ⟨(), by simp [VerifierProgram.require, hc, VerifierProgram.after], trivial⟩

/-- **A ground group** `G(g) D(k)` from lane `a` (W1's `chalE2.grp` = F1's `grp6` = K1's `gPoint`):
the values are the lanes (the ground answer at `a + 1`, the further draws from `a + 10`), the grind
holds on the PoW lane. -/
theorem runsO_ground (M : Mem) {g : ℕ} (hg : g ≤ 64) (k a : ℕ) :
    RunsO M (bl (layItems [.G g, .D k] a)) (Whir.chalE2.grp g k)
      (· = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) := by
  show RunsO M _ (grp6 g k) _
  rw [← Lvm6.K.gPoint_eq_grp6]
  exact runsO_lift (runs_gPoint M hg k a)

/-- The answer `j` of a ground group with its nonce at `a`: the ground answer, then the draws. -/
def ansAt (a j : ℕ) : C2 := if j = 0 then ld2 (a + 1) else ld2 (a + 10 + 9 * (j - 1))

theorem ground_ans {M : Mem} {a k : ℕ} {v : List E2}
    (hv : v = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) {j : ℕ} (hj : j ≤ k) :
    v.getD j 0 = ev2 M (ansAt a j) := by
  subst hv
  rcases j with _ | j
  · simp [ansAt]
  · simp only [List.getD_cons_succ, draws, ansAt]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp

/-- The same for raw answers decoded by `e2OfE`. -/
theorem ground_ansE {M : Mem} {a k : ℕ} {v : List E}
    (hv : v.map e2OfE = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) {j : ℕ} (hj : j ≤ k) :
    e2OfE (v.getD j 0) = ev2 M (ansAt a j) := by
  have hlen : v.length = k + 1 := by
    have := congrArg List.length hv
    simpa [draws] using this
  have hj' : j < v.length := by omega
  have h3 : (v.map e2OfE)[j]? = some (e2OfE (v.getD j 0)) := by
    rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rfl
  rw [hv] at h3
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h3
    simp [ansAt, h3]
  · simp only [List.getElem?_cons_succ, draws, List.getElem?_map,
      List.getElem?_range (by omega : j < k), Option.map_some, Option.some.injEq] at h3
    rw [← h3]
    simp [ansAt]

/-- **A bind** (FORMAT6 §4 `B`, W1's `chalE2.sep` = `e2Sep`): one draw at `a`, value discarded. -/
theorem runsO_sep (M : Mem) (a : ℕ) : RunsO M [.b (.d a 0)] Whir.chalE2.sep fun _ ↦ True :=
  runsO_bind' (l₂ := []) (List.append_nil _).symm (runsO_sample M a 0) fun _ _ ↦
    runsO_pure (P := fun _ : Unit ↦ True) trivial

/-- **A commitment** of the slot's shape. -/
theorem runsO_commit (M : Mem) (ht wd : ℕ) :
    RunsO M [.c ht wd] (VerifierProgram.readCommitment ht wd) fun _ ↦ True := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | commit h w word =>
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨(), by simp [VerifierProgram.readCommitment, VerifierProgram.after], trivial⟩
    | _ => exact absurd hx (by simp [OEvM])

/-- **An opening**: the rows are the slot's words. -/
theorem runsO_query (M : Mem) (i : ℕ) (ps : List ℕ) (rows : List (List (Option ℕ))) :
    RunsO M [.o rows] (VerifierProgram.queryOpenings i ps) (· = rowsOf M rows) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | query rs =>
      exact ⟨rs, by simp [VerifierProgram.queryOpenings, VerifierProgram.after], hx⟩
    | _ => exact absurd hx (by simp [OEvM])

end Lvm6.QC

end ScopeLvm6QCRun

section ScopeLvm6QCFinStmt
-- New for lvm6 (WP CC8). The frozen statements of the final WHIR level in the node circuit (CC-8):
-- the re-execution of W1's `finP` at `chalE2` with the deployed terminal check `chkE` (the tail
-- sumcheck), the weight at the final point as a cell (NODE §6a: `wFinG`), and the glue step that
-- builds that cell level by level (`docs/lvm6/stages/CC-circuit.md`, "CC8").



/-!
# CC-8's frozen statements

**Layout** (FORMAT6 v2.2.1 §6.6, `i = 4`, W1's `finP` order, CC's lane conventions): from lane `a`,
`ℓ` fold rounds (27 lanes each), the final polynomial's `nf` scalars `E(nf)`, the query group
`G(gq) D(kq)`, the `t` openings of `lev` at width `wdI` (cursor `finOpenAt`, first leaf word at
`cursor − 4`, as `layTail`), then the `κ` tail rounds `R(2, gT)` (14 lanes each) from
`cursor + t·openStride lev` (CC §2's lane after the openings).

**The gadgets the statement takes** (as CC-3 takes `posG`, `valsG`):
* `posG` meets `PosOK Fv.pos` (CC-3a's form);
* `fvG rc` meets `ValsAt` for the verifier's row fold `fv rs` (no high part: `hi` is ignored),
  whenever the cells `rc` represent the rounds `rs`;
* `fpG` meets `FpAt Fv`: the final polynomial `fpoly s` at the positions' domain points;
* `wG` meets `WAt Pre w` (**NODE §6a's `wC`**): on memories with `Pre`, from cells of the level's
  rounds and of the tail challenges `τ` (`w.1` of them), its output is the folded weight's table at `τ`, i.e.
  `chkE`'s `Φ(τ)`. `Pre` carries what the cell needs from the earlier levels (their cells represent
  their outputs), so the ghost weight `w` of `finP` is replaced by a cell.

**The statements**:
* `FinHarStmt Fv G` (**CC-8**): `G posG fvG fpG wG g gT κ ℓ lev wdI a σc gate` re-executes
  `finP WtE chalE2 Fv g gq i ℓ fv (chkE gT κ) w σ` on `layFin`, and on memories with `Pre` whose
  cell `σc` holds the claim `σ`, the program returns `true`.
* `WhAt κ whG`: a gadget giving `Ŵ_i(K(x))` for `i < κ` at a position cell `x` (CC-3b's table).
* `WGlueStmt G` (**CC-8g**, the glue step of `wFinG`): from a weight gadget `wGp` for an admitted
  weight `w` of a level (`wokE`), a `Ŵ` gadget and the cells of that level's rounds and interface,
  `G wGp whG rcP oc` is a weight gadget for the next level's weight `wGlueE … (wFolds ℓ rs w) o`.

Category A (CC8): `layFin`, `finOpenAt`, `FinOutC`, `FpAt`, `WAt`, `WhAt` and the statements;
`finP`, `chkE`, `fvE`, `WtE`, `wGlueE`, `wokE` are W1's.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)

/-! ## Geometry -/

/-- The final level's openings' cursor: the lane after the query group. -/
def finOpenAt (nf kq ℓ a : ℕ) : ℕ := a + 27 * ℓ + 2 * nf + 9 + 10 + 9 * kq

/-- **The final level's slots** from lane `a`: `ℓ` fold rounds, `E(nf)`, `B`, `G(gq) D(kq)`, the `t`
openings, the `κ` tail rounds `R(2, gT)`. -/
def layFin (nf kq t κ : ℕ) (lev : Level) (wdI g gq gT ℓ a : ℕ) : List OEv :=
  layRounds g ℓ a ++ bl (layItems [.E nf, .B, .G gq, .D kq] (a + 27 * ℓ)) ++
    [.o (openRows lev wdI (finOpenAt nf kq ℓ a - 4) t)] ++
    bl (layItems (rep κ (rnd 2 gT)) (finOpenAt nf kq ℓ a + t * openStride lev))

/-- The final level's cells: the rounds, the scalars, the positions, the tail challenges. -/
structure FinOutC where
  rc : List RndC
  s : List C2
  ps : List Cell
  tau : List C2

/-! ## The gadgets -/

/-- **A final-polynomial gadget**: from the scalars' cells and the position cells, the final
polynomial `fpoly s` at the positions' domain points. -/
def FpAt {n : ℕ} (Fv : Whir.FinIface E2 n) (G : List C2 → List Cell → Cell → BM (List C2)) :
    Prop :=
  ∀ (c : Ctx) (M : Mem) (sc : List C2) (ps : List Cell) (gate : Cell), gate.val M = 1 →
    HsA c M (G sc ps gate) fun fs ↦ ∀ p : Fin Fv.t → Fin n,
      posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        fs.map (ev2 M) = List.ofFn fun k ↦ (Fv.fpoly (sc.map (ev2 M)) Whir.lane0).eval (Fv.dom (p k))

/-- **A weight gadget** for the weight `w` on `ℓ` rounds, on memories with `Pre`: from cells
representing the `ℓ` rounds `rs` and cells `τ` for the weight's `w.1` remaining variables, the folded
weight's table at `τ`. (INT3: `τ.length = w.1` added. Over every `τ`, W1's level-0 weight `w₀`, which
reads its point through `padD`, and the claim gadgets at `τ ++ α₀` disagree for `τ.length ≠ 18`;
every call site uses `τ` of that length: the tail challenges of `finP` (`w.1 = κ`, `FinHarStmt`), the
glue's `α' ++ τ` (`wokE`'s `w.1 = ko + 1 = ℓ' + κ'`).) -/
def WAt {ℓ : ℕ} (Pre : Mem → Prop) (w : Whir.WtE.Wt (0 + ℓ))
    (G : List RndC → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (rc : List RndC) (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
    rs.length = ℓ → ∀ (τ : List C2), τ.length = w.1 → ∀ (gate : Cell), gate.val M = 1 →
      HsA c M (G rc τ gate) fun o ↦ ev2 M o = (Whir.wFolds Whir.WtE ℓ rs w).2 (τ.map (ev2 M))

/-- **A `Ŵ` gadget**: at a `K` cell `x`, the values `Ŵ_i(K(x))` for `i < κ`. -/
def WhAt (κ : ℕ) (G : Cell → Cell → BM (List C2)) : Prop :=
  ∀ (c : Ctx) (M : Mem) (x gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun ws ↦ ws.map (ev2 M) =
      (List.range κ).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits (kToNat (kv M x))))

/-! ## The frozen statements -/

/-- **CC-8, the final level** (statement): for the code facts `Fv`, the verifier's row fold `fv`,
and gadgets meeting `PosOK`, `ValsAt` (for `fv rs` when the cells represent `rs`), `FpAt` and
`WAt Pre w`, and a weight on the `κ` tail variables (`w.1 = κ`, INT3: `WAt` is now asked only at
points of `w.1` variables, here the `κ` tail challenges), the generator re-executes
`finP WtE chalE2 Fv g gq i ℓ fv (chkE gT κ) w σ` on `layFin`; on memories with `Pre` where `σc` holds
`σ`, the program returns `true`. -/
def FinHarStmt {n : ℕ} (Fv : Whir.FinIface E2 n)
    (G : ((Fin (Fv.kq + 1) → C2) → Cell → BM (List Cell)) →
      (List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)) →
      (List C2 → List Cell → Cell → BM (List C2)) → (List RndC → List C2 → Cell → BM C2) →
      ℕ → ℕ → ℕ → ℕ → Level → ℕ → ℕ → C2 → Cell → BM FinOutC) : Prop :=
  ∀ (fv : List (Whir.Rnd E2) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → E2) posG fvG fpG
    (ℓ : ℕ) (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop) wG,
    PosOK Fv.pos posG →
    (∀ c M rc rs, RndsRep M rc rs → ValsAt c M (fun _ ↦ fv rs) (fun _ ↦ fvG rc)) →
    FpAt Fv fpG → WAt Pre w wG →
    ∀ (g gq gT i κ : ℕ), g ≤ 64 → gq ≤ 64 → gT ≤ 64 → w.1 = κ →
    ∀ (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2) (gate : Cell),
      HarO gate (G posG fvG fpG wG g gT κ ℓ lev wdI a σc gate)
        (Whir.finP Whir.WtE Whir.chalE2 Fv g gq i ℓ fv (Whir.chkE gT κ) w σ)
        (layFin Fv.nf Fv.kq Fv.t κ lev wdI g gq gT ℓ a)
        fun M _ out ↦ Pre M → ev2 M σc = σ → out = true

/-- **CC-8g, the glue step of `wFinG`** (statement): for an admitted weight `w` of a level
(`wokE (ko + 1) ℓ`) with a weight gadget `wGp` on `Pre`, a `Ŵ` gadget for `ko + 1` values, and
cells `rcP`, `oc` of that level's rounds and interface, `G wGp whG rcP oc` is a weight gadget for
the next level's weight `wGlueE κ' ℓ' ko t h (wFolds ℓ rs w) o`, on the memories with `Pre` where
`rcP`, `oc` represent the `ℓ` rounds `rs` and the interface's output `o`. -/
def WGlueStmt (G : (List RndC → List C2 → Cell → BM C2) → (Cell → Cell → BM (List C2)) →
    List RndC → TailOutC → List RndC → List C2 → Cell → BM C2) : Prop :=
  ∀ (κ' ℓ' ko t h ℓ : ℕ), 0 + ℓ' + κ' = ko + 1 → ∀ (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop)
    wGp whG, Whir.wokE (ko + 1) ℓ w → WAt Pre w wGp → WhAt (ko + 1) whG →
    ∀ (rcP : List RndC) (rs : List (Whir.Rnd E2)) (oc : TailOutC) (o : Whir.TailOut E2 ko t (2 ^ h)),
      rs.length = ℓ →
      WAt (ℓ := ℓ') (fun M ↦ Pre M ∧ RndsRep M rcP rs ∧ TailRep M oc o)
        (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o) (G wGp whG rcP oc)

end Lvm6.QC

end ScopeLvm6QCFinStmt

section ScopeLvm6QCPos
-- New for lvm6 (WP CC). The deployed position gadget (CC-3a): the draw lanes decomposed into
-- asserted bits, the positions `K(p)` as sums of powers of `x` over those bits (W1's `posE2`).





/-!
# Positions from the draws' bits (generator and proof of `PosE2Stmt`)

`posGen B h c kq t ds gate`: `128·(kq + 1)` bit cells at `B, B + 1, …` (draw `j`'s lane 0 at
`B + 128j`, lane 1 at `B + 128j + 64`), each asserted `b·b + b = 0` (so `b ∈ {0, 1}`); each lane
asserted equal to `Σ_{z<64} x^z·b_z` (`laneG`); position `k` is the cell `Σ_{z<h} x^z·b_{off+z}`,
`off = 128·(k / c) + h·(k mod c)` (`posCell`). Rows: `2` per bit, `64 + 1` per lane, `h + 1` per
position. The bits of a word are unique (`rep_injective`: `x^0 … x^63` is a basis, from
`K.eq_sum_bits` and `|K| = 2^64`), so the cells are the digits of `e2Nat` and hold `K(p)`.
**`posE2Har B : PosE2Stmt (posGen B)`** for every base `B` (NODE places the bit cells).
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Finset

/-! ## Words and their bits -/

/-- The word with bits `b`: `Σ_{i<64} b_i·x^i`. -/
def rep (b : Fin 64 → Bool) : K := ∑ i : Fin 64, if b i then g ^ (i : ℕ) else 0

/-- The bits of a word. -/
def bitsK (a : K) : Fin 64 → Bool := fun i ↦ a.toBitVec.getLsbD i

theorem rep_bitsK (a : K) : rep (bitsK a) = a := (Ring.K.eq_sum_bits a).symm

theorem bitsK_injective : Function.Injective bitsK := fun a b h ↦
  BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ congrFun h ⟨i, hi⟩)

theorem bitsK_bijective : Function.Bijective bitsK := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨bitsK_injective, ?_⟩
  rw [card_K6]
  simp

theorem bitsK_rep (b : Fin 64 → Bool) : bitsK (rep b) = b := by
  obtain ⟨a, rfl⟩ := bitsK_bijective.2 b
  rw [rep_bitsK]

theorem bitsK_ofBits (d z : ℕ) (hz : z < 64) : bitsK (K.ofBits d) ⟨z, hz⟩ = d.testBit z := by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.getLsbD z = _
  rw [BF64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat]
  simp [hz]

theorem kToNat_ofBits {d : ℕ} (hd : d < 2 ^ 64) : kToNat (K.ofBits d) = d := by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.toNat = d
  rw [BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

/-- **A sum of powers of `x` over `0/1` values** is the word with those bits. -/
theorem sum_bits_eq_rep {m : ℕ} (hm : m ≤ 64) (T : ℕ → K) (hT : ∀ z < m, T z = 0 ∨ T z = 1) :
    ∑ z ∈ range m, g ^ z * T z = rep fun i ↦ decide ((i : ℕ) < m) && decide (T i = 1) := by
  unfold rep
  rw [← Finset.sum_range (fun i ↦ if (decide (i < m) && decide (T i = 1)) = true then g ^ i else 0),
    ← Finset.sum_range_add_sum_Ico _ hm,
    Finset.sum_eq_zero (s := Ico m 64) fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi
      simp [show ¬ i < m by omega], add_zero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' : z < m := Finset.mem_range.mp hz
  rcases hT z hz' with h | h <;> simp [h, hz']

/-! ## Facts on `FK` -/

theorem fk_eq_of_add {a b : FK} (h : a + b = 0) : a = b :=
  calc a = a + (b + b) := by rw [fk_add_self, add_zero]
    _ = (a + b) + b := by ring
    _ = b := by rw [h, zero_add]

theorem k_one_add_one : (1 : K) + 1 = 0 := by
  rw [← FK.toBF64_one, ← FK.toBF64_add, fk_add_self, FK.toBF64_zero]

theorem fk_bool {b : FK} (h : b * b + b = 0) : FK.toBF64 b = 0 ∨ FK.toBF64 b = 1 := by
  have h' : FK.toBF64 b * (FK.toBF64 b + 1) = 0 := by
    rw [mul_add, mul_one, ← FK.toBF64_mul, ← FK.toBF64_add, h, FK.toBF64_zero]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · right
    calc FK.toBF64 b = FK.toBF64 b + (1 + 1) := by rw [k_one_add_one, add_zero]
      _ = (FK.toBF64 b + 1) + 1 := by ring
      _ = 1 := by rw [h1, zero_add]

theorem toBF64_sum (s : Finset ℕ) (f : ℕ → FK) :
    FK.toBF64 (∑ i ∈ s, f i) = ∑ i ∈ s, FK.toBF64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FK.toBF64_add, ih]

theorem toBF64_gpow : ∀ z : ℕ, FK.toBF64 (Build.gpow z) = g ^ z
  | 0 => by rw [Build.gpow, pow_zero, FK.toBF64_one, pow_zero]
  | z + 1 => by
    rw [Build.gpow, pow_succ, FK.toBF64_mul, ← Build.gpow, toBF64_gpow z, pow_succ]
    rfl

theorem ofK_zero : FE.ofK 0 = 0 := rfl

/-! ## Gadgets -/

variable {c : Ctx} {M : Mem}

theorem hsA_assert0 {a gate : Cell} (hg : gate.val M = 1) :
    HsA c M (assert0 a gate) fun _ ↦ a.val M = 0 := by
  intro p _ ha
  have := assert0_spec ha
  rwa [hg, one_mul] at this

/-- `b·b + b`, asserted `0`. -/
def boolG (x gate : Cell) : BM Unit := mulAdd .K x x x >>= fun m ↦ assert0 m gate

theorem hsA_boolG {n : ℕ} {gate : Cell} (hg : gate.val M = 1) :
    HsA c M (boolG (kc n) gate) fun _ ↦ M.k n * M.k n + M.k n = 0 :=
  hsA_bind (hsA_of_hs (hs_mulAdd .K (kc n) (kc n) (kc n))) fun m hm ↦
    hsA_mono (hsA_assert0 hg) fun _ h ↦ by
      rw [hm] at h
      simp only [Cell.val_K, ← Build.ofK_mul, ← Build.ofK_add] at h
      exact Build.ofK_inj (h.trans ofK_zero.symm)

/-- The bit cells `B … B + n − 1`, each asserted `0/1`. -/
def boolsG (B : ℕ) (gate : Cell) : ℕ → BM Unit
  | 0 => pure ()
  | n + 1 => boolsG B gate n >>= fun _ ↦ boolG (kc (B + n)) gate

theorem hsA_boolsG {B : ℕ} {gate : Cell} (hg : gate.val M = 1) : ∀ n,
    HsA c M (boolsG B gate n) fun _ ↦ ∀ i < n, M.k (B + i) * M.k (B + i) + M.k (B + i) = 0
  | 0 => hsA_pure fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | n + 1 => hsA_bind (hsA_boolsG hg n) fun _ h₁ ↦ hsA_mono (hsA_boolG hg) fun _ h₂ i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h₁ i h
      · exact h₂

/-- `acc + Σ_{z<m} x^z·b_{base+z}`. -/
def sumG (B base : ℕ) (acc : Cell) : ℕ → BM Cell
  | 0 => pure acc
  | m + 1 => sumG B base acc m >>= fun a ↦ lin .K (Build.gpow m) 0 a (kc (B + base + m))

theorem hs_sumG (B base : ℕ) (acc : Cell) : ∀ m,
    Hs c M (sumG B base acc m) fun r ↦
      r.val M = acc.val M + FE.ofK (∑ z ∈ range m, Build.gpow z * M.k (B + base + z))
  | 0 => hs_pure (by rw [Finset.sum_range_zero, ofK_zero, add_zero])
  | m + 1 => hs_bind (hs_sumG B base acc m) fun a ha ↦
      hs_mono (hs_lin .K (Build.gpow m) 0 a (kc (B + base + m))) fun r hr ↦ by
        rw [hr, ha, Cell.val_K, ← Build.ofK_mul, ofK_zero, add_zero, Finset.sum_range_succ, Build.ofK_add,
          add_assoc]

/-- A lane asserted equal to its bits' word. -/
def laneG (B base : ℕ) (lane gate : Cell) : BM Unit :=
  sumG B base lane 64 >>= fun a ↦ assert0 a gate

theorem hsA_laneG {B base : ℕ} {lane gate : Cell} (hg : gate.val M = 1) :
    HsA c M (laneG B base lane gate) fun _ ↦
      kv M lane = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hsA_bind (hsA_of_hs (hs_sumG B base lane 64)) fun a ha ↦ hsA_mono (hsA_assert0 hg) fun _ h ↦ by
    rw [ha] at h
    have h0 : (lane.val M).c₀ + ∑ z ∈ range 64, Build.gpow z * M.k (B + base + z) = 0 := congrArg FE.c₀ h
    rw [kv, fk_eq_of_add h0, toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul, toBF64_gpow]

/-- A position cell: `Σ_{z<h} x^z·b_{base+z}` (from a zero `b_B + b_B`). -/
def posCell (B base h : ℕ) : BM Cell := lin .K 1 0 (kc B) (kc B) >>= fun z ↦ sumG B base z h

theorem hs_posCell (B base h : ℕ) :
    Hs c M (posCell B base h) fun r ↦
      kv M r = ∑ z ∈ range h, g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hs_bind (hs_lin .K 1 0 (kc B) (kc B)) fun z hz ↦ hs_mono (hs_sumG B base z h) fun r hr ↦ by
    have hz0 : (z.val M).c₀ = 0 := by
      rw [hz]
      simp only [Cell.val_K, ← Build.ofK_mul, ← Build.ofK_add]
      show M.k B + 1 * M.k B + 0 = 0
      rw [one_mul, add_zero, fk_add_self]
    have : (r.val M).c₀ = (z.val M).c₀ + ∑ z ∈ range h, Build.gpow z * M.k (B + base + z) :=
      congrArg FE.c₀ hr
    rw [kv, this, hz0, zero_add, toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul, toBF64_gpow]

/-- The draw cells as a function of `ℕ`. -/
def dsAt {kq : ℕ} (ds : Fin (kq + 1) → C2) (j : ℕ) : C2 :=
  if hj : j < kq + 1 then ds ⟨j, hj⟩ else default

/-- Draws `0 … n − 1`: lane 0 on bits `128j …`, lane 1 on bits `128j + 64 …`. -/
def lanesG (B : ℕ) (gate : Cell) (dd : ℕ → C2) : ℕ → BM Unit
  | 0 => pure ()
  | n + 1 => lanesG B gate dd n >>= fun _ ↦ laneG B (128 * n) (dd n).re gate >>= fun _ ↦
      laneG B (128 * n + 64) (dd n).im gate

theorem hsA_lanesG {B : ℕ} {gate : Cell} (hg : gate.val M = 1) (dd : ℕ → C2) : ∀ n,
    HsA c M (lanesG B gate dd n) fun _ ↦ ∀ j < n,
      kv M (dd j).re = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + 128 * j + z)) ∧
      kv M (dd j).im = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + (128 * j + 64) + z))
  | 0 => hsA_pure fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | n + 1 => hsA_bind (hsA_lanesG hg dd n) fun _ h₁ ↦ hsA_bind (hsA_laneG hg) fun _ h₂ ↦
      hsA_mono (hsA_laneG hg) fun _ h₃ j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h₁ j h
        · exact ⟨h₂, h₃⟩

/-- Positions `0 … t − 1`. -/
def posCells (B h c : ℕ) : ℕ → BM (List Cell)
  | 0 => pure []
  | t + 1 => posCells B h c t >>= fun ps ↦ posCell B (128 * (t / c) + h * (t % c)) h >>= fun p ↦
      pure (ps ++ [p])

theorem hs_posCells (B h cc : ℕ) : ∀ t,
    Hs c M (posCells B h cc t) fun ps ↦ ps.map (kv M) = (List.range t).map fun k ↦
      ∑ z ∈ range h, g ^ z * FK.toBF64 (M.k (B + (128 * (k / cc) + h * (k % cc)) + z))
  | 0 => hs_pure rfl
  | t + 1 => hs_bind (hs_posCells B h cc t) fun ps hps ↦ hs_bind (hs_posCell B _ h) fun p hp ↦
      hs_pure (by rw [List.map_append, hps, List.range_succ, List.map_append]; simp [hp])

/-- **The deployed position gadget** with its bit cells from `B`. -/
def posGen (B h c kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) : BM (List Cell) :=
  boolsG B gate (128 * (kq + 1)) >>= fun _ ↦ lanesG B gate (dsAt ds) (kq + 1) >>= fun _ ↦
    posCells B h c t

/-! ## The digits -/

/-- A lane's bits are the asserted bits. -/
theorem lane_bits {T : ℕ → K} {w : K} (hT : ∀ z < 64, T z = 0 ∨ T z = 1)
    (hw : w = ∑ z ∈ range 64, g ^ z * T z) (z : ℕ) (hz : z < 64) :
    (kToNat w).testBit z = decide (T z = 1) := by
  have hrep := congrArg bitsK (hw.trans (sum_bits_eq_rep le_rfl T hT))
  rw [bitsK_rep] at hrep
  have := congrFun hrep ⟨z, hz⟩
  simp only [bitsK] at this
  show w.toBitVec.toNat.testBit z = _
  rw [BitVec.testBit_toNat, this]
  simp [hz]

/-- **A position's digit**: the asserted bits of its draw. -/
theorem digit_eq {h off : ℕ} {T : ℕ → K} (hT : ∀ z < 128, T z = 0 ∨ T z = 1) {re im : K}
    (hre : re = ∑ z ∈ range 64, g ^ z * T z) (him : im = ∑ z ∈ range 64, g ^ z * T (64 + z))
    (hh : h ≤ 64) (hoff : off + h ≤ 128) :
    kToNat (∑ z ∈ range h, g ^ z * T (off + z)) =
      (kToNat re + 2 ^ 64 * kToNat im) / 2 ^ off % 2 ^ h := by
  set N := kToNat re + 2 ^ 64 * kToNat im
  set d := N / 2 ^ off % 2 ^ h
  have hd : d < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hh)
  have hNbit : ∀ n < 128, N.testBit n = decide (T n = 1) := by
    intro n hn
    have hre' := lane_bits (fun z hz ↦ hT z (by omega)) hre
    have him' := lane_bits (T := fun z ↦ T (64 + z)) (fun z hz ↦ hT (64 + z) (by omega)) him
    have hN : N = 2 ^ 64 * kToNat im + kToNat re := by simp only [N]; ring
    rw [hN, Nat.testBit_two_pow_mul_add _ (show LeanVM.Protocol.Verifier.kToNat re < 2 ^ 64 from
      re.toBitVec.isLt)]
    split_ifs with h64
    · exact hre' n h64
    · rw [him' (n - 64) (by omega), show 64 + (n - 64) = n by omega]
  rw [← kToNat_ofBits hd]
  congr 1
  rw [sum_bits_eq_rep hh (fun z ↦ T (off + z)) (fun z hz ↦ hT _ (by omega)), ← rep_bitsK (K.ofBits d)]
  congr 1
  funext i
  rw [bitsK_ofBits d i i.isLt]
  simp only [d, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : (i : ℕ) < h
  · rw [show (i : ℕ) + off = off + i by omega, hNbit (off + i) (by omega)]
    try simp [hi]
  · simp [hi]

/-- **CC-3a proved**: the gadget computes W1's deployed positions, for every bit base `B`. -/
theorem posE2Har (B : ℕ) : PosE2Stmt (posGen B) := by
  intro h c kq t hc ht hch hh cc M ds gate hg
  refine hsA_bind (hsA_boolsG hg _) fun _ hb ↦ hsA_bind (hsA_lanesG hg (dsAt ds) _) fun _ hl ↦
    hsA_of_hs (hs_mono (hs_posCells B h c t) fun ps hps ↦ ?_)
  set T : ℕ → K := fun i ↦ FK.toBF64 (M.k (B + i)) with hTdef
  have hT : ∀ i < 128 * (kq + 1), T i = 0 ∨ T i = 1 := fun i hi ↦ fk_bool (hb i hi)
  have hlen : ps.length = t := by simpa using congrArg List.length hps
  unfold posOf
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < t := by simpa [hlen] using h1
  have hj : k / c < kq + 1 := (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  have hpk : kv M ps[k] = ∑ z ∈ range h, g ^ z * T (128 * (k / c) + (h * (k % c) + z)) := by
    have e := congrArg (fun l ↦ l[k]?) hps
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_range hk, Option.map_some, Option.some.injEq] at e
    rw [e]
    exact Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega
  have hkc : h * (k % c) + h ≤ 128 := by
    have := Nat.mod_lt k hc
    calc h * (k % c) + h = h * (k % c + 1) := by ring
      _ ≤ h * c := Nat.mul_le_mul_left _ this
      _ ≤ 128 := by rw [Nat.mul_comm]; exact hch
  obtain ⟨hre, him⟩ := hl (k / c) hj
  have hT' : ∀ z < 128, T (128 * (k / c) + z) = 0 ∨ T (128 * (k / c) + z) = 1 :=
    fun z hz ↦ hT _ (by nlinarith)
  have hd := digit_eq (T := fun z ↦ T (128 * (k / c) + z)) hT'
    (re := kv M (dsAt ds (k / c)).re) (im := kv M (dsAt ds (k / c)).im)
    (hre.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega))
    (him.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega)) hh hkc
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [hpk, hd]
  simp only [Whir.posE2, Whir.e2Nat, dsAt, dif_pos hj, ← pow_mul]
  rfl

end Lvm6.QC

end ScopeLvm6QCPos

section ScopeLvm6QCRing
-- New for lvm6 (WP CC). Generators and HARs of ring switching's arithmetic in the node circuit:
-- the batched stack claim's value (`ring_target`, then the claims by the powers of `λ₀`, at most
-- `J₀` claims) and the ring claim's weight at a point (`ring_weight` of `ring_coefficients`), as
-- `E2` gadgets (CC-6, CC-7 of `Lvm6QCStmt`).



/-!
# Ring switching's arithmetic (generator and HAR)

Each gadget transcribes RS's verifier function over `FE2` (the twin of `Lvm6RingMap`), operation
for operation; RS's `toE2_ringTarget`, `toE2_ringCoefficients`, `toE2_ringWeight` carry the value
to `E2`.

* `sqN z v n`: `n` squarings (`frobenius8 v p` is `8p` of them); `psiG`: `ring_psi`'s fold;
  `hornerG`: `polyEvalF` (Horner, lowest coefficient last); `tgtLoop`, `tgtG`: `ring_target`.
* **`ringValGen`**, **`ringValHar : RingValStmt ringValGen`**: `ring_target` then Horner at `λ₀`
  over the claim values (`dotF_powersF`: `dotF (powers(λ, n)) l = polyEvalF l λ` for `|l| = n`).
  About `8·(8 + 64 + 28 + 1) + 64·16 ≈ 1,840` products for the target, `|vs| + 1` for the batch.
* **`ringTargetGen`**, **`batchGen`** (CC-6a/b): the two halves alone, for a batch in FORMAT6 §6.5's
  claim order.
* `coefG`, `prodG`, `wG`; **`ringWeightGen`**, **`ringWeightHar : RingWeightStmt ringWeightGen`**:
  `64` coefficients (`64` products, `512` squarings), then `64·(3|r| + |r|)` operations.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Ring (frobenius8 ringPsi ringTarget ringMapWidth ringCoefficients ringWeight)

variable {c : Ctx} {M : Mem}

/-! ## Pure facts -/

theorem foldl_range_succ {α : Type} (f : α → ℕ → α) (a : α) (n : ℕ) :
    (List.range (n + 1)).foldl f a = f ((List.range n).foldl f a) n := by
  rw [List.range_succ, List.foldl_append]
  rfl

theorem foldl_add_eq {F : Type} [AddCommMonoid F] : ∀ (a : F) (l : List F),
    l.foldl (· + ·) a = a + l.sum
  | a, [] => by simp
  | a, x :: l => by rw [List.foldl_cons, foldl_add_eq, List.sum_cons, add_assoc]

theorem dotF_eq_sum {F : Type} [Field F] (l r : List F) : dotF l r = (List.zipWith (· * ·) l r).sum := by
  rw [dotF, foldl_add_eq, zero_add]

theorem polyEvalF_cons {F : Type} [Field F] (x : F) (l : List F) (b : F) :
    polyEvalF (x :: l) b = polyEvalF l b * b + x := rfl

theorem dotF_powersFromF {F : Type} [Field F] (b : F) : ∀ (acc : F) (l : List F),
    dotF (powersFromF acc b l.length) l = acc * polyEvalF l b
  | acc, [] => by simp [dotF, powersFromF, polyEvalF]
  | acc, x :: xs => by
    have ih := dotF_powersFromF b (acc * b) xs
    rw [dotF_eq_sum] at ih ⊢
    rw [List.length_cons, powersFromF, List.zipWith_cons_cons, List.sum_cons, ih, polyEvalF_cons]
    ring

/-- **The batch is Horner's rule at `λ`**: `dotF (powers(λ, |l|)) l = polyEvalF l λ`. -/
theorem dotF_powersF {F : Type} [Field F] (b : F) (l : List F) :
    dotF (powersF b l.length) l = polyEvalF l b := by
  rw [powersF, dotF_powersFromF, one_mul]

theorem map_polyEvalF' {F G : Type} [Field F] [Field G] (φ : F →+* G) (x : F) :
    ∀ l : List F, φ (polyEvalF l x) = polyEvalF (l.map φ) (φ x)
  | [] => by simp [polyEvalF]
  | a :: l => by
    rw [polyEvalF_cons, List.map_cons, polyEvalF_cons, map_add, map_mul, map_polyEvalF' φ x l]

theorem toE2_polyEvalF (l : List FE2) (x : FE2) :
    FE2.toE2 (polyEvalF l x) = polyEvalF (l.map FE2.toE2) (FE2.toE2 x) := by
  rw [show (FE2.toE2 : FE2 → E2) = ⇑FE2.ringEquivE2 from rfl]
  exact map_polyEvalF' FE2.ringEquivE2.toRingHom x l

theorem map_ev2 (l : List C2) : l.map (ev2 M) = (l.map (C2.val M)).map FE2.toE2 := by
  rw [List.map_map]
  rfl

/-! ## Squarings, `ring_psi`, Horner -/

/-- `n` squarings of `v` (`z` a zero). -/
def sqN (z v : C2) : ℕ → BM C2
  | 0 => pure v
  | n + 1 => sqN z v n >>= fun r ↦ g2Mul r r z

theorem hs_sqN {z : C2} (hz : z.val M = 0) (v : C2) : ∀ n,
    Hs c M (sqN z v n) fun r ↦ r.val M = (List.range n).foldl (fun x _ ↦ x * x) (v.val M)
  | 0 => hs_pure rfl
  | n + 1 => hs_bind (hs_sqN hz v n) fun r hr ↦ hs_mono (hs_g2Mul r r z) fun s hs ↦ by
    rw [hs, hz, add_zero, hr, foldl_range_succ]

theorem hs_frob {z : C2} (hz : z.val M = 0) (v : C2) (p : ℕ) :
    Hs c M (sqN z v (8 * p)) fun r ↦ r.val M = frobenius8 (v.val M) p :=
  hs_sqN hz v (8 * p)

/-- `ring_psi`'s fold from the accumulator `(a₁, a₂)`. -/
def psiG (z : C2) : C2 → C2 → List C2 → BM (C2 × C2)
  | a1, a2, [] => pure (a1, a2)
  | a1, a2, gb :: gs => g2Mul gb a2 a1 >>= fun a1' ↦ g2Mul a2 a2 z >>= fun a2' ↦ psiG z a1' a2' gs

theorem hs_psiG {z : C2} (hz : z.val M = 0) : ∀ (a1 a2 : C2) (gs : List C2),
    Hs c M (psiG z a1 a2 gs) fun r ↦ (r.1.val M, r.2.val M) = (gs.map (C2.val M)).foldl
      (fun (acc : FE2 × FE2) gb ↦ (acc.1 + gb * acc.2, acc.2 * acc.2)) (a1.val M, a2.val M)
  | a1, a2, [] => hs_pure rfl
  | a1, a2, gb :: gs => hs_bind (hs_g2Mul gb a2 a1) fun a1' h1 ↦ hs_bind (hs_g2Mul a2 a2 z)
    fun a2' h2 ↦ hs_mono (hs_psiG hz a1' a2' gs) fun r hr ↦ by
      rw [hr, h1, h2, hz, add_zero, add_comm (gb.val M * a2.val M)]
      rfl

theorem hs_psi {z : C2} (hz : z.val M = 0) (gs : List C2) (s : C2) :
    Hs c M (psiG z z s gs >>= fun r ↦ pure r.1) fun r ↦
      r.val M = ringPsi (s.val M) (gs.map (C2.val M)) :=
  hs_bind (hs_psiG hz z s gs) fun r hr ↦ hs_pure (by
    have := congrArg Prod.fst hr
    simp only [hz] at this
    exact this)

/-- Horner's rule at `pt` (`polyEvalF`, lowest coefficient first in the list). -/
def hornerG (z pt : C2) : List C2 → BM C2
  | [] => pure z
  | x :: xs => hornerG z pt xs >>= fun acc ↦ g2Mul acc pt x

theorem hs_hornerG {z : C2} (hz : z.val M = 0) (pt : C2) : ∀ l : List C2,
    Hs c M (hornerG z pt l) fun r ↦ r.val M = polyEvalF (l.map (C2.val M)) (pt.val M)
  | [] => hs_pure (by rw [hz]; rfl)
  | x :: xs => hs_bind (hs_hornerG hz pt xs) fun acc h ↦ hs_mono (hs_g2Mul acc pt x) fun r hr ↦ by
    rw [hr, h, List.map_cons, polyEvalF_cons]

/-! ## `ring_target` -/

/-- `ring_target`'s loop over `p` (`p` from `7` down), from the accumulator `(a₁, a₂)`. -/
def tgtLoop (z : C2) (fs imgs : List C2) : List ℕ → C2 → C2 → BM C2
  | [], a1, _ => pure a1
  | p :: ps, a1, a2 => sqN z a2 8 >>= fun zz ↦ hornerG z zz imgs >>= fun e ↦
      sqN z e (8 * p) >>= fun fe ↦ g2Mul (fs.getD p z) fe a1 >>= fun a1' ↦ tgtLoop z fs imgs ps a1' zz

theorem getD_val {z : C2} (hz : z.val M = 0) (fs : List C2) (p : ℕ) :
    (fs.map (C2.val M)).getD p 0 = (fs.getD p z).val M := by
  rw [← hz, List.getD_map]

theorem hs_tgtLoop {z : C2} (hz : z.val M = 0) (fs imgs : List C2) : ∀ (ps : List ℕ) (a1 a2 : C2),
    Hs c M (tgtLoop z fs imgs ps a1 a2) fun r ↦ r.val M = (ps.foldl (fun (acc : FE2 × FE2) p ↦
      let zz := frobenius8 acc.2 1
      (acc.1 + (fs.map (C2.val M)).getD p 0 * frobenius8 (polyEvalF (imgs.map (C2.val M)) zz) p, zz))
        (a1.val M, a2.val M)).1
  | [], a1, _ => hs_pure rfl
  | p :: ps, a1, a2 => hs_bind (hs_frob hz a2 1) fun zz hzz ↦ hs_bind (hs_hornerG hz zz imgs)
    fun e he ↦ hs_bind (hs_frob hz e p) fun fe hfe ↦ hs_bind (hs_g2Mul (fs.getD p z) fe a1)
    fun a1' h1 ↦ hs_mono (hs_tgtLoop hz fs imgs ps a1' zz) fun r hr ↦ by
      rw [hr, h1, hfe, he, hzz, ← getD_val hz, List.foldl_cons, add_comm]

/-- **`ring_target`** (`x` the constant `GEN`). -/
def tgtG (z x : C2) (sv fs gs : List C2) : BM C2 :=
  mapB (fun s ↦ psiG z z s gs >>= fun r ↦ pure r.1) sv >>= fun imgs ↦
    tgtLoop z fs imgs [7, 6, 5, 4, 3, 2, 1, 0] z x

theorem hs_tgtG {z x : C2} (hz : z.val M = 0) (hx : x.val M = FE2.ofK FK.x) (sv fs gs : List C2) :
    Hs c M (tgtG z x sv fs gs) fun r ↦ r.val M =
      ringTarget (FE2.ofK FK.x) (sv.map (C2.val M)) (fs.map (C2.val M)) (gs.map (C2.val M)) :=
  hs_bind (hs_mapB _ (fun s ↦ ringPsi (s.val M) (gs.map (C2.val M))) (hs_psi hz gs) sv)
    fun imgs himgs ↦ hs_mono (hs_tgtLoop hz fs imgs _ z x) fun r hr ↦ by
      rw [hr, himgs, hz, hx, ringTarget, List.map_map]
      rfl

/-! ## CC-6: the batched claim's value -/

/-- **The batched claim's value**: `ring_target` (the constant `x` and a zero from `λ₀`'s cells),
then Horner at `λ₀` over `ring_target :: vs`. -/
def ringValGen (sv f g : List C2) (lam : C2) (vs : List C2) (_gate : Cell) : BM C2 :=
  g2Zero lam >>= fun z ↦ g2Const (FE2.ofK FK.x) lam >>= fun x ↦ tgtG z x sv f g >>= fun t ↦
    hornerG z lam (t :: vs)

/-- **CC-6 proved.** -/
theorem ringValHar : RingValStmt ringValGen := by
  intro c M sv f g lam vs gate _ _
  refine hsA_of_hs (hs_bind (hs_g2Zero lam) fun z hz ↦ hs_bind (hs_g2Const (FE2.ofK FK.x) lam)
    fun x hx ↦ hs_bind (hs_tgtG hz hx sv f g) fun t ht ↦ hs_mono (hs_hornerG hz lam (t :: vs))
    fun o ho μ r off cs hcs ↦ ?_)
  have hT : ev2 M t = ringTarget Ring.genE2 (sv.map (ev2 M)) (f.map (ev2 M)) (g.map (ev2 M)) := by
    rw [ev2, ht, Ring.toE2_ringTarget, map_ev2, map_ev2, map_ev2]
  have hlen : cs.length = vs.length := by simpa using congrArg List.length hcs
  simp only [Ring.stackClaim, Ring.batch, Ring.ringClaim, List.map_cons, List.length_cons]
  rw [hcs, ← hT, hlen, show vs.length + 1 = (ev2 M t :: vs.map (ev2 M)).length by simp,
    dotF_powersF]
  show FE2.toE2 (o.val M) = _
  rw [ho, toE2_polyEvalF, ← map_ev2]
  rfl

/-- **`ring_target` alone** (a zero and the constant `GEN` from any cell). -/
def ringTargetGen (sv f g : List C2) (_gate : Cell) : BM C2 :=
  g2Zero default >>= fun z ↦ g2Const (FE2.ofK FK.x) default >>= fun x ↦ tgtG z x sv f g

/-- **CC-6a proved.** -/
theorem ringTargetHar : RingTargetStmt ringTargetGen := by
  intro c M sv f g gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero default) fun z hz ↦ hs_bind (hs_g2Const (FE2.ofK FK.x) default)
    fun x hx ↦ hs_mono (hs_tgtG hz hx sv f g) fun o ho ↦ ?_)
  rw [ev2, ho, Ring.toE2_ringTarget, map_ev2, map_ev2, map_ev2]

/-- **The batch alone**: Horner at `λ` over the values (a zero from `λ`'s cells). -/
def batchGen (lam : C2) (vs : List C2) (_gate : Cell) : BM C2 :=
  g2Zero lam >>= fun z ↦ hornerG z lam vs

/-- **CC-6b proved.** -/
theorem batchHar : BatchValStmt batchGen := by
  intro c M lam vs gate _ _
  refine hsA_of_hs (hs_bind (hs_g2Zero lam) fun z hz ↦ hs_mono (hs_hornerG hz lam vs) fun o ho ↦ ?_)
  rw [← List.length_map (f := ev2 M) (as := vs), dotF_powersF]
  show FE2.toE2 (o.val M) = _
  rw [ho, toE2_polyEvalF, ← map_ev2]
  rfl

/-! ## CC-7: the ring claim's weight -/

/-- `ring_coefficients`' fold from the accumulator `(a₁, a₂)`: block after block. -/
def coefG (z : C2) : List C2 → List C2 → List C2 → BM (List C2 × List C2)
  | a1, a2, [] => pure (a1, a2)
  | a1, a2, fp :: fs => mapB (fun gb ↦ g2Mul fp gb z) a2 >>= fun prods ↦
      mapB (fun gb ↦ sqN z gb (8 * 1)) a2 >>= fun a2' ↦ coefG z (a1 ++ prods) a2' fs

theorem hs_coefG {z : C2} (hz : z.val M = 0) : ∀ (fs a1 a2 : List C2),
    Hs c M (coefG z a1 a2 fs) fun r ↦ (r.1.map (C2.val M), r.2.map (C2.val M)) =
      (fs.map (C2.val M)).foldl (fun (acc : List FE2 × List FE2) fp ↦
        (acc.1 ++ acc.2.map (fp * ·), acc.2.map (frobenius8 · 1))) (a1.map (C2.val M), a2.map (C2.val M)) := by
  intro fs
  induction fs with
  | nil => intro a1 a2; exact hs_pure rfl
  | cons fp fs ih =>
    intro a1 a2
    show Hs c M (mapB (fun gb ↦ g2Mul fp gb z) a2 >>= fun prods ↦
      mapB (fun gb ↦ sqN z gb (8 * 1)) a2 >>= fun a2' ↦ coefG z (a1 ++ prods) a2' fs) _
    have hm : ∀ gb : C2, Hs c M (g2Mul fp gb z) fun r ↦ r.val M = fp.val M * gb.val M := fun gb ↦
      hs_mono (hs_g2Mul fp gb z) fun r hr ↦ by rw [hr, hz, add_zero]
    refine hs_bind (hs_mapB (fun gb ↦ g2Mul fp gb z) (fun gb ↦ fp.val M * gb.val M) hm a2)
      fun prods hp ↦ ?_
    refine hs_bind (hs_mapB (fun gb ↦ sqN z gb (8 * 1)) (fun gb ↦ frobenius8 (gb.val M) 1)
      (fun gb ↦ hs_frob hz gb 1) a2) fun a2' h2 ↦ ?_
    refine hs_mono (ih (a1 ++ prods) a2') fun r hr ↦ ?_
    rw [hr, List.map_cons, List.foldl_cons, List.map_append, hp, h2]
    simp only [List.map_map, Function.comp_def]

/-- `Π (1 + a + b)` over the pairs, from `pr`. -/
def prodG (z : C2) : C2 → List (C2 × C2) → BM C2
  | pr, [] => pure pr
  | pr, (a, b) :: ps => g2One a >>= fun a1 ↦ g2Add a1 b >>= fun t ↦ g2Mul pr t z >>= fun pr' ↦
      prodG z pr' ps

theorem hs_prodG {z : C2} (hz : z.val M = 0) : ∀ (pr : C2) (ps : List (C2 × C2)),
    Hs c M (prodG z pr ps) fun r ↦ r.val M = (ps.map fun p ↦ (p.1.val M, p.2.val M)).foldl
      (fun product (p : FE2 × FE2) ↦ product * (1 + p.1 + p.2)) (pr.val M)
  | pr, [] => hs_pure rfl
  | pr, (a, b) :: ps => hs_bind (hs_g2One a) fun a1 h1 ↦ hs_bind (hs_g2Add a1 b) fun t ht ↦
    hs_bind (hs_g2Mul pr t z) fun pr' hp ↦ hs_mono (hs_prodG hz pr' ps) fun r hr ↦ by
      rw [hr, hp, ht, h1, hz, add_zero]
      rfl

/-- `ring_weight`'s fold over the coefficients from the accumulator `(a₁, a₂)`. -/
def wG (z : C2) (r' : List C2) : C2 → List C2 → List C2 → BM C2
  | a1, _, [] => pure a1
  | a1, a2, cc :: cs => prodG z cc (List.zip a2 r') >>= fun pr ↦ g2Add a1 pr >>= fun a1' ↦
      mapB (fun v ↦ g2Mul v v z) a2 >>= fun a2' ↦ wG z r' a1' a2' cs

theorem hs_wG {z : C2} (hz : z.val M = 0) (r' : List C2) : ∀ (a1 : C2) (a2 cs : List C2),
    Hs c M (wG z r' a1 a2 cs) fun r ↦ r.val M = ((cs.map (C2.val M)).foldl
      (fun (acc : FE2 × List FE2) cc ↦
        let product := (List.zip acc.2 (r'.map (C2.val M))).foldl
          (fun product (p : FE2 × FE2) ↦ product * (1 + p.1 + p.2)) cc
        (acc.1 + product, acc.2.map fun value ↦ value * value)) (a1.val M, a2.map (C2.val M))).1
  | a1, _, [] => hs_pure rfl
  | a1, a2, cc :: cs => hs_bind (hs_prodG hz cc (List.zip a2 r')) fun pr hp ↦
    hs_bind (hs_g2Add a1 pr) fun a1' h1 ↦ hs_bind (hs_mapB _ (fun v ↦ v.val M * v.val M)
      (fun v ↦ hs_mono (hs_g2Mul v v z) fun r hr ↦ by rw [hr, hz, add_zero]) a2) fun a2' h2 ↦
      hs_mono (hs_wG hz r' a1' a2' cs) fun r hr ↦ by
        rw [hr, h1, hp, h2, List.map_cons, List.foldl_cons, List.zip_map, List.map_map]
        rfl

/-- **The ring claim's weight**: the coefficients, then the weight (a zero from any cell). -/
def ringWeightGen (r r' f g : List C2) (_gate : Cell) : BM C2 :=
  g2Zero default >>= fun z ↦ coefG z [] g f >>= fun cg ↦ wG z r' z r cg.1

/-- **CC-7 proved.** -/
theorem ringWeightHar : RingWeightStmt ringWeightGen := by
  intro c M r r' f g gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero default) fun z hz ↦ hs_bind (hs_coefG hz f [] g) fun cg hcg ↦
    hs_mono (hs_wG hz r' z r cg.1) fun o ho ↦ ?_)
  have hc : cg.1.map (C2.val M) = ringCoefficients (f.map (C2.val M)) (g.map (C2.val M)) := by
    have := congrArg Prod.fst hcg
    exact this
  rw [ev2, ho, hz, map_ev2, map_ev2, map_ev2, map_ev2, ← Ring.toE2_ringCoefficients, ← hc,
    ← Ring.toE2_ringWeight]
  rfl

end Lvm6.QC

end ScopeLvm6QCRing

section ScopeLvm6VTwX
-- New for lvm6 (WP-V1b): fast twin of the sponge link (`ksLinkProgE2 hk xl rows`, season 1's `KS` link at `E2`:
-- `hk + 5` ground coordinates, `hk` shift rounds, four scalars, the check). The shift sum over the rows reads the two
-- equality kernels through their low six and high bits (two small tables per point, three products a row).



/-!
# Fast twins: the sponge link

* `eqSp ρ lo hi i` (`= eqAtF ρ i`, `eqSp_eq`), `contShiftFast` (`contShiftFast_eq`), `map_prodF`, `map_contShiftF`.
* **`fKsLink`**, **`tw_ksLink`**; K2's tree phase: **`fTreeProgS6`**, **`tw_treeProgS6`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

section Gen

variable {F : Type} [Field F] [Algebra K F]

/-- `eq(ρ, i)` from the tables of the low six and the high coordinates (`eqAtF` off the tables). -/
def eqSp (ρ : List F) (lo hi : Array F) (i : ℕ) : F :=
  if 6 ≤ ρ.length ∧ i < 2 ^ ρ.length then lo.getD (i % 64) 0 * hi.getD (i / 64) 0 else eqAtF ρ i

theorem eqSp_eq (ρ : List F) (i : ℕ) : eqSp ρ (eqKernelAF (ρ.take 6)) (eqKernelAF (ρ.drop 6)) i = eqAtF ρ i := by
  unfold eqSp
  split
  · rename_i h
    obtain ⟨h6, hi⟩ := h
    have ht : (ρ.take 6).length = 6 := by simp [h6]
    have hd : (ρ.drop 6).length = ρ.length - 6 := by simp
    have hp : 2 ^ ρ.length = 64 * 2 ^ (ρ.length - 6) := by
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add]; congr 1; omega
    rw [eqKernelAF_getD, eqKernelAF_getD, ht, hd, if_pos (by rw [show (2:ℕ) ^ 6 = 64 from rfl]; omega),
      if_pos (by rw [hp] at hi; exact Nat.div_lt_of_lt_mul hi)]
    conv_rhs => rw [← List.take_append_drop 6 ρ]
    rw [eqAtF_append, ht, show (2:ℕ) ^ 6 = 64 from rfl, eqAtF_mod (ρ.take 6) i, ht,
      show (2:ℕ) ^ 6 = 64 from rfl]
  · rfl

/-- The shift sum over `rows` from the split tables. -/
def contShiftFast (rows : List ℕ) (ρ ρ' : List F) : F :=
  let lo := eqKernelAF (ρ.take 6)
  let hi := eqKernelAF (ρ.drop 6)
  let lo' := eqKernelAF (ρ'.take 6)
  let hi' := eqKernelAF (ρ'.drop 6)
  sumF (rows.map fun i => eqSp ρ lo hi i * eqSp ρ' lo' hi' (i - 1))

theorem contShiftFast_eq (rows : List ℕ) (ρ ρ' : List F) : contShiftFast rows ρ ρ' = contShiftF rows ρ ρ' := by
  simp only [contShiftFast, contShiftF, eqSp_eq]

end Gen

section Map

variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')

theorem map_prodF (l : List F) : φ (prodF l) = prodF (l.map φ) := by
  unfold prodF
  rw [map_foldl_mul, map_one]

theorem map_contShiftF (rows : List ℕ) (ρ ρ' : List F) :
    φ (contShiftF rows ρ ρ') = contShiftF rows (ρ.map φ) (ρ'.map φ) := by
  simp only [contShiftF, map_sumF, List.map_map, Function.comp_def, map_mul, map_eqAtF]

end Map

/-- **Fast `ksLinkProgE2 hk xl rows`.** -/
def fKsLink (hk xl : ℕ) (rows : List ℕ) : VF (List FE2 × (List FE2 × FE2) × List FE2) :=
  VF.bind (fE2Samples gC1 (hk + 5)) fun kchal =>
  VF.bind (fSumcheck gC2 0 3 (List.replicate hk none)) fun kshift =>
  VF.bind (fE2Reads 4) fun vals =>
  VF.guard (decide (kshift.2 = contShiftFast rows (kchal.take hk) kshift.1 * vals.getD 0 0 +
      eqEvalF (kchal.take hk) kshift.1 * (vals.getD 1 0 + vals.getD 2 0 + selXF xl kshift.1 * vals.getD 3 0)))
    (VF.pure (kchal, kshift, vals))

/-- The decoding of the link's value. -/
def lkD (r : List FE2 × (List FE2 × FE2) × List FE2) : List E2 × (List E2 × E2) × List E2 :=
  (r.1.map FE2.toE2, scD r.2.1, r.2.2.map FE2.toE2)

theorem tw_ksLink (hk xl : ℕ) (rows : List ℕ) : TwinF lkD (ksLinkProgE2 hk xl rows) (fKsLink hk xl rows) := by
  unfold ksLinkProgE2
  refine tw_bind (tw_e2Samples _ _) fun kchal => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 hk 0) fun kshift => ?_
  refine tw_bind (tw_e2Reads 4) fun vals => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_right ?_) (toE2_eq_iff _ _)
  rw [contShiftFast_eq]
  simp only [scD, ← coe_tE, map_add, map_mul, map_contShiftF, map_eqEvalF, map_getD, selXF, map_prodF,
    List.map_take, List.map_drop]

/-- **Fast `treeProgS6 sh x`** (K2: `treeProgS29` behind `TreeShapeOK`). -/
def fTreeProgS6 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if Lvm6.K.TreeShapeOK sh ∧ sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
    VF.bind (fTreeProg (sh.logN + 1)) fun out => VF.pure (toSF (sh.logN + 1) x.h out)
  else fun _ _ => none

theorem tw_treeProgS6 (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    TwinF TreeSF.dec (Lvm6.K.treeProgS6 sh x) (fTreeProgS6 sh x) := by
  unfold Lvm6.K.treeProgS6 fTreeProgS6
  by_cases h1 : Lvm6.K.TreeShapeOK sh <;> by_cases h2 : sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
    exact tw_bind (tw_treeProg _) fun out => tw_pure (toSF_dec _ _ _)
  all_goals
    first
    | (rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; intro π tr; rw [replayP_fail]; exact Option.Rel.none)
    | (rw [if_neg h1, if_neg (fun h => h1 h.1)]; intro π tr; rw [replayP_fail]; exact Option.Rel.none)

end Lvm6.V

end ScopeLvm6VTwX

section ScopeLvm6KMultiSponge
-- Unpacked multi-segment (D = 3, S = 8, slotBits = 8, packBits = 0) Keccak sponge batch (`spCaller6Multi`)
-- in the doom calculus, plus its schedule `Follows` and `Stmt.noCommit` proofs. Purely Shape-B-local twin
-- of `Lvm6KSponge`.



set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The unpacked sponge input end (`8` plain slot rounds, `2^8` slots, 8 segments) -/

section EndB

variable (h : ℕ)

theorem statesB_3 (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesOfB (inState h col) 3 m x j =
      (col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  show sbit (inState h col m x) j = _
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-- Slice `z` of slot `o` at the instance point `a` (unpacked, `2 ^ h` instances). -/
def sliceMleFB (col : ℕ → K) (a : List E2) (o z : ℕ) : E2 :=
  ∑ x ∈ range (2 ^ h), eqAtF a x * bitF ((col (x + 2 ^ h * o)).toBitVec.getLsbD z)

/-- The unpacked claim at depth 3 on segment `m` and instance `x`. -/
def GinFB (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) : E2 :=
  ∑ j ∈ range 1600, claim.weights.getD j 0 *
    bitF ((col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))

theorem GinFB_eq (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) :
    GinFB h col claim m x = ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitF ((col (x + 2 ^ h * (25 * m + l))).toBitVec.getLsbD z) := by
  rw [GinFB, show 1600 = 25 * 64 from rfl, sum_range_mulK 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

/-- Slot weight for 8 segments (`0 ≤ o < 200`, `z < 64`). -/
def slotWtB (rseg w : List E2) (o z : ℕ) : E2 :=
  if o < 200 ∧ z < 64 then eqAtF rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0

/-- Slot weights extended over the 8 slot bits. -/
def WsFB (claim : KClaim E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * slotWtB (claim.point.drop h) claim.weights o z

/-- Slice `z` at instance point `a`, extended over the 8 slot bits. -/
def QsFB (col : ℕ → K) (a : List E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * sliceMleFB h col a o z

/-- The 8 slot rounds' family (unpacked, no 4 low-bit rounds). -/
def FsFB (col : ℕ → K) (claim : KClaim E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64,
    WsFB h claim z pt * QsFB h col (claim.point.take h) z pt) 8 acc

theorem FsFB_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) :
    PlainFamilyF (fun q acc ↦ FsFB h (qk q) claim acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z ∈ range 64,
      WsFB h claim z pt * QsFB h (qk q) (claim.point.take h) z pt) 8
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

theorem FsFB_nil (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim) :
    FsFB h col claim [] =
      claimSumB (statesOfB (inState h col) 3) h claim.point claim.weights := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [FsFB, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), ∑ z ∈ range 64, WsFB h claim z (bitsF u 8) *
        QsFB h col (claim.point.take h) z (bitsF u 8) =
      ∑ z ∈ range 64, slotWtB (claim.point.drop h) claim.weights u z *
        sliceMleFB h col (claim.point.take h) u z := fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [WsFB, QsFB, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, show 2 ^ 8 = 8 * 25 + 56 from rfl, Finset.sum_range_add,
    sum_range_mulK 8 25]
  have hzero : ∑ x ∈ range 56, ∑ z ∈ range 64,
      slotWtB (claim.point.drop h) claim.weights (8 * 25 + x) z *
        sliceMleFB h col (claim.point.take h) (8 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotWtB, ite_eq_right (by omega), zero_mul]
  rw [hzero, add_zero, claimSumB, show 2 ^ (h + 3) = 8 * 2 ^ h by rw [pow_add]; ring,
    sum_range_mulK 8 (2 ^ h)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hR : ∀ x ∈ range (2 ^ h),
      eqAtF claim.point (2 ^ h * m + x) *
        ∑ j ∈ range 1600, claim.weights.getD j 0 *
          bitF (statesOfB (inState h col) 3 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h col claim m x) := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hd : (2 ^ h * m + x) / 2 ^ h = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
    have hmod : (2 ^ h * m + x) % 2 ^ h = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    conv_lhs => rw [← List.take_append_drop h claim.point]
    rw [eqAtF_append, ha, hd, eqAtF_mod (claim.point.take h), ha, hmod]
    have hGin : ∑ j ∈ range 1600, claim.weights.getD j 0 *
        bitF (statesOfB (inState h col) 3 m x j) = GinFB h col claim m x :=
      Finset.sum_congr rfl fun j hj ↦ by rw [statesB_3 h col m x (Finset.mem_range.1 hj)]
    rw [hGin]
    ring
  symm
  rw [Finset.sum_congr rfl hR]
  simp only [GinFB_eq, sliceMleFB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl' := Finset.mem_range.1 hl
  have hz' := Finset.mem_range.1 hz
  rw [slotWtB, ite_eq_left (show 25 * m + l < 200 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem spWtB_eq (claim : KClaim E2) (slot : List E2) {z : ℕ} (hz : z < 64) :
    spWtB (claim.point.drop h) claim.weights slot z = WsFB h claim z slot := by
  rw [WsFB, show 2 ^ 8 = 8 * 25 + 56 from rfl, Finset.sum_range_add, sum_range_mulK 8 25]
  have hzero : ∑ x ∈ range 56, eqAtF slot (8 * 25 + x) *
      slotWtB (claim.point.drop h) claim.weights (8 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [slotWtB, ite_eq_right (by omega), mul_zero]
  rw [hzero, add_zero, spWtB]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [slotWtB, ite_eq_left (show 25 * m + l < 200 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem slices_eqFB (col : ℕ → K) {a slot : List E2} (ha : a.length = h) (hslot : slot.length = 8)
    (z : ℕ) :
    ∑ n ∈ range (2 ^ (h + 8)), eqAtF (a ++ slot) n * bitF ((col n).toBitVec.getLsbD z) =
      QsFB h col a z slot := by
  rw [← hslot, col_splitF ha, QsFB, hslot]
  rfl

theorem final_spFB (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    {lv slices : List E2} (hlv : lv.length = 8) (value : E2)
    (hs : SlicesTrue6 (h + 8) col (claim.point.take h ++ lv) slices)
    (hc : ∑ z ∈ range 64, spWtB (claim.point.drop h) claim.weights lv z * slices.getD z 0 =
        value) :
    value = FsFB h col claim lv := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [FsFB, cubeSumF_full _ hlv, ← hc]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [spWtB_eq h claim _ hz', hs.2.2 z hz', slices_eqFB h col ha hlv z]

end EndB

/-! ## The caller zero test (`7 * 25 + nt ≤ 200 < 2^8`) -/

section CallerB

variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)

/-- Middle-state mismatch for segment `m < 7`, lane `l < 25`, instance `x`. -/
def midDeltaB (m l x : ℕ) : E2 :=
  kF (laneWord (roundsFrom (3 * m) 3 (inState h col m x)) l) +
    kF (col (x + 2 ^ h * (25 * (m + 1) + l)))

/-- Zero-test table for `r` in `2 ^ (h + 8)`: `t < 175` middle states (`m = t / 25, l = t % 25`),
`175 ≤ t < 175 + nt` output lanes tied to `Y`. -/
def callDeltaB (w : ℕ) : E2 :=
  let t := w / 2 ^ h
  let x := w % 2 ^ h
  if t < 175 then midDeltaB h col (t / 25) (t % 25) x
  else if t < 175 + nt then
    kF (Y (t - 175) x) + kF (laneWord (roundsFrom 21 3 (inState h col 7 x)) (t - 175))
  else 0

theorem valid_of_callDeltaB_zero (hnt : nt ≤ 25)
    (hz : ZeroOnF (callDeltaB h nt col Y) [] (h + 8)) :
    RegionValidB h col ∧ Lvm.KG.OutRel h nt col Y := by
  rw [zeroOnF_nil] at hz
  have hp := Nat.two_pow_pos h
  have at_ : ∀ x < 2 ^ h, ∀ t < 256, callDeltaB h nt col Y (x + 2 ^ h * t) = 0 :=
    fun x hx t ht ↦ hz _ (by rw [pow_add]; nlinarith)
  have hmid : ∀ m < 7, ∀ x < 2 ^ h, ∀ l < 25,
      laneWord (roundsFrom (3 * m) 3 (inState h col m x)) l = col (x + 2 ^ h * (25 * (m + 1) + l)) := by
    intro m hm x hx l hl
    have := at_ x hx (25 * m + l) (by omega)
    simp only [callDeltaB, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
      show 25 * m + l < 175 by omega, ite_true, show (25 * m + l) / 25 = m by omega,
      show (25 * m + l) % 25 = l by omega, midDeltaB] at this
    exact (algebraMap K E2).injective (addF_eq_zero_iff.1 this)
  have hv : RegionValidB h col := by
    intro m hm x hx
    refine Vector.ext fun l hl ↦ ?_
    rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl, ← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,
      lane_inState h col (m + 1) x hl, ← hmid m hm x hx l hl, laneWord, Lvm.KG.lane_ofLane']
  refine ⟨hv, fun l hl x hx ↦ ?_⟩
  have := at_ x hx (175 + l) (by omega)
  simp only [callDeltaB, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
    show ¬ 175 + l < 175 by omega, ite_false, show 175 + l < 175 + nt by omega, ite_true,
    Nat.add_sub_cancel_left] at this
  rw [(algebraMap K E2).injective (addF_eq_zero_iff.1 this), RegionValidB_out hv hx]

theorem callDeltaB_zeroOn {r v : List E2} (hr : r.length = h) (hnt : nt ≤ 25)
    (hout : outClaimsTrueMidB h (inState h col) r v) (hmid : midAgreeB h (inState h col) r)
    (htied : ∀ l < nt, stepMleK h r (Y l) = v.getD l 0) :
    ZeroOnF (callDeltaB h nt col Y) r (h + 8) := by
  intro t ht
  rw [hr, show h + 8 - h = 8 by omega] at ht
  unfold foldTF
  rw [hr]
  have e : ∀ w ∈ range (2 ^ h), callDeltaB h nt col Y (w + 2 ^ h * t) =
      if t < 175 then midDeltaB h col (t / 25) (t % 25) w
      else if t < 175 + nt then
        kF (Y (t - 175) w) + kF (laneWord (roundsFrom 21 3 (inState h col 7 w)) (t - 175))
      else 0 := by
    intro w hw
    have hw' := Finset.mem_range.1 hw
    rw [callDeltaB, Lvm.KG.idx_div h hw', Lvm.KG.idx_mod h hw']
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [e w hw]]
  split_ifs with h1 h2
  · have hm' : t / 25 < 7 := by omega
    have hl' : t % 25 < 25 := Nat.mod_lt _ (by norm_num)
    have hm : stepMleK h r (fun x ↦ laneWord (roundsFrom (3 * (t / 25)) 3 (inState h col (t / 25) x)) (t % 25)) =
        stepMleK h r (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) := by
      have := hmid (t / 25) hm' (t % 25) hl'
      have ef : (fun x ↦ col (x + 2 ^ h * (25 * (t / 25 + 1) + t % 25))) =
          fun x ↦ laneWord (inState h col (t / 25 + 1) x) (t % 25) :=
        funext fun x ↦ by rw [laneWord_inState h col (t / 25 + 1) x hl']
      rw [ef]
      exact this
    simp only [stepMleK] at hm
    simp only [midDeltaB, mul_add, Finset.sum_add_distrib, hm]
    exact CharTwo.add_self_eq_zero _
  · have h3 := htied (t - 175) (by omega)
    have h4 : stepMleK h r (fun x ↦ laneWord (roundsFrom 21 3 (inState h col 7 x)) (t - 175)) =
        v.getD (t - 175) 0 := hout (t - 175) (by omega)
    simp only [stepMleK] at h3 h4
    simp only [mul_add, Finset.sum_add_distrib, h3, h4]
    exact CharTwo.add_self_eq_zero _
  · simp

end CallerB

/-! ## Doom-calculus specs (`endSpecMulti`, `coreSpecMulti`, `spongeSpecMulti`) -/

/-- Claims left by `spCaller6Multi h` on `2 ^ (h + 8)` words of `sp` and `nt` tied lanes of `Y`. -/
def SpongeClaimsB (h nt : ℕ) (sp : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOut) : Prop :=
  ColTrue (h + 8) sp (out.1 ++ out.2.2.1.ϱm, out.2.2.1.cout) ∧
    SlicesTrue6 (h + 8) sp out.2.2.2.pt out.2.2.2.s ∧
    ∀ l < nt, stepMleK h out.1 (Y l) = out.2.1.getD l 0

/-- Lengths of `spCaller6Multi h`'s output. -/
def SpongeShapeB (h : ℕ) (out : SpOut) : Prop :=
  out.1.length = h ∧ out.2.1.length = 25 ∧ out.2.2.1.sl.length = 8 ∧
    ClaimShapeB h out.2.2.1.claim ∧ out.2.2.1.ϱm.length = 8 ∧ out.2.2.2.ϱ.length = 8 ∧
    out.2.2.2.pt.length = h + 8 ∧ out.2.2.2.s.length = 64

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
noncomputable def endSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (qk : β → ℕ → K) (h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spongeEnd6Multi h claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (inState h (qk q)) 3) h claim ∧ R q))
      (fun en hh ↦ en.ϱ.length = 8 ∧ en.pt.length = h + 8 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (h + 8) (qk q) en.pt en.s ∧ R q) hh) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R (FsFB_plain h qk claim) (count := 3) (by norm_num)
      (by norm_num) (g := gC2) (by norm_num) errG_c2 8 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨by rw [ClaimTrueB, ← FsFB_nil h (qk q) claim hshape]; exact hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 8 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun hh ↦ s.length = 63 + 1 ∧
        Doomed C (fun q ↦ lv.2 = FsFB h (qk q) claim ([] ++ lv.1) ∧ R q) hh)
      (Post := fun _ hh ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦
        SlicesTrue6 (h + 8) (qk q) (claim.point.take h ++ lv.1) s ∧ R q) hh)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]
        exact final_spFB h (qk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, claim.point.take h ++ lv.1, s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.1], hd.1, hd.2⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

abbrev CorePostB (h : ℕ) (sp : β → ℕ → K) (R : β → Prop) (r : List E2) (res : HeadOut × EndOut)
    (hist : List Ev) : Prop :=
  res.1.sl.length = 8 ∧ ClaimShapeB h res.1.claim ∧ res.1.ϱm.length = 8 ∧ res.2.ϱ.length = 8 ∧
    res.2.pt.length = h + 8 ∧ res.2.s.length = 64 ∧
    Doomed C (fun q ↦ ColTrue (h + 8) (sp q) (r ++ res.1.ϱm, res.1.cout) ∧
      SlicesTrue6 (h + 8) (sp q) res.2.pt res.2.s ∧ R q) hist

open Classical in
noncomputable def coreSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (sp : β → ℕ → K) (h : ℕ) {r v : List E2} (hr : r.length = h) (hv : v.length = 25)
    {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeCore6Multi h r v)
      (Doomed C (fun q ↦ outClaimsTrueMidB h (inState h (sp q)) r v ∧
        midAgreeB h (inState h (sp q)) r ∧ R q))
      (CorePostB (C := C) h sp R r) εS 0 T :=
  (headSpecMulti (T := 0) hst hcard R (fun q ↦ inState h (sp q)) sp h
      (fun q m _ x l hl ↦ by
        show laneWord (inState h (sp q) (m + 1) x) l = _
        exact laneWord_inState h (sp q) (m + 1) x hl)
      hr hv zero_le).bind' fun hd ↦
  if hh : hd.sl.length = 8 ∧ ClaimShapeB h hd.claim ∧ hd.ϱm.length = 8 then
    ((endSpecMulti (T := T) hst hcard
        (fun q ↦ stepMleK (h + 8) (r ++ hd.ϱm) (sp q) = hd.cout ∧ R q) sp h hd.claim hh.2.1
        hT).mono
      (fun _ hp ↦ hp.2.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (hd, en)).mono
      (fun _ hp ↦ ⟨hh.1, hh.2.1, hh.2.2, hp.1, hp.2.1, hp.2.2.1,
        Doomed.mono hp.2.2.2 fun q ⟨hcol, hs, hR⟩ ↦ ⟨hs, hcol.2, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl

abbrev SpPostB (h nt : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (out : SpOut)
    (hist : List Ev) : Prop :=
  SpongeShapeB h out ∧ Doomed C (fun q ↦ SpongeClaimsB h nt (sp q) (Y q) out ∧ R q) hist

open Classical in
noncomputable def spongeSpecMultiW (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (m nt : ℕ)
    (hnt : nt ≤ 25) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spCaller6Multi (m + 1))
      (Doomed C (fun q ↦ RegionValidB (m + 1) (sp q) ∧ Lvm.KG.OutRel (m + 1) nt (sp q) (Y q) ∧ R q))
      (SpPostB (C := C) (m + 1) nt sp Y R) εS 0 T :=
  Spec.congr (spCaller6Multi_eq m).symm <|
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaB (m + 1) nt (sp q) (Y q)) R (n := m + 1 + 8) (m := m) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨(valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).1,
        (valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = m + 1 then
    ((e2ReadsSpec (T := 0) hst
        (fun q ↦ ZeroOnF (callDeltaB (m + 1) nt (sp q) (Y q)) r (m + 1 + 8) ∧ R q) zero_le 24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv : v.length = 25 then
      ((coreSpecMulti (T := T) hst hcard
          (fun q ↦ (∀ l < nt, stepMleK (m + 1) r (Y q l) = v.getD l 0) ∧ R q) sp (m + 1) hr hv hT).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hmid, htied, hR⟩ ↦
          ⟨callDeltaB_zeroOn (m + 1) nt (sp q) (Y q) hr hnt hout hmid htied, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
      (Spec.ret (r, v, res)).mono
        (fun _ hp ↦ ⟨⟨hr, hv, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩,
          Doomed.mono hp.2.2.2.2.2.2 fun q ⟨⟨hcol, hs, htied⟩, hR⟩ ↦ ⟨hcol, hs, htied, hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- Unpacked multi-segment sponge caller spec (`h ≥ 5, nt ≤ 25`). -/
theorem spongeSpecMulti (h nt : ℕ) (hh : 5 ≤ h) (hnt : nt ≤ 25)
    {β : Type} [Finite β] (C : List Ev → Set β) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (T : ℝ≥0∞) (hT : T ≤ εS) :
    Nonempty (Spec (spCaller6Multi h)
      (Doomed C (fun q ↦ RegionValidB h (sp q) ∧ Lvm.KG.OutRel h nt (sp q) (Y q) ∧ R q))
      (SpPostB (C := C) h nt sp Y R) εS 0 T) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  exact ⟨spongeSpecMultiW hst hcard m nt hnt sp Y R hT⟩

/-! ## Schedule `Follows` and `Stmt.noCommit` -/

section FollowB

variable (L : List V.Lev)

theorem fq_layer6Multi (h step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layer6Multi h step cl)
      (opsOf L (layerItemsB h)) := by
  rw [layerItemsB_eq]
  simp only [opsOf_append]
  unfold layer6Multi layerTailB
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

theorem fq_layers6Multi (h : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = h + 3 →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layers6Multi h steps cl)
      (opsOf L (rep steps.length (layerItemsB h)))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, show rep (steps.length + 1) (layerItemsB h) =
      layerItemsB h ++ rep steps.length (layerItemsB h) from rfl, opsOf_append]
    exact FollowsQ.bind (fq_layer6Multi L h s cl hpt) fun c hc ↦ fq_layers6Multi h steps c hc

theorem fq_kHead6Multi (h : ℕ) (inst output : List E2) (hi : inst.length = h) :
    FollowsQ (fun hd : HeadOut ↦ hd.claim.point.length = h + 3) (kHead6Multi h inst output)
      (opsOf L (headCoreItemsB h)) := by
  unfold kHead6Multi headCoreItemsB
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_gPoint L _ 4 7) fun sl hsl ↦ FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm)
    fun cst _ ↦ ?_
  have hpt : (firstClaimB inst (sl.take 3) (sl.drop 3) output cst).point.length = h + 3 := by
    simp only [firstClaimB, List.length_append, List.length_take, hi, hsl]
    omega
  refine FollowsQ.bind ((fq_layers6Multi L h (List.range 3) _ hpt).congr (by rw [List.length_range]))
    fun c hc ↦ ?_
  exact FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 8 _) fun _ _ ↦
    (fq_e2Read.congr (ops_E L 1).symm).bind_nil fun _ _ ↦ fq_req_ret _ hc

theorem fq_spongeEnd6Multi (h : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (spongeEnd6Multi h claim) (opsOf L (rep 8 (rnd 2 2)) ++ opsOf L [.E 64]) := by
  unfold spongeEnd6Multi
  exact FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 8 _) fun _ _ ↦
    (fq_e2Reads L 64).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-- Multi-segment sponge caller + core follows `spItemsB h`. -/
theorem spCaller6Multi_follows (h : ℕ) (_hh : 4 ≤ h) :
    Follows (spCaller6Multi h) (opsOf L (spItemsB h)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [spItemsB_eq]
  simp only [opsOf_append]
  unfold spCaller6Multi spongeCore6Multi
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ FollowsQ.bind (fq_e2Reads L 25) fun _ _ ↦ ?_
  exact (FollowsQ.bind (Q := fun _ ↦ True) (fq_kHead6Multi L h r _ hr) fun _ _ ↦
    (fq_spongeEnd6Multi L _ _).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial).bind_ret fun _ _ ↦ trivial

theorem allS_layerB (κ : ℕ) : AllS (layerItemsB κ) := by
  rw [layerItemsB_eq]
  exact allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS, simpleB]))

theorem allS_headB (κ : ℕ) : AllS (headCoreItemsB κ) :=
  allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
    (allS_append (allS_rep (allS_layerB κ) _) (allS_append (allS_rep (allS_rnd 2 2) _)
      (by simp [AllS, simpleB]))))

/-- Multi-segment sponge caller + core commits nothing. -/
theorem spCaller6Multi_noCommit (h : ℕ) (hh : 4 ≤ h) : Stmt.noCommit (spCaller6Multi h) := by
  refine nc_of_follows (spCaller6Multi_follows [] h hh) (ops_nocap [] _ ?_)
  rw [spItemsB_eq]
  exact allS_append (allS_rep (by simp [AllS, simpleB]) _)
    (allS_append (by simp [AllS, simpleB])
      (allS_append (allS_headB h) (allS_append (allS_rep (allS_rnd 2 2) _)
        (by simp [AllS, simpleB]))))

end FollowB

end Lvm6.KB

end ScopeLvm6KMultiSponge
