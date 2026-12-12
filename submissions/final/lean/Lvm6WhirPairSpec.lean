-- The paired tail's list separation and backward implication, used for both
-- rejection and extraction. The commitment prefix is framed by D.
import Lvm6WhirPair
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

section Tail
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ} (L : TailIface F n n' m')

/-- `TailBackPair` at the positions `ps` and `λ` (`TailBackPair L … v lam = TailBackPPair L … (L.pos v) lam`). -/
def TailBackPPair (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (y : F × F) (A A' : ℕ) (hi : List F)
    (z : Fin (L.ko + 1 + L.ko + 1) → F) (ps : Fin L.t → Fin n) (lam : F) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', gluedPair L W z lam ps U = gluedCPair σ y lam (qVals L f hi ps) →
    coefQPair L W σ y z ps (qVals L f hi ps) U = 0 ∧ A ≤ (agree L.dom (L.cand hi U) f).card

/-- **A transition's facts** on the tail's output: OOD separation of the next list, `TailBackPPair`, and the
verifier's values are the folded word minus the high part at the positions. -/
def TailFactsPair (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (o : TailOutPair F L.ko L.t n) : Prop :=
  separates (fun v ↦ OodOK L v g A') o.z ∧ TailBackPPair L f g W σ o.y A A' o.hi o.z o.ps o.lam ∧ o.c = qVals L f o.hi o.ps

variable (I : ChalIface F) {εmax : ℝ≥0∞}

/-- **A level's interface, unconditionally**: from `i + 1` commitments, the tail returns with `i + 2` and
`TailFactsPair` for the folded word `cur` and the next word `nxt`; the OOD group's escape `eOodPair`, the query
group's `eQryPair` (`card_oodBad_le`, `card_tbad_lePair`: no doom). -/
noncomputable def tailWithPair (ht wd i gO gQ : ℕ) (hgO : gO ≤ I.gmax) (hgQ : gQ ≤ I.gmax)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (D : List (ℕ × ℕ × Word) → Prop)
    (hD : ∀ cs c, cs.length = i + 1 → D cs → D (cs ++ [c]))
    (hread : ∀ h, (commits h).length = i + 2 → D (commits h) → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOodPair L gO (jl n' A' L.d') < 1) (heOT : eOodPair L gO (jl n' A' L.d') ≤ εmax)
    (heQ : eQryPair L gQ (jl n' A' L.d') A < 1) (heQT : eQryPair L gQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailPPair L I ht wd i gO gQ vals) (fun h ↦ (commits h).length = i + 1 ∧ D (commits h))
      (fun o h ↦ ((commits h).length = i + 2 ∧ D (commits h)) ∧
        TailFactsPair L (cur (commits h)) (nxt (commits h)) W σ A A' o) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = i + 2 ∧ D cs
  unfold tailPPair
  refine ((readFsSpec I (Inv := fun cs ↦ cs.length = i + 1 ∧ D cs) (T := 0) h0 h0 L.nh).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi ↦ ?_
  refine (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd
    (fun h₀ word hP _ ↦ ?_) h0).bind' fun _ ↦ ?_
  · rw [commits_append_commit]
    exact ⟨by simp [hP.1], hD _ _ hP.1 hP.2⟩
  refine (I.sepSpec D1 εmax 0).bind' fun _ ↦ ?_
  refine ((I.grpSpec gO (L.ko + 1 + L.ko) hgO D1 (fun u cs ↦ D1 cs ∧ separates (fun v ↦ OodOK L v (nxt cs) A') u)
    (eOodPair L gO (jl n' A' L.d')) heO fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heOT le_rfl
    le_rfl).bind' fun zv ↦ ?_
  · exact pairGrp_le (fun z ↦ OodOK L z (nxt cs) A') (card_oodBad_le L (nxt cs) A' hgap) hI
  refine ((readFSpec I (Inv := fun cs ↦ D1 cs ∧ separates (fun v ↦ OodOK L v (nxt cs) A') (gv zv)) h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y₁ ↦ ?_
  refine ((readFSpec I (Inv := fun cs ↦ D1 cs ∧ separates (fun v ↦ OodOK L v (nxt cs) A') (gv zv)) h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y₂ ↦ ?_
  let y := (y₁, y₂)
  refine ((I.grpSpec gQ (L.kq + 1) hgQ (fun cs ↦ D1 cs ∧ separates (fun v ↦ OodOK L v (nxt cs) A') (gv zv))
    (fun u cs ↦ (D1 cs ∧ separates (fun v ↦ OodOK L v (nxt cs) A') (gv zv)) ∧ TailBackPair L (cur cs) (nxt cs) W σ y A A' hi (gv zv)
      (Fin.init u) (u (Fin.last (L.kq + 1)))) (eQryPair L gQ (jl n' A' L.d') A) heQ fun cs hI ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) heQT le_rfl le_rfl).bind' fun qv ↦ ?_
  · unfold grpE
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ gQ * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
            (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + Fintype.card F *
              ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)) /
            (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
            (t := univ.filter fun u : Fin (L.kq + 2) → F ↦ ¬ TailBackPair L (cur cs) (nxt cs)
              W σ y A A' hi (gv zv) (Fin.init u) (u (Fin.last (L.kq + 1))))
            fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hI, h⟩
          · exact card_tbad_lePair L (cur cs) (nxt cs) W σ y A A' hi (gv zv) hI.2 hgap
      _ = eQryPair L gQ (jl n' A' L.d') A := by
          rw [mul_div_assoc, ennr_div_pow' _ hq, eQryPair]
  let o : List (List K) → TailOutPair F L.ko L.t n := fun rows ↦
    ⟨hi, gv zv, y, qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
    (Pre := fun h ↦ (D1 (commits h) ∧ separates (fun v ↦ OodOK L v (nxt (commits h)) A') (gv zv)) ∧
      TailBackPair L (cur (commits h)) (nxt (commits h)) W σ y A A' hi (gv zv)
        (Fin.init (gv (k := L.kq + 2) qv)) (gv (k := L.kq + 2) qv (Fin.last (L.kq + 1))))
    (Post := fun rows h ↦ ((commits h).length = i + 2 ∧ D (commits h)) ∧
      TailFactsPair L (cur (commits h)) (nxt (commits h)) W σ A A' (o rows)) (T := 0)
    (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
    (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1.1 hP.1.1.2 (qPos L qv) rows hans hi
      have hpost : ((commits (h₀ ++ [] ++ [Ev.query rows])).length = i + 2 ∧ D (commits (h₀ ++ [] ++ [Ev.query rows]))) ∧
          TailFactsPair L (cur (commits (h₀ ++ [] ++ [Ev.query rows])))
            (nxt (commits (h₀ ++ [] ++ [Ev.query rows]))) W σ A A' (o rows) := by
        rw [List.append_nil, commits_append_query]
        exact ⟨hP.1.1, hP.1.2, hP.2, hv⟩
      simp only [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  · exact Spec.ret (Post := fun o h ↦ ((commits h).length = i + 2 ∧ D (commits h)) ∧
      TailFactsPair L (cur (commits h)) (nxt (commits h)) W σ A A' o) (o rows)

noncomputable def tailSpecUPair (ht wd i gO gQ : ℕ) (hgO : gO ≤ I.gmax) (hgQ : gQ ≤ I.gmax)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (hread : ∀ h, (commits h).length = i + 2 → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOodPair L gO (jl n' A' L.d') < 1) (heOT : eOodPair L gO (jl n' A' L.d') ≤ εmax)
    (heQ : eQryPair L gQ (jl n' A' L.d') A < 1) (heQT : eQryPair L gQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailPPair L I ht wd i gO gQ vals) (fun h ↦ (commits h).length = i + 1)
      (fun o h ↦ (commits h).length = i + 2 ∧
        TailFactsPair L (cur (commits h)) (nxt (commits h)) W σ A A' o) εmax 0 0 :=

  (tailWithPair L I ht wd i gO gQ hgO hgQ vals cur nxt W σ A A' (fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial) (fun h hl _ ↦ hread h hl) hgap heO heOT heQ heQT).mono
    (fun _ hp ↦ ⟨hp, trivial⟩) (fun _ _ hp ↦ ⟨hp.1.1, hp.2⟩) le_rfl le_rfl le_rfl

def tailPostPair (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ) (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (o : TailOutPair F L.ko L.t n) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol L.dom' (nxt cs) (gluedPair L W o.z o.lam o.ps) (gluedCPair σ o.y o.lam o.c) A' L.d'
    (nextB L A (cur cs) (B cs) o.hi)
noncomputable def tailSpecJPair (ht wd i gO gQ : ℕ) (hgO : gO ≤ I.gmax) (hgQ : gQ ≤ I.gmax)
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
    (heO : eOodPair L gO (jl n' A' L.d') < 1) (heOT : eOodPair L gO (jl n' A' L.d') ≤ εmax)
    (heQ : eQryPair L gQ (jl n' A' L.d') A < 1) (heQT : eQryPair L gQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailPPair L I ht wd i gO gQ vals) (fun h ↦ tailPre L i Rd cur W σ A B (commits h))
      (fun o h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
        tailPostPair L cur nxt W σ A A' B o (commits h)) εmax 0 0 := by

  let D := fun cs ↦ Rd cs ∧ TViol L.dom (cur cs) W σ A L.d (B cs)
  refine (tailWithPair L I ht wd i gO gQ hgO hgQ vals cur nxt W σ A A' D
    (fun cs c hl hp ↦ ?_) (fun h hl hp ↦ hread h hl hp.1) hgap heO heOT heQ heQT).mono
    (fun _ hp ↦ hp) (fun o h hp ↦ ?_) le_rfl le_rfl le_rfl
  · obtain ⟨hc, hb, hr⟩ := hstab cs c hl hp.1
    exact ⟨hr, by rw [hc, hb]; exact hp.2⟩
  · obtain ⟨⟨hl, hr, hv⟩, -, back, hc⟩ := hp
    refine ⟨⟨hl, hr⟩, fun U hU hag hB he ↦ ?_⟩
    rw [hc] at he
    obtain ⟨hz, ha⟩ := back U ((mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩) he
    have h0 := congrFun hz 0
    simp only [coefQPair, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at h0
    exact hv (L.cand o.hi U) (L.cand_deg U o.hi hU) ha (hB ha) (by rw [TailIface.cand, map_add, hWH, add_zero, h0])
end Tail

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The levels -/

/-- **A level with a next one** (`n` columns, `ℓ` lane variables; the next `n'`, `ℓ'`). -/
structure MidLvPair (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F)
    (n ℓ n' ℓ' : ℕ) where
  L : TailIface F n n' (0 + ℓ')
  /-- The grinds: fold pairs, the next level's OOD pair (`g_ood[i+1]`), the query message. -/
  g : ℕ
  gO : ℕ
  gQ : ℕ
  /-- The next commitment's shape, this level's commitment index, the first round's index. -/
  ht : ℕ
  wd : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  /-- The next level's threshold. -/
  A' : ℕ
  vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F
  /-- The verifier's gluedPair weight. -/
  wGlue : WI.Wt 0 → TailOutPair F L.ko L.t n → WI.Wt (0 + ℓ')
  /-- The level's word, read from the commitments. -/
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  /-- The weights (as the verifier holds them) the level admits. -/
  WOK : WI.Wt (0 + ℓ) → Prop
/-- **The ladder of levels.** -/
inductive LadPair (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) :
    ℕ → ℕ → Type 1 where
  | fin {n ℓ : ℕ} (V : FinLv F WI n ℓ) : LadPair F WI n ℓ
  | mid {n ℓ n' ℓ' : ℕ} (M : MidLvPair F WI n ℓ n' ℓ') (rest : LadPair F WI n' ℓ') : LadPair F WI n ℓ

section Ladder
variable {WI : WtIface F}

namespace LadPair

variable {n ℓ : ℕ}

/-- The first level's domain. -/
def dom : LadPair F WI n ℓ → (Fin n ↪ F)
  | .fin V => V.Fv.dom
  | .mid M _ => M.L.dom

/-- The first level's degree. -/
def d : LadPair F WI n ℓ → ℕ
  | .fin V => V.Fv.d
  | .mid M _ => M.L.d

/-- The first level's commitment index. -/
def i : LadPair F WI n ℓ → ℕ
  | .fin V => V.i
  | .mid M _ => M.i

/-- The first level's word. -/
def word : LadPair F WI n ℓ → List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  | .fin V => V.word
  | .mid M _ => M.word

/-- The weights the first level admits. -/
def WOK : LadPair F WI n ℓ → WI.Wt (0 + ℓ) → Prop
  | .fin V => V.WOK
  | .mid M _ => M.WOK

end LadPair

variable (I : ChalIface F)
variable (εmax : ℝ≥0∞)
structure MidOKPair {n ℓ n' ℓ' : ℕ} (M : MidLvPair F WI n ℓ n' ℓ') (a i' : ℕ) (dom' : Fin n' ↪ F)
    (d' : ℕ) (WOK' : WI.Wt (0 + ℓ') → Prop) : Prop where
  hg : M.g ≤ I.gmax
  hgO : M.gO ≤ I.gmax
  hgQ : M.gQ ≤ I.gmax
  hpar : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → RoundOK (Fintype.card F) n M.L.d (M.par s)
  he : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRound F M.g (M.par s) < 1
  heT : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRound F M.g (M.par s) ≤ εmax
  hchain : ∀ s, M.t₀ ≤ s → s + 1 < M.t₀ + ℓ → (M.par s).A ≤ (M.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (M.par M.t₀).A - 1
  /-- The level's word survives the next commitment. -/
  hstab : ∀ cs c, cs.length = M.i + 1 → M.word (cs ++ [c]) = M.word cs
  /-- `vals` reads the folded word minus the high part at the queried columns. -/
  hread : ∀ rs h, (commits h).length = M.i + 2 → ∀ ps rows,
    answer h M.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
      M.vals rs hi ps rows = fun k ↦ foldsQ M.L.dom ℓ rs (M.word (commits h)) lane0 (ps k) -
        (M.L.hp hi lane0).eval (M.L.dom (ps k))
  hgap : n' * M.L.d' < M.A' * M.A'
  heO : eOodPair M.L M.gO (jl n' M.A' M.L.d') < 1
  heOT : eOodPair M.L M.gO (jl n' M.A' M.L.d') ≤ εmax
  heQ : eQryPair M.L M.gQ (jl n' M.A' M.L.d') (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  heQT : eQryPair M.L M.gQ (jl n' M.A' M.L.d') (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εmax
  /-- The next level: index, domain, degree, word. -/
  hi' : i' = M.i + 1
  hdom' : dom' = M.L.dom'
  hd' : d' = M.L.d'
  /-- An admitted weight, folded, ignores the high part. -/
  hWH : ∀ w, M.WOK w → ∀ rs hi, WI.den (wFolds WI ℓ rs w) (M.L.hp hi) = 0
  /-- **The cross-level fact**: an admitted weight, folded and gluedPair, is admitted by the next
  level (for the deployed code: it factors through the message, which kills the next high part). -/
  hglue : ∀ w, M.WOK w → ∀ rs (o : TailOutPair F M.L.ko M.L.t n), WOK' (M.wGlue (wFolds WI ℓ rs w) o)
  /-- The verifier's glue means `gluedPair` on admitted weights. -/
  den_wGlue : ∀ w, M.WOK w → ∀ rs (o : TailOutPair F M.L.ko M.L.t n),
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) = gluedPair M.L (WI.den (wFolds WI ℓ rs w)) o.z o.lam o.ps
def LadOKPair : {n ℓ : ℕ} → LadPair F WI n ℓ → ℕ → Prop
  | _, _, .fin V, a => FinOK I εmax V a
  | _, _, .mid M rest, a => MidOKPair I εmax M a rest.i rest.dom rest.d rest.WOK ∧ LadOKPair rest M.A'
def ballPair {Stk : Type} {n ℓ : ℕ} (lad : LadPair F WI n ℓ) (dec : Tup F (0 + ℓ) → Stk) (a : ℕ)
    (h : List Ev) : Set Stk :=
  dec '' {U | DegLE lad.d U ∧ a ≤ (agree lad.dom U (lad.word (commits h))).card}

end Ladder

section Semantics
variable (WI : WtIface F) (I : ChalIface F)
def OpenSemPair : {n ℓ : ℕ} → LadPair F WI n ℓ → WI.Wt (0 + ℓ) → F → ℕ → List (ℕ × ℕ × Word) → List Ev → Prop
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
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧ (tailPPair M.L I M.ht M.wd M.i M.gO M.gQ (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFactsPair M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemPair rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCPair (foldsC ℓ rs σ) o.y o.lam o.c) M.A' cs l₄

end Semantics

end Lvm6.Whir
