import Focus
-- New for L14 (the slack package on shape B): the WHIR ladder with threshold groups and two OOD points per level
-- transition (`Lvm6WhirLadder`'s `MidLv`/`FinLv`/`Lad`/`MidOK`/`FinOK`/`LadOK`/`ball`, `Lvm6WhirGW`'s
-- `OpenSem`; the final level binds `I.sep` after the final scalars), with thresholds `Tf`, `TO`, `TQ`, `Tq` in place
-- of the grinds, `tailP2`/`TailOut2`/`glued2`/`gluedC2` in place of `tailP`/`TailOut`/`glued`/`gluedC`, and the escapes
-- `eRoundT`, `eOod2T`, `eQry2T`, `eFinT`.
import Lvm6WhirST
import Lvm6WhirGW

/-!
# The slack ladder (B_FRAC, B_OOD2)

* `finT_escape_le`: the final position group's escape at a threshold is `eFinT` (`card_posBad_le`).
* `MidLvS`, `FinLvS`, **`LadS`**: a level with a next one (thresholds `Tf, TO, TQ`, the glue `wGlue` on `TailOut2`),
  the final level (thresholds `Tf, Tq`), the ladder.
* `MidOKS`, `FinOKS`, `LadOKS`: the hypotheses (`MidOK`, `FinOK`, `LadOK` with `T ≤ 2^64` for `g ≤ gmax`, the
  threshold escapes, and `den_wGlue` meaning `glued2`).
* `ballS`; `OpenSemS` (the opening's facts for the extractor: rounds `GoodRs`, mid `TailFacts2`, final agreement and
  claim).
* `finPS`, **`ladPS`**; **`finSpecS`**, **`ladSpecS`**, **`openSpecLS`** (doom), **`ladSpecUS`** (unconditional:
  `OpenSemS` on acceptance).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The final position group's escape at threshold `T`** is at most `eFinT` (`card_posBad_le`). -/
theorem finT_escape_le {n : ℕ} (Fv : FinIface F n) (T A : ℕ) (P : Tup F 0) (f : Wd F n 0) :
    grpTE F T Fv.kq (fun u ↦ ¬ PosOK Fv A P f u) ≤ eFinT Fv T A := by
  classical
  rw [grpTE_eq, eFinT]
  refine mul_le_mul' le_rfl ?_
  have hq : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ 0 := pow_ne_zero _ (card_pos_ne F)
  have hqt : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc _ ≤ (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t /
        (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) := by
        gcongr
        exact card_posBad_le Fv A P f
    _ = _ := by rw [mul_comm]; exact ENNReal.mul_div_cancel_right hq hqt

/-! ## The levels -/

section Lv

variable {WI : WtIface F}

/-- **A level with a next one** (`n` columns, `ℓ` lane variables; the next `n'`, `ℓ'`). -/
structure MidLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F)
    (n ℓ n' ℓ' : ℕ) where
  L : TailIface F n n' (0 + ℓ')
  /-- The thresholds: fold pairs, the next level's pair OOD group, the position group, and post-opening `λ`. -/
  Tf : ℕ
  TO : ℕ
  TQ : ℕ
  TLam : ℕ
  /-- The raw-leaf Fiat-Shamir binding count (`16 * L.t`) and encoder. -/
  nBind : ℕ
  rowBind : List (List K) → List F
  /-- The next commitment's shape, this level's commitment index, the first round's index. -/
  ht : ℕ
  wd : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  /-- The next level's threshold. -/
  A' : ℕ
  vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F
  /-- The verifier's glued weight. -/
  wGlue : WI.Wt 0 → TailOut2 F L.ko L.t n → WI.Wt (0 + ℓ')
  /-- The level's word, read from the commitments. -/
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  /-- The weights (as the verifier holds them) the level admits. -/
  WOK : WI.Wt (0 + ℓ) → Prop

/-- **The final level** (`n` columns, `ℓ` lane variables). -/
structure FinLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) (n ℓ : ℕ) where
  Fv : FinIface F n
  /-- The thresholds: fold pairs, the position group. -/
  Tf : ℕ
  Tq : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F
  chk : WI.Wt 0 → F → List F → VerifierProgram Bool
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop

/-- **The ladder of levels.** -/
inductive LadS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) :
    ℕ → ℕ → Type 1 where
  | fin {n ℓ : ℕ} (V : FinLvS F WI n ℓ) : LadS F WI n ℓ
  | mid {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (rest : LadS F WI n' ℓ') : LadS F WI n ℓ


namespace LadS

variable {n ℓ : ℕ}

/-- The first level's domain. -/
def dom : LadS F WI n ℓ → (Fin n ↪ F)
  | .fin V => V.Fv.dom
  | .mid M _ => M.L.dom

/-- The first level's degree. -/
def d : LadS F WI n ℓ → ℕ
  | .fin V => V.Fv.d
  | .mid M _ => M.L.d

/-- The first level's commitment index. -/
def i : LadS F WI n ℓ → ℕ
  | .fin V => V.i
  | .mid M _ => M.i

/-- The first level's word. -/
def word : LadS F WI n ℓ → List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  | .fin V => V.word
  | .mid M _ => M.word

/-- The weights the first level admits. -/
def WOK : LadS F WI n ℓ → WI.Wt (0 + ℓ) → Prop
  | .fin V => V.WOK
  | .mid M _ => M.WOK

end LadS


/-- **The first level's ball**: the objects decoded (`dec`, e.g. the stack a tuple's low part
reads) from the tuples of degree `≤ d` that agree with the first level's word (`lad.word`, read
from the history's commitments) on at least `a` columns. -/
def ballS {Stk : Type} {n ℓ : ℕ} (lad : LadS F WI n ℓ) (dec : Tup F (0 + ℓ) → Stk) (a : ℕ)
    (h : List Ev) : Set Stk :=
  dec '' {U | DegLE lad.d U ∧ a ≤ (agree lad.dom U (lad.word (commits h))).card}


end Lv

/-! ## The hypotheses -/

section Hyp

variable {WI : WtIface F} (εmax : ℝ≥0∞)

/-- **A level's hypotheses**, from threshold `a`, the next level's index `i'`, domain `dom'`,
degree `d'`, word `word'` and admitted weights `WOK'`. -/
structure MidOKS {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (a i' : ℕ) (dom' : Fin n' ↪ F)
    (d' : ℕ) (WOK' : WI.Wt (0 + ℓ') → Prop) : Prop where
  hTf : M.Tf ≤ 2 ^ 64
  hTO : M.TO ≤ 2 ^ 64
  hTQ : M.TQ ≤ 2 ^ 64
  hTLam : M.TLam ≤ 2 ^ 64
  hpar : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → RoundOK (Fintype.card F) n M.L.d (M.par s)
  he : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) < 1
  heT : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) ≤ εmax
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
  heO : eOod2T M.L M.TO (jl n' M.A' M.L.d') < 1
  heOT : eOod2T M.L M.TO (jl n' M.A' M.L.d') ≤ εmax
  heP : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  hePT : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εmax
  heL : eLamT M.L M.TLam (jl n' M.A' M.L.d') < 1
  heLT : eLamT M.L M.TLam (jl n' M.A' M.L.d') ≤ εmax
  /-- The next level: index, domain, degree, word. -/
  hi' : i' = M.i + 1
  hdom' : dom' = M.L.dom'
  hd' : d' = M.L.d'
  /-- An admitted weight, folded, ignores the high part. -/
  hWH : ∀ w, M.WOK w → ∀ rs hi, WI.den (wFolds WI ℓ rs w) (M.L.hp hi) = 0
  /-- **The cross-level fact**: an admitted weight, folded and glued, is admitted by the next
  level (for the deployed code: it factors through the message, which kills the next high part). -/
  hglue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n), WOK' (M.wGlue (wFolds WI ℓ rs w) o)
  /-- The verifier's glue means `glued` on admitted weights. -/
  den_wGlue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n),
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) = glued2 M.L (WI.den (wFolds WI ℓ rs w)) o.z o.z' o.lam o.ps

/-- **The final level's hypotheses**, from threshold `a`. -/
structure FinOKS {n ℓ : ℕ} (V : FinLvS F WI n ℓ) (a : ℕ) : Prop where
  hTf : V.Tf ≤ 2 ^ 64
  hTq : V.Tq ≤ 2 ^ 64
  hpar : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → RoundOK (Fintype.card F) n V.Fv.d (V.par s)
  he : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) < 1
  heT : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) ≤ εmax
  hchain : ∀ s, V.t₀ ≤ s → s + 1 < V.t₀ + ℓ → (V.par s).A ≤ (V.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (V.par V.t₀).A - 1
  /-- `fv` reads the level's word folded by the rounds. -/
  hread : ∀ h, (commits h).length = V.i + 1 → ∀ rs ps rows,
    answer h V.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
      V.fv rs ps rows = fun k ↦ foldsQ V.Fv.dom ℓ rs (V.word (commits h)) lane0 (ps k)
  /-- The terminal check rejects a final polynomial that violates the folded claim. -/
  hchk : ∀ w σ, V.WOK w → ∀ rs s, Nonempty (Spec (V.chk (wFolds WI ℓ rs w)
    (foldsC ℓ rs σ) s) (fun _ ↦ WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) ≠ foldsC ℓ rs σ)
    (fun b _ ↦ b = false) εmax 0 0)
  heF : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) < 1
  heFT : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) ≤ εmax

/-- **The ladder's hypotheses** from threshold `a` at its first level. -/
def LadOKS : {n ℓ : ℕ} → LadS F WI n ℓ → ℕ → Prop
  | _, _, .fin V, a => FinOKS εmax V a
  | _, _, .mid M rest, a => MidOKS εmax M a rest.i rest.dom rest.d rest.WOK ∧ LadOKS rest M.A'


end Hyp

/-! ## The programs and their specifications -/

section Sem

variable (WI : WtIface F) (I : ChalIfaceT F)

/-- **The opening's facts for the extractor** on its local events `l`, the final commitments `cs`, from the
first level's weight `w`, claim `σ` and start agreement `a`: per level, `l` splits into the runs of the level's
pieces with their values, and the facts hold on them (rounds `GoodRs`; mid: `TailFacts`; final: the final
polynomial's agreement with the folded word and, for an admitted weight, its claim). -/
def OpenSemS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → ℕ → List (ℕ × ℕ × Word) → List Ev → Prop
  | _, ℓ, .fin V, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I V.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ ∧
      ∃ s l₃ l₄, l₂ = l₃ ++ l₄ ∧ (readFs I.toChalIface V.Fv.nf).after l₃ = some (.ret s) ∧
        aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤ (agree V.Fv.dom (V.Fv.fpoly s)
          (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card ∧
        (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
  | _, ℓ, .mid M rest, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I M.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧ (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) M.A' cs l₄


/-- Final level program with a Fiat–Shamir bind `I.sep` right after reading the `Fv.nf` final scalars. -/
def finPS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ : ℕ)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool) (w : WI.Wt (0 + ℓ)) (σ : F) :
    VerifierProgram Bool :=
  roundsPT I Tf ℓ >>= fun rs ↦ readFs I.toChalIface Fv.nf >>= fun s ↦ I.sep >>= fun _ ↦ I.grpT Tq Fv.kq >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
  if ∀ k, fv rs (fPos Fv qv) rows k = (Fv.fpoly s lane0).eval (Fv.dom (fPos Fv qv k)) then
    chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
  else VerifierProgram.fail

/-- Ladder program using `finPS` at the final level. -/
def ladPS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → VerifierProgram Bool
  | _, _, .fin V, w, σ => finPS WI I V.Fv V.Tf V.Tq V.i _ V.fv V.chk w σ
  | _, ℓ, .mid M rest, w, σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) >>= fun o ↦
      ladPS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)

variable {WI I} {εmax : ℝ≥0∞}

/-- `finSpec` with `I.sep` after `readFs`. -/
noncomputable def finSpecS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ t₀ : ℕ) (hTf : Tf ≤ 2 ^ 64) (hTq : Tq ≤ 2 ^ 64)
    (par : ℕ → RoundPar)
    (hpar : ∀ s, t₀ ≤ s → s < t₀ + ℓ → RoundOK (Fintype.card F) n Fv.d (par s))
    (he : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) < 1)
    (heT : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) ≤ εmax)
    (hchain : ∀ s, t₀ ≤ s → s + 1 < t₀ + ℓ → (par s).A ≤ (par (s + 1)).A - 1)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool)
    (word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ))
    (hread : ∀ h, (commits h).length = i + 1 → ∀ rs ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
        fv rs ps rows = fun k ↦ foldsQ Fv.dom ℓ rs (word (commits h)) lane0 (ps k))
    (w : WI.Wt (0 + ℓ)) (σ : F) (a : ℕ) (ha : 0 < ℓ → a ≤ (par t₀).A - 1)
    (hchk : ∀ rs s, Nonempty (Spec (chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WI.den (wFolds WI ℓ rs w) (Fv.fpoly s) ≠ foldsC ℓ rs σ) (fun b _ ↦ b = false)
      εmax 0 0))
    (heF : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) < 1)
    (heFT : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) ≤ εmax) :
    Spec (finPS WI I Fv Tf Tq i ℓ fv chk w σ)
      (fun h ↦ (commits h).length = i + 1 ∧
        TViol Fv.dom (word (commits h)) (WI.den w) σ a Fv.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  set A := aOut (fun s ↦ (par s).A) a t₀ ℓ
  let Inv : List (Rnd F) → List (ℕ × ℕ × Word) → Prop := fun rs cs ↦
    cs.length = i + 1 ∧ TViol Fv.dom (foldsQ Fv.dom ℓ rs (word cs)) (WI.den (wFolds WI ℓ rs w))
      (foldsC ℓ rs σ) A Fv.d (fun _ ↦ True)
  unfold finPS
  refine ((roundsSpecJT I Fv.dom (fun cs ↦ cs.length = i + 1) Tf hTf par ℓ t₀ hpar he heT hchain word
    (WI.den w) σ a ha (fun _ _ ↦ True)).mono (fun _ h ↦ h) (fun rs h hp ↦ (⟨hp.1, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true Fv.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩ :
        Inv rs (commits h))) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
  refine ((readFsSpec I.toChalIface (Inv := Inv rs) (T := 0) h0 h0 Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
    le_rfl (by split_ifs <;> simp) le_rfl).bind' fun s ↦ ?_
  refine (I.sepSpec (Inv rs) εmax 0).bind' fun _ ↦ ?_
  let Qf : List (ℕ × ℕ × Word) → Wd F n 0 := fun cs ↦ foldsQ Fv.dom ℓ rs (word cs)
  refine ((I.grpSpecT Tq Fv.kq hTq (Inv rs) (fun u cs ↦ Inv rs cs ∧ PosOK Fv A (Fv.fpoly s) (Qf cs) u)
    (eFinT Fv Tq A) heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heFT le_rfl
    le_rfl).bind' fun qv ↦ ?_
  · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le Fv Tq A _ _)
  set ps := fPos Fv qv
  let Post : List (List K) → List Ev → Prop := fun rows h ↦
    (Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv)) ∧
      fv rs ps rows = fun k ↦ Qf (commits h) lane0 (ps k)
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (ps k : ℕ)))
    (Pre := fun h ↦ Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv))
    (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 rs ps rows hans
      have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [Post, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine Spec.ite (fun hc ↦ (Classical.choice (hchk rs s)).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl) (fun _ ↦ Spec.fail)
  obtain ⟨⟨⟨-, hT⟩, hpos⟩, hv⟩ := hp
  have hall : ∀ k, ps k ∈ agree Fv.dom (Fv.fpoly s) (Qf (commits h)) := fun k ↦ by
    rw [mem_agree0, ← hc k, hv]
  have hA : A ≤ (agree Fv.dom (Fv.fpoly s) (Qf (commits h))).card := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hpos (by omega)
    exact hk (hall k)
  exact hT (Fv.fpoly s) (Fv.fdeg s) hA trivial

/-- `ladSpec` for `ladPS`. -/
noncomputable def ladSpecS : {n ℓ : ℕ} → (lad : LadS F WI n ℓ) → (a : ℕ) → LadOKS εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → lad.WOK w →
    Spec (ladPS WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧
      TViol lad.dom (lad.word (commits h)) (WI.den w) σ a lad.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, hw =>
    finSpecS V.Fv V.Tf V.Tq V.i ℓ V.t₀ hok.hTf hok.hTq V.par hok.hpar hok.he hok.heT hok.hchain
      V.fv V.chk V.word hok.hread w σ a hok.ha (hok.hchk w σ hw) hok.heF hok.heFT
  | _, ℓ, .mid M rest, a, hok, w, σ, hw => by
    obtain ⟨h, hrest⟩ := hok
    refine ((roundsSpecJT I M.L.dom (fun cs ↦ cs.length = M.i + 1) M.Tf h.hTf M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain M.word (WI.den w) σ a h.ha (fun _ _ ↦ True)).mono (fun _ hp ↦ hp)
      (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
    refine ((tailSpecJ2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind h.hTO h.hTQ h.hTLam M.rowBind (M.vals rs) (fun _ ↦ True)
      (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI.den (wFolds WI ℓ rs w))
      (h.hWH w hw rs) (foldsC ℓ rs σ)
      (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' (fun _ _ ↦ True)
      (fun cs c hl _ ↦ ⟨by rw [h.hstab cs c hl], rfl, trivial⟩)
      (fun h' hl _ ps rows hans hi ↦ h.hread rs h' hl ps rows hans hi) h.hgap h.heO h.heOT h.heP h.hePT h.heL
      h.heLT).mono (fun _ hp ↦ ⟨hp.1, trivial, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _
          (fun _ ↦ trivial) U⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
    refine (ladSpecS rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) ?_).mono (fun hh hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
      le_rfl le_rfl
    · exact h.hglue w hw rs o
    · obtain ⟨⟨hl, -⟩, hT⟩ := hp
      refine ⟨by rw [hl, h.hi'], ?_⟩
      rw [h.den_wGlue w hw rs o, h.hdom', h.hd']
      exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial

/-- `openSpecL` for `ladPS`. -/
theorem openSpecLS {Stk : Type} {n ℓ : ℕ} (lad : LadS F WI n ℓ) (a : ℕ) (hok : LadOKS εmax lad a)
    (dec : Tup F (0 + ℓ) → Stk) (Holds : Stk → Prop) (w : WI.Wt (0 + ℓ)) (σ : F)
    (hw : lad.WOK w)
    (hhold : ∀ cs U, DegLE lad.d U → a ≤ (agree lad.dom U (lad.word cs)).card →
      WI.den w U = σ → Holds (dec U)) :
    Nonempty (Spec (ladPS WI I lad w σ)
      (fun h ↦ (commits h).length = lad.i + 1 ∧ Doomed (ballS lad dec a) Holds h)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(ladSpecS lad a hok w σ hw).mono (fun _ hp ↦ ⟨hp.1, fun U hU hag _ hWU ↦
    hp.2 (dec U) ⟨U, ⟨hU, hag⟩, rfl⟩ (hhold _ U hU hag hWU)⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
    le_rfl⟩

/-- `ladSpecU` for `ladPS`: proves the exact same `OpenSem` because `I.sep` sits inside the opaque suffix `l₄`. -/
noncomputable def ladSpecUS : {n ℓ : ℕ} → (lad : LadS F WI n ℓ) → (a : ℕ) → LadOKS εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → (N : ℕ) →
    Spec (ladPS WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSemS WI I lad w σ a (commits h) (h.drop N)) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, N => by
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecUT I V.Fv.dom (fun cs ↦ cs.length = V.i + 1) false V.Tf hok.hTf V.par ℓ V.t₀ hok.hpar
      hok.he hok.heT hok.hchain Qf (WI.den w) σ a hok.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I V.Tf ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine (((((readFsSpec I.toChalIface (Inv := fun cs ↦ cs.length = V.i + 1) (T := 0) h0 h0 V.Fv.nf).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).runRec N₁).frameAll J1
      hJ1).mono (fun h hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun s ↦
      Spec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h ↦ J1 h ∧ RunAt (readFs I.toChalIface V.Fv.nf) N₁ N₂ s h
    have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, hj.2.append l⟩
    let Ag : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧
      A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h))).card
    have hAg : ∀ h l, Ag h → Ag (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [cur, Qf, take_commits_append hj.1 l]; exact hj.2⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : Spec (I.sep >>= fun _ ↦ I.grpT V.Tq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail) (fun h ↦ (commits h).length = V.i + 1)
        (fun b h ↦ (b = true → V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ) ∧ Ag h)
        εmax 0 0 := by
      classical
      refine (I.sepSpec (fun cs ↦ cs.length = V.i + 1) εmax 0).bind' fun _ ↦ ?_
      refine ((I.grpSpecT V.Tq V.Fv.kq hok.hTq (fun cs ↦ cs.length = V.i + 1)
        (fun u cs ↦ cs.length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
        (eFinT V.Fv V.Tq A) hok.heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heFT le_rfl
        le_rfl).bind' fun qv ↦ ?_
      · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le V.Fv V.Tq A _ _)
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
    refine (((roundsSpecUT I M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.Tf h.hTf M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain Qf (WI.den w) σ a h.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I M.Tf ℓ) N N₁ rs h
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
    refine ((((tailSpecU2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind h.hTO h.hTQ h.hTLam M.rowBind (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A'
      (fun h' hl ps rows hans hi ↦ by
        rw [h.hread rs h' hl ps rows hans hi, hword _ hl]) h.hgap h.heO h.heOT h.heP h.hePT h.heL h.heLT).runRec N₁).frameAll
      J1 hJ1).mono (fun hh hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦
      Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladSpecUS rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ⟨⟨by rw [hp.1.1.1.1, h.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
        rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hb⟩

end Sem

/-! ## Adaptive Multi-Valued Ladder Specifications (`ASpec` for MCHG-Merkle) -/

section MchgAdaptive

open Lvm.E2V Lvm6.Params17BS

/-- **Record the run** for `ASpec`: from start length `N`, the postcondition also gives `RunAt p N |h| a h`. -/
noncomputable def ASpec.runRec {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax : ℝ≥0∞} (S : ASpec p Pre Post εmax) (N : ℕ) :
    ASpec p (fun h ↦ Pre h ∧ h.length = N) (fun a h ↦ Post a h ∧ RunAt p N h.length a h) εmax :=
  (S.mono (fun _ h ↦ h.1) (fun _ _ h ↦ h) le_rfl).traceAnd
    (fun a h ↦ RunAt p N h.length a h) fun h₀ _ l _ a hp _ ha ↦ by
      have e : ((h₀ ++ l).drop N).take ((h₀ ++ l).length - N) = l := by rw [← hp.2]; simp
      refine ⟨by simp [← hp.2], le_rfl, ?_⟩
      rw [e]; exact ha

open Classical in
/-- **Adaptive multi-valued final-level query spec** under MCHG-Merkle:
handles `chalE2T.grpT Tq Fv.kq >>= queryOpenings i >>= if ∀ k, fv ... then chk else fail`
via `grp6T_query_ASpec` at `eFinT Fv Tq (A + Lvm6.Focus.deltaA i)`. -/
noncomputable def finQryASpec_core {h : ℕ} (Fv : FinIface E2 (2 ^ h))
    (i Tq c : ℕ) (hTq : Tq ≤ 2 ^ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : Fv.t ≤ (Fv.kq + 1) * c)
    (hc_eq : mchgDrawC i = c) (hpos_eq : Fv.pos = posE2 h c (Fv.kq + 1) Fv.t hc ht)
    (fv : (Fin Fv.t → Fin (2 ^ h)) → List (List K) → Fin Fv.t → E2)
    (P : Tup E2 0) (cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0) (A : ℕ) (hA : 1 ≤ A)
    (chk : VerifierProgram Bool) (hchk_ret : ∃ b, chk = VerifierProgram.ret b)
    (Pre : List Ev → Prop)
    (hcom : ∀ h₀, Pre h₀ → ∃ wd Wc, (commits h₀)[i]? = some (h, wd, Wc) ∧
      ∀ ps rows (r : Fin Fv.t), rows.length = Fv.t → rows.getD r.val [] = Wc (ps r).val →
        fv ps rows r = cur (commits h₀) lane0 (ps r))
    (Post : Bool → List Ev → Prop)
    (hPost : ∀ h₀ b l, Pre h₀ → chk = VerifierProgram.ret b → commits l = [] →
      A ≤ (agree Fv.dom P (cur (commits h₀))).card → Post b (h₀ ++ l))
    (εmax : ℝ≥0∞) (heF : eFinT Fv Tq (A + Lvm6.Focus.deltaA i) ≤ εmax) :
    ASpec (chalE2T.grpT Tq Fv.kq >>= fun qv ↦
      queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
      if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
      else VerifierProgram.fail) Pre Post εmax := by
  let aEff : ℕ := A + Lvm6.Focus.deltaA i
  let done : ℕ → ℕ := fun m => min Fv.t (m * c)
  let rem : ℕ → ℕ := fun m => Fv.t - done m
  let dm : ℕ → ℕ := fun m => done (m + 1) - done m
  let okPref : List Ev → List E2 → List Snap → Prop := fun h₀ xs σs =>
    ∀ r : Fin (done xs.length),
      drawDig h (xs.getD (r.val / c) 0) (r.val % c) ∈
        agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h (σs.getD (r.val / c) (fun _ => ∅)) i
  let pEff : ℝ≥0∞ := ((aEff - 1 : ℕ) : ℝ≥0∞) / ((2 ^ h : ℕ) : ℝ≥0∞)
  let Φ : List Ev → List E2 → List Snap → ℝ≥0∞ := fun h₀ xs σs =>
    if (agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ xs σs then pEff ^ rem xs.length else 0
  have hfPos_eq : ∀ (xs : List E2) (r : Fin Fv.t),
      fPos Fv xs r = drawDig h (xs.getD (r.val / c) 0) (r.val % c) := by
    intro xs r
    unfold fPos
    rw [hpos_eq]; rfl
  have hdone_full : done (Fv.kq + 1) = Fv.t := Nat.min_eq_left ht
  have hrem_full : rem (Fv.kq + 1) = 0 := by simp [rem, hdone_full]
  have hΦ0 : ∀ h₀, Pre h₀ → thrP Tq * Φ h₀ [] [] ≤ eFinT Fv Tq aEff := by
    intro h₀ _
    have hdone0 : done 0 = 0 := by simp [done]
    have hrem0 : rem 0 = Fv.t := by simp [rem, hdone0]
    rw [eFinT]
    refine mul_le_mul' le_rfl ?_
    simp only [Φ, List.length_nil, hrem0]
    split_ifs
    · exact le_rfl
    · exact bot_le
  have hΦstep : ∀ h₀ xs σs σ, Pre h₀ → xs.length ≤ Fv.kq → σs.length = xs.length → SnapOK h₀ σ →
      (Fintype.card E2 : ℝ≥0∞)⁻¹ * ∑ y : E2, Φ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ h₀ xs σs := by
    intro h₀ xs σs σ hp _ hlen hσ
    obtain ⟨wd, Wc, hcom_i, -⟩ := hcom h₀ hp
    set m := xs.length
    have hlen_y : ∀ y : E2, (xs ++ [y]).length = m + 1 := fun _ => by simp [m]
    have hdm_le : dm m ≤ c := by
      unfold dm done
      have : (m + 1) * c = m * c + c := by ring
      omega
    have hdone_add : done (m + 1) = done m + dm m := by
      unfold dm done
      have : (m + 1) * c = m * c + c := by ring
      omega
    have hrem_add : rem m = dm m + rem (m + 1) := by
      unfold rem
      have h1 : done (m + 1) ≤ Fv.t := Nat.min_le_left _ _
      omega
    have hdone_eq_mc : ∀ r : ℕ, done m ≤ r → r < done (m + 1) → r / c = m ∧ r % c = r - done m := by
      intro r hr1 hr2
      have hmul1 : (m + 1) * c = m * c + c := by ring
      have hlt_mc : m * c < Fv.t := by
        by_contra hge
        have h1 : done m = Fv.t := Nat.min_eq_left (by omega)
        have h2 : done (m + 1) = Fv.t := Nat.min_eq_left (by omega)
        omega
      have hdm_eq : done m = m * c := Nat.min_eq_right (by omega)
      have hdm1_le : done (m + 1) ≤ (m + 1) * c := Nat.min_le_right _ _
      have hr_lo : m * c ≤ r := by omega
      have hr_hi : r < m * c + c := by omega
      have hdiv : r / c = m := by
        have hr_eq : r = c * m + (r - m * c) := by rw [Nat.mul_comm c m]; omega
        rw [hr_eq, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : r % c = r - m * c := by
        have hda := Nat.div_add_mod r c
        rw [hdiv, Nat.mul_comm c m] at hda; omega
      exact ⟨hdiv, by omega⟩
    have hget_old : ∀ (y : E2) (r : ℕ), r < done m →
        (xs ++ [y]).getD (r / c) 0 = xs.getD (r / c) 0 ∧
        (σs ++ [σ]).getD (r / c) (fun _ => ∅) = σs.getD (r / c) (fun _ => ∅) := by
      intro y r hr
      have hr_mc : r < m * c := lt_of_lt_of_le hr (Nat.min_le_right _ _)
      have hrc : r / c < m := (Nat.div_lt_iff_lt_mul hc).mpr hr_mc
      have h1 : r / c < xs.length := hrc
      have h2 : r / c < σs.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2, and_self]
    have hget_new : ∀ (y : E2),
        (xs ++ [y]).getD m 0 = y ∧ (σs ++ [σ]).getD m (fun _ => ∅) = σ := by
      intro y
      have h1 : (xs ++ [y]).getD m 0 = y := by
        rw [List.getD_eq_getElem?_getD, show m = xs.length from rfl, List.getElem?_concat_length]; rfl
      have h2 : (σs ++ [σ]).getD m (fun _ => ∅) = σ := by
        rw [List.getD_eq_getElem?_getD, show m = σs.length from hlen.symm, List.getElem?_concat_length]; rfl
      exact ⟨h1, h2⟩
    have hok_split : ∀ y : E2, okPref h₀ (xs ++ [y]) (σs ++ [σ]) ↔
        okPref h₀ xs σs ∧ ∀ u : Fin (dm m),
          drawDig h y u.val ∈ agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h σ i := by
      intro y
      have hdone_y : done (xs ++ [y]).length = done (m + 1) := by rw [hlen_y y]
      unfold okPref
      constructor
      · intro hall
        refine ⟨fun r => ?_, fun u => ?_⟩
        · have hrlt : r.val < done m := r.isLt
          have hlt' : r.val < done (xs ++ [y]).length := by rw [hdone_y]; omega
          have h := hall ⟨r.val, hlt'⟩
          have ho := hget_old y r.val hrlt
          simpa only [ho.1, ho.2] using h
        · have hult := u.isLt
          have hlt1 : done m + u.val < done (m + 1) := by omega
          have hlt' : done m + u.val < done (xs ++ [y]).length := by rw [hdone_y]; exact hlt1
          have h := hall ⟨done m + u.val, hlt'⟩
          obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) hlt1
          have hmod' : (done m + u.val) % c = u.val := by omega
          have hn := hget_new y
          simpa only [hdiv, hmod', hn.1, hn.2] using h
      · rintro ⟨hold, hnew⟩ r
        have hrlt : r.val < done (m + 1) := by rw [← hdone_y]; exact r.isLt
        by_cases hr : r.val < done m
        · have ho := hget_old y r.val hr
          simpa only [ho.1, ho.2] using hold ⟨r.val, hr⟩
        · obtain ⟨hdiv, hmod⟩ := hdone_eq_mc r.val (by omega) hrlt
          have hu : r.val - done m < dm m := by omega
          have hn := hget_new y
          simpa only [hdiv, hmod, hn.1, hn.2] using hnew ⟨r.val - done m, hu⟩
    by_cases hcond : (agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ xs σs
    · simp only [Φ, hcond, ↓reduceIte, hok_split, true_and]
      set S_eff := agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h σ i
      have hSeff_card : S_eff.card ≤ aEff - 1 := by
        have ha := card_ambigPos_le hσ hcom_i
        have hu := Finset.card_union_le (agree Fv.dom P (cur (commits h₀))) (ambigPos h σ i)
        show (agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h σ i).card ≤ A + Lvm6.Focus.deltaA i - 1
        have hlt := hcond.1
        omega
      have hite_prod : ∀ y : E2, (if ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff then pEff ^ rem (m + 1) else 0) =
          (∏ u : Fin (dm m), (if drawDig h y u.val ∈ S_eff then (1 : ℝ≥0∞) else 0)) * pEff ^ rem (m + 1) := by
        intro y
        by_cases hall : ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff
        · rw [ite_eq_left hall, Finset.prod_eq_one (fun u _ => ite_eq_left (hall u)), one_mul]
        · rw [ite_eq_right hall]
          push Not at hall; obtain ⟨u0, hu0⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ u0) (ite_eq_right hu0), zero_mul]
      simp_rw [hlen_y, hite_prod, ← Finset.sum_mul, ← mul_assoc]
      rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => if p ∈ S_eff then (1 : ℝ≥0∞) else 0)]
      have hsum_ind : ∑ p : Fin (2 ^ h), (if p ∈ S_eff then (1 : ℝ≥0∞) else 0) = (S_eff.card : ℝ≥0∞) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp
      rw [hsum_ind, hrem_add, pow_add]
      refine mul_le_mul' (pow_le_pow_left' ?_ _) le_rfl
      exact ENNReal.div_le_div_right (by exact_mod_cast hSeff_card) _
    · have hzero : ∀ y : E2, ¬ ((agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ (xs ++ [y]) (σs ++ [σ])) := by
        intro y hy
        exact hcond ⟨hy.1, ((hok_split y).mp hy.2).1⟩
      simp only [Φ, hcond, hzero, ↓reduceIte, Finset.sum_const_zero, mul_zero, le_rfl]
  let Good : List Ev → List E2 → List (List K) → Prop := fun h₀ qv rows =>
    (∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k))) →
      A ≤ (agree Fv.dom P (cur (commits h₀))).card
  have hΦleaf : ∀ h₀ xs σs rows, Pre h₀ → xs.length = Fv.kq + 1 → σs.length = Fv.kq + 1 →
      AnsOK h₀ σs i (List.ofFn fun k => (fPos Fv xs k : ℕ)) rows → ¬ Good h₀ xs rows → 1 ≤ Φ h₀ xs σs := by
    intro h₀ xs σs rows hp hxl hsl hans hng
    obtain ⟨wd, Wc, hcom_i, hfv_c⟩ := hcom h₀ hp
    simp only [Good, not_imp, not_le] at hng
    obtain ⟨hall, hltA⟩ := hng
    obtain ⟨ht', wd', Wc', hc', hrlen, hr_mem⟩ := hans
    rw [hcom_i, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
    obtain ⟨rfl, rfl, rfl⟩ := hc'
    have hrlen' : rows.length = Fv.t := by simpa using hrlen
    have hok : okPref h₀ xs σs := by
      intro r
      have hdeq : done xs.length = Fv.t := by rw [hxl, hdone_full]
      have hr_lt : r.val < Fv.t := by have hr := r.isLt; omega
      let r' : Fin Fv.t := ⟨r.val, hr_lt⟩
      have hdig : drawDig h (xs.getD (r.val / c) 0) (r.val % c) = fPos Fv xs r' := (hfPos_eq xs r').symm
      rw [hdig]
      by_cases hamb : (fPos Fv xs r').val ∈ (σs.getD (r'.val / c) (fun _ => ∅)) i
      · refine Finset.mem_union_right _ ?_
        simp only [ambigPos, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hamb
      · refine Finset.mem_union_left _ ?_
        have hr' := hr_mem r'.val (by simp)
        have hrc : r'.val / c < σs.length := by
          rw [hsl]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r'.isLt ht)
        rw [hc_eq, List.getElem?_eq_getElem hrc] at hr'
        have hget : (σs.getD (r'.val / c) (fun _ => ∅)) = σs[r'.val / c]'hrc := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrc]; rfl
        have hps_r : (List.ofFn fun k : Fin Fv.t => (fPos Fv xs k : ℕ))[r'.val]'(by simp) % 2 ^ h =
            (fPos Fv xs r').val := by
          rw [List.getElem_ofFn, Nat.mod_eq_of_lt (fPos Fv xs r').isLt]
        rw [hps_r] at hr'
        have hnot_mem : (fPos Fv xs r').val ∉ (σs[r'.val / c]'hrc) i := by rwa [← hget]
        have hcan : rows.getD r'.val [] = Wc (fPos Fv xs r').val := hr' hnot_mem
        rw [mem_agree0]
        exact (hall r').symm.trans (hfv_c (fPos Fv xs) rows r' hrlen' hcan)
    simp only [Φ, hltA, hok, and_self, ↓reduceIte, hxl, hrem_full, pow_zero, le_rfl]
  exact grp6T_query_ASpec Tq Fv.kq i hTq
    (fun qv => List.ofFn fun k => (fPos Fv qv k : ℕ))
    (fun qv rows => if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
      else VerifierProgram.fail)
    (fun qv rows => by
      split_ifs
      · exact Or.inl hchk_ret
      · exact Or.inr rfl)
    Pre Good Post εmax (eFinT Fv Tq aEff) heF Φ hΦ0 hΦstep hΦleaf
    (fun h₀ xs rows b l hp hgd hret hcm => by
      split_ifs at hret with hall
      exact hPost h₀ b l hp hret hcm (hgd hall))

/-- **MCHG-Merkle adaptive hypotheses for a mid level** (`MidLvS E2 WI (2^h) ℓ n' ℓ'`). -/
structure MidOKSMchg {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ n' ℓ' : ℕ}
    (M : MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (a i' : ℕ) (dom' : Fin n' ↪ E2) (d' : ℕ)
    (WOK' : WI.Wt (0 + ℓ') → Prop) : Prop where
  base : MidOKS εmax M a i' dom' d' WOK'
  hc : 0 < mchgDrawC M.i
  hch : mchgDrawC M.i * h ≤ 128
  ht : M.L.t ≤ (M.L.kq + 1) * mchgDrawC M.i
  hpos_eq : M.L.pos = posE2 h (mchgDrawC M.i) (M.L.kq + 1) M.L.t hc ht
  hA : 1 ≤ aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ
  hePT_mchg : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ + Lvm6.Focus.deltaA M.i) ≤ εmax
  hcom : ∀ rs cs wd0 Wc, cs.length = M.i + 2 → cs[M.i]? = some (h, wd0, Wc) →
    ∀ hi ps rows (r : Fin M.L.t), rows.length = M.L.t → rows.getD r.val [] = Wc (ps r).val →
      M.vals rs hi ps rows r = qVals M.L (foldsQ M.L.dom ℓ rs (M.word cs)) hi ps r

/-- **MCHG-Merkle adaptive hypotheses for the final level** (`FinLvS E2 WI (2^h) ℓ`). -/
structure FinOKSMchg {WI : WtIface E2} (εmax : ℝ≥0∞) {h ℓ : ℕ}
    (V : FinLvS E2 WI (2 ^ h) ℓ) (a : ℕ) : Prop where
  base : FinOKS εmax V a
  hc : 0 < mchgDrawC V.i
  hch : mchgDrawC V.i * h ≤ 128
  ht : V.Fv.t ≤ (V.Fv.kq + 1) * mchgDrawC V.i
  hpos_eq : V.Fv.pos = posE2 h (mchgDrawC V.i) (V.Fv.kq + 1) V.Fv.t hc ht
  hA : 1 ≤ aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ
  heFT_mchg : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ + Lvm6.Focus.deltaA V.i) ≤ εmax
  hcom : ∀ rs cs wd0 Wc, cs.length = V.i + 1 → cs[V.i]? = some (h, wd0, Wc) →
    ∀ ps rows (r : Fin V.Fv.t), rows.length = V.Fv.t → rows.getD r.val [] = Wc (ps r).val →
      V.fv rs ps rows r = foldsQ V.Fv.dom ℓ rs (V.word cs) lane0 (ps r)
  hchk_ret : ∀ w σ rs s, ∃ b, V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s = VerifierProgram.ret b
  hchk_ok : ∀ w σ, V.WOK w → ∀ rs s,
    V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s = VerifierProgram.ret true →
      WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ

/-- **MCHG-Merkle adaptive ladder hypotheses** from level-0 height `h` and start agreement `a`. -/
def LadOKSMchg {WI : WtIface E2} (εmax : ℝ≥0∞) : {n ℓ : ℕ} → LadS E2 WI n ℓ → ℕ → ℕ → Prop
  | n, _, .fin V, h, a => n = 2 ^ h ∧ ∀ hn : n = 2 ^ h, FinOKSMchg εmax (hn ▸ V) a
  | n, _, .mid M rest, h, a =>
      (n = 2 ^ h ∧ ∀ hn : n = 2 ^ h, MidOKSMchg εmax (hn ▸ M) a rest.i rest.dom rest.d rest.WOK) ∧
        LadOKSMchg εmax rest M.ht M.A'

/-- **Adaptive doom spec of `finPS`** under MCHG-Merkle. -/
noncomputable def finASpecS {WI : WtIface E2} {εmax : ℝ≥0∞} {h ℓ : ℕ}
    (V : FinLvS E2 WI (2 ^ h) ℓ) (a : ℕ) (hok : FinOKSMchg εmax V a)
    (w : WI.Wt (0 + ℓ)) (σ : E2) (hw : V.WOK w) :
    ASpec (finPS WI chalE2T V.Fv V.Tf V.Tq V.i ℓ V.fv V.chk w σ)
      (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc)) ∧
        TViol V.Fv.dom (V.word (commits h₀)) (WI.den w) σ a V.Fv.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax := by
  have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
  set A := aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ
  let Inv : List (Rnd E2) → List (ℕ × ℕ × Word) → Prop := fun rs cs ↦
    cs.length = V.i + 1 ∧ (∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc)) ∧
      TViol V.Fv.dom (foldsQ V.Fv.dom ℓ rs (V.word cs)) (WI.den (wFolds WI ℓ rs w))
        (foldsC ℓ rs σ) A V.Fv.d (fun _ ↦ True)
  unfold finPS
  refine (ASpec.ofNoQuery (noQuery_roundsPT_chalE2T V.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T V.Tf ℓ))
    ((roundsSpecJT chalE2T V.Fv.dom (fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
      V.Tf hok.base.hTf V.par ℓ V.t₀ hok.base.hpar hok.base.he hok.base.heT hok.base.hchain V.word
      (WI.den w) σ a hok.base.ha (fun _ _ ↦ True)).mono
      (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
      (fun rs _ hp ↦ (⟨hp.1.1, hp.1.2, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true V.Fv.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩ :
          Inv rs _)) le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
  refine (ASpec.ofNoQuery (noQuery_readFs_chalE2 V.Fv.nf) (reach_noGrind_zero (noGrind_readFs_chalE2 V.Fv.nf))
    ((readFsSpec chalE2 (Inv := Inv rs) (T := 0) h0 h0 V.Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
      le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun s ↦ ?_
  refine (ASpec.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec (Inv rs) εmax 0)).bind' fun _ ↦ ?_
  exact finQryASpec_core V.Fv V.i V.Tq (mchgDrawC V.i) hok.base.hTq hok.hc hok.hch hok.ht rfl hok.hpos_eq
    (V.fv rs) (V.Fv.fpoly s) (fun cs ↦ foldsQ V.Fv.dom ℓ rs (V.word cs)) A hok.hA
    (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (hok.hchk_ret w σ rs s)
    (fun h₀ ↦ Inv rs (commits h₀))
    (fun h₀ hp ↦ by
      obtain ⟨wd0, Wc, hc0⟩ := hp.2.1
      exact ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ hok.hcom rs (commits h₀) wd0 Wc hp.1 hc0 ps rows r hr heq⟩)
    (fun b _ ↦ b = false)
    (fun h₀ b l hp hret _ hag ↦ by
      cases b with
      | false => rfl
      | true =>
        exact False.elim (hp.2.2 (V.Fv.fpoly s) (V.Fv.fdeg s) hag trivial (hok.hchk_ok w σ hw rs s hret)))
    εmax hok.heFT_mchg

/-- **Adaptive doom spec of `ladPS`** under MCHG-Merkle. -/
noncomputable def ladASpecS {WI : WtIface E2} {εmax : ℝ≥0∞} :
    {n ℓ : ℕ} → (lad : LadS E2 WI n ℓ) → (h a : ℕ) → LadOKSMchg εmax lad h a →
    (w : WI.Wt (0 + ℓ)) → (σ : E2) → lad.WOK w →
    ASpec (ladPS WI chalE2T lad w σ)
      (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
        TViol lad.dom (lad.word (commits h₀)) (WI.den w) σ a lad.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax
  | n, ℓ, .fin V, h, a, hok, w, σ, hw => by
    have hn : n = 2 ^ h := hok.1
    subst hn
    exact finASpecS V a (hok.2 rfl) w σ hw
  | n, ℓ, .mid M rest, h, a, hok, w, σ, hw => by
    have hn : n = 2 ^ h := hok.1.1
    subst hn
    have hM := hok.1.2 rfl
    have hrest := hok.2
    have hb := hM.base
    refine (ASpec.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ) (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
      ((roundsSpecJT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
        M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain M.word (WI.den w) σ a hb.ha
        (fun _ _ ↦ True)).mono (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (fun _ _ hp ↦ hp)
        le_rfl le_rfl le_rfl)).bind' fun rs ↦ ?_
    refine ((tailASpecJ2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind (mchgDrawC M.i) hb.hTO hb.hTQ hb.hTLam
      hM.hc hM.hch hM.ht rfl hM.hpos_eq M.rowBind (M.vals rs) (fun _ ↦ True)
      (fun cs ↦ foldsQ M.L.dom ℓ rs (M.word cs)) rest.word (WI.den (wFolds WI ℓ rs w))
      (hb.hWH w hw rs) (foldsC ℓ rs σ) (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) M.A' hM.hA
      (fun _ _ ↦ True)
      (fun cs c hl _ ↦ ⟨by rw [hb.hstab cs c hl], rfl, trivial⟩)
      (fun cs wd0 Wc hl _ hc0 hi ps rows r hr heq ↦ hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq)
      hb.hgap hb.heO hb.heOT hM.hePT_mchg hb.heL hb.heLT).mono
      (fun _ hp ↦ ⟨⟨hp.1.1, trivial, by
        rw [den_wFolds]
        exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩,
        hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ?_
    refine (ladASpecS rest M.ht M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) (hb.hglue w hw rs o)).mono
      (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl
    obtain ⟨⟨hl, -, hnxt⟩, hT⟩ := hp
    refine ⟨by rw [hl, hb.hi'], by rw [hb.hi']; exact hnxt, ?_⟩
    rw [hb.den_wGlue w hw rs o, hb.hdom', hb.hd']
    exact hT.mono le_rfl le_rfl fun _ _ _ ↦ trivial

/-- **Adaptive `openSpecL`** for `ladPS` under MCHG-Merkle. -/
theorem openASpecLS {WI : WtIface E2} {εmax : ℝ≥0∞} {Stk : Type} {n ℓ : ℕ}
    (lad : LadS E2 WI n ℓ) (h a : ℕ) (hok : LadOKSMchg εmax lad h a)
    (dec : Tup E2 (0 + ℓ) → Stk) (Holds : Stk → Prop) (w : WI.Wt (0 + ℓ)) (σ : E2)
    (hw : lad.WOK w)
    (hhold : ∀ cs U, DegLE lad.d U → a ≤ (agree lad.dom U (lad.word cs)).card →
      WI.den w U = σ → Holds (dec U)) :
    Nonempty (ASpec (ladPS WI chalE2T lad w σ)
      (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
        Doomed (ballS lad dec a) Holds h₀)
      (fun b _ ↦ b = false) εmax) :=
  ⟨(ladASpecS lad h a hok w σ hw).mono (fun _ hp ↦ ⟨hp.1, hp.2.1, fun U hU hag _ hWU ↦
    hp.2.2 (dec U) ⟨U, ⟨hU, hag⟩, rfl⟩ (hhold _ U hU hag hWU)⟩) (fun _ _ hp ↦ hp) le_rfl⟩

/-- **Adaptive unconditional spec of `ladPS`** under MCHG-Merkle (`OpenSemS` on acceptance). -/
noncomputable def ladASpecUS {WI : WtIface E2} {εmax : ℝ≥0∞} :
    {n ℓ : ℕ} → (lad : LadS E2 WI n ℓ) → (h a : ℕ) → LadOKSMchg εmax lad h a →
    (w : WI.Wt (0 + ℓ)) → (σ : E2) → (N : ℕ) →
    ASpec (ladPS WI chalE2T lad w σ)
      (fun h₀ ↦ (commits h₀).length = lad.i + 1 ∧ (∃ wd0 Wc, (commits h₀)[lad.i]? = some (h, wd0, Wc)) ∧
        h₀.length = N)
      (fun b h₀ ↦ b = true → OpenSemS WI chalE2T lad w σ a (commits h₀) (h₀.drop N)) εmax
  | n, ℓ, .fin V, h, a, hok, w, σ, N => by
    have hn : n = 2 ^ h := hok.1
    subst hn
    have hV := hok.2 rfl
    have hb := hV.base
    have h0 : (0 : ℝ≥0∞) ≤ εmax := bot_le
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine ((ASpec.ofNoQuery (noQuery_roundsPT_chalE2T V.Tf ℓ)
      (reach_noGrind_zero (noGrind_roundsPT_chalE2T V.Tf ℓ))
      (roundsSpecUT chalE2T V.Fv.dom (fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
        false V.Tf hb.hTf V.par ℓ V.t₀ hb.hpar hb.he hb.heT hb.hchain Qf (WI.den w) σ a hb.ha
        (fun _ _ ↦ True))).runRec N).mono
      (fun _ hp ↦ ⟨⟨⟨hp.1, hp.2.1⟩, fun hbf ↦ absurd hbf (by decide)⟩, hp.2.2⟩)
      (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h₀ ↦ V.i + 1 ≤ (commits h₀).length ∧ Gd rs (commits h₀) ∧
      RunAt (roundsPT chalE2T V.Tf ℓ) N N₁ rs h₀
    have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine ((((ASpec.ofNoQuery (noQuery_readFs_chalE2 V.Fv.nf)
      (reach_noGrind_zero (noGrind_readFs_chalE2 V.Fv.nf))
      ((readFsSpec chalE2 (Inv := fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
        (T := 0) h0 h0 V.Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).runRec N₁).frameAll J1 hJ1).mono
      (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun s ↦ ASpec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h₀ ↦ J1 h₀ ∧ RunAt (readFs chalE2 V.Fv.nf) N₁ N₂ s h₀
    have hJ2 : ∀ h₀ l, J2 h₀ → J2 (h₀ ++ l) := fun h₀ l hj ↦ ⟨hJ1 h₀ l hj.1, hj.2.append l⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : ASpec (chalE2T.sep >>= fun _ ↦ chalE2T.grpT V.Tq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail)
      (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc))
      (fun b h₀ ↦ b = true → A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h₀))).card ∧
        (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)) εmax := by
      refine (ASpec.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
        (chalE2T.sepSpec (fun cs ↦ cs.length = V.i + 1 ∧ ∃ wd0 Wc, cs[V.i]? = some (h, wd0, Wc))
          εmax 0)).bind' fun _ ↦ ?_
      exact finQryASpec_core V.Fv V.i V.Tq (mchgDrawC V.i) hb.hTq hV.hc hV.hch hV.ht rfl hV.hpos_eq
        (V.fv rs) (V.Fv.fpoly s) cur A hV.hA
        (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (hV.hchk_ret w σ rs s)
        (fun h₀ ↦ (commits h₀).length = V.i + 1 ∧ ∃ wd0 Wc, (commits h₀)[V.i]? = some (h, wd0, Wc))
        (fun h₀ hp ↦ by
          obtain ⟨wd0, Wc, hc0⟩ := hp.2
          exact ⟨wd0, Wc, hc0, fun ps rows r hr heq ↦ by
            rw [hV.hcom rs (commits h₀) wd0 Wc hp.1 hc0 ps rows r hr heq]
            simp only [cur, hQ _ hp.1]⟩)
        (fun b h₀ ↦ b = true → A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h₀))).card ∧
          (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ))
        (fun h₀ b l _ hret hcm hag hbt ↦ by
          subst hbt
          have hc_eq' : commits (h₀ ++ l) = commits h₀ := by rw [VerifierProgram.commits_app, hcm, List.append_nil]
          rw [hc_eq']
          exact ⟨hag, fun hw ↦ hV.hchk_ok w σ hw rs s hret⟩)
        εmax hV.heFT_mchg
    refine (Rem.frameAll J2 hJ2).mono (fun _ hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b h₀ hp hbt ↦ ?_) le_rfl
    obtain ⟨hrem, ⟨-, hg1, hr1⟩, hr2⟩ := hp
    obtain ⟨hag, hcl⟩ := hrem hbt
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, s, _, _, e2, a2, hag, hcl⟩
  | n, ℓ, .mid M rest, h, a, hok, w, σ, N => by
    have hn : n = 2 ^ h := hok.1.1
    subst hn
    have hM := hok.1.2 rfl
    have hrest := hok.2
    have hb := hM.base
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd E2)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
    refine ((ASpec.ofNoQuery (noQuery_roundsPT_chalE2T M.Tf ℓ)
      (reach_noGrind_zero (noGrind_roundsPT_chalE2T M.Tf ℓ))
      (roundsSpecUT chalE2T M.L.dom (fun cs ↦ cs.length = M.i + 1 ∧ ∃ wd0 Wc, cs[M.i]? = some (h, wd0, Wc))
        false M.Tf hb.hTf M.par ℓ M.t₀ hb.hpar hb.he hb.heT hb.hchain Qf (WI.den w) σ a hb.ha
        (fun _ _ ↦ True))).runRec N).mono
      (fun _ hp ↦ ⟨⟨⟨hp.1, hp.2.1⟩, fun hbf ↦ absurd hbf (by decide)⟩, hp.2.2⟩)
      (fun _ _ hp ↦ hp) le_rfl |>.bind' fun rs ↦ ASpec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h₀ ↦ M.i + 1 ≤ (commits h₀).length ∧ Gd rs (commits h₀) ∧
      RunAt (roundsPT chalE2T M.Tf ℓ) N N₁ rs h₀
    have hJ1 : ∀ h₀ l, J1 h₀ → J1 (h₀ ++ l) := fun h₀ l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      rw [e, hb.hstab _ x hl1]
      simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
    refine ((((tailASpecU2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind (mchgDrawC M.i) hb.hTO hb.hTQ hb.hTLam
      hM.hc hM.hch hM.ht rfl hM.hpos_eq M.rowBind (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' hM.hA
      (fun cs wd0 Wc hl hc0 hi ps rows r hr heq ↦ by
        rw [hM.hcom rs cs wd0 Wc hl hc0 hi ps rows r hr heq, hword _ hl])
      hb.hgap hb.heO hb.heOT hM.hePT_mchg hb.heL hb.heLT).runRec N₁).frameAll J1 hJ1).mono
      (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl).bind' fun o ↦ ASpec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladASpecUS rest M.ht M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).frameAll J2 hJ2).mono
      (fun _ hp ↦ ⟨⟨by rw [hp.1.1.1.1.1, hb.hi'], by rw [hb.hi']; exact hp.1.1.1.1.2, hp.2⟩, hp.1.2,
        le_of_eq hp.1.1.1.1.1.symm, hp.1.1.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b hh hp hbt ↦ ?_) le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hbt⟩

end MchgAdaptive

end Lvm6.Whir
