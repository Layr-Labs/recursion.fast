-- New for H6 (shape B, helper L3): the computable twin of shape B's typed phase (`Lvm6PhBTySpec.typedProgB`): the
-- zerocheck over Q2 (21 τ), the wiring sumcheck over Q2 (22 rounds, no final check), the relayout split by `t_y`,
-- the three-claim fold (`Φ_Q` evaluated once, at the fold's line point, scaled by `facQ2`), the deferred wiring
-- check with copy B's PUB at `y_B`, the doubled mini-bus.
import Lvm6VTwBFold
import Lvm6VTwBMb
import Lvm6PhBTySpec

/-!
# Fast twin: the shape-B typed phase

* `fZeroQ2`/`tw_zeroQ2`, `fWireSumQ2`/`tw_wireSumQ2` (with the length of `r_y ‖ t_y`), `fRelayQ2`/`tw_relayQ2`.
* `facQ2_toE2`, `virtBF`, `toE2_virtBF`.
* `OutBF`, `outBD`; **`fTypedProgB`**, **`tw_typedProgB : TwinF outBD (typedProgB Ti pwA pwB tabs acc pB) (fTypedProgB …)`**
  under the deployed layout facts (`Ti.Ok`, `TyLayOk Ti`, `StreamRegs6 Ti`), an evaluator `ev` of `Φ_Q`
  (`PhiOk ev Ti.Q Ti.lay`), and copy B's public words `pwB (toE2 y) = pwBF y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 wGE virtE gTau gZero gGamma gWire relayRounds relayKernE)
open Lvm6.QD (TyLayOk StreamRegs6)
open Lvm6.Q2 (facQ2)

/-! ## Zerocheck over Q2 -/

/-- **Fast `PhB.zeroProgQ2`.** -/
def fZeroQ2 : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheck gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 3) fun v =>
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem tw_zeroQ2 : TwinF l2D PhB.zeroProgQ2 fZeroQ2 := by
  unfold PhB.zeroProgQ2 fZeroQ2
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 3) fun v => tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

/-! ## Wiring sumcheck over Q2 -/

/-- **Fast `PhB.wireSumQ2`** (γ, 22 rounds, `vs`, `rv`; the final check deferred). -/
def fWireSumQ2 (v : List FE2) : VF (FE2 × (List FE2 × FE2) × List FE2 × List FE2) :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheck gWire (wBatchF γ v) 3 (List.replicate (yVars + 1) none)) fun rf =>
  VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv => VF.pure (γ, rf, vs, rv)

/-- The decoding of the wiring sumcheck's value. -/
def wsD (r : FE2 × (List FE2 × FE2) × List FE2 × List FE2) : E2 × (List E2 × E2) × List E2 × List E2 :=
  (FE2.toE2 r.1, scD r.2.1, r.2.2.1.map FE2.toE2, r.2.2.2.map FE2.toE2)

theorem tw_wireSumQ2 (v : List FE2) (v' : List E2) (hv : v' = v.map FE2.toE2) :
    TwinP (fun r => r.2.1.1.length = yVars + 1) wsD (PhB.wireSumQ2 v') (fWireSumQ2 v) := by
  subst hv
  unfold PhB.wireSumQ2 fWireSumQ2
  refine tw_bindG (tw_e2Sample _) fun γ => ?_
  beta_reduce
  rw [← toE2_wBatchF]
  exact twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf => tw_bindG (tw_e2Reads 4) fun vs =>
    tw_bindG (tw_e2Reads 4) fun rv => twP_pure rfl hrf

/-! ## Relayout over Q2 -/

/-- **Fast `PhB.relayProgQ2 Ti ry t_y v_S`** (18 rounds, `S_A, S_B`, the kernel times the `t_y` split). -/
def fRelayQ2 (Ti : TInst6) (ry : List FE2) (ty vS : FE2) : VF (List FE2 × List FE2) :=
  VF.bind (fSumcheck gWire vS 3 (List.replicate relayRounds none)) fun rf => VF.bind (fE2Reads 2) fun s =>
  VF.guard (decide (rf.2 = kernF Ti ry rf.1 * (eqAtF [ty] 0 * s.getD 0 0 + eqAtF [ty] 1 * s.getD 1 0)))
    (VF.pure (rf.1, s))

theorem tw_relayQ2 {Ti : TInst6} (hok : Ti.Ok) (hS : StreamRegs6 Ti) (ry : List FE2) (hry : ry.length = yVars)
    (ty vS : FE2) (ry' : List E2) (ty' vS' : E2) (h1 : ry' = ry.map FE2.toE2) (h2 : ty' = FE2.toE2 ty)
    (h3 : vS' = FE2.toE2 vS) : TwinF l2D (PhB.relayProgQ2 Ti ry' ty' vS') (fRelayQ2 Ti ry ty vS) := by
  subst h1 h2 h3
  unfold PhB.relayProgQ2 fRelayQ2
  refine twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf => tw_bind (tw_e2Reads 2) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_right ?_) (toE2_eq_iff _ _)
  simp only [scD]
  rw [Lvm6.QD.relayKern_eq hok hS _ _ (by simp [hry]) (by simp [hrf])]
  simp only [kernF, ← coe_tE, map_mul, map_add, map_eqAtF, map_eqEvalF, List.map_drop, List.map_take, map_getD,
    List.map_cons, List.map_nil]

/-! ## The copy factor and the deferred check's executable part -/

theorem facQ2_toE2 (a b : FE2) : facQ2 (FE2.toE2 a) (FE2.toE2 b) = FE2.toE2 (facQ2 a b) := by
  simp only [facQ2, ← coe_tE, map_add, map_mul, map_one]

/-- `PhB.virtB` in the word field: `eq([t_y],0)·virt(pw_A) + eq([t_y],1)·virt(pw_B(y))`. -/
def virtBF (Ti : TInst6) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK) (ry : List FE2) (ty y : FE2) : FE2 :=
  eqAtF [ty] 0 * virtF Ti pwA ry + eqAtF [ty] 1 * virtF Ti (pwBF y) ry

theorem toE2_virtBF {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)
    (pwBF : FE2 → ℕ → FK) (hpw : ∀ y, pwB (FE2.toE2 y) = pwBF y) (ry : List FE2) (hry : ry.length = yVars)
    (ty y : FE2) :
    FE2.toE2 (virtBF Ti pwA pwBF ry ty y) = PhB.virtB Ti pwA pwB (ry.map FE2.toE2) (FE2.toE2 ty) (FE2.toE2 y) := by
  simp only [virtBF, PhB.virtB, PhB.cB, toE2_add', toE2_mul', toE2_virtF hok hlay _ _ hry, hpw, toE2_eqAtF,
    List.map_cons, List.map_nil]

/-! ## The typed phase -/

/-- What the fast typed phase hands on (`PhB.OutB` in the word field). -/
structure OutBF where
  ry2 : List FE2
  rv : List FE2
  r : List FE2 × List FE2
  cl : List FClaim

/-- Its decoding. -/
def outBD (o : OutBF) : PhB.OutB := ⟨o.ry2.map FE2.toE2, o.rv.map FE2.toE2, l2D o.r, o.cl.map FClaim.dec⟩

/-- **Fast `PhB.typedProgB`** (`ev` evaluates `Φ_Q`; copy B's public words `pwBF y_B`). -/
def fTypedProgB (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK) (tabs : List Tab)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2 fun z => VF.bind (fWireSumQ2 z.2) fun w =>
  VF.bind (fRelayQ2 Ti (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) (w.2.2.2.getD 1 0)) fun r =>
  VF.bind (fAccProgB ev (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
      (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1) fun yB =>
  VF.guard (decide (w.2.1.2 = wGF w.1 w.2.2.1 * (sumF w.2.2.2 +
      virtBF Ti pwA pwBF (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)))
    (VF.bind (fMiniBusB PhB.LB tabs) fun cl => VF.pure ⟨w.2.1.1, w.2.2.2, r, cl⟩)

theorem tw_typedProgB {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (hS : StreamRegs6 Ti)
    {ev : List FE2 → FE2} (htab : PhiOk ev Ti.Q Ti.lay) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)
    (pwBF : FE2 → ℕ → FK) (hpw : ∀ y, pwB (FE2.toE2 y) = pwBF y) (tabs : List Tab) (acc : List FE2 × FE2)
    (pB : List FE2) (acc' : List E2 × E2) (pB' : List E2)
    (hacc : acc' = (acc.1.map FE2.toE2, FE2.toE2 acc.2)) (hpB : pB' = pB.map FE2.toE2) :
    TwinF outBD (PhB.typedProgB Ti pwA pwB tabs acc' pB') (fTypedProgB Ti ev pwA pwBF tabs acc pB) := by
  subst hacc hpB
  unfold PhB.typedProgB fTypedProgB
  refine tw_bind tw_zeroQ2 fun z => ?_
  refine twP_bind (tw_wireSumQ2 z.2 _ rfl) fun w hw => ?_
  have hry : (w.2.1.1.take yVars).length = yVars := by simp [hw]
  refine tw_bind (tw_relayQ2 hok hS _ hry _ _ _ _ _ (by simp [wsD, scD, List.map_take])
    (toE2_getD _ _).symm (toE2_getD _ _).symm) fun r => ?_
  have hacc := tw_accProgB htab (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
    (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1
  rw [← facQ2_toE2, toE2_getD, toE2_getD, List.map_append, List.map_take, List.map_take] at hacc
  refine tw_bind hacc fun yB => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_miniBusB _ _) fun cl => tw_pure rfl)
  refine Iff.trans (Eq.congr_right ?_) (toE2_eq_iff _ _)
  rw [toE2_mul', toE2_wGF, toE2_add', toE2_sumF, toE2_virtBF hok hlay pwA pwB pwBF hpw _ hry, toE2_getD,
    List.map_take]
  rfl

end Lvm6.V
