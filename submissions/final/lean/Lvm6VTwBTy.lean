-- Computable twin of shape B's typed phase (`Lvm6PhBTySpec.typedProgB`, `M = 22`, zero Hotwire,
-- zero mini-bus, zero relayout): zerocheck over Q2 (21 τ), wiring sumcheck over Q2 (22 rounds),
-- 3-claim accumulator check (`Φ_Q` evaluated three times), deferred wiring check.
import Lvm6VTwBFold
import Lvm6PhBTySpec

/-!
# Fast twin: the shape-B typed phase (`M = 22`, zero Hotwire)

* `fZeroQ2`/`tw_zeroQ2`.
* `facQ2_toE2`, `virtBF`, `toE2_virtBF`.
* `WireOutF`, `woD`, `fWireSumQ2`, `tw_wireSumQ2`.
* `OutBF`, `outBD`, **`fTypedProgB`**, **`tw_typedProgB`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 wGE virtE gTau gZero gGamma gWire)
open Lvm6.QD (TyLayOk StreamRegs6)
open Lvm6.Q2 (facQ2)

/-! ## Zerocheck over Q2 -/

/-- **Fast `PhB.zeroProgQ2`.** -/
def fZeroQ2 : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheck gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem tw_zeroQ2 : TwinF l2D PhB.zeroProgQ2 fZeroQ2 := by
  unfold PhB.zeroProgQ2 fZeroQ2
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 2) fun v2 => ?_
  have hv : PhB.abc3 (scD rf).2 (v2.map FE2.toE2) =
      ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2).map FE2.toE2 := by
    simp only [scD, PhB.abc3, List.map_cons, List.map_nil, toE2_getD, toE2_mul', toE2_add', toE2_zero']
  rw [hv]
  generalize ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2) = v
  refine tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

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

/-- `PhB.wBitEval` in the word field (`W = h42` 16 bit-plane evaluation). -/
def wBitEvalF (ry : List FE2) (ty : FE2) (ws : List FE2) : FE2 :=
  ∑ t ∈ Finset.range 2, eqAtF [ty] t *
    ∑ idx ∈ Finset.range 8, eqAtF (ry.drop 16) (NodeB.wHalfs.getD idx 0) * ws.getD (8 * t + idx) 0

theorem toE2_wBitEvalF (ry : List FE2) (ty : FE2) (ws : List FE2) :
    FE2.toE2 (wBitEvalF ry ty ws) = PhB.wBitEval (ry.map FE2.toE2) (FE2.toE2 ty) (ws.map FE2.toE2) := by
  unfold wBitEvalF PhB.wBitEval PhB.cB
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_sum, coe_tE, toE2_eqAtF]
  simp only [List.map_cons, List.map_nil]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [toE2_mul', toE2_eqAtF, List.map_drop, toE2_getD]

/-! ## Direct `Φ_Q` `γ`-batched four-matrix evaluation -/

/-- `PhB.phiG4E` in the word field off evaluator `ev`. -/
def phiG4F (ev : List FE2 → FE2) (γ : FE2) (rxy : List FE2) : FE2 :=
  ev ([0, 0] ++ rxy) + γ * ev ([1, 0] ++ rxy) + (γ * γ) * (ev ([0, 1] ++ rxy) + ev ([1, 1] ++ rxy))

theorem toE2_phiG4F {Q : Program} {lay : Lvm.Typed.Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay)
    (γ : FE2) (rxy : List FE2) :
    FE2.toE2 (phiG4F ev γ rxy) = PhB.phiG4E Q lay (FE2.toE2 γ) (rxy.map FE2.toE2) := by
  have hev : ∀ a0 a1 : FE2,
      FE2.toE2 (ev ([a0, a1] ++ rxy)) = Lvm6.Ty.PhiQE Q lay ([FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2) := by
    intro a0 a1
    rw [Lvm6.Ty.PhiQE,
      show [FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2 = ([a0, a1] ++ rxy).map FE2.toE2 by simp,
      map_tofE2_toE2, ← htab]
  unfold phiG4F PhB.phiG4E
  simp only [toE2_add', toE2_mul', hev, toE2_zero', toE2_one']

/-! ## Wiring sumcheck over Q2 (`43L` `W = h42`, 21 rounds, analytical `t_y := t_x`, no `vs`) -/

/-- Output of `fWireSumQ2` in the word field. -/
abbrev WireOutF : Type := FE2 × (List FE2 × FE2) × List FE2

/-- Its decoding. -/
def woD (r : WireOutF) : E2 × (List E2 × E2) × List E2 :=
  (FE2.toE2 r.1, scD r.2.1, r.2.2.map FE2.toE2)

/-- **Fast `PhB.wireSumQ2 v`**: `γ`, 21 plain rounds from `wBatch_γ(v)`, `E(16)` `W` planes. -/
def fWireSumQ2 (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheck gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind (fE2Reads 16) fun ws =>
  VF.pure (γ, rf, ws)

theorem tw_wireSumQ2 (v : List FE2) (v' : List E2) (hv : v' = v.map FE2.toE2) :
    TwinP (fun r => r.2.1.1.length = yVars) woD (PhB.wireSumQ2 v') (fWireSumQ2 v) := by
  subst hv
  unfold PhB.wireSumQ2 fWireSumQ2
  refine tw_bindG (tw_e2Sample gGamma) fun γ => ?_
  beta_reduce
  rw [← toE2_wBatchF]
  exact twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf =>
    tw_bindG (tw_e2Reads 16) fun ws => twP_pure (by simp only [woD, scD]) hrf

/-! ## The typed phase -/

/-- What the fast typed phase hands on (`PhB.OutB` in the word field). -/
structure OutBF where
  /-- The wiring point `r_y ‖ t_x`. -/
  ry2 : List FE2
  /-- The algebraically recovered single committed non-`W` region sum. -/
  rv : List FE2
  /-- The 16 claimed `W = h42` bit-plane evaluations at `r_y[0..16]`. -/
  wSlices : List FE2

/-- Its decoding. -/
def outBD (o : OutBF) : PhB.OutB :=
  ⟨o.ry2.map FE2.toE2, o.rv.map FE2.toE2, o.wSlices.map FE2.toE2⟩

/-- **Fast `PhB.typedProgB`** (`ev` evaluates `Φ_Q`; analytical `t_y := t_x`, direct `phiG4F`, algebraic `rv0`). -/
def fTypedProgB (Ti : TInst6) (ev : List FE2 → FE2) (pwA : ℕ → FK) (pwBF : FE2 → ℕ → FK)
    (acc : List FE2 × FE2) (pB : List FE2) : VF OutBF :=
  VF.bind fZeroQ2 fun z =>
  VF.bind (fWireSumQ2 z.2) fun w =>
  VF.bind (fAccProgB ev acc.2 acc.1 pB) fun yB =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let d := phiG4F ev w.1 (rx ++ ry)
  let virt := virtBF Ti pwA pwBF ry tx yB
  let wEval := wBitEvalF ry tx w.2.2
  let rv0 := w.2.1.2 * d⁻¹ + virt + wEval
  VF.guard (decide (w.2.1.2 = d * (rv0 + wEval + virt)))
    (VF.pure ⟨ry ++ [tx], [rv0], w.2.2⟩)

theorem tw_typedProgB {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (_hS : StreamRegs6 Ti)
    {ev : List FE2 → FE2} (htab : PhiOk ev Ti.Q Ti.lay) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)
    (pwBF : FE2 → ℕ → FK) (hpw : ∀ y, pwB (FE2.toE2 y) = pwBF y) (acc : List FE2 × FE2)
    (pB : List FE2) (acc' : List E2 × E2) (pB' : List E2)
    (hacc : acc' = (acc.1.map FE2.toE2, FE2.toE2 acc.2)) (hpB : pB' = pB.map FE2.toE2) :
    TwinF outBD (PhB.typedProgB Ti pwA pwB acc' pB') (fTypedProgB Ti ev pwA pwBF acc pB) := by
  subst hacc hpB
  unfold PhB.typedProgB fTypedProgB
  refine tw_bind tw_zeroQ2 fun z => ?_
  refine twP_bind (tw_wireSumQ2 z.2 _ rfl) fun w hw => ?_
  have hry : w.2.1.1.length = yVars := hw
  refine tw_bind (tw_accProgB htab acc.2 acc.1 pB) fun yB => ?_
  simp only [woD, scD, l2D]
  have hd : FE2.toE2 (phiG4F ev w.1 (z.1.take xVars ++ w.2.1.1)) =
      PhB.phiG4E Ti.Q Ti.lay (FE2.toE2 w.1) ((z.1.map FE2.toE2).take xVars ++ w.2.1.1.map FE2.toE2) := by
    rw [toE2_phiG4F htab, List.map_append, List.map_take]
  have hvirt : FE2.toE2 (virtBF Ti pwA pwBF w.2.1.1 (z.1.getD xVars 0) yB) =
      PhB.virtB Ti pwA pwB (w.2.1.1.map FE2.toE2) ((z.1.map FE2.toE2).getD xVars 0) (FE2.toE2 yB) := by
    rw [← toE2_getD]
    exact toE2_virtBF hok hlay pwA pwB pwBF hpw _ hry _ _
  have hwe : FE2.toE2 (wBitEvalF w.2.1.1 (z.1.getD xVars 0) w.2.2) =
      PhB.wBitEval (w.2.1.1.map FE2.toE2) ((z.1.map FE2.toE2).getD xVars 0) (w.2.2.map FE2.toE2) := by
    rw [← toE2_getD]
    exact toE2_wBitEvalF _ _ _
  have hrv : FE2.toE2 (w.2.1.2 * (phiG4F ev w.1 (z.1.take xVars ++ w.2.1.1))⁻¹ +
        virtBF Ti pwA pwBF w.2.1.1 (z.1.getD xVars 0) yB +
        wBitEvalF w.2.1.1 (z.1.getD xVars 0) w.2.2) =
      FE2.toE2 w.2.1.2 * (PhB.phiG4E Ti.Q Ti.lay (FE2.toE2 w.1) ((z.1.map FE2.toE2).take xVars ++ w.2.1.1.map FE2.toE2))⁻¹ +
        PhB.virtB Ti pwA pwB (w.2.1.1.map FE2.toE2) ((z.1.map FE2.toE2).getD xVars 0) (FE2.toE2 yB) +
        PhB.wBitEval (w.2.1.1.map FE2.toE2) ((z.1.map FE2.toE2).getD xVars 0) (w.2.2.map FE2.toE2) := by
    rw [toE2_add', toE2_add', toE2_mul', FE2.toE2_inv, hd, hvirt, hwe]
  refine tw_guard _ _ ?_ (tw_pure (by
    simp only [outBD, List.map_append, List.map_cons, List.map_nil, toE2_getD, hrv]))
  rw [← hrv, ← hd, ← hwe, ← hvirt, ← toE2_add', ← toE2_add', ← toE2_mul']
  exact toE2_eq_iff _ _

end Lvm6.V
