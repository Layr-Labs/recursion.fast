-- New for H6 (shape B, helper L3): the computable twin of the three-claim fold `Lvm6Fold3.accProgB` (SPEC-B §3.3):
-- `κ`, `h₁`, `t₁`, `h₂`, `t₂`, the four checks with `Φ_Q` off an evaluator (`PhiOk ev Q lay`), `y_B = h₁(1)`.
import Lvm6VTwTTy
import Lvm6Fold3

/-!
# Fast twin: the three-claim fold

* `passFlagB` (the four checks), **`fAccProgB`**, **`tw_accProgB : TwinF FE2.toE2 (accProgB …) (fAccProgB …)`**
  (the inputs given in the word field: `F`, `y_A`, `a`, `p_B`, `r_xy`, `vs`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (phiVarsE selBitsE gKappa gT)

/-- The flag of the four checks of `Fold3.passB`. -/
def passFlagB (ev : List FE2 → FE2) (F yA : FE2) (a pB rxy vs κ h1 : List FE2) (t1 : FE2) (h2 : List FE2)
    (t2 : FE2) : Bool :=
  decide (hEvalF h1 0 = yA) && decide (hEvalF h2 0 = hEvalF h1 t1) && decide (F * hEvalF h2 1 = yOwnF vs κ) &&
    decide (ev (lineF (lineF a pB t1) (κ ++ rxy) t2) = hEvalF h2 t2)

/-- **Fast `Fold3.accProgB`.** -/
def fAccProgB (ev : List FE2 → FE2) (F yA : FE2) (a pB rxy vs : List FE2) : VF FE2 :=
  VF.bind (fE2Samples gKappa selBitsE) fun κ => VF.bind (fE2Reads (phiVarsE + 1)) fun h1 =>
  VF.bind (fE2Sample gT) fun t1 => VF.bind (fE2Reads (phiVarsE + 1)) fun h2 =>
  VF.bind (fE2Sample gT) fun t2 =>
  VF.guard (passFlagB ev F yA a pB rxy vs κ h1 t1 h2 t2) (VF.pure (hEvalF h1 1))

theorem tw_accProgB {Q : Program} {lay : Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay) (F yA : FE2)
    (a pB rxy vs : List FE2) :
    TwinF FE2.toE2 (Fold3.accProgB Q lay (FE2.toE2 F) (FE2.toE2 yA) (a.map FE2.toE2) (pB.map FE2.toE2)
      (rxy.map FE2.toE2) (vs.map FE2.toE2)) (fAccProgB ev F yA a pB rxy vs) := by
  unfold Fold3.accProgB Fold3.restB fAccProgB
  refine tw_bind (tw_e2Samples _ _) fun κ => tw_bind (tw_e2Reads _) fun h1 => tw_bind (tw_e2Sample _) fun t1 =>
    tw_bind (tw_e2Reads _) fun h2 => tw_bind (tw_e2Sample _) fun t2 => ?_
  refine tw_guard _ _ ?_ (tw_pure ((toE2_hEvalF h1 1).trans (by rw [toE2_one'])))
  unfold Fold3.passB
  rw [← List.map_append, ← map_lineF, ← map_lineF, Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab, ← toE2_zero',
    ← toE2_one', ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_yOwnF,
    ← toE2_mul']
  simp only [passFlagB, Bool.and_eq_true, decide_eq_true_eq, FE2.toE2_injective.eq_iff, and_assoc]

end Lvm6.V
