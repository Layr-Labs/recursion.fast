-- New for H6 (shape B, helper L3): the computable twin of the three-claim fold `Lvm6Fold3.accProgB` (SPEC-B §3.3):
-- `κ`, `h₁`, `t₁`, the three checks with `Φ_Q` off an evaluator (`PhiOk ev Q lay`, two evaluations), `y_B = h₁(1)`.
import Lvm6VTwTTy
import Lvm6Fold3

/-!
# Fast twin: the three-claim fold

* `passFlagB` (the three checks), **`fAccProgB`**, **`tw_accProgB : TwinF FE2.toE2 (accProgB …) (fAccProgB …)`**
  (the inputs given in the word field: `F`, `y_A`, `a`, `p_B`, `r_xy`, `vs`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (phiVarsE selBitsE gKappa gT)

/-- The flag of the three checks of `Fold3.passB`. -/
def passFlagB (ev : List FE2 → FE2) (F yA : FE2) (a pB rxy vs κ h1 : List FE2) (t1 : FE2) : Bool :=
  decide (hEvalF h1 0 = yA) && decide (hEvalF h1 t1 = ev (lineF a pB t1)) &&
    decide (F * ev (κ ++ rxy) = yOwnF vs κ)

/-- **Fast `Fold3.accProgB`** (`top3`: `h₁`'s coefficients 41–43 from `Lvm6.Top3.topF`). -/
def fAccProgB (ev : List FE2 → FE2) (F yA : FE2) (a pB rxy vs : List FE2) : VF FE2 :=
  VF.bind (fE2Samples gKappa selBitsE) fun κ => VF.bind (fE2Reads (Fold3.h1Lo + 1)) fun h1r =>
  let h1 := h1r ++ Lvm6.Top3.topF a pB
  VF.bind (fE2Sample gT) fun t1 =>
  VF.guard (passFlagB ev F yA a pB rxy vs κ h1 t1) (VF.pure (hEvalF h1 1))

theorem tw_accProgB {Q : Program} {lay : Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay) (F yA : FE2)
    (a pB rxy vs : List FE2) :
    TwinF FE2.toE2 (Fold3.accProgB Q lay (FE2.toE2 F) (FE2.toE2 yA) (a.map FE2.toE2) (pB.map FE2.toE2)
      (rxy.map FE2.toE2) (vs.map FE2.toE2)) (fAccProgB ev F yA a pB rxy vs) := by
  unfold Fold3.accProgB Fold3.restB fAccProgB
  refine tw_bind (tw_e2Samples _ _) fun κ => tw_bind (tw_e2Reads _) fun h1r => ?_
  have htop : Fold3.topE (a.map FE2.toE2) (pB.map FE2.toE2) = (Lvm6.Top3.topF a pB).map FE2.toE2 := by
    unfold Fold3.topE; rw [map_tofE2_toE2, map_tofE2_toE2]
  rw [htop, ← List.map_append]
  generalize h1r ++ Lvm6.Top3.topF a pB = h1
  refine tw_bind (tw_e2Sample _) fun t1 => ?_
  refine tw_guard _ _ ?_ (tw_pure ((toE2_hEvalF h1 1).trans (by rw [toE2_one'])))
  unfold Fold3.passB
  rw [← List.map_append, ← map_lineF, Lvm6.Ty.PhiQE, Lvm6.Ty.PhiQE, map_tofE2_toE2, map_tofE2_toE2, ← htab,
    ← htab, ← toE2_zero', ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_yOwnF, ← toE2_mul']
  simp only [passFlagB, Bool.and_eq_true, decide_eq_true_eq, FE2.toE2_injective.eq_iff, and_assoc]

end Lvm6.V
