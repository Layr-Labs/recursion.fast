-- New for H6 (shape B, helper L3): the computable twin of the three-claim check `Lvm6Fold3.accProgB` (SPEC-B §3.3,
-- `no-fold`): `κ`, the two checks with `Φ_Q` off an evaluator (`PhiOk ev Q lay`), `y_B = Φ_Q(p_B)` off it too (three
-- evaluations).
import Lvm6VTwTTy
import Lvm6Fold3

/-!
# Fast twin: the three-claim check

* `passFlagB` (the two checks), **`fAccProgB`**, **`tw_accProgB : TwinF FE2.toE2 (accProgB …) (fAccProgB …)`**
  (the inputs given in the word field: `F`, `y_A`, `a`, `p_B`, `r_xy`, `vs`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (phiVarsE selBitsE gKappa)

/-- The flag of the two checks of `Fold3.passB`. -/
def passFlagB (ev : List FE2 → FE2) (F yA : FE2) (a rxy vs κ : List FE2) : Bool :=
  decide (ev a = yA) && decide (F * ev (κ ++ rxy) = yOwnF vs κ)

/-- **Fast `Fold3.accProgB`**. -/
def fAccProgB (ev : List FE2 → FE2) (F yA : FE2) (a pB rxy vs : List FE2) : VF FE2 :=
  VF.bind (fE2Samples gKappa selBitsE) fun κ =>
  VF.guard (passFlagB ev F yA a rxy vs κ) (VF.pure (ev pB))

theorem tw_accProgB {Q : Program} {lay : Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay) (F yA : FE2)
    (a pB rxy vs : List FE2) :
    TwinF FE2.toE2 (Fold3.accProgB Q lay (FE2.toE2 F) (FE2.toE2 yA) (a.map FE2.toE2) (pB.map FE2.toE2)
      (rxy.map FE2.toE2) (vs.map FE2.toE2)) (fAccProgB ev F yA a pB rxy vs) := by
  unfold Fold3.accProgB fAccProgB
  refine tw_bind (tw_e2Samples _ _) fun κ => ?_
  refine tw_guard _ _ ?_ (tw_pure (by rw [Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab]))
  unfold Fold3.passB
  rw [← List.map_append, Lvm6.Ty.PhiQE, Lvm6.Ty.PhiQE, map_tofE2_toE2, map_tofE2_toE2, ← htab, ← htab,
    ← toE2_yOwnF, ← toE2_mul']
  simp only [passFlagB, Bool.and_eq_true, decide_eq_true_eq, FE2.toE2_injective.eq_iff]

end Lvm6.V
