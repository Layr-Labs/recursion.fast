-- Computable twin of the direct shape-B accumulator check `Lvm6Fold3.accProgB` (zero `κ`, zero `vs`).
import Lvm6VTwTTy
import Lvm6Fold3

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **Fast `Fold3.accProgB`**: checks `ev a = yA` and returns `ev pB`. -/
def fAccProgB (ev : List FE2 → FE2) (yA : FE2) (a pB : List FE2) : VF FE2 :=
  VF.guard (decide (ev a = yA)) (VF.pure (ev pB))

theorem tw_accProgB {Q : Program} {lay : Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay)
    (yA : FE2) (a pB : List FE2) :
    TwinF FE2.toE2 (Fold3.accProgB Q lay (FE2.toE2 yA) (a.map FE2.toE2) (pB.map FE2.toE2))
      (fAccProgB ev yA a pB) := by
  unfold Fold3.accProgB fAccProgB
  refine tw_guard _ _ ?_ (tw_pure (by rw [Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab]))
  rw [Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab]
  simp only [decide_eq_true_eq, FE2.toE2_injective.eq_iff]

end Lvm6.V
