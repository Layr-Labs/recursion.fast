-- Fast computable twin of the direct accumulator check `Lvm6Fold3.accProgB` (zero `p_B`, zero `vs`/`κ`):
-- checks `ev0(a) = y_A`.
import Lvm6VTwTTy
import Lvm6Fold3

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **Fast `Fold3.accProgB`** (zero `p_B`, zero `vs`/`κ`): checks `ev0(a) = y_A`. -/
def fAccProgB (ev0 : List FE2 → FE2) (yA : FE2) (a : List FE2) : VF Unit :=
  VF.guard (decide (ev0 a = yA)) (VF.pure ())

theorem tw_accProgB {Q0 : Program} {lay0 : Lay} {ev0 : List FE2 → FE2} (htab0 : PhiOk ev0 Q0 lay0)
    (yA : FE2) (a : List FE2) :
    TwinF id (Fold3.accProgB Q0 lay0 (FE2.toE2 yA) (a.map FE2.toE2)) (fAccProgB ev0 yA a) := by
  unfold Fold3.accProgB fAccProgB
  refine tw_guard _ _ ?_ (tw_pure rfl)
  rw [Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab0]
  exact toE2_eq_iff _ _

end Lvm6.V
