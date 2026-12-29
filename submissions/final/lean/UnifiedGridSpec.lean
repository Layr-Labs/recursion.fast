import SparsePack010

namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable (x : Hdr) (s : Stack) (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low)

def accumulator (sp : KClaim E2 × KClaim E2) (o : Wire.Result) :
    Spec (PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn)
      (fun _ => ¬ (o.valid (publicWords x) s ∧ claims s sp ∧ matrix x))
      (fun _ _ => ¬ (o.valid (publicWords x) s ∧ claims s sp)) Params17BS.εIB_enn 0 0 :=
  (PhB.accSpecBoth (εmax := Params17BS.εIB_enn) (fun _ => ¬ (o.valid (publicWords x) s ∧ claims s sp))).mono
    (fun _ hp => or_iff_not_imp_left.mpr fun h h' => hp ⟨h'.1,h'.2,not_not.mp h⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Unified.Terminal.Grid
