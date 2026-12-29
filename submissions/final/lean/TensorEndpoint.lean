import TensorValid

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section

/-- Only the linear opening equations are premises here. No assumption
    about consistency of the multiplication rows is needed. -/
theorem arbitrary_endpoint (z : Nat → K) (x b d s : List E2)
    (hx : x.length = 23) (hs : s.length = 21) (F : List E2 → E2)
    (y last : E2) (groups : List E2)
    (agrees : groups = values z leftBlocks b x ++ values z rightBlocks d s)
    (lastEq : last = groups.prod * F (x++s) +
      (factor (bitsF 0 23) b x * factor (bitsF 0 21) d s) * y) :
    last = mixed 21 (masks z rightBlocks) d
      (fun t => tensor (masks z leftBlocks) b x * F (x++t))
      (factor (bitsF 0 23) b x * y) s := by
  rw [lastEq,agrees,List.prod_append,values_eq z leftBlocks b x (hx.trans phase_sizes.1.symm),
    values_eq z rightBlocks d s (hs.trans phase_sizes.2.symm),mixed]
  ring

end
end Packed674.Columns14.Internal.Algebra
