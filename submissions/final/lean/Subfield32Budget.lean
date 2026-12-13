import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 2000000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static
theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := (wellFormed_iff _).mp (by decide +kernel)
  noLoopT := (fixed_iff _).mp (by decide +kernel)
  outs t := outs_zero _ t (by decide +kernel)
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp (by decide +kernel))]
    decide +kernel

end Lvm6.Subfield32
