import DPackBMachine
import DPackBOut
import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 3000000
namespace Lvm6.Subfield32.XB.PackB
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static Lvm6.X
def descend (F : FrontA) := Lvm6.Subfield32.Desc.descX6 (Lv F) fin
def filled := XIR.seq fillIRBC (descend FDep)
private theorem fixed_filled : NoLoopT filled := (fixed_iff _).mp (by decide +kernel)
theorem descent_ok : Lvm6.XB.DescOkGB filled where
  wf := (wellFormed_iff _).mp (by decide +kernel)
  noLoopT := fixed_filled
  outs t := outs_zero _ t (by decide +kernel)
  cost t := by
    rw [cost_fixed _ _ fixed_filled]
    decide +kernel
end Lvm6.Subfield32.XB.PackB
