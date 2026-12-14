import Subfield32Desc
import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 5500000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static
/-- Check the five closed facts together so the kernel can reuse the expanded decoder. -/
theorem descent_checked :
    wellFormed Desc.descBcC = true ∧ fixed Desc.descBcC = true ∧
    Lvm6.FD.hasOutF Desc.descBcC = false ∧ cost Desc.descBcC 0 ≤ 2 ^ 48 - 2 ^ 44 ∧
    sizeIR (decBOfC frontAllBC Desc.descBcC) ≤ 784000 := by decide +kernel

theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := (wellFormed_iff _).mp descent_checked.1
  noLoopT := (fixed_iff _).mp descent_checked.2.1
  outs t := outs_zero _ t descent_checked.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp descent_checked.2.1)]
    exact descent_checked.2.2.2.1

end Lvm6.Subfield32
