-- Shape B (`M = 22`, `CONV-CROWN-24`): the shape-B descent closed (`descBc`, `descOkGBc`,
-- `sizeIR_descB_FDep`, `sizeIR_descBc`). Semantic bridge lives in `Subfield32GlueXBClose`.
import Lvm6XBFill

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X

/-! ## The descent (`CONV-CROWN-24`) -/

/-- **The shape-B descent**: the fill block, the three levels, the level-0 map (58 half-slots). -/
def descBc : XIR := .seq fillIRB (descB FDep)

/-- **The shape-B descent meets `DescOkGB`.** -/
theorem descOkGBc : DescOkGB descBc := by
  have hp : PartOk fillIRB 12520 := by
    have hl := fill_okB.2.2.2.2.2.2
    unfold fillIRB
    generalize fillTabB = tab at hl ⊢
    have h := partOk_cpsIR tab
    rw [hl] at h
    exact h
  exact descOkGB FDep hp (by norm_num)

/-- The shape-B levels and map's statements (`~204,000 ≤ 250,000`, kernel evaluation). -/
theorem sizeIR_descB_FDep : sizeIR (descB FDep) ≤ 250000 := by decide +kernel

/-- **The shape-B descent fits `300,000` statements.** -/
theorem sizeIR_descBc : sizeIR descBc ≤ 300000 := by
  have h1 := sizeIR_fillIRB
  have h2 := sizeIR_descB_FDep
  rw [descBc, sizeIR_seq]
  generalize sizeIR fillIRB = a at h1 ⊢
  generalize sizeIR (descB FDep) = b at h2 ⊢
  omega

end Lvm6.XB
