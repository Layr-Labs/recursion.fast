-- New for every H(0) (Δ6 pilot, route D): the site checks of `SmallCapsSiteChecks` and `opening_bounds`
-- (`SmallCapsSites`) over the H(0) signed plan and openings.
import SmallCapsLayerStaticH
import SmallCapsSites

/-!
# The H(0) site checks

`SmallCapsSiteChecks` (`lanesChecked`, `kindsChecked`, `coverageChecked`) and `SmallCapsSites.opening_bounds`, each
the same kernel check over `signedPlanH` (3,294 entries) and `opensTabP17H`. The check functions `checkLanes`,
`checkKinds`, `openWidths` are the leader's (generic in the plan and the opening). Controls: `Lvm6ControlsMapH`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

/-- **The H(0) openings' lanes are layer-major in the signed plan** (`lanesChecked` at H(0)). -/
theorem lanesCheckedH : opensTabP17H.all (checkLanes signedPlanH) = true := by
  decide +kernel

/-- **The H(0) openings' entries are the layer-major opening entries** (`kindsChecked` at H(0)). -/
theorem kindsCheckedH : opensTabP17H.all (checkKinds signedPlanH) = true := by
  decide +kernel

/-- **Every opening entry of the H(0) signed plan lies in an H(0) opening** (`coverageChecked` at H(0)). -/
theorem coverageCheckedH :
    signedPlanH.zipIdx.all (fun (e, i) => !e.k.isOpen ||
      opensTabP17H.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true := by
  decide +kernel

/-- **The H(0) openings fit the H(0) signed plan** (`opening_bounds` at H(0)). -/
theorem opening_boundsH : opensTabP17H.all (fun o =>
    decide (1 ≤ o.i0 ∧ o.i0 + openWidths o ≤ signedPlanH.length)) = true := by
  decide +kernel

end Multiproof.SmallCaps
