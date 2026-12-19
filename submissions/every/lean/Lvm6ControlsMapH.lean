-- New for every H(0) (Δ6 pilot, route D): controls of `SmallCapsSiteChecksH` and `SmallCapsMapH`.
import SmallCapsMapH

/-!
# Controls of the H(0) site checks and schedule map

* `referenceIndicesH` (the one new definition): positive `referencesCheckedH` (every H(0) plan entry passes);
  negative `referencesH_leaderPlan` (the leader's plan fails it) and `references_leader_onH` (the leader's check
  fails on the H(0) plan), so neither check is the other.
* `signedScheduleMapH`: positive is the theorem itself; negative `kinds_leaderOpens_onH` (the leader's openings do
  not fit the H(0) signed plan) and `rawCountH_ne` (the H(0) plan is not the leader's length).
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

/-- **Negative** (`referenceIndicesH`): the leader's plan fails the H(0) reference check. -/
theorem referencesH_leaderPlan : planP17.zipIdx.all referenceIndicesH = false := by
  decide +kernel

/-- **Negative** (`referenceIndices`): the leader's reference check fails on the H(0) plan. -/
theorem references_leader_onH : planP17H.zipIdx.all referenceIndices = false := by
  decide +kernel

/-- **Negative** (`kindsCheckedH`): the leader's openings do not fit the H(0) signed plan. -/
theorem kinds_leaderOpens_onH : opensTabP17.all (checkKinds signedPlanH) = false := by
  decide +kernel

/-- **Negative** (`rawCountH`): the H(0) plan has fewer entries than the leader's. -/
theorem rawCountH_ne : planP17H.length ≠ planP17.length := by
  rw [rawCountH, rawCount]
  decide

end Multiproof.SmallCaps
