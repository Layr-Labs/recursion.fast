-- New for every H(0) (Δ5 C1): the stream lanes of the H(0) child's parts (the leader's `Lvm6NodeQ.partLane`
-- over the H(0) plan) and the check that the tree part starts where the leader's does.
import Lvm6NodeQ
import Lvm6P17MemoH

/-!
# The H(0) child's stream lanes

`partLaneH pre` is the leader's `partLane` over the H(0) plan and shape (`eLane6 P6H`, `P17H.levs`). The commit part
precedes the tree part in both schedules and is the same, so the H(0) tree part starts at the leader's lane:
**`aTreeH_eq`** (`aTreeH = aTree`).
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm6.Q (eLane6)

/-- **The stream lane of the first item of the H(0) part after `pre`** (in `sched6H P17H`). -/
def partLaneH (pre : List V.Item) : ℕ :=
  eLane6 (Lvm6.Q.planOfH P17H) (2 + V.queriesOf P17H.levs pre) + 5 + pendL P17H.levs pre 0

/-- The H(0) tree part's first lane. -/
def aTreeH : ℕ := partLaneH P17H.commitPart

/-- **The H(0) tree part starts at the leader's lane.** -/
theorem aTreeH_eq : aTreeH = aTree := by
  unfold aTreeH partLaneH aTree partLane
  rw [Lvm6.planOfH_P17H_eq, P6, Lvm6.planOf_P17_eq]
  decide +kernel

end Lvm6.Node
