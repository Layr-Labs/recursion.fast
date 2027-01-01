-- Wave 1A (RideH1 + FROB6 + P17 WHIR): stream lanes of the Wave 1A child parts.
import Lvm6NodeQ
import Lvm6P17MemoH
import Lvm6QRideH1

set_option autoImplicit false

namespace Lvm6.Node

open Lvm6.Q (eLane6)

/-- **The stream lane of the first item of the Wave 1A part after `pre`** (in `sched6H P17H`). -/
def partLaneH (pre : List V.Item) : ℕ :=
  eLane6 (Lvm6.Q.planOfH P17H) (2 + V.queriesOf P17H.levs pre) + 5 + pendL P17H.levs pre 0

/-- The Wave 1A ridden middle phase first lane (starts right after `commitPart`). -/
def aTreeH : ℕ := partLaneH P17H.commitPart

/-- **The Wave 1A middle phase starts at the same lane as `aTree`.** -/
theorem aTreeH_eq : aTreeH = aTree := by
  unfold aTreeH partLaneH aTree partLane
  rw [Lvm6.planOfH_P17H_eq, P6, Lvm6.planOf_P17_eq]
  decide +kernel

/-- The `FROB6` end phase first lane (`frobEndItems`, right after `preFrobItems`). -/
def aFrobH : ℕ := partLaneH (P17H.commitPart ++ Lvm6.RideH1.Q.preFrobItems)

/-- **`aFrobH` is `layEnd preFrobItems aTreeH`.** -/
theorem aFrobH_eq : aFrobH = Lvm6.QK.layEnd Lvm6.RideH1.Q.preFrobItems aTreeH := by
  unfold aFrobH aTreeH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

/-- The `batchOnly6S` first lane (`[.B, .G P17.gRing]`, right after `midItemsH1`). -/
def aBatchH : ℕ := partLaneH (P17H.commitPart ++ Lvm6.RideH1.midItemsH1)

/-- **`aBatchH` is `aFrobH + 82`.** -/
theorem aBatchH_eq : aBatchH = aFrobH + 82 := by
  unfold aBatchH aFrobH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

/-- The WHIR opening phase first lane (right after `batchOnly6S`). -/
def aWhirH : ℕ := partLaneH (P17H.commitPart ++ Lvm6.RideH1.midItemsH1 ++ [.B, .G P17.gRing])

/-- **`aWhirH` is `aFrobH + 101`.** -/
theorem aWhirH_eq : aWhirH = aFrobH + 101 := by
  unfold aWhirH aFrobH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

end Lvm6.Node
