-- New for every H(0) (Δ6 step 5, route D): the H(0) opening's row slots, read through `physicalWordH`, are its
-- slots, and they are fixed (`rowLayO_physical`, `rowLayO_fixed` at H(0)).
import Lvm6NodeSplitH
import SmallCapsEventsH

/-!
# The H(0) opening's row slots in the physical layout (Δ6)

`Lvm6NodeSplitOpen`'s two kernel facts on the leader's opening (`rowLayO_physical`, `rowLayO_fixed`), at H(0):

* **`rowLayO_physicalH`**: the H(0) opening's row slots `rowLayOH` (`rowLayOAt P17.treePartH`), with their row
  words sent through the H(0) word map (`layerSlotH`, over `physicalWordH`), are its slots `layOH`;
* **`rowLayO_fixedH`**: every phase slot among them has its words fixed by `physicalWordH` (`fixedOpeningH`).

With `openingPow_originalH` and `openingEvents_originalH` (`SmallCapsEventsH`) they move `open_slots_rowH`'s slot
facts from `logicalMemH M` at `rowLayOH` to `M` at `layOH`. Each is one kernel check, as the leader's.
This module imports no leader-instance module (`tools/closure_gate.py --root Lvm6NodeSplitOpenH`).
Controls: `Lvm6ControlsWordMapH`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Split

open Multiproof.SmallCaps

set_option maxRecDepth 25000 in
/-- **The H(0) opening's row slots through the H(0) word map are its slots** (`rowLayO_physical` at H(0)). -/
theorem rowLayO_physicalH : rowLayOH.map layerSlotH = layOH := by
  decide +kernel

set_option maxRecDepth 25000 in
/-- **The H(0) opening's phase slots are fixed by the H(0) word map** (`rowLayO_fixed` at H(0)). -/
theorem rowLayO_fixedH : rowLayOH.all fixedOpeningH = true := by
  decide +kernel

end Lvm6.Node.Split
