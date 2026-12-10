-- Compact Shape-B v2: decided facts of the extractor's message and fill tables on the v2 layout (beside the verifier
-- in the build: they need the shape-B tables and the layout data only).
import CompactB2Data
import Lvm6XBFront
import Lvm6XBFill
import Lvm6XBHist

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lvm6.CompactB2

open RecursionFast Lvm Lvm6 Lvm6.XB

theorem msgsB_inRegion : msgsB.all (fun m => ePart m == 0 || inRegion82 m.1 (ePart m)) = true := by
  unfold msgsB
  decide +kernel

theorem fillReqs_inRegion :
    reqsB.all (fun r =>
      match XB.srcsB.getD r.1 default with
      | .rd off w => inRegion82 off w && (mapRawOff2 (off + 8) == mapRawOff2 off + 8)
      | _ => true) = true := by
  decide +kernel

end Lvm6.CompactB2
