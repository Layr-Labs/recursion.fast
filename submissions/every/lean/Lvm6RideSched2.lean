-- New for M-c3g (C7 stage 2, package 3, E-assembly item 2 (d)): the deployed stage-2 program follows `stage2A`'s
-- schedule at `P17` (the transcript M-c3v's `vS2` reads).
import Lvm6RideChainT

/-!
# The stage-2 schedule of the deployed phases

* **`sched2_items`** (`decide +kernel`): `P17`'s commitment, ring and opening parts around the middle phase's items
  (`stage2A`'s tree part) are `itemsOf stage2A`.
* **`prog6RW_sched2`**: `prog6R (phasesRW inst) P17 vk x` follows `opsOf P17.levs (itemsOf stage2A)`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier RecursionFast

/-- **The stage-2 items at `P17`** are `stage2A`'s. -/
theorem sched2_items :
    Lvm6.P17.commitPart ++ rideItems ++ Lvm6.P17.ringPart ++ Lvm6.P17.openPart = Ride.itemsOf Ride.stage2A := by
  decide +kernel

/-- **The deployed stage-2 program follows `stage2A`'s schedule** at `P17`. -/
theorem prog6RW_sched2 (inst : Lvm6.Hdr → Ty.TyInst6) (vk : RecursionFast.Digest) (x : List UInt8) :
    Lvm6.Follows (Lvm6.prog6R (phasesRW inst) Lvm6.P17 vk x) (opsOf Lvm6.P17.levs (Ride.itemsOf Ride.stage2A)) := by
  have h := Lvm6.prog6R_sched (phasesFollowRW17 inst) vk x
  rwa [Lvm6.schedR_eq, sched2_items] at h

#print axioms sched2_items
#print axioms prog6RW_sched2

end Lvm6.K.RideP
