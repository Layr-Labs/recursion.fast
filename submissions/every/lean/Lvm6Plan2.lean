-- M-c7: stage 2's plan and openings below the node chain, so that `P6`, `opensP17` and `physicalPlan` switch in place.
import Lvm6RideSound
import Lvm6QFormat
import Lvm6QLink

/-!
# Stage 2's plan (M-c7)

The child proofs of the stage-2 pipeline have the transcript `itemsOf stage2A` (the rider rounds); their plan is
`planOf P17` with `itsOf P17` read from that schedule. `Lvm6.Node.P6`, `Lvm6.Q.opensP17` (and so
`SmallCaps.physicalPlan`) are these since M-c7; `Lvm6.Node2.plan2`/`opens2` are the same terms.
-/

set_option autoImplicit false

namespace Lvm6.Plan2

/-- Stage 2's items. -/
def its2S : List V.Item := Lvm6.Ride.itemsOf Lvm6.Ride.stage2A

/-- Stage 2's plan items (`itsOf P17` on stage 2's schedule). -/
def itsS : List Lvm6.Q.It := its2S.flatMap (Lvm6.Q.itOfs (Lvm6.Q.lvOf P17))

/-- **Stage 2's plan** (`planOf P17` with `itsS` for `itsOf P17`). -/
def plan2S : List Lvm6.Q.PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen P17⟩ :: (Lvm6.Q.walk (Lvm6.Q.lvOf P17) Lvm6.Q.w06 itsS).1

/-- **Stage 2's openings.** -/
def opens2S : List Lvm6.Q.Open6Q := Lvm6.Q.opens6 (Lvm6.Q.lvOf P17) itsS

end Lvm6.Plan2
