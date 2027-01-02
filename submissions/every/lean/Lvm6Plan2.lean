-- M-c7 / Stage 2D: stage 2 EV-HPQ2 + FROB6 plan and openings below the node chain,
-- so that `P6`, `opensP17` and `physicalPlan` switch in place to `planPQ2`.
import Lvm6PQ2Params17

set_option autoImplicit false

namespace Lvm6.Plan2

/-- Stage 2 EV-HPQ2 + FROB6 items (`3,481` queries, `nBlk = 2,965`). -/
def its2S : List V.Item := Lvm6.PQ2Params17.itsPQ2

/-- Stage 2 EV-HPQ2 + FROB6 plan items. -/
def itsS : List Lvm6.Q.It := Lvm6.PQ2Params17.qItsPQ2

/-- **Stage 2 EV-HPQ2 + FROB6 plan** (`planPQ2`, `3,481` entries). -/
def plan2S : List Lvm6.Q.PE6 := Lvm6.PQ2Params17.planPQ2

/-- **Stage 2 EV-HPQ2 + FROB6 openings.** -/
def opens2S : List Lvm6.Q.Open6Q := Lvm6.Q.opens6 Lvm6.PQ2Params17.lvPQ2 itsS

end Lvm6.Plan2
