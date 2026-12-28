-- New for every H(0) (Δ6): `nodeStaticG`, moved verbatim from `Lvm6NodeDeploy`
-- to a module without leader data (it imports only the plan and opening types), with its docstring added.
import Lvm6QLink

set_option autoImplicit false

namespace Lvm6.Node.Dep

/-- **The node's static Booleans over a plan `P` and openings `O`** (`PlanFacts.static`): every opening has
positions per draw (`0 < per`) and every grind of the plan is at most 64 bits. At the leader `nodeStaticB`
(`nodeStaticG_lit`), at H(0) `nodeStaticBH`. -/
def nodeStaticG (P : List Lvm6.Q.PE6) (O : List Lvm6.Q.Open6Q) : Bool :=
  O.all (fun o ↦ decide (0 < o.per)) &&
    P.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

end Lvm6.Node.Dep
