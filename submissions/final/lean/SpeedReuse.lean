import SpeedBank
import SpeedCarry

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false
set_option maxHeartbeats 650000

-- Keep the two endpoint tables as arguments. Capturing their construction
-- in the padding lambda would rebuild both for each of the four reads.
def fromEndpoint (e : Endpoint) : CarryRow :=
  let t := e.point.take 7
  ⟨e.point,e.digit,e.page,prepareGather 16 e.page,(eqTable (t.take 4)).read,
    (eqTable (t.drop 4)).read,(eqTable (t.drop 3)).read,
    (padWords (fun i => m2B (e.digit i) (e.page (i/128)))).read⟩

def reuse (t : Ready) : Built (Fin 32 → CarryRow) :=
  let a := Array.ofFn fun k : Fin 32 =>
    fromEndpoint (t.rows[k.val]'(by rw [t.size]; exact k.isLt)).2.bottom
  ⟨fun k => a[k.val]'(by rw [show a.size = 32 from Array.size_ofFn ..]; exact k.isLt)⟩

theorem reuse_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (weights : Fin 32 → FE2) (cols : LaneColumns) :
    (reuse (fastBuild sp o μ weights cols)).read =
    (carryRows (fastBuild sp o μ weights cols)).read := by
  funext k
  rw [carryRows_eq]
  have he (r : List FE2) : fromEndpoint (endpoint false r) = carryRow (endpoint false r).point := by rfl
  simp only [reuse,fastBuild,Array.getElem_ofFn,he]

end Packed674.Columns14.Internal
