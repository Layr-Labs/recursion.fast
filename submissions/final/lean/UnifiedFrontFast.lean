import SparsePack016
import Lvm6VBRing

namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

def adjusted (top : Bool) (c : KClaimF) := c.value - paddingF top c

theorem adjusted_dec (top : Bool) (c : KClaimF) :
    (adjusted top c).toE2 = Batch.target top c.dec := by
  rw [adjusted, toE2_sub', paddingF_dec]
  rfl

def bundleF (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      adjusted false sp.1 + μ * adjusted true sp.2 + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k => ⟨fun pt =>
    physicalF false sp.1 k pt + invFrobFE2 k.1 μ * physicalF true sp.2 k pt +
      invFrobFE2 k.1 (μ * μ) * planeF o.ry k pt, tK k⟩⟩

end Packed674.Unified.Terminal.Grid
