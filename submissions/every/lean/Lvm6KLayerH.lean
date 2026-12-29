-- New for every H(0) (Δ4): the unpacked H(0) tree layer program (`D = 24, S = 1, packBits = 0`), beside `layer6`.
import Lvm6KLayer
import Lvm6HLane

/-!
# The unpacked H(0) tree layers (`layer6H`)

`layer6H` runs `κ` eq-mode rounds over the row coordinates (`claim.value + iotaST step claim`), six cubic `z`
rounds (`p_hi`), three quadratic slot rounds (`p_L`), `m₀ m₁`, `β`, and produces the next unpacked claim with
`mu = []`, `kappa = 1`, value `v_L + β(m₀ + β(m₁ + eq(p_L, 7)))` and weights `Lᵀ(eq(p_hi) ⊗ Y')`.

`treeLayersH` runs `layer6K 0` (with 3 vacuous rounds), then `layer6H` at steps `1 … 23`.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack Lvm6.H

/-- **The unpacked H(0) layer's end** (`verify_position_h` after the slot rounds, `κ_pack = 1, mu = []`):
`m₀ m₁`, the ground `β`, and the next claim on `Lᵀ(eq(p_hi) ⊗ Y')`. -/
def layerTailH (claim : KClaim E2) (point pHi : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 2 >>= fun m ↦
  e2Sample gC2 >>= fun beta ↦
  let eL := eqKernelAF lv.1
  let eZ := eqKernelAF pHi
  pure ⟨nextValueH lv.2 (m.getD 0 0) (m.getD 1 0) beta eL, [], point,
    linearTransposeF (outerUGF eZ (hLaneW (laneRead eZ claim.weights) eL (m.getD 0 0) (m.getD 1 0) beta 1))⟩

/-- **One unpacked H(0) tree layer** (`D = 24, S = 1, packBits = 0`): `κ` eq-mode rounds from
`claim.value + iotaST step claim`, six cubic `z` rounds, three quadratic slot rounds (`gC2`), `layerTailH`. -/
def layer6H (step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaST step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 6 none) >>= fun zv ↦
  sumcheckE2 gC2 zv.2 3 (List.replicate 3 none) >>= fun lv ↦
  layerTailH claim vp.2 zv.1 lv

/-- **The unpacked H(0) layers** `steps`, in order (each `layer6H`). -/
def layers6H : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6H step claim >>= fun c ↦ layers6H steps c

/-- **The unpacked H(0) tree's 24 layers**: layer 0 with its vacuous rounds (`layer6K 0`), then `layer6H` at steps `1 … 23`. -/
def treeLayersH (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  layer6K 0 claim >>= fun c ↦ layers6H (List.range' 1 23) c

end Lvm6.K
