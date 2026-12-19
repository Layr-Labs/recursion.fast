-- New for every H(0) (Δ4): the H(0) tree layer program (DESIGN-H0-every §2, §5.1), beside `layer6Sh`.
import Lvm6KLayer
import Lvm6HLane

/-!
# The H(0) tree layers (`layer6ShH`)

`layer6ShH sh` is `layer6Sh sh` with the H(0) position stage in place of the eleven position rounds and the tail
`layerTailE2N`: six cubic rounds over `z` (`p_hi`), three quadratic rounds over the slot bits (`p_L`), the scalars
`m₀ m₁`, the ground challenge `β`, and the next claim with value `v_L + β(m₀ + β(m₁ + eq(p_L, 7)))` and weights
`Lᵀ(eq(p_hi) ⊗ Y')`, `Y' = hLaneW W' eq(p_L) m₀ m₁ β κ`, `W'` the readout of the claim's weights at `eq(p_hi)`.
The layer has no check of its own (the next layer's product check or the tree end tests the claim); the product
check, `s` and the pack rounds are `layer6Sh`'s. This is `crates/verifier/src/keccak.rs` `verify_layer` with
`Position::H` (`verify_position_h`).

`layers6H κ` is the tree's layers in the H(0) format: layer 0 is `layer6K` (unchanged), layers `1 … 23` are
`layer6H`. The leader's `layers6` stays; the H(0) program replaces it once its specification is proved (Δ6).
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack Lvm6.H

/-- **The H(0) layer's end** (`verify_position_h` after the slot rounds): `m₀ m₁`, the ground `β`, and the next
claim on `Lᵀ(eq(p_hi) ⊗ Y')`. `pHi` is the `z` rounds' point, `lv` the slot rounds' point and value. -/
def layerTailH (claim : KClaim E2) (s : E2) (point pHi : List E2) (lv : List E2 × E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads 2 >>= fun m ↦
  e2Sample gC2 >>= fun beta ↦
  let eL := eqKernelAF lv.1
  let eZ := eqKernelAF pHi
  pure ⟨nextValueH lv.2 (m.getD 0 0) (m.getD 1 0) beta eL, instWeightsF s, point,
    linearTransposeF (outerUGF eZ (hLaneW (laneRead eZ claim.weights) eL (m.getD 0 0) (m.getD 1 0) beta
      (sumF (instWeightsF s))))⟩

/-- **One H(0) tree layer at the GKR shape `sh`** (DESIGN-H0-every §2): `layer6Sh`'s product check, `s` and pack
rounds; six cubic `z` rounds; three quadratic slot rounds (`gC2`); `layerTailH`. -/
def layer6ShH (sh : Shape) (logSteps step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 6 none) >>= fun zv ↦
  sumcheckE2 gC2 zv.2 3 (List.replicate 3 none) >>= fun lv ↦
  layerTailH claim s vp.2 zv.1 lv

/-- The H(0) layer at the tree's shape (`Shape.tape`). -/
def layer6H (κ step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) := layer6ShH Shape.tape κ step claim

/-- **The H(0) layers** `steps`, in order (each `layer6H`). -/
def layers6H (κ : ℕ) : List ℕ → KClaim E2 → VerifierProgram (KClaim E2)
  | [], claim => pure claim
  | step :: steps, claim => layer6H κ step claim >>= fun c ↦ layers6H κ steps c

/-- **The H(0) tree's 24 layers**: layer 0 with its vacuous rounds (`layer6K`), then `layer6H` at steps `1 … 23`. -/
def treeLayersH (κ : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  layer6K κ 0 claim >>= fun c ↦ layers6H κ (List.range' 1 23) c

end Lvm6.K
