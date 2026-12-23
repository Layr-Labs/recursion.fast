-- New for every H(0) (Δ5 C1): how the node circuit carries an H(0) Keccak claim (`ClaimCH`), and the one
-- converter `ltToLy` from the leader's carried form after layer 0.
import Lvm6QKLay

/-!
# An H(0) Keccak claim in the circuit

After an H(0) layer the next claim's weights are `Lᵀ(eq(p_hi) ⊗ Y')` (`K.layerTailH`: `p_hi` the six `z` rounds'
point, `Y'` the 25 lane weights `hLaneW …`). The circuit keeps those 6 + 25 cells, as the leader keeps `pos, β`
(`WRep.lt`); `WRep` and the leader's gadgets are unchanged (one carried form per layer kind, no new case split):

* **`ClaimCH`**: value, `μ`, point, `pHi` (6 cells), `Y` (25 cells); **`wOfH M o`** =
  `linearTransposeF (prodWG (eqAtG p_hi) Y)`, the weights the cells stand for (`prodWG (eqAtG p) Y` is
  `outerUGF (eqKernelAF p) Y`, the form `layerTailH` writes, entrywise); **`ClaimRepH M o cl`**: `ClaimRep`'s four
  conjuncts with `wOfH`; **`LyS o`**: the shape `|pHi| = 6`, `|Y| = 25` (the H(0) twin of `LtS`).
* **`ltToLy z one claim gate`**: layer 0 (the leader's `layer6K`, an `lt pos β` claim with 11 position cells) hands
  the H(0) layers `⟨…, pos.take 6, laneWG β (eqTab (pos.drop 6))⟩`, the leader's own factorisation of
  `batchWF pos β` (`batchW_eq`); any other carried form is refused under the gate (`failG`'s assertion).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters (E2)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V

/-- **An H(0) claim in the circuit**: value, `μ`, point, and its weights' factors `p_hi` (6) and `Y'` (25). -/
structure ClaimCH where
  /-- The claimed value. -/
  value : C2
  /-- The 16 instance weights `μ`. -/
  mu : List C2
  /-- The claim's point. -/
  point : List C2
  /-- The `z` rounds' point `p_hi` (6 cells). -/
  pHi : List C2
  /-- The lane weights `Y'` (25 cells). -/
  Y : List C2

/-- **The weights the cells stand for**: `Lᵀ(eq(p_hi) ⊗ Y')` over the 1600 bits. -/
def wOfH (M : Mem) (o : ClaimCH) : List E2 :=
  linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG (o.pHi.map (ev2 M))) (o.Y.map (ev2 M)))

/-- **The cells represent the claim** (value, `μ`, point, weights). -/
def ClaimRepH (M : Mem) (o : ClaimCH) (cl : KClaim E2) : Prop :=
  ev2 M o.value = cl.value ∧ o.mu.map (ev2 M) = cl.mu ∧ o.point.map (ev2 M) = cl.point ∧ wOfH M o = cl.weights

/-- **The H(0) carried shape**: six `z` cells and 25 lane weights. -/
def LyS (o : ClaimCH) : Prop := o.pHi.length = 6 ∧ o.Y.length = 25

/-- **The converter after layer 0**: an `lt pos β` claim with 11 position cells becomes
`⟨…, pos.take 6, laneWG β (eqTab (pos.drop 6))⟩`; any other carried form is refused under the gate. -/
def ltToLy (z one : C2) (claim : ClaimC) (gate : Cell) : BM ClaimCH :=
  match claim.w with
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun Y ↦
        pure ⟨claim.value, claim.mu, claim.point, pos.take 6, Y⟩
    else g2Assert one gate >>= fun _ ↦ pure ⟨claim.value, claim.mu, claim.point, [], []⟩
  | .first _ => g2Assert one gate >>= fun _ ↦ pure ⟨claim.value, claim.mu, claim.point, [], []⟩

end Lvm6.QK
