-- New for every H(0) (Δ5 C4). The deployed H(0) circuit's family pointers (`Lvm6NodeSlots`' `n6`, `pL`, `pS`, `pY`,
-- `pC` over C3's `node6EH`, `tiOfH`, `pubCOfH`, `layerLinkH`, `famRH`). Additive: no existing definition changes.
import Lvm6NodeSlots
import Lvm6NodeDeployH

/-!
# The H(0) circuit's family pointers (DESIGN-D5 §1.5)

`famQ6H lay` runs `node6EH` at the deployed cells, then `famRH` (`Q_link` over the H(0) child, `Q_sig`, the
`σ_leaf` copy), then CC. These are the pointers at which each family starts, as in the leader's `Lvm6NodeSlots`:
* **`n6H lay`**: `node6EH` at the deployed cells (`tiOfH lay`, `pubCOfH lay`).
* **`pLH`**: `Q_link`'s pointer (`layerLinkH`); **`pSH`**: `Q_sig`'s; **`pYH`**: the `σ_leaf` copy's;
  **`pCH`**: CC's.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.QSig Lvm6.QD Lvm6.Node
open Lvm6.Q (qsig6)

/-- **`node6EH` at the deployed cells** (`n6` over an H(0) child). -/
def n6H (lay : Lay) : BM NodeOutE := node6EH (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC

/-- `Q_link`'s pointer in the H(0) circuit. -/
def pLH (lay : Lay) (p : Ptr) : Ptr := p.adv (n6H lay p).2

/-- `Q_sig`'s pointer in the H(0) circuit (after `layerLinkH`). -/
def pSH (lay : Lay) (p : Ptr) : Ptr := (pLH lay p).adv (layerLinkH (pLH lay p)).2

/-- The `σ_leaf` copy's pointer in the H(0) circuit. -/
def pYH (lay : Lay) (p : Ptr) : Ptr :=
  (pSH lay p).adv ((qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) (pSH lay p)).2

/-- CC's pointer in the H(0) circuit (after `famRH`). -/
def pCH (lay : Lay) (p : Ptr) : Ptr := (pLH lay p).adv (famRH (pLH lay p)).2

end Lvm6.Node.Dep
