-- Wave 1A: family pointers of `famQ6H`.
import Lvm6NodeSlots
import Lvm6NodeDeployH

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.QSig Lvm6.QD Lvm6.Node
open Lvm6.Q (qsig6)

/-- **`node6EH` at the deployed cells** (`n6` over a Wave 1A child). -/
def n6H (lay : Lay) : BM Lvm6.RideH1.Q.RidePreOutC :=
  node6EH (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC

/-- `Q_link` pointer in the Wave 1A circuit. -/
def pLH (lay : Lay) (p : Ptr) : Ptr := p.adv (n6H lay p).2

/-- `Q_sig` pointer in the Wave 1A circuit (after `layerLinkH`). -/
def pSH (lay : Lay) (p : Ptr) : Ptr := (pLH lay p).adv (layerLinkH (pLH lay p)).2

/-- The `σ_leaf` copy pointer in the Wave 1A circuit. -/
def pYH (lay : Lay) (p : Ptr) : Ptr :=
  (pSH lay p).adv ((qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) (pSH lay p)).2

/-- CC pointer in the Wave 1A circuit (after `famRH`). -/
def pCH (lay : Lay) (p : Ptr) : Ptr := (pLH lay p).adv (famRH (pLH lay p)).2

end Lvm6.Node.Dep
