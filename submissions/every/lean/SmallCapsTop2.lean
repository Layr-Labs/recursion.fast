import SmallCapsComputes2
import Lvm6VGuard6

/-!
# The stage-2 top (M-c8, the last merge)

* `nodeBase2 : NodeBase2` — the node line's `Lvm6.Node.Asm.node6V_base6` at `packed := verifyCompact2`;
  `layeredVSW verifyCompact2 Φ` is `layeredVS2 Φ` by definition (`SmallCapsS2F`).
* `layeredCertifiedOfEden2 (eden : LayeredEdenLaw2)` — the stage-2 certificate with the descent law as its
  single explicit hypothesis (`layeredCertifiedWithEN2 eden nodeBase2`; the agreement of the fast verifier with
  the layered one, `fastVerifier2_on`, is used inside `SmallCapsCert2.nodeFast2`).
-/

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm6 Lvm6.V
open Multiproof.SmallCapsS2 (verifyCompact2)

/-- **The node theorem at the base instance for the stage-2 layered verifier.** -/
theorem nodeBase2 : NodeBase2 := fun h => Lvm6.Node.Asm.node6V_base6 verifyCompact2 h

/-- **The stage-2 certificate, from the descent law** (its only hypothesis). -/
theorem layeredCertifiedOfEden2 (eden : LayeredEdenLaw2) : CertificateR declared6 submissionLayered2 :=
  layeredCertifiedWithEN2 eden nodeBase2

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.nodeBase2
#print axioms Multiproof.SmallCapsX2.layeredCertifiedOfEden2
