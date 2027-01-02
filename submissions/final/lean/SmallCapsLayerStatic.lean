-- Modified by the submitting authors to reuse checked SmallCaps static plan facts.
import Lvm6QLinkP17
import Lvm6QKWire
import MultiproofPlan

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

-- The original plan remains row-major for the mathematical WHIR verifier.
-- This derived plan describes the signed trace as it is read by the circuit.
def signedFrom (start : Nat) (remaining : List PE6) : List Open6Q → List PE6
  | [] => remaining
  | o :: rest =>
    let count := (1 + o.path) * o.t
    let gap := o.i0 - start
    remaining.take gap ++ openingLayerEntries o ++
      signedFrom (o.i0 + count) (remaining.drop (gap + count)) rest

noncomputable def signedPlan : List PE6 := signedFrom 0 planP17 opensTabP17

def physicalPlan : List PE6 := signedFrom 0 (planOf P17) opensP17

theorem physicalPlan_eq : physicalPlan = signedPlan := by
  rw [physicalPlan, signedPlan, planOf_P17_eq, opensP17_eq]


set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem signedPlanChecks :
    (signedPlan.length = 3107) ∧
    (hashedLen6 signedPlan = 411976) ∧
    (streamOkL6 signedPlan = true) ∧
    (qOkS6 signedPlan opensTabP17 16 6 11 = true) := by
  rw [streamOkL6_eq_F, qOkS6_eq_F]
  decide +kernel

theorem signedCount : signedPlan.length = 3107 := signedPlanChecks.1

theorem signedGeometry : hashedLen6 signedPlan = 411976 := signedPlanChecks.2.1

theorem signedWords : Lvm.KSponge.nBlk (hashedLen6 signedPlan) = 3030 := by
  rw [signedGeometry]
  decide +kernel

theorem signedStream : streamOkL6 signedPlan = true := signedPlanChecks.2.2.1

noncomputable def openMetadata : List (Nat × Nat × Nat) :=
  opensTabP17.map fun o => (eLane6 signedPlan o.i0, o.t * 13, o.path)


theorem signedQOk : qOkS6 signedPlan opensTabP17 16 6 11 = true := signedPlanChecks.2.2.2

end Multiproof.SmallCaps
