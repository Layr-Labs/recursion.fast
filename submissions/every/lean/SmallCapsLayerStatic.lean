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

noncomputable def signedPlan : List PE6 := signedFrom 0 Plan2.planP2 Plan2.opensTab2

def physicalPlan : List PE6 := signedFrom 0 Plan2.plan2S opensP17

theorem physicalPlan_eq : physicalPlan = signedPlan := by
  rw [physicalPlan, signedPlan, Plan2.plan2S_eq, opensP17_eq]


-- M-hr: signedGeometry, signedCount in one kernel evaluation (shared tables evaluated once); each is a projection.
theorem signedStatic_checks :
    (signedPlan.length = 3217) ∧
    (hashedLen6 signedPlan = 392208) := by
  decide +kernel

theorem signedCount : signedPlan.length = 3217 :=
  signedStatic_checks.1

theorem signedGeometry : hashedLen6 signedPlan = 392208 :=
  signedStatic_checks.2

theorem signedWords : Lvm.KSponge.nBlk (hashedLen6 signedPlan) = 2884 := by
  rw [signedGeometry]
  decide +kernel

theorem signedStream : streamOkL6 signedPlan = true := by
  rw [streamOkL6_eq_F]
  decide +kernel

noncomputable def openMetadata : List (Nat × Nat × Nat) :=
  Plan2.opensTab2.map fun o => (eLane6 signedPlan o.i0, o.t * 13, o.path)


theorem signedQOk : qOkS6 signedPlan Plan2.opensTab2 16 6 11 = true := by
  rw [qOkS6_eq_F]
  decide +kernel

end Multiproof.SmallCaps
