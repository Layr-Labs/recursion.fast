-- New for M-f4c (fold F4, step 2): the side conditions of the node's tree gadget by kind at the new schedule
-- (`kdH`, `PH`).
import Lvm6QRideTopK
import Lvm6RideH0P

/-!
# The node's tree gadget at `kdH`, `PH`: side conditions

* `kindsOk_kdH`: no `K` layer after an `H` layer (layer 0 is `K`, layers 1–23 `H`).
* `cnt_kdH`: every host round of an `H` layer reads 3 or 4 coefficients (`roundsGN_runs`'s hypothesis).
-/

set_option autoImplicit false

namespace Lvm6.QR

/-- `KindsOk` as a test. -/
def kindsB (kd : ℕ → Ride.LKind) : List ℕ → Bool
  | [] => true
  | L :: Ls => (kd L != .H || Ls.all fun L' ↦ kd L' == .H) && kindsB kd Ls

theorem kindsOk_of_B (kd : ℕ → Ride.LKind) : ∀ Ls : List ℕ, kindsB kd Ls = true → KindsOk kd Ls
  | [], _ => trivial
  | L :: Ls, h => by
    simp only [kindsB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      beq_iff_eq] at h
    refine ⟨fun hL L' hL' ↦ ?_, kindsOk_of_B kd Ls h.2⟩
    rcases h.1 with h1 | h1
    · exact absurd hL h1
    · exact h1 L' hL'

theorem kindsOk_kdH : KindsOk Ride.kdH (List.range 24) := kindsOk_of_B _ _ (by decide)

theorem cnt_kdH : ∀ L ∈ List.range 24, Ride.kdH L = .H → ∀ h ∈ List.range 9,
    Lvm6.K.RideP.cntR Ride.kdH Ride.PH L h = 3 ∨ Lvm6.K.RideP.cntR Ride.kdH Ride.PH L h = 4 := by
  decide

end Lvm6.QR

#print axioms Lvm6.QR.kindsOk_kdH
#print axioms Lvm6.QR.cnt_kdH
