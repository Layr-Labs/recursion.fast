-- The H(0) rider schedule: a second parameter set beside today's (`P2`, every layer `K`), with its legality.
import Lvm6RideSound

/-!
# The H(0) parameter set: layer kinds `kdH`, placement `PH`, stage 2 `stage2H`

Today's stage 2 is `stage2A = stage2AK kdK P2`. The H(0) entry's is `stage2H = stage2AK kdH PH`:

* **Layer kinds** `kdH`: layer 0 stays `K` (its last three position rounds are vacuous, so it has eight usable
  host rounds and no H(0) stage); every ordinary layer 1–23 is `H` (six cubic `z` rounds, three quadratic slot
  rounds, the pivot `m₀ m₁`, `β`).
* **Placement** `PH`: the placement the prover can run (its thread rule forbids `spOut` and `spL0` on one round):
  the middle chain `spOut` alone on layer 0's eight rounds; the sponge layers `spL0 … spL5` from layer 1, on the `z`
  rounds h0–5 of every layer and also on the slot rounds h6–8 of layers 17–23 (eighteen cubic rider rounds on
  quadratic slot rounds, each making that round's message cubic); its input end `spEnd` on layer 23 h0–7; zerocheck
  then wiring as second riders from layer 19; the link on layers 1–2. 37 stretches, 26 crossings, 169 hosting rounds.

**Legality** (`PH_schedOK`): `SchedOK kdH PH`, i.e. the soundness check `RideSchedOKK` (covers, bounds at nine
usable rounds per `H` layer, rider degrees, dependencies, host degree per kind and round at most cubic, the rider
ledger with per-kind degrees), every layer's own groups (`layerLedgerOK`, layer 0 `K`), the prover's thread rule
and at most two riders a round. The counts and the format's side conditions are in `Lvm6RideH0PCounts`.
-/

set_option autoImplicit false

namespace Lvm6.Ride

/-- **The H(0) entry's stage 2** (the assembled item list). -/
def stage2H : List Ent := stage2AK kdH PH

/-- Hosting rounds whose own degree is 2 (an `H` slot round) and that carry a cubic rider: their message has three
values. -/
def cubicOnQuad (kd : Nat → LKind) (P : List Stretch) : Nat :=
  ((hostTableK kd P).filter fun x => hDeg (kd x.1) x.2.1 == 2 && hostDegK kd x.1 x.2.1 x.2.2 == 3).length

/-- **The H(0) parameter set is legal**: the soundness check with per-kind degrees and ledger, every layer's own
groups, the thread rule and at most two riders a round. -/
theorem PH_schedOK : SchedOK kdH PH = true := by decide +kernel

/-- Its soundness part alone (the conjunct the rider soundness lemmas use). -/
theorem PH_rideOK : RideSchedOKK kdH PH = true := by
  have h := PH_schedOK
  simp only [SchedOK, Bool.and_eq_true] at h
  exact h.1.1.1

/-- Its thread rule alone. -/
theorem PH_threadOK : threadOK kdH PH = true := by
  have h := PH_schedOK
  simp only [SchedOK, Bool.and_eq_true] at h
  exact h.1.2

/-- **The H(0) placement's shape**: 37 stretches, 26 crossings, 169 hosting rounds, 18 cubic rider rounds on
quadratic slot rounds, the rider ledger `37 + 169` groups. -/
theorem PH_shape : PH.length = 37 ∧ crossings PH = 26 ∧ (hostTableK kdH PH).length = 169 ∧
    cubicOnQuad kdH PH = 18 ∧ (ledgerOfK kdH PH).length = 37 + 169 := by
  decide +kernel

/-- The thread rule is not implied by the dependency rule: `spOut` and `spL0` on the same eight rounds of layer 0
pass `depsOK` (`spL0` has no `after`) and fail `threadOK` (both are thread 1). -/
theorem thread_rule_needed :
    depsOK [⟨.spOut, 0, 0, 8, 0⟩, ⟨.spL0, 0, 0, 8, 0⟩] = true ∧
      threadOK kdH [⟨.spOut, 0, 0, 8, 0⟩, ⟨.spL0, 0, 0, 8, 0⟩] = false := by
  decide +kernel

end Lvm6.Ride
