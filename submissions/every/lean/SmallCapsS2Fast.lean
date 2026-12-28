-- New for M-c7e (C7 stage 2, final assembly item C, DESIGN layer 5): the deployed stage-2 fast verifier and its
-- agreement with the layered verifier (`fastVerifier`/`fastDecision_eq`/`fastVerifier_on`'s copies at stage 2).
import SmallCapsS2F
import Lvm6VTwFR
import SmallCapsFastReader
import Lvm6CertMA
import Lvm6VTwFRX

/-!
# The deployed stage-2 verifier

* **`fastDecision2 h`** = `FRX (inst6F base6 h) (fun _ ↦ phiFast6) vS2 P17` (M-c9: `FR` with the factored region
  claims, `FRX_eq`): the fast decision of the stage-2 program (`fRideProgS`, the ring and the opening on the `B` variants).
* **`fastVerifier2`**: under the start-up guard `guard6`, `runSmallCaps2F (fastDecision2 h)`; otherwise reject.
* **`fastDecision2_eq h vk`**: `fastDecision2 h = F6RT (fun _ ↦ vS2) (phasesRW (inst6 base6 h)) P17 vk`.
* **`fastVerifier2_on h`**: `fastVerifier2 = layeredVS2 (phasesRW (inst6 base6 h))`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCapsS2

open Multiproof.SmallCaps Multiproof.SmallCaps2
open RecursionFast Lvm6 Lvm6.V Lvm6.Cert

/-- **The fast stage-2 decision** at the guard's instance. -/
def fastDecision2 (h : guard6 = true) : ByteArray → List NV → Bool :=
  FRX (inst6F base6 h) (fun _ => phiFast6) vS2 P17

/-- **The deployed stage-2 verifier.** -/
def fastVerifier2 : Lvm.T.SProg := fun vk c p =>
  if h : guard6 = true then runSmallCaps2F (fastDecision2 h) vk c p
  else .ret false

theorem fastDecision2_eq (h : guard6 = true) (vk : Digest) :
    fastDecision2 h = F6RT (fun _ ↦ vS2) (K.RideP.phasesRW (inst6 base6 h)) P17 vk := by
  unfold fastDecision2
  rw [FRX_eq (inst6F base6 h) (fun _ => (staticOk6_ok h).regs)]
  rw [inst6F_eq base6 (show staticOk6 base6 = true from h)]
  funext π acc
  refine FR_eq (inst6 base6 h) (fun _ => phiFast6) (fun _ => (staticOk6_ok h).tyLay) (fun _ => ?_) vS2 P17 rfl
    openKey_P17 vk π acc
  rw [phiFast6_eq]
  exact phiChk_ok (staticOk6_ok h).lay (staticOk6_ok h).phi

/-- **The deployed stage-2 verifier is the layered verifier** at the guard's phases. -/
theorem fastVerifier2_on (h : guard6 = true) :
    fastVerifier2 = layeredVS2 (K.RideP.phasesRW (inst6 base6 h)) := by
  funext vk c p
  rw [layeredVS2_eq, ← fastDecision2_eq h vk]
  simp only [fastVerifier2, dif_pos h]

end Multiproof.SmallCapsS2

#print axioms Multiproof.SmallCapsS2.fastVerifier2_on
