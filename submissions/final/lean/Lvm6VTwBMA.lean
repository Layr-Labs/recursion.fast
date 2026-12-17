-- Multiaffinity of the Step-16 `1-SP` phases (`M_32 = 21`, `liftTower`, `4×8` `Ring32`, `SP-NO-SEG0`, `Φ_both`).
import Lvm6VBRing
import Lvm6PhBClaims
import Lvm6PhBSpecTyF
import Lvm6CertMA
import Lvm6MultiaffSponge

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring Lvm6.Tower32

theorem commitB_ma :
    RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
      ProgB.commitB := by
  unfold ProgB.commitB
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine P17B.M (z.take P17B.M) y, eqClaim_multiaffine P17B.M (z.drop P17B.M) y'⟩

theorem ringPhaseB_ma (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6)
    (hfb : fb.Multiaffine sh.M) (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ProgB.ringPhaseB sh fb st) := by
  have hst' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc => (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ProgB.ringPhaseB
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    unfold ProgB.ringBodyB
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun cs => ?_) _
    refine RetAll.bind ?_
    unfold VerifierProgram.require
    split
    · exact (multiaffine_iff_mle sh.M _).mpr (claimOfBH_mleV sh.M fb st (ProgB.ringOutB1 cs) hfb hst')
    · trivial
  · trivial

end Lvm6

namespace Lvm6.V

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Tower32

/-- **The multiaffinity the fast Step-16 `1-SP` opening needs** (on `M_32 = 21` variables, zero `spLink`!). -/
structure MAOKB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 × StackClaim6 => c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
    ProgB.commitB
  typed : ∀ x, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.typedProgB (iB x).Ti0 (iB x).Ti1 (iB x).pwA (iB x).pwB (iB x).acc)
  frob : ∀ sp o, RetAll (fun fb : FrobBundle32 => fb.Multiaffine P17B.M) (ProgB.frobEndB sp o)
  ring : ∀ fb st, fb.Multiaffine P17B.M → (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B fb st)

/-- **`MAOKB` at every instance map**, with the typed claims `claimsOnStackB`. -/
theorem maokB (iB : Hdr → ProgB.InstB) : MAOKB iB (fun x o => PhB.claimsOnStackB (iB x).Ti0 (iB x).Ti1 o) where
  commit := commitB_ma
  typed := fun x => PhB.typedProgB_ma _ _ _ _ _
  frob := frobEndB_ma
  ring := ringPhaseB_ma P17B

end Lvm6.V
