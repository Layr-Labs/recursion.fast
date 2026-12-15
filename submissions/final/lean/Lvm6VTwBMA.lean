-- Multiaffinity of the shape-B phases (`A3b`: `M_32 = 22`, `liftTower`, `4×8` `Ring32`, `Phi_two`, zero `p_B`).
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

theorem isMA_wYB (kc : List E2) : IsMA 21 (SPB.wYB kc) := by
  unfold SPB.wYB
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cInB (kc : List E2) : IsMA 21 (SPB.cInB kc).1 := by
  unfold SPB.cInB
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cMB (kc : List E2) : IsMA 21 (SPB.cMB kc).1 := by
  unfold SPB.cMB
  dsimp only
  exact IsMA.add
    (isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _)
    (isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _)

theorem isMA_cXB0 (kc : List E2) : IsMA 21 (SPB.cXB0 kc).1 := by
  unfold SPB.cXB0
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cXB1 (kc : List E2) : IsMA 21 (SPB.cXB1 kc).1 := by
  unfold SPB.cXB1
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cLinkB (kc : List E2) : IsMA 21 (SPB.cLinkB kc).1 := by
  unfold SPB.cLinkB
  exact ((((isMA_wYB kc).add (isMA_cInB _)).add (isMA_cMB _)).add ((isMA_cXB0 _).smul _)).add ((isMA_cXB1 _).smul _)

theorem spongeBodyB_ma :
    RetAll (fun o : SPB.TreeOut32 ↦ ∀ c ∈ o.claims, c.Multiaffine P17B.M) SPB.spongeBodyB := by
  unfold SPB.spongeBodyB
  refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun kc ↦ ?_) _)
  show ∀ c ∈ (SPB.spSB o kc).claims, c.Multiaffine 22
  intro c hc
  simp only [SPB.spSB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  exact liftTower_multiaffine 21 _ (isMA_cLinkB _).multiaffine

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

/-- **The multiaffinity the fast shape-B opening needs** (on `M_32 = 22` variables). -/
structure MAOKB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 × StackClaim6 => c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
    ProgB.commitB
  sponge : RetAll (fun t : SPB.TreeOut32 => ∀ c ∈ t.claims, c.Multiaffine P17B.M) SPB.spongeBodyB
  typed : ∀ x, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.typedProgB (iB x).Ti0 (iB x).Ti1 (iB x).pwA (iB x).pwB (iB x).acc)
  frob : ∀ sp o, RetAll (fun fb : FrobBundle32 => fb.Multiaffine P17B.M) (ProgB.frobEndB sp o)
  ring : ∀ fb st, fb.Multiaffine P17B.M → (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B fb st)

/-- **`MAOKB` at every instance map**, with the typed claims `claimsOnStackB`. -/
theorem maokB (iB : Hdr → ProgB.InstB) : MAOKB iB (fun x o => PhB.claimsOnStackB (iB x).Ti0 (iB x).Ti1 o) where
  commit := commitB_ma
  sponge := spongeBodyB_ma
  typed := fun x => PhB.typedProgB_ma _ _ _ _ _
  frob := frobEndB_ma
  ring := ringPhaseB_ma P17B

end Lvm6.V
