-- Multiaffinity of the shape-B phases (`MAOKB`, `M = 22`, zero Hotwire, 1 ring-switch map).
import Lvm6VBRing
import Lvm6PhBClaims
import Lvm6PhBSpecTyF
import Lvm6CertMA
import Lvm6MultiaffSponge

/-!
# The multiaffinity of the shape-B phases (`MAOKB`)

* `MAOKB iB tyC`
* `commitB_ma`, `spongeBodyB_ma`, `ringPhaseB_ma` (the typed phase's is `PhB.typedProgB_ma`).
* **`maokB iB : MAOKB iB (fun x o ↦ claimsOnStackB (iB x).Ti o)`**.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring

theorem commitB_ma :
    RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
      ProgB.commitB := by
  unfold ProgB.commitB
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine P17B.M (z.take P17B.M) y, eqClaim_multiaffine P17B.M (z.drop P17B.M) y'⟩

theorem isMA_wYB (kc : List E2) : IsMA P17B.M (SPB.wYB kc) := by
  unfold SPB.wYB
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cInB (lk : SP.LinkOut) : IsMA P17B.M (SPB.cInB lk).1 := by
  unfold SPB.cInB
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cMB (lk : SP.LinkOut) : IsMA P17B.M (SPB.cMB lk).1 := by
  unfold SPB.cMB
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cXB (lk : SP.LinkOut) : IsMA P17B.M (SPB.cXB lk).1 := by
  unfold SPB.cXB
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cLinkB (kc : List E2) : IsMA P17B.M (SPB.cLinkB kc).1 := by
  unfold SPB.cLinkB
  exact (((isMA_wYB kc).add (isMA_cInB _)).add (isMA_cMB _)).add ((isMA_cXB _).smul _)

theorem spongeBodyB_ma :
    RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine P17B.M) SPB.spongeBodyB := by
  unfold SPB.spongeBodyB
  refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
  show ∀ c ∈ (SPB.spSB o lk).claims, c.Multiaffine P17B.M
  intro c hc
  simp only [SPB.spSB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · refine IsMA.multiaffine ?_
    dsimp only [SPB.cOutB]
    exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · refine IsMA.multiaffine ?_
    dsimp only [SPB.cTiedB]
    exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · exact (isMA_cLinkB _).multiaffine

theorem ringPhaseB_ma (sh : Shape) (s1 s2 : SliceClaim) (st : List StackClaim6)
    (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ProgB.ringPhaseB sh s1 s2 st) := by
  have hst' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc => (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ProgB.ringPhaseB
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hok
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    unfold ProgB.ringBodyB
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun cs => ?_) _
    refine RetAll.bind ?_
    unfold VerifierProgram.require
    split
    · exact (multiaffine_iff_mle sh.M _).mpr (claimOfBH_mleV sh.M s1 s2 st (ProgB.ringOutB1 cs)
        (hok.2.2.1 s1 (by simp)) (hok.2.2.1 s2 (by simp)) hst')
    · trivial
  · trivial

end Lvm6

namespace Lvm6.V

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- **The multiaffinity the fast shape-B opening needs** (on 22 variables). -/
structure MAOKB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 × StackClaim6 => c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
    ProgB.commitB
  sponge : RetAll (fun t : Lvm6.TreeOut => ∀ c ∈ t.claims, c.Multiaffine P17B.M) SPB.spongeBodyB
  typed : ∀ x pB, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.typedProgB (iB x).Ti (iB x).pwA ((iB x).pwB pB) (iB x).acc pB)
  ring : ∀ s1 s2 st, (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B s1 s2 st)

/-- **`MAOKB` at every instance map**, with the typed claims `claimsOnStackB`. -/
theorem maokB (iB : Hdr → ProgB.InstB) : MAOKB iB (fun x o => PhB.claimsOnStackB (iB x).Ti o) where
  commit := commitB_ma
  sponge := spongeBodyB_ma
  typed := fun x pB => PhB.typedProgB_ma _ _ _ _ _ P17B.M
  ring := ringPhaseB_ma P17B

end Lvm6.V
