-- New for H6 (shape B, helper L3): `MAOKB`, the multiaffinity the fast shape-B opening needs (the twin of P17's `MAOK`,
-- `Lvm6CertMA`): claim 0, the sponge body's claims, the typed stack claims (`claimsOnStackB`), and §6.5 keeps it.
import Lvm6VTwBInst
import Lvm6PhBClaims
import Lvm6CertMA
import Lvm6MultiaffSponge

/-!
# The multiaffinity of the shape-B phases (`MAOKB`)

* `commitB_ma`, `spongeBodyB_ma`, `miniBusLProgB_ma`, `typedProgB_ma`, `claimOfB_mle`, `ringPhaseB_ma`.
* **`maokB iB : MAOKB iB (fun x o ↦ claimsOnStackB (iB x).Ti o)`** (every instance map); **`VSBdep_spec :
  VSBdep = VSBdepSpec`**.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring Lvm6.Mb

theorem commitB_ma : RetAll (fun c : StackClaim6 ↦ c.Multiaffine P17B.M) ProgB.commitB := by
  unfold ProgB.commitB
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  exact eqClaim_multiaffine P17B.M z y

theorem spongeBodyB_ma :
    RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine P17B.M) SPB.spongeBodyB := by
  unfold SPB.spongeBodyB
  refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
  show ∀ c ∈ (SPB.spSB o lk).claims, c.Multiaffine P17B.M
  intro c hc
  simp only [SPB.spSB, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
  · exact eqClaim_multiaffine _ _ _
  · exact eqClaim_multiaffine _ _ _
  all_goals
    refine IsMA.multiaffine ?_
    dsimp only [SPB.cYB, SPB.cInB, SPB.cMB, SPB.cXB]
    exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem miniBusLProgB_ma (L : Lvm.M3.Lay) (tabs : List Lvm.M3.Tab) :
    RetAll (fun cl : List ClaimE ↦ ∀ c ∈ cl, ∀ ν, IsMA ν c.1) (MbB.miniBusLProgB L tabs) := by
  unfold MbB.miniBusLProgB
  refine RetAll.bind (RetAll.of_forall (fun b ↦ ?_) _)
  show ∀ c ∈ (mbClaimsG L.nuMain tabs b).map (·.onStack), ∀ ν, IsMA ν c.1
  intro c hc ν
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc'
  exact isMA_above _ (isMA_sumClaimG _ _ _) ν

theorem typedProgB_ma (Ti : Ty.TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Lvm.M3.Tab)
    (acc : List E2 × E2) (pB : List E2) :
    RetAll (fun o : PhB.OutB ↦ ∀ c ∈ PhB.claimsOnStackB Ti o, c.Multiaffine P17B.M)
      (PhB.typedProgB Ti pwA pwB tabs acc pB) := by
  unfold PhB.typedProgB
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun r ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun yB ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.mono (fun cl hcl ↦ ?_) (miniBusLProgB_ma PhB.LB tabs))
  show ∀ c ∈ PhB.claimsOnStackB Ti ⟨w.2.1.1, w.2.2.2, r, cl⟩, c.Multiaffine P17B.M
  intro c hc
  simp only [PhB.claimsOnStackB, List.cons_append, List.nil_append, List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | hc
  · exact (PhB.isMA_recClaimB _ _ _ _).multiaffine
  · exact (PhB.isMA_recClaimB _ _ _ _).multiaffine
  · exact (PhB.isMA_regClaimB _ _ _ _ _).multiaffine
  · exact (PhB.isMA_regClaimB _ _ _ _ _).multiaffine
  · exact (PhB.isMA_regClaimB _ _ _ _ _).multiaffine
  · exact (hcl c hc P17B.M).multiaffine

theorem claimOfB_mle (M : ℕ) (s : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hlen : s.pt.length = M)
    (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (ProgB.claimOfB s st o) := by
  refine mle_batch M _ _ fun c hc ↦ ?_
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · exact hst c (List.mem_of_mem_take hc)
  · exact ringOf_mle M _ hlen _ _
  · exact hst c (List.mem_of_mem_drop hc)

theorem ringPhaseB_ma (sh : Shape) (s : SliceClaim) (st : List StackClaim6)
    (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ProgB.ringPhaseB sh s st) := by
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
    · exact (multiaffine_iff_mle sh.M _).mpr (claimOfB_mle sh.M s st (ringOut6 cs) hok.2.2 hst')
    · trivial
  · trivial

end Lvm6

namespace Lvm6.V

/-- **`MAOKB` at every instance map**, with the typed claims `claimsOnStackB`. -/
theorem maokB (iB : Hdr → ProgB.InstB) : MAOKB iB (fun x o => PhB.claimsOnStackB (iB x).Ti o) where
  commit := commitB_ma
  sponge := spongeBodyB_ma
  typed := fun x pB => typedProgB_ma _ _ _ _ _ _
  ring := ringPhaseB_ma P17B

/-- **The deployed computable shape-B runner is the specified one** (no hypothesis left). -/
theorem VSBdep_spec : VSBdep = VSBdepSpec := VSBdep_eq (maokB iBdep)

end Lvm6.V
