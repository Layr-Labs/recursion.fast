-- New for M-c3f (C7 stage 2, package 3, E-assembly item 2 (c)): the two remaining fields of the composed
-- specification for the real middle phase (`ncRide`, `maRide`) and `PhaseSpecsR` for the deployed stage-2 phases.
import Lvm6RideStmt
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge
import Lvm6CertPhases

/-!
# The stage-2 phase statements for the deployed phases

* **`rideProgS_noCommit`** (`PhaseSpecsR.ncRide`): the middle phase follows `stage2A`'s tree items
  (`rideTree_follows_stage2A`), all reads and draws.
* **`rideProgS_ma`** (`PhaseSpecsR.maRide`): the tree's, the sponge batch's and the typed claims are multiaffine
  (as `treeProgS6_ma`, `spongePhase6_ma`, `typedPhase6_ma`).
* **`phaseSpecsRW`**: `PhaseSpecsR` for `⟨commit, rideProgS inst, ring, whir⟩` of `V.phasesW inst`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.KPack

/-- The tree items of a placement contain no commitment (decided per placement). -/
def NoCapK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) : Prop :=
  ∀ ht w, Op.cap ht w ∉ opsOf [] (Ride.itemsOf (Ride.treeEAK kd P preE))

theorem nocap_PH : NoCapK Ride.kdH Ride.PH :=
  QK.ops_nocap [] _ (by unfold QK.AllS; decide +kernel)

/-- **The middle phase commits nothing** (host layers of the kinds `kd`, placement `P`). -/
theorem rideProgSK_noCommit (kd : ℕ → Ride.LKind) (P : List Ride.Stretch)
    (htie : Ride.itemsOf (Ride.treeEAK kd P preE) = treeItemsRK kd P 18 (Ride.itemsOf preE)) (hc : NoCapK kd P)
    (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Lvm6.Stmt.noCommit (rideProgSK kd P inst sh x) := by
  unfold rideProgSK
  split_ifs with hs
  · have hlog : sh.logN + 1 = 18 := by
      have h1 := hs.1.1
      have h2 : sh.M = 22 := hs.2.2
      omega
    rw [hlog]
    have hN : (rideProgK kd P (inst x).Ti (inst x).pw (inst x).acc 18 >>= fun o ↦
        pure (toS 18 x.h o.1, o.2.1, o.2.2)).NoCommit := by
      simp only [rideProgK, bind_assoc, pure_bind]
      exact VerifierProgram.NoCommit.bind ((rideTree_followsK [] kd P htie _ _ _).noCommit hc) fun _ ↦ trivial
    exact fun _ _ hl ↦ VerifierProgram.NoCommit.reach_commits hN hl
  · intro _ _ hl
    exact VerifierProgram.NoCommit.reach_commits (show VerifierProgram.NoCommit VerifierProgram.fail from trivial) hl

/-- **The middle phase commits nothing.** -/
theorem rideProgS_noCommit (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Lvm6.Stmt.noCommit (rideProgS inst sh x) := by
  rw [← rideProgSK_inst]
  exact rideProgSK_noCommit Ride.kdH Ride.PH tie_PH nocap_PH inst sh x

open Lvm6.Mb in
/-- The typed claims at any `r_y`, `rv` are multiaffine on both windows. -/
theorem typedClaimsE_ma (Ti : Ty.TInst6) (ry rv : List E2) : Lvm6.TypedMA (Ty.typedClaimsE Ti ry rv) := by
  refine ⟨fun c hc ν ↦ ?_, fun c hc ν ↦ ?_⟩
  · simp only [Ty.typedClaimsE, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Lvm6.isMA_regClaimE _ _ _ _ _ ν
    · exact Lvm6.isMA_regClaimE _ _ _ _ _ ν
  · simp only [Ty.typedClaimsE, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Lvm6.isMA_regClaimE _ _ _ _ _ ν
    · exact Lvm6.isMA_regClaimE _ _ _ _ _ ν

open Lvm6.Mb in
/-- **The middle phase's claims are multiaffine** (host layers of the kinds `kd`, placement `P`). -/
theorem rideProgSK_ma (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    RetAll (fun o : Lvm6.TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6 ↦
      (∀ c ∈ o.1.claims, c.Multiaffine sh.M) ∧ (∀ c ∈ o.2.1.claims, c.Multiaffine sh.M) ∧
        ∀ c ∈ o.2.2, c.Multiaffine sh.M) (rideProgSK kd P inst sh x) := by
  unfold rideProgSK
  split_ifs
  · simp only [rideProgK, bind_assoc, pure_bind]
    refine RetAll.bind (RetAll.of_forall (fun r ↦ ?_) _)
    refine ⟨Lvm6.eqClaims_multiaffine sh.M (K.treeColsS (sh.logN + 1) x.h r.1), fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · simp only [SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
      · exact Lvm6.eqClaim_multiaffine _ _ _
      · exact Lvm6.eqClaim_multiaffine _ _ _
      all_goals
        refine IsMA.multiaffine ?_
        dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
        exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
    · have hout := typedClaimsE_ma (inst x).Ti r.2.ry r.2.rv
      simp only [Ty.claimsOnStack, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | hc
      · exact (Lvm6.isMA_above ⟨16, Ty.recOff⟩ (hout.1 c' hc') sh.M).multiaffine
      · exact (hout.2 c hc sh.M).multiaffine
  · trivial

open Lvm6.Mb in
/-- **The middle phase's claims are multiaffine.** -/
theorem rideProgS_ma (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    RetAll (fun o : Lvm6.TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6 ↦
      (∀ c ∈ o.1.claims, c.Multiaffine sh.M) ∧ (∀ c ∈ o.2.1.claims, c.Multiaffine sh.M) ∧
        ∀ c ∈ o.2.2, c.Multiaffine sh.M) (rideProgS inst sh x) := by
  rw [← rideProgSK_inst]
  exact rideProgSK_ma Ride.kdH Ride.PH inst sh x

/-- **`PhaseSpecsR` for the deployed stage-2 phases**: today's commit, ring and opening statements
(`V.phaseSpecsW`) with the joint middle phase `rideProgS inst` (`rideSpecS`, `rideProgS_noCommit`,
`rideProgS_ma`). -/
theorem phaseSpecsRW (inst : Lvm6.Hdr → Ty.TyInst6) :
    Lvm6.PhaseSpecsR ⟨(V.phasesW inst).commit, rideProgS inst, (V.phasesW inst).ring, (V.phasesW inst).whir⟩
      Whir.I6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (inst x) q) :=
  have H := V.phaseSpecsW inst
  ⟨H.commit, rideSpecS inst, H.ring, H.opening, H.listL, rideProgS_noCommit inst, H.ncRing, H.maCommit,
    rideProgS_ma inst⟩

/-- **`PhaseSpecsR` for the stage-2 phases with host layers of the kinds `kd`, placement `P`.** -/
theorem phaseSpecsRWK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (hR : RideOKK kd P)
    (htie : Ride.itemsOf (Ride.treeEAK kd P preE) = treeItemsRK kd P 18 (Ride.itemsOf preE)) (hc : NoCapK kd P)
    (inst : Lvm6.Hdr → Ty.TyInst6) :
    Lvm6.PhaseSpecsR ⟨(V.phasesW inst).commit, rideProgSK kd P inst, (V.phasesW inst).ring, (V.phasesW inst).whir⟩
      Whir.I6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (inst x) q) :=
  have H := V.phaseSpecsW inst
  ⟨H.commit, rideSpecSK kd P hR inst, H.ring, H.opening, H.listL, rideProgSK_noCommit kd P htie hc inst, H.ncRing,
    H.maCommit, rideProgSK_ma kd P inst⟩

#print axioms phaseSpecsRWK
#print axioms rideProgS_noCommit
#print axioms rideProgS_ma
#print axioms phaseSpecsRW

end Lvm6.K.RideP
