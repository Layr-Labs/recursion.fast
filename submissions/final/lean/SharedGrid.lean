-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Use the compact matrix, witness view and five Frobenius halvings.
import SharedJoined

namespace Packed674.Shared
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Packed674.Unified.Terminal
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

def EndOut.wire (p : EndOut) : Wire.Result := ⟨⟨p.ry,p.bits⟩,1,p.full⟩

open Packed674.Compact.Matrix
variable (cols : Columns)

def gridFront (ly : Lay) (x : Hdr) : VerifierProgram StackClaim6 :=
  joined cols program ly >>= fun p =>
  PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn >>= fun _ =>
  Grid.Compact.finish p.sp p.wire x

variable (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
variable (x : Hdr) (s : Stack) (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low)

include bound in
def gridStart (ly : Lay) (ok : ly.Ok program) :
    Spec (joined cols program ly)
      (fun _ => ¬ Grid.Compact.good cols ly x s)
      (fun p _ => KBB.SpongeShapeB 12 p.sp ∧
        ¬ (p.wire.valid (publicWords x) s ∧ Grid.claims s p.sp ∧ Grid.matrix x))
      Params17BS.εIB_enn 0 0 := by
  refine (joinedSpec cols program ly bound (fun _ => Placement.view s (publicWords x)) ok
    (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => Grid.matrix x) (fun _ => Placement.column s) (fun _ => Placement.output s)).mono
    (fun _ hp _ _ h => hp ⟨h.2.2.2,⟨h.1,h.2.1⟩,h.2.2.1⟩) ?_
    Params17BS.eps25_le_εIB le_rfl le_rfl
  intro p h hp
  refine ⟨hp.1, fun t => hp.2.2 () (Set.mem_univ _) ⟨t.2.1,?_,t.2.2⟩⟩
  unfold Lvm6.Ty.mleYE
  rw [hp.2.1]
  change p.full = Placement.atPoint (2^21) p.ry (Placement.view s (publicWords x))
  simpa only [Wire.Result.valid,EndOut.wire,one_mul] using t.1

include bound low in
def gridSpec (ly : Lay) (ok : ly.Ok program) :
    Spec (gridFront cols ly x)
      (fun _ => ¬ Grid.Compact.good cols ly x s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (gridStart cols bound x s ly ok).bind' fun p =>
  if hs : KBB.SpongeShapeB 12 p.sp then
    ((Grid.accumulator x s p.sp p.wire).mono
      (fun _ hp => hp.2) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun _ =>
    Grid.Compact.finishSpec p.sp p.wire x s low hs
  else Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Shared
