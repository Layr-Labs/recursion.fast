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

def gridFront (ly : Lay) (x : Hdr) : VerifierProgram StackClaim6 :=
  joined program ly >>= fun p =>
  PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn >>= fun _ =>
  Batch.frobEndB p.sp p.wire.eval >>= fun fb =>
  ProgB.ringPhaseB P17B fb [Grid.scalar x p.wire]

variable (x : Hdr) (s : Stack) (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low)

def gridStart (ly : Lay) (ok : ly.Ok program) :
    Spec (joined program ly)
      (fun _ => ¬ Grid.good ly x s)
      (fun p _ => KBB.SpongeShapeB 12 p.sp ∧
        ¬ (p.wire.valid (publicWords x) s ∧ Grid.claims s p.sp ∧ Grid.matrix x))
      Params17BS.εIB_enn 0 0 := by
  refine (joinedSpec program ly (fun _ => words s (publicWords x)) ok
    (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => Grid.matrix x) (fun _ => Placement.column s) (fun _ => Placement.output s)).mono
    (fun _ hp _ _ h => hp ⟨h.2.2.2,⟨h.1,h.2.1⟩,h.2.2.1⟩) ?_
    Params17BS.eps25_le_εIB le_rfl le_rfl
  intro p h hp
  refine ⟨hp.1, fun t => hp.2.2 () (Set.mem_univ _) ⟨t.2.1,?_,t.2.2⟩⟩
  rw [Wire.atPoint_eq _ hp.2.1]
  simpa only [Wire.Result.valid,EndOut.wire,one_mul] using t.1

include low in
def gridSpec (ly : Lay) (ok : ly.Ok program) :
    Spec (gridFront ly x)
      (fun _ => ¬ Grid.good ly x s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (gridStart x s ly ok).bind' fun p =>
  if hs : KBB.SpongeShapeB 12 p.sp then
    ((Grid.accumulator x s p.sp p.wire).mono
      (fun _ hp => hp.2) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun _ =>
    (Grid.batch x s low p.sp hs p.wire).bind' fun fb =>
    if hfb : fb.Multiaffine 21 then Grid.ring x s low p.wire fb hfb
    else Spec.dead.mono (fun _ hp => hfb hp.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Shared

