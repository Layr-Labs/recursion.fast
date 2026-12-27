import UnifiedInstance
import SparsePack021
import Lvm6VPhiInner4
import Subfield32TwinVTwBFast
import PackedClaim

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

structure Captured where
  sp : KClaimF × KClaimF
  o : Wire.FastResult
  μ : FE2
  ts : List FE2
  ds : List Digest

def Captured.claim (x : Hdr) (a : Captured) : FClaim :=
  claimOfBHF (bundleOpt a.sp a.o a.μ a.ts) [scalarOpt x a.o] (ringOutB1F a.ds)

theorem Captured.mle (x : Hdr) (a : Captured) : Ring.Claim.Mle 21 (a.claim x).dec := by
  rw [claim, claimOfBHF_dec, bundleOpt_eq, bundleF_dec, List.map_singleton, scalarOpt_eq, scalarF_dec]
  refine claimOfBH_mleV 21 _ _ _ (Batch.frobBundleOf_ma _ _ _ _) ?_
  intro c hc
  rw [List.mem_singleton] at hc
  subst c
  exact (multiaffine_iff_mle 21 _).mp (scalar_ma _ _)

def capture (x : Hdr) : VF Captured :=
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (Wire.fast liveCache.eval) fun o =>
  VF.bind (fAccProgBoth phiFastPure4 phiFastLeaf4
    (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun ds =>
  VF.guard (powHeadT Params17BS.batchT ds) (VF.pure ⟨sp,o,μ,ts,ds⟩)

private theorem assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr; unfold VF.bind; cases m π tr <;> rfl

private theorem guard_bind {α β : Type} (b : Bool) (m : VF α) (f : α → VF β) :
    VF.bind (VF.guard b m) f = VF.guard b (VF.bind m f) := by
  funext π tr; unfold VF.guard VF.bind; cases b <;> rfl

private theorem pure_bind {α β : Type} (a : α) (f : α → VF β) :
    VF.bind (VF.pure a) f = f a := rfl

theorem captured_eq (x : Hdr) :
    VF.bind (capture x) (fun a => VF.pure (a.claim x)) =
    fastOpt liveCache.eval phiFastPure4 phiFastLeaf4 x := by
  unfold capture fastOpt endOpt fRingPhaseB
  simp only [assoc, guard_bind, pure_bind]
  rfl

def Captured.dot (x : Hdr) (a : Captured) : Dot7 :=
  dotPrepared x a.sp a.o a.μ a.ts a.ds (bank a.sp)

theorem Captured.dot_ok (x : Hdr) (a : Captured) (lo hi : List FE2) (vs : Array FE2)
    (hl : lo.length = 8) (hh : hi.length = 6) :
    a.dot x lo hi vs.toList vs = dot7 (a.claim x).f lo hi vs.toList := by
  rw [dot, dotPrepared_eq x a.sp a.o a.μ a.ts a.ds lo hi vs hl hh, bundleBank_eq]
  rfl

def Captured.outputs (x : Hdr) (a : Captured) : FE2 × Dot7 :=
  let cols := bank a.sp
  let fb := bundleBank a.sp a.o a.μ a.ts cols
  let cl := claimOfBHF fb [scalarOpt x a.o] (ringOutB1F a.ds)
  (cl.v, dotPrepared x a.sp a.o a.μ a.ts a.ds cols)

theorem Captured.outputs_eq (x : Hdr) (a : Captured) :
    a.outputs x = ((a.claim x).v, a.dot x) := by
  simp only [outputs, bundleBank_eq, claim, dot]

def observed (x : Hdr) : VF (FE2 × Dot7) :=
  VF.guard liveOk <| VF.bind (capture x) fun a => VF.pure (a.outputs x)

def retained (x : Hdr) : VF (FClaim × Dot7) :=
  VF.guard liveOk <| VF.bind (capture x) fun a => VF.pure (a.claim x, a.dot x)

theorem retained_eq (x : Hdr) :
    VF.bind (retained x) (fun p => VF.pure p.1) =
      VF.guard liveOk (fastOpt liveCache.eval phiFastPure4 phiFastLeaf4 x) := by
  rw [retained, guard_bind, assoc, ← captured_eq]
  rfl

end Packed674.Unified.Terminal.Grid
