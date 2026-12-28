-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedMatrix
import UnifiedGridSpec
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section

structure EndOut where
  sp : SpOutB
  ry : List E2
  bits : E2
  full : E2

def joined (cols : Columns) (Q : Program) (ly : Lay) : VerifierProgram EndOut :=
  gPoint 6 26 >>= fun r =>
  e2Samples 1 5 >>= fun tau =>
  gateStage (r.take 15) tau ((r.drop 15).take 9) (r.drop 24) >>= fun t =>
  e2Sample 2 >>= fun g =>
  matrixStage cols Q ly t g >>= fun m =>
  layer6Multi 12 3 m.layer >>= fun bot =>
  e2Read >>= fun bits =>
  pure ⟨(bot,t.endpoint),m.ry,bits,m.full⟩

variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (cols : Columns) (Q : Program) (ly : Lay) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars) (z : β → ℕ → LeanVM.Parameters.K) (hly : ly.Ok Q)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard hly bound
open Classical in
def joinedSpec (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec (joined cols Q ly)
      (Doomed C fun q => RegionValidB 12 (col q) ∧ OutRel29 12 25 (col q) (Y q) ∧
        WiringRelE Q ly (Packed674.Compact.Matrix.restore cols (z q)) ∧ R q)
      (fun p h => SpongeShapeB 12 p.sp ∧ p.ry.length = yVars ∧
        Doomed C (fun q => SpongeClaimsB 12 25 (col q) (Y q) p.sp ∧
          p.full = mleYE p.ry (embed (z q)) ∧ R q) h) εS 0 0 := by
  let D := fun q => mitmDeltaB 12 (col q) (Y q)
  let G := fun q => deltaZE Q ly (Packed674.Compact.Matrix.restore cols (z q))
  let I := fun q => inState 12 (col q)
  let S := fun q => topStateOf 12 (col q) (Y q)
  unfold joined
  refine ((startSpec D G R hst hcard).mono ?_
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun r => ?_
  · intro _ hd q hq h
    obtain ⟨v,m⟩ := valid_of_mitmDeltaB_zero 12 25 (col q) (Y q) (by decide) (by decide) h.1.2.1
    exact hd q hq ⟨v,m,wiringRelE_of_zeroOn Q ly hly _ h.2.2.1,h.1.2.2⟩
  by_cases hr : r.length = 27
  case neg => exact Spec.dead.mono (fun _ hp => hr hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  refine ((fiveSpec D G R hst hcard r).mono (fun _ hp => hp.2)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun tau => ?_
  by_cases ht : tau.length = 5
  case neg => exact Spec.dead.mono (fun _ hp => ht hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  have ha : (r.take 15).length = 15 := by simp [hr]
  have hy : ((r.drop 15).take 9).length = 9 := by simp [hr]
  have hτ : (r.take 15 ++ tau).length = xVars := by rw [List.length_append,ha,ht]
  refine ((gateStageSpec Q ly (fun q => Packed674.Compact.Matrix.restore cols (z q)) hst hcard R (fun q => statesOfB (I q) 2) S
    (r.take 15) tau ((r.drop 15).take 9) (r.drop 24) ha ht hy).mono ?_
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun t => ?_
  · intro _ hp q hq h
    refine hp.2 q hq ⟨hτ.le,?_,hr.le,mitmDeltaB_zeroOn 12 (by decide) (col q) (Y q) hr h.1,h.2.2⟩
    intro i hi
    rw [hτ, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hi
    rw [hi]
    unfold G
    rw [← zeroGE_cube Q ly (Packed674.Compact.Matrix.restore cols (z q)) hτ]
    exact h.2.1.symm
  by_cases hs : ClaimShapeB 12 t.layer
  case neg => exact Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases he : ClaimShapeB 12 t.endpoint
  case neg => exact Spec.dead.mono (fun _ hp => he hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hx : t.rx.length = xVars
  case neg => exact Spec.dead.mono (fun _ hp => hx hp.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hv : t.abc.length = 3
  case neg => exact Spec.dead.mono (fun _ hp => hv hp.2.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  let B := fun q => ClaimTrueB (S q) 12 t.endpoint ∧ R q
  let A := fun q => ClaimTrueB (statesOfB (I q) 2) 12 t.layer ∧ B q
  refine ((gammaSpec (keepStable hst A) (keepBound hcard A) t.abc
    (fun q => vals3 Q ly (Packed674.Compact.Matrix.restore cols (z q)) t.rx) hv (fun q => by simp [vals3])).mono
    (fun _ hp q hq h => hp.2.2.2.2 q hq.1 ⟨hq.2.1,hq.2.2.1,h,hq.2.2.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun g => ?_
  refine ((matrixStageSpec cols Q ly bound z hly hst hcard B
    (fun q => statesOfB (I q) 3) t g hs hx).mono
    (fun _ hp q hq h => hp q ⟨hq,(claimTrueB_round (I q) (d := 2) (by decide) 12 t.layer).2 h.1,
      h.2.2⟩ h.2.1)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun m => ?_
  by_cases hm : ClaimShapeB 12 m.layer
  case neg => exact Spec.dead.mono (fun _ hp => hm hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hry : m.ry.length = yVars
  case neg => exact Spec.dead.mono (fun _ hp => hry hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  let U := fun q => m.full = mleYE m.ry (embed (z q)) ∧ B q
  refine ((layerSpecMulti (T := 0) hst hcard U (fun q => statesOfB (I q) 4)
      3 12 (by decide) m.layer hm errG_c4B).mono
    (fun _ hp => Doomed.mono hp.2.2 fun q h =>
      ⟨(claimTrueB_round (I q) (d := 3) (by decide) 12 m.layer).2 h.1,h.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun bot => ?_
  by_cases hb : ClaimShapeB 12 bot
  case neg => exact Spec.dead.mono (fun _ hp => hb hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  refine ((e2ReadSpec (T := 0) hst
    (fun q => ClaimTrueB (statesOfB (I q) 4) 12 bot ∧ U q) zero_le).mono
    (fun _ hp => hp.2) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun bits => ?_
  refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  intro _ hd
  exact ⟨⟨hb,he⟩,hry,Doomed.mono hd fun q h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩⟩
end
end Packed674.Shared

