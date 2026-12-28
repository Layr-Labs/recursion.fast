-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedGate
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

structure MatrixOut where
  layer : KClaim E2
  ry : List E2
  full : E2

def matrixStage (cols : Columns) (Q : Program) (ly : Lay) (t : GateOut) (g : E2) : VerifierProgram MatrixOut :=
  let c := t.layer
  let s := wireScale c.point
  block c.point 2 2 3 6 (c.value + iotaSB 12 2 c) (s * wBatchE g t.abc) >>= fun b =>
  VerifierProgram.require (s ≠ 0 ∧ b.1 ≠ 0) >>= fun _ =>
  e2Read >>= fun full =>
  let ry := b.2.1 ++ b.2.2.1
  let p := changePoint c.point ry
  VerifierProgram.require (p.1 ≠ 0) >>= fun _ =>
  let rem := b.2.2.2 + b.1 * (p.1 * wireMES (substitute cols (entsE Q ly)) xVars g t.rx p.2 * full)
  sumcheckE2 gC3 rem 4 (List.replicate 3 none) >>= fun v =>
  let zy := b.2.2.1 ++ v.1
  layerTailBW (fun i => Wt9F c.weights i zy) b.2.1 (zy,v.2) >>= fun out =>
  pure ⟨out,ry,full⟩

variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (cols : Columns) (Q : Program) (ly : Lay) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars) (z : β → ℕ → LeanVM.Parameters.K) (hly : ly.Ok Q)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard hly bound
open Classical in
def matrixStageSpec (T : β → States) (t : GateOut) (g : E2)
    (hs : ClaimShapeB 12 t.layer) (hr : t.rx.length = xVars) :
    Spec (matrixStage cols Q ly t g)
      (Doomed C fun q => ClaimTrueB (afterRoundB (T q) 2) 12 t.layer ∧
        wBatchE g t.abc = wBatchE g (vals3 Q ly (Packed674.Compact.Matrix.restore cols (z q)) t.rx) ∧ R q)
      (fun p h => ClaimShapeB 12 p.layer ∧ p.ry.length = yVars ∧
        Doomed C (fun q => ClaimTrueB (T q) 12 p.layer ∧
          p.full = mleYE p.ry (embed (z q)) ∧ R q) h) εS 0 0 := by
  let c := t.layer
  let s := wireScale c.point
  let init := c.value + iotaSB 12 2 c
  have hc : c.point.length = 15 := hs.1
  unfold matrixStage
  dsimp only
  by_cases hn : s ≠ 0
  · refine ((midSpec c.point (keepStable hst R) (keepBound hcard R) (substitute cols (entsE Q ly)) z
      T c.weights hc g t.rx init (s * wBatchE g t.abc)).mono
      ?_ (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun b => ?_
    · intro _ hd q hq h
      refine hd q hq.1 ⟨claimTrueB_of_iota (T q) 2 12 (by decide) c hc h.1,?_,hq.2⟩
      have e := h.2
      rw [wire_start g t.rx c.point cols bound Q ly hly hr] at e
      exact mul_left_cancel₀ hn e
    · by_cases hx : b.2.1.length = 15
      · by_cases hu : b.2.2.1.length = 6
        · let x := b.2.1
          let u := b.2.2.1
          let ry := x++u
          let p := changePoint c.point ry
          let A := fun q => b.2.2.2 = FXB9 (T q) 12 c.weights x 1 u +
            b.1 * tCubeSumF 6 (fun y => wireTerm (substitute cols (entsE Q ly)) g t.rx c.point (z q) (x++y)) u
          refine (Spec.require (Post := fun _ h => Doomed (keep C R) A h)
            (fun _ hp _ => hp.2.2)).bind' fun _ => ?_
          refine (e2ReadSpec (T := 0) (keepStable hst R) A zero_le).bind' fun full => ?_
          let B := fun q => full = mleYE ry (embed (z q)) ∧ R q
          let rem := b.2.2.2 + b.1 * (p.1 * wireMES (substitute cols (entsE Q ly)) xVars g t.rx p.2 * full)
          refine (Spec.require (Post := fun _ h =>
            Doomed C (fun q => rem = FXB9 (T q) 12 c.weights x 1 u ∧ B q) h)
            ?_).bind' fun _ => ?_
          · intro _ hp nz q hq good
            apply hp q ⟨hq,good.2.2⟩
            unfold A
            rw [wire_finish c.point (substitute cols (entsE Q ly)) (fun e he => (substitute_fit cols bound Q ly hly e he).2.1) z g t.rx hr q x u hu nz,← good.2.1]
            exact cancelTail _ _ _ good.1
          · refine (sumcheckGSpec (T := 0) hst hcard B
              (FXB9_plainFamily 12 c.weights T x 1) (count := 4) (by decide)
              (by decide) (g := gC3) (by decide) errG_c3 3 u rem (by rw [hu])).bind' fun v => ?_
            by_cases hv : v.1.length = 3
            · have hz : (u++v.1).length = 9 := by rw [List.length_append,hu,hv]
              refine ((tailSpecMultiW (T := 0) hst hcard B T 12
                (fun i => Wt9F c.weights i (u++v.1)) x hx (u++v.1,v.2) hz errG_c4B).mono ?_
                (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun out => ?_
              · intro _ hp
                exact Doomed.mono hp.2 fun q h => ⟨by
                  rw [FXB9_full _ _ _ _ _ _ hz,one_mul,phiB9]; exact h.1,h.2⟩
              · refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
                intro _ hp
                exact ⟨hp.1,by change (x++u).length = _; rw [List.length_append,hx,hu],hp.2⟩
            · exact Spec.dead.mono (fun _ hp => hv hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ hp => hu hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ hp => hx (hp.1.trans hc)) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  · refine ((midSpec c.point (keepStable hst (fun _ => False))
      (keepBound hcard (fun _ => False)) (substitute cols (entsE Q ly)) z T c.weights hc g t.rx init (s * wBatchE g t.abc)).mono
      (fun _ _ _ hq => hq.2.elim) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun b => ?_
    refine (Spec.require (Post := fun _ _ => False) (fun _ _ h => hn h.1)).bind' fun _ => Spec.dead
end
end Packed674.Shared

