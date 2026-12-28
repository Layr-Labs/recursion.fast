-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import TripleInstances
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section

variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (cols : β → RawColumns)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
open Packed674.Columns14.Internal.Algebra
variable (a : β → Weights) (G : β → List E2 → E2) (y : β → E2)
variable (hG : ∀ q, Linear (G q))
structure HiddenGateOut where
  layer : KClaim E2
  endpoint : KClaim E2
  rx : List E2
  abc : List E2

  partialValue : E2
  firstPoint : List E2

def hiddenGateStage (r tau rzy rc : List E2) : VerifierProgram HiddenGateOut :=
  triple r 3 3 4 5 (firstValue r rzy rc) 0 0 >>= fun mix =>
  let b := mix.2
  VerifierProgram.require (∀ x ∈ r, x ≠ 0 ∧ x ≠ 1) >>= fun _ =>
  VerifierProgram.require (b.1 ≠ 0) >>= fun _ =>
  e2Reads 3 >>= fun abc =>
  let x := b.2.1
  let u := b.2.2.1
  let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
  sumcheckE2 gC4B rem 5 (List.replicate 3 none) >>= fun h =>
  e2Read >>= fun first =>
  sumcheckE2 gC4B (h.2 + mix.1*first) 5 [none] >>= fun last =>
  let v := (h.1++last.1,last.2)
  let zy := u ++ v.1
  mitmTailB 12 (fun i => Wt9F (firstWeight rzy rc) i zy)
    (fun i => eqPtPoly rzy zy * eqAtF rc i) x (zy,v.2) >>= fun p =>
  pure ⟨p.1,p.2,x++u,abc,first,x++u++h.1⟩

include hst hcard hG
open Classical in
def hiddenGateStageSpec (T S : β → States) (r tau rzy rc : List E2) (hr : r.length = 15)
    (ht : tau.length = 5) (hy : rzy.length = 9) :
    Spec (hiddenGateStage r tau rzy rc)
      (Doomed C fun q => firstValue r rzy rc =
          FPMitm (T q) (topXorRc (S q)) 12 (firstWeight rzy rc) rzy rc r [] ∧
        0 = rawGates cols r tau q [] ∧ 0 = eqCubeSumF r 23 (mixed 23 (a q) r (G q) (y q)) [] ∧ (∀ x ∈ r, x ≠ 0 ∧ x ≠ 1) ∧ R q)
      (fun p h => ClaimShapeB 12 p.layer ∧ ClaimShapeB 12 p.endpoint ∧
        p.rx.length = xVars ∧ p.abc.length = 3 ∧ p.firstPoint.length = 23 ∧
        (∀ x ∈ r, x ≠ 0 ∧ x ≠ 1) ∧
        Doomed C (fun q => ClaimTrueB (T q) 12 p.layer ∧ ClaimTrueB (S q) 12 p.endpoint ∧
          p.abc = rawValues (cols q) p.rx ∧
          p.partialValue = mixed 23 (a q) r (G q) (y q) p.firstPoint ∧ R q) h) εS 0 0 := by
  let w := firstWeight rzy rc
  let U := fun q => topXorRc (S q)
  unfold hiddenGateStage
  by_cases nz : ∀ x ∈ r, x ≠ 0 ∧ x ≠ 1
  swap
  · refine ((tripleTopSpec cols r tau a G y hG
      (keepStable hst (fun _ => False)) (keepBound hcard (fun _ => False))
      T U w rzy rc hr ht hy (firstValue r rzy rc)).mono
      (fun _ _ _ hq => hq.2.elim) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun _ => ?_
    refine (Spec.require (Post := fun _ _ => False) (fun _ _ h => nz h)).bind' fun _ => Spec.dead
  refine ((tripleTopSpec cols r tau a G y hG (keepStable hst R) (keepBound hcard R)
      T U w rzy rc hr ht hy (firstValue r rzy rc)).mono
    (fun _ hd q hq h => hd q hq.1 ⟨h.1.1,h.1.2,h.2,nz,hq.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun mix => ?_
  let b := mix.2
  refine (Spec.require (Post := fun _ h => b.2.1.length = r.length ∧ b.2.2.1.length = 5 ∧
    Doomed (keep C R) (fun q => b.2.2.2 = FXMitm (T q) (U q) 12 w rzy rc b.2.1 b.2.2.1 +
      b.1 * suffix (rawGates cols r tau) tau b.2.1 q b.2.2.1 + mix.1 *
        tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (b.2.1++t)) b.2.2.1) h)
    (fun _ hp _ => hp)).bind' fun _ => ?_
  by_cases hx : b.2.1.length = 15
  · by_cases hu : b.2.2.1.length = 5
    · let x := b.2.1
      let u := b.2.2.1
      let A := fun q => b.2.2.2 = FXMitm (T q) (U q) 12 w rzy rc x u +
        b.1 * suffix (rawGates cols r tau) tau x q u + mix.1 * tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (x++t)) u
      refine (Spec.require (Post := fun _ h => Doomed (keep C R) A h)
        (fun _ hp _ => hp.2.2)).bind' fun _ => ?_
      refine (e2ReadsSpec (T := 0) (keepStable hst R) A zero_le 2).bind' fun abc => ?_
      dsimp only
      by_cases ha : abc.length = 3
      · let B := fun q => abc = rawValues (cols q) (x++u) ∧ R q
        let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
        refine ((sumcheckGSpec (T := 0) hst hcard B
          (plainCombine (FXMitm_plainFamily T U 12 w rzy rc x)
            (mixed_suffix a r G y hG 23 x 8) (by decide) (by decide) mix.1) (count := 5) (by decide)
          (by decide) (g := gC4B) (by decide) errG_c4B 3 u rem (by rw [hu])).mono
          ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun v => ?_
        · intro _ hp q hq good
          apply hp.2 q ⟨hq,good.2.2⟩
          unfold A
          rw [rawFinish cols r tau hr ht q x u hx hu,← good.2.1]
          rw [add_right_comm]
          exact cancelTail _ _ _ good.1
        · by_cases hv : (u++v.1).length = 8
          · let A' := fun q => v.2 = combine (fun q => FXMitm (T q) (U q) 12 w rzy rc x)
              (fun q => tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (x++t))) mix.1 q (u++v.1)
            refine ((e2ReadSpec (T := 0) (keepStable hst B) A' zero_le).mono
              (fun _ hp q hq good => hp.2 q hq.1 ⟨good,hq.2⟩)
              (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun first => ?_
            let D := fun q => abc = rawValues (cols q) (x++u) ∧
              first = mixed 23 (a q) r (G q) (y q) (x++u++v.1) ∧ R q
            refine ((sumcheckGSpec (T := 0) hst hcard D
              (FXMitm_plainFamily T U 12 w rzy rc x) (count := 5) (by decide)
              (by decide) (g := gC4B) (by decide) errG_c4B 1 (u++v.1) (v.2 + mix.1*first)
              (by rw [hv])).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun last => ?_
            · intro _ hp q hq good
              apply hp q ⟨hq,good.2.1,good.2.2.2⟩
              simp only [A',combine]
              rw [tCubeSumF_full _ _ hv,← List.append_assoc,← good.2.2.1]
              exact cancelTail _ _ _ good.1
            by_cases hl : last.1.length = 1
            swap
            · exact Spec.dead.mono (fun _ hp => hl hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
            have hz : (u++(v.1++last.1)).length = 9 := by rw [← List.append_assoc,List.length_append,hv,hl]
            refine ((mitmTailSpec hst hcard D T S 12 (by decide) w rzy rc x hx
              (u++(v.1++last.1),last.2) hz _ _ rfl rfl).mono ?_
              (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun p => ?_
            · intro _ hp
              exact Doomed.mono hp.2 fun q h => ⟨by
                rw [List.append_assoc,FXMitm_full _ _ _ _ _ _ _ _ hz]; exact h.1,h.2⟩
            · refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
              intro _ hp
              exact ⟨hp.1,hp.2.1,by change (x++u).length = _; rw [List.length_append,hx,hu],
                ha,by change (x++u++v.1).length = 23; rw [List.append_assoc,List.length_append,hx,hv],nz,hp.2.2⟩
          · exact Spec.dead.mono (fun _ hp => hv (by rw [List.length_append,hu,hp.1])) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ hp => ha hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ hp => hu hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hp => hx (hp.1.trans hr)) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
end
end Packed674.Shared

