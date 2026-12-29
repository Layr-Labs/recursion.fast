-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedInstances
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

def keep {β : Type} (C : List Ev → Set β) (R : β → Prop) (h : List Ev) : Set β :=
  {q | q ∈ C h ∧ R q}

variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (Q : Program) (ly : Lay) (z : β → ℕ → FK)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
omit [Finite β] in
include hst in
theorem keepStable : Stable (keep C R) := by
  intro h l hl
  unfold keep
  rw [hst h l hl]

include hcard in
theorem keepBound (h : List Ev) : (keep C R h).ncard ≤ 1 :=
  (Set.ncard_le_ncard (s := keep C R h) (t := C h) (fun _ hx => hx.1)).trans (hcard h)

structure GateOut where
  layer : KClaim E2
  endpoint : KClaim E2
  rx : List E2
  abc : List E2

def firstWeight (rzy rc : List E2) := linearTransposeF (mitmOutWt rzy rc)
def firstValue (r rzy rc : List E2) :=
  iotaSB 12 1 ⟨0, [], r, firstWeight rzy rc⟩

def gateStage (r tau rzy rc : List E2) : VerifierProgram GateOut :=
  block r 3 3 4 5 (firstValue r rzy rc) 0 >>= fun b =>
  VerifierProgram.require (b.1 ≠ 0) >>= fun _ =>
  e2Reads 3 >>= fun abc =>
  let x := b.2.1
  let u := b.2.2.1
  let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
  sumcheckE2 gC4B rem 5 (List.replicate 4 none) >>= fun v =>
  let zy := u ++ v.1
  mitmTailB 12 (fun i => Wt9F (firstWeight rzy rc) i zy)
    (fun i => eqPtPoly rzy zy * eqAtF rc i) x (zy,v.2) >>= fun p =>
  pure ⟨p.1,p.2,x++u,abc⟩

theorem cancelTail (a b c : E2) (h : a + c = b) : a = b + c := by
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

include hst hcard
open Classical in
def gateStageSpec (T S : β → States) (r tau rzy rc : List E2) (hr : r.length = 15)
    (ht : tau.length = 5) (hy : rzy.length = 9) :
    Spec (gateStage r tau rzy rc)
      (Doomed C fun q => firstValue r rzy rc =
          FPMitm (T q) (topXorRc (S q)) 12 (firstWeight rzy rc) rzy rc r [] ∧
        0 = gates Q ly z r tau q [] ∧ R q)
      (fun p h => ClaimShapeB 12 p.layer ∧ ClaimShapeB 12 p.endpoint ∧
        p.rx.length = xVars ∧ p.abc.length = 3 ∧
        Doomed C (fun q => ClaimTrueB (T q) 12 p.layer ∧ ClaimTrueB (S q) 12 p.endpoint ∧
          p.abc = vals3 Q ly (z q) p.rx ∧ R q) h) εS 0 0 := by
  let w := firstWeight rzy rc
  let U := fun q => topXorRc (S q)
  unfold gateStage
  refine ((topSpec Q ly z r tau (keepStable hst R) (keepBound hcard R)
      T U w rzy rc hr ht hy (firstValue r rzy rc)).mono
    (fun _ hd q hq h => hd q hq.1 ⟨h.1,h.2,hq.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun b => ?_
  by_cases hx : b.2.1.length = 15
  · by_cases hu : b.2.2.1.length = 5
    · let x := b.2.1
      let u := b.2.2.1
      let A := fun q => b.2.2.2 = FXMitm (T q) (U q) 12 w rzy rc x u +
        b.1 * suffix (gates Q ly z r tau) tau x q u
      refine (Spec.require (Post := fun _ h => Doomed (keep C R) A h)
        (fun _ hp _ => hp.2.2)).bind' fun _ => ?_
      refine (e2ReadsSpec (T := 0) (keepStable hst R) A zero_le 2).bind' fun abc => ?_
      dsimp only
      by_cases ha : abc.length = 3
      · let B := fun q => abc = vals3 Q ly (z q) (x++u) ∧ R q
        let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
        refine ((sumcheckGSpec (T := 0) hst hcard B
          (FXMitm_plainFamily T U 12 w rzy rc x) (count := 5) (by decide)
          (by decide) (g := gC4B) (by decide) errG_c4B 4 u rem (by rw [hu])).mono
          ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun v => ?_
        · intro _ hp q hq good
          apply hp.2 q ⟨hq,good.2.2⟩
          unfold A
          rw [gate_finish Q ly z r tau hr ht q x u hx hu,← good.2.1]
          exact cancelTail _ _ _ good.1
        · by_cases hv : v.1.length = 4
          · have hz : (u++v.1).length = 9 := by rw [List.length_append,hu,hv]
            refine ((mitmTailSpec hst hcard B T S 12 (by decide) w rzy rc x hx
              (u++v.1,v.2) hz _ _ rfl rfl).mono ?_
              (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun p => ?_
            · intro _ hp
              exact Doomed.mono hp.2 fun q h => ⟨by
                rw [FXMitm_full _ _ _ _ _ _ _ _ hz]; exact h.1,h.2⟩
            · refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
              intro _ hp
              exact ⟨hp.1,hp.2.1,by change (x++u).length = _; rw [List.length_append,hx,hu],
                ha,hp.2.2⟩
          · exact Spec.dead.mono (fun _ hp => hv hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ hp => ha hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ hp => hu hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hp => hx (hp.1.trans hr)) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
end
end Packed674.Shared

