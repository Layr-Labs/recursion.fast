import FourCheckpointCore
import SixCheckpointSponge

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.SPB Lvm6.KsH
open Lvm.ASM (εS)
open scoped ENNReal

def caller (phi : List E2 → E2) (ya yb : E2) : VerifierProgram CoreOut :=
  starter >>= fun s ↦ layers phi s ya yb

def sponge (Ti : TInst6) (ya yb : E2) : VerifierProgram (CoreOut × List E2) := do
  let o ← caller (phiAcc Ti) ya yb
  let k ← ksLinkProgB 12
  pure (o,k)

def spongeGood (q : Stack) : Prop :=
  let c := logicalStack q
  Lvm.KG.OutRel 13 25 c (yOfB c) ∧ LinkRelB c

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
noncomputable def callerSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (phi : List E2 → E2) (SA SB : β → E2)
    (hlam : ∀ l, (ar l).lam = l) (hphi : ∀ l, (ar l).phi = phi)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (stk : β → Stack) (ya yb : E2) :
    Spec (caller phi ya yb)
      (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (logicalStack (stk q)) (yOfB (logicalStack (stk q))) ∧
        ZeroOnF (rd.δ q) [] 21 ∧ ya = SA q ∧ yb = SB q ∧ R q))
      (fun o hist ↦ CoreShape o ∧ Doomed C (fun q ↦ o.1.CycleHolds true 0 (logicalStack (stk q)) ∧
        Six.riderClaims rd ar q o.2.1 o.2.2 ∧ R q) hist) εS 0 0 := by
  let side := fun q ↦ ZeroOnF (rd.δ q) [] 21 ∧ ya = SA q ∧ yb = SB q ∧ R q
  unfold caller
  refine (starterSpec hst hcard side stk).bind' fun s ↦ ?_
  by_cases hs : s.Shape
  · exact (layersSpec hst hcard R rd ar phi SA SB hlam hphi hstart s hs stk ya yb).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h ↦ hs h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- The link claim is on the restored logical stack. The accumulator leaf
and the wire endpoint refer to the committed instance of the typed rider. -/
noncomputable def spongeSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Ti : TInst6) (rd : Rider β) (stk : β → Stack) (ya yb : E2) :
    Spec (sponge Ti ya yb)
      (Doomed C (fun q ↦ spongeGood (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧
        ya = Six.accValue Ti 0 (stk q) ∧ yb = Six.accValue Ti 1 (stk q) ∧ R q))
      (fun o hist ↦ CoreShape o.1 ∧ o.2.length = 18 ∧ Doomed C (fun q ↦
        o.1.1.CycleHolds true 0 (logicalStack (stk q)) ∧ (cLinkB o.2).Holds 22 (logicalStack (stk q)) ∧
        (leafClaimB o.1.2.2).Holds 22 (stk q) ∧ o.1.2.1.wfin = rd.W q o.1.2.1.γ o.1.2.1.xpt o.1.2.1.ry ∧ R q) hist)
      εS 0 0 := by
  let st := fun q ↦ logicalStack (stk q)
  let pts := fun q ↦ (accPtOf 0 (stk q),accPtOf 1 (stk q))
  let ar := accRiderB Ti pts
  unfold sponge
  refine ((callerSpec hst hcard (fun q ↦ LinkRelB (st q) ∧ R q) rd ar (phiAcc Ti)
    (fun q ↦ Six.accValue Ti 0 (stk q)) (fun q ↦ Six.accValue Ti 1 (stk q))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun l q ↦ accRiderB_start Ti pts l q (accPtOf_length ..) (accPtOf_length ..))
    stk ya yb).mono (fun _ hd ↦ Doomed.mono hd fun _ ⟨ho,hz,ha,hb,hl,hr⟩ ↦ ⟨⟨ho,hl⟩,hz,ha,hb,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
  by_cases hs : CoreShape o
  swap
  · exact Spec.dead.mono (fun _ h ↦ hs h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let side := fun q ↦ o.1.CycleHolds true 0 (st q) ∧ Six.riderClaims rd ar q o.2.1 o.2.2 ∧ R q
  refine (((ksLinkSpecB hst hcard 12 10 (by decide) contRowsB contRowsB_bounds st
    (fun q x l ↦ yOfB (st q) l x) (fun q ↦ mOfB (st q)) (fun q ↦ xOfB (st q)) side).some).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun _ ⟨hl,he,ht,hr⟩ ↦ ⟨he,ht,hl,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun k ↦ ?_
  refine (Spec.ret _).mono (fun _ hd ↦ ⟨hs,hd.1,Doomed.mono hd.2 fun q ⟨he,hl,ha,hw,hr⟩ ↦
    ⟨linkSum_of_holds (by simp [hd.1]) hl,he,⟨hw,?_⟩,hr⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  rw [Tree.mle_seven _ hs.2.2.2.2.2.1]
  exact (leafClaimB_holds Ti stk o.2.2 q).mpr ha

end Lvm6.KBB.Four
