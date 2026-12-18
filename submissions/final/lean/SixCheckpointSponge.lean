import SixCheckpointStack
import Lvm6AccRide
import Lvm6PhBSpecTy

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.PhB Lvm6.Ty
open Lvm6.KsH Lvm6.SPB
open Lvm.ASM (εS)
open scoped ENNReal

/-- The projections retained by the sponge, in the order each challenge was drawn. -/
structure SpongeOut where
  opening : SpOut
  wire : RideOut
  acc : AccOut
  link : List E2

def sponge (Ti : TInst6) (yA yB : E2) : VerifierProgram SpongeOut :=
  caller (phiAcc Ti) 13 yA yB >>= fun o ↦
  ksLinkProgB 12 >>= fun k ↦ pure ⟨o.1, o.2.1, o.2.2, k⟩

def SpongeOut.Holds (o : SpongeOut) (q : Stack) : Prop :=
  (endClaim o.opening.2.2.2).Holds 22 (Dup.dupS q) ∧
  (middleClaim o.opening.1 o.opening.2.2.1.sl o.opening.2.2.1.cout).Holds 22 q ∧
  (cLinkD o.link).Holds 22 q ∧ (leafClaimB o.acc).Holds 22 q

def spongeGood (q : Stack) : Prop :=
  RegionValidB 13 (Dup.dupS q) ∧ Lvm.KG.OutRel 13 25 (Dup.dupS q) (yOfB (Dup.dupS q)) ∧
    LinkRelB (Dup.dupS q)

def accValue (Ti : TInst6) (t : ℕ) (q : Stack) := PhiQE Ti.Q Ti.lay (accPtOf t q)

variable {β : Type} [Finite β] {C : List Ev → Set β}

set_option maxRecDepth 6000 in
open Classical in
noncomputable def spongeSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (Ti : TInst6) (rd : Rider β) (stk : β → Stack) (yA yB : E2) :
    Spec (sponge Ti yA yB)
      (Doomed C (fun q ↦ spongeGood (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧
        yA = accValue Ti 0 (stk q) ∧ yB = accValue Ti 1 (stk q) ∧ R q))
      (fun o hist ↦ o.wire.xpt.length = 21 ∧ o.wire.ry.length = 21 ∧
        Doomed C (fun q ↦ o.Holds (stk q) ∧ o.wire.wfin = rd.W q o.wire.γ o.wire.xpt o.wire.ry ∧ R q) hist)
      εS 0 0 := by
  let st := fun q ↦ Dup.dupS (stk q)
  let pts := fun q ↦ (accPtOf 0 (stk q),accPtOf 1 (stk q))
  let ar := accRiderB Ti pts
  unfold sponge
  refine ((callerSpec hst hcard (fun q ↦ LinkRelB (st q) ∧ R q) rd ar (phiAcc Ti)
    (fun q ↦ accValue Ti 0 (stk q)) (fun q ↦ accValue Ti 1 (stk q))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun l q ↦ accRiderB_start Ti pts l q (accPtOf_length ..) (accPtOf_length ..))
    st (fun q ↦ yOfB (st q)) 25 le_rfl yA yB).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,ho,hz,ha,hb,hl,hr⟩ ↦ ⟨⟨hv,ho,hl⟩,hz,ha,hb,hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
  by_cases shape : o.1.1.length = 13 ∧ coreShape 13 (o.1.2.2,o.2)
  swap
  · exact Spec.dead.mono (fun _ h ↦ shape ⟨h.1,h.2.2.1⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  let actual := fun q ↦ physicalClaims 13 (st q) (yOfB (st q)) o.1.1 o.1.2.2.1 o.1.2.2.2 ∧
    riderClaims rd ar q o.2.1 o.2.2 ∧ R q
  refine (((ksLinkSpecB hst hcard 12 10 (by norm_num) contRowsB contRowsB_bounds st
      (fun q x l ↦ yOfB (st q) l x) (fun q ↦ mOfB (st q)) (fun q ↦ xOfB (st q)) actual).some).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨hl,⟨hc,hw,hr⟩⟩ ↦ ⟨hc,hw,hl,hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun k ↦ ?_
  have hshape := shape.2.2.1
  refine (Spec.ret _).mono (fun _ hd ↦ ⟨hshape.2.1,hshape.2.2.1,Doomed.mono hd.2 fun q hp ↦ ?_⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  rcases hp with ⟨⟨he,hm,hl,ha⟩,hw,hr⟩
  have hk : (k.take 13).length = 13 := by simp [hd.1]
  refine ⟨linkSum_of_holds hk ((holds_cLinkD hk (stk q)).mp hl), ⟨
    (physicalMiddle shape.1 _ _).mp hm, (physicalEnd _ shape.2.2.2.1 _).mp he⟩, ⟨hw,?_⟩,hr⟩
  rw [Tree.mle_seven _ hshape.2.2.2.2.2.1]
  exact (leafClaimB_holds Ti stk o.2.2 q).mpr ha

theorem sponge_follows (L : List V.Lev) (Ti : TInst6) (yA yB : E2) :
    Follows (sponge Ti yA yB) (opsOf L (callerItems 13 ++ linkItemsB 13)) := by
  unfold sponge
  rw [opsOf_append, ← List.append_nil (opsOf L (linkItemsB 13))]
  exact Follows.bind' (caller_follows L _ _ _ _) fun _ ↦ Follows.bind' (ksLinkB_follows L 12) fun _ ↦ rfl

theorem sponge_noCommit (Ti : TInst6) (yA yB : E2) : Stmt.noCommit (sponge Ti yA yB) :=
  QK.nc_of_follows (sponge_follows [] Ti yA yB) (QK.ops_nocap [] _
    (QK.allS_append (allS_caller 13) (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)))

end Lvm6.KBB.Six
