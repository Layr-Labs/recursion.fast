import SixCheckpointClaims

set_option autoImplicit false

namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.PhB Lvm6.Ty Lvm6.ProgB Lvm6.SPB
open Lvm.ASM (εS)
open scoped ENNReal

/-- The switch supplies one claim. The other four retain their serialized order. -/
abbrev PhaseOutput := StackClaim6 × List StackClaim6

noncomputable def openingPhase (Ti : TInst6) (x : Hdr) (yB : E2) : VerifierProgram PhaseOutput :=
  front Ti x yB >>= fun p ↦
  frobEndBSix (endClaim p.1.opening.2.2.2) (wBitOf p.2) >>= fun fin ↦
  pure (fin, afterFrob Ti p)

def eligibleStack (Ti : TInst6) (x : Hdr) (yB : E2) (q : Stack) : Prop :=
  spongeGood q ∧ childRelation Ti x yB q

def phaseHolds (out : PhaseOutput) (q : Stack) : Prop :=
  out.1.Holds 22 q ∧ ∀ c ∈ out.2, c.Holds 22 q

theorem phaseDoom (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : ComRegOk Ti)
    (x : Hdr) (yB : E2) :
    DoomSpec (openingPhase Ti x yB) (eligibleStack Ti x yB) phaseHolds := by
  apply K.doomSpec_of
  intro β _ C hst hcard stk R
  refine ⟨?_⟩
  unfold openingPhase
  refine ((frontSpec hst hcard stk R Ti hok hlay hc x yB).mono ?_ (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun p ↦ ?_
  · exact fun _ hd ↦ Doomed.mono hd fun _ h ↦ ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  let extra := fun q : β ↦ (∀ c ∈ afterFrob Ti p, c.Holds 22 (stk q)) ∧ R q
  refine ((frobEndSpecBSix hst hcard stk extra (endClaim p.1.opening.2.2.2) (wBitOf p.2)).mono
    ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun fin ↦ ?_
  · exact fun _ hd ↦ Doomed.mono hd fun q h ↦
      let h' := (afterFrobHolds Ti p (stk q)).mpr ⟨h.1,h.2.1⟩
      ⟨h'.1,h'.2,h.2.2⟩
  exact (Spec.ret (Post := fun out ↦ Doomed C (fun q ↦ phaseHolds out (stk q) ∧ R q))
    (fin, afterFrob Ti p)).mono (fun _ hd ↦ Doomed.mono hd fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem phaseMA (Ti : TInst6) (x : Hdr) (yB : E2) :
    RetAll (fun out : PhaseOutput ↦ out.1.Multiaffine 22 ∧ (∀ c ∈ out.2, c.Multiaffine 22) ∧ out.2.length = 4)
      (openingPhase Ti x yB) := by
  unfold openingPhase
  refine RetAll.bind (RetAll.of_forall (fun p ↦ ?_) _)
  apply RetAll.bind
  exact (frobEndB_maSix _ _).mono fun _ hm ↦ ⟨hm, afterFrobMA Ti p, rfl⟩

def phaseItems := (callerItems 13 ++ linkItemsB 13) ++ ([V.Item.E 1] ++ subTB.bus)

theorem frontFollows (L : List V.Lev) (Ti : TInst6) (x : Hdr) (yB : E2) :
    Follows (front Ti x yB) (opsOf L (callerItems 13 ++ linkItemsB 13) ++ [.rd]) := by
  unfold front
  exact Follows.bind' (sponge_follows L _ _ _) fun o ↦
    Follows.bind' (o₂ := []) (typed_follows _ _ _ o.wire) fun _ ↦ rfl

theorem phaseFollows (L : List V.Lev) (Ti : TInst6) (x : Hdr) (yB : E2) :
    Follows (openingPhase Ti x yB) (opsOf L phaseItems) := by
  unfold openingPhase phaseItems
  rw [opsOf_append, opsOf_append L [V.Item.E 1] subTB.bus, ← List.append_assoc]
  refine Follows.bind' (frontFollows L _ _ _) fun p ↦ ?_
  rw [← List.append_nil (opsOf L subTB.bus)]
  exact Follows.bind' (frobEndB_followsSix _ _ L) fun _ ↦ rfl

theorem phaseNC (Ti : TInst6) (x : Hdr) (yB : E2) : Stmt.noCommit (openingPhase Ti x yB) :=
  QK.nc_of_follows (phaseFollows [] Ti x yB) (QK.ops_nocap [] _
    (QK.allS_append (QK.allS_append (allS_caller 13) (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _))
      (QK.allS_append (by simp [QK.AllS,QK.simpleB]) (QK.allS_append (by simp [QK.AllS,QK.simpleB])
        (QK.allS_rep (by simp [QK.AllS,QK.simpleB]) _)))))

end Lvm6.KBB.Six
