import FourCheckpointPhysical

set_option autoImplicit false

namespace Lvm6.KBB.Four
open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm Lvm6.ProgB Lvm6.SPB Lvm6.PhB Lvm6.Ride Lvm6.Ty
open Lvm6.Ring Lvm6.FrobK
open Lvm.ASM (εS)
open scoped ENNReal

noncomputable def frobClaimFour (sp : Boundary) (w : BitClaim) (μ : E2) (rl : List (E2 × E2)) : StackClaim6 :=
  ((FrobB.merge μ (physicalBundle sp) (bundleOf w)).halves rl).claim

/-- **The switch's claim is multiaffine** on 22 variables. -/
theorem frobClaim_maFour (sp : Boundary) (w : BitClaim) (μ : E2) (rl : List (E2 × E2)) : (frobClaimFour sp w μ rl).Multiaffine 22 :=
  FrobB.MA.claim (FrobB.MA.halves rl (FrobB.MA.merge (physicalBundle_ma sp) (bundleOf_ma 22 w) μ))

noncomputable def frobEndBFour (sp : Boundary) (w : BitClaim) : VerifierProgram StackClaim6 :=
  e2Sample gC1 >>= fun μ ↦ frobRounds 6 >>= fun rl ↦ pure (frobClaimFour sp w μ rl)

section Spec

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The Frobenius switch transfers doom** (`rf6`): from "the sponge's bit claim holds of the logical stack
`Dup.dupS q` and the planes' bit claim holds of `q`" to "the switch's stack claim holds of `q`". Seven groups of one
draw, each `errG 1 1` per candidate: the merge (`FrobB.merge_escape`) and the six halvings. -/
noncomputable def frobEndSpecBFour (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) (sp : Boundary) (hp : sp.point.length = 16) (w : BitClaim) :
    Spec (frobEndBFour sp w)
      (Doomed C (fun q ↦ (sp.CycleHolds true 0 (logicalStack (stk q)) ∧ w.Holds 22 (stk q)) ∧ R q))
      (fun cl h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q) ∧ R q) h) εS 0 0 :=
  (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard
      (fun q ↦ (sp.CycleHolds true 0 (logicalStack (stk q)) ∧ w.Holds 22 (stk q)) ∧ R q)
      (fun μ q ↦ (FrobB.merge μ (physicalBundle sp) (bundleOf w)).Holds 22 (stk q) ∧ R q) (errG gC1 1)
      (fun q hq ↦ esc_and (g := gC1) (A := sp.CycleHolds true 0 (logicalStack (stk q)) ∧ w.Holds 22 (stk q)) (R := R q)
        (A' := fun μ ↦ (FrobB.merge μ (physicalBundle sp) (bundleOf w)).Holds 22 (stk q)) (e := errG gC1 1)
        (fun hb ↦ FrobB.merge_escape (by norm_num) 22 (physicalBundle sp) (bundleOf w) rfl (stk q)
          (fun h ↦ hb ⟨(physicalBundle_holds sp hp _).mp h.1,
            (bundleOf_holds 22 w _).mp h.2⟩)) hq) errG_c1).bind' fun μ ↦
    (frobRoundsSpec hst hcard stk R 6 (FrobB.merge μ (physicalBundle sp) (bundleOf w)) rfl).bind' fun rl ↦
      if hl : rl.length = 6 then
        (Spec.ret (Post := fun (cl : StackClaim6) h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q) ∧ R q) h)
            (frobClaimFour sp w μ rl)).mono
          (fun _ h ↦ Doomed.mono h.2 fun q ⟨hc, hR⟩ ↦
            ⟨(FrobB.holds_one (b := (FrobB.merge μ (physicalBundle sp) (bundleOf w)).halves rl)
              (by rw [FrobB.halves_n, hl]; show (64 : ℕ) / 2 ^ 6 = 1; norm_num) (stk q)).mpr hc, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Spec

theorem fp_frobEndBFour (sp : Boundary) (w : BitClaim) : FollowsP (fun _ : StackClaim6 ↦ True) (frobEndBFour sp w) frobOpsB := by
  unfold frobEndBFour frobOpsB
  exact FollowsP.bind_eq (fp_e2Sample gC1) (fun μ _ ↦ FollowsP.bind_eq (fp_frobRounds 6)
    (fun rl _ ↦ fp_ret (P := fun _ : StackClaim6 ↦ True) _ trivial) (List.append_nil _)) rfl

/-- **The Frobenius switch follows `subTB.bus`.** -/
theorem frobEndB_followsFour (sp : Boundary) (w : BitClaim) (levs : List Lvm6.V.Lev) :
    Follows (frobEndBFour sp w) (opsOf levs subTB.bus) := by
  rw [← frobOpsB_eq levs]
  exact (fp_frobEndBFour sp w).follows

theorem nc_frobEndBFour (sp : Boundary) (w : BitClaim) : (frobEndBFour sp w).NoCommit := by
  unfold frobEndBFour
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (nc_frobRounds 6) fun _ ↦ trivial

/-- **The Frobenius switch commits nothing.** -/
theorem frobEndB_ncFour (sp : Boundary) (w : BitClaim) : Lvm6.Stmt.noCommit (frobEndBFour sp w) :=
  fun _ _ hl ↦ (nc_frobEndBFour sp w).reach_commits hl

/-- **The switch's output is multiaffine** on every return. -/
theorem frobEndB_maFour (sp : Boundary) (w : BitClaim) : RetAll (fun cl : StackClaim6 ↦ cl.Multiaffine 22) (frobEndBFour sp w) := by
  unfold frobEndBFour
  refine RetAll.bind (RetAll.of_forall (fun μ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun rl ↦ ?_) _)
  exact frobClaim_maFour sp w μ rl

end Lvm6.KBB.Four
