import SixCheckpointTyped
import Lvm6VTwBMA

set_option autoImplicit false

namespace Lvm6.KBB.Six
open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE gOps FollowsP fp_ret fp_e2Read fp_e2Sample opsOf_noLev)
open Lvm6.Ring Lvm6.FrobK
open Lvm.ASM (εS)
open scoped ENNReal

open Lvm6.ProgB Lvm6.SPB Lvm6.PhB Lvm6.Ride Lvm6.Ty Finset
noncomputable def frobClaimSix (sp : SlotClaim) (w : BitClaim) (μ : E2) (rl : List (E2 × E2)) : StackClaim6 :=
  ((FrobB.merge μ (slotB sp).push (bundleOf w)).halves rl).claim

/-- **The switch's claim is multiaffine** on 22 variables. -/
theorem frobClaim_maSix (sp : SlotClaim) (w : BitClaim) (μ : E2) (rl : List (E2 × E2)) : (frobClaimSix sp w μ rl).Multiaffine 22 :=
  FrobB.MA.claim (FrobB.MA.halves rl (FrobB.MA.merge (FrobB.MA.push (slotB_ma sp)) (bundleOf_ma 22 w) μ))

noncomputable def frobEndBSix (sp : SlotClaim) (w : BitClaim) : VerifierProgram StackClaim6 :=
  e2Sample gC1 >>= fun μ ↦ frobRounds 6 >>= fun rl ↦ pure (frobClaimSix sp w μ rl)

section Spec

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The Frobenius switch transfers doom** (`rf6`): from "the sponge's bit claim holds of the logical stack
`Dup.dupS q` and the planes' bit claim holds of `q`" to "the switch's stack claim holds of `q`". Seven groups of one
draw, each `errG 1 1` per candidate: the merge (`FrobB.merge_escape`) and the six halvings. -/
noncomputable def frobEndSpecBSix (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) (sp : SlotClaim) (w : BitClaim) :
    Spec (frobEndBSix sp w)
      (Doomed C (fun q ↦ (sp.Holds 22 (Dup.dupS (stk q)) ∧ w.Holds 22 (stk q)) ∧ R q))
      (fun cl h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q) ∧ R q) h) εS 0 0 :=
  (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard
      (fun q ↦ (sp.Holds 22 (Dup.dupS (stk q)) ∧ w.Holds 22 (stk q)) ∧ R q)
      (fun μ q ↦ (FrobB.merge μ (slotB sp).push (bundleOf w)).Holds 22 (stk q) ∧ R q) (errG gC1 1)
      (fun q hq ↦ esc_and (g := gC1) (A := sp.Holds 22 (Dup.dupS (stk q)) ∧ w.Holds 22 (stk q)) (R := R q)
        (A' := fun μ ↦ (FrobB.merge μ (slotB sp).push (bundleOf w)).Holds 22 (stk q)) (e := errG gC1 1)
        (fun hb ↦ FrobB.merge_escape (by norm_num) 22 (slotB sp).push (bundleOf w) rfl (stk q)
          (fun h ↦ hb ⟨(slotB_holds_iff sp _).mp ((FrobB.push_holds _ _).mp h.1),
            (bundleOf_holds 22 w _).mp h.2⟩)) hq) errG_c1).bind' fun μ ↦
    (frobRoundsSpec hst hcard stk R 6 (FrobB.merge μ (slotB sp).push (bundleOf w)) rfl).bind' fun rl ↦
      if hl : rl.length = 6 then
        (Spec.ret (Post := fun (cl : StackClaim6) h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q) ∧ R q) h)
            (frobClaimSix sp w μ rl)).mono
          (fun _ h ↦ Doomed.mono h.2 fun q ⟨hc, hR⟩ ↦
            ⟨(FrobB.holds_one (b := (FrobB.merge μ (slotB sp).push (bundleOf w)).halves rl)
              (by rw [FrobB.halves_n, hl]; show (64 : ℕ) / 2 ^ 6 = 1; norm_num) (stk q)).mpr hc, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Spec

/-- **The Frobenius switch's doom transfer** (WP S's `DoomSpec` form, on subsingleton candidate sets). -/
theorem frobEndDoomBSix (sp : SlotClaim) (w : BitClaim) :
    DoomSpec (frobEndBSix sp w) (fun q ↦ sp.Holds 22 (Dup.dupS q) ∧ w.Holds 22 q) (fun cl q ↦ cl.Holds 22 q) :=
  Lvm6.K.doomSpec_of fun _ hst hcard stk R ↦ ⟨frobEndSpecBSix hst hcard stk R sp w⟩

theorem fp_frobEndBSix (sp : SlotClaim) (w : BitClaim) : FollowsP (fun _ : StackClaim6 ↦ True) (frobEndBSix sp w) frobOpsB := by
  unfold frobEndBSix frobOpsB
  exact FollowsP.bind_eq (fp_e2Sample gC1) (fun μ _ ↦ FollowsP.bind_eq (fp_frobRounds 6)
    (fun rl _ ↦ fp_ret (P := fun _ : StackClaim6 ↦ True) _ trivial) (List.append_nil _)) rfl

/-- **The Frobenius switch follows `subTB.bus`.** -/
theorem frobEndB_followsSix (sp : SlotClaim) (w : BitClaim) (levs : List Lvm6.V.Lev) :
    Follows (frobEndBSix sp w) (opsOf levs subTB.bus) := by
  rw [← frobOpsB_eq levs]
  exact (fp_frobEndBSix sp w).follows

theorem nc_frobEndBSix (sp : SlotClaim) (w : BitClaim) : (frobEndBSix sp w).NoCommit := by
  unfold frobEndBSix
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (nc_frobRounds 6) fun _ ↦ trivial

/-- **The Frobenius switch commits nothing.** -/
theorem frobEndB_ncSix (sp : SlotClaim) (w : BitClaim) : Lvm6.Stmt.noCommit (frobEndBSix sp w) :=
  fun _ _ hl ↦ (nc_frobEndBSix sp w).reach_commits hl

/-- **The switch's output is multiaffine** on every return. -/
theorem frobEndB_maSix (sp : SlotClaim) (w : BitClaim) : RetAll (fun cl : StackClaim6 ↦ cl.Multiaffine 22) (frobEndBSix sp w) := by
  unfold frobEndBSix
  refine RetAll.bind (RetAll.of_forall (fun μ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun rl ↦ ?_) _)
  exact frobClaim_maSix sp w μ rl

theorem middleMA (r sl : List E2) (c : E2) : (middleClaim r sl c).Multiaffine 22 := by
  apply IsMA.multiaffine
  have hm (m : ℕ) : IsMA 22 (oldWeight r sl m) := isMA_cOutD 22 _
  exact ((isMA_finsetSum _ _ fun m _ => (hm m).smul _).add ((hm 4).smul _)).add ((hm 7).smul _)

/-- The four linear claims after the two OOD points and the Frobenius claim. -/
noncomputable def afterFrob (Ti : TInst6) (p : SpongeOut × OutB) : List StackClaim6 :=
  [middleClaim p.1.opening.1 p.1.opening.2.2.1.sl p.1.opening.2.2.1.cout, cLinkD p.1.link,
   leafClaimB p.1.acc, region Ti p.2.ry2 (sumF p.2.rv)]

theorem afterFrobMA (Ti : TInst6) (p : SpongeOut × OutB) :
    ∀ c ∈ afterFrob Ti p, c.Multiaffine 22 := by
  intro c hc
  simp only [afterFrob,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact middleMA _ _ _
  · exact (isMA_cLinkD _).multiaffine
  · exact leafClaimB_multiaffine _
  · exact (isMA_region Ti _ _ 22).multiaffine

theorem afterFrobHolds (Ti : TInst6) (p : SpongeOut × OutB) (q : Stack) :
    p.1.Holds q ∧ typedHolds Ti p.2 q ↔
      ((endClaim p.1.opening.2.2.2).Holds 22 (Dup.dupS q) ∧ (wBitOf p.2).Holds 22 q) ∧
        ∀ c ∈ afterFrob Ti p, c.Holds 22 q := by
  constructor
  · rintro ⟨⟨he,hm,hl,ha⟩,hw,hr⟩
    refine ⟨⟨he,hw⟩,?_⟩
    intro c hc
    simp only [afterFrob,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hm
    · exact hl
    · exact ha
    · exact hr
  · rintro ⟨⟨he,hw⟩,h⟩
    simp only [afterFrob,List.forall_mem_cons] at h
    exact ⟨⟨he,h.1,h.2.1,h.2.2.1⟩,hw,h.2.2.2.1⟩

end Lvm6.KBB.Six
