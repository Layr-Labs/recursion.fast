-- New for every H(0) (Δ6 step 3): CB-1 at H(0), the tree batch gadget re-executes `treeProgH`: S4
-- `TreeHarStmtH treeG6H` (`treeHarH`).
import Lvm6QKLayHarH
import Lvm6QKEndHarH

/-!
# CB-1 at H(0) (DESIGN-D5 §8 step 3, S4)

* **`treeRestH`**, **`treeProgH_head`**: `treeProgH κ` is the leader's head reads `treeHeadProg κ` followed by
  `treeRestH κ` (`treeLayersH` on the first claim, then `treeEnd6`), as `treeProg_head` splits `treeProg`.
* **`treeHarH : TreeHarStmtH treeG6H`**: `treeHar`'s proof with `layers6GH_runs` (24 layers, the H(0) ones after
  layer 0) and `En.treeEndGH_har` (the end on an H(0) claim); the items split by `treeItemsH_split`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-- The rest of `treeProgH` after its head (proof helper): the 24 H(0)-format layers on the first claim, then the
input end (`treeRest` with `treeLayersH`). -/
def treeRestH (κ : ℕ) (v : HeadV) : VerifierProgram Lvm6.K.TreeOut :=
  treeLayersH κ
    (firstClaimT (v.2.2.2.1 :: v.2.1) (v.2.2.2.2.2.take 2 ++ [0, 0, 0]) (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)) >>=
    fun claim ↦
  treeEnd6 κ claim >>= fun en ↦
  pure ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1, ⟨v.2.2.2.2.2, claim⟩, en⟩

/-- **`treeProgH κ` is its head followed by the rest.** -/
theorem treeProgH_head (κ : ℕ) : treeProgH κ = treeHeadProg κ >>= treeRestH κ := by
  simp only [treeProgH, treeHeadProg, treeRestH, kHead6H, bind_assoc, pure_bind]

/-- **S4, CB-1 at H(0): the H(0) tree batch gadget re-executes `treeProgH κ`.** -/
theorem treeHarH : TreeHarStmtH treeG6H := by
  refine fun κ hκ a gate ↦ (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  rw [treeItemsH_split κ, layItems_append, layItems_append (P17H.layerTape κ ++ rep 23 (P17H.layerTapeH κ)),
    treeProgH_head]
  unfold treeG6H
  refine hsA_bind (hsA_of_hs (treeHead_runs (c := c) (M := M) κ a)) fun hd hhd ↦ ?_
  refine hsA_mono (hsA_forall (R := fun v ↦ HeadRep M hd v ∧ v = headVals M κ a) fun v hv ↦ ?_)
    fun o h ↦ runs_bind (runs_and hhd (runs_treeHead M κ a)) h
  obtain ⟨⟨hδ, hρ, hdd, hu, ho, hrl, hlan, hmu, hval⟩, hvv⟩ := hv
  have hρl : v.2.1.length = κ - 1 := by rw [hvv]; simp [headVals, draws]; omega
  have hrep0 := claim0_rep (M := M) hd.value hd.mu (hd.u :: hd.ρ) hd.rlane
    (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)
    (by rw [hmu, List.map_cons, hu, hρ, hrl]) (by rw [hval, List.map_cons, hu, hρ, hrl])
  rw [List.map_cons, hu, hρ, hrl] at hrep0
  have hpt0 : (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length = κ - 4 := by
    have h1 := congrArg List.length hρ
    simp only [List.length_map] at h1
    simp only [claim0, List.length_drop, List.length_cons]
    omega
  unfold treeRestH
  refine hsA_bind (layers6GH_runs κ hκ _ _ gate hg hpt0 _ hrep0 _ rfl) fun cl hcl ↦ ?_
  refine hsA_bind (hsA_forall (R := fun cl' ↦ ClaimRepH M cl cl' ∧ cl.point.length = κ - 4 ∧ LyS cl)
    fun cl' h ↦ En.treeEndGH_har κ _ cl gate hg cl' h.1) fun en hen ↦ hsA_pure ?_
  refine runs_bind hcl fun cl' hcl' ↦
    runs_bind' (List.append_nil _).symm (hen cl' hcl') fun e he ↦ runs_pure ?_
  exact ⟨hδ, hρ, hdd, hu, he.2.1, he.2.2⟩

end Lvm6.QK
