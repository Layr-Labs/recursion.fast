-- New for every H(0) (Δ6 step 3): the tree's input end on an H(0) claim re-executes `treeEnd6`: S3
-- `TreeEndHHarStmt treeEndGH` (`treeEndCoreW_har`, `treeEndGH_har`).
import Lvm6QKTreeH
import Lvm6StmtQH

/-!
# The H(0) tree end (DESIGN-D5 §8 step 3, S3)

* **`treeEndCoreW_har`**: `treeEndCoreW` on weight factors `ta`, `bc` holding `eq(a)` and `B` re-executes `treeEnd6`
  for a claim whose weights are `Lᵀ(eq(a) ⊗ B)`. This is `treeEndCore_har`'s body after its `wDataG` step, which only
  ever used those two facts about `wDataG`'s output; the core reads the claim's value, `μ` and point only.
* **`treeEndGH_har`** (`treeEndGH_stmt : TreeEndHHarStmt treeEndGH`): on an H(0) claim, `ta = eq(pHi)` and
  `bc = Y`, whose weights `wOfH` are exactly `Lᵀ(eq(pHi) ⊗ Y)`.
-/

set_option autoImplicit false

namespace Lvm6.QK.En

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1
open Lvm6 (Item rep rnd)
open Finset

variable {c : Ctx} {M : Mem}

/-- **The end on given weight factors re-executes `treeEnd6`** (`treeEndCore_har` after `wDataG`). -/
theorem treeEndCoreW_har {κ : ℕ} (q : ℕ) (claim : ClaimC) {z one : C2} (hz0 : z.val M = 0)
    (hone : one.val M = 1) (ta bc : List C2) (a B : List E2) (hta : ta.map (ev2 M) = eqKernelF a)
    (hbc : bc.map (ev2 M) = B) (gate : Cell) (hg : gate.val M = 1) (cl : KClaim E2)
    (hv : ev2 M claim.value = cl.value) (hmu : claim.mu.map (ev2 M) = cl.mu)
    (hpoint : claim.point.map (ev2 M) = cl.point) (hwts : cl.weights = linearTransposeF (prodWG (eqAtG a) B)) :
    HsA c M (treeEndCoreW κ q claim z one ta bc gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  have hz := ev2_of_zero hz0
  unfold treeEndCoreW
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta bc _ _ hta hbc cPbits (by simp [cPbits]))) fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz ta bc _ _ hta hbc cLbits (by simp [cLbits]))) fun cwl hcwl ↦ ?_
  rw [← hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q v') (hs_sc2 8 q v')))
    fun lv hlv ↦ ?_
  obtain ⟨hom, homs, -⟩ := hlv
  have hlen : lv.1.length = 8 := by rw [homs, List.length_map, sc2Ans_length]
  have hlen4 : (lv.1.drop 4).length = 4 := by simp [hlen]
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun ml hml ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeTotG hz0 hone ta bc (slC 8 q) _ _ hta hbc _ (lv.1.drop 4) hlen4))
    fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk := chk_of_assert he hE
  rw [hml, List.map_take, hmu, htot, List.map_drop, List.drop_drop, ev2_getDz hz, hpoint, ← hwts, slC_ev2] at hchk
  have hgd4 : ((lv.1.map (ev2 M)).drop 4).getD 0 0 = (lv.1.map (ev2 M)).getD 4 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hgd4] at hchk
  intro hpw evs hev
  rw [show layItems treeEndItems q = layItems (rep 8 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 8) ++ []) by
    rw [treeEndItems, layItems_append, layEnd_repR', List.append_nil]] at hpw hev
  rw [hv'] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 8)) fun s hs ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_, ?_, ?_⟩)
    hpw evs hev
  · rw [hlvv.1, hlvv.2, hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, hpoint, hlvv.1, hz]
  · exact (slC_ev2 8 q).trans hs.symm

/-- **S3 at the gadget**: the tree end on an H(0) claim re-executes `treeEnd6`, its check included. -/
theorem treeEndGH_har (κ q : ℕ) (claim : ClaimCH) (gate : Cell) (hg : gate.val M = 1) (cl : KClaim E2)
    (hrep : ClaimRepH M claim cl) :
    HsA c M (treeEndGH κ q claim gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨hv, hmu, hpoint, hwts⟩ := hrep
  unfold treeEndGH
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hsE_eqTab hz0 hone claim.pHi)) fun ta hta ↦ ?_
  exact treeEndCoreW_har q _ hz0 hone ta claim.Y _ _ hta rfl gate hg cl hv hmu hpoint hwts.symm

/-- **S3 discharged**: `TreeEndHHarStmt treeEndGH`. -/
theorem treeEndGH_stmt : TreeEndHHarStmt treeEndGH :=
  fun κ _ q claim gate _ _ hg _ _ cl hrep ↦ treeEndGH_har κ q claim gate hg cl hrep

end Lvm6.QK.En
