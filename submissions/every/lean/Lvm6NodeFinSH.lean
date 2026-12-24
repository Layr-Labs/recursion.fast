-- New for every H(0) (Δ6 step 3): `Lvm6NodeFinS`'s shape lemmas at H(0): the lengths of `node6EH`'s output
-- cells (`OutShape`), from the H(0) generators' structure (generic in the batch size, the lanes and the gate).
import Lvm6NodeFinS
import Lvm6NodeQHarH

/-!
# The shape of `node6EH`'s output cells (`Lvm6NodeFinS` at H(0))

The sponge caller, the link and the typed phases are the leader's gadgets (`hsA_spG6Multi_shape`,
`hs_ksLinkG6_shape`, `hs_ty6_shape` apply as they are); the H(0) tree batch needs its own:
* **`hs_layBodyH_shape`**, **`hs_layer6GH_shape`**, **`hs_laysGH_shape`**: an H(0) layer keeps the claim's point
  length (no gate needed: the H(0) layer has no branch that refuses).
* **`hs_ltToLy_point`**: every branch of `ltToLy` keeps the claim's point; **`hsA_layers6GH_shape`**: the 24 layers
  keep it (layer 0 is the leader's `layer6G`, `hsA_layer6G_shape`).
* **`hs_treeEndCoreW_shape`**, **`hs_treeEndGH_shape`**: the H(0) end's slice point has `κ + 4` cells, its slice 64.
* **`hsA_treeG6H_shape`**, **`hsA_node6EH_shape`** (`OutShape`), **`outShape_n6H`**: on the deployed H(0) circuit,
  where its families' rows and assertions hold at `⟨nK, 0⟩` and the gate is on.
-/

set_option autoImplicit false

namespace Lvm6.Node.Fin

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep

variable {c : Ctx} {M : Mem}

/-! ## The H(0) layers -/

/-- **An H(0) layer's body keeps the point's length.** -/
theorem hs_layBodyH_shape (κ step q : ℕ) (claim : ClaimCH) (gate : Cell) (z one : C2) (fs : List C2) :
    Hs c M (layBodyH κ step q claim gate z one fs) fun o ↦ o.point.length = claim.point.length := by
  unfold layBodyH
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (Lvm6.QK.hs_eqRounds6_len _ _ _) fun vp hvp ↦ ?_
  iterate 6 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure hvp

/-- **An H(0) layer keeps the point's length.** -/
theorem hs_layer6GH_shape (κ step q : ℕ) (claim : ClaimCH) (gate : Cell) :
    Hs c M (layer6GH κ step q claim gate) fun o ↦ o.point.length = claim.point.length := by
  unfold layer6GH
  iterate 4 refine hs_bind_n fun _ ↦ ?_
  exact hs_layBodyH_shape κ step q claim gate _ _ _

/-- **The H(0) layers keep the point's length.** -/
theorem hs_laysGH_shape (κ : ℕ) (gate : Cell) : ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimCH),
    Hs c M (laysGH κ steps q claim gate) fun o ↦ o.point.length = claim.point.length
  | [], _, _ => hs_pure rfl
  | step :: steps, q, claim => by
    simp only [laysGH]
    exact hs_bind (hs_layer6GH_shape κ step q claim gate) fun o ho ↦
      hs_mono (hs_laysGH_shape κ gate steps _ o) fun _ h ↦ h.trans ho

/-- **`ltToLy` keeps the claim's point** (each of its three branches). -/
theorem hs_ltToLy_point (z one : C2) (claim : ClaimC) (gate : Cell) :
    Hs c M (ltToLy z one claim gate) fun o ↦ o.point = claim.point := by
  unfold ltToLy
  split
  · split_ifs
    · exact hs_bind_n fun _ ↦ hs_bind_n fun _ ↦ hs_pure rfl
    · exact hs_bind_n fun _ ↦ hs_pure rfl
  · exact hs_bind_n fun _ ↦ hs_pure rfl

/-- **The H(0) tree's 24 layers keep the point's length** (gate on). -/
theorem hsA_layers6GH_shape (κ q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layers6GH κ q claim gate) fun o ↦ o.point.length = claim.point.length := by
  unfold layers6GH
  refine hsA_bind (hsA_layer6G_shape κ 0 q claim gate hg) fun c1 hc1 ↦ ?_
  refine hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_ltToLy_point _ _ c1 gate)) fun h1 hh1 ↦ ?_
  exact hsA_of_hs (hs_mono (hs_laysGH_shape κ gate _ _ h1) fun _ h ↦ by rw [h, hh1, hc1.1])

/-! ## The H(0) end -/

/-- **The H(0) end core's slice point and slice** (`κ + 4`, `64` cells). -/
theorem hs_treeEndCoreW_shape (κ q : ℕ) (claim : ClaimC) (z one : C2) (ta bc : List C2) (gate : Cell)
    (hκ : 5 ≤ κ) (hpt : claim.point.length = κ - 4) :
    Hs c M (En.treeEndCoreW κ q claim z one ta bc gate) fun o ↦ o.2.1.length = κ + 4 ∧ o.2.2.length = 64 := by
  unfold En.treeEndCoreW
  iterate 3 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_sc2 8 q _) fun lv hlv ↦ ?_
  iterate 4 refine hs_bind_n fun _ ↦ ?_
  have hl := sc2_len hlv
  refine hs_pure ⟨?_, by simp [En.slC]⟩
  simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hl, hpt]
  omega

/-- **The H(0) end's slice point and slice.** -/
theorem hs_treeEndGH_shape (κ q : ℕ) (claim : ClaimCH) (gate : Cell) (hκ : 5 ≤ κ)
    (hpt : claim.point.length = κ - 4) :
    Hs c M (En.treeEndGH κ q claim gate) fun o ↦ o.2.1.length = κ + 4 ∧ o.2.2.length = 64 := by
  unfold En.treeEndGH
  iterate 3 refine hs_bind_n fun _ ↦ ?_
  exact hs_treeEndCoreW_shape κ q _ _ _ _ _ gate hκ hpt

/-! ## The H(0) tree batch and `OutShape` -/

/-- **The H(0) tree batch's slice point and slice** (`κ + 4` coordinates, 64 cells). -/
theorem hsA_treeG6H_shape (κ a : ℕ) (hκ : 5 ≤ κ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (treeG6H κ a gate) fun o ↦ o.pt.length = κ + 4 ∧ o.s.length = 64 := by
  unfold treeG6H
  refine hsA_bind (hsA_of_hs (hs_treeHeadG_shape κ a (by omega))) fun hd hhd ↦ ?_
  refine hsA_bind (hsA_layers6GH_shape κ _ _ gate hg) fun cl hcl ↦ ?_
  have hpt : cl.point.length = κ - 4 := by
    rw [hcl]
    simp only [claim0, List.length_drop, List.length_cons, hhd.1]
    omega
  exact hsA_bind (hsA_of_hs (hs_treeEndGH_shape κ _ cl gate hκ hpt)) fun en hen ↦ hsA_pure hen

/-- **`node6EH`'s output cells have `OutShape`'s lengths** (gate on). -/
theorem hsA_node6EH_shape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6EH Ti pubC ain yIn own ownY gate) OutShape := by
  unfold node6EH
  refine hsA_bind (hsA_treeG6H_shape 18 aTreeH (by norm_num) gate hg) fun t ht ↦ ?_
  refine hsA_bind (hsA_spG6Multi_shape 12 aSpH (by norm_num) gate hg) fun s hs ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_ksLinkG6_shape 12 10 Bh 3471 3936 aLinkH gate)) fun l hl ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_ty6_shape Ti pubC ain yIn own ownY aTyH gate)) fun y hy ↦ ?_
  exact hsA_pure ⟨ht.1, ht.2, hs.1, hs.2.1, hs.2.2, hl, hy⟩

/-- **`OutShape` on the deployed H(0) circuit**: where the deployed H(0) families' rows and assertions hold at
`⟨nK, 0⟩` and the gate is on. -/
theorem outShape_n6H {lay : Lvm.Typed.Lay} (hOk : OkAt c M (famQ6H lay) ⟨nK, 0⟩) (hg : gateC.val M = 1) :
    OutShape (n6H lay ⟨nK, 0⟩).1 :=
  hsA_node6EH_shape _ _ _ _ _ _ _ hg ⟨nK, 0⟩ (famQ6H_parts hOk).1.1 (famQ6H_parts hOk).1.2

end Lvm6.Node.Fin
