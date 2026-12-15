-- H19 port of #140 G3R24NodeShape
import R15Node

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Lvm6.Node.R14

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Node.Fin Lvm6.QK Lvm6.QD Lvm6.BF R9T24

variable {c : Ctx} {M : Mem}

theorem hs_layBody24_shape (mode : IotaMode) (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) :
    Hs c M (layBody24 mode κ step q claim gate z one fs dotG) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layBody24
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (Lvm6.QK.hs_eqRounds6_len _ _ _) fun vp hvp ↦ ?_
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure ⟨hvp, _, _, rfl⟩

theorem hs_layBody24K_shape (mode : IotaMode) (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) :
    Hs c M (layBody24K mode κ step q claim gate z one fs dotG) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layBody24K
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (Lvm6.QK.hs_eqRounds6_len _ _ _) fun vp hvp ↦ ?_
  iterate 9 refine hs_bind_n fun _ ↦ ?_
  exact hs_pure ⟨hvp, _, _, rfl⟩

/-- **A layer keeps the point's length and hands on an `lt` claim** (gate on). -/
theorem hsA_layer24G_shape (mode : IotaMode) (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layer24G mode κ step q claim gate) fun o ↦
      o.point.length = claim.point.length ∧ ∃ pos β, o.w = .lt pos β := by
  unfold layer24G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  cases hcw : claim.w with
  | first rl =>
    simp only [layW24]
    exact hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_of_hs (hs_layBody24K_shape mode κ step q claim gate z one _ _)
  | lt pos β =>
    simp only [layW24]
    split_ifs
    · exact hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦ hsA_bind_n fun _ ↦
        hsA_of_hs (hs_layBody24_shape mode κ step q claim gate z one _ _)
    · exact hsA_failG hone hg

theorem hsA_lays24_shape (mode : IotaMode) (κ : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    ∀ (steps : List ℕ) (a : ℕ) (cl : ClaimC),
      HsA c M (lays24G mode κ steps a cl gate) fun os ↦
        (os.getLastD cl).point.length = cl.point.length ∧
        ((∃ p β, cl.w = .lt p β) ∨ steps ≠ [] → ∃ p β, (os.getLastD cl).w = .lt p β)
  | [], _, _ => hsA_pure ⟨rfl, fun h ↦ h.elim id fun hn ↦ (hn rfl).elim⟩
  | step :: steps, a, cl => by
    simp only [lays24G]
    refine hsA_bind (hsA_layer24G_shape mode κ step a cl gate hg) fun o ho ↦ ?_
    refine hsA_bind (hsA_lays24_shape mode κ gate hg steps _ o) fun os hps ↦ hsA_pure ?_
    rw [List.getLastD_cons]
    exact ⟨hps.1.trans ho.1, fun _ ↦ hps.2 (Or.inl ho.2)⟩

theorem hs_treeEndCore24_shape (κ q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) (hκ : 5 ≤ κ)
    (hpt : κ - 4 - 1 ≤ claim.point.length) :
    Hs c M (treeEndCoreK κ q claim pos β gate) fun o ↦ o.2.1.length = κ + 6 ∧ o.2.2.length = 64 := by
  unfold treeEndCoreK
  iterate 6 refine hs_bind_n fun _ ↦ ?_
  refine hs_bind (hs_sc2K_len _ 8 3 q _) fun lv hl ↦ ?_
  iterate 4 refine hs_bind_n fun _ ↦ ?_
  refine hs_pure ⟨?_, by simp [En.slC]⟩
  simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil, hl]
  omega

theorem hs_treeEndG24_shape (κ q : ℕ) (claim : ClaimC) (gate : Cell) (hκ : 5 ≤ κ)
    (hpt : κ - 4 - 1 ≤ claim.point.length) (hw : ∃ pos β, claim.w = .lt pos β) :
    Hs c M (treeEndGK κ q claim gate) fun o ↦ o.2.1.length = κ + 6 ∧ o.2.2.length = 64 := by
  obtain ⟨pos, β, hw⟩ := hw
  simp only [treeEndGK, hw]
  exact hs_treeEndCore24_shape κ q claim pos β gate hκ hpt

theorem hs_treeHead24_shape (κ a : ℕ) (hκ : 2 ≤ κ) :
    Hs c M (treeHeadG24 κ a) fun hd ↦ hd.ρ.length = κ - 1 := by
  unfold treeHeadG24
  iterate 7 refine hs_bind_n fun _ ↦ ?_
  refine hs_pure ?_
  simp only [List.length_cons, List.length_map, List.length_range]
  omega

theorem hsA_nativeTree24_shape (a : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (treeG24 .idRC false 17 (List.range 24) 18 a gate) fun o ↦
      o.en.2.1.length = 24 ∧ o.en.2.2.length = 64 := by
  unfold treeG24
  refine hsA_bind (hsA_of_hs (hs_treeHead24_shape 18 a (by decide))) fun hd hρ ↦ ?_
  refine hsA_bind (hsA_lays24_shape .idRC 17 gate hg (List.range 24) _ (claim24 hd)) fun os hps ↦ ?_
  have hcl : (os.getLastD (claim24 hd)).point.length = 14 := by
    rw [hps.1]
    simp only [claim24, List.length_drop, List.length_cons, hρ]
  refine hsA_bind (hsA_of_hs (hs_treeEndG24_shape 18 _ _ gate (by decide) (by
    rw [hcl]; decide) (hps.2 (Or.inr (by simp))))) fun en h ↦ hsA_pure h

structure OutShape24 (o : NodeOut24) : Prop where
  treePt : o.tree.en.2.1.length = 24
  treeS : o.tree.en.2.2.length = 64
  spPt : o.sp.pt.length = 19
  spS : o.sp.s.length = 64
  spV : o.sp.v.length = 25
  vals : o.link.vals.length = 4
  ry : o.ty.wire.ry.length = Lvm.Typed.yVars

theorem hsA_node6EB24_shape (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6EB24 Ti pubC ain yIn own ownY gate) OutShape24 := by
  unfold node6EB24
  refine hsA_bind (hsA_nativeTree24_shape aTree24 gate hg) fun t ht ↦ ?_
  refine hsA_bind (hsA_spG6_shape 13 aSp24 (by decide) gate hg) fun s hs ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_ksLinkG6_shape 13 10 lkB lkK1 lkK2 aLink24 gate)) fun l hl ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_ty6_shape Ti pubC ain yIn own ownY aTy24 gate)) fun y hy ↦ ?_
  exact hsA_pure ⟨ht.1, ht.2, hs.1, hs.2.1, hs.2.2, hl, hy⟩


#print axioms hsA_node6EB24_shape
end Lvm6.Node.R14
