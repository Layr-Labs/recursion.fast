import G3PArithmetic
import T24Core

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace R9T24

open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1
open Lvm6.QK hiding ev2_getDz
open Lvm6.QK.En
open Lvm6 (rep rnd)
open Finset

variable {c : Ctx} {M : Mem}

/-- With point length `κ−4`, the parent's segment lookup defaults to zero. -/
theorem hs_vG24 (κ : ℕ) {z : C2} (hz : ev2 M z = 0) (claim : ClaimC) (cl : KClaim E2)
    (hv : ev2 M claim.value = cl.value) (hmu : claim.mu.map (ev2 M) = cl.mu)
    (hpoint : claim.point.map (ev2 M) = cl.point) (cwp cwl : C2)
    (hp : ev2 M cwp = cW cl.weights cPbits) (hl : ev2 M cwl = cW cl.weights cLbits)
    (hpt : cl.point.length = κ - 4) :
    Hs c M (vG24 κ z claim cwp cwl) fun r ↦ ev2 M r = treeV' (κ - 4) cl := by
  unfold vG24
  refine hs_bind (hsE_sum z claim.mu) fun msum hmsum ↦ hs_bind (hsE_add _ _) fun d hd ↦
    hs_bind (hsE_mul _ _ _) fun inner hinner ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  simp only [hr, hinner, hd, hmsum, hz, hmu, hp, hl, hv, ev2_getDz hz, hpoint, treeV', G3P.tapeSegmentDefault hpt]
  ring

theorem hs_rotTabsG24 {z : C2} (hz : ev2 M z = 0) (sl ta : List C2) (A : ℕ → E2)
    (hA : ∀ k, ev2 M (ta.getD k z) = A k) :
    Hs c M (rotTabsG24 z sl ta) fun R ↦
      R.1.map (ev2 M) = (List.range 64).map (rotSumG (uHi (sl.map (ev2 M))) A) ∧
      R.2.map (ev2 M) = (List.range 64).map (rotSumG (uLo (sl.map (ev2 M))) A) := by
  unfold rotTabsG24
  refine hs_bind (hsE_mapB _ (rotSumG (uHi (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr, hz, zero_add, ev2_dot_range, rot_hi]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA, ev2_getDz hz]) fun rh hrh ↦
    hs_bind (hsE_mapB _ (rotSumG (uLo (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr, hz, zero_add, ev2_dot_range, rot_lo]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA, ev2_getDz hz]) fun rl hrl ↦ hs_pure ⟨hrh, hrl⟩

theorem hs_treeTotG24 {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (ta bc sl : List C2)
    (a B : List E2) (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B)
    (rtop : C2) (ϱ : List C2) (hϱ : ϱ.length = 11) :
    Hs c M (treeTotG24 z one ta bc sl rtop ϱ) fun r ↦ ev2 M r =
      ∑ x ∈ range 64, treeWt 0 (ev2 M rtop) ((ϱ.map (ev2 M)).getD 4 0)
        (linearTransposeF (prodWG (eqAtG a) B)) ((ϱ.map (ev2 M)).drop 5) x *
          (sl.map (ev2 M)).getD x 0 := by
  have hz := ev2_of_zero hz0
  have hA : ∀ k, ev2 M (ta.getD k z) = eqAtG a k := fun k ↦ by rw [ev2_getDz hz, hta]; rfl
  have hRf : ∀ (Rc : List C2) (u : ℕ → E2),
      Rc.map (ev2 M) = (List.range 64).map (rotSumG u (eqAtG a)) →
        ∀ k, ev2 M (Rc.getD (k % 64) z) = rotSumG u (eqAtG a) k := fun Rc u h k ↦ by
    rw [ev2_getDz hz, h, getD_range_map _ _ (Nat.mod_lt k (by norm_num : (64 : ℕ) > 0)), rotSum_mod']
  have hϱs : ((ϱ.map (ev2 M)).drop 5).length = 6 := by simp [hϱ]
  unfold treeTotG24
  refine hs_bind (hs_rotTabsG24 hz sl ta _ hA) fun R hR ↦ ?_
  obtain ⟨h1, h2⟩ := hR
  refine hs_bind (hsE_eqTab hz0 hone _) fun te hte ↦ ?_
  rw [List.map_drop] at hte
  have hrh : (fun k ↦ ev2 M (R.1.getD (k % 64) z)) = rotSumG (uHi (sl.map (ev2 M))) (eqAtG a) :=
    funext (hRf R.1 _ h1)
  have hrl : (fun k ↦ ev2 M (R.2.getD (k % 64) z)) = rotSumG (uLo (sl.map (ev2 M))) (eqAtG a) :=
    funext (hRf R.2 _ h2)
  refine hs_bind (hsE_mapB _ (XF (eqAtG a) B (sl.map (ev2 M))) (List.range 8) fun o _ ↦
      hs_bind (Lvm6.QK.hs_laneFormG hz0 bc B hbc (fun k ↦ R.1.getD (k % 64) z) o) fun x hx ↦
      hs_bind (Lvm6.QK.hs_laneFormG hz0 bc B hbc (fun k ↦ R.2.getD (k % 64) z) (o + 1)) fun y hy ↦
      hs_mono (hsE_add x y) fun r hr ↦ by rw [hr, hx, hy, hrh, hrl, XF]) fun X hX ↦ ?_
  refine hs_bind (hsE_dot _ _) fun T1 hT1 ↦ hs_bind (hsE_dot _ _) fun T2 hT2 ↦
    hs_bind (hsE_one _) fun rtop1 hrtop1 ↦ hs_bind (hsE_one _) fun ϱtop1 hϱtop1 ↦
    hs_bind (hsE_mul _ _ _) fun cP hcP ↦ hs_bind (hsE_mul _ _ _) fun cL hcL ↦
    hs_bind (hsE_mul _ _ _) fun a1 ha1 ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  have hT1' : ev2 M T1 = ∑ o ∈ range 8, (eqKernelF ((ϱ.map (ev2 M)).drop 5)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o := by
    rw [hT1, hz, zero_add, ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz, ev2_getDz hz, hte, hX, getD_range_map _ _ (Finset.mem_range.mp ho)]
  have hT2' : ev2 M T2 = ∑ o ∈ range 4, (eqKernelF ((ϱ.map (ev2 M)).drop 5)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o := by
    rw [hT2, hz, zero_add, ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz, ev2_getDz hz, hte, hX,
        getD_range_map _ _ (show o < 8 by have := Finset.mem_range.mp ho; omega)]
  rw [treeSum _ _ _ _ _ _ _ hϱs]
  simp only [hr, ha1, hT1', hT2', hcL, hcP, hrtop1, hϱtop1, hz, ev2_getDz hz,
    add_zero, one_mul, zero_mul]
  exact add_comm _ _

theorem treeEndCore24_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell)
    (hg : gate.val M = 1) (hw : claim.w = .lt pos β) (hpl : pos.length = 11) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) (hpt : claim.point.length = κ - 4) :
    HsA c M (treeEndCore24 κ q claim pos β gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6K (κ - 4) cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨hv, hmu, hpoint, hwts⟩ := hrep
  rw [hw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
  unfold treeEndCore24
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz := ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd hwd ↦ ?_
  obtain ⟨hta, hbc⟩ := hwd
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cPbits (by simp [cPbits])))
    fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cLbits (by simp [cLbits])))
    fun cwl hcwl ↦ ?_
  rw [hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG24 κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl (by rwa [← hpoint, List.length_map]))) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (sc2K_runs (c := c) 2 (by norm_num) hz0 8 3 q v')) fun lv hlv ↦ ?_
  obtain ⟨hom, hlen⟩ := hlv
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun mf hmf ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeTotG24 hz0 hone wd.1 wd.2 (slC 11 q) _ _ hta hbc _ lv.1 hlen))
    fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk := chk_of_assert he hE
  rw [hmf, htot, ev2_getDz hz, hpoint, hwts, slC_ev2, hmu, List.map_take] at hchk
  have hseg : cl.point.getD (κ - 4) 0 = 0 := by
    apply G3P.tapeSegmentDefault
    rwa [← hpoint, List.length_map]
  intro hpw evs hev
  rw [show layItems treeEndItems q = layItems (rep 11 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 11) ++ []) by
    rw [treeEndItems, layItems_append, layEnd_repR', List.append_nil]] at hpw hev
  rw [hv'] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 11)) fun s hs ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_, ?_, ?_⟩)
    hpw evs hev
  · rw [hlvv.1, hlvv.2, hs, hseg]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, hpoint,
      ev2_getDz hz, hlvv.1]
  · exact (slC_ev2 11 q).trans hs.symm

/-- K1b: the parent's tree end with its rounds 9–11 vacuous (`treeEndCoreK`) re-executes `treeEnd6K`. -/
theorem treeEndCoreK_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell)
    (hg : gate.val M = 1) (hw : claim.w = .lt pos β) (hpl : pos.length = 11) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (treeEndCoreK κ q claim pos β gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6K (κ - 4) cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨hv, hmu, hpoint, hwts⟩ := hrep
  rw [hw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
  unfold treeEndCoreK
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz := ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd hwd ↦ ?_
  obtain ⟨hta, hbc⟩ := hwd
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cPbits (by simp [cPbits])))
    fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cLbits (by simp [cLbits])))
    fun cwl hcwl ↦ ?_
  rw [hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (sc2K_runs (c := c) 2 (by norm_num) hz0 8 3 q v')) fun lv hlv ↦ ?_
  obtain ⟨hom, hlen⟩ := hlv
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun mf hmf ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeTotG hz0 hone wd.1 wd.2 (slC 11 q) _ _ hta hbc _ _ lv.1 hlen))
    fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk := chk_of_assert he hE
  rw [hmf, htot, ev2_getDz hz, ev2_getDz hz, hpoint, hwts, slC_ev2, hmu, List.map_take] at hchk
  intro hpw evs hev
  rw [show layItems treeEndItems q = layItems (rep 11 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 11) ++ []) by
    rw [treeEndItems, layItems_append, layEnd_repR', List.append_nil]] at hpw hev
  rw [hv'] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 11)) fun s hs ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_, ?_, ?_⟩)
    hpw evs hev
  · rw [hlvv.1, hlvv.2, hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, hpoint,
      ev2_getDz hz, hlvv.1]
  · exact (slC_ev2 11 q).trans hs.symm

/-- Reuse the existing end HAR for the full gadget and validate the trimmed gadget against the same program. -/
theorem treeEnd24_har (slimEnd : Bool) (κ q : ℕ) (claim : ClaimC) (gate : Cell)
    (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (hlt : LtS claim.w)
    (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (if slimEnd then treeEndG24 κ q claim gate else treeEndGK κ q claim gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6K (κ - 4) cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨pos, β, hw, hpl⟩ := hlt
  cases slimEnd
  · simpa only [Bool.false_eq_true, ↓reduceIte, treeEndGK, hw] using
      (treeEndCoreK_har (c := c) (κ := κ) q claim pos β gate hg hw hpl cl hrep)
  · simpa only [↓reduceIte, treeEndG24, hw] using
      (treeEndCore24_har (c := c) q claim pos β gate hg hw hpl cl hrep hpt)

end R9T24
