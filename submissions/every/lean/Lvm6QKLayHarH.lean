-- New for every H(0) (Δ6 step 3): the H(0) layer gadget's HARs: S1
-- `LayerHHarStmt layer6GH` (`layBodyH_har`, `layer6GH_har'`), and the tree's 24 layers (`laysGH_runs`,
-- `layers6GH_runs`).
import Lvm6StmtQH
import Lvm6QKLaneG
import Lvm6VTwA

/-!
# The H(0) layer gadget re-executes `layer6H` (DESIGN-D5 §8 step 3)

* S2 (`LtToLyStmt`) is already proved, as `ltToLy_har` (`Lvm6QKLaneG`); it is used here as is.
* **`layBodyH_har`**: `layBodyH` re-executes `K.layer6H κ step` on `P17H.layerTapeH κ`'s lanes. The product check
  and the pack rounds are `layBody_har`'s; the six `z` rounds are `sc4_runs`, the three slot rounds `sc2_runs`;
  `W'` is the readout `laneRead (eq p_z) w` (`laneRead_lt`, from `lane_dotG`), `Y'` is `hLaneW` (`hs_hLaneWG`), the
  next value `nextValueH` (`hs_nextValueG`), and the next weights `Lᵀ(eq(p_z) ⊗ Y')` are `outerUGF`'s
  (`prodWG_eq_outerUGF`).
* **`layer6GH_har'`** (S1, `layer6GH_stmt : LayerHHarStmt layer6GH`): the iota weights from `ltIotaG` on `Y`,
  `eq(pHi)`, then `layBodyH_har`.
* **`laysGH_runs`**, **`layers6GH_runs`**: the H(0) layers at `steps` re-execute `layers6H κ steps`; the tree's 24
  layers re-execute `treeLayersH κ` (layer 0 `layer6G_harF`, then `ltToLy_har`, then 23 H(0) layers).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters (E2)
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.H
open Lvm.Q1 (iotaPos eqAtG prodWG rotSumG laneFormF lane_dotG)
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-! ## The algebra of the H(0) readout and weights -/

theorem eqKernelAF_getD_eq (p : List E2) (i : ℕ) : (eqKernelAF p).getD i 0 = (eqKernelF p).getD i 0 := by
  rw [Lvm6.V.arr_getD_toList, Lvm6.V.eqKernelAF_toList]

/-- **The readout of transposed product weights**: lane `l`'s `Σ_z eq(pz, z) · w(64l + z)` is its lane form. -/
theorem laneRead_lt (pz a B : List E2) {l : ℕ} (hl : l < 25) :
    (laneRead (eqKernelAF pz) (linearTransposeF (prodWG (eqAtG a) B))).getD l 0 =
      laneFormF B (rotSumG (eqAtG pz) (eqAtG a)) l := by
  rw [← lane_dotG (eqAtG a) (eqAtG pz) B hl, laneRead, Lvm6.V.getD_map_range _ hl]
  simp only [eqAtG, eqKernelAF_getD_eq]

/-- The readout has 25 lanes. -/
theorem laneRead_ge (eqZ : Array E2) (w : List E2) {l : ℕ} (hl : 25 ≤ l) : (laneRead eqZ w).getD l 0 = 0 := by
  simp [laneRead, Array.getD_eq_getD_getElem?, Nat.not_lt.mpr hl]

/-- Product weights on `eq(p)` are `outerUGF`'s outer product with `eq(p)`'s array. -/
theorem prodWG_eq_outerUGF (p : List E2) (Yc : Array E2) :
    prodWG (eqAtG p) ((List.range 25).map fun L ↦ Yc.getD L 0) = outerUGF (eqKernelAF p) Yc := by
  unfold prodWG outerUGF
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j < 1600 := List.mem_range.mp hj
  rw [getD_map_range _ (by omega), eqAtG, eqKernelAF_getD_eq]

theorem hs_sc2_len (R q : ℕ) (claim : C2) : Hs c M (sc2 R q claim) fun o ↦ o.1.length = R :=
  hs_mono (hs_sc2 R q claim) fun o h ↦ by rw [h.1]; simp [sc2Ans]

theorem scal_two (a : ℕ) : scal M a 2 = [ev2 M (ld2 a), ev2 M (ld2 (a + 2))] := by
  simp [scal, List.range_succ]

/-! ## S1: one H(0) layer -/

/-- **The H(0) body re-executes `layer6H`**, its product check included. -/
theorem layBodyH_har (κ : ℕ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimCH)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (hly : LyS claim) (cl : KClaim E2)
    (hrep : ClaimRepH M claim cl) {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0) :
    HsA c M (layBodyH κ step q claim gate z one fs) fun o ↦
      Runs M (layItems (P17H.layerTapeH κ) q) (layer6H κ step cl)
        (fun cl' ↦ ClaimRepH M o cl' ∧ o.point.length = κ - 4 ∧ LyS o) := by
  obtain ⟨hv, hmu, hpt', hw⟩ := hrep
  have hz' := ev2_zero hz
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]
    rfl
  unfold layBodyH
  refine hsA_bind (hsA_of_hs (hs_projG hz claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz step hstep fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value := by
    have h0 : e1.val M = claim.value.val M := by
      rw [he1'] at hE1
      linear_combination hE1 - claim.value.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M e1 = ev2 M claim.value := by simp only [ev2, h0]
    rw [iotaSF_tape κ step cl (by rw [← hpt', List.length_map, hpt]), ← hproj, ← hiota,
      ← hv, sumF_eq_sum, ← hmu, ← h1, he1, hsm, hz']
    ring
  refine hsA_bind (hsA_of_hs (hs_instG hz hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c := c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp, hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc4_runs (c := c) gC3 (by norm_num) 6 (lC κ q) vp.1)
    (hs_sc4_len _ _ _))) fun zv ⟨hzv, hzvl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) gC2 (by norm_num) 3 (lDH κ q) zv.2)
    (hs_sc2_len _ _ _))) fun lv ⟨hlv, _⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_lfG hz hone claim.Y _ rfl claim.pHi hly.1 zv.1 hzvl)) fun W hW ↦ ?_
  have heL' : ∀ i, ev2 M (eL.getD i z) = (eqKernelAF (lv.1.map (ev2 M))).getD i 0 := fun i ↦ by
    rw [ev2_getDz heL hz', eqKernelAF_getD_eq]
  have hW' : ∀ i, ev2 M (W.getD i z) = (laneRead (eqKernelAF (zv.1.map (ev2 M))) cl.weights).getD i 0 :=
    fun i ↦ by
      rw [ev2_getDz hW hz']
      by_cases hi : i < 25
      · rw [getD_map_range _ hi, ← hw, wOfH, laneRead_lt _ _ _ hi]
      · rw [laneRead_ge _ _ (by omega)]
        simp [List.getD_eq_getElem?_getD, hi]
  refine hsA_bind (hsA_of_hs (hs_hLaneWG hz' eL _ heL' (ld2 (lMH κ q)) (ld2 (lMH κ q + 2)) (ld2 (lEH κ q + 1))
    kap W _ hW')) fun Y hY ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_nextValueG lv.2 _ _ _ (eL.getD 7 z) _ (heL' 7))) fun v' hv' ↦ hsA_pure ?_
  rw [hpt, hpt', hv0, hprod] at hvp
  rw [lay_layerH]
  simp only [layItems_append]
  unfold layer6H layer6ShH
  refine runs_bind (runs_e2Reads' M 47 q) fun product hprod' ↦ ?_
  subst hprod'
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hvp fun vp' hvp' ↦ ?_
  rw [hvp'.1, hvp'.2]
  refine runs_bind hzv fun zv' hzv' ↦ ?_
  rw [hzv'.1, hzv'.2]
  refine runs_bind hlv fun lv' hlv' ↦ ?_
  obtain rfl : lv' = (lv.1.map (ev2 M), ev2 M lv.2) := Prod.ext hlv'.1 hlv'.2
  unfold layerTailH
  refine runs_bind (runs_e2Reads' M 2 (lMH κ q)) fun m hm ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _) fun β hβ ↦
    runs_pure ?_
  subst hm hβ
  rw [scal_two]
  refine ⟨⟨?_, hmu', rfl, ?_⟩, by show vp.2.length = κ - 4; rw [hvpl, hpt], hzvl, ?_⟩
  · exact hv'
  · show linearTransposeF (prodWG (eqAtG (zv.1.map (ev2 M))) (Y.map (ev2 M))) = _
    have hk : ev2 M kap = sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) := by
      rw [hkap, hz', zero_add, hmu', sumF_eq_sum]
    rw [hY, ← hk, prodWG_eq_outerUGF]
    simp only [List.getD_cons_zero, List.getD_cons_succ, lEH, lMH, lDH, lC, lB, lA]
  · show Y.length = 25
    rw [← List.length_map (f := ev2 M), hY, List.length_map, List.length_range]

/-- **S1 at the gadget**: `layer6GH` re-executes `layer6H κ step` and represents the next claim in H(0) form. -/
theorem layer6GH_har' (κ : ℕ) (_hκ : 5 ≤ κ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimCH)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (hly : LyS claim) (cl : KClaim E2)
    (hrep : ClaimRepH M claim cl) :
    HsA c M (layer6GH κ step q claim gate) fun o ↦
      Runs M (layItems (P17H.layerTapeH κ) q) (layer6H κ step cl)
        (fun cl' ↦ ClaimRepH M o cl' ∧ o.point.length = κ - 4 ∧ LyS o) := by
  unfold layer6GH
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_tab hz hone claim.pHi)) fun A hA ↦
    hsA_bind (hsA_of_hs (hs_ltIotaG hz claim.Y _ rfl A _ hA)) fun fs hfs ↦ ?_
  refine layBodyH_har κ step hstep q claim gate hg hpt hly cl hrep hz hone fs ?_
  rw [hfs, ← hrep.2.2.2]
  rfl

/-- **S1 discharged**: `LayerHHarStmt layer6GH`. -/
theorem layer6GH_stmt : LayerHHarStmt layer6GH :=
  fun κ hκ step hstep q claim gate _ _ hg hpt hly cl hrep ↦
    layer6GH_har' κ hκ step hstep q claim gate hg hpt hly cl hrep

/-! ## The 24 layers -/

/-- **The H(0) layers at `steps` re-execute `layers6H κ steps`** and hand on an H(0) claim. -/
theorem laysGH_runs (κ : ℕ) (hκ : 5 ≤ κ) : ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimCH) (gate : Cell),
    (∀ s ∈ steps, s < 24) → gate.val M = 1 → claim.point.length = κ - 4 → LyS claim →
      ∀ cl : KClaim E2, ClaimRepH M claim cl →
        HsA c M (laysGH κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (P17H.layerTapeH κ)) q) (layers6H κ steps cl)
            (fun cl' ↦ ClaimRepH M o cl' ∧ o.point.length = κ - 4 ∧ LyS o)
  | [], _, _, _, _, _, hpt, hly, _, hrep => hsA_pure (runs_pure ⟨hrep, hpt, hly⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, hly, cl, hrep => by
    simp only [laysGH]
    refine hsA_bind (layer6GH_har' κ hκ step (hs step (by simp)) q claim gate hg hpt hly cl hrep) fun o ho ↦ ?_
    refine hsA_mono (hsA_forall (R := fun cl' ↦ ClaimRepH M o cl' ∧ o.point.length = κ - 4 ∧ LyS o)
      fun cl' h ↦ laysGH_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) hg h.2.1 h.2.2
        cl' h.1) fun o2 h2 ↦ ?_
    rw [List.length_cons, rep_succ, layItems_append]
    simp only [layers6H]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'

/-- **The H(0) tree's 24 layers on the first claim**: layer 0 re-executes `layer6K κ 0` (`layer6G_harF`), `ltToLy`
converts its `lt` claim (S2), the H(0) layers re-execute `layers6H κ (List.range' 1 23)`: `treeLayersH κ`. -/
theorem layers6GH_runs (κ : ℕ) (hκ : 5 ≤ κ) (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl) (rl : List C2)
    (hfirst : claim.w = .first rl) :
    HsA c M (layers6GH κ q claim gate) fun o ↦
      Runs M (layItems (P17H.layerTape κ ++ rep 23 (P17H.layerTapeH κ)) q) (treeLayersH κ cl)
        (fun cl' ↦ ClaimRepH M o cl' ∧ o.point.length = κ - 4 ∧ LyS o) := by
  unfold layers6GH treeLayersH
  rw [layerTape_P17H, layItems_append]
  refine hsA_bind (layer6G_harF κ 0 (by norm_num) q claim gate hg hpt cl hrep rl hfirst) fun o ho ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hs : ∀ s ∈ List.range' 1 23, s < 24 := fun s hs' ↦ by
    rw [List.mem_range'] at hs'
    omega
  refine hsA_mono (hsA_forall (R := fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w)
    fun cl' h ↦ hsA_bind (ltToLy_har z one o gate c M hz hone hg h.2.2 cl' h.1) fun h1 ⟨r1, r2, r3⟩ ↦
      laysGH_runs κ hκ (List.range' 1 23) _ h1 gate hs hg (by rw [r2]; exact h.2.1) r3 cl' r1) fun o2 h2 ↦ ?_
  exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'

end Lvm6.QK
