/-
  Wave 1A unified LoopIR `Q` middle-phase gadget (`Lvm6.RideH1.Q`):
  `preRidersG`, `layer0RGH1`, `layerHRGH1`, `layersHRGH1`, `ridePrefixGH1`, and `ridePrefixGH1_har`.

  Re-executes `ridePrefixH1` on `layItems preFrobItems a` (tree head + rider preambles +
  24 ridden H(0) tree layers + 4-round no-RMFE `treeEndFrob6`), handing `(trBc, spBc)` directly
  to `Lvm6QCFrob6.frobPhaseGen` and the 46 stacked claim cells to `Lvm6NodeQH`.
-/
import Lvm6QRideH1End
import Lvm6QKHead
import Lvm6QKSpHead
import Lvm6QKLayH
import Lvm6QKLayHarH

set_option autoImplicit false

namespace Lvm6.RideH1.Q

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6 Lvm6.K Lvm6.KPack Lvm6.KB Lvm6.H Lvm6.QK Lvm6.QK.En.Frob6 Lvm6.QD Lvm6.RideH1
open Finset

/-! ## Items and static schedule checks -/

/-- All Wave 1A middle-phase items before `frobEnd6` (`midItemsH1 = preFrobItems ++ frobEndItems`). -/
def preFrobItems : List Item :=
  treeHeadItems ++ preRidersItems ++ ((List.range 24).flatMap layerItemsH1) ++ treeEndFrobItems

theorem midItemsH1_eq_preFrob : midItemsH1 = preFrobItems ++ Lvm6.AsmFrob6.frobEndItems := by
  simp only [midItemsH1, preFrobItems, treeEndFrobItems, List.append_assoc]

/-- Boolean check that no `.wire` segment starts at `k₀ = 0` before `p.zcDone = true`. -/
def segsWireOk (p : QProg) (ss : List Seg) : Bool :=
  ss.all fun s ↦ match s with
    | .ride .wire 0 _ _ => p.zcDone
    | _ => true

theorem segsWireOk_spec {p : QProg} {ss : List Seg} (h : segsWireOk p ss = true) :
    ∀ r k₀ m fin, .ride r k₀ m fin ∈ ss → r = .wire → k₀ = 0 → p.zcDone = true := by
  intro r k₀ m fin hmem hr hk0
  subst hr hk0
  have := List.all_eq_true.mp h (.ride .wire 0 m fin) hmem
  simpa using this

def QProg.runLayer (p : QProg) (L : ℕ) : Option QProg :=
  if segsWireOk p (zPlan L) then
    (p.steps (zPlan L)).bind fun p1 ↦
    if segsWireOk p1 (sPlan L) then p1.steps (sPlan L) else none
  else none

def QProg.runLayers (p : QProg) : List ℕ → Option QProg
  | [] => some p
  | L :: Ls => (p.runLayer L).bind fun p' ↦ p'.runLayers Ls

private theorem w1a_l0_wireOk : segsWireOk ({} : QProg) l0Plan = true := by decide
private theorem w1a_l0_steps : ({} : QProg).steps l0Plan = some ({} : QProg) := by decide
private theorem w1a_l0_len : segsLenQ l0Plan = 8 := by decide
private theorem w1a_runLayers_ok : (({} : QProg).runLayers (List.range' 1 23)).isSome = true := by decide
private theorem w1a_zPlan_len : ∀ L ∈ List.range' 1 23, segsLenQ (zPlan L) = 6 := by decide
private theorem w1a_sPlan_len : ∀ L ∈ List.range' 1 23, segsLenQ (sPlan L) = 3 := by decide
private theorem w1a_range24 : List.range 24 = 0 :: List.range' 1 23 := by decide

/-! ## Cell output and representation of `ridePrefixGH1` -/

/-- Cell mirror of `RidePreOut` emitted by `ridePrefixGH1`. -/
structure RidePreOutC where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  o : List C2
  st : RSt1C
  trBc : EndFrobC
  spBc : EndFrobC

/-- Memory representation `RidePreRep M o v` linking `ridePrefixGH1` to `ridePrefixH1`. -/
structure RidePreRep (M : Mem) (o : RidePreOutC) (v : RidePreOut) : Prop where
  hδ : o.δ.map (kv M) = v.δ
  hρ : o.ρ.map (ev2 M) = v.ρ
  hdd : o.dd.map (ev2 M) = v.dd
  hu : ev2 M o.u = v.u
  ho : o.o.map (ev2 M) = v.o
  hst : RSt1Rep M o.st v.st
  htrBc : o.trBc.pt.map (ev2 M) = v.trBc.pt ∧
    o.trBc.om.map (ev2 M) = v.trBc.om ∧ ev2 M o.trBc.v = v.trBc.v
  hspBc : o.spBc.pt.map (ev2 M) = v.spBc.pt ∧
    o.spBc.om.map (ev2 M) = v.spBc.om ∧ ev2 M o.spBc.v = v.spBc.v

section Gadgets

variable {c : Ctx} {M : Mem}

/-! ## Preamble gadget `preRidersG` -/

/-- Re-execute `preRidersProg` on `layItems preRidersItems a`, building the initial `RSt1C`. -/
def preRidersG (a : ℕ) : BM RSt1C :=
  let τ := (List.range 20).map fun i ↦ ld2 (a + 1 + 10 * i)
  let aSp := layEnd (rep 20 [.G 1]) a
  spHeadGMulti 12 aSp >>= fun sp ↦
  let aKc := layEnd (spHeadItemsMulti 12) aSp
  let kchal := (List.range 17).map fun i ↦ ld2 (aKc + 1 + 10 * i)
  g2Zero sp.cst >>= fun z ↦
  let spCl0 : ClaimC := ⟨sp.value, [], sp.r ++ sp.sl.take 3, .first (sp.sl.drop 3)⟩
  pure
    { τ := τ
      spR := sp.r
      spV := sp.v
      spSl := sp.sl
      spLanes := sp.lanes
      spCst := sp.cst
      kchal := kchal
      heldVal := fun _ ↦ z
      heldPt := fun _ ↦ []
      spCl := spCl0
      spCout := z
      spFrob := ⟨[], [], [], z⟩
      γ := z }

private theorem hs_spHeadMulti_lens (h a : ℕ) :
    Hs c M (spHeadGMulti h a) fun sp ↦ sp.r.length = h ∧ sp.v.length = 25 ∧ sp.sl.length = 8 := by
  unfold spHeadGMulti
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2One z) fun one hone ↦
    hs_bind (hs_g2EqTab hz [one] _) fun _ _ ↦ hs_bind (hs_g2EqTab hz [one] _) fun _ _ ↦
    hs_bind (hs_g2Dot _ _) fun _ _ ↦ hs_bind (hs_g2Mul _ _ _) fun _ _ ↦ hs_pure (by simp)

theorem preRidersG_runs (a : ℕ) :
    Hs c M (preRidersG a) fun sc ↦
      RSt1Shape ({} : QProg) sc ∧
      Runs M (layItems preRidersItems a) preRidersProg (RSt1Rep M sc) := by
  unfold preRidersG
  set aSp := layEnd (rep 20 [.G 1]) a
  set aKc := layEnd (spHeadItemsMulti 12) aSp
  refine hs_bind (Lvm6.QK.hs_and (hs_spHeadMulti_lens 12 aSp) (spHeadMulti_runs 12 aSp))
    fun sp ⟨⟨hrL, hvL, hslL⟩, hspRun⟩ ↦
    hs_bind (hs_g2Zero sp.cst) fun z hz ↦ hs_pure ⟨?_, ?_⟩
  · refine ⟨by simp, hrL, hvL, hslL, by simp, ?_, ?_, fun r ↦ by cases r <;> rfl, fun h ↦ by cases h⟩
    · simp [hrL, hslL]
    · simp [hslL]
  · have hz' := ev2_zero hz
    have hpre : preRidersItems = rep 20 [.G 1] ++ (spHeadItemsMulti 12 ++ rep 17 [.G 1]) := by
      simp only [preRidersItems, spHeadItemsMulti, List.append_assoc, List.cons_append, List.nil_append]
    have hprog : preRidersProg =
        e2Samples Ty.gTau Lvm.Typed.xVars >>= fun τ ↦
        spHeadProgMulti 12 >>= fun spV ↦
        e2Samples gC1 17 >>= fun kchal ↦
        pure { τ := τ, spR := spV.1, spV := spV.2.1, spSl := spV.2.2.1, spCst := spV.2.2.2,
               kchal := kchal, spCl := firstClaimB spV.1 (spV.2.2.1.take 3) (spV.2.2.1.drop 3) spV.2.1 spV.2.2.2 } := by
      simp only [preRidersProg, spHeadProgMulti, bind_assoc, pure_bind]
    rw [hpre, layItems_append, layItems_append, hprog]
    refine runs_bind (runs_e2Samples M (by norm_num) 20 a) fun τ hτ ↦
      runs_bind hspRun fun spV ⟨h1, h2, h3, h4, h5, _, h7⟩ ↦
      runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Samples M (by norm_num) 17 aKc) fun kc hkc ↦
      runs_pure ?_
    refine ⟨?_, h1, h2, h3, h5, h4, ?_, fun _ ↦ hz', fun _ ↦ rfl, ⟨h7, rfl, ?_, ?_⟩,
      rfl, hz', ⟨rfl, rfl, hz'⟩, rfl, rfl, rfl, rfl, hz', rfl, rfl, rfl⟩
    · rw [hτ]; simp [gdraws, List.map_map]
    · rw [hkc]; simp [gdraws, List.map_map]; intro _ _; rfl
    · simp only [firstClaimB, List.map_append, List.map_take, h1, h3]
    · simp only [firstClaimB, wOf, List.map_drop, h3]

/-! ## Layer 0 gadget `layer0RGH1` (with `l0Plan` + `sc4Vac 3` + `ltToLy`) -/

/-- Layer 0 gadget on the initial `.first rl` tree claim: `eqRounds6` (18), `runSegsG` on `l0Plan` (8),
`sc4Vac 3` (3), `layerTailT` check + next value, and `ltToLy` conversion into `ClaimCH`. -/
def layer0RGH1 (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ)
    (q : ℕ) (claim : ClaimC) (rl : List C2) (st : RSt1C) (gate : Cell) : BM (ClaimCH × RSt1C) :=
  let qSegs := layEnd (rep 18 (rnd 2 2)) q
  let qVac := layEnd (segsItems 3 l0Plan) qSegs
  let qTail := layEnd (rep 3 (rnd 3 2)) qVac
  let t0 := ld2 qTail
  let t1 := ld2 (qTail + 2)
  let t2 := ld2 (qTail + 4)
  let β := ld2 (qTail + 7)
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] rl >>= fun Btab ↦ firstIotaG z Btab >>= fun fs ↦
  iotaT z 0 fs >>= fun iota ↦ g2Add claim.value iota >>= fun v0 ↦
  eqRounds6 q v0 claim.point >>= fun vp ↦
  runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one 3 l0Plan qSegs vp.1 st gate >>= fun r1 ↦
  sc4Vac z 3 qVac r1.2.1 >>= fun r2 ↦
  let lp := r1.1 ++ r2.1
  firstDotG z one Btab lp >>= fun dot ↦
  g2One t1 >>= fun t1' ↦ g2Mul t1' t2 t0 >>= fun m ↦
  g2Mul dot m r2.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  ltToLy z one ⟨v', [], vp.2, .lt lp β⟩ gate >>= fun h1 ↦
  pure (h1, r1.2.2)

theorem layer0RGH1_har (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti)
    (pw : ℕ → FK) (pubC : ℕ → Cell)
    (hpub : ∀ j < 2 ^ 10, (pubC (pubBase Ti + j)).val M = FE.ofK (pw (pubBase Ti + j)))
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (hPhi : Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
    (B K₁ K₂ : ℕ) (hB : B < 2 ^ 12) (hK₁ : K₁ + 31 < 2 ^ 12) (hK₂ : K₂ + 31 < 2 ^ 12)
    (q : ℕ) (claim : ClaimC) (rl : List C2) (hpt : claim.point.length = 18) (hw : claim.w = .first rl)
    (sc : RSt1C) (hs : RSt1Shape ({} : QProg) sc) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layer0RGH1 Ti pubC ain yIn own ownY B K₁ K₂ q claim rl sc gate) fun o ↦
      o.1.point.length = 18 ∧ LyS o.1 ∧ RSt1Shape ({} : QProg) o.2 ∧
      ∀ (cl : KClaim E2) (st : RSt1), ClaimRep M claim cl → RSt1Rep M sc st →
        Runs M (layItems (layerItemsH1 0) q)
          (layer0RH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) cl st)
          (fun res ↦ ClaimRepH M o.1 res.1 ∧ RSt1Rep M o.2 res.2) := by
  unfold layer0RGH1
  set qSegs := layEnd (rep 18 (rnd 2 2)) q
  set qVac := layEnd (segsItems 3 l0Plan) qSegs
  set qTail := layEnd (rep 3 (rnd 3 2)) qVac
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun Btab hBtab ↦
    hsA_bind (hsA_of_hs (hs_firstIotaG hz Btab _ hBtab)) fun fs hfs ↦ ?_
  have hfsW : fs.map (ev2 M) = (List.range 7).map fun i ↦ (wOf M claim.w).getD (Lvm.Q1.iotaPos i) 0 := by
    rw [hfs, hw, wOf, firstW_eq]
  refine hsA_bind (hsA_of_hs (hs_iotaT hz 0 (by omega) fs (wOf M claim.w) hfsW)) fun iota hiota ↦
    hsA_bind (hsA_of_hs (hs2_add claim.value iota)) fun v0 hv0 ↦
    hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (eqRounds6_runs (c := c) gC3 (by norm_num) q v0 claim.point)
      (Lvm6.QK.hs_eqRounds6_len q v0 claim.point))) fun vp ⟨hvp, hvpl⟩ ↦
    hsA_bind (runSegsG_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂
      hz hone 3 gC3 (Or.inr rfl) rfl gate hg l0Plan qSegs {} {} w1a_l0_steps
      (segsWireOk_spec w1a_l0_wireOk) vp.1 sc hs) fun r1 ⟨hr1L, hr1Sh, _, hr1Run⟩ ↦
    hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (sc4Vac_runs (c := c) gC3 (by norm_num) hz 3 qVac r1.2.1)
      (hs_sc4Vac_pt hz 3 qVac r1.2.1))) fun r2 ⟨hr2Run, hr2Pt⟩ ↦ ?_
  have hlpL : (r1.1 ++ r2.1).length = 11 := by rw [List.length_append, hr1L, w1a_l0_len, hr2Pt]; simp
  refine hsA_bind (hsA_of_hs (hs_firstDotG hz hone Btab _ hBtab (r1.1 ++ r2.1) hlpL)) fun dot hdot ↦
    hsA_bind (hsA_of_hs (hs2_one (ld2 (qTail + 2)))) fun t1' ht1' ↦
    hsA_bind (hsA_of_hs (hs2_mul t1' (ld2 (qTail + 4)) (ld2 qTail))) fun m hm ↦
    hsA_bind (hsA_of_hs (hs_g2Mul dot m r2.2)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦
    hsA_bind (hsA_of_hs (hs2_mul (ld2 (qTail + 7)) (ld2 (qTail + 4)) (ld2 (qTail + 2)))) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul (ld2 (qTail + 7)) tt (ld2 qTail))) fun v' hv' ↦ ?_
  let c1 : ClaimC := ⟨v', [], vp.2, .lt (r1.1 ++ r2.1) (ld2 (qTail + 7))⟩
  let cl1 : KClaim E2 := ⟨ev2 M v', [], vp.2.map (ev2 M), wOf M c1.w⟩
  refine hsA_bind (ltToLy_har z one c1 gate c M hz hone hg ⟨r1.1 ++ r2.1, ld2 (qTail + 7), rfl, hlpL⟩
      cl1 ⟨rfl, rfl, rfl, rfl⟩) fun h1 ⟨hh1Rep, hh1Pt, hh1Ly⟩ ↦ hsA_pure ?_
  refine ⟨by rw [hh1Pt, hvpl, hpt], hh1Ly, hr1Sh, fun cl st hcl hst ↦ ?_⟩
  have hv0' : ev2 M v0 = cl.value + iotaST 0 cl := by
    rw [hv0, hcl.1, iotaST_eq 0 cl, hiota, hcl.2.2.2]
  have hBchk : dotF ((eqKernelF ((r1.1 ++ r2.1).map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 qTail) + (1 + ev2 M (ld2 (qTail + 2))) * ev2 M (ld2 (qTail + 4))) = ev2 M r2.2 := by
    have h0 : dot.val M * m.val M = r2.2.val M := by
      rw [he2] at hE2
      linear_combination hE2 - r2.2.val M * CharTwo.two_eq_zero (R := FE2)
    have h1' : ev2 M dot * ev2 M m = ev2 M r2.2 := by simp only [ev2, ← FE2.fe2_mul_eq, h0]
    rw [← h1', hdot, ← firstW_eq, ← wOf, ← hw, hcl.2.2.2, hm, ht1']; ring
  have hlay' : layItems (layerItemsH1 0) q =
      layItems (rep 18 (rnd 2 2)) q ++
        (layItems (segsItems 3 l0Plan) qSegs ++
          (layItems (rep 3 (rnd 3 2)) qVac ++ (layItems [.E 3] qTail ++ layItems [.G 2] (qTail + 6)))) := by
    have hs1 : layerItemsH1 0 =
        rep 18 (rnd 2 2) ++ (segsItems 3 l0Plan ++ (rep 3 (rnd 3 2) ++ ([.E 3] ++ [.G 2]))) := by
      simp only [layerItemsH1, ↓reduceIte, List.append_assoc]; rfl
    rw [hs1, layItems_append, layItems_append, layItems_append, layItems_append]; rfl
  rw [hlay']
  unfold layer0RH1
  rw [hpt, hcl.2.2.1, hv0'] at hvp
  refine runs_bind hvp fun vpV ⟨hvp1, hvp2⟩ ↦ ?_
  rw [hvp1, hvp2]
  refine runs_bind (hr1Run st hst) fun r1V ⟨hr1_1, hr1_2, hr1_3⟩ ↦ ?_
  rw [← hr1_2]
  refine runs_bind hr2Run fun r2V ⟨hr2_1, hr2_2⟩ ↦ ?_
  have hlpE : r1V.1 ++ r2V.1 = (r1.1 ++ r2.1).map (ev2 M) := by rw [List.map_append, hr1_1, hr2_1]
  simp only [layerTailT, bind_assoc, pure_bind]
  refine runs_bind (runs_e2Reads' M 3 qTail) fun t ht ↦ ?_
  subst ht
  have ht0 : (scal M qTail 3).getD 0 0 = ev2 M (ld2 qTail) := rfl
  have ht1 : (scal M qTail 3).getD 1 0 = ev2 M (ld2 (qTail + 2)) := rfl
  have ht2 : (scal M qTail 3).getD 2 0 = ev2 M (ld2 (qTail + 4)) := rfl
  have hreq : dotF ((eqKernelF (r1V.1 ++ r2V.1)).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      ((scal M qTail 3).getD 0 0 + (1 + (scal M qTail 3).getD 1 0) * (scal M qTail 3).getD 2 0) = r2V.2 := by
    rw [hlpE, hr2_2, ht0, ht1, ht2]; exact hBchk
  refine runs_bind' (l₁ := []) rfl (runs_require hreq) fun _ _ ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) (qTail + 6))
    fun beta hbeta ↦ runs_pure ⟨?_, hr1_3⟩
  subst hbeta
  have hclEq : cl1 = ⟨(scal M qTail 3).getD 0 0 + ev2 M (ld2 (qTail + 6 + 1)) *
      ((scal M qTail 3).getD 1 0 + ev2 M (ld2 (qTail + 6 + 1)) * (scal M qTail 3).getD 2 0),
      [], vp.2.map (ev2 M), linearTransposeF (batchWF (r1V.1 ++ r2V.1) (ev2 M (ld2 (qTail + 6 + 1))))⟩ := by
    dsimp only [cl1, c1, wOf]
    refine congrArg₂ (fun v w ↦ KClaim.mk v [] (vp.2.map (ev2 M)) w) ?_ ?_
    · rw [hv', htt, ht0, ht1, ht2, show qTail + 6 + 1 = qTail + 7 by omega]; ring
    · rw [hlpE, show qTail + 6 + 1 = qTail + 7 by omega]
  rw [← hclEq]; exact hh1Rep

/-! ## Ordinary H(0) layer gadget `layerHRGH1` and 23-layer loop `layersHRGH1` -/

/-- Ordinary H(0) layer `L ∈ 1..23`: `eqRounds6` (18), `runSegsG` on `zPlan L` (6), `runSegsG` on `sPlan L` (3),
then `lfG`, `hLaneWG`, `nextValueG` producing the next `(ClaimCH, RSt1C)`. -/
def layerHRGH1 (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ)
    (L q : ℕ) (claim : ClaimCH) (st : RSt1C) (gate : Cell) : BM (ClaimCH × RSt1C) :=
  let qZ := layEnd (rep 18 (rnd 2 2)) q
  let qS := layEnd (segsItems 3 (zPlan L)) qZ
  let qM := layEnd (segsItems 2 (sPlan L)) qS
  let m0 := ld2 qM
  let m1 := ld2 (qM + 2)
  let β := ld2 (qM + 5)
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] claim.pHi >>= fun A ↦ ltIotaG z claim.Y A >>= fun fs ↦
  iotaT z L fs >>= fun iota ↦ g2Add claim.value iota >>= fun v0 ↦
  eqRounds6 q v0 claim.point >>= fun vp ↦
  runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one 3 (zPlan L) qZ vp.1 st gate >>= fun rz ↦
  runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one 2 (sPlan L) qS rz.2.1 rz.2.2 gate >>= fun rs ↦
  g2EqTab z [one] rs.1 >>= fun eL ↦
  lfG z one claim.Y claim.pHi rz.1 >>= fun W ↦
  hLaneWG z eL m0 m1 β one W >>= fun Y ↦
  nextValueG rs.2.1 m0 m1 β (eL.getD 7 z) >>= fun v' ↦
  pure (⟨v', [], vp.2, rz.1, Y⟩, rs.2.2)

theorem layerHRGH1_har (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti)
    (pw : ℕ → FK) (pubC : ℕ → Cell)
    (hpub : ∀ j < 2 ^ 10, (pubC (pubBase Ti + j)).val M = FE.ofK (pw (pubBase Ti + j)))
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (hPhi : Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
    (B K₁ K₂ : ℕ) (hB : B < 2 ^ 12) (hK₁ : K₁ + 31 < 2 ^ 12) (hK₂ : K₂ + 31 < 2 ^ 12)
    (L : ℕ) (hL : L ∈ List.range' 1 23) (q : ℕ) (p p' : QProg) (hrun : p.runLayer L = some p')
    (claim : ClaimCH) (hpt : claim.point.length = 18) (hly : LyS claim)
    (sc : RSt1C) (hs : RSt1Shape p sc) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (layerHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ L q claim sc gate) fun o ↦
      o.1.point.length = 18 ∧ LyS o.1 ∧ RSt1Shape p' o.2 ∧
      ∀ (cl : KClaim E2) (st : RSt1), ClaimRepH M claim cl → RSt1Rep M sc st →
        Runs M (layItems (layerItemsH1 L) q)
          (layerHRH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) L cl st)
          (fun res ↦ ClaimRepH M o.1 res.1 ∧ RSt1Rep M o.2 res.2) := by
  have hLlt : L < 24 := by rw [List.mem_range'] at hL; omega
  have hLne : L ≠ 0 := by rw [List.mem_range'] at hL; omega
  unfold QProg.runLayer at hrun
  split_ifs at hrun with hwZ
  cases hZ : p.steps (zPlan L) with
  | none => rw [hZ] at hrun; simp at hrun
  | some p1 =>
  rw [hZ, Option.bind_some] at hrun
  split_ifs at hrun with hwS
  unfold layerHRGH1
  set qZ := layEnd (rep 18 (rnd 2 2)) q
  set qS := layEnd (segsItems 3 (zPlan L)) qZ
  set qM := layEnd (segsItems 2 (sPlan L)) qS
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hz' := ev2_zero hz
  have hone' : ev2 M one = 1 := by simp [ev2, hone, FE2.toE2_one]
  refine hsA_bind (hsA_of_hs (hs_tab hz hone claim.pHi)) fun A hA ↦
    hsA_bind (hsA_of_hs (hs_ltIotaG hz claim.Y _ rfl A _ hA)) fun fs hfs ↦
    hsA_bind (hsA_of_hs (hs_iotaT hz L hLlt fs (wOfH M claim) hfs)) fun iota hiota ↦
    hsA_bind (hsA_of_hs (hs2_add claim.value iota)) fun v0 hv0 ↦
    hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (eqRounds6_runs (c := c) gC3 (by norm_num) q v0 claim.point)
      (Lvm6.QK.hs_eqRounds6_len q v0 claim.point))) fun vp ⟨hvp, hvpl⟩ ↦
    hsA_bind (runSegsG_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂
      hz hone 3 gC3 (Or.inr rfl) rfl gate hg (zPlan L) qZ p p1 hZ (segsWireOk_spec hwZ) vp.1 sc hs)
      fun rz ⟨hrzL, hrzSh, _, hrzRun⟩ ↦
    hsA_bind (runSegsG_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂
      hz hone 2 gC2 (Or.inl rfl) rfl gate hg (sPlan L) qS p1 p' hrun (segsWireOk_spec hwS) rz.2.1 rz.2.2 hrzSh)
      fun rs ⟨hrsL, hrsSh, _, hrsRun⟩ ↦ ?_
  have hrz6 : rz.1.length = 6 := hrzL.trans (w1a_zPlan_len L hL)
  refine hsA_bind (hsA_of_hs (hs_tab hz hone rs.1)) fun eL heL ↦
    hsA_bind (hsA_of_hs (hs_lfG hz hone claim.Y _ rfl claim.pHi hly.1 rz.1 hrz6)) fun W hW ↦ ?_
  have heL' : ∀ i, ev2 M (eL.getD i z) = (eqKernelAF (rs.1.map (ev2 M))).getD i 0 := fun i ↦ by
    rw [ev2_getDz heL hz', eqKernelAF_getD_eq]
  have hW' : ∀ i, ev2 M (W.getD i z) = (laneRead (eqKernelAF (rz.1.map (ev2 M))) (wOfH M claim)).getD i 0 :=
    fun i ↦ by
      rw [ev2_getDz hW hz']
      by_cases hi : i < 25
      · rw [getD_map_range _ hi, wOfH, laneRead_lt _ _ _ hi]
      · rw [laneRead_ge _ _ (by omega)]
        simp [List.getD_eq_getElem?_getD, hi]
  refine hsA_bind (hsA_of_hs (hs_hLaneWG hz' eL _ heL' (ld2 qM) (ld2 (qM + 2)) (ld2 (qM + 5)) one W _ hW'))
      fun Y hY ↦
    hsA_bind (hsA_of_hs (hs_nextValueG rs.2.1 _ _ _ (eL.getD 7 z) _ (heL' 7))) fun v' hv' ↦ hsA_pure ?_
  refine ⟨by show vp.2.length = 18; rw [hvpl, hpt],
    ⟨hrz6, by rw [← List.length_map (f := ev2 M), hY, List.length_map, List.length_range]⟩,
    hrsSh, fun cl st hcl hst ↦ ?_⟩
  have hv0' : ev2 M v0 = cl.value + iotaST L cl := by
    rw [hv0, hcl.1, iotaST_eq L cl, hiota, hcl.2.2.2]
  have hlay' : layItems (layerItemsH1 L) q =
      layItems (rep 18 (rnd 2 2)) q ++
        (layItems (segsItems 3 (zPlan L)) qZ ++
          (layItems (segsItems 2 (sPlan L)) qS ++ (layItems [.E 2] qM ++ layItems [.G 2] (qM + 4)))) := by
    have hs1 : layerItemsH1 L =
        rep 18 (rnd 2 2) ++ (segsItems 3 (zPlan L) ++ (segsItems 2 (sPlan L) ++ ([.E 2] ++ [.G 2]))) := by
      simp only [layerItemsH1, hLne, ↓reduceIte, List.append_assoc]; rfl
    rw [hs1, layItems_append, layItems_append, layItems_append, layItems_append]; rfl
  rw [hlay']
  unfold layerHRH1
  rw [hpt, hcl.2.2.1, hv0'] at hvp
  refine runs_bind hvp fun vpV ⟨hvp1, hvp2⟩ ↦ ?_
  rw [hvp1, hvp2]
  refine runs_bind (hrzRun st hst) fun rzV ⟨hrz1, hrz2, hrz3⟩ ↦ ?_
  rw [← hrz2]
  refine runs_bind (hrsRun rzV.2.2 hrz3) fun rsV ⟨hrs1, hrs2, hrs3⟩ ↦ ?_
  rw [← hrz1, ← hrs1, ← hrs2]
  simp only [layerTailH, bind_assoc, pure_bind]
  refine runs_bind (runs_e2Reads' M 2 qM) fun m hm ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) (qM + 4))
    fun β hβ ↦ runs_pure ⟨⟨?_, rfl, rfl, ?_⟩, hrs3⟩
  · subst hm hβ
    rw [scal_two, hv', show qM + 4 + 1 = qM + 5 by omega]; rfl
  · subst hm hβ
    rw [scal_two]
    show linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG (rz.1.map (ev2 M))) (Y.map (ev2 M))) = _
    rw [hY, hone', prodWG_eq_outerUGF, hcl.2.2.2, show qM + 4 + 1 = qM + 5 by omega]
    simp only [List.getD_cons_zero, List.getD_cons_succ]

/-- Loop of ordinary H(0) ridden layers over `Ls`. -/
def layersHRGH1 (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ) :
    List ℕ → ℕ → ClaimCH → RSt1C → Cell → BM (ClaimCH × RSt1C)
  | [], _, claim, st, _ => pure (claim, st)
  | L :: Ls, q, claim, st, gate =>
    layerHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ L q claim st gate >>= fun r ↦
    layersHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ Ls (layEnd (layerItemsH1 L) q) r.1 r.2 gate

theorem layersHRGH1_har (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti)
    (pw : ℕ → FK) (pubC : ℕ → Cell)
    (hpub : ∀ j < 2 ^ 10, (pubC (pubBase Ti + j)).val M = FE.ofK (pw (pubBase Ti + j)))
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (hPhi : Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
    (B K₁ K₂ : ℕ) (hB : B < 2 ^ 12) (hK₁ : K₁ + 31 < 2 ^ 12) (hK₂ : K₂ + 31 < 2 ^ 12)
    (gate : Cell) (hg : gate.val M = 1) :
    ∀ (Ls : List ℕ), (∀ L ∈ Ls, L ∈ List.range' 1 23) → ∀ (q : ℕ) (p p' : QProg),
      p.runLayers Ls = some p' →
      ∀ (claim : ClaimCH), claim.point.length = 18 → LyS claim →
      ∀ (sc : RSt1C), RSt1Shape p sc →
      HsA c M (layersHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ Ls q claim sc gate) fun o ↦
        o.1.point.length = 18 ∧ LyS o.1 ∧ RSt1Shape p' o.2 ∧
        ∀ (cl : KClaim E2) (st : RSt1), ClaimRepH M claim cl → RSt1Rep M sc st →
          Runs M (layItems (Ls.flatMap layerItemsH1) q)
            (layersHRH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) Ls cl st)
            (fun res ↦ ClaimRepH M o.1 res.1 ∧ RSt1Rep M o.2 res.2)
  | [], _, _, p, p', hrun, claim, hpt, hly, sc, hs => by
    simp only [QProg.runLayers, Option.some.injEq] at hrun; subst hrun
    exact hsA_pure ⟨hpt, hly, hs, fun _ _ hcl hst ↦ runs_pure ⟨hcl, hst⟩⟩
  | L :: Ls, hLs, q, p, p', hrun, claim, hpt, hly, sc, hs => by
    simp only [QProg.runLayers] at hrun
    cases h1 : p.runLayer L with
    | none => rw [h1] at hrun; simp at hrun
    | some pm =>
    rw [h1, Option.bind_some] at hrun
    unfold layersHRGH1
    refine hsA_bind (layerHRGH1_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi
        B K₁ K₂ hB hK₁ hK₂ L (hLs L (by simp)) q p pm h1 claim hpt hly sc hs gate hg)
      fun r ⟨hrPt, hrLy, hrSh, hrRun⟩ ↦
      hsA_mono (layersHRGH1_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi
        B K₁ K₂ hB hK₁ hK₂ gate hg Ls (fun L' hm ↦ hLs L' (List.mem_cons_of_mem _ hm))
        (layEnd (layerItemsH1 L) q) pm p' hrun r.1 hrPt hrLy r.2 hrSh)
      fun o ⟨hoPt, hoLy, hoSh, hoRun⟩ ↦ ⟨hoPt, hoLy, hoSh, fun cl st hcl hst ↦ ?_⟩
    simp only [List.flatMap_cons, layItems_append]
    unfold layersHRH1
    exact runs_bind (hrRun cl st hcl hst) fun rV ⟨h1', h2'⟩ ↦ hoRun rV.1 rV.2 h1' h2'

/-! ## Complete pre-FROB6 middle-phase gadget `ridePrefixGH1` and `ridePrefixGH1_har` -/

/-- **Wave 1A unified pre-FROB6 LoopIR gadget**: re-executes `ridePrefixH1` on `layItems preFrobItems a`,
returning `RidePreOutC` (`δ, ρ, dd, u, o, st, trBc, spBc`) ready for `frobPhaseGen` and `claimGsFrob`. -/
def ridePrefixGH1 (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2)
    (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ) (a : ℕ) (gate : Cell) : BM RidePreOutC :=
  let aPre := layEnd treeHeadItems a
  let aL0 := layEnd preRidersItems aPre
  let aL1 := layEnd (layerItemsH1 0) aL0
  let aEnd := layEnd ((List.range' 1 23).flatMap layerItemsH1) aL1
  treeHeadG 18 a >>= fun hd ↦
  preRidersG aPre >>= fun st0 ↦
  let cl0 : ClaimC := ⟨hd.value, [], hd.u :: hd.ρ, .first hd.rlane⟩
  layer0RGH1 Ti pubC ain yIn own ownY B K₁ K₂ aL0 cl0 hd.rlane st0 gate >>= fun r0 ↦
  layersHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ (List.range' 1 23) aL1 r0.1 r0.2 gate >>= fun r23 ↦
  treeEndFrobGH 18 aEnd r23.1 gate >>= fun trEn ↦
  pure ⟨hd.δ, hd.ρ, hd.dd, hd.u, hd.o, r23.2, trEn, r23.2.spFrob⟩

private theorem hs_treeHeadG_lens (a : ℕ) :
    Hs c M (treeHeadG 18 a) fun hd ↦ hd.ρ.length = 17 := by
  unfold treeHeadG
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2One z) fun one hone ↦
    hs_bind (hs_g2One _) fun u1 hu1 ↦
    hs_bind (hs_mapB _ (fun m ↦ u1.val M * ((ddL 18 a).getD m default).val M +
      (ld2 (hA3 18 a + 1)).val M * ((ddL 18 a).getD (4 + m) default).val M)
      (fun m ↦ hs_bind (hs_g2Mul _ _ _) fun t ht ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
        rw [hr, ht, hz, add_zero]) _) fun _ _ ↦
    hs_bind (hs_g2EqTab hz [one] _) fun _ _ ↦ hs_bind (hs_g2Dot _ _) fun _ _ ↦ hs_pure (by simp)

/-- **HAR of `ridePrefixGH1`**: re-executes `ridePrefixH1` item-for-item on `layItems preFrobItems a`. -/
theorem ridePrefixGH1_har (Ti : Ty.TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti)
    (pw : ℕ → FK) (pubC : ℕ → Cell)
    (hpub : ∀ j < 2 ^ 10, (pubC (pubBase Ti + j)).val M = FE.ofK (pw (pubBase Ti + j)))
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = Ty.phiVarsE) (hown : own.length = Ty.phiVarsE)
    (hPhi : Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY)
    (B K₁ K₂ : ℕ) (hB : B < 2 ^ 12) (hK₁ : K₁ + 31 < 2 ^ 12) (hK₂ : K₂ + 31 < 2 ^ 12)
    (a : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ridePrefixGH1 Ti pubC ain yIn own ownY B K₁ K₂ a gate) fun o ↦
      Runs M (layItems preFrobItems a)
        (ridePrefixH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂))
        (RidePreRep M o) := by
  obtain ⟨pFin, hpFin⟩ := Option.isSome_iff_exists.mp w1a_runLayers_ok
  unfold ridePrefixGH1
  set aPre := layEnd treeHeadItems a
  set aL0 := layEnd preRidersItems aPre
  set aL1 := layEnd (layerItemsH1 0) aL0
  set aEnd := layEnd ((List.range' 1 23).flatMap layerItemsH1) aL1
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (hs_treeHeadG_lens a) (treeHead_runs 18 a)))
    fun hd ⟨hρL, hhdRun⟩ ↦
    hsA_bind (hsA_of_hs (preRidersG_runs aPre)) fun st0 ⟨hst0Sh, hst0Run⟩ ↦
    hsA_bind (layer0RGH1_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂
      aL0 ⟨hd.value, [], hd.u :: hd.ρ, .first hd.rlane⟩ hd.rlane (by simp [hρL]) rfl st0 hst0Sh gate hg)
      fun r0 ⟨hr0Pt, hr0Ly, hr0Sh, hr0Run⟩ ↦
    hsA_bind (layersHRGH1_har Ti hok hlay pw pubC hpub ain yIn own ownY hain hown hPhi B K₁ K₂ hB hK₁ hK₂
      gate hg (List.range' 1 23) (fun _ h ↦ h) aL1 {} pFin hpFin r0.1 hr0Pt hr0Ly r0.2 hr0Sh)
      fun r23 ⟨_, _, _, hr23Run⟩ ↦ ?_
  let cl23C : KClaim E2 := ⟨ev2 M r23.1.value, r23.1.mu.map (ev2 M), r23.1.point.map (ev2 M), wOfH M r23.1⟩
  refine hsA_bind (treeEndFrobGH_har 18 aEnd r23.1 gate cl23C ⟨rfl, rfl, rfl, rfl⟩) fun trEn htrRun ↦
    hsA_pure ?_
  have hlay' : layItems preFrobItems a =
      layItems (headItems 18) a ++
        (layItems preRidersItems aPre ++
          (layItems (layerItemsH1 0) aL0 ++
            (layItems ((List.range' 1 23).flatMap layerItemsH1) aL1 ++
              layItems treeEndFrobItems aEnd))) := by
    have hs1 : preFrobItems =
        headItems 18 ++ (preRidersItems ++ (layerItemsH1 0 ++
          ((List.range' 1 23).flatMap layerItemsH1 ++ treeEndFrobItems))) := by
      rw [preFrobItems, w1a_range24, List.flatMap_cons]
      simp only [List.append_assoc]; rfl
    rw [hs1, layItems_append, layItems_append, layItems_append, layItems_append]; rfl
  have hprog : ridePrefixH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) =
      treeHeadProg 18 >>= fun hv ↦
      preRidersProg >>= fun st0V ↦
      let cl0 := firstClaimT (hv.2.2.2.1 :: hv.2.1) (hv.2.2.2.2.2.take 2 ++ [0, 0, 0])
        (oLow hv.2.2.2.1 hv.2.2.1 ++ hv.2.2.2.2.1)
      layer0RH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) cl0 st0V >>= fun r0V ↦
      layersHRH1 Ti pw (ain.map (ev2 M), ev2 M yIn) (rowsBK2 B K₁ K₂) (List.range' 1 23) r0V.1 r0V.2 >>= fun r23V ↦
      treeEndFrob6 18 r23V.1 >>= fun trEnV ↦
      pure ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, oLow hv.2.2.2.1 hv.2.2.1 ++ hv.2.2.2.2.1,
        r23V.2, ⟨trEnV.pt, trEnV.om, trEnV.v⟩, r23V.2.spFrob⟩ := by
    simp only [ridePrefixH1, treeHeadProg, bind_assoc, pure_bind]
  rw [hlay', hprog]
  refine runs_bind hhdRun fun hv ⟨hδ, hρ, hdd, hu, ho, hrl, _, _, hval⟩ ↦
    runs_bind hst0Run fun st0V hst0V ↦ ?_
  have hcl0 : ClaimRep M ⟨hd.value, [], hd.u :: hd.ρ, .first hd.rlane⟩
      (firstClaimT (hv.2.2.2.1 :: hv.2.1) (hv.2.2.2.2.2.take 2 ++ [0, 0, 0])
        (oLow hv.2.2.2.1 hv.2.2.1 ++ hv.2.2.2.2.1)) :=
    ⟨hval, rfl, by simp [hu, hρ, firstClaimT], by simp [wOf, hrl, firstClaimT]⟩
  refine runs_bind (hr0Run _ st0V hcl0 hst0V) fun r0V ⟨hr0Cl, hr0St⟩ ↦
    runs_bind (hr23Run r0V.1 r0V.2 hr0Cl hr0St) fun r23V ⟨hr23Cl, hr23St⟩ ↦ ?_
  have hcl23Eq : cl23C = r23V.1 := by
    obtain ⟨h1, h2, h3, h4⟩ := hr23Cl
    rcases h : r23V.1 with ⟨v, mu, pt, w⟩
    rw [h] at h1 h2 h3 h4
    simp only [cl23C, h1, h2, h3, h4]
  rw [← hcl23Eq]
  refine runs_bind' (l₂ := []) (List.append_nil _).symm htrRun fun trEnV ⟨_, hpt', hom', hv'⟩ ↦
    runs_pure ⟨hδ, hρ, hdd, hu, ho, hr23St, ⟨hpt', hom', hv'⟩, hr23St.hspFrob⟩

end Gadgets

end Lvm6.RideH1.Q
