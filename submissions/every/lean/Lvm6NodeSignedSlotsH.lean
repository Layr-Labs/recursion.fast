-- Wave 1A (RideH1 + FROB6 + P17 WHIR): signed slots, `node6EH_congr`, `famQ6H_link`, and `dec_of_split_layeredH`.
import SmallCapsLinkH
import Lvm6NodeSignedSlots
import Lvm6NodeChildOkH
import Lvm6NodeSplitOpenH
import Lvm6NodeQHarH
import Lvm6NodeFactsAt

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Dep

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.QK.W LeanVM.Parameters
open Lvm6.Ty (TInst6)
open Multiproof.SmallCaps

private theorem endProg1G_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) :
    Lvm6.RideH1.Q.endProg1G Ti = Lvm6.RideH1.Q.endProg1G Ti' := by
  funext pubC ain yIn own ownY B K₁ K₂ z one r q pt st gate
  cases r <;> simp only [Lvm6.RideH1.Q.endProg1G]
  simp only [pubBase, onesOf, h, qacc6_congr Ti.Q Ti'.Q]

private theorem runSegsG_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (B K₁ K₂ : ℕ) (z one : C2) (d : ℕ) : ∀ ss q cv st gate,
    Lvm6.RideH1.Q.runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one d ss q cv st gate =
      Lvm6.RideH1.Q.runSegsG Ti' pubC ain yIn own ownY B K₁ K₂ z one d ss q cv st gate
  | [], _, _, _, _ => rfl
  | .plain _ :: rest, _, _, _, _ => by
    simp only [Lvm6.RideH1.Q.runSegsG, runSegsG_congr h]
  | .ride _ _ _ fin :: rest, _, _, _, _ => by
    cases fin <;> simp only [Lvm6.RideH1.Q.runSegsG, endProg1G_congr h, runSegsG_congr h]

private theorem layer0RGH1_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) :
    Lvm6.RideH1.Q.layer0RGH1 Ti = Lvm6.RideH1.Q.layer0RGH1 Ti' := by
  funext pubC ain yIn own ownY B K₁ K₂ q cl rlane st gate
  simp only [Lvm6.RideH1.Q.layer0RGH1, runSegsG_congr h]

private theorem layerHRGH1_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) :
    Lvm6.RideH1.Q.layerHRGH1 Ti = Lvm6.RideH1.Q.layerHRGH1 Ti' := by
  funext pubC ain yIn own ownY B K₁ K₂ L q cl st gate
  simp only [Lvm6.RideH1.Q.layerHRGH1, runSegsG_congr h]

private theorem layersHRGH1_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (B K₁ K₂ : ℕ) : ∀ Ls q cl st gate,
    Lvm6.RideH1.Q.layersHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ Ls q cl st gate =
      Lvm6.RideH1.Q.layersHRGH1 Ti' pubC ain yIn own ownY B K₁ K₂ Ls q cl st gate
  | [], _, _, _, _ => rfl
  | _ :: rest, _, _, _, _ => by
    simp only [Lvm6.RideH1.Q.layersHRGH1, layerHRGH1_congr h, layersHRGH1_congr h]

/-- `node6EH` reads its typed instance through the layout only. -/
theorem node6EH_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : node6EH Ti = node6EH Ti' := by
  funext pubC ain yIn own ownY gate
  simp only [node6EH, Lvm6.RideH1.Q.ridePrefixGH1, layer0RGH1_congr h, layersHRGH1_congr h]

/-- **`node6EH` on a typed instance with the deployed Wave 1A layout** (`famQ6_node` at Wave 1A). -/
theorem famQ6H_node {c : Ctx} {M : Mem} {Ti : TInst6} {p : Ptr} (h : OkAt c M (famQ6H Ti.lay) p) :
    OkAt c M (node6EH Ti (pubCOfH Ti.lay) ainC yInC ownC ownYC gateC) p := by
  have e : node6EH Ti = node6EH (tiOfH Ti.lay) := node6EH_congr rfl
  rw [e]
  exact (famQ6H_parts h).1

/-- **The Wave 1A child's signed link**. -/
def SignedChildLinkH (c : Digest) (ws : List Word) : Prop :=
  (wordsBytes ws).take (hashedLen6 signedPlanH) = tagTrace :: traceBytes (physicalTraceH ws) ∧
    LinkOk6 planP17H c (semanticTraceH ws) ∧ PadOkB (wordsBytes ws) (hashedLen6 signedPlanH)

/-- **CB-4's trace digest at Wave 1A**. -/
theorem signedChildDigestH {M : Mem} {I : SigIn} {ws : List Word} {B : Nat}
    {ks : Nat → K} {Yl Mx X : Nat → Nat → K}
    (h : SignedChildLinkH (digAt M.k I.cL) ws)
    (hsize : hashedLen6 signedPlanH ≤ (wordsBytes ws).length)
    (hB : B ≤ 3072) (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks
      (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hBL : B = Lvm.KSponge.nBlk (hashedLen6 signedPlanH))
    (hM : ∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l))
    (hmd : ∀ l < 4, M.k (I.md + l) = FK.ofBF64 (Yl l (B - 1))) :
    digAt M.k I.md = traceDigest (physicalTraceH ws) :=
  (digAt_of_cells6 hmd).trans (traceDigest_of_stream6 hB hout hlink h.1 hsize h.2.2 hBL hM)

/-- **The Wave 1A grinds pass on the semantic trace**. -/
theorem signedPowOKH {ws : List Word} (size : hashedLen6 signedPlanH ≤ 8 * ws.length)
    (h : PowLanes6 (planOfH P17H) ws) : PowOK6 (planOfH P17H) (semanticTraceH ws) := by
  intro i hi st g hk
  have lanePow := h i hi st g hk
  rw [planOfH_P17H_eq] at hi hk
  change lw ws (ansLane6 (planOfH P17H) i + 2) < 2 ^ (64 - g) at lanePow
  rw [planOfH_P17H_eq] at lanePow
  obtain ⟨fixed, lane⟩ := signedPowAddressH hi hk
  have hs := signedSameEntryH i hi
  have hp : Lvm6.Q.powOK g (aOf (decode6 signedPlanH ws) i) = true := by
    have ha := aOf_lanes6 signedStreamH size (i := i) (by simpa [fixed] using hs.1)
    have hb := ansLane6_bound signedStreamH size (e := i) (by simpa [fixed] using hs.1)
    have hl : ((ws.drop (ansLane6 signedPlanH i)).take 4).length = 4 := by
      rw [List.length_take, List.length_drop]
      omega
    have answer := Lvm.QLink.u64At_digest hl ha (k := 2) (by norm_num)
    rw [Lvm.QLink.lw_of_slice (ws := ws) (a := ansLane6 signedPlanH i) (n := 4) (l := 2)
      (by norm_num) (by omega)] at answer
    change Lvm6.Q.powLane (aOf (decode6 signedPlanH ws) i) = _ at answer
    rw [Lvm6.Q.powOK, answer, ← lane]
    exact decide_eq_true lanePow
  rw [signedAnswerH ws hi, fixed]
  exact hp

/-- **`hQ` and the `σ_leaf` signature on the deployed Wave 1A circuit**. -/
theorem famQ6H_link {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} {ws : List Word}
    (h : OkAt c M (famQ6H lay) p) (hin : QIn6 physicalPlanH opensP17H lay6 ws M)
    (hProj : Multiproof.Plan.ProjectedLinks physicalPlanH lay6 opensP17H M) (hws : 2 ^ 16 ≤ ws.length)
    {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hg : M.k sigI.flag = 1) (hks : SigKSin sigI M.k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pSH lay p)).1.1 M.k)
    (hgl : M.k sigIl.flag = 1) (hksL : SigKSinC sigIl M.k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pSH lay p)).1.2.pa M.k) :
    SignedChildLinkH (digAt M.k sigI.cL) ws ∧
      ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 physicalPlanH ws) ∧
      SigOk (digAt M.k sigI.vk) (digAt M.k sigI.md) (sigAt' M.k sigI.sg) = true ∧
      SigOk (digAt M.k sigIl.vk) (traceDigest []) (sigAtP M.k sigIl.sg) = true := by
  obtain ⟨-, hL, hS, -, -⟩ := famQ6H_parts h
  obtain ⟨hsig, hleaf, hch, hcp, hmg, hnk⟩ := qsig6_sound (by decide) hS hg hks hbits hinj' hgl hksL hbitsL
  refine ⟨?_, ?_, hsig, hleaf⟩
  · unfold SignedChildLinkH
    rw [physicalPlanH_eq] at hin
    have hl := hL.1
    have hA := hL.2
    simp only [layerLinkH, physicalPlanH_eq, opensP17H_eq] at hl hA
    rw [opensP17H_eq] at hin
    have hqOk : QOk6 signedPlanH opensTabP17H lay6 := qOk6_sound
      (qOk6_of_S signedStreamH (qOkS6_mono signedQOkH (by decide) (by decide) (by decide)))
    rw [physicalPlanH_eq, opensP17H_eq] at hProj
    have hlk := signedStreamSoundH hqOk hin hProj hws hinj hN hNs hl hA
    exact (sigI_cL ▸ hlk)
  · have h0 : (physicalPlanH.getD 0 default).len = 7 := by
      rw [physicalPlanH_eq]; decide +kernel
    have h2 : 2 ≤ physicalPlanH.length := by rw [physicalPlanH_eq, signedCountH]; decide
    have h1 : 152 ≤ (physicalPlanH.getD 1 default).len := by
      rw [physicalPlanH_eq]; decide +kernel
    refine childHdr6_of_cells h0 h2 h1 ?_
      (fun j hj => hin.stream j (by change j < 2 ^ 16; omega)) hcp hmg hnk hch
    rw [wordsBytes_length]
    have hl : (physicalPlanH.getD 1 default).len = 856 := by
      rw [physicalPlanH_eq]; decide +kernel
    rw [hl]
    clear * - hws
    omega

/-! ## The PoW rows at Wave 1A -/

/-- Every grind of the Wave 1A plan is at most 64 bits. -/
theorem powG64H {i : ℕ} (hi : i < (planOfH P17H).length) {st g : ℕ}
    (hk : ((planOfH P17H).getD i default).k = .fs st g) : g ≤ 64 := by
  have hm : (planOfH P17H).getD i default ∈ planOfH P17H := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hB := nodeStaticBH_true
  simp only [nodeStaticBH, nodeStaticG, Bool.and_eq_true] at hB
  have h := List.all_eq_true.mp hB.2 _ hm
  rw [hk] at h
  exact of_decide_eq_true h

/-- **`pow` from the Wave 1A PoW rows**. -/
theorem powLanes6H_of_rows {lay : Lay} {z : ℕ → FK} {ws : List Word} (hrows : PowRowsHoldAt powAnsH lay z)
    (hstream : ∀ j < 2 ^ 16, (memOf lay z).k (sbC + j) = laneK ws j)
    (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) (hwl : ws.length ≤ 2 ^ 16) :
    PowLanes6 (planOfH P17H) ws := by
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0
    exact (ws.getD _ 0).isLt
  have hmem : (sbC + Lvm6.Q.ansLane6 (planOfH P17H) i, g) ∈ powAnsH := by
    rw [powAnsH, powAnsOf_eq]
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [hk]
    simp only [if_pos (Nat.one_le_iff_ne_zero.mpr hg0)]
  obtain ⟨bw, hb⟩ := hrows _ hmem
  have h1 := powRange_sem lay z 0 g (powG64H hi hk) (fun j ↦ .word (bw + j) 0)
    (.cell ⟨.K, sbC + Lvm6.Q.ansLane6 (planOfH P17H) i + 2, []⟩) (fun j ↦ ⟨bw + j, 0, rfl⟩) rfl hb
  have h2 : kToNat ((memOf lay z).k (sbC + (Lvm6.Q.ansLane6 (planOfH P17H) i + 2))) < 2 ^ (64 - g) := h1
  have hb4 : Lvm6.Q.ansLane6 (planOfH P17H) i + 4 ≤ ws.length := Lvm6.Q.ansLane6_bound streamOkP17H hw hi
  rw [hstream _ (by omega)] at h2
  exact h2

end Lvm6.Node.Dep

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.Loop Lvm.Loop.Build Lvm.Har Lvm.E2V Lvm.Q2 Lvm.QLink LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps
open Lvm6.RideH1 (RidePreOut ridePrefixH1 stackedClaimsH1)
open Lvm6.RideH1.Q (preFrobItems)
open Lvm6.QC.Frob6 (frobEnd6 batchOnly6 layFrobEnd6 layBatchOnly6)

/-- **The Wave 1A plan's hashed stream length** (`275,656`). -/
theorem rawStreamSizeH : hashedLen6 (planOfH P17H) = 275656 := by
  rw [planOfH_P17H_eq]
  decide +kernel

/-- **The PoW lanes on the Wave 1A canonical words**. -/
theorem canonicalPowLanesH {ws : List Word} (enough : hashedLen6 (planOfH P17H) ≤ 8*ws.length)
    (h : PowLanes6 (planOfH P17H) ws) : PowLanes6 (planOfH P17H) (canonicalWordsH ws) := by
  have hs : hashedLen6 signedPlanH ≤ 8*ws.length := by rwa [signedGeometryH, ← rawStreamSizeH]
  have hp := Dep.signedPowOKH hs h
  have hr : hashedLen6 planP17H ≤ 8*ws.length := by
    rw [← planOfH_P17H_eq]
    exact enough
  have hc := canonicalWordsH_decode ws hs hr
  rw [← hc, ← planOfH_P17H_eq] at hp
  exact powLanes_of_powOK streamOkP17H (by simpa using enough) hp

theorem openingSlots_layeredH {ws : List Word} {M : Mem}
    (hw : hashedLen6 (planOfH P17H) ≤ 8*ws.length)
    (hM : ∀ j < ws.length, (logicalMemH M).k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws) :
    QC.PowLayO M layOH ∧ QC.OEvMatch M layOH ((segOH ws).map toEv) := by
  obtain ⟨work, read⟩ := open_slots_rowH hw hM hpow
  rw [← rowLayO_physicalH]
  exact ⟨openingPow_originalH rowLayO_fixedH work, openingEvents_originalH rowLayO_fixedH read⟩

theorem preFrobSlots_fixedH : (layItems preFrobItems aTreeH).all fixedEventH = true := by
  unfold aTreeH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

theorem frobEndSlots_fixedH : (layFrobEnd6 aFrobH).all fixedOpeningH = true := by
  unfold aFrobH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

theorem frobEndSlots_layoutH : (layFrobEnd6 aFrobH).map layerSlotH = layFrobEnd6 aFrobH := by
  unfold aFrobH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

theorem batchSlots_fixedH : (layBatchOnly6 P17.gRing aBatchH).all fixedOpeningH = true := by
  unfold aBatchH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

theorem batchSlots_layoutH :
    (layBatchOnly6 P17.gRing aBatchH).map layerSlotH = layBatchOnly6 P17.gRing aBatchH := by
  unfold aBatchH partLaneH
  rw [Lvm6.planOfH_P17H_eq]
  decide +kernel

theorem frob_parts_layeredH {ws : List Word} {M : Mem}
    (hw : hashedLen6 (planOfH P17H) ≤ 8*ws.length)
    (hM : ∀ j < ws.length, (logicalMemH M).k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws) :
    (QC.PowLayO M (layFrobEnd6 aFrobH) ∧ NoRows (segFrobEndH ws) ∧
      QC.OEvMatch M (layFrobEnd6 aFrobH) ((segFrobEndH ws).map toEv)) ∧
    (QC.PowLayO M (layBatchOnly6 P17.gRing aBatchH) ∧ NoRows (segBatchH ws) ∧
      QC.OEvMatch M (layBatchOnly6 P17.gRing aBatchH) ((segBatchH ws).map toEv)) := by
  obtain ⟨⟨pF, nF, eF⟩, ⟨pB, nB, eB⟩⟩ := frob_parts_slotsH hw hM hpow
  refine ⟨⟨?_, nF, ?_⟩, ⟨?_, nB, ?_⟩⟩
  · rw [← frobEndSlots_layoutH]; exact openingPow_originalH frobEndSlots_fixedH pF
  · rw [← frobEndSlots_layoutH]; exact openingEvents_originalH frobEndSlots_fixedH eF
  · rw [← batchSlots_layoutH]; exact openingPow_originalH batchSlots_fixedH pB
  · rw [← batchSlots_layoutH]; exact openingEvents_originalH batchSlots_fixedH eB

section Decision
variable {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (logicalMemH M).k j = laneK ws j)
  (hpow : PowLanes6 (planOfH P17H) ws)

set_option hygiene false in
local notation "τC" => decode6 (planOfH P17H) ws
set_option hygiene false in
local notation "πC" => reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)

include hw hM hpow in
/-- **The Wave 1A decision from the runs at `M`** (`dec_of_split_layered` at Wave 1A). -/
theorem dec_of_split_layeredH {inst : Hdr → Lvm6.Ty.TyInst6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest}
    {P : RidePreOut → Prop}
    (hPre : Runs M (layItems preFrobItems aTreeH)
      (ridePrefixH1 (inst (hdrOf6H πC)).Ti (inst (hdrOf6H πC)).pw (inst (hdrOf6H πC)).acc (rowsBK2 Bh 3471 3936)) P)
    (htail : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      ∀ p, P p →
        ∃ μ rls fcl lam cl,
          afterV (frobEnd6 p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v) (segFrobEndH ws) =
            some (.ret (μ, rls, fcl)) ∧
          afterV (batchOnly6 P17.gRing fcl
              (c0 :: stackedClaimsH1 (hdrOf6H πC).h (inst (hdrOf6H πC)).Ti p.δ p.ρ p.dd p.u p.o p.st))
              (segBatchH ws) = some (.ret (lam, cl)) ∧
          afterV (whir P17H cl) (segOH ws) = some (.ret true)) :
    F6H inst whir P17H vk πC (accOfH P17H πC τC) = true := by
  obtain ⟨⟨pP, nP, eP⟩, -⟩ := split6H hw hM hpow
  obtain ⟨c0, hc⟩ := hc6H hw hM hpow
  exact dec_of_runsH hPre (split_accH ws)
    (powLay_originalH preFrobSlots_fixedH pP) nP (eventMatch_originalH preFrobSlots_fixedH eP)
    hc (htail c0 hc)

end Decision

end Lvm6.Node.Split
