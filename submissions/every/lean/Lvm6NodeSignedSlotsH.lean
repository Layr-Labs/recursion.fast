-- New for every H(0) (Δ6 step 4): `Lvm6NodeSlots`' `Q_link`/`Q_sig`/PoW lemmas and `Lvm6NodeSignedSlots`'
-- layered slot facts and decision over the H(0) child (`famQ6H`, `physicalPlanH`, `opensP17H`, `powAnsH`), route D.
import SmallCapsLinkH
import Lvm6NodeSignedSlots
import Lvm6NodeChildOkH
import Lvm6NodeSplitOpenH
import Lvm6NodeQHarH
import Lvm6NodeFactsAt

/-!
# The H(0) node's signed slots (Δ6 step 4, route D)

The leader's lemmas with the H(0) renames (`famQ6` → `famQ6H`, `n6` → `n6H`, `pS` → `pSH`, `node6E` → `node6EH`,
`physicalPlan` → `physicalPlanH`, `opensP17` → `opensP17H`, `signedPlan` → `signedPlanH`, `planP17` → `planP17H`,
`P6` → `planOfH P17H`, `powAns` → `powAnsH`, `logicalMem` → `logicalMemH`, the H(0) lanes and segments):

* **`famQ6H_node`**, **`famQ6H_link`** (`famQ6_node`, `famQ6_link`): `node6EH` at any typed instance on the layout;
  `Q_link` and `Q_sig` give the H(0) signed link, the child header and both signatures.
* **`signedChildDigestH`**, **`signedPowOKH`**, **`powLanes6H_of_rows`**: CB-4's trace digest, the grinds on the
  semantic trace, the PoW rows at `powAnsH` give `PowLanes6`.
* **`rawStreamSizeH`**, **`canonicalPowLanesH`**, **`openingSlots_layeredH`**, **`ringSlots_layeredH`**,
  **`dec_of_split_layeredH`** (`Lvm6NodeSignedSlots` at H(0)): the slot facts on `logicalMemH M`'s view moved to
  `M`, and the H(0) decision from the runs at `M`.
-/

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

/-- `node6EH` reads its typed instance through the layout only. -/
theorem node6EH_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : node6EH Ti = node6EH Ti' := by
  funext pubC ain yIn own ownY gate
  simp only [node6EH, ty6_congr h]

/-- **`node6EH` on a typed instance with the deployed H(0) layout** (`famQ6_node` at H(0)). -/
theorem famQ6H_node {c : Ctx} {M : Mem} {Ti : TInst6} {p : Ptr} (h : OkAt c M (famQ6H Ti.lay) p) :
    OkAt c M (node6EH Ti (pubCOfH Ti.lay) ainC yInC ownC ownYC gateC) p := by
  have e : node6EH Ti = node6EH (tiOfH Ti.lay) := node6EH_congr rfl
  rw [e]
  exact (famQ6H_parts h).1

/-- **The H(0) child's signed link** (`SignedChildLink` at H(0); proof helper): the stream's hashed bytes are the
physical trace's, the semantic trace meets the H(0) plan for `c`, and the padding holds. -/
def SignedChildLinkH (c : Digest) (ws : List Word) : Prop :=
  (wordsBytes ws).take (hashedLen6 signedPlanH) = tagTrace :: traceBytes (physicalTraceH ws) ∧
    LinkOk6 planP17H c (semanticTraceH ws) ∧ PadOkB (wordsBytes ws) (hashedLen6 signedPlanH)

/-- **CB-4's trace digest at H(0)** (`signedChildDigest`): the digest cells hold the physical trace's digest. -/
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

/-- **The H(0) grinds pass on the semantic trace** (`signedPowOK` at H(0)). -/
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

/-- **`hQ` and the `σ_leaf` signature on the deployed H(0) circuit** (`famQ6_link` at H(0)). -/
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

/-! ## The PoW rows at H(0) -/

/-- Every grind of the H(0) plan is at most 64 bits (`powG64` at H(0)). -/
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

/-- **`pow` from the H(0) PoW rows** (`powLanes6_of_rows` at `powAnsH`). -/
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

/-- **The H(0) plan's hashed stream length** (`rawStreamSize` at H(0); `signedGeometryH`'s). -/
theorem rawStreamSizeH : hashedLen6 (planOfH P17H) = 403456 := by
  rw [planOfH_P17H_eq]
  decide +kernel

/-- **The PoW lanes on the H(0) canonical words** (`canonicalPowLanes` at H(0)). -/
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

theorem ringSlots_fixedH : (QC.layRing6 P17.gRing aRingH).all fixedOpeningH = true := by
  decide +kernel

theorem ringSlots_layoutH : (QC.layRing6 P17.gRing aRingH).map layerSlotH = QC.layRing6 P17.gRing aRingH := by
  decide +kernel

theorem ringSlots_layeredH {ws : List Word} {M : Mem}
    (hw : hashedLen6 (planOfH P17H) ≤ 8*ws.length)
    (hM : ∀ j < ws.length, (logicalMemH M).k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws) :
    QC.PowLayO M (QC.layRing6 P17.gRing aRingH) ∧ NoRows (segRH ws) ∧
      QC.OEvMatch M (QC.layRing6 P17.gRing aRingH) ((segRH ws).map toEv) := by
  obtain ⟨grind, noRows, reads⟩ := ring_slotsH hw hM hpow
  rw [← ringSlots_layoutH]
  exact ⟨openingPow_originalH ringSlots_fixedH grind, noRows, openingEvents_originalH ringSlots_fixedH reads⟩

theorem treeSlots_fixedH : (layItems (treeItemsH 18) aTreeH).all fixedEventH = true := by decide +kernel
theorem spongeSlots_fixedH : (layItems (KB.spItemsB 12 ++ linkItems 12) aSpH).all fixedEventH = true := by
  decide +kernel
theorem typedSlots_fixedH : (layItems Lvm6.QD.tyItems aTyH).all fixedEventH = true := by decide +kernel

section Decision
variable {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (logicalMemH M).k j = laneK ws j)
  (hpow : PowLanes6 (planOfH P17H) ws)

set_option hygiene false in
local notation "τC" => decode6 (planOfH P17H) ws
set_option hygiene false in
local notation "πC" => reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)

include hw hM hpow in
/-- **The H(0) decision from the runs at `M`** (`dec_of_split_layered` at H(0)): the split's slot facts on
`logicalMemH M` moved to `M` by the fixed slots. -/
theorem dec_of_split_layeredH {tyOf : Hdr → Lvm6.Ty.TyInst6}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest}
    {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hT : Runs M (layItems (treeItemsH 18) aTreeH) (K.treeProgH 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSpH) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLinkH) (ksLinkProgE2 12 10 (rowsBK2 Bh 3471 3936)) Pl)
    (hY : Runs M (layItems Lvm6.QD.tyItems aTyH)
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6H πC)).Ti L (tyOf (hdrOf6H πC)).pw (tyOf (hdrOf6H πC)).acc) Py)
    (htail : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6H πC).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17H.J₀ ∧
      ∃ cl, afterV (ring P17H [t.slices, s.slices] (stackedOf c0 t s ty)) (segRH ws) = some (.ret cl) ∧
        afterV (whir P17H cl) (segOH ws) = some (.ret true)) :
    F6H (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir P17H vk πC (accOfH P17H πC τC) = true := by
  obtain ⟨⟨pT, nT, eT⟩, ⟨pS, nS, eS⟩, ⟨pY, nY, eY⟩, -⟩ := split6H hw hM hpow
  obtain ⟨c0, hc⟩ := hc6H hw hM hpow
  exact dec_of_runsH hL hT hS hK hY (split_accH ws)
    (powLay_originalH treeSlots_fixedH pT) nT (eventMatch_originalH treeSlots_fixedH eT)
    (powLay_originalH spongeSlots_fixedH pS) nS (eventMatch_originalH spongeSlots_fixedH eS)
    (powLay_originalH typedSlots_fixedH pY) nY (eventMatch_originalH typedSlots_fixedH eY)
    hc (htail c0 hc)

end Decision

end Lvm6.Node.Split
