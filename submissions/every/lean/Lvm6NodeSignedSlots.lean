import Lvm6NodeSplitOpen
import Lvm6NodeSlots

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.Loop Lvm.Loop.Build Lvm.Har Lvm.E2V Lvm.Q2 Lvm.QLink LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps

theorem powLanes_of_powOK {P : List PE6} {ws : List Word} (stream : streamOkL6 P = true)
    (size : hashedLen6 P ≤ 8*ws.length) (h : PowOK6 P (decode6 P ws)) : PowLanes6 P ws := by
  intro i hi st g hk
  have checked := h i hi st g hk
  have ha := aOf_lanes6 stream size hi
  have hb := ansLane6_bound stream size (e := i) hi
  have len : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]
    omega
  have answer := Lvm.QLink.u64At_digest len ha (k := 2) (by decide)
  rw [Lvm.QLink.lw_of_slice (ws := ws) (a := ansLane6 P i) (n := 4) (l := 2)
    (by decide) (by omega)] at answer
  change Lvm6.Q.powLane (aOf (decode6 P ws) i) = _ at answer
  rw [Lvm6.Q.powOK, answer, decide_eq_true_eq] at checked
  exact checked

theorem rawStreamSize : hashedLen6 P6 = 392208 := Lvm6.Plan2.blocks_P2.1

theorem canonicalPowLanes {ws : List Word} (enough : hashedLen6 P6 ≤ 8*ws.length)
    (h : PowLanes6 P6 ws) : PowLanes6 P6 (canonicalWords ws) := by
  have hs : hashedLen6 signedPlan ≤ 8*ws.length := by rwa [signedGeometry, ← rawStreamSize]
  have hp := Dep.signedPowOK hs h
  have hr : hashedLen6 Lvm6.Plan2.planP2 ≤ 8*ws.length := by
    rw [← Lvm6.Plan2.plan2S_eq]
    exact enough
  have hc := canonicalWords_decode ws hs hr
  rw [← hc, ← Lvm6.Plan2.plan2S_eq] at hp
  exact powLanes_of_powOK streamOkP17 (by simpa using enough) hp

theorem openingSlots_layered {ws : List Word} {M : Mem}
    (hw : hashedLen6 P6 ≤ 8*ws.length)
    (hM : ∀ j < ws.length, (logicalMem M).k j = laneK ws j) (hpow : PowLanes6 P6 ws) :
    QC.PowLayO M layO ∧ QC.OEvMatch M layO ((segO ws).map toEv) := by
  obtain ⟨work, read⟩ := open_slots_row hw hM hpow
  rw [← rowLayO_physical]
  exact ⟨openingPow_original rowLayO_fixed work, openingEvents_original rowLayO_fixed read⟩

-- M-hr: both checks in one kernel evaluation (the kernel evaluates the ring's layout once for both).
theorem ringSlots_checks : (QC.layRing6 P17.gRing aRing).all fixedOpening = true ∧
    (QC.layRing6 P17.gRing aRing).map layerSlot = QC.layRing6 P17.gRing aRing := by
  decide +kernel

theorem ringSlots_fixed : (QC.layRing6 P17.gRing aRing).all fixedOpening = true := ringSlots_checks.1

theorem ringSlots_layout : (QC.layRing6 P17.gRing aRing).map layerSlot = QC.layRing6 P17.gRing aRing :=
  ringSlots_checks.2

theorem ringSlots_layered {ws : List Word} {M : Mem}
    (hw : hashedLen6 P6 ≤ 8*ws.length)
    (hM : ∀ j < ws.length, (logicalMem M).k j = laneK ws j) (hpow : PowLanes6 P6 ws) :
    QC.PowLayO M (QC.layRing6 P17.gRing aRing) ∧ NoRows (segR ws) ∧
      QC.OEvMatch M (QC.layRing6 P17.gRing aRing) ((segR ws).map toEv) := by
  obtain ⟨grind, noRows, reads⟩ := ring_slots hw hM hpow
  rw [← ringSlots_layout]
  exact ⟨openingPow_original ringSlots_fixed grind, noRows, openingEvents_original ringSlots_fixed reads⟩

/-- **The ride's slots are fixed events** (stage 2 has no separate tree, sponge or typed parts). -/
theorem rideSlots_fixed : (layItems rideItems2 aTree).all fixedEvent = true := by
  -- M-hr: no `unfold` (the kernel unfolds `rideItems2` itself).
  decide +kernel

section Decision
variable {ws : List Word} (hw : hashedLen6 P6 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, (logicalMem M).k j = laneK ws j)
  (hpow : PowLanes6 P6 ws)

set_option hygiene false in
local notation "τC" => decode6 P6 ws
set_option hygiene false in
local notation "πC" => reassemble6 P6 (decode6 P6 ws)

include hw hM hpow in
/-- **`dec_of_split` on the layered memory**: the ride run on `M` itself. -/
theorem dec_of_split_layered {Φ : PhasesR} {inst : Hdr → Lvm6.Ty.TyInst6}
    (hride : Φ.ride P17 = K.RideP.rideProgS inst P17) (hcommit : Φ.commit P17 = commit6 P17) {vk : Digest}
    {Pr : K.TreeOut × Lvm6.TreeOut × List StackClaim6 → Prop}
    (hRide : Runs M (layItems rideItems2 aTree)
      (K.RideP.rideProg (inst (hdrOfV Multiproof.SmallCaps2.vS2 πC)).Ti (inst (hdrOfV Multiproof.SmallCaps2.vS2 πC)).pw
        (inst (hdrOfV Multiproof.SmallCaps2.vS2 πC)).acc 18) Pr)
    (htail : ∀ c0, afterV (commit6 P17) (segC ws) = some (.ret c0) → ∀ r, Pr r →
      let t := K.toS 18 (hdrOfV Multiproof.SmallCaps2.vS2 πC).h r.1; let s := r.2.1; let ty := r.2.2
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (Φ.ring P17 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (Φ.whir P17 cl) (segO ws) = some (.ret true)) :
    F6RV Multiproof.SmallCaps2.vS2 Φ P17 vk πC (accOfV Multiproof.SmallCaps2.vS2 πC τC) = true := by
  obtain ⟨⟨pM, nM, eM⟩, -⟩ := split6 hw hM hpow
  obtain ⟨c0, hc⟩ := hc6 hw hM hpow
  exact dec_of_runsR hride hRide (split_acc ws)
    (powLay_original rideSlots_fixed pM) nM (eventMatch_original rideSlots_fixed eM)
    (by rw [hcommit]; exact hc) (htail c0 hc)

end Decision

end Lvm6.Node.Split

#print axioms Lvm6.Node.Split.inv0
#print axioms Lvm6.Node.Split.split_acc
#print axioms Lvm6.Node.Split.dec_of_split_layered
#print axioms Lvm6.Node.Split.ringSlots_fixed
#print axioms Lvm6.Node.Split.openingSlots_layered
