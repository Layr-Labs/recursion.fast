import Lvm6NodeSplitOpen
import Lvm6NodeSlots
set_option autoImplicit false
set_option maxRecDepth 25000
namespace Lvm6.Node.Split
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.Loop Lvm.Loop.Build Lvm.Har Lvm.E2V Lvm.Q2 Lvm.QLink LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps
theorem powLanes_of_powOK {P:List PE6} {ws:List Word} (stream:streamOkL6 P=true)
    (size:hashedLen6 P≤8*ws.length) (h:PowOK6 P (decode6 P ws)):PowLanes6 P ws:=by
  intro i hi st g hk
  have checked:=h i hi st g hk
  have ha:=aOf_lanes6 stream size hi
  have hb:=ansLane6_bound stream size (e:=i) hi
  have len:((ws.drop (ansLane6 P i)).take 4).length=4:=by
    rw [List.length_take,List.length_drop]
    omega
  have answer:=Lvm.QLink.u64At_digest len ha (k:=2) (by decide)
  rw [Lvm.QLink.lw_of_slice (ws:=ws) (a:=ansLane6 P i) (n:=4) (l:=2)
    (by decide) (by omega)] at answer
  change Lvm6.Q.powLane (aOf (decode6 P ws) i)=_ at answer
  rw [Lvm6.Q.powOK,answer,decide_eq_true_eq] at checked
  exact checked
theorem rawStreamSize:hashedLen6 P6=410816:=by
  exact Lvm6.QK.W.blocks_P17.1
theorem canonicalPowLanes {ws:List Word} (enough:hashedLen6 P6≤8*ws.length)
    (h:PowLanes6 P6 ws):PowLanes6 P6 (canonicalWords ws):=by
  have hs:hashedLen6 signedPlan≤8*ws.length:=by rwa [signedGeometry,← rawStreamSize]
  have hp:=Dep.signedPowOK hs h
  have hr:hashedLen6 planP17≤8*ws.length:=by
    rw [← planOf_P17_eq,← show P6=planOf P17 from rfl]
    exact enough
  have hc:=canonicalWords_decode ws hs hr
  rw [← hc,← planOf_P17_eq,← show P6=planOf P17 from rfl] at hp
  exact powLanes_of_powOK streamOkP17 (by simpa using enough) hp
theorem openingSlots_layered {ws:List Word} {M:Mem}
    (hw:hashedLen6 P6≤8*ws.length)
    (hM : ∀ j < ws.length,(logicalMem M).k j=laneK ws j) (hpow:PowLanes6 P6 ws) :
    QC.PowLayO M layO∧QC.OEvMatch M layO ((segO ws).map toEv):=by
  obtain ⟨work,read⟩:=open_slots_row hw hM hpow
  rw [← rowLayO_physical]
  exact ⟨openingPow_original rowLayO_fixed work,openingEvents_original rowLayO_fixed read⟩
theorem ringSlots_fixed:(QC.layRing6 P17.gRing aRing).all fixedOpening=true:=by
  rw [kfix_4a_aRing_val]; decide +kernel
theorem ringSlots_layout:(QC.layRing6 P17.gRing aRing).map layerSlot=QC.layRing6 P17.gRing aRing:=by
  rw [kfix_4a_aRing_val]; decide +kernel
theorem ringSlots_layered {ws:List Word} {M:Mem}
    (hw:hashedLen6 P6≤8*ws.length)
    (hM : ∀ j < ws.length,(logicalMem M).k j=laneK ws j) (hpow:PowLanes6 P6 ws) :
    QC.PowLayO M (QC.layRing6 P17.gRing aRing)∧NoRows (segR ws) ∧
      QC.OEvMatch M (QC.layRing6 P17.gRing aRing) ((segR ws).map toEv):=by
  obtain ⟨grind,noRows,reads⟩:=ring_slots hw hM hpow
  rw [← ringSlots_layout]
  exact ⟨openingPow_original ringSlots_fixed grind,noRows,openingEvents_original ringSlots_fixed reads⟩
private theorem early_bounds :
    aSp=12781 ∧ aTy=14932 ∧ layEnd (treeItems 18) aTree ≤ 16481:=by
  rw [aSp,aTy,aTree,kfix_4a_partLane_eq,kfix_4a_partLane_eq,kfix_4a_partLane_eq,
    Lvm6.Q.eLane6_eq_F,Lvm6.Q.eLane6_eq_F,Lvm6.Q.eLane6_eq_F]
  decide +kernel
theorem kfix_4a_aSp_val:aSp=12781:=by exact early_bounds.1
theorem kfix_4a_aTy_val:aTy=14932:=by exact early_bounds.2.1
private theorem slots_before (its:List Lvm6.Item) (a:Nat) (h:layEnd its a ≤ 16481) :
    a ≤ 16481 ∧ (layItems its a).all fixedEvent=true:=by
  induction its generalizing a with
  | nil => exact ⟨h,rfl⟩
  | cons it its ih =>
    rw [layEnd_cons] at h
    obtain ⟨bound,tail⟩:=ih _ h
    rw [layItems_cons,List.all_append,tail,Bool.and_true]
    constructor
    · cases it <;> simp only [layEnd] at bound <;> omega
    · cases it <;> simp [layItems,layEnd,List.all_eq_true,fixedEvent] at bound ⊢ <;>
        repeat' first | (intro hx) | constructor | apply wordBeforeOpenings <;> omega

theorem treeSlots_fixed:(layItems (treeItems 18) aTree).all fixedEvent=true:=by
  refine (slots_before _ _ ?_).2
  exact early_bounds.2.2
theorem spongeSlots_fixed:(layItems (KB.spItemsB 12 ++ linkItems 12) aSp).all fixedEvent=true:=by
  refine (slots_before _ _ ?_).2
  rw [kfix_4a_aSp_val]; decide +kernel
theorem typedSlots_fixed:(layItems Lvm6.QD.tyItems aTy).all fixedEvent=true:=by
  refine (slots_before _ _ ?_).2
  rw [kfix_4a_aTy_val]; decide +kernel
section Decision
variable {ws:List Word} (hw:hashedLen6 P6≤8 * ws.length) {M:Mem}
  (hM : ∀ j < ws.length,(logicalMem M).k j=laneK ws j)
  (hpow:PowLanes6 P6 ws)
set_option hygiene false in
local notation "τC" => decode6 P6 ws
set_option hygiene false in
local notation "πC" => reassemble6 P6 (decode6 P6 ws)
include hw hM hpow in
theorem dec_of_split_layered {tyOf:Hdr→Lvm6.Ty.TyInst6}
    {ring:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6}
    {whir:Shape→StackClaim6→VerifierProgram Bool} {vk:Digest}
    {L:Lvm.M3.Lay} (hL:L=Lvm6.Ty.L6)
    {Pt:K.TreeOut→Prop} {Ps:K.SpOut→Prop} {Pl:SP.LinkOut→Prop} {Py:Lvm6.Ty.OpenClaimsE→Prop}
    (hT:Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) Pt)
    (hS:Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) Ps)
    (hK:Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 3021 3471 3936)) Pl)
    (hY:Runs M (layItems Lvm6.QD.tyItems aTy)
      (Lvm6.Ty.typedProgE (tyOf (hdrOf6 πC)).Ti L (tyOf (hdrOf6 πC)).pw (tyOf (hdrOf6 πC)).acc) Py)
    (htail : ∀ c0,afterV (commit6 P17) (segC ws)=some (.ret c0) →
      ∀ ot os lk oy,Pt ot→Ps os→Pl lk→Py oy →
      let t:=K.toS 18 (hdrOf6 πC).h ot; let s:=SP.spS os lk; let ty:=Lvm6.Ty.claimsOnStack oy
      [t.slices,s.slices].length + (stackedOf c0 t s ty).length≤P17.J₀ ∧
      ∃ cl,afterV (ring P17 [t.slices,s.slices] (stackedOf c0 t s ty)) (segR ws)=some (.ret cl) ∧
        afterV (whir P17 cl) (segO ws)=some (.ret true)) :
    F6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir) P17 vk πC (accOf P17 πC τC)=true:=by
  obtain ⟨⟨pT,nT,eT⟩,⟨pS,nS,eS⟩,⟨pY,nY,eY⟩,-⟩:=split6 hw hM hpow
  obtain ⟨c0,hc⟩:=hc6 hw hM hpow
  exact dec_of_runs hL hT hS hK hY (split_acc ws)
    (powLay_original treeSlots_fixed pT) nT (eventMatch_original treeSlots_fixed eT)
    (powLay_original spongeSlots_fixed pS) nS (eventMatch_original spongeSlots_fixed eS)
    (powLay_original typedSlots_fixed pY) nY (eventMatch_original typedSlots_fixed eY)
    hc (htail c0 hc)
end Decision
end Lvm6.Node.Split
