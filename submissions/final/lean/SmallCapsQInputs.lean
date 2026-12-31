-- Modified by the submitting authors to reuse checked SmallCaps static plan facts.
import SmallCapsWordMap
import Lvm6NodeDeploy

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open Lvm Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep

theorem outsideBool {i : Nat} (h : outsideOpenings i = true) :
    ∀ o ∈ opensTabP17, ¬inside o i := by
  simp only [outsideOpenings, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  intro o ho
  simp only [opensConcrete, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem assn_unchanged {i : Nat} (hi : i < planP17.length) (h : outsideOpenings i = true) :
    eLane6 signedPlan i = eLane6 planP17 i ∧ ansLane6 signedPlan i = ansLane6 planP17 i := by
  have outside := outsideBool h
  have eq : eLane6 signedPlan i = eLane6 planP17 i :=
    (congrArg (fun x => x/8) (outsideOffset_agree hi.le outside)).symm
  have entry := (signedSameEntry i hi).2
  rw [toSigned_outside outside] at entry
  exact ⟨eq, by simp only [ansLane6, eq, entry]⟩

def tableSpec (P : List PE6) : List (Nat × Nat × Nat) :=
  P.zipIdx.filterMap fun (e, i) =>
    match e.k with
    | .fs st _ => some (i,st,e.len)
    | .seed => some (i,0,e.len)
    | _ => none

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem tableChecks :
    (tableSpec signedPlan = tableSpec planP17) ∧
    ((tableSpec planP17).all (fun p =>
      decide (p.1 < 3107 ∧ p.2.1 < 3107) && outsideOpenings p.1 && outsideOpenings p.2.1) = true) ∧
    (hashedLen6 planP17 = 411976) := by
  decide +kernel

theorem tableSpec_shared : tableSpec signedPlan = tableSpec planP17 := tableChecks.1

theorem tableSpec_outside : (tableSpec planP17).all (fun (i, st, _) =>
    decide (i < 3107 ∧ st < 3107) && outsideOpenings i && outsideOpenings st) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i, st, n⟩ h
  exact List.all_eq_true.mp tableChecks.2.1 (i, st, n) h

def tableLanes (P : List PE6) (lay : Layout6) (r : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (lay.sb+eLane6 P r.1, lay.sb+ansLane6 P r.2.1, r.2.2)

theorem tableEntries_decompose (P : List PE6) (lay : Layout6) :
    qltEntries6 P lay = [(lay.sb,lay.sb+1,Lvm.QLink.lane0C),(lay.sb+1,lay.sb+2,lane1C6)] ++
    (tableSpec P).map (tableLanes P lay) ++
    (List.range (17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P/8)).map (fun k =>
      let q := hashedLen6 P/8+k
      (lay.sb+q,lay.sb+q+1,Lvm.QLink.padLane (hashedLen6 P) q)) := by
  unfold qltEntries6 tableSpec
  rw [List.map_filterMap]
  congr 2
  apply List.filterMap_congr
  rintro ⟨e, i⟩ _
  cases h : e.k <;> simp only [h, tableLanes, Option.map_some, Option.map_none]

theorem table_kept : qltData6 physicalPlan lay6 = qltData6 P6 lay6 := by
  have rawGeom := tableChecks.2.2
  change qltData6 physicalPlan lay6 = qltData6 (planOf P17) lay6
  rw [physicalPlan_eq, planOf_P17_eq]
  have maps : (tableSpec planP17).map (tableLanes signedPlan lay6) =
      (tableSpec planP17).map (tableLanes planP17 lay6) := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨i, st, n⟩ := r
    have hit := List.all_eq_true.mp tableSpec_outside _ hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨⟨⟨hi, hs⟩, first⟩, prior⟩ := hit
    rw [← rawCount] at hi hs
    simp only [tableLanes, (assn_unchanged hi first).1, (assn_unchanged hs prior).2]
  have eq : qltEntries6 signedPlan lay6 = qltEntries6 planP17 lay6 := by
    rw [tableEntries_decompose, tableEntries_decompose, signedGeometry, rawGeom, tableSpec_shared, maps]
  simp only [qltData6, qltPadded6, eq]

def positionLaneCheck : Bool :=
  opensP17.all fun o => (List.range o.t).all fun j =>
    let i := o.pd0+j/o.per
    decide (i < 3107) && outsideOpenings i

theorem positions_kept : positionLaneCheck = true := by
  rw [positionLaneCheck, opensP17_eq]
  decide +kernel

theorem posLane_same {o : Open6Q} (ho : o ∈ opensP17) {j : Nat} (hj : j < o.t) :
    ansLane6 physicalPlan (o.pd0+j/o.per) = ansLane6 P6 (o.pd0+j/o.per) := by
  have check := positions_kept
  unfold positionLaneCheck at check
  have eq := (List.all_eq_true.mp (List.all_eq_true.mp check o ho)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
  change ansLane6 physicalPlan _ = ansLane6 (planOf P17) _
  rw [physicalPlan_eq, planOf_P17_eq]
  exact (assn_unchanged (rawCount ▸ eq.1) eq.2).2

theorem posBits_same {ws : List RecursionFast.Word} {k : Nat} (hk : k < opensP17.length)
    {j : Nat} (hj : j < (opensP17.getD k default).t) (z : Nat) :
    ansBit6 physicalPlan ws ((opensP17.getD k default).pd0+j/(opensP17.getD k default).per)
      (j%(opensP17.getD k default).per*(opensP17.getD k default).h+z) =
    ansBit6 P6 ws ((opensP17.getD k default).pd0+j/(opensP17.getD k default).per)
      (j%(opensP17.getD k default).per*(opensP17.getD k default).h+z) := by
  have ho : opensP17.getD k default ∈ opensP17 := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  unfold ansBit6
  rw [posLane_same ho hj]

end Multiproof.SmallCaps
