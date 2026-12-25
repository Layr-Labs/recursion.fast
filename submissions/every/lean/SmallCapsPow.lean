import SmallCapsLink

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Multiproof.Plan

def powOffsets (e : PE6 × Nat) (ends : Nat × Nat) : Bool :=
  match e.1.k with
  | .fs _ _ => decide (toSigned e.2 = e.2 ∧ ends.1 = ends.2)
  | _ => true

noncomputable def powAddressesAgree : Bool :=
  (List.zipWith powOffsets Lvm6.Plan2.planP2.zipIdx ((offsL Lvm6.Plan2.planP2 1).zip (offsL signedPlan 1))).all id

theorem powAddressesChecked : powAddressesAgree = true := by
  decide +kernel

theorem signedPowAddress {i st grind : Nat} (hi : i < Lvm6.Plan2.planP2.length)
    (hk : (Lvm6.Plan2.planP2.getD i default).k = .fs st grind) :
    toSigned i = i ∧ ansLane6 Lvm6.Plan2.planP2 i = ansLane6 signedPlan i := by
  have hs : i < signedPlan.length := by rwa [signedCount, ← rawCount]
  have offsets_len (p : List PE6) (acc : Nat) : (offsL p acc).length = p.length+1 := by
    induction p generalizing acc with
    | nil => rfl
    | cons e es ih => simp [offsL, ih]
  have h₁ : i < (offsL Lvm6.Plan2.planP2 1).length := by rw [offsets_len]; omega
  have h₂ : i < (offsL signedPlan 1).length := by rw [offsets_len]; omega
  have get : (Lvm6.Plan2.planP2.zipIdx)[i]? = some (Lvm6.Plan2.planP2.getD i default, i) := by
    rw [List.getElem?_zipIdx]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  let a := (offsL Lvm6.Plan2.planP2 1)[i]'h₁
  let b := (offsL signedPlan 1)[i]'h₂
  have zipped : (List.zipWith powOffsets Lvm6.Plan2.planP2.zipIdx
      ((offsL Lvm6.Plan2.planP2 1).zip (offsL signedPlan 1)))[i]? =
      some (powOffsets (Lvm6.Plan2.planP2.getD i default, i) (a,b)) := by
    rw [List.getElem?_zipWith, get]
    have hz : ((offsL Lvm6.Plan2.planP2 1).zip (offsL signedPlan 1))[i]? = some (a,b) :=
      List.getElem?_zip_eq_some.mpr ⟨by simp [a, List.getElem?_eq_getElem h₁],
        by simp [b, List.getElem?_eq_getElem h₂]⟩
    simp [hz]
  have hmem := List.mem_of_getElem? zipped
  have check := (List.all_eq_true.mp powAddressesChecked) _ hmem
  simp only [id, powOffsets, hk, decide_eq_true_eq] at check
  have sameEntry := (signedSameEntry i hi).2
  rw [check.1] at sameEntry
  have ha : eLane6 Lvm6.Plan2.planP2 i = eLane6 signedPlan i := by
    rw [← eLaneF_eq, ← eLaneF_eq]
    simp only [eLaneF, Nat.min_eq_left hi.le, Nat.min_eq_left hs.le,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, Option.getD_some]
    exact congrArg (· / 8) check.2
  exact ⟨check.1, by simp only [ansLane6, ha, sameEntry]⟩

theorem signedAnswer (ws : List Word) {i : Nat} (hi : i < Lvm6.Plan2.planP2.length) :
    aOf (semanticTrace ws) i = aOf (physicalTrace ws) (toSigned i) := by
  have hc : i < (semanticTrace ws).length := by simpa [semanticTrace] using hi
  have hp : toSigned i < (physicalTrace ws).length := by
    simpa only [physicalTrace, decode6_length] using (signedSameEntry i hi).1
  have get (tr : Trace) (j : Nat) (h : j < tr.length) :
      tr.getD j dflt = tr.getD j default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  unfold aOf
  rw [get _ _ hc, get _ _ hp]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hi]
  rfl

end Multiproof.SmallCaps
