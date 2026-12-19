-- New for every H(0) (Δ6 step 4, route D): `SmallCapsQInputs`' instance facts at H(0). The signed physical plan
-- `physicalPlanH` keeps the QLT table and the answer lane of every drawn position of the H(0) openings
-- (`table_keptH`, `posLane_sameH`): the `table` and `lanes` fields of `PlanFacts6H`. The generic `tableSpec`,
-- `tableLanes`, `tableEntries_decompose` are the leader module's and are not copied.
import SmallCapsQInputs
import SmallCapsWordMapH

/-!
# The H(0) QLT inputs are kept by the signed plan

A copy of `SmallCapsQInputs` with the H(0) renames (`planP17` → `planP17H`, `signedPlan` → `signedPlanH`,
`opensTabP17` → `opensTabP17H`, `outsideOpenings` → `outsideOpeningsH`, `3340` → `3294`, `410816` → `403456`).

* **`assn_unchangedH`**: outside the H(0) openings an entry's lane and its answer lane are the same in the plan and
  the signed plan.
* **`tableSpec_sharedH`**, **`tableSpec_outsideH`** (kernel): the QLT entries' specification is the same in both
  plans and lies outside the openings.
* **`table_keptH`**: `qltData6 physicalPlanH lay6 = qltData6 (planOfH P17H) lay6`.
* **`positions_keptH`** (kernel), **`posLane_sameH`**: every drawn position of an H(0) opening reads its answer
  lane at the same place in both plans.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open Lvm Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep

/-- `outsideOpeningsH` as a statement over the H(0) openings. -/
theorem outsideBoolH {i : Nat} (h : outsideOpeningsH i = true) :
    ∀ o ∈ opensTabP17H, ¬inside o i := by
  simp only [outsideOpeningsH, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  intro o ho
  simp only [opensConcreteH, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- **Outside the H(0) openings, lanes agree** (`assn_unchanged` at H(0)). -/
theorem assn_unchangedH {i : Nat} (hi : i < planP17H.length) (h : outsideOpeningsH i = true) :
    eLane6 signedPlanH i = eLane6 planP17H i ∧ ansLane6 signedPlanH i = ansLane6 planP17H i := by
  have outside := outsideBoolH h
  have eq : eLane6 signedPlanH i = eLane6 planP17H i :=
    (congrArg (fun x => x/8) (outsideOffset_agreeH hi.le outside)).symm
  have entry := (signedSameEntryH i hi).2
  rw [toSignedH_outside outside] at entry
  exact ⟨eq, by simp only [ansLane6, eq, entry]⟩

/-- **The QLT specification is the same in the H(0) plan and its signed plan** (kernel). -/
theorem tableSpec_sharedH : tableSpec signedPlanH = tableSpec planP17H := by decide +kernel

/-- **Every H(0) QLT entry and its stream source lie outside the openings** (kernel). -/
theorem tableSpec_outsideH : (tableSpec planP17H).all (fun (i, st, _) =>
    decide (i < 3294 ∧ st < 3294) && outsideOpeningsH i && outsideOpeningsH st) = true := by
  decide +kernel

/-- **The signed H(0) plan keeps the QLT table** (`table_kept` at H(0)). -/
theorem table_keptH : qltData6 physicalPlanH lay6 = qltData6 (planOfH P17H) lay6 := by
  have rawGeom : hashedLen6 planP17H = 403456 := by decide +kernel
  change qltData6 physicalPlanH lay6 = qltData6 (planOfH P17H) lay6
  rw [physicalPlanH_eq, planOfH_P17H_eq]
  have maps : (tableSpec planP17H).map (tableLanes signedPlanH lay6) =
      (tableSpec planP17H).map (tableLanes planP17H lay6) := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨i, st, n⟩ := r
    have hit := List.all_eq_true.mp tableSpec_outsideH _ hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨⟨⟨hi, hs⟩, first⟩, prior⟩ := hit
    rw [← rawCountH] at hi hs
    simp only [tableLanes, (assn_unchangedH hi first).1, (assn_unchangedH hs prior).2]
  have eq : qltEntries6 signedPlanH lay6 = qltEntries6 planP17H lay6 := by
    rw [tableEntries_decompose, tableEntries_decompose, signedGeometryH, rawGeom, tableSpec_sharedH, maps]
  simp only [qltData6, qltPadded6, eq]

/-- Every drawn position of an H(0) opening reads a plan entry outside the openings. -/
def positionLaneCheckH : Bool :=
  opensP17H.all fun o => (List.range o.t).all fun j =>
    let i := o.pd0+j/o.per
    decide (i < 3294) && outsideOpeningsH i

/-- **The H(0) positions' lanes are kept** (kernel). -/
theorem positions_keptH : positionLaneCheckH = true := by decide +kernel

/-- **A drawn position's answer lane is the same in both H(0) plans** (`posLane_same` at H(0)). -/
theorem posLane_sameH {o : Open6Q} (ho : o ∈ opensP17H) {j : Nat} (hj : j < o.t) :
    ansLane6 physicalPlanH (o.pd0+j/o.per) = ansLane6 (planOfH P17H) (o.pd0+j/o.per) := by
  have check := positions_keptH
  unfold positionLaneCheckH at check
  have eq := (List.all_eq_true.mp (List.all_eq_true.mp check o ho)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
  change ansLane6 physicalPlanH _ = ansLane6 (planOfH P17H) _
  rw [physicalPlanH_eq, planOfH_P17H_eq]
  exact (assn_unchangedH (rawCountH ▸ eq.1) eq.2).2

end Multiproof.SmallCaps
