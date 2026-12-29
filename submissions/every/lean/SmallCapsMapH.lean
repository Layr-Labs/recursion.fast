-- New for every H(0) (Δ6 pilot, route D): `SmallCapsMap`'s schedule map at H(0): the H(0) plan `planP17H`
-- (3,294 entries), its signed plan `signedPlanH` and `toSignedH` (`SmallCapsLayerStaticH`) form a `ScheduleMap`.
import SmallCapsMap
import SmallCapsSiteChecksH

/-!
# The H(0) schedule map (`signedScheduleMapH`)

A copy of `SmallCapsMap` from `toSigned_inside` on, at H(0):

* `o0 o1 o2`, `toSigned`, `opensTabP17`, `planP17`, `signedPlan`, `3340` become `o0H o1H o2H`, `toSignedH`,
  `opensTabP17H`, `planP17H`, `signedPlanH`, `2602`;
* the kernel facts are re-checked at H(0) (`signedReplacedH`, `rawCountH`, `referencesCheckedH`, the zero field);
* the generic lemmas (`inside`, `sendWithin`, `row_index_inside`, `lay_index_inside`, `rowCoordinates`) are the
  leader's and are not copied.

The H(0) opening bounds of `toSignedH_inside` are `o0H` `[946, 2130)`, `o1H` `[2161, 2836)`, `o2H` `[2850, 3285)`.
Controls: `Lvm6ControlsMapH`.
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

/-- **Inside an H(0) opening, `toSignedH` is that opening's layer-major send.** -/
theorem toSignedH_inside {i : Nat} {o : Open6Q} (ho : o ∈ opensTabP17H) (hi : inside o i) :
    toSignedH i = sendWithin o i := by
  simp only [opensConcreteH, List.mem_cons, List.not_mem_nil, or_false] at ho
  have w0 : inside o0H i ↔ 1007 ≤ i ∧ i < 1727 := Iff.rfl
  have w1 : inside o1H i ↔ 1755 ≤ i ∧ i < 2235 := Iff.rfl
  have w2 : inside o2H i ↔ 2249 ≤ i ∧ i < 2594 := Iff.rfl
  rcases ho with rfl | rfl | rfl
  · simp [toSignedH, hi]
  · have h0 : ¬ inside o0H i := by rw [w0]; rw [w1] at hi; omega
    simp [toSignedH, h0, hi]
  · have h0 : ¬ inside o0H i := by rw [w0]; rw [w2] at hi; omega
    have h1 : ¬ inside o1H i := by rw [w1]; rw [w2] at hi; omega
    simp [toSignedH, h0, h1, hi]

/-- **Outside the H(0) openings, `toSignedH` is the identity.** -/
theorem toSignedH_outside {i : Nat} (hi : ∀ o ∈ opensTabP17H, ¬ inside o i) : toSignedH i = i := by
  simp only [opensConcreteH] at hi
  simp [toSignedH, hi o0H (by simp), hi o1H (by simp), hi o2H (by simp)]

/-- **`toSignedH` sends an opening's row-major index to its layer-major one** (`toSigned_at` at H(0)). -/
theorem toSignedH_at {o : Open6Q} (ho : o ∈ opensTabP17H) {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    toSignedH (o.i0 + Geometry.rowIndex (1 + o.path) row slot) =
      o.i0 + Geometry.layerIndex o.t row slot := by
  rw [toSignedH_inside ho (row_index_inside hr hs), sendWithin, Nat.add_sub_cancel_left,
    Geometry.toLayers_at _ (by omega)]

/-- **The H(0) signed plan is the H(0) plan with its three openings replaced** (`signedReplaced` at H(0)). -/
theorem signedReplacedH :
    signedPlanH = replaceGroup (replaceGroup (replaceGroup planP17H o0H) o1H) o2H := by
  exact Lvm6.Memo.eq_of_beq (by decide +kernel)

/-- **The H(0) plan has 3,294 entries** (`rawCount` at H(0): the leader's 3,340). -/
theorem rawCountH : planP17H.length = 2602 := by decide +kernel

/-- **Outside the H(0) openings the signed plan keeps the plan's entry** (`rawOutside_same` at H(0)). -/
theorem rawOutside_sameH {i : Nat} (hi : ∀ o ∈ opensTabP17H, ¬ inside o i) :
    signedPlanH.getD i default = planP17H.getD i default := by
  have h0 : o0H.i0 + width o0H ≤ planP17H.length := by rw [rawCountH]; decide +kernel
  have h1 : o1H.i0 + width o1H ≤ (replaceGroup planP17H o0H).length := by
    rw [replace_length _ _ h0, rawCountH]
    decide +kernel
  have h2 : o2H.i0 + width o2H ≤ (replaceGroup (replaceGroup planP17H o0H) o1H).length := by
    rw [replace_length _ _ h1, replace_length _ _ h0, rawCountH]
    decide +kernel
  have one (P : List PE6) (o : Open6Q) (ho : o ∈ opensTabP17H)
      (fit : o.i0 + width o ≤ P.length) : (replaceGroup P o).getD i default = P.getD i default := by
    have outside := hi o ho
    unfold inside at outside
    by_cases before : i < o.i0
    · exact replace_earlier P o before (by omega)
    · exact replace_later P o (by omega) (by omega)
  rw [signedReplacedH, one _ o2H (by simp [opensConcreteH]) h2,
    one _ o1H (by simp [opensConcreteH]) h1, one _ o0H (by simp [opensConcreteH]) h0]

/-- **The H(0) openings fit the H(0) plan** (`rawOpenOK` at H(0)). -/
theorem rawOpenOKH : opensOK planP17H opensTabP17H = true := by
  rw [← planOfH_P17H_eq, ← opensP17H_eq]
  exact opensOKP17H

/-- **`toSignedH` keeps every H(0) plan entry** (`signedSameEntry` at H(0)). -/
theorem signedSameEntryH (i : Nat) (hi : i < planP17H.length) :
    toSignedH i < signedPlanH.length ∧ signedPlanH.getD (toSignedH i) default = planP17H.getD i default := by
  by_cases opened : ∃ o ∈ opensTabP17H, inside o i
  · obtain ⟨o, ho, h⟩ := opened
    obtain ⟨r, y, hr, hy, ei⟩ := rowCoordinates h
    have addr : toSignedH i = o.i0 + Geometry.layerIndex o.t r y := by
      rw [ei]
      exact toSignedH_at ho hr hy
    have lim := (List.all_eq_true.mp opening_boundsH) _ ho
    simp only [decide_eq_true_eq] at lim
    have a := lay_index_inside hr hy
    unfold inside width at a
    unfold openWidths at lim
    refine ⟨by rw [addr]; omega, ?_⟩
    rw [addr, checkKinds_at (List.all_eq_true.mp kindsCheckedH _ ho) hr hy, ei]
    unfold Geometry.rowIndex
    rw [opensOK_at rawOpenOKH ho (by
      have hh := Nat.mul_le_mul_right (1 + o.path) (show r + 1 ≤ o.t by omega)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega), o.plan_getD hr (by omega)]
    rfl
  · have outside : ∀ o ∈ opensTabP17H, ¬ inside o i := fun o ho h => opened ⟨o, ho, h⟩
    rw [toSignedH_outside outside]
    exact ⟨by rw [signedCountH, ← rawCountH]; exact hi, rawOutside_sameH outside⟩

/-- **The reference check of an H(0) plan entry** (`referenceIndices` at H(0)): its Fiat–Shamir and node references
point below 3,294 to indices `toSignedH` fixes, and a node's predecessor is its parent in the signed plan. -/
noncomputable def referenceIndicesH (x : PE6 × Nat) : Bool :=
  let (entry, i) := x
  match entry.k with
  | .fs st _ => decide (st < 2602 ∧ toSignedH st = st)
  | .node pd _ _ _ cap =>
    decide (pd < 2602 ∧ toSignedH pd = pd ∧ i ≠ 0 ∧
      toSignedH (i - 1) = parentEntry opensTabP17H (toSignedH i)) &&
    match cap with
    | none => true
    | some (ce, _, _) => decide (ce < 2602 ∧ toSignedH ce = ce)
  | _ => true

/-- **Every H(0) plan entry passes the reference check** (`referencesChecked` at H(0)). -/
theorem referencesCheckedH : planP17H.zipIdx.all referenceIndicesH = true := by
  decide +kernel

/-- The reference check at one index (`reference_at` at H(0)). -/
theorem reference_atH {i : Nat} (hi : i < planP17H.length) :
    referenceIndicesH (planP17H.getD i default, i) = true := by
  apply (List.all_eq_true.mp referencesCheckedH)
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **The H(0) schedule map** (`signedScheduleMap` at H(0)): `toSignedH` maps the H(0) plan onto its signed plan,
with the signed parents of `opensTabP17H`. -/
theorem signedScheduleMapH :
    ScheduleMap planP17H signedPlanH toSignedH (parentEntry opensTabP17H) := by
  refine ⟨fun i hi => (signedSameEntryH i hi).1, fun i hi => (signedSameEntryH i hi).2, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i hi st g e
    have h := reference_atH hi
    simpa only [referenceIndicesH, e, decide_eq_true_eq, rawCountH] using h
  · intro i hi pd sh ht lvl cap e
    have h := reference_atH hi
    simp only [referenceIndicesH, e, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [rawCountH]
    refine ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, ?_⟩
    rintro ce co path rfl
    exact of_decide_eq_true h.2

end Multiproof.SmallCaps
