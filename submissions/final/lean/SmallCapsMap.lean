import SmallCapsSites
import MultiproofCanonical
import MultiproofReplace

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

def inside (o : Open6Q) (i : Nat) : Prop := o.i0 ≤ i ∧ i < o.i0 + width o

instance insideDecidable (o : Open6Q) (i : Nat) : Decidable (inside o i) := by
  unfold inside
  infer_instance

def o0 : Open6Q := ⟨993, 78, 432, 14, 19, 979, 6, 2, 32⟩
def o1 : Open6Q := ⟨2193, 47, 512, 11, 16, 2186, 8, 962, 32⟩
def o2 : Open6Q := ⟨2770, 30, 256, 10, 15, 2766, 8, 2174, 32⟩

theorem opensConcrete : opensTabP17 = [o0, o1, o2] := rfl

def sendWithin (o : Open6Q) (i : Nat) : Nat :=
  o.i0 + Geometry.toLayers o.t (1 + o.path) (i - o.i0)

def toSigned (i : Nat) : Nat :=
  if inside o0 i then sendWithin o0 i
  else if inside o1 i then sendWithin o1 i
  else if inside o2 i then sendWithin o2 i
  else i

theorem toSigned_inside {i : Nat} {o : Open6Q} (ho : o ∈ opensTabP17) (hi : inside o i) :
    toSigned i = sendWithin o i := by
  simp only [opensConcrete, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [toSigned, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (993 ≤ i ∧ i < 2163)
      change 2193 ≤ i ∧ i < 2757 at hi
      omega
    simp [toSigned, h0, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (993 ≤ i ∧ i < 2163)
      change 2770 ≤ i ∧ i < 3100 at hi
      omega
    have h1 : ¬ inside o1 i := by
      change ¬ (2193 ≤ i ∧ i < 2757)
      change 2770 ≤ i ∧ i < 3100 at hi
      omega
    simp [toSigned, h0, h1, hi]

theorem toSigned_outside {i : Nat} (hi : ∀ o ∈ opensTabP17, ¬ inside o i) :
    toSigned i = i := by
  simp only [opensConcrete] at hi
  simp [toSigned, hi o0 (by simp), hi o1 (by simp), hi o2 (by simp)]

theorem row_index_inside {o : Open6Q} {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    inside o (o.i0 + Geometry.rowIndex (1 + o.path) row slot) := by
  unfold inside Geometry.rowIndex width
  constructor
  · omega
  · have h := Nat.mul_le_mul_right (1 + o.path) (show row + 1 ≤ o.t by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm o.t] at h
    omega

theorem lay_index_inside {o : Open6Q} {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    inside o (o.i0 + Geometry.layerIndex o.t row slot) := by
  unfold inside Geometry.layerIndex width
  constructor
  · omega
  · have h := Nat.mul_le_mul_right o.t (show slot + 1 ≤ 1 + o.path by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

theorem toSigned_at {o : Open6Q} (ho : o ∈ opensTabP17) {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    toSigned (o.i0 + Geometry.rowIndex (1 + o.path) row slot) =
      o.i0 + Geometry.layerIndex o.t row slot := by
  rw [toSigned_inside ho (row_index_inside hr hs), sendWithin, Nat.add_sub_cancel_left,
    Geometry.toLayers_at _ (by omega)]

theorem rowCoordinates {o : Open6Q} {i : Nat} (h : inside o i) :
    ∃ row slot, row < o.t ∧ slot ≤ o.path ∧ i = o.i0 + Geometry.rowIndex (1 + o.path) row slot := by
  unfold inside width at h
  refine ⟨(i - o.i0) / (1 + o.path), (i - o.i0) % (1 + o.path), ?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
    omega
  · have := Nat.mod_lt (i - o.i0) (show 0 < 1 + o.path by omega)
    omega
  · rw [Geometry.rowIndex, Nat.div_add_mod', Nat.add_sub_of_le h.1]

theorem rawCount : planP17.length = 3107 := by decide +kernel

/-- `kfix_rg_append`: replacing an opening's group behind a prefix `A` that ends at or before the
opening only touches the suffix. -/
theorem kfix_rg_append (A Q : List PE6) (o : Open6Q) (hA : A.length ≤ o.i0) :
    replaceGroup (A ++ Q) o =
      A ++ (Q.take (o.i0 - A.length) ++ openingLayerEntries o ++ Q.drop (o.i0 - A.length + width o)) := by
  unfold replaceGroup
  rw [List.take_append, List.drop_append, List.take_of_length_le hA,
    List.drop_of_length_le (by omega), List.nil_append,
    show o.i0 + width o - A.length = o.i0 - A.length + width o by omega]
  simp only [List.append_assoc]

/-- `kfix_signed3`: the signed plan of three disjoint, ordered openings is the plan with the three
groups replaced in turn (generic, so the kernel compares no concrete lists). -/
theorem kfix_signed3 (P : List PE6) (a b c : Open6Q) (hab : a.i0 + width a ≤ b.i0)
    (hbc : b.i0 + width b ≤ c.i0) (hc : c.i0 + width c ≤ P.length) :
    signedFrom 0 P [a, b, c] = replaceGroup (replaceGroup (replaceGroup P a) b) c := by
  have ha : (P.take a.i0).length = a.i0 := by simp; unfold width at hab hbc hc; omega
  have e1 := kfix_rg_append [] P a (by simp)
  simp only [List.nil_append, List.length_nil, Nat.sub_zero] at e1
  rw [e1]
  have l1 : (P.take a.i0 ++ openingLayerEntries a).length = a.i0 + width a := by
    simp only [List.length_append, ha, openingLayerEntries_length, width]
  rw [kfix_rg_append _ _ b (by omega), l1]
  have l2 : (P.take a.i0 ++ openingLayerEntries a ++
      ((P.drop (a.i0 + width a)).take (b.i0 - (a.i0 + width a)) ++ openingLayerEntries b)).length
      = b.i0 + width b := by
    simp only [List.length_append, ha, openingLayerEntries_length, List.length_take, List.length_drop, width]
    unfold width at hab hbc hc; omega
  rw [show ∀ X Y Z W : List PE6, X ++ (Y ++ Z ++ W) = (X ++ (Y ++ Z)) ++ W by intros; simp,
    kfix_rg_append _ _ c (by omega), l2]
  simp only [signedFrom, List.append_assoc, Nat.sub_zero, width]

theorem signedReplaced :
    signedPlan = replaceGroup (replaceGroup (replaceGroup planP17 o0) o1) o2 :=
  kfix_signed3 planP17 o0 o1 o2 (by decide) (by decide) (by rw [rawCount]; decide)

theorem rawOutside_same {i : Nat} (hi : ∀ o ∈ opensTabP17, ¬ inside o i) :
    signedPlan.getD i default = planP17.getD i default := by
  have h0 : o0.i0 + width o0 ≤ planP17.length := by rw [rawCount]; decide +kernel
  have h1 : o1.i0 + width o1 ≤ (replaceGroup planP17 o0).length := by
    rw [replace_length _ _ h0, rawCount]
    decide +kernel
  have h2 : o2.i0 + width o2 ≤ (replaceGroup (replaceGroup planP17 o0) o1).length := by
    rw [replace_length _ _ h1, replace_length _ _ h0, rawCount]
    decide +kernel
  have one (P : List PE6) (o : Open6Q) (ho : o ∈ opensTabP17)
      (fit : o.i0 + width o ≤ P.length) : (replaceGroup P o).getD i default = P.getD i default := by
    have outside := hi o ho
    unfold inside at outside
    by_cases before : i < o.i0
    · exact replace_earlier P o before (by omega)
    · exact replace_later P o (by omega) (by omega)
  rw [signedReplaced, one _ o2 (by simp [opensConcrete]) h2,
    one _ o1 (by simp [opensConcrete]) h1, one _ o0 (by simp [opensConcrete]) h0]

theorem rawOpenOK : opensOK planP17 opensTabP17 = true := by
  rw [← planOf_P17_eq, ← opensP17_eq]
  exact opensOKP17

theorem signedSameEntry (i : Nat) (hi : i < planP17.length) :
    toSigned i < signedPlan.length ∧ signedPlan.getD (toSigned i) default = planP17.getD i default := by
  by_cases opened : ∃ o ∈ opensTabP17, inside o i
  · obtain ⟨o, ho, h⟩ := opened
    obtain ⟨r, y, hr, hy, ei⟩ := rowCoordinates h
    have addr : toSigned i = o.i0 + Geometry.layerIndex o.t r y := by
      rw [ei]
      exact toSigned_at ho hr hy
    have lim := (List.all_eq_true.mp opening_bounds) _ ho
    simp only [decide_eq_true_eq] at lim
    have a := lay_index_inside hr hy
    unfold inside width at a
    unfold openWidths at lim
    refine ⟨by rw [addr]; omega, ?_⟩
    rw [addr, checkKinds_at (List.all_eq_true.mp kindsChecked _ ho) hr hy, ei]
    unfold Geometry.rowIndex
    rw [opensOK_at rawOpenOK ho (by
      have hh := Nat.mul_le_mul_right (1 + o.path) (show r + 1 ≤ o.t by omega)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega), o.plan_getD hr (by omega)]
    rfl
  · have outside : ∀ o ∈ opensTabP17, ¬ inside o i := fun o ho h => opened ⟨o, ho, h⟩
    rw [toSigned_outside outside]
    exact ⟨by rw [signedCount, ← rawCount]; exact hi, rawOutside_same outside⟩

noncomputable def referenceIndices (x : PE6 × Nat) : Bool :=
  let (entry, i) := x
  match entry.k with
  | .fs st _ => decide (st < 3107 ∧ toSigned st = st)
  | .node pd _ _ _ cap =>
    decide (pd < 3107 ∧ toSigned pd = pd ∧ i ≠ 0 ∧
      toSigned (i - 1) = parentEntry opensTabP17 (toSigned i)) &&
    match cap with
    | none => true
    | some (ce, _, _) => decide (ce < 3107 ∧ toSigned ce = ce)
  | _ => true

theorem referencesChecked : planP17.zipIdx.all referenceIndices = true := by
  decide +kernel

theorem reference_at {i : Nat} (hi : i < planP17.length) :
    referenceIndices (planP17.getD i default, i) = true := by
  apply (List.all_eq_true.mp referencesChecked)
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem signedScheduleMap :
    ScheduleMap planP17 signedPlan toSigned (parentEntry opensTabP17) := by
  refine ⟨fun i hi => (signedSameEntry i hi).1, fun i hi => (signedSameEntry i hi).2, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i hi st g e
    have h := reference_at hi
    simpa only [referenceIndices, e, decide_eq_true_eq, rawCount] using h
  · intro i hi pd sh ht lvl cap e
    have h := reference_at hi
    simp only [referenceIndices, e, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [rawCount]
    refine ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, ?_⟩
    rintro ce co path rfl
    exact of_decide_eq_true h.2

end Multiproof.SmallCaps
