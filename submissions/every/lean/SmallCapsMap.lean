import SmallCapsSites
import MultiproofCanonical
import MultiproofReplace

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

def inside (o : Open6Q) (i : Nat) : Prop := o.i0 ≤ i ∧ i < o.i0 + width o

instance insideDecidable (o : Open6Q) (i : Nat) : Decidable (inside o i) := by
  unfold inside
  infer_instance

def o0 : Open6Q := ⟨862, 75, 216, 15, 20, 848, 6, 2, 32⟩
def o1 : Open6Q := ⟨2093, 46, 256, 14, 18, 2085, 7, 830, 32⟩
def o2 : Open6Q := ⟨2797, 29, 256, 14, 17, 2792, 7, 2071, 32⟩

theorem opensConcrete : Lvm6.Plan2.opensTab2 = [o0, o1, o2] := rfl

def sendWithin (o : Open6Q) (i : Nat) : Nat :=
  o.i0 + Geometry.toLayers o.t (1 + o.path) (i - o.i0)

def toSigned (i : Nat) : Nat :=
  if inside o0 i then sendWithin o0 i
  else if inside o1 i then sendWithin o1 i
  else if inside o2 i then sendWithin o2 i
  else i

theorem toSigned_inside {i : Nat} {o : Open6Q} (ho : o ∈ Lvm6.Plan2.opensTab2) (hi : inside o i) :
    toSigned i = sendWithin o i := by
  simp only [opensConcrete, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [toSigned, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (862 ≤ i ∧ i < 2062)
      change 2093 ≤ i ∧ i < 2783 at hi
      omega
    simp [toSigned, h0, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (862 ≤ i ∧ i < 2062)
      change 2797 ≤ i ∧ i < 3232 at hi
      omega
    have h1 : ¬ inside o1 i := by
      change ¬ (2093 ≤ i ∧ i < 2783)
      change 2797 ≤ i ∧ i < 3232 at hi
      omega
    simp [toSigned, h0, h1, hi]

theorem toSigned_outside {i : Nat} (hi : ∀ o ∈ Lvm6.Plan2.opensTab2, ¬ inside o i) :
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

theorem toSigned_at {o : Open6Q} (ho : o ∈ Lvm6.Plan2.opensTab2) {row slot : Nat}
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

theorem signedReplaced :
    signedPlan = replaceGroup (replaceGroup (replaceGroup Lvm6.Plan2.planP2 o0) o1) o2 := by
  exact Lvm6.Memo.eq_of_beq (by decide +kernel)

theorem rawCount : Lvm6.Plan2.planP2.length = 3241 := by decide +kernel

theorem rawOutside_same {i : Nat} (hi : ∀ o ∈ Lvm6.Plan2.opensTab2, ¬ inside o i) :
    signedPlan.getD i default = Lvm6.Plan2.planP2.getD i default := by
  have h0 : o0.i0 + width o0 ≤ Lvm6.Plan2.planP2.length := by rw [rawCount]; decide +kernel
  have h1 : o1.i0 + width o1 ≤ (replaceGroup Lvm6.Plan2.planP2 o0).length := by
    rw [replace_length _ _ h0, rawCount]
    decide +kernel
  have h2 : o2.i0 + width o2 ≤ (replaceGroup (replaceGroup Lvm6.Plan2.planP2 o0) o1).length := by
    rw [replace_length _ _ h1, replace_length _ _ h0, rawCount]
    decide +kernel
  have one (P : List PE6) (o : Open6Q) (ho : o ∈ Lvm6.Plan2.opensTab2)
      (fit : o.i0 + width o ≤ P.length) : (replaceGroup P o).getD i default = P.getD i default := by
    have outside := hi o ho
    unfold inside at outside
    by_cases before : i < o.i0
    · exact replace_earlier P o before (by omega)
    · exact replace_later P o (by omega) (by omega)
  rw [signedReplaced, one _ o2 (by simp [opensConcrete]) h2,
    one _ o1 (by simp [opensConcrete]) h1, one _ o0 (by simp [opensConcrete]) h0]

theorem rawOpenOK : opensOK Lvm6.Plan2.planP2 Lvm6.Plan2.opensTab2 = true := by
  rw [← Lvm6.Plan2.plan2S_eq, ← opensP17_eq]
  exact opensOKP17

theorem signedSameEntry (i : Nat) (hi : i < Lvm6.Plan2.planP2.length) :
    toSigned i < signedPlan.length ∧ signedPlan.getD (toSigned i) default = Lvm6.Plan2.planP2.getD i default := by
  by_cases opened : ∃ o ∈ Lvm6.Plan2.opensTab2, inside o i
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
  · have outside : ∀ o ∈ Lvm6.Plan2.opensTab2, ¬ inside o i := fun o ho h => opened ⟨o, ho, h⟩
    rw [toSigned_outside outside]
    exact ⟨by rw [signedCount, ← rawCount]; exact hi, rawOutside_same outside⟩

noncomputable def referenceIndices (x : PE6 × Nat) : Bool :=
  let (entry, i) := x
  match entry.k with
  | .fs st _ => decide (st < 3241 ∧ toSigned st = st)
  | .node pd _ _ _ cap =>
    decide (pd < 3241 ∧ toSigned pd = pd ∧ i ≠ 0 ∧
      toSigned (i - 1) = parentEntry Lvm6.Plan2.opensTab2 (toSigned i)) &&
    match cap with
    | none => true
    | some (ce, _, _) => decide (ce < 3241 ∧ toSigned ce = ce)
  | _ => true

theorem referencesChecked : Lvm6.Plan2.planP2.zipIdx.all referenceIndices = true := by
  decide +kernel

theorem reference_at {i : Nat} (hi : i < Lvm6.Plan2.planP2.length) :
    referenceIndices (Lvm6.Plan2.planP2.getD i default, i) = true := by
  apply (List.all_eq_true.mp referencesChecked)
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem signedScheduleMap :
    ScheduleMap Lvm6.Plan2.planP2 signedPlan toSigned (parentEntry Lvm6.Plan2.opensTab2) := by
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
