import SmallCapsLayerStatic
import MultiproofCircuitLink
import Lvm6QltF

section
-- SmallCapsSiteChecks
namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

def openWidths (o : Open6Q) : Nat := (1 + o.path) * o.t

/-- A shape check over two linear lists. The physical offsets are computed by
one pass over the signed plan before inspecting each opening's slice. -/
def checkLanes (P : List PE6) (o : Open6Q) : Bool :=
  let offsets := (offsL P 1).map (· / 8)
  let base := offsets.getD o.i0 0
  let actual := (offsets.drop o.i0).take (openWidths o)
  let expected := (List.range (openWidths o)).map fun i => entryStart base o (i % o.t) (i / o.t)
  actual == expected

def checkKinds (P : List PE6) (o : Open6Q) : Bool :=
  ((P.drop o.i0).take (openWidths o)) == openingLayerEntries o

theorem lanesChecked : (opensTabP17.all (checkLanes signedPlan)) = true := by
  decide +kernel

theorem kindsChecked : (opensTabP17.all (checkKinds signedPlan)) = true := by
  decide +kernel

theorem coverageChecked :
    signedPlan.zipIdx.all (fun (e, i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true := by
  decide +kernel

end Multiproof.SmallCaps

end

set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

theorem checkKinds_at {P : List PE6} {o : Open6Q} (check : checkKinds P o = true)
    {row slot : Nat} (hr : row < o.t) (hs : slot ≤ o.path) :
    P.getD (o.i0 + Geometry.layerIndex o.t row slot) default = openingKind o row slot := by
  have h := (beq_iff_eq.mp check)
  change ((P.drop o.i0).take (openWidths o)) = openingLayerEntries o at h
  have indexBound : Geometry.layerIndex o.t row slot < openWidths o := by
    unfold Geometry.layerIndex openWidths
    have hh := Nat.mul_le_mul_right o.t (show slot + 1 ≤ 1 + o.path by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  rw [openingKind, ← openingLayerEntries_getD o hr (by omega), ← h]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    if_pos indexBound, List.getElem?_drop]

private theorem offsets_length (P : List PE6) (start : Nat) :
    (offsL P start).length = P.length + 1 := by
  induction P generalizing start with
  | nil => rfl
  | cons a rest ih => simp [offsL, ih]

theorem checkLanes_at {P : List PE6} {o : Open6Q} (check : checkLanes P o = true)
    {row slot : Nat} (hr : row < o.t) (hs : slot ≤ o.path)
    (head : o.i0 ≤ P.length) (here : o.i0 + Geometry.layerIndex o.t row slot ≤ P.length) :
    eLane6 P (o.i0 + Geometry.layerIndex o.t row slot) = entryStart (eLane6 P o.i0) o row slot := by
  let offsets := (offsL P 1).map (· / 8)
  have hmatch := beq_iff_eq.mp check
  change (offsets.drop o.i0).take (openWidths o) =
    (List.range (openWidths o)).map (fun i => entryStart (offsets.getD o.i0 0) o (i % o.t) (i / o.t)) at hmatch
  have read (i : Nat) (h : i ≤ P.length) : offsets.getD i 0 = eLane6 P i := by
    have h1 : i < (offsL P 1).length := by rw [offsets_length]; omega
    have h2 : i < offsets.length := by simpa [offsets] using h1
    have eq := offsL_getD P 1 i
    rw [Nat.min_eq_left h] at eq
    rw [List.getD_eq_getElem offsets 0 h2, show offsets[i] = ((offsL P 1)[i] / 8) from List.getElem_map _,
      ← List.getD_eq_getElem (offsL P 1) 0 h1, eq]
    rfl
  let index := Geometry.layerIndex o.t row slot
  have good : index < openWidths o := by
    unfold index Geometry.layerIndex openWidths
    have hh := Nat.mul_le_mul_right o.t (show slot + 1 ≤ 1 + o.path by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  have result := congrArg (fun arr : List Nat => arr.getD index 0) hmatch
  have a : (offsets.drop o.i0 |>.take (openWidths o)).getD index 0 = offsets.getD (o.i0 + index) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos good, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  have rhs : ((List.range (openWidths o)).map fun i => entryStart (offsets.getD o.i0 0) o (i % o.t) (i / o.t)).getD index 0 =
      entryStart (offsets.getD o.i0 0) o row slot := by
    rw [List.getD_eq_getElem _ _ (by simpa using good), List.getElem_map, List.getElem_range]
    have hpos : 0 < o.t := by omega
    simp [index, Geometry.layerIndex, Nat.mul_comm slot o.t, Nat.mul_add_div hpos,
      Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
  rw [a, rhs, read o.i0 head, read (o.i0 + index) here] at result
  exact result

theorem opening_bounds : opensTabP17.all (fun o =>
    decide (1 ≤ o.i0 ∧ o.i0 + openWidths o ≤ signedPlan.length)) = true := by
  decide +kernel

theorem parent_at_opening {o : Open6Q} (ho : o ∈ opensTabP17) {i : Nat}
    (lo : o.i0 + o.t ≤ i) (hi : i < o.i0 + openWidths o) :
    parentEntry opensTabP17 i = i - o.t := by
  simp only [opensTabP17, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with h | h | h
  · subst o
    change 1066 ≤ i at lo
    change i < 2176 at hi
    simp [parentEntry, opensTabP17, lo, hi]
  · subst o
    change 2252 ≤ i at lo
    change i < 2882 at hi
    simp [parentEntry, opensTabP17, lo, hi, show ¬ i < 2176 by omega]
  · subst o
    change 2925 ≤ i at lo
    change i < 3331 at hi
    simp [parentEntry, opensTabP17, lo, hi, show ¬ i < 2176 by omega, show ¬ i < 2882 by omega]

theorem signedSites : OpeningSites signedPlan opensTabP17 (parentEntry opensTabP17) := by
  intro i hi he
  have memz : (signedPlan.getD i default, i) ∈ signedPlan.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have covered := (List.all_eq_true.mp coverageChecked) _ memz
  simp only [he, Bool.not_true, Bool.false_or] at covered
  obtain ⟨o, ho, hm⟩ := List.any_eq_true.mp covered
  have shape := List.all_eq_true.mp opening_bounds _ ho
  simp only [decide_eq_true_eq] at shape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨k, hk, x⟩ := List.mem_iff_getElem.mp ho
  have hoPos : opensTabP17.getD k default = o := by
    rwa [List.getD_eq_getElem _ _ hk]
  let row := (i - o.i0) % o.t
  let slot := (i - o.i0) / o.t
  have ht : 0 < o.t := by
    by_contra! eq
    simp [openWidths, Nat.eq_zero_of_le_zero eq] at hm
    omega
  have hr : row < o.t := Nat.mod_lt _ ht
  have hs : slot ≤ o.path := by
    have lim : i - o.i0 < (1 + o.path) * o.t := by
      have upper := hm.2
      unfold openWidths at upper
      omega
    have := (Nat.div_lt_iff_lt_mul ht).2 lim
    dsimp [slot]
    omega
  have eqi : i = o.i0 + Geometry.layerIndex o.t row slot := by
    unfold Geometry.layerIndex row slot
    rw [Nat.div_add_mod', Nat.add_sub_of_le hm.1]
  have hkinds := (List.all_eq_true.mp kindsChecked) _ ho
  have hlanes := (List.all_eq_true.mp lanesChecked) _ ho
  refine ⟨k, o, row, slot, hk, hoPos, hr, hs, by omega, ?_, ?_, ?_⟩
  · rw [eqi]
    exact checkKinds_at hkinds hr hs
  · rw [eqi]
    exact checkLanes_at hlanes hr hs (by omega) (by omega)
  · intro hnonzero
    have positive : o.i0 + o.t ≤ i := by
      rw [eqi, Geometry.layerIndex]
      have := Nat.mul_le_mul_right o.t (Nat.one_le_iff_ne_zero.mpr hnonzero)
      simp only [Nat.one_mul] at this
      omega
    have previous := parent_at_opening ho positive hm.2
    have parent_lt : parentEntry opensTabP17 i < i := by rw [previous]; omega
    refine ⟨parent_lt, ?_⟩
    have eqslot : slot - 1 + 1 = slot := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hnonzero)
    have priorEq : parentEntry opensTabP17 i = o.i0 + Geometry.layerIndex o.t row (slot - 1) := by
      rw [previous]
      calc
        i - o.t = o.i0 + Geometry.layerIndex o.t row slot - o.t := congrArg (· - o.t) eqi
        _ = _ := by simpa only [eqslot] using previous_slot o.i0 o.t row (slot - 1)
    rw [ansLane6, if_neg (by rw [priorEq]; omega), priorEq,
      checkLanes_at hlanes hr (by omega) (by omega) (by rw [← priorEq]; omega),
      checkKinds_at hkinds hr (by omega), entryAnswer, openingKind]
    split <;> norm_num

end Multiproof.SmallCaps
