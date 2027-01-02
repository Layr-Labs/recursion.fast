-- Modified by the submitting authors to reuse checked SmallCaps static plan facts.
import SmallCapsWordMap

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Multiproof.SmallCaps

open RecursionFast
open Multiproof.Plan

def returnWithin (o : Lvm6.Q.Open6Q) (i : Nat) : Nat :=
  o.i0 + Geometry.toRows o.t (1+o.path) (i-o.i0)

def toRawItem (i : Nat) : Nat :=
  if inside o0 i then returnWithin o0 i
  else if inside o1 i then returnWithin o1 i
  else if inside o2 i then returnWithin o2 i
  else i

def ordersInverse : Bool := (List.range 3107).all fun i =>
  decide (toSigned i < 3107 ∧ toRawItem i < 3107 ∧
    toSigned (toRawItem i) = i ∧ toRawItem (toSigned i) = i)

private theorem toRawItem_inside {i : Nat} {o : Lvm6.Q.Open6Q} (ho : o ∈ Lvm6.opensTabP17) (hi : inside o i) :
    toRawItem i = returnWithin o i := by
  simp only [opensConcrete, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [toRawItem, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (993 ≤ i ∧ i < 2163)
      change 2193 ≤ i ∧ i < 2757 at hi
      omega
    simp [toRawItem, h0, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (993 ≤ i ∧ i < 2163)
      change 2770 ≤ i ∧ i < 3100 at hi
      omega
    have h1 : ¬ inside o1 i := by
      change ¬ (2193 ≤ i ∧ i < 2757)
      change 2770 ≤ i ∧ i < 3100 at hi
      omega
    simp [toRawItem, h0, h1, hi]

private theorem toRawItem_outside {i : Nat} (hi : ∀ o ∈ Lvm6.opensTabP17, ¬ inside o i) :
    toRawItem i = i := by
  simp only [opensConcrete] at hi
  simp [toRawItem, hi o0 (by simp), hi o1 (by simp), hi o2 (by simp)]

theorem ordersChecked : ordersInverse = true := by
  unfold ordersInverse
  apply List.all_eq_true.mpr
  intro i h
  have hi := List.mem_range.mp h
  apply decide_eq_true
  by_cases opened : ∃ o ∈ Lvm6.opensTabP17, inside o i
  · obtain ⟨o, ho, insideI⟩ := opened
    have lim := of_decide_eq_true (List.all_eq_true.mp opening_bounds _ ho)
    rw [signedCount] at lim
    have bound : o.i0 + width o ≤ 3107 := lim.2
    have hi0 := insideI.1
    have h : i - o.i0 < (1 + o.path) * o.t := by
      unfold inside width at insideI
      omega
    have h' : i - o.i0 < o.t * (1 + o.path) := by rw [Nat.mul_comm]; exact h
    have hp : 0 < o.t := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
    have hs : inside o (sendWithin o i) :=
      lay_index_inside ((Nat.div_lt_iff_lt_mul (by omega)).mpr h')
        (by have := Nat.mod_lt (i - o.i0) (show 0 < 1 + o.path by omega); omega)
    have hr : inside o (returnWithin o i) :=
      row_index_inside (Nat.mod_lt _ hp) (by
        have := (Nat.div_lt_iff_lt_mul hp).mpr h
        omega)
    rw [toSigned_inside ho insideI, toRawItem_inside ho insideI, toSigned_inside ho hr,
      toRawItem_inside ho hs]
    refine ⟨hs.2.trans_le bound, hr.2.trans_le bound, ?_, ?_⟩
    · rw [sendWithin, returnWithin, Nat.add_sub_cancel_left, Geometry.toLayers_toRows h,
        Nat.add_sub_of_le hi0]
    · rw [returnWithin, sendWithin, Nat.add_sub_cancel_left, Geometry.toRows_toLayers h',
        Nat.add_sub_of_le hi0]
  · have opened : ∀ o ∈ Lvm6.opensTabP17, ¬inside o i := fun o ho h => opened ⟨o, ho, h⟩
    rw [toSigned_outside opened, toRawItem_outside opened, toSigned_outside opened]
    exact ⟨hi, hi, rfl, rfl⟩

theorem orders_at {i : Nat} (h : i < 3107) :
    toSigned i < 3107 ∧ toRawItem i < 3107 ∧
    toSigned (toRawItem i) = i ∧ toRawItem (toSigned i) = i :=
  of_decide_eq_true (List.all_eq_true.mp ordersChecked _ (List.mem_range.mpr h))

def physicalOrder (tr : Trace) : Trace := toCanonical 3107 toRawItem tr

def canonicalOrder (tr : Trace) : Trace := toCanonical 3107 toSigned tr

theorem physicalOrder_at (tr : Trace) {i : Nat} (hi : i < 3107) :
    (physicalOrder tr).getD i default = tr.getD (toRawItem i) default :=
  toCanonical_at _ _ _ hi

theorem canonicalOrder_at (tr : Trace) {i : Nat} (hi : i < 3107) :
    (canonicalOrder tr).getD i default = tr.getD (toSigned i) default :=
  toCanonical_at _ _ _ hi

theorem physical_canonical (tr : Trace) (len : tr.length = 3107) :
    physicalOrder (canonicalOrder tr) = tr := by
  apply List.ext_getElem
  · simp [physicalOrder, len]
  · intro i hi ht
    have hi' : i < 3107 := by rwa [len] at ht
    have idx := (orders_at hi').2.1
    rw [← List.getD_eq_getElem _ default hi, ← List.getD_eq_getElem _ default ht,
      physicalOrder_at _ hi', canonicalOrder_at _ idx, (orders_at hi').2.2.1]

theorem canonical_physical (tr : Trace) (len : tr.length = 3107) :
    canonicalOrder (physicalOrder tr) = tr := by
  apply List.ext_getElem
  · simp [canonicalOrder, len]
  · intro i hi ht
    have hi' : i < 3107 := by rwa [len] at ht
    have idx := (orders_at hi').1
    rw [← List.getD_eq_getElem _ default hi, ← List.getD_eq_getElem _ default ht,
      canonicalOrder_at _ hi', physicalOrder_at _ idx, (orders_at hi').2.2.2]

theorem canonicalOrder_semantic (ws : List Word) :
    canonicalOrder (physicalTrace ws) = semanticTrace ws := by
  unfold canonicalOrder semanticTrace
  rw [rawCount]
  rfl

end Multiproof.SmallCaps
