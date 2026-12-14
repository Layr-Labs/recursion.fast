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

def ordersInverse : Bool := (List.range 3745).all fun i =>
  decide (toSigned i < 3745 ∧ toRawItem i < 3745 ∧
    toSigned (toRawItem i) = i ∧ toRawItem (toSigned i) = i)

theorem ordersChecked : ordersInverse = true := by decide +kernel

theorem orders_at {i : Nat} (h : i < 3745) :
    toSigned i < 3745 ∧ toRawItem i < 3745 ∧
    toSigned (toRawItem i) = i ∧ toRawItem (toSigned i) = i :=
  of_decide_eq_true (List.all_eq_true.mp ordersChecked _ (List.mem_range.mpr h))

def physicalOrder (tr : Trace) : Trace := toCanonical 3745 toRawItem tr

def canonicalOrder (tr : Trace) : Trace := toCanonical 3745 toSigned tr

theorem physicalOrder_at (tr : Trace) {i : Nat} (hi : i < 3745) :
    (physicalOrder tr).getD i default = tr.getD (toRawItem i) default :=
  toCanonical_at _ _ _ hi

theorem canonicalOrder_at (tr : Trace) {i : Nat} (hi : i < 3745) :
    (canonicalOrder tr).getD i default = tr.getD (toSigned i) default :=
  toCanonical_at _ _ _ hi

theorem physical_canonical (tr : Trace) (len : tr.length = 3745) :
    physicalOrder (canonicalOrder tr) = tr := by
  apply List.ext_getElem
  · simp [physicalOrder, len]
  · intro i hi ht
    have hi' : i < 3745 := by rwa [len] at ht
    have idx := (orders_at hi').2.1
    rw [← List.getD_eq_getElem _ default hi, ← List.getD_eq_getElem _ default ht,
      physicalOrder_at _ hi', canonicalOrder_at _ idx, (orders_at hi').2.2.1]

theorem canonical_physical (tr : Trace) (len : tr.length = 3745) :
    canonicalOrder (physicalOrder tr) = tr := by
  apply List.ext_getElem
  · simp [canonicalOrder, len]
  · intro i hi ht
    have hi' : i < 3745 := by rwa [len] at ht
    have idx := (orders_at hi').1
    rw [← List.getD_eq_getElem _ default hi, ← List.getD_eq_getElem _ default ht,
      canonicalOrder_at _ hi', physicalOrder_at _ idx, (orders_at hi').2.2.2]

theorem canonicalOrder_semantic (ws : List Word) :
    canonicalOrder (physicalTrace ws) = semanticTrace ws := by
  unfold canonicalOrder semanticTrace
  rw [rawCount]
  rfl

end Multiproof.SmallCaps
