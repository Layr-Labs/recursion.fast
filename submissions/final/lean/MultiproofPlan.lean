import Lvm6QLink
import MultiproofGeometry

namespace Multiproof.Plan

open Lvm6.Q

/-- Replace the ordering inside each opening group while keeping all other
entries and their indices. The caller supplies the disjoint opening groups in
trace order. -/
def layerOrder (ordered : List Open6Q) (size : Nat) : List Nat :=
  (List.range size).map fun i =>
    match ordered.find? (fun o => o.i0 ≤ i && i < o.i0 + o.t * (1 + o.path)) with
    | none => i
    | some o => o.i0 + Geometry.toRows o.t (1 + o.path) (i - o.i0)

/-- The entry kinds keep their draw and cap references. Those references are
outside their opening groups. -/
def layerPlan (plan : List PE6) (ordered : List Open6Q) : List PE6 :=
  let entries := plan.toArray
  (layerOrder ordered entries.size).map fun old => entries.getD old default

@[simp] theorem layerOrder_length (openings : List Open6Q) (n : Nat) :
    (layerOrder openings n).length = n := by
  simp [layerOrder]

@[simp] theorem layerPlan_length (plan : List PE6) (openings : List Open6Q) :
    (layerPlan plan openings).length = plan.length := by
  simp [layerPlan]

/-- Plan entries for an opening after transposition. -/
def openingLayerEntries (o : Open6Q) : List PE6 :=
  List.ofFn fun i : Fin ((1 + o.path) * o.t) =>
    let slot := i.val / o.t
    let row := i.val % o.t
    if slot = 0 then ⟨.leaf, o.row⟩
    else ⟨.node (o.pd0 + row / o.per) (row % o.per * o.h) o.h (slot - 1)
      (if slot = o.path then some (o.ce, o.co, o.path) else none), 64⟩

@[simp] theorem openingLayerEntries_length (o : Open6Q) :
    (openingLayerEntries o).length = (1 + o.path) * o.t := by
  simp [openingLayerEntries]

theorem openingLayerEntries_getD (o : Open6Q) {row slot : Nat}
    (hr : row < o.t) (hs : slot < 1 + o.path) :
    (openingLayerEntries o).getD (Geometry.layerIndex o.t row slot) default =
      if slot = 0 then ⟨.leaf, o.row⟩
      else ⟨.node (o.pd0 + row / o.per) (row % o.per * o.h) o.h (slot - 1)
        (if slot = o.path then some (o.ce, o.co, o.path) else none), 64⟩ := by
  have hpos : 0 < o.t := by omega
  have hindex : Geometry.layerIndex o.t row slot < (1 + o.path) * o.t := by
    unfold Geometry.layerIndex
    have hmul := Nat.mul_le_mul_right o.t (show slot + 1 ≤ 1 + o.path by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [List.getD_eq_getElem _ _ (by simpa using hindex)]
  have hv : (o.t = 0 ∨ o.t * slot + row < o.t) ↔ slot = 0 := by
    by_cases hz : slot = 0
    · simp [hz, hr]
    · have hm := Nat.mul_le_mul_left o.t (show 1 ≤ slot by omega)
      simp at hm
      simp [hz, show o.t ≠ 0 by omega, show ¬ o.t * slot + row < o.t by omega]
  simp [openingLayerEntries, Geometry.layerIndex, Nat.mul_comm slot o.t, Nat.mul_add_div hpos,
    Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, hv]

/-- Earlier query that supplies the digest used by a node query in the
layer-major trace. -/
def parentEntry (ordered : List Open6Q) (i : Nat) : Nat :=
  match ordered.find? (fun o => o.i0 + o.t ≤ i && i < o.i0 + o.t * (1 + o.path)) with
  | none => i - 1
  | some o => i - o.t

theorem previous_slot (base count row slot : Nat) :
    base + Geometry.layerIndex count row (slot + 1) - count =
      base + Geometry.layerIndex count row slot := by
  unfold Geometry.layerIndex
  rw [Nat.add_mul]; omega

def entryStart (base : Nat) (opening : Open6Q) (row slot : Nat) : Nat :=
  base + Geometry.layerWord opening.t (opening.row / 8) row slot

def entryAnswer (base : Nat) (opening : Open6Q) (row slot : Nat) : Nat :=
  entryStart base opening row slot + 1 + (if slot = 0 then opening.row / 8 else 8)

theorem prevAnswer_first (base : Nat) (opening : Open6Q) (row : Nat) :
    entryAnswer base opening row 0 = base + row * (5 + opening.row / 8) + 1 + opening.row / 8 := by
  simp [entryAnswer, entryStart, Geometry.layerWord]

theorem prevAnswer_later (base : Nat) (opening : Open6Q) (row layer : Nat) :
    entryAnswer base opening row (layer + 1) =
      base + (opening.t * (5 + opening.row / 8) + layer * opening.t * 13 + row * 13) + 9 := by
  rw [entryAnswer, entryStart, Geometry.layerWord_node]
  simp

end Multiproof.Plan
