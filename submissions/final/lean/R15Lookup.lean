-- Checked lookup without reducing a 65,536-entry kernel Array.
import R15View
import Lvm6NodeBView
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 3800000

namespace Lvm6.H19.Terminal
open LeanVM.Parameters

def width (r : Run) : Nat := 2 ^ (r.1 - 4)
def move (r : Run) (d : Nat) : Run := (r.1, r.2.1 + d, r.2.2 + d)
def expand (r : Run) := (List.range (width r)).map (move r)
def appendRun (a : Array Run) (r : Run) :=
  (List.range (width r)).foldl (fun b d => b.push (move r d)) a

theorem push_all (r : Run) (xs : List Nat) (a : Array Run) :
    (xs.foldl (fun b d => b.push (move r d)) a).toList = a.toList ++ xs.map (move r) := by
  induction xs generalizing a with
  | nil => simp
  | cons d ds ih => simp [ih, List.append_assoc]

theorem pages_list (rs : List Run) (a : Array Run) :
    (rs.foldl appendRun a).toList = a.toList ++ rs.flatMap expand := by
  induction rs generalizing a with
  | nil => simp
  | cons r rs ih => simp only [List.foldl_cons, ih, appendRun, push_all, List.flatMap_cons, expand, List.append_assoc]

def seek : List Run → Nat → Option Run
  | [], _ => none
  | r::rs, p => if p < width r then some (move r p) else seek rs (p - width r)

theorem seek_spec (rs : List Run) (p : Nat) :
    (rs.flatMap expand)[p]? = seek rs p := by
  induction rs generalizing p with
  | nil => simp [seek]
  | cons r rs ih =>
    have hlen : (expand r).length = width r := by simp [expand]
    rw [List.flatMap_cons, seek]
    split
    next h =>
      rw [List.getElem?_append_left (by rwa [hlen]), expand, List.getElem?_map, List.getElem?_range h]
      rfl
    next h => rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, ih]

theorem page_spec (t p : Nat) :
    page t p = if t = 0 then ((seek runs p).getD (16,0,0)).2.1 else ((seek runs p).getD (16,0,0)).2.2 := by
  have hp : pages.toList = runs.flatMap expand := by
    change (runs.foldl appendRun #[]).toList = _
    rw [pages_list, Array.toList_empty, List.nil_append]
  unfold page
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hp, seek_spec]

theorem tail_lookup : seek runs 61440 = some (10,307072,307136) := by decide +kernel
theorem lane_lookup : seek runs 7168 = some (12,340992,341248) := by decide +kernel

theorem old_zero (t : Nat) (q : Stack) : NodeB.viewB t q (9 * 2^20 + 983040) = 0 := by
  unfold NodeB.viewB
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]

theorem at_word (t w : Nat) (hw : w < 1048576) :
    addr page t (8 * 262144 + w) = result page t w := by
  rw [addr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem retained (t : Nat) (q : Stack) :
    view page t q (8 * 262144 + 983040) = q (if t = 0 then 4913152 else 4914176) ∧
    view page t q (8 * 262144 + 114688) = q (if t = 0 then 5455872 else 5459968) := by
  constructor
  · rw [view, at_word t _ (by decide), result, page_spec, show 983040 / 16 = (61440 : Nat) by decide, tail_lookup]
    by_cases h : t = 0 <;> simp only [h, ite_true, ite_false] <;> rfl
  · rw [view, at_word t _ (by decide), result, page_spec, show 114688 / 16 = (7168 : Nat) by decide, lane_lookup]
    by_cases h : t = 0 <;> simp only [h, ite_true, ite_false] <;> rfl

#print axioms page_spec
#print axioms old_zero
#print axioms retained
end Lvm6.H19.Terminal
