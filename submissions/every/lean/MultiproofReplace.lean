import MultiproofPlan

set_option autoImplicit false

namespace Multiproof.Plan

open Lvm6.Q

def width (o : Open6Q) : Nat := (1 + o.path) * o.t

def replaceGroup (P : List PE6) (o : Open6Q) : List PE6 :=
  P.take o.i0 ++ openingLayerEntries o ++ P.drop (o.i0 + width o)

theorem replace_length (P : List PE6) (o : Open6Q) (fit : o.i0 + width o ≤ P.length) :
    (replaceGroup P o).length = P.length := by
  simp [replaceGroup, Nat.min_eq_left (show o.i0 ≤ P.length by omega), width]
  unfold width at fit
  omega

theorem replace_earlier (P : List PE6) (o : Open6Q) {i : Nat} (h : i < o.i0)
    (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = P.getD i default := by
  unfold replaceGroup
  rw [List.getD_append _ _ _ _ (by simp [Nat.min_eq_left fit]; omega)]
  rw [List.getD_append _ _ _ _ (by simp [Nat.min_eq_left fit, h])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

theorem replace_later (P : List PE6) (o : Open6Q) {i : Nat} (h : o.i0 + width o ≤ i)
    (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = P.getD i default := by
  have leftLen : (P.take o.i0 ++ openingLayerEntries o).length = o.i0 + width o := by
    simp [Nat.min_eq_left fit, width]
  unfold replaceGroup
  rw [List.getD_append_right _ _ _ _ (by rwa [leftLen]), leftLen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    Nat.add_sub_of_le h]

theorem replace_inside (P : List PE6) (o : Open6Q) {i : Nat} (h₁ : o.i0 ≤ i)
    (h₂ : i < o.i0 + width o) (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = (openingLayerEntries o).getD (i - o.i0) default := by
  have leftLen : (P.take o.i0 ++ openingLayerEntries o).length = o.i0 + width o := by
    simp [Nat.min_eq_left fit, width]
  unfold replaceGroup
  rw [List.getD_append _ _ _ _ (by rwa [leftLen]),
    List.getD_append_right _ _ _ _ (by simpa [Nat.min_eq_left fit] using h₁),
    List.length_take, Nat.min_eq_left fit]

end Multiproof.Plan
