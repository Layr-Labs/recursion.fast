import DynamicMatrix76Labels
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Inner4Ary
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def Offset.choices : Offset → List Nat
  | .first _ j _ =>
    if j.val < 8 then (List.range 4).map (4*·) else (List.range 64).map capChunkOffset4
  | .second _ j _ =>
    if j.val < 7 then (List.range 4).map (4*·) else (List.range 64).map capChunkOffset4
private theorem position_bound (o : Open4Q) (d : Array Nat) (i : Nat) (hi : i < o.t) :
    (positions o d)[i]! < 2 ^ o.h := by
  have fit : i < (positions o d).size := by simp [positions,hi]
  rw [getElem!_pos (positions o d) i fit]
  simp only [positions,Array.getElem_map]
  exact Nat.mod_lt _ (by positivity)
theorem Offset.choice (a b : Array Nat) (j : Offset) : j.read a b ∈ j.choices := by
  cases j with
  | first i j _ =>
    simp only [read,choices]
    split
    · exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
    · apply List.mem_map.mpr
      refine ⟨_,List.mem_range.mpr ?_,rfl⟩
      have h : (positions Auth.first a)[i.val]! < 4194304 := position_bound Auth.first a _ i.isLt
      rw [Nat.shiftRight_eq_div_pow]
      omega
  | second i j _ =>
    simp only [read,choices]
    split
    · exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
    · apply List.mem_map.mpr
      refine ⟨_,List.mem_range.mpr ?_,rfl⟩
      have h : (positions Auth.second b)[i.val]! < 1048576 := position_bound Auth.second b _ i.isLt
      rw [Nat.shiftRight_eq_div_pow]
      omega
end Trial.Entry.DynamicMatrix
