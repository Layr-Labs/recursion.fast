import DynamicMatrix76Routes
import Sponge76Patched
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Child76.Refine Child76.Refine.PublicSlot
namespace Column
def keyAt (ly : Lay) (y : Nat) : Option Key :=
  allKeys.find? fun x => ly.wordK (dest x) == y
def label (q : Bool) (i j : Nat) : Coeff :=
  if q then .final ⟨i%20,by omega⟩ ⟨j%518,by omega⟩
  else .high ⟨i%31,by omega⟩ ⟨j%7,by omega⟩
def updates (ly : Lay) (f : Nat → Nat) (k : Key) : List (Nat × Coeff) :=
  (List.range (PublicSlot.count k.1)).map fun j =>
    (f (ly.wordK (start k.1+k.2.2+2*j)),label k.1 k.2.1 j)
theorem label_ok (a b : Array Nat) (q : Bool) (i j : Nat) (hi : i < PublicSlot.queries q)
    (hj : j < PublicSlot.count q) :
    (label q i j).read a b = (PublicSlot.coeff a b q i).getD j 0 := by
  cases q
  · simp only [PublicSlot.queries,PublicSlot.count,Bool.false_eq_true,ite_false] at hi hj
    simp only [label,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
    rfl
  · simp only [PublicSlot.queries,PublicSlot.count,ite_true] at hi hj
    simp only [label,ite_true,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
    rfl
theorem absent (ly : Lay) (y : Nat) (noneAt : keyAt ly y = none) (a b : Array Nat)
    (f : Nat → Nat) : columns ly a b f y = [(f y,1)] := by
  have ha : (positions Auth.first a).size = 31 := by simp [positions,Auth.first]
  have hb : (positions Auth.second b).size = 20 := by simp [positions,Auth.second]
  have absent : (slots ly (positions Auth.first a) (positions Auth.second b))[y]? = none := by
    simp only [keyAt,List.find?_eq_none,beq_iff_eq] at noneAt
    rw [slots_eq,ha,hb]
    suffices ∀ (xs : List Key) (m : Slots), m[y]? = none →
        (∀ x ∈ xs, ly.wordK (dest x) ≠ y) →
        (xs.foldl (put ly (positions Auth.first a) (positions Auth.second b)) m)[y]? = none by
      exact this allKeys {} (by simp) noneAt
    intro xs
    induction xs with
    | nil => exact fun m hm _ => hm
    | cons x xs ih =>
      intro m hm h
      rw [List.foldl_cons]
      apply ih
      · rw [put,Std.HashMap.getElem?_insert,ite_eq_right (mt beq_iff_eq.mp (h x List.mem_cons_self))]
        exact hm
      exact fun z hz => h z (List.mem_cons_of_mem _ hz)
  simp [columns,absent]
theorem present {ly : Lay} (ok : SlotsOk ly) (y : Nat) (k : Key)
    (found : keyAt ly y = some k) (a b : Array Nat) (f : Nat → Nat) :
    columns ly a b f y = (updates ly f k).map (fun p => (p.1,p.2.read a b)) := by
  have hk := List.mem_of_find?_eq_some found
  have hy : ly.wordK (dest k) = y := by
    have h := List.find?_some found
    exact beq_iff_eq.mp h
  rcases k with ⟨q,i,l⟩
  have hi : i < PublicSlot.queries q := by
    simp only [allKeys,List.mem_append,keys,List.mem_flatMap,List.mem_range,List.mem_map,
      Prod.mk.injEq] at hk
    rcases hk with ⟨_,h,_,_,rfl,rfl,rfl⟩ | ⟨_,h,_,_,rfl,rfl,rfl⟩ <;> exact h
  have ht := target_slot ok (pa := positions Auth.first a) (pb := positions Auth.second b)
    (by simp [positions,Auth.first]) (by simp [positions,Auth.second]) _ hk
  rw [hy] at ht
  change (slots ly (positions Auth.first a) (positions Auth.second b))[y]? =
    some (start q+l,(PublicSlot.coeff a b q i).toArray) at ht
  simp only [columns,ht,List.size_toArray,coeff_len,updates,List.map_map]
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  have le : j < (PublicSlot.coeff a b q i).length := by rw [coeff_len]; exact h
  simp only [Function.comp_apply,label_ok a b q i j hi h,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem le,Option.getD_some,
    getElem!_pos (PublicSlot.coeff a b q i).toArray j (by simpa using le),List.getElem_toArray]
end Column
end Trial.Entry.DynamicMatrix.Child
