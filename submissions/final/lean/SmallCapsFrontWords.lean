import SmallCapsFrontMachine

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast

def inflateWord (packed : Proof) (field : Nat × Nat) : ByteArray :=
  packed.extract field.1 (field.1+field.2) ++ ⟨Array.replicate (8-field.2) 0⟩

def wordRun (off width : Nat) (count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i => (off+i*width, width)

theorem wordRun_cons (off width count : Nat) :
    wordRun off width (count+1) = (off,width)::wordRun (off+width) width count := by
  simp only [wordRun, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply, Nat.succ_mul, Nat.add_assoc]
  rw [Nat.add_comm (x*width) width]

theorem concat_append (a b : List ByteArray) : concat (a++b) = concat a ++ concat b := by
  induction a with
  | nil => simp [concat]
  | cons x xs ih =>
    change x ++ concat (xs++b) = (x ++ concat xs) ++ concat b
    rw [ih, ByteArray.append_assoc]

theorem expandRun_eq (packed : Proof) (width off count : Nat) (pref : ByteArray) :
    expandRun packed width count off pref =
      pref ++ concat ((wordRun off width count).map (inflateWord packed)) := by
  induction count generalizing off pref with
  | zero => simp [expandRun, wordRun, concat]
  | succ count ih =>
    rw [expandRun, ih, wordRun_cons, List.map_cons]
    simp [concat, inflateWord, ByteArray.append_assoc]

theorem width8_eq (packed : Proof) (off count : Nat) :
    concat ((wordRun off 8 count).map (inflateWord packed)) =
      packed.extract off (off+count*8) := by
  induction count generalizing off with
  | zero => simp [wordRun, concat]
  | succ count ih =>
    rw [wordRun_cons, List.map_cons]
    change inflateWord packed (off,8) ++ concat ((wordRun (off+8) 8 count).map (inflateWord packed)) = _
    rw [ih]
    simp only [inflateWord, Nat.sub_self, Array.replicate_zero]
    rw [show (⟨#[]⟩ : ByteArray) = ByteArray.empty from rfl, ByteArray.append_empty,
      ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1
    omega

theorem expandFields_eq (packed : Proof) (fields : List (Nat × Nat)) (off : Nat) (pref : ByteArray) :
    (expandFields packed fields off pref).1 =
      pref ++ concat ((packedSlots fields off).map (inflateWord packed)) := by
  induction fields generalizing off pref with
  | nil => simp [expandFields, packedSlots, concat]
  | cons field fields ih =>
    obtain ⟨count,width⟩ := field
    rw [expandFields, ih, packedSlots, List.map_append, concat_append]
    split
    · rename_i fixed
      subst width
      rw [show (List.range count).map (fun i => (off+i*8,8)) = wordRun off 8 count from rfl,
        width8_eq, ByteArray.append_assoc]
    · rw [expandRun_eq, ByteArray.append_assoc]
      rfl

theorem expandedFront_words {packed front : Proof} (h : expandFront packed = some front) :
    front = concat (frontSlots.map (inflateWord packed)) := by
  unfold expandFront at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · have same := Option.some.inj h
      rw [← same]
      change (expandFields packed frontWidths.toList 0 ByteArray.empty).1 = concat (frontSlots.map (inflateWord packed))
      rw [expandFields_eq, ByteArray.empty_append]
      rfl
    · contradiction

end Multiproof.SmallCaps
