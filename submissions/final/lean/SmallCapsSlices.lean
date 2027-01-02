import MultiproofCodecSound

namespace Multiproof.SmallCaps.Slices

theorem exact_substrings {raw a b : ByteArray} {off : Nat}
    (havail : off + a.size + b.size ≤ raw.size)
    (he : raw.extract off (off + (a ++ b).size) = a ++ b) :
    raw.extract off (off + a.size) = a ∧
      raw.extract (off + a.size) (off + a.size + b.size) = b := by
  rw [ByteArray.size_append, ← Nat.add_assoc] at he
  have split := ByteArray.extract_eq_extract_append_extract (a := raw) (i := off)
    (k := off + a.size + b.size) (off + a.size) (by omega) (by omega)
  have parts := split.symm.trans he
  have leftSize : (raw.extract off (off + a.size)).size = a.size := by
    rw [ByteArray.size_extract, Nat.min_eq_left (by omega), Nat.add_sub_cancel_left]
  have left := ByteArray.append_inj_left parts leftSize
  rw [left] at parts
  exact ⟨left, (ByteArray.append_right_inj a).mp parts⟩

def offsets (off width count : Nat) : List Nat :=
  (List.range count).map fun i => off + i * width

theorem offsets_cons (off width count : Nat) :
    offsets off width (count + 1) = off :: offsets (off + width) width count := by
  rw [offsets, offsets, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.zero_mul, Nat.add_zero, List.cons.injEq]
  refine ⟨trivial, List.map_congr_left ?_⟩
  intro i _
  rw [Nat.succ_mul]
  omega

end Multiproof.SmallCaps.Slices
