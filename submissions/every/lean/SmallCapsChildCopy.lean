import SmallCapsReorder
import SmallCapsWordMap

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Multiproof.Plan

/-- The scatter used by the extractor implements the same word permutation
as the verifier's canonical view. -/
theorem groupCopy_matches {o : Lvm6.Q.Open6Q} (ho : o ∈ Lvm6.Plan2.opensTab2)
    {span : CopySpan} (hm : span ∈ groupSpans (groupBase o) o.t (o.row/8) o.path)
    (k : Nat) (hk : k < span.len) :
    span.src+k = tB6 + physicalWord (span.dst-canonicalBase+k) := by
  unfold groupSpans at hm
  obtain ⟨row, hr, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hm
  have r := List.mem_range.mp hr
  have h := List.mem_range.mp hs
  have dst : (mkCopy
      (groupBase o + Geometry.layerWord o.t (o.row/8) row slot)
      (groupBase o + row*(5+o.row/8+o.path*13) +
        (if slot = 0 then 0 else 5+o.row/8+(slot-1)*13))
      (if slot = 0 then 5+o.row/8 else 13)).dst - canonicalBase =
      rawStart (groupBase o) o row slot := by
    simp only [mkCopy, Nat.add_sub_cancel_left, rawStart, rowStride]
    rw [Nat.mul_comm o.path 13, Nat.mul_comm (slot-1) 13]
  rw [dst]
  cases slot with
  | zero =>
    change k < 5+o.row/8 at hk
    rw [groupWord_leaf ho r hk]
    unfold entryStart mkCopy
    dsimp only
    omega
  | succ level =>
    change k < 13 at hk
    have depth : level < o.path := by omega
    rw [groupWord_node ho r depth hk]
    unfold entryStart mkCopy
    dsimp only
    omega

theorem fixedWord {j : Nat}
    (h0 : ¬ groupContains o0 j) (h1 : ¬ groupContains o1 j) (h2 : ¬ groupContains o2 j) :
    physicalWord j = j := by simp [physicalWord, h0, h1, h2]

theorem unchangedCopy_matches (lo hi : Nat) (k : Nat) (hk : k < hi-lo)
    (h0 : ¬ groupContains o0 (lo+k)) (h1 : ¬ groupContains o1 (lo+k)) (h2 : ¬ groupContains o2 (lo+k)) :
    (unchanged lo hi).src+k = tB6 + physicalWord ((unchanged lo hi).dst-canonicalBase+k) := by
  simp [unchanged, mkCopy, fixedWord h0 h1 h2, Nat.add_assoc]

theorem childCopy_matches {span : CopySpan} (hm : span ∈ childCopies)
    {k : Nat} (hk : k < span.len) :
    span.src+k = tB6 + physicalWord (span.dst-canonicalBase+k) := by
  simp only [childCopies, List.mem_append, List.mem_singleton, or_assoc] at hm
  rcases hm with rfl | h | rfl | h | rfl | h | rfl
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega
  · exact groupCopy_matches (o := o0) (by simp [opensConcrete]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega
  · exact groupCopy_matches (o := o1) (by simp [opensConcrete]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega
  · exact groupCopy_matches (o := o2) (by simp [opensConcrete]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega

theorem reorderChild_view (I : Array Word) (s : St) (hs : Inv s.M)
    (full : canonicalBase+streamWords ≤ s.M.size) {j : Nat} (hj : j < streamWords) :
    rd (semXIR I reorderChild s).M (canonicalBase+j) =
      rd s.M (tB6+physicalWord j) := by
  obtain ⟨_, reads, _⟩ := reorderChild_sem I s hs full
  obtain ⟨span, included, covers, _, value⟩ := reads (canonicalBase+j) (by omega) (by omega)
  have fit := of_decide_eq_true (List.all_eq_true.mp copySpans_good span included)
  unfold contains at covers
  unfold goodSpan at fit
  rw [value, childCopy_matches included (by omega : canonicalBase+j-span.dst < span.len)]
  have address : span.dst - canonicalBase + (canonicalBase+j-span.dst) = j := by omega
  rw [address]

end Multiproof.SmallCaps
