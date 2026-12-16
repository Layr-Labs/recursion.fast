import FocusPin
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB Finset Classical
noncomputable section

/-- Freeze the ambiguity set at the prefix just before the challenge. -/
def snapshot (L : Log) : Whir.Snap := fun t =>
  if t < 3 then affected widths t (history L) else ∅

theorem snapshot_ok {L : Log} (size : L.length ≤ 2^96) (safe : charge L < 1) :
    ∀ h, Whir.SnapOK h (snapshot L) := by
  have len := (history_len L).trans size
  have risk_ok := (sound_parts (ws:=widths) len safe).1
  intro h t ht wd W _
  have bound : (snapshot L t).card ≤ Focus.deltaA t := by
    unfold snapshot
    split
    · exact focus_bound _ t (by assumption) len risk_ok
    · simp
  exact (card_le_card fun p hp => (mem_filter.mp hp).2).trans bound

/-- For a draw before the suffix D, a fresh ambiguity at the sampled leaf
is the remaining exception to recovery from the earlier commitment C. -/
theorem drawn_row {C B D : Log} {t : ℕ} (ht : t < 3)
    (ok : strong widths (history (C ++ (B ++ D)))) {pin : Pins}
    (no : ¬late pin (C ++ (B ++ D))) {a : Prefix}
    (hp : a.position < 2^(26-t))
    (clean : a.position ∉ snapshot (C ++ B) t)
    (ann : a.current = pin C t)
    (ha : PrefixOk (C ++ (B ++ D)) t (26-t) 256 (26-t) a) :
    readRow C t a.position a.current = some a.row.data.toList ∨
    a.position ∈ snapshot (C ++ B ++ D) t \ snapshot (C ++ B) t := by
  by_cases h : a.position ∈ snapshot (C ++ B ++ D) t
  · exact .inr (mem_sdiff.mpr ⟨h,clean⟩)
  · simp only [List.append_assoc,snapshot,ite_eq_left ht] at h
    exact .inl (pinned_row ht ok no hp h ann ha)
#print axioms snapshot_ok
#print axioms drawn_row
end
end Lvm6.FocusWire.Frozen

namespace Lvm6.FocusWire.Frozen
/-- Per-query bound for an arbitrary prefix-dependent set of exposed
labels. Its cardinality premise must be established by the draw process. -/
theorem retro_count {t j : ℕ} (ht : t < 3) (hj : j < Focus.height t)
    (low : bits t (j+1) ≠ 224) (targets : Finset ℕ)
    (cap : targets.card ≤ Focus.mchgLMax t (j+1)) :
    2^139 * (Weighted.hits (bits t (j+1)) targets).card ≤ 1788 * 2^256 := by
  have tree := List.all_eq_true.mp Focus.weighted_ok t (List.mem_range.mpr ht)
  unfold Focus.treeOK at tree
  simp only [Bool.and_eq_true] at tree
  have node := List.all_eq_true.mp tree.2 j (List.mem_range.mpr hj)
  unfold Focus.nodeOK at node
  have eq : (Focus.mchgBitsList.getD t []).getD j 0 = bits t (j+1) := by
    simp [bits,widths]
  simp only [eq,beq_iff_eq,low,Bool.or_eq_true,Bool.and_eq_true,false_or,decide_eq_true_eq] at node
  let b := bits t (j+1)
  have hb : b < 224 := node.1.1.2
  have num : 2^139 * Focus.mchgLMax t (j+1) ≤ 1788 * 2^b := node.2
  have count := Weighted.hit_card (b:=b) (by omega) targets cap
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^b)
  calc
    _ = 2^139 * ((Weighted.hits b targets).card * 2^b) := Nat.mul_assoc _ _ _
    _ ≤ 2^139 * (Focus.mchgLMax t (j+1) * 2^256) := Nat.mul_le_mul_left _ count
    _ = (2^139 * Focus.mchgLMax t (j+1)) * 2^256 := (Nat.mul_assoc _ _ _).symm
    _ ≤ (1788 * 2^b) * 2^256 := Nat.mul_le_mul_right _ num
    _ = _ := Nat.mul_right_comm _ _ _
#print axioms retro_count
end Lvm6.FocusWire.Frozen
