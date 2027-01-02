import TruncatedMerkleBad

namespace Lvm.FS

attribute [local irreducible] Finset.univ

open RecursionFast

abbrev Bad := Multiproof.TruncatedMerkle.Bad

open Multiproof.TruncatedMerkle (projCount projCount_eq)

/-- The bad-answer count of a query that is no 64-byte one: full-digest targets and projected labels. -/
def badCount : Nat := fullBadCount + projCount

/-- **The bad-answer count of a 64-byte query** under a format with at most `N` cap digests a message:
full-digest targets, `N` cap digests per earlier-or-same query, projected labels. -/
def capCount (N : Nat) : Nat := (3 + N) * 2 ^ 120 + projCount

/-- `capCount N` fits the contract's per-query cap `2^-128` exactly when `N ≤ 205`. -/
theorem capCount_le_iff (N : Nat) : capCount N ≤ 2 ^ 128 ↔ N ≤ 205 := by
  unfold capCount; rw [projCount_eq]; omega

/-- **Controls** (`capCount`): 205 cap digests a message fit the generic `2^128` row, 206 do not. -/
theorem ctl_capCount : capCount 205 ≤ 2 ^ 128 ∧ ¬ capCount 206 ≤ 2 ^ 128 := by
  rw [capCount_le_iff, capCount_le_iff]; omega

theorem not_bad_nil : ¬ Bad [] := Multiproof.TruncatedMerkle.not_bad_nil

theorem not_bad_of_append {L L₂ : Log} (h : ¬ Bad (L ++ L₂)) : ¬ Bad L :=
  Multiproof.TruncatedMerkle.not_bad_of_append h

open Classical in
theorem bad_step_frac {L : Log} {q : ByteArray}
    (h : ¬ Bad L) (fresh : q ∉ L.map Prod.fst) (hlen : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)])).card ≤ badCount :=
  Multiproof.TruncatedMerkle.card_declared_bad h fresh hlen

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **`badCap_step_frac`**: below `logCap`, at most `badCount` answers to a fresh query make the log bad or
hit a cap at the offsets `offs` (at most `N` per message length); on a 64-byte query, at most
`capCount N = (3 + N)·2^120 + projCount`. -/
theorem badCap_step_frac {offs : ℕ → List ℕ} {N : ℕ} (hN : ∀ n, (offs n).length ≤ N) {L : Log}
    {q : ByteArray} (h : ¬ Bad L) (hc : ¬ CapHit offs L) (fresh : q ∉ L.map Prod.fst)
    (hlen : L.length < logCap) :
    (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])).card ≤
      if q.size = 64 then capCount N else badCount := by
  have hF := fullBadCap_step_frac hN (fun hf => h (Or.inl hf)) hc fresh hlen
  have hP := Multiproof.TruncatedMerkle.card_added_bad (q := q) (fun hp => h (Or.inr hp)) hlen
  have hsub : (Finset.univ.filter fun a : Digest => Bad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])) ⊆
      (Finset.univ.filter fun a : Digest => FullBad (L ++ [(q, a)]) ∨ CapHit offs (L ++ [(q, a)])) ∪
        Multiproof.TruncatedMerkle.satisfying fun a : Digest =>
          Multiproof.TruncatedMerkle.ProjectedBad (L ++ [(q, a)]) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
    rcases ha with (hf | hp) | hcap
    · exact Or.inl (Or.inl hf)
    · exact Or.inr ((Multiproof.TruncatedMerkle.mem_satisfying
        (fun b : Digest => Multiproof.TruncatedMerkle.ProjectedBad (L ++ [(q, b)])) a).mpr hp)
    · exact Or.inl (Or.inr hcap)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  unfold badCount capCount; rw [projCount_eq] at hP ⊢
  split_ifs at hF ⊢ <;> omega

open scoped NNReal in
theorem badCount_div_le : (badCount : ℝ≥0) / 2 ^ 256 ≤ 7 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  unfold badCount fullBadCount; rw [projCount_eq]
  rw [div_le_iff₀ (by positivity)]
  norm_num

end Lvm.FS
