import PackedBundle0323

namespace Lvm6.Balanced.PackedTable
open RecursionFast Finset LatePoint Table
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 800000



-- Use a fixed assignment space even when a query reveals a new group.
-- Only the coordinates absent from the log are read from u.
def risk (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys,
    if projected [] (Table.complete L u) ∈ (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)) then (1:ℝ≥0) else 0) /
    Fintype.card (Assignment keys)

private theorem initial_aux {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^288 ≤ (3 * 2^32 + 3) * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ (3 * 2^32 + 3 : ℝ≥0) / 2^288 := by
  have hp : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast h

theorem risk_initial : risk [] ≤ (3 * 2^32 + 3 : ℝ≥0) / 2^288 := by
  have eq (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  simp only [risk,eq]
  rw [uniform_projection [] (fun z => if z ∈ (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)) then 1 else 0)]
  exact initial_aux (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)) LatePoint.joint

theorem risk_step (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, risk (L ++ [(q,d)]) = risk L := by
  unfold risk
  rw [← Finset.sum_div,← mul_div_assoc]
  by_cases h : q ∈ keys
  · have fresh : answer L q = none := by
      apply List.find?_eq_none.mpr
      intro e he hm
      exact hf (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
    have eq (d : Digest) (u : Assignment keys) :
        Table.complete (L ++ [(q,d)]) u = Table.complete L (Function.update u ⟨q,h⟩ d) :=
      complete_fresh L u ⟨q,h⟩ d fresh
    simp only [eq]
    rw [swap_average (D := keys) ⟨q,h⟩ (fun u =>
      if projected [] (Table.complete L u) ∈ (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)) then 1 else 0)]
  · simp only [complete_other L _ _ h,avg_const]

-- The constructor-name linter unfolds the full finite table type.
set_option linter.constructorNameAsVariable false in
theorem risk_good {L : Log} (h : risk L < 1) :
    ∃ u : Assignment keys,
      projected [] (Table.complete L u) ∉ (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)) := by
  by_contra hb
  have he (u : Assignment keys) :
      (if projected [] (Table.complete L u) ∈ (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)) then (1:ℝ≥0) else 0) = 1 :=
    ite_eq_left (by by_contra hu; exact hb ⟨u,hu⟩)
  have hp : (Fintype.card (Assignment keys) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold risk at h
  rw [sum_congr rfl (fun u _ => he u),sum_const,card_univ,nsmul_eq_mul,mul_one,div_self hp] at h
  exact lt_irrefl _ h

end
end Lvm6.Balanced.PackedTable
