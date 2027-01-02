import OpeningTrace76Events
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
set_option exponentiation.threshold 2048
attribute [local irreducible] keys maskLimit three projected
def marked : Finset (Completion []) :=
  univ.filter fun z =>
    Domain.Marked (iid 0 z.1) 24837 119000 80 ∨
    Domain.Marked (iid 1 z.2.1) 1555 9700 77 ∨
    Domain.Marked (iid 2 z.2.2) 100 1022 76
def ListPrice := marked.card * 2^264 ≤ 116 * Fintype.card (Completion [])
def excluded := marked ∪ three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2)
private theorem repeated_price :
    (three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2)).card * 2^264 ≤
      3 * Fintype.card (Completion []) := by
  have count (l : Fin 3) : (multiSetAt 16 l).card * 2^264 ≤ 1 * Fintype.card (Block l []) := by
    refine multi_count 16 l _ _ ?_
    intro S inst hs
    rw [one_mul]
    exact SinglePrice.repeat_scale _ (by fin_cases l <;> decide) S hs
  have h := three_scale [] _ _ _ (count 0) (count 1) (count 2)
  rw [show (1:Nat)+1+1 = 3 by decide] at h
  exact h
theorem joint (price : marked.card * 2^264 ≤ 116 * Fintype.card (Completion [])) :
    (marked ∪ three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2)).card * 2^264 ≤
      124 * Fintype.card (Completion []) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_union_le _ _)) ?_
  rw [Nat.add_mul]
  refine (Nat.add_le_add price repeated_price).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by decide)
theorem clean_points {u : Assignment keys} (good : projected [] u ∉ excluded) :
    (¬ Domain.Marked (points u .first) 24837 119000 80) ∧
    (¬ Domain.Marked (points u .middle) 1555 9700 77) ∧
    (¬ Domain.Marked (points u .last) 100 1022 76) ∧
    ∀ l, ¬ Repeats 16 (points u l) := by
  rw [excluded,mem_union,not_or] at good
  obtain ⟨hl,hr⟩ := good
  simp only [marked,mem_filter,mem_univ,true_and,not_or] at hl
  refine ⟨hl.1,hl.2.1,hl.2.2,?_⟩
  intro l
  cases l
  · exact fewer 16 (u:=u) hr 0
  · exact fewer 16 (u:=u) hr 1
  · exact fewer 16 (u:=u) hr 2
private theorem initial_aux {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^264 ≤ (124) * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ (124 : ℝ≥0) / 2^264 := by
  have hp : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast h
def risk14 (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys,
    if projected [] (Table.complete L u) ∈ excluded then (1:ℝ≥0) else 0) /
    Fintype.card (Assignment keys)
theorem initial (price : ListPrice) : risk14 [] ≤ (124 : ℝ≥0) / 2^264 := by
  have eq (u : Assignment keys) : Table.complete [] u = u := by funext i; rfl
  simp only [risk14,eq]
  rw [uniform_projection [] (fun z => if z ∈ excluded then 1 else 0)]
  unfold excluded
  unfold ListPrice at price
  exact initial_aux (marked ∪ three [] (multiSetAt 16 0) (multiSetAt 16 1) (multiSetAt 16 2)) (joint price)
theorem step (L : Log) (q : ByteArray) (hf : q ∉ L.map Prod.fst) :
    (2^256 : ℝ≥0)⁻¹ * ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L := by
  unfold risk14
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
      if projected [] (Table.complete L u) ∈ excluded then 1 else 0)]
  · simp only [complete_other L _ _ h,avg_const]
end
end Packed674.Opening76Domain
