-- Adapted from ArthurOstapenko bdf611d, BipartiteMerkle, sections on draw loads.
import FocusDraw
namespace Lvm.Bip.FocusTail
open RecursionFast Lvm6 Lvm6.Whir Lvm6.FocusWire.Frozen
open scoped NNReal
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
def levelsAll := (List.range 3).flatMap fun t =>
  (List.range (mchgTreeHt t)).map fun j => (t,j+1)
theorem levelsAll_length : levelsAll.length = 75 := by decide
theorem levelsAll_ok (p : ℕ × ℕ) (hp : p ∈ levelsAll) :
    p.1 < 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ mchgTreeHt p.1 ∧ True := by
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp ht,Nat.succ_pos _,List.mem_range.mp hj,trivial⟩
def BadPow (L : Log) : Prop :=
  ∃ tree < 3, Focus.mchgPMax tree < boundedCount (fun _ _ => True)
    (fun _ _ a => powOK6T (Focus.queryT.getD tree 0) a = true) logCap L

/-- Off-potential ground-draw (`m = 0`) node load violation (`BadLoad0`). -/
def BadLoad0 (L : Log) : Prop :=
  ∃ p ∈ levelsAll, ∃ j < 2 ^ p.2,
    Focus.mchgL0Max p.1 p.2 < boundedCount (fun _ _ => True)
      (fun _ _ a => powOK6T (Focus.queryT.getD p.1 0) a = true ∧ drawHitsNode p.1 p.2 j a) logCap L

/-- Off-potential continuation-draw (`m = 1..kq`) node load violation (`BadLoad1`). -/
def BadLoad1 (L : Log) : Prop :=
  ∃ p ∈ levelsAll, ∃ j < 2 ^ p.2,
    Focus.mchgL1Max p.1 p.2 < boundedCount (follows p.1)
      (fun _ _ a => drawHitsNode p.1 p.2 j a) (CostBasis.mchgDrawKq p.1 * Focus.mchgPMax p.1) L

/-- Combined off-potential bad event (`prob BadOff ≤ 2^-150 ≤ n * 2^-139`; `BadMchg` lives inside `μMchg` via `sumHMchg`). -/
def BadOff (L : Log) : Prop := BadPow L ∨ BadLoad0 L ∨ BadLoad1 L

theorem not_badOff_nil : ¬ BadOff [] := by
  rintro (⟨t, _, h⟩ | ⟨p, _, j, _, h⟩ | ⟨p, _, j, _, h⟩)
  · simp [boundedCount_nil] at h
  · simp [boundedCount_nil] at h
  · simp [boundedCount_nil] at h

theorem badOff_mono {L suffix : Log} (h : BadOff L) : BadOff (L ++ suffix) := by
  rcases h with ⟨t, ht, h⟩ | ⟨p, hp, j, hj, h⟩ | ⟨p, hp, j, hj, h⟩
  · exact Or.inl ⟨t, ht, lt_of_lt_of_le h (boundedCount_mono _ _ _)⟩
  · exact Or.inr (Or.inl ⟨p, hp, j, hj, lt_of_lt_of_le h (boundedCount_mono _ _ _)⟩)
  · exact Or.inr (Or.inr ⟨p, hp, j, hj, lt_of_lt_of_le h (boundedCount_mono _ _ _)⟩)

private theorem queryT_le_2_64 {tree : ℕ} (ht : tree < 3) : Focus.queryT.getD tree 0 ≤ 2 ^ 64 := by
  rcases (show tree = 0 ∨ tree = 1 ∨ tree = 2 by omega) with rfl | rfl | rfl <;> decide

theorem prob_badPow_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadPow L) G [] ≤ 3 * (2 : ℝ≥0)⁻¹ ^ 185 := by
  classical
  have hsub : ∀ (_x : α) (L : Log), BadPow L → ∃ t ∈ (Finset.univ : Finset (Fin 3)), Focus.mchgPMax t.val < boundedCount (fun _ _ => True)
      (fun _ _ a => powOK6T (Focus.queryT.getD t.val 0) a = true) logCap L := by
    intro _ L ⟨t, ht, h⟩; exact ⟨⟨t, ht⟩, Finset.mem_univ _, h⟩
  refine (prob_mono (fun x L h => hsub x L h) G []).trans ?_
  refine (prob_exists_le Finset.univ _ G []).trans ?_
  have heach : ∀ t : Fin 3,
      prob (fun _ L => Focus.mchgPMax t.val < boundedCount (fun _ _ => True)
        (fun _ _ a => powOK6T (Focus.queryT.getD t.val 0) a = true) logCap L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
    intro t
    refine prob_boundedCount_gt_le _ _ logCap (33 * 2 ^ 27 * Focus.queryT.getD t.val 0) (Focus.mchgPMax t.val)
      ((Focus.queryT.getD t.val 0 : ℝ≥0) / 2 ^ 64)
      (fun _ _ _ => card_powOK6T_le _ (queryT_le_2_64 t.isLt)) ?_ (le_rfl) G
    have hlog : (logCap : ℝ≥0) = (2 : ℝ≥0) ^ 96 := by unfold logCap; norm_num
    rw [hlog]; push_cast; field_simp; ring_nf; exact le_rfl
  calc ∑ t : Fin 3, _ ≤ ∑ _t : Fin 3, ((2 : ℝ≥0)⁻¹ ^ 185) := Finset.sum_le_sum fun t _ => heach t
    _ = 3 * (2 : ℝ≥0)⁻¹ ^ 185 := by simp

theorem prob_badLoad0_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadLoad0 L) G [] ≤ 75 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
  classical
  have hsub : ∀ (_x : α) (L : Log), BadLoad0 L → ∃ i ∈ (Finset.univ : Finset (Fin levelsAll.length)),
      ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))),
      j.val < 2 ^ (levelsAll[i]).2 ∧
      Focus.mchgL0Max (levelsAll[i]).1 (levelsAll[i]).2 <
        boundedCount (fun _ _ => True)
          (fun _ _ a => powOK6T (Focus.queryT.getD (levelsAll[i]).1 0) a = true ∧
            drawHitsNode (levelsAll[i]).1 (levelsAll[i]).2 j.val a) logCap L := by
    intro _ L ⟨p, hp, j, hj, hgt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hok := levelsAll_ok levelsAll[i] (List.getElem_mem hi)
    have hd26 : (levelsAll[i]).2 ≤ 26 := le_trans hok.2.2.1 (mchgTreeHt_le26 hok.1)
    have hj26 : j < 2 ^ 26 := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) hd26)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, ⟨j, hj26⟩, Finset.mem_univ _, hj, hgt⟩
  refine (prob_mono (fun x L h => hsub x L h) G []).trans ?_
  refine (prob_exists_le Finset.univ _ G []).trans ?_
  have heach : ∀ i : Fin levelsAll.length,
      prob (fun _ L => ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))), j.val < 2 ^ (levelsAll[i]).2 ∧
          Focus.mchgL0Max (levelsAll[i]).1 (levelsAll[i]).2 <
            boundedCount (fun _ _ => True)
              (fun _ _ a => powOK6T (Focus.queryT.getD (levelsAll[i]).1 0) a = true ∧
                drawHitsNode (levelsAll[i]).1 (levelsAll[i]).2 j.val a) logCap L) G [] ≤
        (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
    intro i
    set p := levelsAll[i]
    have hok := levelsAll_ok p (List.getElem_mem i.isLt)
    refine (prob_exists_le Finset.univ _ G []).trans ?_
    have hj_le : ∀ j : Fin (2 ^ 26),
        prob (fun _ L => j.val < 2 ^ p.2 ∧ Focus.mchgL0Max p.1 p.2 <
          boundedCount (fun _ _ => True)
            (fun _ _ a => powOK6T (Focus.queryT.getD p.1 0) a = true ∧ drawHitsNode p.1 p.2 j.val a) logCap L) G [] ≤
        (2 : ℝ≥0)⁻¹ ^ 185 := by
      intro j
      by_cases hj : j.val < 2 ^ p.2
      · refine (prob_mono (fun _ _ h => h.2) G []).trans ?_
        set num := 33 * CostBasis.mchgDrawC p.1 * 2 ^ 32 * Focus.queryT.getD p.1 0
        set den := 32 * 2 ^ p.2
        refine prob_boundedCount_gt_le _ _ logCap ((num + den - 1) / den) (Focus.mchgL0Max p.1 p.2)
          (((CostBasis.mchgDrawC p.1 : ℝ≥0) * (Focus.queryT.getD p.1 0 : ℝ≥0)) / ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ p.2))
          (fun _ _ _ => card_pow_and_drawHitsNode_le hok.1 hok.2.2.1 hj _ (queryT_le_2_64 hok.1))
          ?_ (le_rfl) G
        have hden0 : 0 < den := by positivity
        have hceil : num ≤ den * ((num + den - 1) / den) := by
          have := Nat.div_add_mod (num + den - 1) den
          have hmod := Nat.mod_lt (num + den - 1) hden0
          omega
        have hceilR : (num : ℝ≥0) ≤ (den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0) := by
          exact_mod_cast hceil
        have hlog : (logCap : ℝ≥0) = (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ 32 := by unfold logCap; norm_num
        rw [hlog]
        have hne : (2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ p.2 ≠ 0 := by positivity
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        calc (33 : ℝ≥0) * ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ 32) * ((CostBasis.mchgDrawC p.1 : ℝ≥0) * (Focus.queryT.getD p.1 0 : ℝ≥0))
            = (2 : ℝ≥0) ^ 64 * (num : ℝ≥0) := by simp only [num]; push_cast; ring
          _ ≤ (2 : ℝ≥0) ^ 64 * ((den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0)) :=
              mul_le_mul_of_nonneg_left hceilR bot_le
          _ = 32 * (((num + den - 1) / den : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 64 * (2 : ℝ≥0) ^ p.2) := by
              simp only [den]; push_cast; ring
      · have : prob (fun _ L => j.val < 2 ^ p.2 ∧ Focus.mchgL0Max p.1 p.2 <
          boundedCount (fun _ _ => True)
            (fun _ _ a => powOK6T (Focus.queryT.getD p.1 0) a = true ∧ drawHitsNode p.1 p.2 j.val a) logCap L) G [] = 0 := by
          rw [prob_eq_expect]
          refine le_antisymm ?_ bot_le
          calc expect (ind _) G []
              ≤ expect (fun _ _ => 0) G [] := expect_mono (fun _ _ => by simp [ind, hj]) G []
            _ = 0 := expect_const 0 G []
        rw [this]; exact bot_le
    calc ∑ j : Fin (2 ^ 26), _ ≤ ∑ _j : Fin (2 ^ 26), ((2 : ℝ≥0)⁻¹ ^ 185) := Finset.sum_le_sum fun j _ => hj_le j
      _ = (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc ∑ i : Fin levelsAll.length, _
      ≤ ∑ _i : Fin levelsAll.length, ((2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185) :=
        Finset.sum_le_sum fun i _ => heach i
    _ ≤ 75 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, levelsAll_length, nsmul_eq_mul]
        rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem prob_badLoad1_le {α : Type} (G : OProg α) :
    prob (fun _ L => BadLoad1 L) G [] ≤ 75 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
  classical
  have hsub : ∀ (_x : α) (L : Log), BadLoad1 L → ∃ i ∈ (Finset.univ : Finset (Fin levelsAll.length)),
      ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))),
      j.val < 2 ^ (levelsAll[i]).2 ∧
      Focus.mchgL1Max (levelsAll[i]).1 (levelsAll[i]).2 <
        boundedCount (follows (levelsAll[i]).1)
          (fun _ _ a => drawHitsNode (levelsAll[i]).1 (levelsAll[i]).2 j.val a)
          (CostBasis.mchgDrawKq (levelsAll[i]).1 * Focus.mchgPMax (levelsAll[i]).1) L := by
    intro _ L ⟨p, hp, j, hj, hgt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hok := levelsAll_ok levelsAll[i] (List.getElem_mem hi)
    have hd26 : (levelsAll[i]).2 ≤ 26 := le_trans hok.2.2.1 (mchgTreeHt_le26 hok.1)
    have hj26 : j < 2 ^ 26 := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) hd26)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, ⟨j, hj26⟩, Finset.mem_univ _, hj, hgt⟩
  refine (prob_mono (fun x L h => hsub x L h) G []).trans ?_
  refine (prob_exists_le Finset.univ _ G []).trans ?_
  have heach : ∀ i : Fin levelsAll.length,
      prob (fun _ L => ∃ j ∈ (Finset.univ : Finset (Fin (2 ^ 26))), j.val < 2 ^ (levelsAll[i]).2 ∧
          Focus.mchgL1Max (levelsAll[i]).1 (levelsAll[i]).2 <
            boundedCount (follows (levelsAll[i]).1)
              (fun _ _ a => drawHitsNode (levelsAll[i]).1 (levelsAll[i]).2 j.val a)
              (CostBasis.mchgDrawKq (levelsAll[i]).1 * Focus.mchgPMax (levelsAll[i]).1) L) G [] ≤
        (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
    intro i
    set p := levelsAll[i]
    have hok := levelsAll_ok p (List.getElem_mem i.isLt)
    refine (prob_exists_le Finset.univ _ G []).trans ?_
    have hj_le : ∀ j : Fin (2 ^ 26),
        prob (fun _ L => j.val < 2 ^ p.2 ∧ Focus.mchgL1Max p.1 p.2 <
          boundedCount (follows p.1) (fun _ _ a => drawHitsNode p.1 p.2 j.val a)
            (CostBasis.mchgDrawKq p.1 * Focus.mchgPMax p.1) L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
      intro j
      by_cases hj : j.val < 2 ^ p.2
      · refine (prob_mono (fun _ _ h => h.2) G []).trans ?_
        set num := 33 * CostBasis.mchgDrawKq p.1 * CostBasis.mchgDrawC p.1 * Focus.mchgPMax p.1
        set den := 32 * 2 ^ p.2
        refine prob_boundedCount_gt_le _ _ (CostBasis.mchgDrawKq p.1 * Focus.mchgPMax p.1)
          ((num + den - 1) / den) (Focus.mchgL1Max p.1 p.2)
          ((CostBasis.mchgDrawC p.1 : ℝ≥0) / (2 : ℝ≥0) ^ p.2)
          (fun _ _ _ => card_drawHitsNode_le hok.1 hok.2.2.1 hj) ?_ (le_rfl) G
        have hden0 : 0 < den := by positivity
        have hceil : num ≤ den * ((num + den - 1) / den) := by
          have := Nat.div_add_mod (num + den - 1) den
          have hmod := Nat.mod_lt (num + den - 1) hden0
          omega
        have hceilR : (num : ℝ≥0) ≤ (den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0) := by
          exact_mod_cast hceil
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        calc (33 : ℝ≥0) * ((CostBasis.mchgDrawKq p.1 * Focus.mchgPMax p.1 : ℕ) : ℝ≥0) * (CostBasis.mchgDrawC p.1 : ℝ≥0)
            = (num : ℝ≥0) := by simp only [num]; push_cast; ring
          _ ≤ (den : ℝ≥0) * (((num + den - 1) / den : ℕ) : ℝ≥0) := hceilR
          _ = 32 * (((num + den - 1) / den : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ p.2 := by
              simp only [den]; push_cast; ring
      · have : prob (fun _ L => j.val < 2 ^ p.2 ∧ Focus.mchgL1Max p.1 p.2 <
          boundedCount (follows p.1) (fun _ _ a => drawHitsNode p.1 p.2 j.val a)
            (CostBasis.mchgDrawKq p.1 * Focus.mchgPMax p.1) L) G [] = 0 := by
          rw [prob_eq_expect]
          refine le_antisymm ?_ bot_le
          calc expect (ind _) G []
              ≤ expect (fun _ _ => 0) G [] := expect_mono (fun _ _ => by simp [ind, hj]) G []
            _ = 0 := expect_const 0 G []
        rw [this]; exact bot_le
    calc ∑ j : Fin (2 ^ 26), _ ≤ ∑ _j : Fin (2 ^ 26), ((2 : ℝ≥0)⁻¹ ^ 185) := Finset.sum_le_sum fun j _ => hj_le j
      _ = (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc ∑ i : Fin levelsAll.length, _
      ≤ ∑ _i : Fin levelsAll.length, ((2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185) :=
        Finset.sum_le_sum fun i _ => heach i
    _ ≤ 75 * (2 : ℝ≥0) ^ 26 * (2 : ℝ≥0)⁻¹ ^ 185 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, levelsAll_length, nsmul_eq_mul]
        rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem prob_badOff_le {α : Type} (G : OProg α) (n : ℕ)
    (hG : ∀ H, (G.queries H).length ≤ n) (_hn : n ≤ logCap) :
    prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  by_cases hn0 : n = 0
  · subst hn0
    cases G with
    | ret x => simp [prob, ind, not_badOff_nil]
    | query q c =>
      exfalso; obtain ⟨H, hH⟩ := exists_consistent []
      exact Nat.not_succ_le_zero _ (hG H)
  · have h1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (show 1 ≤ n by omega)
    have hP := prob_badPow_le G
    have hL0 := prob_badLoad0_le G
    have hL1 := prob_badLoad1_le G
    have hu1 : prob (fun _ L => BadOff L) G [] ≤
        prob (fun _ L => BadPow L) G [] +
        (prob (fun _ L => BadLoad0 L) G [] + prob (fun _ L => BadLoad1 L) G []) := by
      refine (prob_or_le _ _ G []).trans (add_le_add le_rfl ?_)
      exact prob_or_le _ _ G []
    refine hu1.trans ?_
    refine (add_le_add hP (add_le_add hL0 hL1)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 bot_le)
    rw [one_mul, ← NNReal.coe_le_coe]; push_cast; norm_num
#print axioms prob_badOff_le
end Lvm.Bip.FocusTail
