import ColumnFactor

namespace Lvm6.Balanced.Adaptive.DensePrefix.Columns14
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem cost_mono {a b : ℕ} (h : a ≤ b) : widthCost a ≤ widthCost b := by
  unfold widthCost
  have ab : (a : ℝ) ≤ b := Nat.cast_le.mpr h
  gcongr

/-- Retention depends on the lower endpoint of the width interval. -/
private theorem retained {w u s l N : ℕ}
    (h : ((2^65+1 : ℕ):ℝ) * widthCost w ≤ s * widthCost u)
    (start : l ≤ w) (stop : u ≤ 2082147)
    (check : N * 2082147^11 ≤ (2^65+1) * (l^5 * (max l 74514)^2 * (max l 173866)^3 * (max l 496760)^1)) :
    N ≤ s := by
  have cmp : (N:ℝ) * widthCost 2082147 ≤ ((2^65+1 : ℕ):ℝ) * widthCost l := by
    unfold widthCost
    rw [max_eq_left (by norm_num : (74514:ℝ) ≤ 2082147),
        max_eq_left (by norm_num : (173866:ℝ) ≤ 2082147),
        max_eq_left (by norm_num : (496760:ℝ) ≤ 2082147), ← pow_add, ← pow_add, ← pow_add]
    exact_mod_cast check
  have final := cmp.trans ((mul_le_mul_of_nonneg_left (cost_mono start)
    (Nat.cast_nonneg _)).trans (h.trans (mul_le_mul_of_nonneg_left
      (cost_mono stop) (Nat.cast_nonneg _))))
  exact_mod_cast le_of_mul_le_mul_right final (by unfold widthCost; positivity)

variable {F I J B : Type} [Field F] [Fintype J]

def WidthWitness (embed : I ↪ F) (u : J → I) (W N e : Nat) : Prop :=
  ∃ P p, P.card ≤ W ∧ Witness embed u P p 24837 100068 N
    (((e:ℝ)/1000000) * (24838 : ℕ))

/-- Select once, then use the same sublist for every trial in the applicable cover. -/
theorem width_witness_of_marks [Fintype B] [Nonempty B]
    (embed : I ↪ F) (u : J → I) (support : Finset J) (inj : Set.InjOn u ↑support)
    (marks : B → Finset J) (valid : ∀ i, marks i ⊆ support)
    (size : ∀ i, (marks i).card = 100068)
    (overlap : ∀ i j, i ≠ j → (marks i ∩ marks j).card ≤ 24837)
    (shared : ∀ t, ∀ e : Fin t ↪ B, ∃ W : RSSpace F (Fin t) (24837+1), rsSeparate W ∧
        ∀ j i k, j ∈ marks (e i) → j ∈ marks (e k) →
          W ≤ LinearMap.ker (rsRow (24837+1) (embed (u j)) i k))
    (sites : Fintype.card J = 8388608) (labels : Fintype.card B = 2^65+1) :
    WidthWitness embed u 34773 1585 81961 ∨
    WidthWitness embed u 49676 8527 81961 ∨
    WidthWitness embed u 64578 50736 81961 ∨
    WidthWitness embed u 91900 188370 81961 ∨
    WidthWitness embed u 149028 1672336 56694 ∨
    WidthWitness embed u 203671 49316264 56694 ∨
    WidthWitness embed u 558855 705932263 38783 ∨
    WidthWitness embed u 8388608 19213876934932 35090 := by
  let w := fun i j => if j ∈ marks i then (1:ℝ) else 0
  let W := fun (S : Finset B) (j : J) => ∑ i ∈ S, w i j
  have full (S : Finset B) : ∑ j, W S j = 100068 * (S.card:ℝ) := by
    have mass (i) : ∑ j, w i j = (100068 : ℝ) := by
      unfold w
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,size]
      norm_num
    unfold W
    rw [sum_comm]
    simp only [mass,sum_const,nsmul_eq_mul,mul_comm]
  choose P inside reaches short sorted using fun S => sorted_prefix univ (W S)
    (24838 * S.card) (by rw [full]; gcongr; norm_num)
  have reach (S) : 24838 * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j := by
    rw [sum_comm]
    exact reaches S
  have unit (i : B) (j : J) : w i j ≤ 1 := by unfold w; split <;> simp
  obtain ⟨S,_,ne,keep,loss⟩ := selectWidth_marks (k := 24838) (by norm_num)
    widthCost allowance (by intro w hw; unfold widthCost; positivity)
    (by intro w; unfold allowance; split_ifs <;> norm_num) width_factor
    univ univ_nonempty univ w P
    (fun i _ j _ => unit i j) (fun S _ => inside S) (fun S _ _ => reach S)
    (fun S _ _ Q hQ h => short S Q hQ (by rw [sum_comm] at h; exact h))
  rw [card_univ,labels] at keep
  have len : (P univ).card ≤ 2082147 := by
    apply prefix_length univ _ (W univ) (short univ) 2082147
      (by rw [card_univ,sites]; decide) _ (by rw [card_univ,sites]; decide)
    rw [full,← mul_assoc,← mul_assoc,card_univ,sites]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have ps : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
  have least : 24838 ≤ (P S).card := by
    have h : (24838:ℝ) ≤ (P S).card := by
      apply le_of_mul_le_mul_right _ ps
      refine (reach S).trans ?_
      calc
        _ ≤ ∑ _i ∈ S, ∑ _j ∈ P S, (1:ℝ) := sum_le_sum fun i _ => sum_le_sum fun j _ => unit i j
        _ = _ := by simp [mul_comm]
    exact_mod_cast h
  have finish (cap N e : Nat) (hw : (P S).card ≤ cap) (pos : 0 < N)
      (hn : N ≤ S.card) (he : allowance (P S).card = (e:ℝ)/1000000) :
      WidthWitness embed u cap N e := by
    have clip := loss
    rw [he] at clip
    have ak : 24837+1 ≤ (100068:Nat) := by decide
    let raw := fun i : ↥S => marks i.val
    have freq : sublistFreq S marks = fun j => (markCount raw j : ℝ) / Fintype.card ↥S := by
      funext j
      rw [Fintype.card_coe,sublistFreq,← sum_attach S (fun i => if j ∈ marks i then (1:ℝ) else 0),
        ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    have mon := normalized_moments raw pos (by simpa using hn : N ≤ Fintype.card ↥S)
      (Nat.le_of_succ_le ak) (fun _ => size _) (fun i j h => overlap _ _ (mt Subtype.ext h))
    refine ⟨P S,sublistFreq S marks,hw,fun t => BandMarks.of_sublist embed u (P S) support inj marks
      valid (fun i => (size i).le) S hn (by simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, show (24837:ℝ)+1=24838 by norm_num] using clip) (shared t),by rw [freq]; exact mon.1,?_,
      by rw [freq]; exact mon.2,?_,?_⟩
    · unfold prefixFreq
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      unfold sublistFreq
      rw [← sum_div,le_div_iff₀ ps,sum_comm]
      norm_num only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (24837:ℝ)+1=24838 by norm_num]
      exact reach S
    · rw [freq]
      intro j
      have pb : (0 : ℝ) < Fintype.card ↥S := by rwa [Fintype.card_coe]
      exact ⟨by positivity, (div_le_one pb).mpr (Nat.cast_le.mpr (markCount_le raw j))⟩
    · intro i hi j hj
      exact div_le_div_of_nonneg_right (sorted S i hi j (mem_univ _) hj) ps.le
  by_cases h0 : (P S).card < 34773
  · left
    refine finish _ _ _ h0.le (by decide)
      (retained keep least len (by decide +kernel)) ?_
    have hi : ((P S).card:ℝ) < 34773 := by exact_mod_cast h0
    unfold allowance; split_ifs <;> first | norm_num; done | linarith
  by_cases h1 : (P S).card < 49676
  · right; left
    refine finish _ _ _ h1.le (by decide)
      (retained keep (le_of_not_gt h0) len (by decide +kernel)) ?_
    have hi : ((P S).card:ℝ) < 49676 := by exact_mod_cast h1
    have lo : (34773:ℝ) ≤ (P S).card := by exact_mod_cast le_of_not_gt h0
    unfold allowance; split_ifs <;> first | norm_num; done | linarith
  by_cases h2 : (P S).card < 64578
  · right; right; left
    refine finish _ _ _ h2.le (by decide)
      (retained keep (le_of_not_gt h1) len (by decide +kernel)) ?_
    have hi : ((P S).card:ℝ) < 64578 := by exact_mod_cast h2
    have lo : (49676:ℝ) ≤ (P S).card := by exact_mod_cast le_of_not_gt h1
    unfold allowance; split_ifs <;> first | norm_num; done | linarith
  by_cases h3 : (P S).card < 91900
  · right; right; right; left
    refine finish _ _ _ h3.le (by decide)
      (retained keep (le_of_not_gt h2) len (by decide +kernel)) ?_
    have hi : ((P S).card:ℝ) < 91900 := by exact_mod_cast h3
    have lo : (64578:ℝ) ≤ (P S).card := by exact_mod_cast le_of_not_gt h2
    simp [allowance, hi]
  by_cases h4 : (P S).card < 149028
  · right; right; right; right; left
    refine finish _ _ _ h4.le (by decide)
      (retained keep (le_of_not_gt h3) len (by decide +kernel)) ?_
    have hi : ((P S).card:ℝ) < 149028 := by exact_mod_cast h4
    have lo : (91900:ℝ) ≤ (P S).card := by exact_mod_cast le_of_not_gt h3
    unfold allowance; split_ifs <;> first | norm_num; done | linarith
  by_cases h5 : (P S).card < 203671
  · right; right; right; right; right; left
    refine finish _ _ _ h5.le (by decide)
      (retained keep (le_of_not_gt h4) len (by decide +kernel)) ?_
    have hi : ((P S).card:ℝ) < 203671 := by exact_mod_cast h5
    have lo : (149028:ℝ) ≤ (P S).card := by exact_mod_cast le_of_not_gt h4
    unfold allowance; split_ifs <;> first | norm_num; done | linarith
  by_cases h6 : (P S).card < 558855
  · right; right; right; right; right; right; left
    refine finish _ _ _ h6.le (by decide)
      (retained keep (le_of_not_gt h5) len (by decide +kernel)) ?_
    have hi : ((P S).card:ℝ) < 558855 := by exact_mod_cast h6
    have lo : (203671:ℝ) ≤ (P S).card := by exact_mod_cast le_of_not_gt h5
    unfold allowance; split_ifs <;> first | norm_num; done | linarith
  · right; right; right; right; right; right; right
    refine finish _ _ _ ((card_le_univ _).trans sites.le) (by decide)
      (retained keep (le_of_not_gt h6) len (by decide +kernel)) ?_
    have lo : (558855:ℝ) ≤ (P S).card := by exact_mod_cast le_of_not_gt h6
    unfold allowance; split_ifs <;> first | norm_num; done | linarith

end
end Lvm6.Balanced.Adaptive.DensePrefix.Columns14
