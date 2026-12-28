import RS130Width

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem cost_mono {a b : ℕ} (h : a ≤ b) : widthCost a ≤ widthCost b := by
  unfold widthCost
  have ab : (a : ℝ) ≤ b := Nat.cast_le.mpr h
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ab 5)
    (pow_le_pow_left₀ (by positivity) (max_le_max ab le_rfl) 5) (by positivity) (by positivity)

/-- Retention depends on the lower endpoint of the width interval. -/
private theorem retained {w u s l N : ℕ}
    (h : ((2^75+1 : ℕ):ℝ) * widthCost w ≤ s * widthCost u)
    (start : l ≤ w) (stop : u ≤ 3284989)
    (check : N * 3284989^10 ≤ (2^75+1) * (l^5 * (max l (3*32774))^5)) :
    N ≤ s := by
  have cmp : (N:ℝ) * widthCost 3284989 ≤ ((2^75+1 : ℕ):ℝ) * widthCost l := by
    unfold widthCost
    rw [max_eq_left (by norm_num : 3*(32774:ℝ) ≤ 3284989), ← pow_add]
    exact_mod_cast check
  have final := cmp.trans ((mul_le_mul_of_nonneg_left (cost_mono start)
    (Nat.cast_nonneg _)).trans (h.trans (mul_le_mul_of_nonneg_left
      (cost_mono stop) (Nat.cast_nonneg _))))
  exact_mod_cast le_of_mul_le_mul_right final (by unfold widthCost; positivity)

variable {F I J B : Type} [Field F] [Fintype J]

def WidthWitness (embed : I ↪ F) (u : J → I) (W N e : Nat) : Prop :=
  ∃ P p, P.card ≤ W ∧ Witness embed u P p 32773 136000 N
    (((e:ℝ)/1000000) * (32774 : ℕ))

/-- Select once, then use the same sublist for every trial in the applicable cover. -/
theorem width_witness_of_marks [Fintype B] [Nonempty B]
    (embed : I ↪ F) (u : J → I) (support : Finset J) (inj : Set.InjOn u ↑support)
    (marks : B → Finset J) (valid : ∀ i, marks i ⊆ support)
    (size : ∀ i, (marks i).card = 136000)
    (overlap : ∀ i j, i ≠ j → (marks i ∩ marks j).card ≤ 32773)
    (shared : ∀ t, ∀ e : Fin t ↪ B, ∃ W : RSSpace F (Fin t) (32773+1), rsSeparate W ∧
        ∀ j i k, j ∈ marks (e i) → j ∈ marks (e k) →
          W ≤ LinearMap.ker (rsRow (32773+1) (embed (u j)) i k))
    (sites : Fintype.card J = 13631488) (labels : Fintype.card B = 2^75+1) :
    WidthWitness embed u 65548 89703 81951 ∨
    WidthWitness embed u 120000 2870524 81951 ∨
    WidthWitness embed u 13631488 159853790 38773 := by
  let w := fun i j => if j ∈ marks i then (1:ℝ) else 0
  let W := fun (S : Finset B) (j : J) => ∑ i ∈ S, w i j
  have full (S : Finset B) : ∑ j, W S j = 136000 * (S.card:ℝ) := by
    have mass (i) : ∑ j, w i j = (136000 : ℝ) := by
      unfold w
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,size]
      norm_num
    unfold W
    rw [sum_comm]
    simp only [mass,sum_const,nsmul_eq_mul,mul_comm]
  choose P inside reaches short sorted using fun S => sorted_prefix univ (W S)
    (32774 * S.card) (by rw [full]; gcongr; norm_num)
  have reach (S) : 32774 * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j := by
    rw [sum_comm]
    exact reaches S
  have unit (i : B) (j : J) : w i j ≤ 1 := by unfold w; split <;> simp
  obtain ⟨S,_,ne,keep,loss⟩ := selectWidth_marks univ univ_nonempty univ w P
    (fun i _ j _ => unit i j) (fun S _ => inside S) (fun S _ _ => reach S)
    (fun S _ _ Q hQ h => short S Q hQ (by rw [sum_comm] at h; exact h))
  rw [card_univ,labels] at keep
  have len : (P univ).card ≤ 3284989 := by
    apply prefix_length univ _ (W univ) (short univ) 3284989
      (by rw [card_univ,sites]; decide) _ (by rw [card_univ,sites]; decide)
    rw [full,← mul_assoc,← mul_assoc,card_univ,sites]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have ps : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
  have least : 32774 ≤ (P S).card := by
    have h : (32774:ℝ) ≤ (P S).card := by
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
    have ak : 32773+1 ≤ (136000:Nat) := by decide
    let raw := fun i : ↥S => marks i.val
    have freq : sublistFreq S marks = fun j => (markCount raw j : ℝ) / Fintype.card ↥S := by
      funext j
      rw [Fintype.card_coe,sublistFreq,← sum_attach S (fun i => if j ∈ marks i then (1:ℝ) else 0),
        ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    have mon := normalized_moments raw pos (by simpa using hn : N ≤ Fintype.card ↥S)
      (Nat.le_of_succ_le ak) (fun _ => size _) (fun i j h => overlap _ _ (mt Subtype.ext h))
    refine ⟨P S,sublistFreq S marks,hw,fun t => BandMarks.of_sublist embed u (P S) support inj marks
      valid (fun i => (size i).le) S hn (by simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, show (32773:ℝ)+1=32774 by norm_num] using clip) (shared t),by rw [freq]; exact mon.1,?_,
      by rw [freq]; exact mon.2,?_,?_⟩
    · unfold prefixFreq
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      unfold sublistFreq
      rw [← sum_div,le_div_iff₀ ps,sum_comm]
      norm_num only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (32773:ℝ)+1=32774 by norm_num]
      exact reach S
    · rw [freq]
      intro j
      have pb : (0 : ℝ) < Fintype.card ↥S := by rwa [Fintype.card_coe]
      exact ⟨by positivity, (div_le_one pb).mpr (Nat.cast_le.mpr (markCount_le raw j))⟩
    · intro i hi j hj
      exact div_le_div_of_nonneg_right (sorted S i hi j (mem_univ _) hj) ps.le
  by_cases wide : 120000 ≤ (P S).card
  · right; right
    refine finish _ _ _ ((card_le_univ _).trans sites.le) (by decide)
      (retained keep wide len (by decide +kernel)) ?_
    have h : (120000 : ℝ) ≤ (P S).card := by exact_mod_cast wide
    simp [allowance,not_lt.mpr h]
  have low : allowance (P S).card = ((81951:ℕ):ℝ)/1000000 := by
    have h : ((P S).card:ℝ) < 120000 := by exact_mod_cast lt_of_not_ge wide
    simp [allowance,h]
  by_cases mid : 65548 ≤ (P S).card
  · exact Or.inr (Or.inl (finish _ _ _ (le_of_not_ge wide) (by decide)
      (retained keep mid len (by decide +kernel)) low))
  · exact Or.inl (finish _ _ _ (le_of_not_ge mid) (by decide)
      (retained keep least len (by decide +kernel)) low)

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth1
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem cost_mono {a b : ℕ} (h : a ≤ b) : widthCost a ≤ widthCost b := by
  unfold widthCost
  have ab : (a : ℝ) ≤ b := Nat.cast_le.mpr h
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ab 5)
    (pow_le_pow_left₀ (by positivity) (max_le_max ab le_rfl) 2) (by positivity) (by positivity)

/-- Retention depends on the lower endpoint of the width interval. -/
private theorem retained {w u s l N : ℕ}
    (h : ((2^77+1 : ℕ):ℝ) * widthCost w ≤ s * widthCost u)
    (start : l ≤ w) (stop : u ≤ 982738)
    (check : N * 982738^7 ≤ (2^77+1) * (l^5 * (max l (5*2052))^2)) :
    N ≤ s := by
  have cmp : (N:ℝ) * widthCost 982738 ≤ ((2^77+1 : ℕ):ℝ) * widthCost l := by
    unfold widthCost
    rw [max_eq_left (by norm_num : 5*(2052:ℝ) ≤ 982738), ← pow_add]
    exact_mod_cast check
  have final := cmp.trans ((mul_le_mul_of_nonneg_left (cost_mono start)
    (Nat.cast_nonneg _)).trans (h.trans (mul_le_mul_of_nonneg_left
      (cost_mono stop) (Nat.cast_nonneg _))))
  exact_mod_cast le_of_mul_le_mul_right final (by unfold widthCost; positivity)

variable {F I J B : Type} [Field F] [Fintype J]

def WidthWitness (embed : I ↪ F) (u : J → I) (W N e : Nat) : Prop :=
  ∃ P p, P.card ≤ W ∧ Witness embed u P p 2051 10400 N
    (((e:ℝ)/1000000) * (2052 : ℕ))

/-- Select once, then use the same sublist for every trial in the applicable cover. -/
theorem width_witness_of_marks [Fintype B] [Nonempty B]
    (embed : I ↪ F) (u : J → I) (support : Finset J) (inj : Set.InjOn u ↑support)
    (marks : B → Finset J) (valid : ∀ i, marks i ⊆ support)
    (size : ∀ i, (marks i).card = 10400)
    (overlap : ∀ i j, i ≠ j → (marks i ∩ marks j).card ≤ 2051)
    (shared : ∀ t, ∀ e : Fin t ↪ B, ∃ W : RSSpace F (Fin t) (2051+1), rsSeparate W ∧
        ∀ j i k, j ∈ marks (e i) → j ∈ marks (e k) →
          W ≤ LinearMap.ker (rsRow (2051+1) (embed (u j)) i k))
    (sites : Fintype.card J = 4980736) (labels : Fintype.card B = 2^77+1) :
    WidthWitness embed u 5029 653772 82408 ∨
    WidthWitness embed u 12323 57802725 82408 ∨
    WidthWitness embed u 4980736 7366489248 57141 := by
  let w := fun i j => if j ∈ marks i then (1:ℝ) else 0
  let W := fun (S : Finset B) (j : J) => ∑ i ∈ S, w i j
  have full (S : Finset B) : ∑ j, W S j = 10400 * (S.card:ℝ) := by
    have mass (i) : ∑ j, w i j = (10400 : ℝ) := by
      unfold w
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,size]
      norm_num
    unfold W
    rw [sum_comm]
    simp only [mass,sum_const,nsmul_eq_mul,mul_comm]
  choose P inside reaches short sorted using fun S => sorted_prefix univ (W S)
    (2052 * S.card) (by rw [full]; gcongr; norm_num)
  have reach (S) : 2052 * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j := by
    rw [sum_comm]
    exact reaches S
  have unit (i : B) (j : J) : w i j ≤ 1 := by unfold w; split <;> simp
  obtain ⟨S,_,ne,keep,loss⟩ := selectWidth_marks univ univ_nonempty univ w P
    (fun i _ j _ => unit i j) (fun S _ => inside S) (fun S _ _ => reach S)
    (fun S _ _ Q hQ h => short S Q hQ (by rw [sum_comm] at h; exact h))
  rw [card_univ,labels] at keep
  have len : (P univ).card ≤ 982738 := by
    apply prefix_length univ _ (W univ) (short univ) 982738
      (by rw [card_univ,sites]; decide) _ (by rw [card_univ,sites]; decide)
    rw [full,← mul_assoc,← mul_assoc,card_univ,sites]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have ps : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
  have least : 2052 ≤ (P S).card := by
    have h : (2052:ℝ) ≤ (P S).card := by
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
    have ak : 2051+1 ≤ (10400:Nat) := by decide
    let raw := fun i : ↥S => marks i.val
    have freq : sublistFreq S marks = fun j => (markCount raw j : ℝ) / Fintype.card ↥S := by
      funext j
      rw [Fintype.card_coe,sublistFreq,← sum_attach S (fun i => if j ∈ marks i then (1:ℝ) else 0),
        ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    have mon := normalized_moments raw pos (by simpa using hn : N ≤ Fintype.card ↥S)
      (Nat.le_of_succ_le ak) (fun _ => size _) (fun i j h => overlap _ _ (mt Subtype.ext h))
    refine ⟨P S,sublistFreq S marks,hw,fun t => BandMarks.of_sublist embed u (P S) support inj marks
      valid (fun i => (size i).le) S hn (by simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, show (2051:ℝ)+1=2052 by norm_num] using clip) (shared t),by rw [freq]; exact mon.1,?_,
      by rw [freq]; exact mon.2,?_,?_⟩
    · unfold prefixFreq
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      unfold sublistFreq
      rw [← sum_div,le_div_iff₀ ps,sum_comm]
      norm_num only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (2051:ℝ)+1=2052 by norm_num]
      exact reach S
    · rw [freq]
      intro j
      have pb : (0 : ℝ) < Fintype.card ↥S := by rwa [Fintype.card_coe]
      exact ⟨by positivity, (div_le_one pb).mpr (Nat.cast_le.mpr (markCount_le raw j))⟩
    · intro i hi j hj
      exact div_le_div_of_nonneg_right (sorted S i hi j (mem_univ _) hj) ps.le
  by_cases wide : 12323 ≤ (P S).card
  · right; right
    refine finish _ _ _ ((card_le_univ _).trans sites.le) (by decide)
      (retained keep wide len (by decide +kernel)) ?_
    have h : (12323 : ℝ) ≤ (P S).card := by exact_mod_cast wide
    simp [allowance,not_lt.mpr h]
  have low : allowance (P S).card = ((82408:ℕ):ℝ)/1000000 := by
    have h : ((P S).card:ℝ) < 12323 := by exact_mod_cast lt_of_not_ge wide
    simp [allowance,h]
  by_cases mid : 5029 ≤ (P S).card
  · exact Or.inr (Or.inl (finish _ _ _ (le_of_not_ge wide) (by decide)
      (retained keep mid len (by decide +kernel)) low))
  · exact Or.inl (finish _ _ _ (le_of_not_ge mid) (by decide)
      (retained keep least len (by decide +kernel)) low)

end
end Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth1

namespace Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth2
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem cost_mono {a b : ℕ} (h : a ≤ b) : widthCost a ≤ widthCost b := by
  unfold widthCost
  have ab : (a : ℝ) ≤ b := Nat.cast_le.mpr h
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ab 4)
    (pow_le_pow_left₀ (by positivity) (max_le_max ab le_rfl) 1) (by positivity) (by positivity)

/-- Retention depends on the lower endpoint of the width interval. -/
private theorem retained {w u s l N : ℕ}
    (h : ((2^76+1 : ℕ):ℝ) * widthCost w ≤ s * widthCost u)
    (start : l ≤ w) (stop : u ≤ 481112)
    (check : N * 481112^5 ≤ (2^76+1) * (l^4 * (max l (2*132))^1)) :
    N ≤ s := by
  have cmp : (N:ℝ) * widthCost 481112 ≤ ((2^76+1 : ℕ):ℝ) * widthCost l := by
    unfold widthCost
    rw [max_eq_left (by norm_num : 2*(132:ℝ) ≤ 481112), ← pow_add]
    exact_mod_cast check
  have final := cmp.trans ((mul_le_mul_of_nonneg_left (cost_mono start)
    (Nat.cast_nonneg _)).trans (h.trans (mul_le_mul_of_nonneg_left
      (cost_mono stop) (Nat.cast_nonneg _))))
  exact_mod_cast le_of_mul_le_mul_right final (by unfold widthCost; positivity)

variable {F I J B : Type} [Field F] [Fintype J]

def WidthWitness (embed : I ↪ F) (u : J → I) (W N e : Nat) : Prop :=
  ∃ P p, P.card ≤ W ∧ Witness embed u P p 131 935 N
    (((e:ℝ)/1000000) * (132 : ℕ))

/-- Select once, then use the same sublist for every trial in the applicable cover. -/
theorem width_witness_of_marks [Fintype B] [Nonempty B]
    (embed : I ↪ F) (u : J → I) (support : Finset J) (inj : Set.InjOn u ↑support)
    (marks : B → Finset J) (valid : ∀ i, marks i ⊆ support)
    (size : ∀ i, (marks i).card = 935)
    (overlap : ∀ i j, i ≠ j → (marks i ∩ marks j).card ≤ 131)
    (shared : ∀ t, ∀ e : Fin t ↪ B, ∃ W : RSSpace F (Fin t) (131+1), rsSeparate W ∧
        ∀ j i k, j ∈ marks (e i) → j ∈ marks (e k) →
          W ≤ LinearMap.ker (rsRow (131+1) (embed (u j)) i k))
    (sites : Fintype.card J = 3407872) (labels : Fintype.card B = 2^76+1) :
    WidthWitness embed u 211 234935 113045 ∨
    WidthWitness embed u 335 1533848 113045 ∨
    WidthWitness embed u 3407872 12367239 89496 := by
  let w := fun i j => if j ∈ marks i then (1:ℝ) else 0
  let W := fun (S : Finset B) (j : J) => ∑ i ∈ S, w i j
  have full (S : Finset B) : ∑ j, W S j = 935 * (S.card:ℝ) := by
    have mass (i) : ∑ j, w i j = (935 : ℝ) := by
      unfold w
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,size]
      norm_num
    unfold W
    rw [sum_comm]
    simp only [mass,sum_const,nsmul_eq_mul,mul_comm]
  choose P inside reaches short sorted using fun S => sorted_prefix univ (W S)
    (132 * S.card) (by rw [full]; gcongr; norm_num)
  have reach (S) : 132 * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j := by
    rw [sum_comm]
    exact reaches S
  have unit (i : B) (j : J) : w i j ≤ 1 := by unfold w; split <;> simp
  obtain ⟨S,_,ne,keep,loss⟩ := selectWidth_marks univ univ_nonempty univ w P
    (fun i _ j _ => unit i j) (fun S _ => inside S) (fun S _ _ => reach S)
    (fun S _ _ Q hQ h => short S Q hQ (by rw [sum_comm] at h; exact h))
  rw [card_univ,labels] at keep
  have len : (P univ).card ≤ 481112 := by
    apply prefix_length univ _ (W univ) (short univ) 481112
      (by rw [card_univ,sites]; decide) _ (by rw [card_univ,sites]; decide)
    rw [full,← mul_assoc,← mul_assoc,card_univ,sites]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have ps : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
  have least : 132 ≤ (P S).card := by
    have h : (132:ℝ) ≤ (P S).card := by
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
    have ak : 131+1 ≤ (935:Nat) := by decide
    let raw := fun i : ↥S => marks i.val
    have freq : sublistFreq S marks = fun j => (markCount raw j : ℝ) / Fintype.card ↥S := by
      funext j
      rw [Fintype.card_coe,sublistFreq,← sum_attach S (fun i => if j ∈ marks i then (1:ℝ) else 0),
        ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    have mon := normalized_moments raw pos (by simpa using hn : N ≤ Fintype.card ↥S)
      (Nat.le_of_succ_le ak) (fun _ => size _) (fun i j h => overlap _ _ (mt Subtype.ext h))
    refine ⟨P S,sublistFreq S marks,hw,fun t => BandMarks.of_sublist embed u (P S) support inj marks
      valid (fun i => (size i).le) S hn (by simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, show (131:ℝ)+1=132 by norm_num] using clip) (shared t),by rw [freq]; exact mon.1,?_,
      by rw [freq]; exact mon.2,?_,?_⟩
    · unfold prefixFreq
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      unfold sublistFreq
      rw [← sum_div,le_div_iff₀ ps,sum_comm]
      norm_num only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (131:ℝ)+1=132 by norm_num]
      exact reach S
    · rw [freq]
      intro j
      have pb : (0 : ℝ) < Fintype.card ↥S := by rwa [Fintype.card_coe]
      exact ⟨by positivity, (div_le_one pb).mpr (Nat.cast_le.mpr (markCount_le raw j))⟩
    · intro i hi j hj
      exact div_le_div_of_nonneg_right (sorted S i hi j (mem_univ _) hj) ps.le
  by_cases wide : 335 ≤ (P S).card
  · right; right
    refine finish _ _ _ ((card_le_univ _).trans sites.le) (by decide)
      (retained keep wide len (by decide +kernel)) ?_
    have h : (335 : ℝ) ≤ (P S).card := by exact_mod_cast wide
    simp [allowance,not_lt.mpr h]
  have low : allowance (P S).card = ((113045:ℕ):ℝ)/1000000 := by
    have h : ((P S).card:ℝ) < 335 := by exact_mod_cast lt_of_not_ge wide
    simp [allowance,h]
  by_cases mid : 211 ≤ (P S).card
  · exact Or.inr (Or.inl (finish _ _ _ (le_of_not_ge wide) (by decide)
      (retained keep mid len (by decide +kernel)) low))
  · exact Or.inl (finish _ _ _ (le_of_not_ge mid) (by decide)
      (retained keep least len (by decide +kernel)) low)

end
end Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth2
