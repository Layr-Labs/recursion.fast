import PackedMixture

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def widthCost (w : ℝ) := w^5 * (max w (3*32774))^5
def allowance (w : ℝ) : ℝ := if w < 120000 then 81951/1000000 else 38773/1000000

private theorem cost_pos {w : ℝ} (h : 0 < w) : 0 < widthCost w := by
  unfold widthCost
  positivity

private theorem width_factor {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hle : v/w ≤ 1) :
    (32774 * (1 - v/w) + 1) * widthCost v ≤
      v/w * (allowance w * 32774) * widthCost w := by
  let x := v/w
  have hx : 0 < x := div_pos hv hw
  have eq : v = x*w := (div_mul_cancel₀ _ hw.ne').symm
  have le : v ≤ w := by simpa using (div_le_iff₀ hw).mp hle
  have low := clip_factor 4 (by decide) (k := 32774) (ε := 81951/1000000)
    (by norm_num) hx hle (by norm_num)
  have high := clip_factor 9 (by decide) (k := 32774) (ε := 38773/1000000)
    (by norm_num) hx hle (by norm_num)
  have step : (32774*(1-x)+1)*widthCost v ≤
      x*(81951/1000000*32774)*w^5*(max v (3*32774))^5 := by
    unfold widthCost
    calc
      _ = (x^4*(32774*(1-x)+1)) * (x*w^5*(max v (3*32774))^5) := by
          rw [eq]; ring
      _ ≤ _ := by
          convert mul_le_mul_of_nonneg_right low
            (show 0 ≤ x*w^5*(max v (3*32774))^5 by positivity) using 1
          ring
  change (32774*(1-x)+1)*widthCost v ≤ x*(allowance w*32774)*widthCost w
  unfold allowance
  split_ifs with h
  · refine step.trans ?_
    unfold widthCost
    rw [← mul_assoc _ (w^5) ((max w (3*32774))^5)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (max_le_max le (le_refl (3*(32774:ℝ)))) 5) (by positivity)
  have big : 3*(32774:ℝ) ≤ w := by linarith
  by_cases hv' : 3*(32774:ℝ) ≤ v
  · unfold widthCost
    rw [max_eq_left hv', max_eq_left big, eq]
    convert mul_le_mul_of_nonneg_right high (show 0 ≤ x*w^10 by positivity) using 1 <;> ring
  · refine step.trans ?_
    unfold widthCost
    rw [max_eq_right (le_of_not_ge hv'), max_eq_left big]
    have bound : 81951/1000000*(3*(32774:ℝ))^5 ≤ 38773/1000000*w^5 := by
      have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 120000) (le_of_not_gt h) 5
      linarith only [z]
    convert mul_le_mul_of_nonneg_left bound (show 0 ≤ x*32774*w^5 by positivity) using 1 <;> ring

variable {A : Type*}
theorem selectWidth (U : Finset A) (hu : U.Nonempty)
    (m : Finset A → ℝ) (X : Finset A → A → ℝ)
    (size : ∀ S ⊆ U, S.Nonempty → (32774 : ℝ) ≤ m S)
    (width : ∀ S ⊆ U, ∀ i ∈ S, X S i ≤ m S)
    (average : ∀ S ⊆ U, ∀ T ⊆ S, T.Nonempty → (∀ i ∈ T, (32774 : ℝ) < X S i) →
      (m T - 1) * (∑ i ∈ T, X S i) ≤ m S * (32774 : ℝ) * (T.card : ℝ)) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (m S) ≤ (S.card : ℝ) * widthCost (m U) ∧
      (∑ i ∈ S, max (X S i - (32774 : ℝ)) 0) ≤ allowance (m S) * (32774 : ℝ) * (S.card : ℝ) := by
  have hk : (0:ℝ) < 32774 := by norm_num
  let family := U.powerset.filter fun S => S.Nonempty
  have full : U ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hu⟩
  obtain ⟨S,hs,best⟩ := exists_max_image family
    (fun S => (S.card : ℝ) / widthCost (m S)) ⟨U,full⟩
  obtain ⟨sub,ne⟩ := mem_filter.mp hs
  have su := mem_powerset.mp sub
  have ms := hk.trans_le (size S su ne)
  have mu := hk.trans_le (size U (Subset.rfl) hu)
  refine ⟨S,su,ne,?_,?_⟩
  · exact (div_le_div_iff₀ (cost_pos mu) (cost_pos ms)).mp (best U full)
  let ε := allowance (m S)
  rw [excess_eq]
  let T := S.filter fun i => (32774 : ℝ) < X S i
  have ts : T ⊆ S := filter_subset _ _
  have small : 1 ≤ allowance (m S) * (32774 : ℝ) := by
    unfold allowance
    split <;> norm_num
  by_cases nt : T.Nonempty
  · have tu := ts.trans su
    have mt := hk.trans_le (size T tu nt)
    have mem : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr tu,nt⟩
    let x := m T / m S
    have hx : 0 < x := div_pos mt ms
    have xm : m S * x = m T := mul_div_cancel₀ _ ms.ne'
    have pot := (div_le_div_iff₀ (cost_pos mt) (cost_pos ms)).mp (best T mem)
    have upper : (∑ i ∈ T, X S i) ≤ (T.card : ℝ) * m S := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := T) (fun i hi => width S su i (ts hi)))
    have av := average S su T ts nt (fun i hi => (mem_filter.mp hi).2)
    have loss : x * ((∑ i ∈ T, X S i) - (T.card : ℝ) * (32774 : ℝ)) ≤
        ((32774 : ℝ) * (1 - x) + 1) * T.card := by
      apply le_of_mul_le_mul_left _ ms
      rw [← mul_assoc, xm]
      have eq := congrArg (fun z : ℝ => z * (32774 : ℝ) * T.card) xm
      linarith only [av,upper,eq]
    apply le_of_mul_le_mul_left _ hx
    refine loss.trans ?_
    by_cases h1 : x ≤ 1
    · have hpos : 0 ≤ (32774 : ℝ) * (1 - x) + 1 := by
        exact add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h1)) zero_le_one
      apply le_of_mul_le_mul_right _ (cost_pos ms)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left pot hpos).trans ?_
      have z := mul_le_mul_of_nonneg_right (width_factor ms mt h1) (Nat.cast_nonneg S.card)
      change ((32774 : ℝ) * (1-x) + 1) * widthCost (m T) * (S.card : ℝ) ≤
        x * (ε*(32774 : ℝ)) * widthCost (m S) * (S.card : ℝ) at z
      linarith only [z]
    · have h2 : (32774 : ℝ) * (1 - x) + 1 ≤ 1 := by
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hk.le
          (sub_nonpos.mpr (le_of_not_ge h1)))
      have le : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card ts)
      have hr : 1 ≤ x * (ε * (32774 : ℝ)) := one_le_mul_of_one_le_of_one_le (le_of_not_ge h1) small
      rw [← mul_assoc x]
      exact mul_le_mul (h2.trans hr) le (Nat.cast_nonneg _) (zero_le_one.trans hr)
  · have empty := not_nonempty_iff_eq_empty.mp nt
    change (∑ i ∈ T, X S i) - (T.card : ℝ) * (32774 : ℝ) ≤ _
    rw [empty, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact mul_nonneg (zero_le_one.trans small) (Nat.cast_nonneg _)

theorem selectWidth_marks {I : Type*} (U : Finset A) (hu : U.Nonempty) (D : Finset I)
    (w : A → I → ℝ) (P : Finset A → Finset I)
    (unit : ∀ i ∈ U, ∀ j ∈ D, w i j ≤ 1)
    (inside : ∀ S ⊆ U, P S ⊆ D)
    (reaches : ∀ S ⊆ U, S.Nonempty →
      (32774 : ℝ) * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j)
    (shortest : ∀ S ⊆ U, S.Nonempty → ∀ Q ⊆ D,
      (32774 : ℝ) * (S.card : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ Q, w i j) → (P S).card ≤ Q.card) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (P S).card ≤ (S.card : ℝ) * widthCost (P U).card ∧
      (∑ i ∈ S, max ((∑ j ∈ P S, w i j) - (32774 : ℝ)) 0) ≤ allowance (P S).card * (32774 : ℝ) * (S.card : ℝ) := by
  have hk : (0:ℝ) < 32774 := by norm_num
  have width (S : Finset A) (su : S ⊆ U) (i : A) (hi : i ∈ S) :
      (∑ j ∈ P S, w i j) ≤ ((P S).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := P S) (fun j hj => unit i (su hi) j (inside S su hj))
  have size (S : Finset A) (su : S ⊆ U) (ne : S.Nonempty) :
      (32774 : ℝ) ≤ ((P S).card : ℝ) := by
    have cs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
    apply le_of_mul_le_mul_right _ cs
    refine (reaches S su ne).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (width S su)
  refine selectWidth U hu (fun S => ((P S).card : ℝ))
    (fun S i => ∑ j ∈ P S, w i j) size width ?_
  intro S su T ts nt heavy
  have tu := ts.trans su
  have len : (P T).card ≤ (P S).card := by
    apply shortest T tu nt (P S) (inside S su)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := T) (fun i hi => (heavy i hi).le))
  have pos : 0 < (P T).card := by exact_mod_cast hk.trans_le (size T tu nt)
  have short := subset_average (fun j => ∑ i ∈ T, w i j) (P S) ((P T).card - 1)
    ((32774 : ℝ) * (T.card : ℝ)) (mul_nonneg hk.le (Nat.cast_nonneg _)) (by omega)
  have bound : ∀ Q ⊆ P S, Q.card = (P T).card - 1 →
      (∑ j ∈ Q, ∑ i ∈ T, w i j) ≤ (32774 : ℝ) * (T.card : ℝ) := by
    intro Q sub lenQ
    rw [sum_comm]
    by_contra! h
    have hlen := shortest T tu nt Q (sub.trans (inside S su)) h.le
    omega
  have ans := short bound
  rw [Nat.cast_sub (by omega : 1 ≤ (P T).card),Nat.cast_one,sum_comm,← mul_assoc] at ans
  exact ans

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth1
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def widthCost (w : ℝ) := w^5 * (max w (5*2052))^2
def allowance (w : ℝ) : ℝ := if w < 12323 then 82408/1000000 else 57141/1000000

private theorem cost_pos {w : ℝ} (h : 0 < w) : 0 < widthCost w := by
  unfold widthCost
  positivity

private theorem width_factor {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hle : v/w ≤ 1) :
    (2052 * (1 - v/w) + 1) * widthCost v ≤
      v/w * (allowance w * 2052) * widthCost w := by
  let x := v/w
  have hx : 0 < x := div_pos hv hw
  have eq : v = x*w := (div_mul_cancel₀ _ hw.ne').symm
  have le : v ≤ w := by simpa using (div_le_iff₀ hw).mp hle
  have low := clip_factor 4 (by decide) (k := 2052) (ε := 82408/1000000)
    (by norm_num) hx hle (by norm_num)
  have high := clip_factor 6 (by decide) (k := 2052) (ε := 57141/1000000)
    (by norm_num) hx hle (by norm_num)
  have step : (2052*(1-x)+1)*widthCost v ≤
      x*(82408/1000000*2052)*w^5*(max v (5*2052))^2 := by
    unfold widthCost
    calc
      _ = (x^4*(2052*(1-x)+1)) * (x*w^5*(max v (5*2052))^2) := by
          rw [eq]; ring
      _ ≤ _ := by
          convert mul_le_mul_of_nonneg_right low
            (show 0 ≤ x*w^5*(max v (5*2052))^2 by positivity) using 1
          ring
  change (2052*(1-x)+1)*widthCost v ≤ x*(allowance w*2052)*widthCost w
  unfold allowance
  split_ifs with h
  · refine step.trans ?_
    unfold widthCost
    rw [← mul_assoc _ (w^5) ((max w (5*2052))^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (max_le_max le (le_refl (5*(2052:ℝ)))) 2) (by positivity)
  have big : 5*(2052:ℝ) ≤ w := by linarith
  by_cases hv' : 5*(2052:ℝ) ≤ v
  · unfold widthCost
    rw [max_eq_left hv', max_eq_left big, eq]
    convert mul_le_mul_of_nonneg_right high (show 0 ≤ x*w^7 by positivity) using 1 <;> ring
  · refine step.trans ?_
    unfold widthCost
    rw [max_eq_right (le_of_not_ge hv'), max_eq_left big]
    have bound : 82408/1000000*(5*(2052:ℝ))^2 ≤ 57141/1000000*w^2 := by
      have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12323) (le_of_not_gt h) 2
      linarith only [z]
    convert mul_le_mul_of_nonneg_left bound (show 0 ≤ x*2052*w^5 by positivity) using 1 <;> ring

variable {A : Type*}
theorem selectWidth (U : Finset A) (hu : U.Nonempty)
    (m : Finset A → ℝ) (X : Finset A → A → ℝ)
    (size : ∀ S ⊆ U, S.Nonempty → (2052 : ℝ) ≤ m S)
    (width : ∀ S ⊆ U, ∀ i ∈ S, X S i ≤ m S)
    (average : ∀ S ⊆ U, ∀ T ⊆ S, T.Nonempty → (∀ i ∈ T, (2052 : ℝ) < X S i) →
      (m T - 1) * (∑ i ∈ T, X S i) ≤ m S * (2052 : ℝ) * (T.card : ℝ)) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (m S) ≤ (S.card : ℝ) * widthCost (m U) ∧
      (∑ i ∈ S, max (X S i - (2052 : ℝ)) 0) ≤ allowance (m S) * (2052 : ℝ) * (S.card : ℝ) := by
  have hk : (0:ℝ) < 2052 := by norm_num
  let family := U.powerset.filter fun S => S.Nonempty
  have full : U ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hu⟩
  obtain ⟨S,hs,best⟩ := exists_max_image family
    (fun S => (S.card : ℝ) / widthCost (m S)) ⟨U,full⟩
  obtain ⟨sub,ne⟩ := mem_filter.mp hs
  have su := mem_powerset.mp sub
  have ms := hk.trans_le (size S su ne)
  have mu := hk.trans_le (size U (Subset.rfl) hu)
  refine ⟨S,su,ne,?_,?_⟩
  · exact (div_le_div_iff₀ (cost_pos mu) (cost_pos ms)).mp (best U full)
  let ε := allowance (m S)
  rw [excess_eq]
  let T := S.filter fun i => (2052 : ℝ) < X S i
  have ts : T ⊆ S := filter_subset _ _
  have small : 1 ≤ allowance (m S) * (2052 : ℝ) := by
    unfold allowance
    split <;> norm_num
  by_cases nt : T.Nonempty
  · have tu := ts.trans su
    have mt := hk.trans_le (size T tu nt)
    have mem : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr tu,nt⟩
    let x := m T / m S
    have hx : 0 < x := div_pos mt ms
    have xm : m S * x = m T := mul_div_cancel₀ _ ms.ne'
    have pot := (div_le_div_iff₀ (cost_pos mt) (cost_pos ms)).mp (best T mem)
    have upper : (∑ i ∈ T, X S i) ≤ (T.card : ℝ) * m S := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := T) (fun i hi => width S su i (ts hi)))
    have av := average S su T ts nt (fun i hi => (mem_filter.mp hi).2)
    have loss : x * ((∑ i ∈ T, X S i) - (T.card : ℝ) * (2052 : ℝ)) ≤
        ((2052 : ℝ) * (1 - x) + 1) * T.card := by
      apply le_of_mul_le_mul_left _ ms
      rw [← mul_assoc, xm]
      have eq := congrArg (fun z : ℝ => z * (2052 : ℝ) * T.card) xm
      linarith only [av,upper,eq]
    apply le_of_mul_le_mul_left _ hx
    refine loss.trans ?_
    by_cases h1 : x ≤ 1
    · have hpos : 0 ≤ (2052 : ℝ) * (1 - x) + 1 := by
        exact add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h1)) zero_le_one
      apply le_of_mul_le_mul_right _ (cost_pos ms)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left pot hpos).trans ?_
      have z := mul_le_mul_of_nonneg_right (width_factor ms mt h1) (Nat.cast_nonneg S.card)
      change ((2052 : ℝ) * (1-x) + 1) * widthCost (m T) * (S.card : ℝ) ≤
        x * (ε*(2052 : ℝ)) * widthCost (m S) * (S.card : ℝ) at z
      linarith only [z]
    · have h2 : (2052 : ℝ) * (1 - x) + 1 ≤ 1 := by
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hk.le
          (sub_nonpos.mpr (le_of_not_ge h1)))
      have le : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card ts)
      have hr : 1 ≤ x * (ε * (2052 : ℝ)) := one_le_mul_of_one_le_of_one_le (le_of_not_ge h1) small
      rw [← mul_assoc x]
      exact mul_le_mul (h2.trans hr) le (Nat.cast_nonneg _) (zero_le_one.trans hr)
  · have empty := not_nonempty_iff_eq_empty.mp nt
    change (∑ i ∈ T, X S i) - (T.card : ℝ) * (2052 : ℝ) ≤ _
    rw [empty, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact mul_nonneg (zero_le_one.trans small) (Nat.cast_nonneg _)

theorem selectWidth_marks {I : Type*} (U : Finset A) (hu : U.Nonempty) (D : Finset I)
    (w : A → I → ℝ) (P : Finset A → Finset I)
    (unit : ∀ i ∈ U, ∀ j ∈ D, w i j ≤ 1)
    (inside : ∀ S ⊆ U, P S ⊆ D)
    (reaches : ∀ S ⊆ U, S.Nonempty →
      (2052 : ℝ) * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j)
    (shortest : ∀ S ⊆ U, S.Nonempty → ∀ Q ⊆ D,
      (2052 : ℝ) * (S.card : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ Q, w i j) → (P S).card ≤ Q.card) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (P S).card ≤ (S.card : ℝ) * widthCost (P U).card ∧
      (∑ i ∈ S, max ((∑ j ∈ P S, w i j) - (2052 : ℝ)) 0) ≤ allowance (P S).card * (2052 : ℝ) * (S.card : ℝ) := by
  have hk : (0:ℝ) < 2052 := by norm_num
  have width (S : Finset A) (su : S ⊆ U) (i : A) (hi : i ∈ S) :
      (∑ j ∈ P S, w i j) ≤ ((P S).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := P S) (fun j hj => unit i (su hi) j (inside S su hj))
  have size (S : Finset A) (su : S ⊆ U) (ne : S.Nonempty) :
      (2052 : ℝ) ≤ ((P S).card : ℝ) := by
    have cs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
    apply le_of_mul_le_mul_right _ cs
    refine (reaches S su ne).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (width S su)
  refine selectWidth U hu (fun S => ((P S).card : ℝ))
    (fun S i => ∑ j ∈ P S, w i j) size width ?_
  intro S su T ts nt heavy
  have tu := ts.trans su
  have len : (P T).card ≤ (P S).card := by
    apply shortest T tu nt (P S) (inside S su)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := T) (fun i hi => (heavy i hi).le))
  have pos : 0 < (P T).card := by exact_mod_cast hk.trans_le (size T tu nt)
  have short := subset_average (fun j => ∑ i ∈ T, w i j) (P S) ((P T).card - 1)
    ((2052 : ℝ) * (T.card : ℝ)) (mul_nonneg hk.le (Nat.cast_nonneg _)) (by omega)
  have bound : ∀ Q ⊆ P S, Q.card = (P T).card - 1 →
      (∑ j ∈ Q, ∑ i ∈ T, w i j) ≤ (2052 : ℝ) * (T.card : ℝ) := by
    intro Q sub lenQ
    rw [sum_comm]
    by_contra! h
    have hlen := shortest T tu nt Q (sub.trans (inside S su)) h.le
    omega
  have ans := short bound
  rw [Nat.cast_sub (by omega : 1 ≤ (P T).card),Nat.cast_one,sum_comm,← mul_assoc] at ans
  exact ans

end
end Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth1

namespace Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth2
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def widthCost (w : ℝ) := w^4 * (max w (2*132))^1
def allowance (w : ℝ) : ℝ := if w < 335 then 113045/1000000 else 89496/1000000

private theorem cost_pos {w : ℝ} (h : 0 < w) : 0 < widthCost w := by
  unfold widthCost
  positivity

private theorem width_factor {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hle : v/w ≤ 1) :
    (132 * (1 - v/w) + 1) * widthCost v ≤
      v/w * (allowance w * 132) * widthCost w := by
  let x := v/w
  have hx : 0 < x := div_pos hv hw
  have eq : v = x*w := (div_mul_cancel₀ _ hw.ne').symm
  have le : v ≤ w := by simpa using (div_le_iff₀ hw).mp hle
  have low := clip_factor 3 (by decide) (k := 132) (ε := 113045/1000000)
    (by norm_num) hx hle (by norm_num)
  have high := clip_factor 4 (by decide) (k := 132) (ε := 89496/1000000)
    (by norm_num) hx hle (by norm_num)
  have step : (132*(1-x)+1)*widthCost v ≤
      x*(113045/1000000*132)*w^4*(max v (2*132))^1 := by
    unfold widthCost
    calc
      _ = (x^3*(132*(1-x)+1)) * (x*w^4*(max v (2*132))^1) := by
          rw [eq]; ring
      _ ≤ _ := by
          convert mul_le_mul_of_nonneg_right low
            (show 0 ≤ x*w^4*(max v (2*132))^1 by positivity) using 1
          ring
  change (132*(1-x)+1)*widthCost v ≤ x*(allowance w*132)*widthCost w
  unfold allowance
  split_ifs with h
  · refine step.trans ?_
    unfold widthCost
    rw [← mul_assoc _ (w^4) ((max w (2*132))^1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (max_le_max le (le_refl (2*(132:ℝ)))) 1) (by positivity)
  have big : 2*(132:ℝ) ≤ w := by linarith
  by_cases hv' : 2*(132:ℝ) ≤ v
  · unfold widthCost
    rw [max_eq_left hv', max_eq_left big, eq]
    convert mul_le_mul_of_nonneg_right high (show 0 ≤ x*w^5 by positivity) using 1 <;> ring
  · refine step.trans ?_
    unfold widthCost
    rw [max_eq_right (le_of_not_ge hv'), max_eq_left big]
    have bound : 113045/1000000*(2*(132:ℝ))^1 ≤ 89496/1000000*w^1 := by
      have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 335) (le_of_not_gt h) 1
      linarith only [z]
    convert mul_le_mul_of_nonneg_left bound (show 0 ≤ x*132*w^4 by positivity) using 1 <;> ring

variable {A : Type*}
theorem selectWidth (U : Finset A) (hu : U.Nonempty)
    (m : Finset A → ℝ) (X : Finset A → A → ℝ)
    (size : ∀ S ⊆ U, S.Nonempty → (132 : ℝ) ≤ m S)
    (width : ∀ S ⊆ U, ∀ i ∈ S, X S i ≤ m S)
    (average : ∀ S ⊆ U, ∀ T ⊆ S, T.Nonempty → (∀ i ∈ T, (132 : ℝ) < X S i) →
      (m T - 1) * (∑ i ∈ T, X S i) ≤ m S * (132 : ℝ) * (T.card : ℝ)) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (m S) ≤ (S.card : ℝ) * widthCost (m U) ∧
      (∑ i ∈ S, max (X S i - (132 : ℝ)) 0) ≤ allowance (m S) * (132 : ℝ) * (S.card : ℝ) := by
  have hk : (0:ℝ) < 132 := by norm_num
  let family := U.powerset.filter fun S => S.Nonempty
  have full : U ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hu⟩
  obtain ⟨S,hs,best⟩ := exists_max_image family
    (fun S => (S.card : ℝ) / widthCost (m S)) ⟨U,full⟩
  obtain ⟨sub,ne⟩ := mem_filter.mp hs
  have su := mem_powerset.mp sub
  have ms := hk.trans_le (size S su ne)
  have mu := hk.trans_le (size U (Subset.rfl) hu)
  refine ⟨S,su,ne,?_,?_⟩
  · exact (div_le_div_iff₀ (cost_pos mu) (cost_pos ms)).mp (best U full)
  let ε := allowance (m S)
  rw [excess_eq]
  let T := S.filter fun i => (132 : ℝ) < X S i
  have ts : T ⊆ S := filter_subset _ _
  have small : 1 ≤ allowance (m S) * (132 : ℝ) := by
    unfold allowance
    split <;> norm_num
  by_cases nt : T.Nonempty
  · have tu := ts.trans su
    have mt := hk.trans_le (size T tu nt)
    have mem : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr tu,nt⟩
    let x := m T / m S
    have hx : 0 < x := div_pos mt ms
    have xm : m S * x = m T := mul_div_cancel₀ _ ms.ne'
    have pot := (div_le_div_iff₀ (cost_pos mt) (cost_pos ms)).mp (best T mem)
    have upper : (∑ i ∈ T, X S i) ≤ (T.card : ℝ) * m S := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := T) (fun i hi => width S su i (ts hi)))
    have av := average S su T ts nt (fun i hi => (mem_filter.mp hi).2)
    have loss : x * ((∑ i ∈ T, X S i) - (T.card : ℝ) * (132 : ℝ)) ≤
        ((132 : ℝ) * (1 - x) + 1) * T.card := by
      apply le_of_mul_le_mul_left _ ms
      rw [← mul_assoc, xm]
      have eq := congrArg (fun z : ℝ => z * (132 : ℝ) * T.card) xm
      linarith only [av,upper,eq]
    apply le_of_mul_le_mul_left _ hx
    refine loss.trans ?_
    by_cases h1 : x ≤ 1
    · have hpos : 0 ≤ (132 : ℝ) * (1 - x) + 1 := by
        exact add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h1)) zero_le_one
      apply le_of_mul_le_mul_right _ (cost_pos ms)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left pot hpos).trans ?_
      have z := mul_le_mul_of_nonneg_right (width_factor ms mt h1) (Nat.cast_nonneg S.card)
      change ((132 : ℝ) * (1-x) + 1) * widthCost (m T) * (S.card : ℝ) ≤
        x * (ε*(132 : ℝ)) * widthCost (m S) * (S.card : ℝ) at z
      linarith only [z]
    · have h2 : (132 : ℝ) * (1 - x) + 1 ≤ 1 := by
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hk.le
          (sub_nonpos.mpr (le_of_not_ge h1)))
      have le : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card ts)
      have hr : 1 ≤ x * (ε * (132 : ℝ)) := one_le_mul_of_one_le_of_one_le (le_of_not_ge h1) small
      rw [← mul_assoc x]
      exact mul_le_mul (h2.trans hr) le (Nat.cast_nonneg _) (zero_le_one.trans hr)
  · have empty := not_nonempty_iff_eq_empty.mp nt
    change (∑ i ∈ T, X S i) - (T.card : ℝ) * (132 : ℝ) ≤ _
    rw [empty, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact mul_nonneg (zero_le_one.trans small) (Nat.cast_nonneg _)

theorem selectWidth_marks {I : Type*} (U : Finset A) (hu : U.Nonempty) (D : Finset I)
    (w : A → I → ℝ) (P : Finset A → Finset I)
    (unit : ∀ i ∈ U, ∀ j ∈ D, w i j ≤ 1)
    (inside : ∀ S ⊆ U, P S ⊆ D)
    (reaches : ∀ S ⊆ U, S.Nonempty →
      (132 : ℝ) * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j)
    (shortest : ∀ S ⊆ U, S.Nonempty → ∀ Q ⊆ D,
      (132 : ℝ) * (S.card : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ Q, w i j) → (P S).card ≤ Q.card) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (P S).card ≤ (S.card : ℝ) * widthCost (P U).card ∧
      (∑ i ∈ S, max ((∑ j ∈ P S, w i j) - (132 : ℝ)) 0) ≤ allowance (P S).card * (132 : ℝ) * (S.card : ℝ) := by
  have hk : (0:ℝ) < 132 := by norm_num
  have width (S : Finset A) (su : S ⊆ U) (i : A) (hi : i ∈ S) :
      (∑ j ∈ P S, w i j) ≤ ((P S).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := P S) (fun j hj => unit i (su hi) j (inside S su hj))
  have size (S : Finset A) (su : S ⊆ U) (ne : S.Nonempty) :
      (132 : ℝ) ≤ ((P S).card : ℝ) := by
    have cs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
    apply le_of_mul_le_mul_right _ cs
    refine (reaches S su ne).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (width S su)
  refine selectWidth U hu (fun S => ((P S).card : ℝ))
    (fun S i => ∑ j ∈ P S, w i j) size width ?_
  intro S su T ts nt heavy
  have tu := ts.trans su
  have len : (P T).card ≤ (P S).card := by
    apply shortest T tu nt (P S) (inside S su)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := T) (fun i hi => (heavy i hi).le))
  have pos : 0 < (P T).card := by exact_mod_cast hk.trans_le (size T tu nt)
  have short := subset_average (fun j => ∑ i ∈ T, w i j) (P S) ((P T).card - 1)
    ((132 : ℝ) * (T.card : ℝ)) (mul_nonneg hk.le (Nat.cast_nonneg _)) (by omega)
  have bound : ∀ Q ⊆ P S, Q.card = (P T).card - 1 →
      (∑ j ∈ Q, ∑ i ∈ T, w i j) ≤ (132 : ℝ) * (T.card : ℝ) := by
    intro Q sub lenQ
    rw [sum_comm]
    by_contra! h
    have hlen := shortest T tu nt Q (sub.trans (inside S su)) h.le
    omega
  have ans := short bound
  rw [Nat.cast_sub (by omega : 1 ≤ (P T).card),Nat.cast_one,sum_comm,← mul_assoc] at ans
  exact ans

end
end Lvm6.Balanced.Adaptive.DensePrefix.SplitWidth2
