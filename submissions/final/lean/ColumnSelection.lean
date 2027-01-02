import PackedMixture
section
namespace Lvm6.Balanced.Adaptive.DensePrefix.Columns14
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {k : ℝ} (hk : 0 < k) (widthCost allowance : ℝ → ℝ)
  (cost_pos : ∀ {w}, 0 < w → 0 < widthCost w)
  (small_cost : ∀ w, 1 ≤ allowance w * k)
  (width_factor : ∀ {w v : ℝ}, 0 < w → 0 < v → v/w ≤ 1 →
    (k * (1 - v/w) + 1) * widthCost v ≤ v/w * (allowance w * k) * widthCost w)
include hk cost_pos small_cost width_factor
variable {A : Type*}
theorem selectWidth (U : Finset A) (hu : U.Nonempty)
    (m : Finset A → ℝ) (X : Finset A → A → ℝ)
    (size : ∀ S ⊆ U, S.Nonempty → k ≤ m S)
    (width : ∀ S ⊆ U, ∀ i ∈ S, X S i ≤ m S)
    (average : ∀ S ⊆ U, ∀ T ⊆ S, T.Nonempty → (∀ i ∈ T, k < X S i) →
      (m T - 1) * (∑ i ∈ T, X S i) ≤ m S * k * (T.card : ℝ)) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (m S) ≤ (S.card : ℝ) * widthCost (m U) ∧
      (∑ i ∈ S, max (X S i - k) 0) ≤ allowance (m S) * k * (S.card : ℝ) := by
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
  let T := S.filter fun i => k < X S i
  have ts : T ⊆ S := filter_subset _ _
  have small : 1 ≤ allowance (m S) * k := by
    exact small_cost _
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
    have loss : x * ((∑ i ∈ T, X S i) - (T.card : ℝ) * k) ≤
        (k * (1 - x) + 1) * T.card := by
      apply le_of_mul_le_mul_left _ ms
      rw [← mul_assoc, xm]
      have eq := congrArg (fun z : ℝ => z * k * T.card) xm
      linarith only [av,upper,eq]
    apply le_of_mul_le_mul_left _ hx
    refine loss.trans ?_
    by_cases h1 : x ≤ 1
    · have hpos : 0 ≤ k * (1 - x) + 1 := by
        exact add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h1)) zero_le_one
      apply le_of_mul_le_mul_right _ (cost_pos ms)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left pot hpos).trans ?_
      have z := mul_le_mul_of_nonneg_right (width_factor ms mt h1) (Nat.cast_nonneg S.card)
      change (k * (1-x) + 1) * widthCost (m T) * (S.card : ℝ) ≤
        x * (ε*k) * widthCost (m S) * (S.card : ℝ) at z
      linarith only [z]
    · have h2 : k * (1 - x) + 1 ≤ 1 := by
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hk.le
          (sub_nonpos.mpr (le_of_not_ge h1)))
      have le : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card ts)
      have hr : 1 ≤ x * (ε * k) := one_le_mul_of_one_le_of_one_le (le_of_not_ge h1) small
      rw [← mul_assoc x]
      exact mul_le_mul (h2.trans hr) le (Nat.cast_nonneg _) (zero_le_one.trans hr)
  · have empty := not_nonempty_iff_eq_empty.mp nt
    change (∑ i ∈ T, X S i) - (T.card : ℝ) * k ≤ _
    rw [empty, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact mul_nonneg (zero_le_one.trans small) (Nat.cast_nonneg _)
theorem selectWidth_marks {I : Type*} (U : Finset A) (hu : U.Nonempty) (D : Finset I)
    (w : A → I → ℝ) (P : Finset A → Finset I)
    (unit : ∀ i ∈ U, ∀ j ∈ D, w i j ≤ 1)
    (inside : ∀ S ⊆ U, P S ⊆ D)
    (reaches : ∀ S ⊆ U, S.Nonempty →
      k * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j)
    (shortest : ∀ S ⊆ U, S.Nonempty → ∀ Q ⊆ D,
      k * (S.card : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ Q, w i j) → (P S).card ≤ Q.card) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * widthCost (P S).card ≤ (S.card : ℝ) * widthCost (P U).card ∧
      (∑ i ∈ S, max ((∑ j ∈ P S, w i j) - k) 0) ≤ allowance (P S).card * k * (S.card : ℝ) := by
  have width (S : Finset A) (su : S ⊆ U) (i : A) (hi : i ∈ S) :
      (∑ j ∈ P S, w i j) ≤ ((P S).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := P S) (fun j hj => unit i (su hi) j (inside S su hj))
  have size (S : Finset A) (su : S ⊆ U) (ne : S.Nonempty) :
      k ≤ ((P S).card : ℝ) := by
    have cs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
    apply le_of_mul_le_mul_right _ cs
    refine (reaches S su ne).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (width S su)
  refine selectWidth hk widthCost allowance cost_pos small_cost width_factor U hu (fun S => ((P S).card : ℝ))
    (fun S i => ∑ j ∈ P S, w i j) size width ?_
  intro S su T ts nt heavy
  have tu := ts.trans su
  have len : (P T).card ≤ (P S).card := by
    apply shortest T tu nt (P S) (inside S su)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := T) (fun i hi => (heavy i hi).le))
  have pos : 0 < (P T).card := by exact_mod_cast hk.trans_le (size T tu nt)
  have short := subset_average (fun j => ∑ i ∈ T, w i j) (P S) ((P T).card - 1)
    (k * (T.card : ℝ)) (mul_nonneg hk.le (Nat.cast_nonneg _)) (by omega)
  have bound : ∀ Q ⊆ P S, Q.card = (P T).card - 1 →
      (∑ j ∈ Q, ∑ i ∈ T, w i j) ≤ k * (T.card : ℝ) := by
    intro Q sub lenQ
    rw [sum_comm]
    by_contra! h
    have hlen := shortest T tu nt Q (sub.trans (inside S su)) h.le
    omega
  have ans := short bound
  rw [Nat.cast_sub (by omega : 1 ≤ (P T).card),Nat.cast_one,sum_comm,← mul_assoc] at ans
  exact ans
end
end Lvm6.Balanced.Adaptive.DensePrefix.Columns14
end
section
namespace Lvm6.Balanced.Adaptive.DensePrefix.Columns14
noncomputable section
set_option maxHeartbeats 3000000
def widthCost (w : ℝ) :=
  w^5 * (max w 74514)^2 * (max w 173866)^3 * (max w 496760)^1
def allowance (w : ℝ) : ℝ :=
  if w < 91900 then 81961/1000000 else if w < 203671 then 56694/1000000
  else if w < 558855 then 38783/1000000 else 35090/1000000
theorem width_factor {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hle : v/w ≤ 1) :
    (24838 * (1 - v/w) + 1) * widthCost v ≤
      v/w * (allowance w * 24838) * widthCost w := by
  let x := v/w
  have hx : 0 < x := div_pos hv hw
  have eq : v = x*w := (div_mul_cancel₀ _ hw.ne').symm
  have le : v ≤ w := by simpa using (div_le_iff₀ hw).mp hle
  let L := 24838*(1-x)+1
  have liftFactor {A B e b : ℝ} (a : ℕ) (hb : 0 ≤ b) (hB : 0 ≤ B) (he : 0 ≤ e)
      (h : L*A ≤ x*(e*24838)*B) :
      L*(A*(max v b)^a) ≤ x*(e*24838)*(B*(max w b)^a) := by
    rw [← mul_assoc, ← mul_assoc _ B]
    exact mul_le_mul h (pow_le_pow_left₀ (by positivity) (max_le_max le le_rfl) _)
      (by positivity) (by positivity)
  change L*(v^5 * (max v 74514)^2 * (max v 173866)^3 * (max v 496760)^1) ≤ x*(allowance w*24838)*(w^5 * (max w 74514)^2 * (max w 173866)^3 * (max w 496760)^1)
  unfold allowance
  have clip0 := clip_factor 4 (by decide) (k := 24838) (ε := 81961/1000000)
    (by norm_num) hx hle (by norm_num)
  have step0 : L*(v^5) ≤ x*(81961/1000000*24838)*(w^5) := by
    rw [eq]
    unfold L
    convert mul_le_mul_of_nonneg_right clip0 (show 0 ≤ x*w^5 by positivity) using 1 <;> ring
  split
  · exact liftFactor 1 (by norm_num) (by positivity) (by norm_num) ( liftFactor 3 (by norm_num) (by positivity) (by norm_num) ( liftFactor 2 (by norm_num) (by positivity) (by norm_num) (step0)))
  rename_i h0
  have cut0 := le_of_not_gt h0
  have clip1 := clip_factor 6 (by decide) (k := 24838) (ε := 56694/1000000)
    (by norm_num) hx hle (by norm_num)
  have step1 : L*(v^5 * (max v 74514)^2) ≤ x*(56694/1000000*24838)*(w^5 * (max w 74514)^2) := by
    by_cases large : 74514 ≤ v
    · have big : 74514 ≤ w := large.trans le
      rw [max_eq_left (show (74514:ℝ) ≤ v by linarith only [large]), max_eq_left (show (74514:ℝ) ≤ w by linarith only [big]), eq]
      unfold L
      convert mul_le_mul_of_nonneg_right clip1 (show 0 ≤ x*w^7 by positivity) using 1 <;> ring
    · have big : 74514 ≤ w := by linarith only [cut0]
      rw [max_eq_right (le_of_not_ge large), max_eq_left big, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right step0 (by positivity : 0 ≤ (74514:ℝ)^2)).trans ?_
      have ratio : 81961/1000000*(74514:ℝ)^2 ≤ 56694/1000000*w^2 := by
        have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 91900) cut0 2
        linarith only [z]
      convert mul_le_mul_of_nonneg_left ratio (show 0 ≤ x*24838*(w^5) by positivity) using 1 <;> ring
  split
  · exact liftFactor 1 (by norm_num) (by positivity) (by norm_num) ( liftFactor 3 (by norm_num) (by positivity) (by norm_num) (step1))
  rename_i h1
  have cut1 := le_of_not_gt h1
  have clip2 := clip_factor 9 (by decide) (k := 24838) (ε := 38783/1000000)
    (by norm_num) hx hle (by norm_num)
  have step2 : L*(v^5 * (max v 74514)^2 * (max v 173866)^3) ≤ x*(38783/1000000*24838)*(w^5 * (max w 74514)^2 * (max w 173866)^3) := by
    by_cases large : 173866 ≤ v
    · have big : 173866 ≤ w := large.trans le
      rw [max_eq_left (show (74514:ℝ) ≤ v by linarith only [large]), max_eq_left (show (74514:ℝ) ≤ w by linarith only [big]), max_eq_left (show (173866:ℝ) ≤ v by linarith only [large]), max_eq_left (show (173866:ℝ) ≤ w by linarith only [big]), eq]
      unfold L
      convert mul_le_mul_of_nonneg_right clip2 (show 0 ≤ x*w^10 by positivity) using 1 <;> ring
    · have big : 173866 ≤ w := by linarith only [cut1]
      rw [max_eq_right (le_of_not_ge large), max_eq_left big, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right step1 (by positivity : 0 ≤ (173866:ℝ)^3)).trans ?_
      have ratio : 56694/1000000*(173866:ℝ)^3 ≤ 38783/1000000*w^3 := by
        have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 203671) cut1 3
        linarith only [z]
      convert mul_le_mul_of_nonneg_left ratio (show 0 ≤ x*24838*(w^5 * (max w 74514)^2) by positivity) using 1 <;> ring
  split
  · exact liftFactor 1 (by norm_num) (by positivity) (by norm_num) (step2)
  rename_i h2
  have cut2 := le_of_not_gt h2
  have clip3 := clip_factor 10 (by decide) (k := 24838) (ε := 35090/1000000)
    (by norm_num) hx hle (by norm_num)
  have step3 : L*(v^5 * (max v 74514)^2 * (max v 173866)^3 * (max v 496760)^1) ≤ x*(35090/1000000*24838)*(w^5 * (max w 74514)^2 * (max w 173866)^3 * (max w 496760)^1) := by
    by_cases large : 496760 ≤ v
    · have big : 496760 ≤ w := large.trans le
      rw [max_eq_left (show (74514:ℝ) ≤ v by linarith only [large]), max_eq_left (show (74514:ℝ) ≤ w by linarith only [big]), max_eq_left (show (173866:ℝ) ≤ v by linarith only [large]), max_eq_left (show (173866:ℝ) ≤ w by linarith only [big]), max_eq_left (show (496760:ℝ) ≤ v by linarith only [large]), max_eq_left (show (496760:ℝ) ≤ w by linarith only [big]), eq]
      unfold L
      convert mul_le_mul_of_nonneg_right clip3 (show 0 ≤ x*w^11 by positivity) using 1 <;> ring
    · have big : 496760 ≤ w := by linarith only [cut2]
      rw [max_eq_right (le_of_not_ge large), max_eq_left big, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right step2 (by positivity : 0 ≤ (496760:ℝ)^1)).trans ?_
      have ratio : 38783/1000000*(496760:ℝ)^1 ≤ 35090/1000000*w^1 := by
        have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 558855) cut2 1
        linarith only [z]
      convert mul_le_mul_of_nonneg_left ratio (show 0 ≤ x*24838*(w^5 * (max w 74514)^2 * (max w 173866)^3) by positivity) using 1 <;> ring
  exact step3
end
end Lvm6.Balanced.Adaptive.DensePrefix.Columns14
end
