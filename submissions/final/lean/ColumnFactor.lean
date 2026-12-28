import ColumnSelection

namespace Lvm6.Balanced.Adaptive.DensePrefix.Columns14
noncomputable section
set_option maxHeartbeats 3000000

def widthCost (w : ℝ) :=
  w^5 * (max w 74514)^2 * (max w 173866)^3 * (max w 496760)^1

def allowance (w : ℝ) : ℝ :=
  if w < 91900 then 81961/1000000 else if w < 203671 then 56694/1000000
  else if w < 558855 then 38783/1000000 else 35090/1000000

/-- Beyond each cutoff either the new power applies directly or the
preceding bound is attenuated by the breakpoint-to-width ratio. -/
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
