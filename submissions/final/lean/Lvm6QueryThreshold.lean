-- The threshold group and the integer query inequality follow the public slack ladder.
-- This specialization uses one OOD point and charges (w + 1) L, with zero at the final level.
import Lvm6FSGroupT
import Lvm6Params17B

namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V
open scoped ENNReal

/-- Select the threshold of each deployed query group using its distinct transcript label. -/
def queryCut (g : ℕ) : ℕ := min (2^64) (match g with
  | 24 => Params17B.queryThresholds.getD 0 0
  | 26 => Params17B.queryThresholds.getD 1 0
  | 27 => Params17B.queryThresholds.getD 2 0
  | k => 2^(64-k))

/-- Only the three query groups change. Fold, OOD, separator and read groups use the
    original challenge interface. -/
noncomputable def chalE2Q : ChalIface E2 := { chalE2 with
  query := {
    grp := fun g k ↦ grp6T (queryCut g) k
    rate := fun g ↦ (queryCut g : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹^64
    spec := fun g k _ Inv Good e he hesc ↦
      grp6TSpec (queryCut g) k (min_le_left _ _) Inv Good e he hesc } }


theorem qryT_le {n w a B T : ℕ} (hn : 0 < n) (h : 8 * T * (B ^ w * 2 ^ 128 + a * n ^ w) ≤ 7 * 2 ^ 64 * n ^ w) :
    ((T : ℝ≥0∞) / 2^64) * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  have hcast : (8 : ℝ) * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w) ≤ 7 * 2 ^ 64 * (n : ℝ) ^ w := by
    exact_mod_cast h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR0 : (n : ℝ) ≠ 0 := hnR.ne'
  have key : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤ 7 * (2 : ℝ)⁻¹ ^ 131 := by
    have e : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) =
        (8 * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w)) * ((2 : ℝ)⁻¹ ^ 131 / (2 ^ 64 * (n : ℝ) ^ w)) := by
      rw [div_pow]
      field_simp
      ring
    have e' : 7 * 2 ^ 64 * (n : ℝ) ^ w * ((2 : ℝ)⁻¹ ^ 131 / (2 ^ 64 * (n : ℝ) ^ w)) = 7 * (2 : ℝ)⁻¹ ^ 131 := by
      field_simp
    rw [e, ← e']
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : ((T : ℝ≥0∞) / 2^64) * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact key

theorem queryRate_eq (g : ℕ) : chalE2Q.query.rate g = (queryCut g : ℝ≥0∞) / 2^64 := by
  simp [chalE2Q, div_eq_mul_inv, ENNReal.inv_pow]

end Lvm6.Whir
