import LvmMlBasic
import LvmKeccakRmfeLit
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum
section
section ScopeLvmProtoField
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly
section
structure Column (n : ℕ) where
  values : CMlPolynomialEval K n
theorem card_E : Fintype.card E = 2 ^ 192 := BF64.card_ext3
end
end LeanVM.Protocol
end ScopeLvmProtoField
end
section
section ScopeLvm6Params
namespace Lvm6.Params
def jl (n a r : ℕ) : ℕ := n * (a - r) / (a * a - n * r)
def bigM (d A m D : ℕ) : ℕ := min D ((m * A - D - 1) / d)
abbrev qE : ℕ := 2 ^ 128
def roundN (κ R : ℕ) : ℕ := 2 ^ (κ + R)
def roundD (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k
def roundA (k Aend j : ℕ) : ℕ := Aend - (k - j)
def sixSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)
def admissibleFast (n d A m D B : ℕ) : Bool :=
  let M := bigM d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)
def foldRoundOK (κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)
def admits (c g : ℕ) : Bool := decide (32 * c ≤ 25 * 2 ^ g)
open scoped NNReal
theorem group_le_εI {c g : ℕ} (h : admits c g = true) :
    (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) ≤ 25 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  have h' : 32 * c ≤ 25 * 2 ^ g := of_decide_eq_true h
  have h2 : ((32 * c : ℕ) : ℝ≥0) ≤ ((25 * 2 ^ g : ℕ) : ℝ≥0) := by exact_mod_cast h'
  push_cast at h2
  have hp : (0 : ℝ≥0) < (2 : ℝ≥0) ^ (133 + g) := pow_pos (by norm_num) _
  rw [← mul_le_mul_iff_of_pos_right hp]
  have hx : ∀ e : ℕ, (2 : ℝ≥0)⁻¹ ^ e * 2 ^ e = 1 := fun e ↦ by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have h32 : (2 : ℝ≥0) ^ (133 + g) = 32 * 2 ^ (128 + g) := by
    rw [show 133 + g = 5 + (128 + g) by omega, pow_add]; norm_num
  have e1 : (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (133 + g) = 32 * c := by
    rw [h32]
    calc (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) * (32 * 2 ^ (128 + g))
        = 32 * c * ((2 : ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (128 + g)) := by ring
      _ = 32 * c := by rw [hx, mul_one]
  have e2 : 25 * (2 : ℝ≥0)⁻¹ ^ 133 * 2 ^ (133 + g) = 25 * 2 ^ g := by
    rw [pow_add]
    calc 25 * (2 : ℝ≥0)⁻¹ ^ 133 * (2 ^ 133 * 2 ^ g)
        = 25 * 2 ^ g * ((2 : ℝ≥0)⁻¹ ^ 133 * 2 ^ 133) := by ring
      _ = 25 * 2 ^ g := by rw [hx, mul_one]
  rw [e1, e2]
  exact h2
end Lvm6.Params
end ScopeLvm6Params
section ScopeLvm6Params17B
namespace Lvm6.Params17B
def jl (n a r : ℕ) : ℕ := n * (a - r) / (a * a - n * r)
def bigM (d A m D : ℕ) : ℕ := min D ((m * A - D - 1) / d)
abbrev qE : ℕ := 2 ^ 128
def roundN (κ R : ℕ) : ℕ := 2 ^ (κ + R)
def roundD (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k
def roundA (k Aend j : ℕ) : ℕ := Aend - (k - j)
def sixSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)
def admissibleFast (n d A m D B : ℕ) : Bool :=
  let M := bigM d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)
def foldRoundOK (κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)
def admits (c g : ℕ) : Bool := decide (32 * c ≤ 25 * 2 ^ g)
def foldBudget (g : ℕ) : ℕ := 25 * 2 ^ (g - 5)
def stackLog : ℕ := 21
def ringSwitchNumerator : ℕ := 2
def listOf (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : ℕ :=
  jl (roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1) (roundD lv.1 lv.2.2.1)
open scoped NNReal
end Lvm6.Params17B
end ScopeLvm6Params17B
section ScopeLvm6Params17
namespace Lvm6.Params17
def jl (n a r : ℕ) : ℕ := n * (a - r) / (a * a - n * r)
def bigM (d A m D : ℕ) : ℕ := min D ((m * A - D - 1) / d)
abbrev qE : ℕ := 2 ^ 128
def roundN (κ R : ℕ) : ℕ := 2 ^ (κ + R)
def roundD (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k
def roundA (k Aend j : ℕ) : ℕ := Aend - (k - j)
def sixSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)
def admissibleFast (n d A m D B : ℕ) : Bool :=
  let M := bigM d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)
def foldRoundOK (κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)
def admits (c g : ℕ) : Bool := decide (32 * c ≤ 25 * 2 ^ g)
def foldBudget (g : ℕ) : ℕ := 25 * 2 ^ (g - 5)
def levelRoundsOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g : ℕ) : Bool :=
  decide (5 ≤ g) && lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget g)
def listOf (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : ℕ :=
  jl (roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1) (roundD lv.1 lv.2.2.1)
def queryMsgOK (κ R Aend w ℓ' g : ℕ) : Bool :=
  let n := roundN κ R
  decide (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w)
def queryOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w ℓ' g : ℕ) : Bool :=
  queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 w ℓ' g && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 (w - 1) ℓ' g)
open scoped NNReal
end Lvm6.Params17
end ScopeLvm6Params17
end
