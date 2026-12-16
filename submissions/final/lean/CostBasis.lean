-- Adapted from ArthurOstapenko bdf611d, Lvm6Params17BS. Widths in bits.
import Lvm6Params17B
import Volume
import Mathlib.Basic.ENNReal.Inv



set_option autoImplicit false

namespace Lvm6.CostBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)



open scoped NNReal in

noncomputable abbrev εIB : ℝ≥0 := 2046 * (2 : ℝ≥0)⁻¹ ^ 139

open scoped ENNReal in

noncomputable abbrev εIB_enn : ℝ≥0∞ := 2046 * (2 : ℝ≥0∞)⁻¹ ^ 139

open scoped ENNReal NNReal in
theorem εIB_coe : ((εIB : ℝ≥0) : ℝ≥0∞) = εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.inv_pow]

open scoped ENNReal NNReal in
theorem εIB_lt_one : εIB_enn < 1 := by
  rw [← εIB_coe, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast [εIB]; norm_num

open scoped ENNReal NNReal in
theorem eps25_le_εIB : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 ≤ εIB_enn := by
  rw [← εIB_coe]
  have h : (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 ≤ εIB := by
    rw [← NNReal.coe_le_coe]; push_cast [εIB]; norm_num
  have h' := ENNReal.coe_le_coe.mpr h
  simpa [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.inv_pow] using h'




def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ 2046 * 2 ^ 64)


theorem two_pow_64_split {g : ℕ} (hg : g ≤ 64) : (2 : ℕ) ^ 64 = 2 ^ g * 2 ^ (64 - g) := by
  rw [← pow_add, Nat.add_sub_cancel' hg]

open scoped NNReal in

theorem nnreal_le_of {a p q : ℕ} (h : a * 2 ^ q ≤ 2046 * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ 2046 * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

open scoped NNReal in

theorem groupT_le_εI {c T : ℕ} (h : admitsT c T = true) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * c * T ≤ 2046 * 2 ^ 64 := of_decide_eq_true h
  calc c * T * 2 ^ 139 = 2048 * c * T * 2 ^ 128 := by ring
    _ ≤ 2046 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 2046 * 2 ^ 192 := by rw [mul_assoc, ← pow_add]




def oodPairOK (ℓ μ T : ℕ) : Bool := decide (2048 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T ≤ 2046 * 2 ^ 192)

open scoped NNReal in

theorem oodPair_le_εI {ℓ μ T : ℕ} (h : oodPairOK ℓ μ T = true) :
    ((ℓ.choose 2 * μ ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * ℓ.choose 2 * μ ^ 2 * T ≤ 2046 * 2 ^ 192 := by
    rw [Nat.choose_two_right]; exact of_decide_eq_true h
  calc ℓ.choose 2 * μ ^ 2 * T * 2 ^ 139 = 2048 * ℓ.choose 2 * μ ^ 2 * T * 2 ^ 128 := by ring
    _ ≤ 2046 * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 2046 * 2 ^ 320 := by rw [mul_assoc, ← pow_add]


def queryMsgOKT (κ R Aeff w _s _ℓ' T : ℕ) : Bool :=
  let n := roundN κ R
  decide (2048 * T * ((Aeff - 1) ^ w * qE) ≤ 2046 * 2 ^ 64 * n ^ w)


def lamOKT (w s ℓ' T : ℕ) : Bool := admitsT ((w + s) * ℓ') T


def queryOKT (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (dA w s ℓ' T : ℕ) : Bool :=
  queryMsgOKT lv.1 lv.2.1 (lv.2.2.2.1 + dA) w s ℓ' T && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOKT lv.1 lv.2.1 (lv.2.2.2.1 + dA) (w - 1) s ℓ' T)


def levelRoundsOKB (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (b : ℕ) : Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 b


theorem levelRoundsOK_eq_B (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) {g : ℕ} (hg : 5 ≤ g) :
    Params17B.levelRoundsOK lv g = levelRoundsOKB lv (foldBudget g) := by
  simp [Params17B.levelRoundsOK, levelRoundsOKB, hg]




def stackedClaims : ℕ := 5


def oodSamples : ℕ := 2


def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(16, 10, 6, 2108457, [(250, 552861, 2099434), (250, 552662, 2099431), (250, 552462, 2099432),
      (250, 552263, 2099430), (250, 552064, 2099443), (250, 551866, 2099430)]),
    (12, 13, 4, 376046, [(500, 1013614, 371978), (500, 1012372, 371978), (500, 1011140, 371979),
      (500, 1009918, 371982)]),
    (8, 16, 4, 69397, [(1250, 2158138, 66646), (1250, 2141348, 66651), (1250, 2127606, 66658),
      (1250, 2115714, 66658)])]


def foldNeed : List ℕ := [51188, 51158, 50433]


def foldT : List ℕ := [360020506274909, 360231628976896, 365410141677077]


def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]


def lamT : List ℕ := [248372323717621, 393163008025943]


def batchT : ℕ := 1057299465014347
def mchgDrawC : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 5
  | _ => 0


def mchgDrawKq : ℕ → ℕ
  | 0 => 5
  | 1 => 3
  | 2 => 2
  | _ => 0


def mchgTailK : ℕ := 4440


def tBits (T : ℕ) : ℕ := 64 - Nat.log2 T




def shapeOKOf (r0 : ℕ) (lvs : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  match lvs with
  | [] => false
  | l0 :: _ =>
    decide (l0.1 + l0.2.2.1 = stackLog) && decide (l0.2.1 = r0) && decide (l0.2.2.1 = 6) &&
    (List.zip lvs lvs.tail).zipIdx.all (fun p ↦
      let a := p.1.1; let b := p.1.2
      decide (4 ≤ b.2.2.1 ∧ b.2.2.1 ≤ 6) && decide (a.1 = b.1 + b.2.2.1) &&
        decide (a.2.1 ≤ b.2.1)) &&
    decide ((lvs.getLast?.map (·.1)) = some Params17B.residualLog) && decide (Params17B.residualLog ≤ 8) &&
    decide (5 < (lvs.dropLast.getLast?.map (·.1)).getD 0)


def rate0S : ℕ := 10


def shapeOKS : Bool := shapeOKOf rate0S levels


theorem shapeOKOf_ctl : shapeOKOf rate0S levels.dropLast = false ∧ shapeOKOf rate0S [] = false ∧
    shapeOKOf 9 levels = false := by decide +kernel


theorem levels_shape : levels.map (fun l ↦ (l.1, l.2.1, l.2.2.1)) =
    [(16, rate0S, 6), (12, 13, 4), (8, 16, 4)] := by decide +kernel


def listOKS (J₀ : ℕ) (first : Bool) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (Tood : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
  decide (n * d < A0 * A0) && oodPairOK ℓ (κ + k) Tood &&
    (!first || admitsT ((J₀ + ringSwitchNumerator - 1) * ℓ) batchT)


def lvAt (i : ℕ) : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) := levels.getD i (0, 0, 0, 0, [])


def nextList (i : ℕ) : ℕ := if i + 1 < 3 then listOf (lvAt (i + 1)) else 0



end Lvm6.CostBasis
