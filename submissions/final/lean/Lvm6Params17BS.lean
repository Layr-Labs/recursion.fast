-- Shape B slack ledger at `M = 22` (`EV544-C5-232221`, exact `εIB = 2047·2^-139` for 224-bit bipartite Merkle):
-- `fold = [6, 4, 4]`, `R = [7, 10, 13]`, `ht = [23, 22, 21]`, `queries = [31, 22, 17]`, `J₀ = 7`, `RSN = 2`, `s = 2`.
import Lvm6Params17B
import Mathlib.Basic.ENNReal.Inv

/-!
# The slack ledger of shape B (`Params17BS`, `M = 22`, `εIB = 2047·2^-139`)

Every group whose challenges are bad with probability `c/|E|` (`|E| = 2^128`) with PoW lane `< T`
(probability `T/2^64`) is admitted iff `2048·c·T ≤ 2047·2^64` (`admitsT`, escape `≤ 2047·2^-139 = εIB`).

* **B_J0**: `J₀ = 7` stacked claims (2 OOD + 3 sponge + 1 typed region total + 1 sponge slice claim),
  1 ring-switch map (`RSN = 2`), batch threshold `batchT = 2441437615791156`.
* **B_OOD2**: two independent OOD points per level (`s = 2`), `2048·C(ℓ, 2)·μ²·T ≤ 2047·2^192` at `T = 2^64`.
* **B_FRAC**: fractional PoW thresholds `foldT`, `queryT`, `batchT` (tight: `T + 1` fails on every row).
* **B_FOLDG**: fold needs `[3193, 3196, 3067]` (`≤ foldBudget 14 = 12,800`).
-/

set_option autoImplicit false

namespace Lvm6.Params17BS

open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)

/-! ## The Shape-B interactive error ceiling (`2047·2^-139`) -/

open scoped NNReal in
/-- Full-slack Shape-B per-group interactive escape bound (`2047·2^-139`; leaves `1·2^-139` for bipartite 224-bit Merkle + fullBad). -/
noncomputable abbrev εIB : ℝ≥0 := 2047 * (2 : ℝ≥0)⁻¹ ^ 139

open scoped ENNReal in
/-- `εIB` lifted to `ℝ≥0∞`. -/
noncomputable abbrev εIB_enn : ℝ≥0∞ := 2047 * (2 : ℝ≥0∞)⁻¹ ^ 139

open scoped ENNReal NNReal in
theorem εIB_coe : ((εIB : ℝ≥0) : ℝ≥0∞) = εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow]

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
  simpa [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow] using h'

/-! ## The admission rule at a threshold -/

/-- **A group admitted at threshold `T`**: admitted iff `(c/2^128)·(T/2^64) ≤ 2047·2^-139`,
i.e. `2048·c·T ≤ 2047·2^64`. -/
def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ 2047 * 2 ^ 64)

/-- `2^64 = 2^g·2^(64−g)` for `g ≤ 64`. -/
theorem two_pow_64_split {g : ℕ} (hg : g ≤ 64) : (2 : ℕ) ^ 64 = 2 ^ g * 2 ^ (64 - g) := by
  rw [← pow_add, Nat.add_sub_cancel' hg]

open scoped NNReal in
/-- `a·2^-p ≤ 2047·2^-q` in `ℝ≥0` from `a·2^q ≤ 2047·2^p` in `ℕ`. -/
theorem nnreal_le_of {a p q : ℕ} (h : a * 2 ^ q ≤ 2047 * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

open scoped NNReal in
/-- **The meaning of `admitsT`**: an admitted group's escape `c·T/2^192` is at most `εIB = 2047·2^-139`. -/
theorem groupT_le_εI {c T : ℕ} (h : admitsT c T = true) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * c * T ≤ 2047 * 2 ^ 64 := of_decide_eq_true h
  calc c * T * 2 ^ 139 = 2048 * c * T * 2 ^ 128 := by ring
    _ ≤ 2047 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 2047 * 2 ^ 192 := by rw [mul_assoc, ← pow_add]

/-! ## The rows -/

/-- **The two-sample OOD row** (B_OOD2) at `εIB = 2047·2^-139`:
`2048·C(ℓ, 2)·μ²·T ≤ 2047·2^192`. -/
def oodPairOK (ℓ μ T : ℕ) : Bool := decide (2048 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T ≤ 2047 * 2 ^ 192)

open scoped NNReal in
/-- **The meaning of `oodPairOK`**: the pair group's escape `C(ℓ, 2)·μ²·T/2^320` is at most `εIB = 2047·2^-139`. -/
theorem oodPair_le_εI {ℓ μ T : ℕ} (h : oodPairOK ℓ μ T = true) :
    ((ℓ.choose 2 * μ ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * ℓ.choose 2 * μ ^ 2 * T ≤ 2047 * 2 ^ 192 := by
    rw [Nat.choose_two_right]; exact of_decide_eq_true h
  calc ℓ.choose 2 * μ ^ 2 * T * 2 ^ 139 = 2048 * ℓ.choose 2 * μ ^ 2 * T * 2 ^ 128 := by ring
    _ ≤ 2047 * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 2047 * 2 ^ 320 := by rw [mul_assoc, ← pow_add]

/-- **The query message at threshold `T`** with `w` queries after `s` OOD claims:
`2048·T·[(A − 1)^w·2^128 + (w + s)·ℓ'·n^w] ≤ 2047·2^64·n^w`. -/
def queryMsgOKT (κ R Aend w s ℓ' T : ℕ) : Bool :=
  let n := roundN κ R
  decide (2048 * T * ((Aend - 1) ^ w * qE + (w + s) * ℓ' * n ^ w) ≤ 2047 * 2 ^ 64 * n ^ w)

/-- Level `i`'s queries at threshold `T` clear the message, and one fewer would not. -/
def queryOKT (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w s ℓ' T : ℕ) : Bool :=
  queryMsgOKT lv.1 lv.2.1 lv.2.2.2.1 w s ℓ' T && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOKT lv.1 lv.2.1 lv.2.2.2.1 (w - 1) s ℓ' T)

/-- **The fold rounds of a level at budget `b`** (B_FOLDG). -/
def levelRoundsOKB (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (b : ℕ) : Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 b

/-- The bits-form fold check (`Params17B.levelRoundsOK lv g`, `g ≥ 5`) is `levelRoundsOKB` at `b = 25·2^(g−5)`. -/
theorem levelRoundsOK_eq_B (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) {g : ℕ} (hg : 5 ≤ g) :
    Params17B.levelRoundsOK lv g = levelRoundsOKB lv (foldBudget g) := by
  simp [Params17B.levelRoundsOK, levelRoundsOKB, hg]

/-! ## The frozen numbers (`M = 22`, `EV544-C5-232221`, folds `[6, 4, 4]`, `R = [7, 10, 13]`, `ht = [23, 22, 21]`) -/

/-- **`J₀`, the stacked claims V admits**: 2 OOD + 3 sponge + 1 typed region total + 1 sponge slice claim = 7. -/
def stackedClaims : ℕ := 7

/-- The OOD samples per level (B_OOD2: two at §6.1 and at levels 1 and 2). -/
def oodSamples : ℕ := 2

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])` (`M = 22`, `R = [7, 10, 13]`, folds `[6, 4, 4]`,
`ht = [23, 22, 21]`, ends `745,553 / 133,114 / 24,534`). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(16, 7, 6, 745553, [(216, 156759, 744801), (216, 156612, 744803), (216, 156465, 744800),
      (216, 156319, 744812), (216, 156173, 744804), (216, 156027, 744804)]),
    (12, 10, 4, 133114, [(205, 148535, 132990), (205, 147952, 132991), (205, 147386, 132992),
      (205, 146836, 132993)]),
    (8, 13, 4, 24534, [(1123, 689253, 24269), (1119, 671656, 24267), (1119, 661865, 24276),
      (947, 568150, 24329)])]

/-- Queries per level (`31, 22, 17` on `R = [7, 10, 13]`). -/
def queries : List ℕ := [31, 22, 17]

/-- **The fold rounds' need `b`** per level (`3193, 3196, 3067`). -/
def foldNeed : List ℕ := [3193, 3196, 3067]

/-- **The fold thresholds**: largest `T` with `2048·b·T ≤ 2047·2^64`. -/
def foldT : List ℕ := [5774424326481306, 5769004028302506, 6011652062098079]

/-- **The OOD thresholds**: `2^64` (grind 0) at §6.1 and at levels 1 and 2. -/
def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]

/-- **The query thresholds** (`~0.91M, ~0.39M, ~0.49M` expected trials, total `1.79M`). -/
def queryT : List ℕ := [20183101537103, 47381858371750, 37654372939648]

/-- **The batch threshold**: largest `T` with `2048·(J₀ + RSN − 1)·ℓ₀·T ≤ 2047·2^64` (`8·944 = 7,552`). -/
def batchT : ℕ := 2441437615791156

/-- The schedule's grind bits of a threshold (`⌈64 − log₂ T⌉`). -/
def tBits (T : ℕ) : ℕ := 64 - Nat.log2 T

/-! ## The checks -/

/-- **The ladder's shape over a level list**: level 0 folds 6 (`κ + k = M = 22`), every later level
folds 4 to 6, levels chain `κ = κ' + k'`, rates do not decrease, last level leaves `residualLog = 8`. -/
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

/-- Level 0's inverse-rate exponent on the slack ladder (`rate0 = 7`, `2^23`-point domain). -/
def rate0S : ℕ := 7

/-- The slack ladder's shape. -/
def shapeOKS : Bool := shapeOKOf rate0S levels

/-- Control: `shapeOKOf` is not vacuous. -/
theorem shapeOKOf_ctl : shapeOKOf rate0S levels.dropLast = false ∧ shapeOKOf rate0S [] = false ∧
    shapeOKOf 8 levels = false := by decide +kernel

/-- The slack ladder's level shapes `(κ, R, k)`: rate jump `R = [7, 10, 13]` on folds `[6, 4, 4]`. -/
theorem levels_shape : levels.map (fun l ↦ (l.1, l.2.1, l.2.2.1)) =
    [(16, rate0S, 6), (12, 10, 4), (8, 13, 4)] := by decide +kernel

/-- The list terms of a level at `J₀` stacked claims. -/
def listOKS (J₀ : ℕ) (first : Bool) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (Tood : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
  decide (n * d < A0 * A0) && oodPairOK ℓ (κ + k) Tood &&
    (!first || admitsT ((J₀ + ringSwitchNumerator - 1) * ℓ) batchT)

/-- Level `i` of the slack ladder (`levels[i]`). -/
def lvAt (i : ℕ) : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) := levels.getD i (0, 0, 0, 0, [])

/-- The next level's list after level `i` (`0` after the final level). -/
def nextList (i : ℕ) : ℕ := if i + 1 < 3 then listOf (lvAt (i + 1)) else 0

/-- Level `i`'s rows at `J₀` stacked claims and `s` OOD samples. -/
def levelOKS (J₀ s i : ℕ) : Bool :=
  levelRoundsOKB (lvAt i) (foldNeed.getD i 0) && admitsT (foldNeed.getD i 0) (foldT.getD i 0) &&
    listOKS J₀ (i == 0) (lvAt i) (oodT.getD i 0) &&
    queryOKT (lvAt i) (queries.getD i 0) s (nextList i) (queryT.getD i 0)

/-- Every row of the slack ladder at `J₀` stacked claims and `s` OOD samples. -/
def whirOKSAt (J₀ s : ℕ) : Bool :=
  shapeOKS && levels.length == 3 && queries.length == 3 && foldNeed.length == 3 &&
    foldT.length == 3 && oodT.length == 3 && queryT.length == 3 &&
    (List.range 3).all (levelOKS J₀ s)

/-- **Every WHIR row of the slack ladder** at `J₀ = 7`, `s = 2`. -/
def whirOKS : Bool := whirOKSAt stackedClaims oodSamples

/-- **The slack ladder is admissible**: every fold, list, OOD, batch and query row of every level. -/
theorem whir_okS : whirOKS = true := by decide +kernel

/-! ## The rows' numbers and their controls -/

/-- The lists `ℓ(A_end − k, d)`: `944, 1029, 869`. -/
theorem lists_eq : levels.map listOf = [944, 1029, 869] := by decide +kernel

/-- The fold needs are within fold budget 14 at every level (`foldBudget 14 = 12,800`). -/
theorem foldNeed_le_budget14 : foldNeed.all (· ≤ foldBudget 14) = true := by decide +kernel

/-- Control: each level's fold rounds fail at `foldNeed[i] − 1`. -/
theorem foldNeed_pred_fails :
    (List.range 3).all (fun i ↦ !levelRoundsOKB (lvAt i) (foldNeed.getD i 0 - 1)) = true := by
  decide +kernel

/-- Control: each fold row holds at `foldT[i]` and fails at `foldT[i] + 1`. -/
theorem foldT_succ_fails : (List.range 3).all (fun i ↦
    admitsT (foldNeed.getD i 0) (foldT.getD i 0) && !admitsT (foldNeed.getD i 0) (foldT.getD i 0 + 1)) = true := by
  decide +kernel

/-- The batch row at level 0's list (`2012`): `(7 + 2 − 1)·2012 = 16,096` holds at `batchT` and fails at `batchT + 1`. -/
theorem batchRow :
    admitsT ((stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) batchT = true ∧
      admitsT ((stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) (batchT + 1) = false := by
  decide +kernel

/-- Control (B_J0): at `Params17B.stackedClaims = 1024` the batch row fails at `batchT`. -/
theorem batchRow_J0_1024_fails :
    admitsT ((Params17B.stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) batchT = false ∧
      listOKS Params17B.stackedClaims true (lvAt 0) (oodT.getD 0 0) = false ∧
      whirOKSAt Params17B.stackedClaims oodSamples = false := by
  decide +kernel

/-- Control: `listOKS` reads its OOD row. -/
theorem listOKS_ood_ctl : listOKS stackedClaims false (lvAt 0) (oodT.getD 0 0) = true ∧
    listOKS stackedClaims false (lvAt 0) (2 ^ 170) = false := by
  decide +kernel

/-- The two-sample OOD rows at grind 0 (`T = 2^64`): `2048·C(944, 2)·22²`, `2048·C(1029, 2)·16²`, `2048·C(869, 2)·12²`. -/
theorem oodPairRows : oodPairOK 944 22 (2 ^ 64) = true ∧ oodPairOK 1029 16 (2 ^ 64) = true ∧
    oodPairOK 869 12 (2 ^ 64) = true := by
  decide +kernel

/-- The OOD rows' `(ℓ, μ)` are the ladder's, and `oodT` is `2^64` at every level. -/
theorem oodRows_data : (List.range 3).map (fun i ↦ (listOf (lvAt i), (lvAt i).1 + (lvAt i).2.2.1)) =
    [(944, 22), (1029, 16), (869, 12)] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] := by
  decide +kernel

/-- Control (B_OOD2): with one sample the same OOD rows fail at grind 0. -/
theorem oodSingle_grind0_fails : (List.range 3).all (fun i ↦
    !admits (listOf (lvAt i) * (listOf (lvAt i) - 1) / 2 * ((lvAt i).1 + (lvAt i).2.2.1)) 0) = true := by
  decide +kernel

/-- Control: the two-sample OOD row is not vacuous. -/
theorem oodPair_large_fails : oodPairOK (2 ^ 62) 22 (2 ^ 64) = false := by decide +kernel

/-- Level `i`'s query message as `whirOKS` checks it. -/
def qRowAt (i w s T A : ℕ) : Bool := queryMsgOKT (lvAt i).1 (lvAt i).2.1 A w s (nextList i) T

/-- Control: each query row holds at its `T` and fails at `T + 1`. -/
theorem queryT_succ_fails : (List.range 3).all (fun i ↦
    qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- Control: each query row fails at `A_end + 1` at its `T`. -/
theorem queryA_succ_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) ((lvAt i).2.2.2.1 + 1)) = true := by
  decide +kernel

/-- Control: one query fewer fails at each level's `T`. -/
theorem query_pred_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0 - 1) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- Control (B_OOD2, `s = 1` vs `s = 2`): at `T + 1` levels 0 and 1 hold with `s = 1` and fail with `s = 2`. -/
theorem query_s1_s2_ctl : oodSamples = 2 ∧ (List.range 2).all (fun i ↦
    qRowAt i (queries.getD i 0) 1 (queryT.getD i 0 + 1) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- The rows read the next level's list. -/
theorem query_rows_lists : nextList 0 = 1029 ∧ nextList 1 = 869 ∧ nextList 2 = 0 := by
  decide +kernel

/-- The schedule's bits of the thresholds: fold `12, 12, 12`, query `20, 19, 19`, batch `13`, OOD `0`. -/
theorem tBits_eq : foldT.map tBits = [12, 12, 12] ∧ queryT.map tBits = [20, 19, 19] ∧ tBits batchT = 13 ∧
    oodT.map tBits = [0, 0, 0] := by
  decide +kernel

/-- Each threshold sits in `[2^(64−g), 2^(65−g))`. -/
theorem tBits_bracket : (foldT ++ queryT ++ [batchT]).all
    (fun T ↦ decide (2 ^ (64 - tBits T) ≤ T ∧ T < 2 ^ (65 - tBits T))) = true := by
  decide +kernel

end Lvm6.Params17BS
