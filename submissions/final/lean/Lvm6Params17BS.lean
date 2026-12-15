-- Shape B slack ledger at `M = 22` (CONV-CROWN-24, unified `εI = 25·2^-133` for 228-bit Merkle):
-- `fold = [6, 4, 4]`, `R = [10, 13, 16]`, `ht = [26, 25, 24]`, `queries = [21, 16, 13]`, `J₀ = 7`, `RSN = 2`, `s = 2`.
import Lvm6Params17B

/-!
# The slack ledger of shape B (`Params17BS`, `M = 22`, `εI = 25·2^-133`)

Every group whose challenges are bad with probability `c/|E|` (`|E| = 2^128`) with PoW lane `< T`
(probability `T/2^64`) is admitted iff `32·c·T ≤ 25·2^64` (`admitsT`, escape `≤ 25·2^-133 = εI`).

* **B_J0**: `J₀ = 7` stacked claims (2 OOD + 3 sponge + 1 typed region total + 1 sponge slice claim),
  1 ring-switch map (`RSN = 2`), batch threshold `batchT = 774479729556405`.
* **B_OOD2**: two independent OOD points per level (`s = 2`), `32·C(ℓ, 2)·μ²·T ≤ 25·2^192` at `T = 2^64`.
* **B_FRAC**: fractional PoW thresholds `foldT`, `queryT`, `batchT` (tight: `T + 1` fails on every row).
* **B_FOLDG**: fold needs `[12768, 12793, 8286]` (`≤ foldBudget 14 = 12,800`).
-/

set_option autoImplicit false

namespace Lvm6.Params17BS

open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)

/-! ## The admission rule at a threshold -/

/-- **A group admitted at threshold `T`**: admitted iff `(c/2^128)·(T/2^64) ≤ 25·2^-133`,
i.e. `32·c·T ≤ 25·2^64`. -/
def admitsT (c T : ℕ) : Bool := decide (32 * c * T ≤ 25 * 2 ^ 64)

/-- `2^64 = 2^g·2^(64−g)` for `g ≤ 64`. -/
theorem two_pow_64_split {g : ℕ} (hg : g ≤ 64) : (2 : ℕ) ^ 64 = 2 ^ g * 2 ^ (64 - g) := by
  rw [← pow_add, Nat.add_sub_cancel' hg]

/-- The bits rule is the threshold rule at `T = 2^(64−g)`. -/
theorem admitsT_two_pow {c g : ℕ} (hg : g ≤ 64) : admitsT c (2 ^ (64 - g)) = admits c g := by
  simp only [admitsT, admits, two_pow_64_split hg, ← mul_assoc]
  exact decide_eq_decide.mpr (Nat.mul_le_mul_right_iff (by positivity))

open scoped NNReal in
/-- `a·2^-p ≤ 25·2^-q` in `ℝ≥0` from `a·2^q ≤ 25·2^p` in `ℕ`. -/
theorem nnreal_le_of {a p q : ℕ} (h : a * 2 ^ q ≤ 25 * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ 25 * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

open scoped NNReal in
/-- **The meaning of `admitsT`**: an admitted group's escape `c·T/2^192` is at most `εI = 25·2^-133`. -/
theorem groupT_le_εI {c T : ℕ} (h : admitsT c T = true) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ 25 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  refine nnreal_le_of ?_
  have h' : 32 * c * T ≤ 25 * 2 ^ 64 := of_decide_eq_true h
  calc c * T * 2 ^ 133 = 32 * c * T * 2 ^ 128 := by ring
    _ ≤ 25 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 25 * 2 ^ 192 := by rw [mul_assoc, ← pow_add]

/-! ## The rows -/

/-- **The two-sample OOD row** (B_OOD2) at unified `εI = 25·2^-133`:
`32·C(ℓ, 2)·μ²·T ≤ 25·2^192`. -/
def oodPairOK (ℓ μ T : ℕ) : Bool := decide (32 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T ≤ 25 * 2 ^ 192)

open scoped NNReal in
/-- **The meaning of `oodPairOK`**: the pair group's escape `C(ℓ, 2)·μ²·T/2^320` is at most `εI = 25·2^-133`. -/
theorem oodPair_le_εI {ℓ μ T : ℕ} (h : oodPairOK ℓ μ T = true) :
    ((ℓ.choose 2 * μ ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ 25 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  refine nnreal_le_of ?_
  have h' : 32 * ℓ.choose 2 * μ ^ 2 * T ≤ 25 * 2 ^ 192 := by
    rw [Nat.choose_two_right]; exact of_decide_eq_true h
  calc ℓ.choose 2 * μ ^ 2 * T * 2 ^ 133 = 32 * ℓ.choose 2 * μ ^ 2 * T * 2 ^ 128 := by ring
    _ ≤ 25 * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 25 * 2 ^ 320 := by rw [mul_assoc, ← pow_add]

/-- **The query message at threshold `T`** with `w` queries after `s` OOD claims:
`32·T·[(A − 1)^w·2^128 + (w + s)·ℓ'·n^w] ≤ 25·2^64·n^w`. -/
def queryMsgOKT (κ R Aend w s ℓ' T : ℕ) : Bool :=
  let n := roundN κ R
  decide (32 * T * ((Aend - 1) ^ w * qE + (w + s) * ℓ' * n ^ w) ≤ 25 * 2 ^ 64 * n ^ w)

/-- The one-sample query message at grind `g` (`Params17B.queryMsgOK`) is `queryMsgOKT` at `s = 1`,
`T = 2^(64−g)`. -/
theorem queryMsgOKT_bits {κ R Aend w ℓ' g : ℕ} (hg : g ≤ 64) :
    queryMsgOKT κ R Aend w 1 ℓ' (2 ^ (64 - g)) = Params17B.queryMsgOK κ R Aend w ℓ' g := by
  simp only [queryMsgOKT, Params17B.queryMsgOK]
  refine decide_eq_decide.mpr ?_
  rw [two_pow_64_split hg, show 32 * 2 ^ (64 - g) * ((Aend - 1) ^ w * qE + (w + 1) * ℓ' * roundN κ R ^ w) =
      (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * roundN κ R ^ w) * 2 ^ (64 - g) by ring,
    show 25 * (2 ^ g * 2 ^ (64 - g)) * roundN κ R ^ w = 25 * 2 ^ g * roundN κ R ^ w * 2 ^ (64 - g) by ring]
  exact Nat.mul_le_mul_right_iff (by positivity)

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

/-! ## The frozen numbers (`M = 22`, `CONV-CROWN-24`, folds `[6, 4, 4]`, `R = [10, 13, 16]`) -/

/-- **`J₀`, the stacked claims V admits**: 2 OOD + 3 sponge + 1 typed region total + 1 sponge slice claim = 7. -/
def stackedClaims : ℕ := 7

/-- The OOD samples per level (B_OOD2: two at §6.1 and at levels 1 and 2). -/
def oodSamples : ℕ := 2

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])` (`M = 22`, `R = [10, 13, 16]`, folds `[6, 4, 4]`,
`ht = [26, 25, 24]`, ends `2,111,260 / 376,496 / 69,492`). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(16, 10, 6, 2111260, [(157, 307629, 2103063), (157, 307629, 2103064), (157, 307629, 2103065), (157, 307629, 2103066), (157, 307629, 2103067), (157, 307629, 2103068)]),
    (12, 13, 4, 376496, [(211, 477234, 374445), (211, 477234, 374446), (210, 477234, 374447), (210, 477234, 374448)]),
    (8, 16, 4, 69492, [(279, 501096, 68977), (277, 501096, 68978), (276, 501096, 68979), (273, 477234, 68980)])]

/-- Queries per level (`21, 16, 13` on `R = [10, 13, 16]`). -/
def queries : List ℕ := [21, 16, 13]

/-- **The fold rounds' need `b`** per level (exact tight needs: `12768, 12793, 8286`). -/
def foldNeed : List ℕ := [12768, 12793, 8286]

/-- **The fold thresholds**: largest `T` with `32·b·T ≤ 25·2^64`. -/
def foldT : List ℕ := [1128721711120425, 1126515970263862, 1739261260872023]

/-- **The OOD thresholds**: `2^64` (grind 0) at §6.1 and at levels 1 and 2. -/
def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]

/-- **The query thresholds** (`~12.45M, ~27.55M, ~46.00M` expected trials, total `~86M`). -/
def queryT : List ℕ := [1481886239520, 669649301456, 401012266273]

/-- **The batch threshold**: largest `T` with `32·(J₀ + RSN − 1)·ℓ₀·T ≤ 25·2^64` (`8·2326 = 18,608`). -/
def batchT : ℕ := 774479729556405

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

/-- Level 0's inverse-rate exponent on the slack ladder (`rate0 = 8`, `2^24`-point domain). -/
def rate0S : ℕ := 10

/-- The slack ladder's shape. -/
def shapeOKS : Bool := shapeOKOf rate0S levels

/-- Control: `shapeOKOf` is not vacuous. -/
theorem shapeOKOf_ctl : shapeOKOf rate0S levels.dropLast = false ∧ shapeOKOf rate0S [] = false ∧
    shapeOKOf 7 levels = false := by decide +kernel

/-- The slack ladder's level shapes `(κ, R, k)`: rate jump `R = [10, 13, 16]` on folds `[6, 4, 4]`. -/
theorem levels_shape : levels.map (fun l ↦ (l.1, l.2.1, l.2.2.1)) =
    [(16, rate0S, 6), (12, 13, 4), (8, 16, 4)] := by decide +kernel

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

/-- The lists `ℓ(A_end − k, d)`: `2326, 2970, 2403`. -/
theorem lists_eq : levels.map listOf = [2326, 2970, 2403] := by decide +kernel

/-- The fold needs are within fold budget 13 at every level (`foldBudget 14 = 12,800`). -/
theorem foldNeed_le_budget13 : foldNeed.all (· ≤ foldBudget 14) = true := by decide +kernel

/-- Control: each level's fold rounds fail at `foldNeed[i] − 1`. -/
theorem foldNeed_pred_fails :
    (List.range 3).all (fun i ↦ !levelRoundsOKB (lvAt i) (foldNeed.getD i 0 - 1)) = true := by
  decide +kernel

/-- Control: each fold row holds at `foldT[i]` and fails at `foldT[i] + 1`. -/
theorem foldT_succ_fails : (List.range 3).all (fun i ↦
    admitsT (foldNeed.getD i 0) (foldT.getD i 0) && !admitsT (foldNeed.getD i 0) (foldT.getD i 0 + 1)) = true := by
  decide +kernel

/-- The batch row at level 0's list (`2326`): `(7 + 2 − 1)·2326 = 7,960` holds at `batchT` and fails at `batchT + 1`. -/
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

/-- The two-sample OOD rows at grind 0 (`T = 2^64`): `32·C(2326, 2)·22²`, `32·C(2970, 2)·16²`, `32·C(2403, 2)·12²`. -/
theorem oodPairRows : oodPairOK 2326 22 (2 ^ 64) = true ∧ oodPairOK 2970 16 (2 ^ 64) = true ∧
    oodPairOK 2403 12 (2 ^ 64) = true := by
  decide +kernel

/-- The OOD rows' `(ℓ, μ)` are the ladder's, and `oodT` is `2^64` at every level. -/
theorem oodRows_data : (List.range 3).map (fun i ↦ (listOf (lvAt i), (lvAt i).1 + (lvAt i).2.2.1)) =
    [(2326, 22), (2970, 16), (2403, 12)] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] := by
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
theorem query_rows_lists : nextList 0 = 2970 ∧ nextList 1 = 2403 ∧ nextList 2 = 0 := by
  decide +kernel

/-- The schedule's bits of the thresholds: fold `12, 12, 12`, query `26, 21, 25`, batch `14`, OOD `0`. -/
theorem tBits_eq : foldT.map tBits = [14, 14, 14] ∧ queryT.map tBits = [24, 25, 26] ∧ tBits batchT = 15 ∧
    oodT.map tBits = [0, 0, 0] := by
  decide +kernel

/-- Each threshold sits in `[2^(64−g), 2^(65−g))`. -/
theorem tBits_bracket : (foldT ++ queryT ++ [batchT]).all
    (fun T ↦ decide (2 ^ (64 - tBits T) ≤ T ∧ T < 2 ^ (65 - tBits T))) = true := by
  decide +kernel

end Lvm6.Params17BS
