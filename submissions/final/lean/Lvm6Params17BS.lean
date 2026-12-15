-- New for L13 (the slack package on shape B, `fs6::params::B_SLACK`): shape B's WHIR ledger with
-- the four slack changes (B_J0, B_OOD2, B_FRAC, B_FOLDG) the prover's `fs6::params` applies with `LVM6_B_SLACK=1`.
-- Every row is decided here from its formula at the frozen numbers. The literals of this ladder are base-dependent
-- (derived on 398b348's ladder, folds 6/4/5, by the entry's `opt37`/`fract37` model: `PB_SLACK_ENDS`, `PB_SLACK_LISTS`, `PB_POW_FOLDG` in
-- `fs6::params`; the fs6 KAT `lean_l18s_literals` reads them from this file); the row formulas are not.
import Lvm6Params17B
import Mathlib.Basic.ENNReal.Inv

/-!
# The slack ledger of shape B (`Params17BS`)

Setting: a group whose challenges are bad with probability `c/|E|`, `|E| = 2^128`, is admitted iff its escape is at
most **`εIB = 2047·2^-139`** (H2, the group-cap raise: shape B's groups only; P17 keeps `εI = 7·2^-131 = 1792·2^-139`).
With **B_FRAC** a ground draw passes its proof of work iff its PoW lane (64 bits) is `< T`, probability `T/2^64`; the
group is admitted iff `2048·c·T ≤ 2047·2^64` (`admitsT`). The bits rule `admits c g` (`8·c ≤ 7·2^g`) implies the
threshold rule at `T = 2^(64−g)` (`admitsT_two_pow`). The ledger closes because the bipartite max form
(`Lvm.Bip.εFSBip_le_128`) needs only `K.ε + K.εB ≤ 2047·2^-139`.

The four changes, each a row form:
* **B_J0**: the batch row `(J₀ + RSN − 1)·ℓ₀` at the actual claim count `J₀ = 10` (the base's 9 claims and §6.1's
  second OOD claim), threshold `batchT`.
* **B_OOD2**: every OOD group (§6.1 and levels 1, 2) draws two independent points; two distinct list members agree
  at both with probability `≤ (μ/|E|)²`, so the row is `2048·C(ℓ, 2)·μ²·T ≤ 2047·2^192` (`oodPairOK`), at `T = 2^64`
  (grind 0: every lane passes). The query rows of levels 0 and 1 carry `(w + 2)·ℓ'` (`queryMsgOKT` with `s = 2`).
* **B_FRAC**: every fold, query and batch group at a threshold `T`; each row holds at `T` and fails at `T + 1`.
* **B_FOLDG**: each level's fold rounds at the witnesses' need `b` (`foldRoundOK` with budget `b`), `b ≤ 7·2^9`
  (fold budget 12) at every level; the fold row is `admitsT b T_fold`.

* `εIB`, `admitsT`, `admitsT_two_pow`, `groupT_le_εI`: the cap, the admission rule at a threshold, its bits case,
  its meaning.
* `oodPairOK`, `oodPair_le_εI`; `queryMsgOKT`; `levelRoundsOKB`.
* The frozen numbers: `stackedClaims` (10), `levels`, `queries`, `foldNeed`, `foldT`, `queryT`, `batchT`, `oodT`,
  `tBits` (the schedule's `⌈64 − log₂ T⌉`, the prover's `t_ceil_bits`).
* `shapeOKOf` (`Params17B.shapeOK` with the level list a parameter, `shapeOKOf_B`), `listOKS`, `levelOKS`,
  `whirOKSAt J₀ s` (the rows at `J₀` claims and `s` OOD samples); **`whirOKS`, `whir_okS`**: every fold, list, OOD,
  batch and query row of every level at `J₀ = 10`, `s = 2`.
* Controls: `T + 1` fails at every threshold row, `A_end + 1` and one query fewer fail at every query row, `b − 1`
  fails at every level's fold rounds, `J₀ = 1024` fails the batch row, level 0's list terms and `whirOKSAt`, one OOD
  sample fails at grind 0, `listOKS` fails when its OOD row does, `shapeOKOf` fails without the last level, and at
  `T + 1` the level-0/1 query rows hold with `s = 1` and fail with `s = oodSamples = 2` (`query_s1_s2_ctl`).
-/

set_option autoImplicit false

namespace Lvm6.Params17BS

open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)

/-! ## The shape-B group cap `εIB = 2047·2^-139` -/

open scoped NNReal in
/-- **Shape B's per-group escape cap** (H2): `2047·2^-139`, `0.192` bits above `εI = 7·2^-131 = 1792·2^-139`. -/
noncomputable abbrev εIB : ℝ≥0 := 2047 * (2 : ℝ≥0)⁻¹ ^ 139

open scoped ENNReal in
/-- `εIB` in `ℝ≥0∞`. -/
noncomputable abbrev εIB_enn : ℝ≥0∞ := 2047 * (2 : ℝ≥0∞)⁻¹ ^ 139

open scoped ENNReal NNReal in
theorem εIB_coe : ((εIB : ℝ≥0) : ℝ≥0∞) = εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow]

open scoped ENNReal NNReal in
theorem εIB_lt_one : εIB_enn < 1 := by
  rw [← εIB_coe, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast [εIB]; norm_num

open scoped NNReal in
theorem εIB_lt_one' : εIB < 1 := by
  rw [← NNReal.coe_lt_coe]; push_cast [εIB]; norm_num

open scoped ENNReal NNReal in
/-- P17's cap is below shape B's: `7·2^-131 ≤ 2047·2^-139`. -/
theorem εI_le_εIB : (7 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 131 ≤ εIB_enn := by
  rw [← εIB_coe]
  have h : (7 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 131 ≤ εIB := by
    rw [← NNReal.coe_le_coe]; push_cast [εIB]; norm_num
  have h' := ENNReal.coe_le_coe.mpr h
  simpa [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow] using h'

/-! ## The admission rule at a threshold -/

/-- **A group admitted at threshold `T`**: error `c/|E|` on the values, a ground draw passing iff its PoW lane is
`< T` (probability `T/2^64`); admitted iff `(c/2^128)·(T/2^64) ≤ 2047·2^-139`, i.e. `2048·c·T ≤ 2047·2^64`. -/
def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ 2047 * 2 ^ 64)

/-- `2^64 = 2^g·2^(64−g)` for `g ≤ 64`: a bits rule's `2^g` against a threshold's `2^(64−g)`. -/
theorem two_pow_64_split {g : ℕ} (hg : g ≤ 64) : (2 : ℕ) ^ 64 = 2 ^ g * 2 ^ (64 - g) := by
  rw [← pow_add, Nat.add_sub_cancel' hg]

/-- The bits rule implies the threshold rule at `T = 2^(64−g)` (`8·c ≤ 7·2^g` ⇒ `2048·c ≤ 2047·2^g`). -/
theorem admitsT_two_pow {c g : ℕ} (hg : g ≤ 64) (h : admits c g = true) : admitsT c (2 ^ (64 - g)) = true := by
  simp only [admitsT, admits, decide_eq_true_eq] at h ⊢
  rw [two_pow_64_split hg, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

open scoped NNReal in
/-- `a·2^-p ≤ 2047·2^-q` in `ℝ≥0` from `a·2^q ≤ 2047·2^p` in `ℕ`. -/
theorem nnreal_le_of {a p q : ℕ} (h : a * 2 ^ q ≤ 2047 * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

open scoped NNReal in
/-- **The meaning of `admitsT`**: an admitted group's escape `c·T/2^192` (`c/2^128` on the values times `T/2^64`
on the lane) is at most `εIB = 2047·2^-139`. -/
theorem groupT_le_εI {c T : ℕ} (h : admitsT c T = true) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  refine nnreal_le_of ?_
  have h' : 2048 * c * T ≤ 2047 * 2 ^ 64 := of_decide_eq_true h
  calc c * T * 2 ^ 139 = 2048 * c * T * 2 ^ 128 := by ring
    _ ≤ 2047 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 2047 * 2 ^ 192 := by rw [mul_assoc, ← pow_add]

/-! ## The rows -/

/-- **The two-sample OOD row** (B_OOD2) of a list `ℓ` over `μ` variables at threshold `T`: distinct list members
agree at two independent points with probability `≤ (μ/|E|)²`, so the escape is `C(ℓ, 2)·μ²/2^256 · T/2^64`; admitted
iff `2048·C(ℓ, 2)·μ²·T ≤ 2047·2^192` (`C(ℓ, 2)` written `ℓ·(ℓ − 1)/2`, which the kernel evaluates directly). At
grind 0 (`T = 2^64`) this is `2048·C(ℓ, 2)·μ² ≤ 2047·2^128`. -/
def oodPairOK (ℓ μ T : ℕ) : Bool := decide (2048 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T ≤ 2047 * 2 ^ 192)

open scoped NNReal in
/-- **The meaning of `oodPairOK`**: the pair group's escape `C(ℓ, 2)·μ²·T/2^320` (`(μ/2^128)²` per pair, `T/2^64`
on the lane) is at most `εIB`. -/
theorem oodPair_le_εI {ℓ μ T : ℕ} (h : oodPairOK ℓ μ T = true) :
    ((ℓ.choose 2 * μ ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  refine nnreal_le_of ?_
  have h' : 2048 * ℓ.choose 2 * μ ^ 2 * T ≤ 2047 * 2 ^ 192 := by
    rw [Nat.choose_two_right]; exact of_decide_eq_true h
  calc ℓ.choose 2 * μ ^ 2 * T * 2 ^ 139 = 2048 * ℓ.choose 2 * μ ^ 2 * T * 2 ^ 128 := by ring
    _ ≤ 2047 * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = 2047 * 2 ^ 320 := by rw [mul_assoc, ← pow_add]

/-- **The query message at threshold `T`** with `w` queries after `s` OOD claims (the glue `λ¹ … λ^s` for the OOD
claims, `λ^(s+1) …` for the queries, so the glued claim has degree `w + s` in `λ`):
`2048·T·[(A − 1)^w·2^128 + (w + s)·ℓ'·n^w] ≤ 2047·2^64·n^w`. -/
def queryMsgOKT (κ R Aend w s ℓ' T : ℕ) : Bool :=
  let n := roundN κ R
  decide (2048 * T * ((Aend - 1) ^ w * qE + (w + s) * ℓ' * n ^ w) ≤ 2047 * 2 ^ 64 * n ^ w)

/-- Level `i`'s queries at threshold `T` clear the message, and one fewer would not. -/
def queryOKT (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w s ℓ' T : ℕ) : Bool :=
  queryMsgOKT lv.1 lv.2.1 lv.2.2.2.1 w s ℓ' T && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOKT lv.1 lv.2.1 lv.2.2.2.1 (w - 1) s ℓ' T)

/-- **The fold rounds of a level at budget `b`** (B_FOLDG): every round's witness passes `foldRoundOK` with budget
`b` (the escapes out of `q`); the fold group then has numerator `b·2^128`. -/
def levelRoundsOKB (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (b : ℕ) : Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 b

/-- The bits-form fold check (`Params17B.levelRoundsOK lv g`, `g ≥ 3`) is `levelRoundsOKB` at `b = 7·2^(g−3)`. -/
theorem levelRoundsOK_eq_B (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) {g : ℕ} (hg : 3 ≤ g) :
    Params17B.levelRoundsOK lv g = levelRoundsOKB lv (foldBudget g) := by
  simp [Params17B.levelRoundsOK, levelRoundsOKB, hg]

/-! ## The frozen numbers (base-dependent: 398b348's ladder, `fs6::params::PB_SLACK_ENDS`) -/

/-- **`J₀`, the stacked claims V admits** (B_J0): the base's 9 (claim 0, §6.1's first OOD claim, and the 8 the
base's `prove_b` stacks behind it; refv `FULL_CLAIMS_B`) and claim 1, §6.1's second OOD claim (B_OOD2): 10. V
rejects more. -/
def stackedClaims : ℕ := 10

/-- The OOD samples per level (B_OOD2: two at §6.1 and at levels 1 and 2). -/
def oodSamples : ℕ := 2

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])` (B_FOLDG ends `1,052,893 / 187,436 / 24,640`, folds `6, 4, 5`),
each round's witness passing `foldRoundOK` at the level's need `foldNeed` (the least such budget: `foldNeed_pred_fails`). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(17, 6, 6, 1052893, [(222, 229558, 1051864), (222, 229558, 1051865), (222, 229558, 1051866),
      (221, 241036, 1051867), (221, 241036, 1051868), (221, 241036, 1051869)]),
    (13, 9, 4, 187436, [(229, 188858, 187305), (228, 188858, 187306), (228, 188858, 187307),
      (227, 188858, 187308)]),
    (8, 13, 5, 24640, [(172, 105163, 24635), (168, 105163, 24636), (166, 105163, 24637),
      (165, 105163, 24638), (162, 100155, 24639)])]

/-- Queries per level on the paired ladder. -/
def queries : List ℕ := [35, 24, 17]

/-- **The fold rounds' need `b`** per level (at most `foldBudget 12 = 3,584`). -/
def foldNeed : List ℕ := [3434, 3201, 3543]

/-- **The fold thresholds** (`2^-11.746`, `2^-11.645`, `2^-11.791` per lane): the largest `T` with `2048·b·T ≤ 2047·2^64`. -/
def foldT : List ℕ := [5369172065944906, 5759992775524776, 5203990085931360]

/-- **The OOD thresholds**: `2^64` (grind 0, the constant nonce) at §6.1 and at levels 1 and 2. -/
def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]

/-- **The query thresholds** (`2^-23.214`, `2^-20.408`, `2^-19.008` per lane). -/
def queryT : List ℕ := [1896442844830, 13258827647987, 34993251782869]

/-- **The batch threshold** (`2^-13.444` per lane): the largest `T` with `2048·(J₀ + 3)·ℓ₀·T ≤ 2047·2^64`. -/
def batchT : ℕ := 1654944517947653

/-- The schedule's grind bits of a threshold (`⌈64 − log₂ T⌉`, the prover's `t_ceil_bits`): the `g` of the
schedule item `G(g)` and of DIET-Wire's nonce width; `0` at `T = 2^64`. -/
def tBits (T : ℕ) : ℕ := 64 - Nat.log2 T

/-! ## The checks -/

/-- **The ladder's shape over a level list** (`Params17B.shapeOK`'s body with the list a parameter): level 0 folds 6,
every later level folds 4 to 6, level 0 has `κ + k = M = 23` and rate `1/64`, the levels chain `κ = κ' + k'`, rates
do not decrease, the last level leaves `residualLog = 8` variables, the one before more than 5. -/
def shapeOKOf (lvs : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  match lvs with
  | [] => false
  | l0 :: _ =>
    decide (l0.1 + l0.2.2.1 = stackLog) && decide (l0.2.1 = Params17B.rate0) && decide (l0.2.2.1 = 6) &&
    (List.zip lvs lvs.tail).zipIdx.all (fun p ↦
      let a := p.1.1; let b := p.1.2
      decide (4 ≤ b.2.2.1 ∧ b.2.2.1 ≤ 6) && decide (a.1 = b.1 + b.2.2.1) &&
        decide (a.2.1 ≤ b.2.1)) &&
    decide ((lvs.getLast?.map (·.1)) = some Params17B.residualLog) && decide (Params17B.residualLog ≤ 8) &&
    decide (5 < (lvs.dropLast.getLast?.map (·.1)).getD 0)

/-- `Params17B.shapeOK` is `shapeOKOf` at its own levels (one body, not a copy). -/
theorem shapeOKOf_B : shapeOKOf Params17B.levels = Params17B.shapeOK := rfl

/-- The slack ladder's shape. -/
def shapeOKS : Bool := shapeOKOf levels

/-- Control: `shapeOKOf` is not vacuous: the slack ladder without its last level fails (it ends at 13 variables,
not 8), and so does the empty ladder. -/
theorem shapeOKOf_ctl : shapeOKOf levels.dropLast = false ∧ shapeOKOf [] = false := by decide +kernel

/-- The slack ladder has `Params17B`'s level shapes `(κ, R, k)`: only the ends and witnesses moved. -/
theorem levels_shape : levels.map (fun l ↦ (l.1, l.2.1, l.2.2.1)) =
    Params17B.levels.map (fun l ↦ (l.1, l.2.1, l.2.2.1)) := by decide +kernel

/-- The list terms of a level at `J₀` stacked claims: the start agreement `Aend − k` above the Johnson radius, the
two-sample OOD row at `oodT`, and at level 0 the batch row `(J₀ + RSN − 1)·ℓ` at `batchT`.
`Params17B.listOK`'s level-0 list cap `ℓ ≤ maxList0` is gone: with two OOD samples the list enters only the batch row
and the previous level's query row (`(w + 2)·ℓ'`), both checked here at the actual list. -/
def listOKS (J₀ : ℕ) (first : Bool) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (Tood : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
  decide (n * d < A0 * A0) && oodPairOK ℓ (κ + k) Tood &&
    (!first || admitsT ((J₀ + ringSwitchNumerator - 1) * ℓ) batchT)

/-- Level `i` of the slack ladder (`levels[i]`). -/
def lvAt (i : ℕ) : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) := levels.getD i (0, 0, 0, 0, [])

/-- The next level's list after level `i` (`0` after the final level): the `ℓ'` of level `i`'s query row. -/
def nextList (i : ℕ) : ℕ := if i + 1 < 3 then listOf (lvAt (i + 1)) else 0

/-- Level `i`'s rows at `J₀` stacked claims and `s` OOD samples: the fold rounds at their need `b` and the fold row
`admitsT b T`, the list terms, the query rows at `T` with `s` OOD claims before the queries. -/
def levelOKS (J₀ s i : ℕ) : Bool :=
  levelRoundsOKB (lvAt i) (foldNeed.getD i 0) && admitsT (foldNeed.getD i 0) (foldT.getD i 0) &&
    listOKS J₀ (i == 0) (lvAt i) (oodT.getD i 0) &&
    queryOKT (lvAt i) (queries.getD i 0) s (nextList i) (queryT.getD i 0)

/-- Every row of the slack ladder at `J₀` stacked claims and `s` OOD samples. -/
def whirOKSAt (J₀ s : ℕ) : Bool :=
  shapeOKS && levels.length == 3 && queries.length == 3 && foldNeed.length == 3 &&
    foldT.length == 3 && oodT.length == 3 && queryT.length == 3 &&
    (List.range 3).all (levelOKS J₀ s)

/-- **Every WHIR row of the slack ladder**: the fold rounds at their need `b` and the fold row `admitsT b T`, the list
terms (two-sample OOD rows, level 0's batch row), the query rows at `T` with `s = 2` OOD claims before the next
level's queries (`ℓ' = 0` at the final level). -/
def whirOKS : Bool := whirOKSAt stackedClaims oodSamples

/-- **The slack ladder is admissible**: every fold, list, OOD, batch and query row of every level. -/
theorem whir_okS : whirOKS = true := by decide +kernel

/-! ## The rows' numbers and their controls -/

/-- The lists `ℓ(A_end − k, d)`: `857, 991, 829`. -/
theorem lists_eq : levels.map listOf = [857, 991, 829] := by decide +kernel

/-- The fold needs are within fold budget 12 at every level (`foldBudget 12 = 3,584`). -/
theorem foldNeed_le_budget12 : foldNeed.all (· ≤ foldBudget 12) = true := by decide +kernel

/-- Control: each level's fold rounds (`levelRoundsOKB` at the level's data) fail at its need `foldNeed[i] − 1`. -/
theorem foldNeed_pred_fails :
    (List.range 3).all (fun i ↦ !levelRoundsOKB (lvAt i) (foldNeed.getD i 0 - 1)) = true := by
  decide +kernel

/-- Control: each fold row `admitsT foldNeed[i] foldT[i]` holds and fails at `foldT[i] + 1`, so `foldT[i]` is the
largest threshold the row admits at its need. -/
theorem foldT_succ_fails : (List.range 3).all (fun i ↦
    admitsT (foldNeed.getD i 0) (foldT.getD i 0) && !admitsT (foldNeed.getD i 0) (foldT.getD i 0 + 1)) = true := by
  decide +kernel

/-- The batch row at level 0's list (`listOf (lvAt 0)`, `857` by `lists_eq`): `(10 + 4 − 1)·857 = 11,141` holds at
`batchT` and fails at `batchT + 1`. -/
theorem batchRow :
    admitsT ((stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) batchT = true ∧
      admitsT ((stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) (batchT + 1) = false := by
  decide +kernel

/-- Control (B_J0): at `Params17B`'s `J₀ = 1024` the batch row fails at `batchT`, so level 0's list terms and the
whole ladder fail: `whirOKSAt` reads `J₀`. -/
theorem batchRow_J0_1024_fails :
    admitsT ((Params17B.stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) batchT = false ∧
      listOKS Params17B.stackedClaims true (lvAt 0) (oodT.getD 0 0) = false ∧
      whirOKSAt Params17B.stackedClaims oodSamples = false := by
  decide +kernel

/-- Control: `listOKS` reads its OOD row: level 0's list terms (batch row aside) hold at `oodT` and fail at a
threshold the pair row does not admit (`2^170`, far above a lane's `2^64`; only the OOD conjunct sees it). -/
theorem listOKS_ood_ctl : listOKS stackedClaims false (lvAt 0) (oodT.getD 0 0) = true ∧
    listOKS stackedClaims false (lvAt 0) (2 ^ 170) = false := by
  decide +kernel

/-- The two-sample OOD rows at grind 0 (`T = 2^64`): `2048·C(857, 2)·23²`, `2048·C(991, 2)·17²`, `2048·C(829, 2)·13²`,
all `≤ 2047·2^128`. -/
theorem oodPairRows : oodPairOK 857 23 (2 ^ 64) = true ∧ oodPairOK 991 17 (2 ^ 64) = true ∧
    oodPairOK 829 13 (2 ^ 64) = true := by
  decide +kernel

/-- The OOD rows' `(ℓ, μ)` are the ladder's: each level's list and its `κ + k` (the variables of the polynomial the
OOD points evaluate), and `oodT` is `2^64` at every level. -/
theorem oodRows_data : (List.range 3).map (fun i ↦ (listOf (lvAt i), (lvAt i).1 + (lvAt i).2.2.1)) =
    [(857, 23), (991, 17), (829, 13)] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] := by
  decide +kernel

/-- Control (B_OOD2): with one sample the same OOD rows fail at grind 0: the one-sample row
`admits (C(ℓ, 2)·μ) 0` (`Params17B`'s OOD row, read at each level's list `ℓ = listOf (lvAt i)` and `μ = κ + k`) is
false at every level, so the second sample is what admits them. -/
theorem oodSingle_grind0_fails : (List.range 3).all (fun i ↦
    !admits (listOf (lvAt i) * (listOf (lvAt i) - 1) / 2 * ((lvAt i).1 + (lvAt i).2.2.1)) 0) = true := by
  decide +kernel

/-- Control: the two-sample OOD row is not vacuous: a list of `2^62` members over 23 variables fails it at grind 0. -/
theorem oodPair_large_fails : oodPairOK (2 ^ 62) 23 (2 ^ 64) = false := by decide +kernel

/-- Level `i`'s query message as `whirOKS` checks it, with the queries `w`, OOD samples `s`, threshold `T` and end
`A` free (the controls' handle on each one). -/
def qRowAt (i w s T A : ℕ) : Bool := queryMsgOKT (lvAt i).1 (lvAt i).2.1 A w s (nextList i) T

/-- Control: each query row, at the deployed queries, `oodSamples` and end, holds at its `T` and fails at `T + 1`. -/
theorem queryT_succ_fails : (List.range 3).all (fun i ↦
    qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- Control: each query row fails at `A_end + 1` at its `T`. -/
theorem queryA_succ_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) ((lvAt i).2.2.2.1 + 1)) = true := by
  decide +kernel

/-- Control: one query fewer fails at each level's `T` (`queryOKT`'s least-count clause is not vacuous). -/
theorem query_pred_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0 - 1) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- Control (B_OOD2, `s = 1` vs `s = 2`): at `T + 1` the query rows of levels 0 and 1 still hold with one OOD claim
(`s = 1`) and fail with `oodSamples = 2`, so the second claim's `λ²` (the `(w + 2)·ℓ'` term) is what the thresholds
are tight against. Level 2 has no next list (`ℓ' = 0`), so `s` does not enter its row. -/
theorem query_s1_s2_ctl : oodSamples = 2 ∧ (List.range 2).all (fun i ↦
    qRowAt i (queries.getD i 0) 1 (queryT.getD i 0 + 1) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- The rows read the lists: level 0's and 1's query rows use `ℓ' = listOf` of the next level, level 2's `0`. -/
theorem query_rows_lists : nextList 0 = 991 ∧ nextList 1 = 829 ∧ nextList 2 = 0 := by
  decide +kernel

/-- The schedule's bits of the thresholds: fold `12, 12, 12`, query `24, 21, 20`, batch `14`, OOD `0`. -/
theorem tBits_eq : foldT.map tBits = [12, 12, 12] ∧ queryT.map tBits = [24, 21, 20] ∧ tBits batchT = 14 ∧
    oodT.map tBits = [0, 0, 0] := by
  decide +kernel

/-- Each threshold is at least its bits' power and below the next: `2^(64−g) ≤ T < 2^(65−g)` (so `lane < T` is a
weaker test than `g` bits and stronger than `g − 1`). -/
theorem tBits_bracket : (foldT ++ queryT ++ [batchT]).all
    (fun T ↦ decide (2 ^ (64 - tBits T) ≤ T ∧ T < 2 ^ (65 - tBits T))) = true := by
  decide +kernel

end Lvm6.Params17BS
