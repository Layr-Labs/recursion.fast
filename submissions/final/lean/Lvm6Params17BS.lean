-- Shape B slack ledger at `M = 22` (`43L-ZeroQ-MCHG-262523-By`, logCap `2^120`: exact `εIB = 2023·2^-139`, MCHG-Merkle
-- `31/30/29 B`):
-- `fold = [6, 4, 4]`, `R = [10, 13, 15]`, `ht = [26, 25, 23]`, `queries = [21, 16, 14]`, `J₀ = 7`, `RSN = 0`, `s = 2`.
import Lvm6Params17B
import Mathlib.Basic.ENNReal.Inv

/-!
# The slack ledger of shape B (`Params17BS`, `M = 22`, `εIB = 2023·2^-139`, logCap `2^120`)

Every group whose challenges are bad with probability `c/|E|` (`|E| = 2^128`) with PoW lane `< T`
(probability `T/2^64`) is admitted iff `2048·c·T ≤ 2023·2^64` (`admitsT`, escape `≤ 2023·2^-139 = εIB`).
The remaining `25·2^-139` splits across `BadOff` (`≤ 2^-150 < 1·2^-139`, Chernoff bin-load tail)
and the full-digest charge (`fullBadU = 24` units: `3·2^120` per-query targets of `2^256`);
`BadMchg` sits inside `μMchg` via the supporting-tangent potential `H_C`
(`22` truncated depths across the 3 WHIR trees, coupled `(d, d + 1)` budget
`δ(d) + δ(d+1) + retro(d) ≤ (2046 − fullBadU)·2^-139`).

* **B_J0**: `J₀ = 7` stacked claims (2 OOD + 2 sponge + 1 accumulator leaf claim + 1 typed region total +
  1 Frobenius bundle claim), no ring-switch map (`RSN = 0`), batch threshold `batchT = 3217084055851169`.
* **B_OOD2**: two independent OOD points per level (`s = 2`), `2048·C(ℓ, 2)·μ²·T ≤ 2023·2^192` at `T = 2^64`.
* **B_FRAC**: fractional PoW thresholds `foldT`, `queryT`, `batchT` (tight: `T + 1` fails on every row).
* **B_FOLDG**: fold needs `[12800, 12795, 12401]` (`≤ foldBudget 14 = 12,800`).
* **MCHG-Merkle (`H_C` + `L_rat` + Coupled `(d, d+1)`)**: byte-aligned `{31, 30, 29}` B per-depth truncation
  with `C = {31: 1, 30: 10, 29: 365}`, `L_rat = {10: 4, 365: 20}`, `A_eff = A_end + ΔA`
  (`ΔA = [4780, 7620, 922]`, `A_eff = [750333, 140734, 25456]`, `2·(w + s)·ℓ'` multi-valued opening bound).
-/

set_option autoImplicit false

namespace Lvm6.Params17BS

open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)

/-! ## The Shape-B interactive error ceiling (`2023·2^-139`) -/

/-- **Full-digest charge per query** in units of `2^-139`: at logCap `2^120` a query has at most `3·2^120` bad
full-digest answers (per-query targets) of `2^256`, i.e. `3·2^-136 = 24·2^-139`. -/
def fullBadU : ℕ := 24

/-- **The interactive slack** in units of `2^-139`: every interactive group's escape is at most `εIBU·2^-139`. With
`fullBadU` units of full-digest charge and `1` unit for `BadOff` the per-query budget is exactly `2048·2^-139 = 2^-128`
(`εIBU_budget`). -/
abbrev εIBU : ℕ := 2023

/-- The slack ledger closes: `εIBU + fullBadU + 1 = 2048` (`2^-128` in units of `2^-139`). -/
theorem εIBU_budget : εIBU + fullBadU + 1 = 2048 := rfl

open scoped NNReal in
/-- Tight Shape-B per-group interactive escape bound (`2023·2^-139`; with `fullBadU = 24` units of full-digest charge
and `1·2^-139` for `BadOff`, `2023 + 24 + 1 = 2048` units `= 2^-128`). -/
noncomputable abbrev εIB : ℝ≥0 := (εIBU : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139

open scoped ENNReal in
/-- `εIB` lifted to `ℝ≥0∞`. -/
noncomputable abbrev εIB_enn : ℝ≥0∞ := (εIBU : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139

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

/-- **A group admitted at threshold `T`**: admitted iff `(c/2^128)·(T/2^64) ≤ 2023·2^-139`,
i.e. `2048·c·T ≤ 2023·2^64`. -/
def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ εIBU * 2 ^ 64)

/-- `2^64 = 2^g·2^(64−g)` for `g ≤ 64`. -/
theorem two_pow_64_split {g : ℕ} (hg : g ≤ 64) : (2 : ℕ) ^ 64 = 2 ^ g * 2 ^ (64 - g) := by
  rw [← pow_add, Nat.add_sub_cancel' hg]

open scoped NNReal in
/-- `a·2^-p ≤ 2023·2^-q` in `ℝ≥0` from `a·2^q ≤ 2023·2^p` in `ℕ`. -/
theorem nnreal_le_of {a p q : ℕ} (h : a * 2 ^ q ≤ εIBU * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ εIBU * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

open scoped NNReal in
/-- **The meaning of `admitsT`**: an admitted group's escape `c·T/2^192` is at most `εIB = 2023·2^-139`. -/
theorem groupT_le_εI {c T : ℕ} (h : admitsT c T = true) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * c * T ≤ εIBU * 2 ^ 64 := of_decide_eq_true h
  calc c * T * 2 ^ 139 = 2048 * c * T * 2 ^ 128 := by ring
    _ ≤ εIBU * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = εIBU * 2 ^ 192 := by rw [mul_assoc, ← pow_add]

/-! ## The rows -/

/-- **The two-sample OOD row** (B_OOD2) at `εIB = 2023·2^-139`:
`2048·C(ℓ, 2)·μ²·T ≤ 2023·2^192`. -/
def oodPairOK (ℓ μ T : ℕ) : Bool := decide (2048 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T ≤ εIBU * 2 ^ 192)

open scoped NNReal in
/-- **The meaning of `oodPairOK`**: the pair group's escape `C(ℓ, 2)·μ²·T/2^320` is at most `εIB = 2023·2^-139`. -/
theorem oodPair_le_εI {ℓ μ T : ℕ} (h : oodPairOK ℓ μ T = true) :
    ((ℓ.choose 2 * μ ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * ℓ.choose 2 * μ ^ 2 * T ≤ εIBU * 2 ^ 192 := by
    rw [Nat.choose_two_right]; exact of_decide_eq_true h
  calc ℓ.choose 2 * μ ^ 2 * T * 2 ^ 139 = 2048 * ℓ.choose 2 * μ ^ 2 * T * 2 ^ 128 := by ring
    _ ≤ εIBU * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = εIBU * 2 ^ 320 := by rw [mul_assoc, ← pow_add]

/-- **The query message at threshold `T`** with `w` queries after `s` OOD claims under `MCHG-Merkle`
(`Aeff = Aend + ΔA` effective agreement, `2·(w + s)·ℓ'` multi-valued opening multiplier):
`2048·T·[(Aeff − 1)^w·2^128 + 2·(w + s)·ℓ'·n^w] ≤ 2023·2^64·n^w`. -/
def queryMsgOKT (κ R Aeff w s ℓ' T : ℕ) : Bool :=
  let n := roundN κ R
  decide (2048 * T * ((Aeff - 1) ^ w * qE + 2 * (w + s) * ℓ' * n ^ w) ≤ εIBU * 2 ^ 64 * n ^ w)

/-- Level `i`'s queries at effective agreement `Aeff = Aend + dA` and threshold `T` clear the message,
and one fewer would not. -/
def queryOKT (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (dA w s ℓ' T : ℕ) : Bool :=
  queryMsgOKT lv.1 lv.2.1 (lv.2.2.2.1 + dA) w s ℓ' T && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOKT lv.1 lv.2.1 (lv.2.2.2.1 + dA) (w - 1) s ℓ' T)

/-- **The fold rounds of a level at budget `b`** (B_FOLDG). -/
def levelRoundsOKB (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (b : ℕ) : Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 b

/-- The bits-form fold check (`Params17B.levelRoundsOK lv g`, `g ≥ 5`) is `levelRoundsOKB` at `b = 25·2^(g−5)`. -/
theorem levelRoundsOK_eq_B (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) {g : ℕ} (hg : 5 ≤ g) :
    Params17B.levelRoundsOK lv g = levelRoundsOKB lv (foldBudget g) := by
  simp [Params17B.levelRoundsOK, levelRoundsOKB, hg]

/-! ## The frozen numbers (`M = 22`, `081-43L-23`, `26x25x23-TIGHT-b224`, folds `[6, 4, 4]`, `R = [10, 13, 15]`) -/

/-- **`J₀`, the stacked claims V admits**: 2 OOD + 2 sponge (unified `c_tot` + link) + 1 accumulator leaf claim (the
product tree's leaves, a linear claim on the 172 committed limbs of the two accumulator points, `rf8`) + 1 typed
region total + 1 Frobenius bundle claim (the sponge input bits and the `W` planes, merged and halved six times) = 7. -/
def stackedClaims : ℕ := 7

/-- The OOD samples per level (B_OOD2: two at §6.1 and at levels 1 and 2). -/
def oodSamples : ℕ := 2

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])` (`M = 22`, `R = [10, 13, 15]`, folds `[6, 4, 4]`,
`ht = [26, 25, 23]`, ends `2,111,257 / 376,494 / 49,075`). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(16, 7, 6, 745553, [(216, 156759, 744801), (216, 156612, 744803), (216, 156465, 744800),
      (216, 156319, 744812), (216, 156173, 744804), (216, 156027, 744804)]),
    (12, 10, 4, 133114, [(205, 148535, 132990), (205, 147952, 132991), (205, 147386, 132992),
      (205, 146836, 132993)]),
    (8, 13, 4, 24534, [(1123, 689253, 24269), (1119, 671656, 24267), (1119, 661865, 24276),
      (947, 568150, 24329)])]

/-- Queries per level (`31, 22, 17` on `R = [7, 10, 13]`). -/
def queries : List ℕ := [30, 22, 17]

/-- **The fold rounds' need `b`** per level (`3193, 3196, 3067`). -/
def foldNeed : List ℕ := [3193, 3196, 3067]

/-- **The fold thresholds**: largest `T` with `2048·b·T ≤ 2023·2^64`. -/
def foldT : List ℕ := [5706722233742883, 5701365485713713, 5941168598741775]

/-- **The OOD thresholds**: `2^64` (grind 0) at §6.1 and at levels 1 and 2. -/
def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]

/-- **The query thresholds** (`~12.20M, ~1.31M, ~0.93M` expected trials per passing draw under `MCHG-Merkle`). -/
def queryT : List ℕ := [1511680092510, 14071287030906, 19875219637532]

/-- **The batch threshold**: largest `T` with `2048·(J₀ + RSN − 1)·ℓ₀·T ≤ 2023·2^64` (`6·944 = 5,664`). -/
def batchT : ℕ := 3217084055851169

/-! ## MCHG-Merkle byte-aligned height-graded truncation schedule (`31 / 30 / 29 B`, `H_C` + Coupled `(d, d+1)`) -/

/-- Per-tree, per-depth (`d = 1..H`, 1-indexed) wire byte width for `H_C` `MCHG-Merkle` (`22 ≤ 64` truncated depths). -/
def mchgBytesList : List (List ℕ) :=
  [[31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 29, 29, 29], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 29, 29, 29, 29], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 29]]

/-- Digest byte width at `(tree, d)` (`d = 0` is untrimmed `32 B` root; `d ∈ 1..H` reads `mchgBytesList`). -/
def mchgBytes (tree d : ℕ) : ℕ :=
  if d = 0 then 32 else (mchgBytesList.getD tree []).getD (d - 1) 31

/-- Collision cap `C(b)` under `H_C` (`C = 1` for `31 B`, `10` for `30 B`, `365` for `29 B`). -/
def mchgCapOfBytes : ℕ → ℕ
  | 31 => 1
  | 30 => 10
  | 29 => 365
  | _ => 1

/-- Supporting-tangent slope numerator `L_rat(C) = ⌈√C⌉` (`4` for `C = 10`, `20` for `C = 365`). -/
def mchgLNum : ℕ → ℕ
  | 10 => 4
  | 365 => 20
  | _ => 1

/-- Supporting-tangent slope denominator `L_rat(C)`: `10` for `C = 2` (unused by this table), `1` otherwise. -/
def mchgLDen : ℕ → ℕ
  | 2 => 10
  | _ => 1

/-- Integer ceiling `⌈δ_scaled(b) · 2^139⌉` of per-step `H_C` drift in units of `2^-139`. -/
def mchgDeltaU : ℕ → ℕ
  | 31 => 0
  | 30 => 1
  | 29 => 1
  | _ => 0

/-- Per-step `H_C` drift ceiling at `(tree, d)` in units of `2^-139` (`0` outside `1 ≤ d ≤ H` or at `31 B`). -/
def mchgDeltaAt (tree d : ℕ) : ℕ :=
  let lv := levels.getD tree (0, 0, 0, 0, [])
  let H := lv.1 + lv.2.1
  if 1 ≤ d ∧ d ≤ H then mchgDeltaU (mchgBytes tree d) else 0

/-- Collision cap `C(tree, d)` at depth `d` of WHIR tree `tree`. -/
def mchgCap (tree d : ℕ) : ℕ := mchgCapOfBytes (mchgBytes tree d)

/-- Compact factorial for kernel evaluation of `MCHG` supermartingale caps. -/
def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_eq_factorial : ∀ n : ℕ, factNat n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp [factNat, Nat.factorial, factNat_eq_factorial n]

/-- Exact integer check for `H_C` supporting tangent at logCap `n = 2^120` (`(n²)^C = 2^(240·C)`):
`g_0 ≤ 2^-30` and `δ_scaled(b, C) = L_rat·g_0/(n·(1 − g_0)) ≤ mchgDeltaU b · 2^-139` (`2^139/n = 2^19`)
with admissible rational slope `L_rat(C) = ln/ld` (`C ≤ ln²`, or `11/10` at `C = 2`) and drift `du` units. -/
def mchgDepthOKL (b C ln ld du : ℕ) : Bool :=
  let den := factNat C * 2 ^ (C * (8 * b + 1))
  let num := 2 ^ (240 * C)
  decide (2 ≤ C) &&
    ((C == 2 && ln == 11 && ld == 10) || (decide (C ≤ ln * ln) && ld == 1)) &&
    decide (num * 2 ^ 30 ≤ den) &&
    decide (ln * num * 2 ^ 19 ≤ ld * du * (den - num))

/-- The depth check at the schedule's slope `mchgLNum C / mchgLDen C` and drift `mchgDeltaU b`; the top band
(`b = 31`, `C = 1`) is charged by `PTop` instead. -/
def mchgDepthOK (b C : ℕ) : Bool :=
  (b == 31 && C == 1) || mchgDepthOKL b C (mchgLNum C) (mchgLDen C) (mchgDeltaU b)

/-- Ambiguous leaf overhead `ΔA_i = ∑_{d=1}^H (C(i, d) - 1) · 2^(H - d)` for WHIR tree `i`. -/
def deltaA (i : ℕ) : ℕ :=
  let H := (levels.getD i (0, 0, 0, 0, [])).1 + (levels.getD i (0, 0, 0, 0, [])).2.1
  ((List.range H).map fun k => (mchgCap i (k + 1) - 1) * 2 ^ (H - (k + 1))).sum

/-- Effective WHIR agreement ceiling `A_eff(i) = A_end(i) + ΔA(i)`. -/
def aEff (i : ℕ) : ℕ := (levels.getD i (0, 0, 0, 0, [])).2.2.2.1 + deltaA i

/-- Total number of truncated (`< 31 B`) depths across all 3 WHIR trees (`22 ≤ 64`). -/
def mchgTruncCount : ℕ :=
  (mchgBytesList.map fun row => (row.filter fun b => decide (b < 31)).length).sum

/-- Additive upper bound on reachable digests at a single node `(tree, d, j)` under `¬ BadMchg`:
`R_max(tree, d) = 1 + ∑_{d'=1}^{d-1} (C(tree, d') - 1)`. -/
def mchgRMax (tree d : ℕ) : ℕ :=
  1 + ((List.range (d - 1)).map fun k => mchgCap tree (k + 1) - 1).sum

/-- Positions extracted per `E2` draw for WHIR tree `tree` (`[5, 5, 6]`). -/
def mchgDrawC : ℕ → ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 6
  | _ => 0

/-- Number of continuation draws after the ground PoW draw for WHIR tree `tree` (`kq = [5, 4, 2]`). -/
def mchgDrawKq : ℕ → ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 2
  | _ => 0

/-- Additive tail margin `K = 24 · 185 = 4440` giving `(32/33)^K ≤ 2^-185` via `2 · 32^24 ≤ 33^24`. -/
def mchgTailK : ℕ := 4440

/-- Global PoW-passing query cap `P_max(tree) = 33 · 2^51 · T_q + 4440` (`= 33/32 · 2^120 · T_q / 2^64 + 4440`). -/
def mchgPMax (tree : ℕ) : ℕ :=
  33 * 2 ^ 51 * queryT.getD tree 0 + mchgTailK

/-- Ground-draw (`m = 0`) node load cap `L_0(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`):
`⌈33/32 · c · 2^120 · T_q/2^64 / 2^d⌉ + 4440` (`2^120/2^64 = 2^56`). -/
def mchgL0Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawC tree * 2 ^ 56 * queryT.getD tree 0
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-- Continuation-draw (`m = 1..kq`) node load cap `L_1(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`). -/
def mchgL1Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawKq tree * mchgDrawC tree * mchgPMax tree
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-- Total passing-node bin load cap `L_max(tree, d) = L_0(tree, d) + L_1(tree, d)` at `(tree, d, j)`. -/
def mchgLMax (tree d : ℕ) : ℕ := mchgL0Max tree d + mchgL1Max tree d

/-- **One coupled `(d, d + 1)` row** at width `b`, drifts `du`, `duNext`, reach `R` and load `L` (units of `2^-139`):
top band `fullBadU + 1024 + duNext ≤ 2046`; truncated `du + duNext ≤ 2046 − fullBadU` and
`2^139·R·L ≤ (2046 − fullBadU − du − duNext)·2^(8b)`. -/
def mchgRetroRowOK (b du duNext R L : ℕ) : Bool :=
  if b == 31 then
    decide (fullBadU + 1024 + duNext ≤ 2046)
  else
    decide (du + duNext ≤ 2046 - fullBadU) &&
      decide (2 ^ 139 * R * L ≤ (2046 - fullBadU - du - duNext) * 2 ^ (8 * b))

/-- Coupled `(d, d + 1)` per-query drift check (`fullBad` + `PTop`/`BadRetro` + `δ(d) + δ(d+1) ≤ 2046 · 2^-139`):
- Top band `b = 31`: `fullBadU + 1024 + δ(d+1) ≤ 2046` (`PTop` charges `2^120/2 · 2^8/2^256 = 1024 · 2^-139`, plus the
  parent `H_C` drift at `d + 1`).
- Truncated `b < 31`: `δ(d) + δ(d+1) ≤ 2046 − fullBadU` and
  `2^139 · R_max · L_max ≤ (2046 − fullBadU − δ(d) − δ(d+1)) · 2^(8·b)`. -/
def mchgRetroDepthOK (tree d : ℕ) : Bool :=
  mchgRetroRowOK (mchgBytes tree d) (mchgDeltaAt tree d) (mchgDeltaAt tree (d + 1)) (mchgRMax tree d) (mchgLMax tree d)

/-- **The largest number of cap digests per message** the `d = 0` root row admits: a 69-byte MCHG root query is
compared with up to `N·|L| ≤ N·2^120` cap digests (`N` per earlier message), `8·N` units of `2^-139` (`BadRootCap`). -/
def mchgCapNMax : ℕ := 124

/-- The deployed formats' cap digests per message fit the root row. The format walker (`Lvm6Fmt.offsF`) gives
`N = capNF = 32` for both shapes (a node message carries one cap: `P17`'s largest, `2^5` digests, in its 1024-byte
segment; shape B one root); `56` would be the sum of `P17S`'s three caps, never in one message. The binding instance
is `KCertMchg.capN_le` at `capNF` (`CombinedCert.KMcompactG`). -/
theorem capN_deployed_le : 32 ≤ mchgCapNMax ∧ 56 ≤ mchgCapNMax := by decide

/-- **The `d = 0` root row** of tree `tree`: `fullBadU + 1024 + 8·N + δ(1) ≤ 2046` (`PTop`, the root cap hits
`BadRootCap` at `N` cap digests per message, the `H_C` drift at depth `1`). -/
def mchgRootRowOK (N tree : ℕ) : Bool :=
  decide (fullBadU + 1024 + 8 * N + mchgDeltaAt tree 1 ≤ 2046)

/-- Full kernel check of the `MCHG-Merkle` schedule: shapes, allowed byte widths (`{31, 30, 29}`),
`H_C` supporting-tangent caps, total truncated depths `≤ 64`, coupled `(d, d+1)` retroactive+`H_C` drift,
depth-1 top band (`mchgBytes tree 1 = 31`), the `d = 0` root row at `mchgCapNMax` cap digests, and multi-valued opening multiplier `(1 + ΔA_i / 2^H_i)^w_i ≤ 2`. -/
def mchgOK : Bool :=
  mchgBytesList.length == 3 &&
    decide (mchgTruncCount ≤ 64) &&
    (List.range 3).all fun i =>
      let lv := levels.getD i (0, 0, 0, 0, [])
      let H := lv.1 + lv.2.1
      let row := mchgBytesList.getD i []
      let w := queries.getD i 0
      row.length == H &&
        (mchgBytes i 1 == 31) &&
        mchgRootRowOK mchgCapNMax i &&
        row.all (fun b => (b == 31 || b == 30 || b == 29) &&
          mchgDepthOK b (mchgCapOfBytes b)) &&
        (List.range H).all (fun k => mchgRetroDepthOK i (k + 1)) &&
        decide ((2 ^ H + deltaA i) ^ w ≤ 2 * (2 ^ H) ^ w)

theorem mchg_ok : mchgOK = true := by decide +kernel
theorem deltaA_eq : (List.range 3).map deltaA = [4780, 7620, 922] := by decide +kernel
theorem aEff_eq : (List.range 3).map aEff = [750333, 140734, 25456] := by decide +kernel
theorem mchgTruncCount_eq : mchgTruncCount = 22 := by decide +kernel

/-- Controls for the depth check: the deployed caps pass (`C = 10` at `30 B` with slope `4`, `C = 365` at `29 B` with
slope `20`); one cap less fails on the tangent row (`C = 9` at slope `3`, `C = 364` at slope `20`), slope `19` fails
`C ≤ ln²` at `C = 365`, and zero drift fails the drift row. -/
theorem mchgDepthOKL_ctl :
    mchgDepthOKL 30 10 4 1 1 = true ∧ mchgDepthOKL 29 365 20 1 1 = true ∧
    mchgDepthOKL 30 9 3 1 1 = false ∧ mchgDepthOKL 29 364 20 1 1 = false ∧
    mchgDepthOKL 29 365 19 1 1 = false ∧ mchgDepthOKL 30 10 4 1 0 = false ∧
    mchgDepthOK 30 10 = true ∧ mchgDepthOK 29 365 = true ∧ mchgDepthOK 31 1 = true ∧
    mchgDepthOK 30 9 = false ∧ mchgDepthOK 29 364 = false ∧ mchgDepthOK 31 2 = false := by
  decide +kernel

/-- Negative control: the `2^96` schedule's rows (`28 B` top band at `C = 1`, `26 B`/`C = 2`/`11/10`/`282` u,
`25 B`/`C = 4`/`2`/`11` u, `24 B`/`C = 11`/`4`/`431` u) all fail the depth check at `2^120`. -/
theorem mchg_old_table_fails :
    mchgDepthOK 28 1 = false ∧ mchgDepthOKL 26 2 11 10 282 = false ∧ mchgDepthOKL 25 4 2 1 11 = false ∧
      mchgDepthOKL 24 11 4 1 431 = false := by
  decide +kernel

/-- Controls for the coupled row and the root row: the top band passes at `δ(d+1) = 998` and fails at `999`; a
truncated row fails when its load is doubled past the slack; the root row passes at `N = 124` and fails at `N = 125`. -/
theorem mchgRetroRowOK_ctl :
    mchgRetroRowOK 31 0 998 0 0 = true ∧ mchgRetroRowOK 31 0 999 0 0 = false ∧
    mchgRetroRowOK 30 1 1 1 (2 ^ 111) = true ∧ mchgRetroRowOK 30 1 1 1 (2 ^ 112) = false ∧
    mchgRetroRowOK 30 2045 1 0 0 = false ∧
    mchgRootRowOK 124 0 = true ∧ mchgRootRowOK 125 0 = false ∧ mchgRootRowOK 32 2 = true := by
  decide +kernel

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

/-- Level 0's inverse-rate exponent on the slack ladder (`rate0 = 10`, `2^26`-point domain). -/
def rate0S : ℕ := 7

/-- The slack ladder's shape. -/
def shapeOKS : Bool := shapeOKOf rate0S levels

/-- Control: `shapeOKOf` is not vacuous. -/
theorem shapeOKOf_ctl : shapeOKOf rate0S levels.dropLast = false ∧ shapeOKOf rate0S [] = false ∧
    shapeOKOf 9 levels = false := by decide +kernel

/-- The slack ladder's level shapes `(κ, R, k)`: rate jump `R = [10, 13, 15]` on folds `[6, 4, 4]`. -/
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

/-- Level `i`'s rows at `J₀` stacked claims and `s` OOD samples (evaluated at `A_eff = A_end + ΔA`). -/
def levelOKS (J₀ s i : ℕ) : Bool :=
  levelRoundsOKB (lvAt i) (foldNeed.getD i 0) && admitsT (foldNeed.getD i 0) (foldT.getD i 0) &&
    listOKS J₀ (i == 0) (lvAt i) (oodT.getD i 0) &&
    queryOKT (lvAt i) (deltaA i) (queries.getD i 0) s (nextList i) (queryT.getD i 0)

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

/-- The batch row at level 0's list (`944`): `(7 + 0 − 1)·944 = 5,664` holds at `batchT` and fails at `batchT + 1`. -/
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

/-- Control: each query row holds at its `T` (at `A_eff`) and fails at `T + 1`. -/
theorem queryT_succ_fails : (List.range 3).all (fun i ↦
    qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) (aEff i) &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (aEff i)) = true := by
  decide +kernel

/-- Control: each query row fails at `A_eff + 1` at its `T`. -/
theorem queryA_succ_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) (aEff i + 1)) = true := by
  decide +kernel

/-- Control: one query fewer fails at each level's `T` (at `A_eff`). -/
theorem query_pred_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0 - 1) oodSamples (queryT.getD i 0) (aEff i)) = true := by
  decide +kernel

/-- Control (B_OOD2, `s = 1` vs `s = 2`): at `T + 1` levels 0 and 1 hold with `s = 1` and fail with `s = 2`. -/
theorem query_s1_s2_ctl : oodSamples = 2 ∧ (List.range 2).all (fun i ↦
    qRowAt i (queries.getD i 0) 1 (queryT.getD i 0 + 1) (aEff i) &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (aEff i)) = true := by
  decide +kernel

/-- The rows read the next level's list. -/
theorem query_rows_lists : nextList 0 = 1029 ∧ nextList 1 = 869 ∧ nextList 2 = 0 := by
  decide +kernel

/-- The schedule's bits of the thresholds: fold `12, 12, 12`, query `24, 21, 20`, batch `13`, OOD `0`. -/
theorem tBits_eq : foldT.map tBits = [12, 12, 12] ∧ queryT.map tBits = [24, 21, 20] ∧ tBits batchT = 13 ∧
    oodT.map tBits = [0, 0, 0] := by
  decide +kernel

/-- Each threshold sits in `[2^(64−g), 2^(65−g))`. -/
theorem tBits_bracket : (foldT ++ queryT ++ [batchT]).all
    (fun T ↦ decide (2 ^ (64 - tBits T) ≤ T ∧ T < 2 ^ (65 - tBits T))) = true := by
  decide +kernel

end Lvm6.Params17BS
