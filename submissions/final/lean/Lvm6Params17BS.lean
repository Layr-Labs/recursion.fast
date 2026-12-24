-- Shape B slack ledger at `M = 22` (`43L-ZeroQ-MCHG-262523-Nb`, logCap `2^120`: exact `εIB = 2023·2^-139`, MCHG-Merkle
-- nibble-granular `248 … 224`-bit labels):
-- `fold = [6, 4, 4]`, `R = [7, 10, 14]`, `ht = [23, 22, 22]`, `queries = [30, 21, 16]`, `J₀ = 7`, `RSN = 0`, `s = 2`.
import Lvm6Params17B
import Mathlib.Basic.ENNReal.Inv

/-!
# The slack ledger of shape B (`Params17BS`, `M = 22`, `εIB = 2023·2^-139`, logCap `2^120`)

Every group whose challenges are bad with probability `c/|E|` (`|E| = 2^128`) with PoW lane `< T`
(probability `T/2^64`) is admitted iff `2048·c·T ≤ 2023·2^64` (`admitsT`, escape `≤ 2023·2^-139 = εIB`).
The remaining `25·2^-139` splits across `BadOff` (`≤ 2^-150 < 1·2^-139`, Chernoff bin-load tail)
and the full-digest charge (`fullBadU = 24` units: `3·2^120` per-query targets of `2^256`);
truncated hits are charged inside `μMchg` by the mean-charging bank
(`41` truncated depths across the 3 WHIR trees; every node row and the root row clear
`(2046 − fullBadU)·2^-139`, `mchgOKMC`).

* **B_J0**: `J₀ = 7` stacked claims (2 OOD + 2 sponge + 1 accumulator leaf claim + 1 typed region total +
  1 Frobenius bundle claim), no ring-switch map (`RSN = 0`), batch threshold `batchT = 3217084055851169`.
* **B_OOD2**: two independent OOD points per level (`s = 2`), `2048·C(ℓ, 2)·μ²·T ≤ 2023·2^192` at `T = 2^64`.
* **B_FRAC**: fractional PoW thresholds `foldT`, `queryT`, `batchT` (tight: `T + 1` fails on every row).
* **B_FOLDG**: fold needs `[3193, 3196, 3200]` (`≤ foldBudget 12 = 3,200`).
* **MCHG-Merkle, mean charging** (scaraven's), nibble-granular widths: per-depth truncation to `t ∈ {248, 244, …, 224}`
  bits (`248` to depth `6 / 7 / 8`, then `244, 240, 236, 232, 228, 224` bands); hits are capped per truncated depth by
  `mchgHitCap` (`BadHitK`) and paid by the bank; the query rows are charged at `A_end` with multiplier `1` (no `ΔA`).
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

/-- **The query message at multipliers** `m₁ = m1n/m1d` on the agreement term and `m₂ = m2n/m2d` on the row term:
`2048·T·[m₁·(Aeff − 1)^w·2^128 + m₂·(w + s)·ℓ'·n^w] ≤ εIBU·2^64·n^w`, i.e. the group's escape is at most
`εIBU·2^-139`. -/
def queryMsgOKG (m1n m1d m2n m2d κ R Aeff w s ℓ' T : ℕ) : Bool :=
  let n := roundN κ R
  decide (2048 * T * (m1n * m2d * (Aeff - 1) ^ w * qE + m2n * m1d * (w + s) * ℓ' * n ^ w) ≤
    εIBU * m1d * m2d * 2 ^ 64 * n ^ w)

/-- Level `i`'s queries at agreement `A_end` and threshold `T` clear the query row at multipliers `1, 1`
(`queryMsgOKG 1 1 1 1`), and one fewer would not. -/
def queryOKTG (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w s ℓ' T : ℕ) : Bool :=
  queryMsgOKG 1 1 1 1 lv.1 lv.2.1 lv.2.2.2.1 w s ℓ' T && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOKG 1 1 1 1 lv.1 lv.2.1 lv.2.2.2.1 (w - 1) s ℓ' T)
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
    (8, 14, 4, 35000, [(55, 45589, 34977), (55, 45589, 34978), (55, 45589, 34979),
      (55, 45589, 34980)])]

/-- Queries per level (`30, 21, 16` on `R = [7, 10, 14]`). -/
def queries : List ℕ := [30, 21, 16]

/-- **The fold rounds' need `b`** per level (`3193, 3196, 3200`). -/
def foldNeed : List ℕ := [3193, 3196, 3200]

/-- **The fold thresholds**: largest `T` with `2048·b·T ≤ 2023·2^64`. -/
def foldT : List ℕ := [5706722233742883, 5701365485713713, 5694238778856570]

/-- **The OOD thresholds**: `2^64` (grind 0) at §6.1 and at levels 1 and 2. -/
def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]

/-- **The query thresholds**: per tree the largest `T` with the query row at `A_end` and multiplier `1` (the bank
pays the ambiguity of multi-valued openings). -/
def queryT : List ℕ := [1835111359556, 1567002504826, 96920246394096]

/-- **The MCHG query thresholds**: the PoW threshold of each tree's query group as the Merkle bank charges it
(trees 0 and 1: `queryT`; tree 2: H-PQ2's level-2 query group, `T = 2^53`, 11 bits). -/
def mchgQT : List ℕ := [1835111359556, 1567002504826, 2 ^ 53]

/-- **The MCHG agreement bounds**: `A_end` of trees 0 and 1, H-PQ2's level-2 threshold `Θ = 512` for tree 2. -/
def mchgAT : List ℕ := [745553, 133114, 512]

/-- **The MCHG query counts**: `30, 21` for trees 0 and 1, H-PQ2's `t = 9` for tree 2. -/
def mchgWT : List ℕ := [30, 21, 9]

/-- **The batch threshold**: largest `T` with `2048·(J₀ + RSN − 1)·ℓ₀·T ≤ 2023·2^64` (`6·944 = 5,664`). -/
def batchT : ℕ := 3217084055851169

/-! ## MCHG-Merkle nibble-granular height-graded truncation schedule (`248 … 224` bits, `H_C` + Coupled `(d, d+1)`) -/

/-- Per-tree, per-depth label width in **bits** (a multiple of `4`): `248` (the top band) to depth `6 / 7 / 8`, then
the nibble bands `244 / 240 / 236 / 232 / 228 / 224` (`41` truncated depths; tree 2 at H-PQ2's `Θ = 512`, `t = 9` keeps `248` to depth 13). -/
def mchgBitsList : List (List ℕ) :=
  [[248, 248, 248, 248, 248, 248, 244, 240, 240, 240, 236, 236, 236, 236, 232, 232, 232, 232, 228, 228, 228, 228, 224],
   [248, 248, 248, 248, 248, 248, 248, 244, 240, 240, 240, 236, 236, 236, 236, 232, 232, 232, 232, 228, 228, 228],
   [248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 244, 244, 240, 240, 240, 236, 236, 236, 236]]

/-- Label width in bits at `(tree, d)` (`d = 0` is the untrimmed `256`-bit root; `d ∈ 1..H` reads `mchgBitsList`). -/
def mchgBits (tree d : ℕ) : ℕ :=
  if d = 0 then 256 else (mchgBitsList.getD tree []).getD (d - 1) 248

/-- Total number of truncated (`< 248` bits) depths across all 3 WHIR trees (`17 + 15 + 9 = 41 ≤ 64`). -/
def mchgTruncCount : ℕ :=
  (mchgBitsList.map fun row => (row.filter fun b => decide (b < 248)).length).sum

/-- Positions extracted per `E2` draw for WHIR tree `tree` (`[5, 5, 5]`). -/
def mchgDrawC : ℕ → ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | _ => 0

/-- Number of continuation draws after the ground PoW draw for WHIR tree `tree` (`kq = [5, 4, 1]`; tree 2: H-PQ2's
level-2 query group `G D(1)`, 2 position draws for `t = 9`, FORMAT-HPQ2 §1; the leader's was `3`). -/
def mchgDrawKq : ℕ → ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 1
  | _ => 0

/-- Additive tail margin `K = 24 · 185 = 4440` giving `(32/33)^K ≤ 2^-185` via `2 · 32^24 ≤ 33^24`. -/
def mchgTailK : ℕ := 4440

/-- Global PoW-passing query cap `P_max(tree) = 33 · 2^51 · T_q + 4440` (`= 33/32 · 2^120 · T_q / 2^64 + 4440`). -/
def mchgPMax (tree : ℕ) : ℕ :=
  33 * 2 ^ 51 * mchgQT.getD tree 0 + mchgTailK

/-- Ground-draw (`m = 0`) node load cap `L_0(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`):
`⌈33/32 · c · 2^120 · T_q/2^64 / 2^d⌉ + 4440` (`2^120/2^64 = 2^56`). -/
def mchgL0Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawC tree * 2 ^ 56 * mchgQT.getD tree 0
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-- Continuation-draw (`m = 1..kq`) node load cap `L_1(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`). -/
def mchgL1Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawKq tree * mchgDrawC tree * mchgPMax tree
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-- Total passing-node bin load cap `L_max(tree, d) = L_0(tree, d) + L_1(tree, d)` at `(tree, d, j)`. -/
def mchgLMax (tree d : ℕ) : ℕ := mchgL0Max tree d + mchgL1Max tree d

/-- **The largest number of cap digests per message** the `d = 0` root row admits: a 69-byte MCHG root query is
compared with up to `N·|L| ≤ N·2^120` cap digests (`N` per earlier message), `8·N` units of `2^-139` (`BadRootCap`). -/
def mchgCapNMax : ℕ := 124

/-- The deployed formats' cap digests per message fit the root row. The format walker (`Lvm6Fmt.offsF`) gives
`N = capNF = 32` for both shapes (a node message carries one cap: `P17`'s largest, `2^5` digests, in its 1024-byte
segment; shape B one root); `56` would be the sum of `P17S`'s three caps, never in one message. The binding instance
is `KCertMchg.capN_le` at `capNF` (`CombinedCert.KMcompactG`). -/
theorem capN_deployed_le : 32 ≤ mchgCapNMax ∧ 56 ≤ mchgCapNMax := by decide

theorem mchgTruncCount_eq : mchgTruncCount = 41 := by decide +kernel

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
    [(16, rate0S, 6), (12, 10, 4), (8, 14, 4)] := by decide +kernel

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

/-- Level `i`'s rows at `J₀` stacked claims and `s` OOD samples (query row at `A_end`, multiplier `1`). -/
def levelOKS (J₀ s i : ℕ) : Bool :=
  levelRoundsOKB (lvAt i) (foldNeed.getD i 0) && admitsT (foldNeed.getD i 0) (foldT.getD i 0) &&
    listOKS J₀ (i == 0) (lvAt i) (oodT.getD i 0) &&
    queryOKTG (lvAt i) (queries.getD i 0) s (nextList i) (queryT.getD i 0)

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

/-- The lists `ℓ(A_end − k, d)`: `944, 1029, 1052`. -/
theorem lists_eq : levels.map listOf = [944, 1029, 1052] := by decide +kernel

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

/-- The two-sample OOD rows at grind 0 (`T = 2^64`): `2048·C(944, 2)·22²`, `2048·C(1029, 2)·16²`, `2048·C(1052, 2)·12²`. -/
theorem oodPairRows : oodPairOK 944 22 (2 ^ 64) = true ∧ oodPairOK 1029 16 (2 ^ 64) = true ∧
    oodPairOK 1052 12 (2 ^ 64) = true := by
  decide +kernel

/-- The OOD rows' `(ℓ, μ)` are the ladder's, and `oodT` is `2^64` at every level. -/
theorem oodRows_data : (List.range 3).map (fun i ↦ (listOf (lvAt i), (lvAt i).1 + (lvAt i).2.2.1)) =
    [(944, 22), (1029, 16), (1052, 12)] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] := by
  decide +kernel

/-- Control (B_OOD2): with one sample the same OOD rows fail at grind 0. -/
theorem oodSingle_grind0_fails : (List.range 3).all (fun i ↦
    !admits (listOf (lvAt i) * (listOf (lvAt i) - 1) / 2 * ((lvAt i).1 + (lvAt i).2.2.1)) 0) = true := by
  decide +kernel

/-- Control: the two-sample OOD row is not vacuous. -/
theorem oodPair_large_fails : oodPairOK (2 ^ 62) 22 (2 ^ 64) = false := by decide +kernel

/-- Level `i`'s query message as `whirOKS` checks it (multipliers `1, 1`). -/
def qRowAt (i w s T A : ℕ) : Bool := queryMsgOKG 1 1 1 1 (lvAt i).1 (lvAt i).2.1 A w s (nextList i) T

/-- Control: each query row holds at its `T` (at `A_end`) and fails at `T + 1`. -/
theorem queryT_succ_fails : (List.range 3).all (fun i ↦
    qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- Control: each query row fails at `A_end + 1` at its `T`. -/
theorem queryA_succ_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) ((lvAt i).2.2.2.1 + 1)) = true := by
  decide +kernel

/-- Control: one query fewer fails at each level's `T` (at `A_end`). -/
theorem query_pred_fails : (List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0 - 1) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- Control (B_OOD2, `s = 1` vs `s = 2`): at `T + 1` levels 0 and 1 hold with `s = 1` and fail with `s = 2`. -/
theorem query_s1_s2_ctl : oodSamples = 2 ∧ (List.range 2).all (fun i ↦
    qRowAt i (queries.getD i 0) 1 (queryT.getD i 0 + 1) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1) = true := by
  decide +kernel

/-- The rows read the next level's list. -/
theorem query_rows_lists : nextList 0 = 1029 ∧ nextList 1 = 1052 ∧ nextList 2 = 0 := by
  decide +kernel

/-- The schedule's bits of the thresholds. -/
theorem tBits_eq : foldT.map tBits = [12, 12, 12] ∧ queryT.map tBits = [24, 24, 18] ∧ tBits batchT = 13 ∧
    oodT.map tBits = [0, 0, 0] := by
  decide +kernel

/-- Each threshold sits in `[2^(64−g), 2^(65−g))`. -/
theorem tBits_bracket : (foldT ++ queryT ++ [batchT]).all
    (fun T ↦ decide (2 ^ (64 - tBits T) ≤ T ∧ T < 2 ^ (65 - tBits T))) = true := by
  decide +kernel

/-! ## Mean charging: hit-step cap, the Fiat-Shamir query row, the schedule and the node rows -/

/-- **Hit-step cap** at a truncated depth of width `b` bits: `⌈3·2^240/2^(b+1)⌉ + 185`, the base-2 Chernoff cap
(`chernoff2_tail_le`) at mean `M·p = logCap·logCap/2^b` with tail `2^-185` (`187` at `240`, `209` at `236`, `569` at
`232`, `6,329` at `228`, `98,489` at `224` bits). `2^240 = logCap²` is `logCap_sq` in `BipartiteMerkle`. -/
def mchgHitCap (b : ℕ) : ℕ := (3 * 2 ^ 240 + 2 ^ (b + 1) - 1) / 2 ^ (b + 1) + 185

/-- `mchgHitCap` at deployed widths, and its tail inequality is tight: `A = cap − 185` is the least integer with
`3·2^240 ≤ 2·A·2^b` at `240` and `232` bits; the nibble bands' caps. -/
theorem mchgHitCap_ctl :
    mchgHitCap 240 = 187 ∧ mchgHitCap 232 = 569 ∧
    3 * 2 ^ 240 ≤ 2 * (mchgHitCap 240 - 185) * 2 ^ 240 ∧ ¬ 3 * 2 ^ 240 ≤ 2 * (mchgHitCap 240 - 186) * 2 ^ 240 ∧
    3 * 2 ^ 240 ≤ 2 * (mchgHitCap 232 - 185) * 2 ^ 232 ∧ ¬ 3 * 2 ^ 240 ≤ 2 * (mchgHitCap 232 - 186) * 2 ^ 232 ∧
    mchgHitCap 244 = 186 ∧ mchgHitCap 236 = 209 ∧ mchgHitCap 228 = 6329 ∧ mchgHitCap 224 = 98489 := by
  decide +kernel

/-- Tree `i`'s query row at threshold `T`: `w_i` queries after `s` OOD claims, next list `ℓ'_i`, agreement `A_end`. -/
def queryRowMC (i T : ℕ) : Bool :=
  let lv := lvAt i
  queryMsgOKG 1 1 1 1 lv.1 lv.2.1 lv.2.2.2.1 (queries.getD i 0) oodSamples (nextList i) T

/-- **FS-row control (tight)**: each `queryT` clears its row and `T + 1` does not, so the FS class of the ledger is
exactly `εIBU + fullBadU = 2047` units and the per-query total with `BadOff` is `2048·2^-139 = 2^-128`. -/
theorem queryTMC_ctl :
    (List.range 3).all (fun i => queryRowMC i (queryT.getD i 0) && !queryRowMC i (queryT.getD i 0 + 1)) = true ∧
      εIBU + fullBadU + 1 = 2048 := by
  decide +kernel

/-! ## 2. The schedule -/

/-- Height `H_i = κ_i + R_i` of WHIR tree `i`. -/
def whirH (i : ℕ) : ℕ := (lvAt i).1 + (lvAt i).2.1
/-- Agreement bound `A_i` (`A_end` of `levels[i]`). -/
def whirA (i : ℕ) : ℕ := mchgAT.getD i 0
/-- Queries `w_i` of tree `i`. -/
def whirW (i : ℕ) : ℕ := mchgWT.getD i 0

/-- Leaves under one depth-`d` node of tree `i`: `2^(H_i − d)` (what one hit step can make ambiguous). -/
def mchgSpan (i d : ℕ) : ℕ := 2 ^ (whirH i - d)

/-- The hit-step cap at depth `k` of tree `i` if `k` is truncated, else `0` (`248`-bit depths have no hit under
`¬ BadTop`). -/
def mchgCapAtMC (i k : ℕ) : ℕ :=
  if mchgBits i k < 248 then mchgHitCap (mchgBits i k) else 0

/-- Reachable digests at one node of depth `d` of tree `i` off `BadOff`: `1 + Σ_{k<d} mchgHitCap(b_k)` over the
truncated depths above (U4). -/
def mchgRMaxMC (i d : ℕ) : ℕ := 1 + ((List.range (d - 1)).map fun k => mchgCapAtMC i (k + 1)).sum

/-- Largest row excess of tree `i` off `BadOff` (U3): `Σ_k mchgHitCap(b_k)·2^(H − k)` over the truncated depths. -/
def mchgYMax (i : ℕ) : ℕ := ((List.range (whirH i)).map fun k => mchgCapAtMC i (k + 1) * mchgSpan i (k + 1)).sum

/-! ## 3. Node rows -/

/-- **β rows** of depth `d` at width `b` bits: `φ·N²/(4·2^b) ≤ 1` and `ψ·N²/(4·2^b) ≤ 1` (`N = logCap = 2^120`,
`N²/4` bounds `t·(N − t − 1)`), with `φ = ((a+s)/a)^w − 1`, `ψ = ((n+s)/n)^w − 1`, `a = A − 1`, `n = 2^H`,
`s = mchgSpan i d`. -/
def mchgBetaAt (i d b : ℕ) : Bool :=
  let w := whirW i; let a := whirA i - 1; let n := 2 ^ whirH i; let s := mchgSpan i d
  decide (((a + s) ^ w - a ^ w) * 2 ^ 240 ≤ a ^ w * 2 ^ (b + 2)) &&
  decide (((n + s) ^ w - n ^ w) * 2 ^ 240 ≤ n ^ w * 2 ^ (b + 2))

/-- **Bank drift of one depth-`d` node query at width `b` bits** in units of `2^-139`, rounded up:
`⌈ε₁·β₁/u⌉ + ⌈ε₂·β₂/u⌉` with `ε₁ = T·a^w/(2^64·n^w)`, `ε₂ = T·(w + s')·ℓ'/2^192`, `β₁ = φ·2^240/2^(b+2)`,
`β₂ = ψ·2^240/2^(b+2)`. -/
def mchgBankU (i d b : ℕ) : ℕ :=
  let w := whirW i; let a := whirA i - 1; let n := 2 ^ whirH i; let s := mchgSpan i d
  let T := mchgQT.getD i 0; let l' := nextList i
  let c1n := T * ((a + s) ^ w - a ^ w) * 2 ^ 240 * 2 ^ 139; let c1d := 2 ^ 64 * n ^ w * 2 ^ (b + 2)
  let c2n := T * (w + oodSamples) * l' * ((n + s) ^ w - n ^ w) * 2 ^ 240 * 2 ^ 139
  let c2d := 2 ^ 192 * n ^ w * 2 ^ (b + 2)
  (c1n + c1d - 1) / c1d + (c2n + c2d - 1) / c2d

/-- **Targeted-rise row** at width `b` bits and reach `R`: `(R/2^b)·(ρ − 1) ≤ 2^-139` with
`ρ = ((a+s)/a)^w·((n+Y)/n)^w`, `Y = mchgYMax i`: the expected rise of the open query terms on one node query. -/
def mchgRiseAt (i d b R : ℕ) : Bool :=
  let w := whirW i; let a := whirA i - 1; let n := 2 ^ whirH i; let s := mchgSpan i d
  decide (2 ^ 139 * R * ((a + s) ^ w * (n + mchgYMax i) ^ w - a ^ w * n ^ w) ≤ a ^ w * n ^ w * 2 ^ b)

/-- **Node-query row of `(i, d)` at width `b` bits and reach `R`**: top band (`248`): `fullBadU + 1024 ≤ 2046`
(`PTop`); truncated: the β rows, the rise row, `fullBadU + bank + 1 ≤ 2046` and the retro row
`2^139·R·L_max ≤ (2046 − fullBadU − bank − 1)·2^b`. -/
def mchgNodeRowAt (i d b R : ℕ) : Bool :=
  if 248 ≤ b then decide (fullBadU + 1024 ≤ 2046)
  else
    mchgBetaAt i d b && mchgRiseAt i d b R &&
    decide (fullBadU + mchgBankU i d b + 1 ≤ 2046) &&
    decide (2 ^ 139 * R * mchgLMax i d ≤ (2046 - fullBadU - mchgBankU i d b - 1) * 2 ^ b)

/-- The node row of `(i, d)` on the mean-charging schedule. -/
def mchgNodeRowOK (i d : ℕ) : Bool := mchgNodeRowAt i d (mchgBits i d) (mchgRMaxMC i d)

/-- **The `d = 0` root row**: `fullBadU + 1024 + 8·N ≤ 2046` (`PTop`, and `BadRootCap` at `N` cap digests per
message; no `H_C` drift term, which mean charging deletes). -/
def mchgRootRowOKMC (N : ℕ) : Bool := decide (fullBadU + 1024 + 8 * N ≤ 2046)

/-- The admissible label widths in bits: the top band `248` and the nibble bands `244 … 224`. -/
def mchgWidthOK (b : ℕ) : Bool :=
  b == 248 || b == 244 || b == 240 || b == 236 || b == 232 || b == 228 || b == 224

/-- **Full kernel check of the mean-charging schedule**: three rows of the tree heights, widths in `mchgWidthOK`,
depth `1` at `248` bits, at most `64` truncated depths, the root row at `mchgCapNMax`, and every node row. -/
def mchgOKMC : Bool :=
  mchgBitsList.length == 3 && decide (mchgTruncCount ≤ 64) && mchgRootRowOKMC mchgCapNMax &&
    (List.range 3).all fun i =>
      let row := mchgBitsList.getD i []
      row.length == whirH i && (mchgBits i 1 == 248) &&
        row.all mchgWidthOK &&
        (List.range (whirH i)).all fun k => mchgNodeRowOK i (k + 1)

theorem mchgOKMC_ok : mchgOKMC = true := by decide +kernel

/-! ## 4. Controls -/

/-- β-row controls: tree 0 at depth `8` passes at `240` bits and fails at `236`; depth `7` fails at `240` and passes
at `244` (the band one level up). -/
theorem mchgBetaAt_ctl : mchgBetaAt 0 8 240 = true ∧ mchgBetaAt 0 8 236 = false ∧ mchgBetaAt 0 7 240 = false ∧
    mchgBetaAt 0 7 244 = true := by
  decide +kernel

/-- The shipped base-`33/32` caps at mean `2^(240−b)` (`⌈33·2^(240−b)/32⌉ + 4440`), for the retro control. -/
def mchgOldCap (b : ℕ) : ℕ := (33 * 2 ^ (240 - b) + 31) / 32 + mchgTailK

/-- Reach at `(i, d)` from the shipped base-`33/32` caps. -/
def mchgRMaxOld (i d : ℕ) : ℕ :=
  1 + ((List.range (d - 1)).map fun k =>
    if mchgBits i (k + 1) < 248 then mchgOldCap (mchgBits i (k + 1)) else 0).sum

/-- Node-row controls: with the base-`33/32` caps the retro part fails at `(2, 19)` and `(0, 19)`, which pass
with `mchgHitCap`; the row at tree 0 depth 7 fails at `240` bits. (With H-PQ2's tree-2 query group of `2` draws,
`mchgDrawKq 2 = 1`, the base caps pass at `(2, 20)`, the leader's second control point; CN-FMT moved it to `(0, 19)`.) -/
theorem mchgNodeRowAt_ctl :
    mchgNodeRowOK 2 19 = true ∧ mchgNodeRowAt 2 19 (mchgBits 2 19) (mchgRMaxOld 2 19) = false ∧
    mchgNodeRowOK 0 19 = true ∧ mchgNodeRowAt 0 19 (mchgBits 0 19) (mchgRMaxOld 0 19) = false ∧
    mchgNodeRowAt 0 7 240 (mchgRMaxMC 0 7) = false := by
  decide +kernel

/-- Root-row control: `124` cap digests per message pass, `125` fail. -/
theorem mchgRootRowOKMC_ctl : mchgRootRowOKMC 124 = true ∧ mchgRootRowOKMC 125 = false := by decide

/-- Value pins: bank units at a `236`- and a `240`-bit band, reach at the leaves of tree `0`, the largest row excess
of each tree, and the bin-load cap at `(1, 16)` and `(2, 17)` (values of the rows' Python port, `rf-h21/pins451.py`;
`mchgLMax 2 17` re-evaluated by CN-FMT at H-PQ2's `mchgDrawKq 2 = 1`, the leader's was `104523726363880838445095985841`). -/
theorem mchgMC_pins :
    mchgBankU 2 17 236 = 5856 ∧ mchgBankU 0 8 240 = 1329 ∧ mchgRMaxMC 0 23 = 29176 ∧ mchgRMaxMC 2 17 = 560 ∧
    mchgYMax 0 = 25079623 ∧ mchgYMax 1 = 6242119 ∧ mchgYMax 2 = 95503 ∧
    mchgLMax 1 16 = 45529968816764493433414322 ∧ mchgLMax 2 17 = 51862917661467591594894959281 := by
  decide +kernel

/-- Rise-row control: at the leaves of tree `0` with its reach `mchgRMaxMC 0 23`, the rise row passes at width `216`
bits and fails at `212`, so the conjunct is live (it is not binding at the schedule's widths `224`-`244`). -/
theorem mchgRiseAt_ctl :
    mchgRiseAt 0 23 216 (mchgRMaxMC 0 23) = true ∧ mchgRiseAt 0 23 212 (mchgRMaxMC 0 23) = false := by
  decide +kernel

/-- Retro-row boundary: the node row at `(1, 16)` (`232` bits) passes at reach `154219` and fails at `154220`; the
schedule's reach there is `mchgRMaxMC 1 16 = 1584`. -/
theorem mchgNodeRowAt_retro_ctl :
    mchgNodeRowAt 1 16 (mchgBits 1 16) 154219 = true ∧ mchgNodeRowAt 1 16 (mchgBits 1 16) 154220 = false ∧
    mchgRMaxMC 1 16 = 1584 := by
  decide +kernel

/-- Bank-budget conjunct, isolated: `fullBadU + bank + 1 ≤ 2046` holds at `(2, 17, 240)` and fails at `(0, 7, 240)`
(`mchgBankU 0 7 240 = 5810`). The whole node row cannot fail through this conjunct alone: wherever the β rows pass,
`bank ≤ ⌈ε₁⌉ + ⌈ε₂⌉` stays below the budget, so the negative is stated on the conjunct. -/
theorem mchgBank_conj_ctl :
    decide (fullBadU + mchgBankU 2 17 240 + 1 ≤ 2046) = true ∧ mchgBankU 0 7 240 = 5810 ∧
    decide (fullBadU + mchgBankU 0 7 240 + 1 ≤ 2046) = false := by
  decide +kernel

end Lvm6.Params17BS
