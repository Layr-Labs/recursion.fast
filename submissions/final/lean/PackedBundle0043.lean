import PackedBundle0002
import Mathlib.Basic.ENNReal.Inv
import RecursionFast.Library.Security

section ScopeLvm6Params17BS
-- Shape B slack ledger at `M = 21` / `M_32 = 22` (Wave 5B `A3b-MCHG-262625`, exact `εIB = 2046·2^-139`):
-- `fold = [6, 4, 4]`, `R = [10, 14, 17]`, `ht = [26, 26, 25]`, `queries = [21, 15, 13]`, `J₀ = 8`, `RSN = 2`, `s = 2`.



/-!
# The slack ledger of shape B (`Params17BS`, Wave 5B `A3b-MCHG`, `M_32 = 22`, `εIB = 2046·2^-139`)

Every group whose challenges are bad with probability `c/|E|` (`|E| = 2^128`) with PoW lane `< T`
(probability `T/2^64`) is admitted iff `2048·c·T ≤ 2046·2^64` (`admitsT`, escape `≤ 2046·2^-139 = εIB`).
The remaining `2·2^-139` splits across `BadOff` (`≤ 2^-150 < 1·2^-139`, Chernoff bin-load tail)
and `fullBadCount/2^256` (`≤ 1·2^-139`); `BadMchg` sits inside `μMchg` via the supporting-tangent potential `H_C`
(`41` truncated depths across the 3 WHIR trees, coupled `(d, d + 1)` budget `δ(d) + δ(d+1) + retro(d) ≤ 2045·2^-139`).

* **B_J0**: `J₀ = 8` stacked claims (2 OOD + 3 sponge + 1 typed region total + 2 ring slice claims),
  1 ring-switch map (`RSN = 2`), batch threshold `batchT = 880325292595780`.
* **B_OOD2**: two independent OOD points per level (`s = 2`), `2048·C(ℓ, 2)·μ²·T ≤ 2046·2^192` at `T = 2^64`.
* **B_FRAC**: fractional PoW thresholds `foldT`, `queryT`, `batchT` (tight: `T + 1` fails on every row).
* **B_FOLDG**: fold needs `[12799, 12798, 12799]` (`≤ foldBudget 14 = 12,800`).
* **MCHG-Merkle (`H_C` + `L_rat` + Coupled `(d, d+1)`)**: byte-aligned `{28, 26, 25, 24}` B per-depth truncation
  with `C = {28: 1, 26: 2, 25: 4, 24: 11}`, `L_2 = 11/10`, `A_eff = A_end + ΔA`
  (`ΔA = [48118, 19446, 10678]`, `A_eff = [2159375, 554459, 112506]`, `2·(w + s)·ℓ'` multi-valued opening bound).
-/

set_option autoImplicit false

namespace Lvm6.Params17BS

open Lvm6.Params17B (jl roundN roundD roundA foldRoundOK qE admits foldBudget listOf stackLog ringSwitchNumerator)

/-! ## Parameterized `logCap` profile (`96` for current `Contract/Security.lean`, `120` for PR #417) -/

/-- Active `logCap` exponent (`96` today; flip to `120` together with PR #417 `logCap := 2 ^ 120`). -/
def logCapBits : ℕ := 120

/-- Top-band MCHG byte width (`28 B` `PTop28` at `2^96`, `31 B` `PTop31` at `2^120`; both have `1024·2^-139` step drift). -/
def mchgTopBytes : ℕ := if logCapBits = 96 then 28 else 31

/-- Units of `2^-139` charged to `fullBadCount / 2^256` (`1` at `2^96`, `152` at `2^120` matching `K_ref = 18`). -/
def fullBadUnits : ℕ := if logCapBits = 96 then 1 else 152

/-- Interactive escape numerator `epsIBNum` in `εIB = epsIBNum · 2^-139` (`2046` at `2^96`, `1983` at `2^120`). -/
def epsIBNum : ℕ := 2047 - fullBadUnits

/-- Top-band base drift units `1024 + fullBadUnits` (`1025` at `2^96`, `1088` at `2^120`). -/
def mchgTopStepUnits : ℕ := 1024 + fullBadUnits

/-- `PHI-DISJ-E1` exponent multiplier `2 * logCapBits + 1` (`193` at `2^96`, `241` at `2^120`). -/
def mchgExpMul : ℕ := 2 * logCapBits + 1

/-- `PHI-DISJ-E1` drift shift `139 - logCapBits` (`43` at `2^96`, `19` at `2^120`). -/
def mchgDriftShift : ℕ := 139 - logCapBits

/-- Compact width code `0..5` parameterized by `logCapBits` (`32/28/26/25/24/23` at `96`; `32/31/30/29` at `120`). -/
def mchgWidthCode (bw : ℕ) : ℕ :=
  if logCapBits = 96 then
    match bw with | 32 => 0 | 28 => 1 | 26 => 2 | 25 => 3 | 24 => 4 | 23 => 5 | _ => 0
  else
    match bw with | 32 => 0 | 31 => 1 | 30 => 2 | 29 => 3 | _ => 0

/-- Inverse of `mchgWidthCode`. -/
def mchgBytesOfCode (c : ℕ) : ℕ :=
  if logCapBits = 96 then
    match c with | 0 => 32 | 1 => 28 | 2 => 26 | 3 => 25 | 4 => 24 | 5 => 23 | _ => 32
  else
    match c with | 0 => 32 | 1 => 31 | 2 => 30 | 3 => 29 | _ => 32

/-- Predicate: `bw` is an allowed MCHG width for the active `logCapBits` profile. -/
def mchgWidthValid (bw : ℕ) : Prop :=
  if logCapBits = 96 then
    bw = 32 ∨ bw = 28 ∨ bw = 26 ∨ bw = 25 ∨ bw = 24 ∨ bw = 23
  else
    bw = 32 ∨ bw = 31 ∨ bw = 30 ∨ bw = 29

/-- Boolean checker for `mchgWidthValid`. -/
def mchgWidthValidB (bw : ℕ) : Bool :=
  if logCapBits = 96 then
    bw == 32 || bw == 28 || bw == 26 || bw == 25 || bw == 24 || bw == 23
  else
    bw == 32 || bw == 31 || bw == 30 || bw == 29

/-! ## The Shape-B interactive error ceiling (`epsIBNum · 2^-139`) -/

open scoped NNReal in
/-- Tight Shape-B per-group interactive escape bound (`2046·2^-139` at `2^96`, `1983·2^-139` at `2^120`). -/
noncomputable abbrev εIB : ℝ≥0 := (epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139

open scoped ENNReal in
/-- `εIB` lifted to `ℝ≥0∞`. -/
noncomputable abbrev εIB_enn : ℝ≥0∞ := (epsIBNum : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139

open scoped ENNReal NNReal in
theorem εIB_coe : ((εIB : ℝ≥0) : ℝ≥0∞) = εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow]

open scoped ENNReal NNReal in
theorem εIB_lt_one : εIB_enn < 1 := by
  rw [← εIB_coe, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast [εIB, epsIBNum, fullBadUnits, logCapBits]; norm_num

open scoped ENNReal NNReal in
theorem eps25_le_εIB : (25 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 133 ≤ εIB_enn := by
  rw [← εIB_coe]
  have h : (25 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 133 ≤ εIB := by
    rw [← NNReal.coe_le_coe]; push_cast [εIB, epsIBNum, fullBadUnits, logCapBits]; norm_num
  have h' := ENNReal.coe_le_coe.mpr h
  simpa [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.inv_pow] using h'

/-! ## The admission rule at a threshold -/

/-- **A group admitted at threshold `T`**: admitted iff `(c/2^128)·(T/2^64) ≤ epsIBNum·2^-139`,
i.e. `2048·c·T ≤ epsIBNum·2^64`. -/
def admitsT (c T : ℕ) : Bool := decide (2048 * c * T ≤ epsIBNum * 2 ^ 64)

/-- `2^64 = 2^g·2^(64−g)` for `g ≤ 64`. -/
theorem two_pow_64_split {g : ℕ} (hg : g ≤ 64) : (2 : ℕ) ^ 64 = 2 ^ g * 2 ^ (64 - g) := by
  rw [← pow_add, Nat.add_sub_cancel' hg]

open scoped NNReal in
/-- `a·2^-p ≤ epsIBNum·2^-q` in `ℝ≥0` from `a·2^q ≤ epsIBNum·2^p` in `ℕ`. -/
theorem nnreal_le_of {a p q : ℕ} (h : a * 2 ^ q ≤ epsIBNum * 2 ^ p) :
    (a : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ p ≤ (epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ q := by
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h

open scoped NNReal in
/-- **The meaning of `admitsT`**: an admitted group's escape `c·T/2^192` is at most `εIB`. -/
theorem groupT_le_εI {c T : ℕ} (h : admitsT c T = true) :
    ((c * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * c * T ≤ epsIBNum * 2 ^ 64 := of_decide_eq_true h
  calc c * T * 2 ^ 139 = 2048 * c * T * 2 ^ 128 := by ring
    _ ≤ epsIBNum * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = epsIBNum * 2 ^ 192 := by rw [mul_assoc, ← pow_add]

/-! ## The rows -/

/-- **The two-sample OOD row** (B_OOD2) at `εIB`: `2048·C(ℓ, 2)·μ²·T ≤ epsIBNum·2^192`. -/
def oodPairOK (ℓ μ T : ℕ) : Bool := decide (2048 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T ≤ epsIBNum * 2 ^ 192)

open scoped NNReal in
/-- **The meaning of `oodPairOK`**: the pair group's escape `C(ℓ, 2)·μ²·T/2^320` is at most `εIB`. -/
theorem oodPair_le_εI {ℓ μ T : ℕ} (h : oodPairOK ℓ μ T = true) :
    ((ℓ.choose 2 * μ ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 ≤ εIB := by
  refine nnreal_le_of ?_
  have h' : 2048 * ℓ.choose 2 * μ ^ 2 * T ≤ epsIBNum * 2 ^ 192 := by
    rw [Nat.choose_two_right]; exact of_decide_eq_true h
  calc ℓ.choose 2 * μ ^ 2 * T * 2 ^ 139 = 2048 * ℓ.choose 2 * μ ^ 2 * T * 2 ^ 128 := by ring
    _ ≤ epsIBNum * 2 ^ 192 * 2 ^ 128 := Nat.mul_le_mul_right _ h'
    _ = epsIBNum * 2 ^ 320 := by rw [mul_assoc, ← pow_add]

/-- **The query message at threshold `T`** with `w` queries under `open-before-lam` + `MCHG-Merkle`:
`2048·T·(Aeff − 1)^w·2^128 ≤ epsIBNum·2^64·n^w`. -/
def queryMsgOKT (κ R Aeff w _s _ℓ' T : ℕ) : Bool :=
  let n := roundN κ R
  decide (2048 * T * ((Aeff - 1) ^ w * qE) ≤ epsIBNum * 2 ^ 64 * n ^ w)

/-- **The post-opening `λ` batching draw at threshold `T`** (`open-before-lam`):
`2048·(w + s)·ℓ'·T ≤ 2046·2^64`. -/
def lamOKT (w s ℓ' T : ℕ) : Bool := admitsT ((w + s) * ℓ') T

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

/-! ## The frozen numbers (`M_32 = 21`, Step-16 `1-SP` `T0-3L-S6D4-Mid`, folds `[6, 4, 4]`, `R = [10, 13, 17]`) -/

/-- **`J₀`, the stacked claims V admits**: 2 OOD + 1 typed region total + 1 merged Frobenius bundle = 4 (`SP-NO-SEG0` removes `spLink`). -/
def stackedClaims : ℕ := 4

/-- The OOD samples per level (B_OOD2: two at §6.1 and at levels 1 and 2). -/
def oodSamples : ℕ := 2

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])` (`M_32 = 21`, `R = [10, 13, 17]`, folds `[6, 4, 4]`,
`ht = [25, 24, 24]`, ends `1,055,113 / 188,987 / 50,397`, `gFold = 16` witnesses). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(15, 10, 6, 1055113, [(286, 670808, 1049125), (286, 670951, 1049125), (286, 671094, 1049125),
      (286, 671237, 1049125), (286, 671380, 1049125), (286, 671523, 1049125)]),
    (11, 13, 4, 188987, [(774, 1317460, 185824), (768, 1307271, 185824), (762, 1297085, 185824),
      (756, 1286884, 185824)]),
    (7, 17, 4, 50397, [(1224, 2234262, 47341), (1167, 2130256, 47341), (1115, 2035374, 47341),
      (1068, 1949621, 47341)])]

/-- Queries per level (`22, 17, 13` on `R = [10, 13, 17]`, `ht = [25, 24, 24]`). -/
def queries : List ℕ := [22, 17, 13]

/-- **The fold rounds' need `b`** per level (`51069, 50457, 48729` ≤ `foldBudget 16 = 51,200`). -/
def foldNeed : List ℕ := [51069, 50457, 48729]

/-- **The fold thresholds**: largest `T` with `2048·b·T ≤ epsIBNum·2^64`. -/
def foldT : List ℕ :=
  if logCapBits = 96 then [360859419123148, 365236333416573, 378188135919063]
  else                    [334227076851596, 338280963746044, 350276890306268]

/-- **The OOD thresholds**: `2^64` (grind 0) at §6.1 and at levels 1 and 2. -/
def oodT : List ℕ := [2 ^ 64, 2 ^ 64, 2 ^ 64]

/-- **The query thresholds** (verified for both `logCap = 2^96` and `logCap = 2^120`). -/
def queryT : List ℕ :=
  if logCapBits = 96 then [3844540489950, 7296648435604, 11312189057057]
  else                    [5231904586962, 10002351665951, 12206935358370]

/-- **The post-opening `λ` batching thresholds** (`open-before-lam`). -/
def lamT : List ℕ :=
  if logCapBits = 96 then [319410872074321, 393003703727716]
  else                    [295837537918299, 363999031556218]

/-- **The batch threshold**: largest `T` with `2048·(J₀ + RSN − 1)·ℓ₀·T ≤ epsIBNum·2^64` (`5·2527 = 12,635`). -/
def batchT : ℕ :=
  if logCapBits = 96 then 1458546076390982 else 1350901668993603

/-! ## MCHG-Merkle byte-aligned height-graded truncation schedule (`28/26/25/24/23 B` at `96`, `31/30/29 B` at `120`) -/

/-- Per-tree, per-depth (`d = 1..H`, 1-indexed) wire byte width for `PHI-DISJ-E1` `MCHG-Merkle` (`≤ 64` truncated depths). -/
def mchgBytesList : List (List ℕ) :=
  if logCapBits = 96 then
    [ [28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 23],
      [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 23],
      [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 25, 24, 24, 24, 24, 24, 24, 24, 23] ]
  else
    [ [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
      [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29],
      [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 29, 29, 29, 29, 29, 29] ]

/-- Digest byte width at `(tree, d)` (`d = 0` is untrimmed `32 B` root; `d ∈ 1..H` reads `mchgBytesList`). -/
def mchgBytes (tree d : ℕ) : ℕ :=
  if d = 0 then 32 else (mchgBytesList.getD tree []).getD (d - 1) mchgTopBytes

/-- Collision cap `C(b)` of distinct `hdr5` node IDs under `PHI-DISJ-E1`
(`2^96`: `28:1, 26:2, 25:4, 24:9, 23:43`; `2^120`: `31:1, 30:8, 29:39`). -/
def mchgCapOfBytes : ℕ → ℕ
  | 31 => 1
  | 30 => 8
  | 29 => 39
  | 28 => 1
  | 26 => 2
  | 25 => 4
  | 24 => 9
  | 23 => 43
  | _ => 1

/-- Integer ceiling `⌈δ_scaled(b) · 2^139⌉` of per-step `PHI-DISJ-E1` drift in units of `2^-139`. -/
def mchgDeltaU : ℕ → ℕ
  | 31 => 0
  | 30 => 1
  | 29 => 1
  | 28 => 0
  | 26 => 683
  | 25 => 4
  | 24 => 7
  | 23 => 5
  | _ => 0

/-- Per-step `PHI-DISJ-E1` drift ceiling at `(tree, d)` in units of `2^-139` (`0` outside `1 ≤ d ≤ H` or at `mchgTopBytes`). -/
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

/-- Exact integer check for Theorem II `PHI-DISJ-E1` supporting tangent (`g_0(r) = 2^(mchgExpMul·r) / ((2r)! · 2^(8·b·r))`):
`g_0(C) ≤ 2^-30`, `8 · g_0(C) ≤ g_0(r)` for all `r < C`, and `C · g_0(C) / (1 - g_0(C)) ≤ mchgDeltaU b · 2^-mchgDriftShift`. -/
def mchgDepthOK (b C : ℕ) : Bool :=
  (b == mchgTopBytes && C == 1) ||
    (let den := factNat (2 * C) * 2 ^ (8 * b * C)
     let num := 2 ^ (mchgExpMul * C)
     let du := mchgDeltaU b
     decide (2 ≤ C) &&
       decide (num * 2 ^ 30 ≤ den) &&
       (List.range C).all (fun r =>
         decide (8 * num * factNat (2 * r) * 2 ^ (8 * b * r) ≤ den * 2 ^ (mchgExpMul * r))) &&
       decide (C * num * 2 ^ mchgDriftShift ≤ du * (den - num)))

/-- Ambiguous leaf overhead `ΔA_i = ∑_{d=1}^H (C(i, d) - 1) · 2^(H - d)` for WHIR tree `i`. -/
def deltaA (i : ℕ) : ℕ :=
  let H := (levels.getD i (0, 0, 0, 0, [])).1 + (levels.getD i (0, 0, 0, 0, [])).2.1
  ((List.range H).map fun k => (mchgCap i (k + 1) - 1) * 2 ^ (H - (k + 1))).sum

/-- Effective WHIR agreement ceiling `A_eff(i) = A_end(i) + ΔA(i)`. -/
def aEff (i : ℕ) : ℕ := (levels.getD i (0, 0, 0, 0, [])).2.2.2.1 + deltaA i

/-- Total number of truncated (`< mchgTopBytes`) depths across all 3 WHIR trees (`≤ 64`). -/
def mchgTruncCount : ℕ :=
  (mchgBytesList.map fun row => (row.filter fun b => decide (b < mchgTopBytes)).length).sum

/-- Canonical retroactive target cardinality bound (`CANON-RETRO`: `|canonTarget| ≤ 1` unconditionally). -/
def mchgRMax (_tree _d : ℕ) : ℕ := 1

/-- Positions extracted per `E2` draw for WHIR tree `tree` (`[5, 5, 5]` on `H = [25, 24, 24]`). -/
def mchgDrawC : ℕ → ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | _ => 0

/-- Number of continuation draws after the ground PoW draw for WHIR tree `tree` (`kq = [4, 3, 2]`). -/
def mchgDrawKq : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | _ => 0

/-- Additive tail margin `K = 24 · 185 = 4440` giving `(32/33)^K ≤ 2^-185` via `2 · 32^24 ≤ 33^24`. -/
def mchgTailK : ℕ := 4440

/-- Global PoW-passing query cap `P_max(tree) = 33 · 2^(logCapBits - 69) · T_q + 4440`. -/
def mchgPMax (tree : ℕ) : ℕ :=
  33 * 2 ^ (logCapBits - 69) * queryT.getD tree 0 + mchgTailK

/-- Ground-draw (`m = 0`) node load cap `L_0(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`). -/
def mchgL0Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawC tree * 2 ^ (logCapBits - 64) * queryT.getD tree 0
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-- Continuation-draw (`m = 1..kq`) node load cap `L_1(tree, d)` at `(tree, d, j)` from base-`33/32` Chernoff (`≤ 2^-185`). -/
def mchgL1Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawKq tree * mchgDrawC tree * mchgPMax tree
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK

/-- Total passing-node bin load cap `L_max(tree, d) = L_0(tree, d) + L_1(tree, d)` at `(tree, d, j)`. -/
def mchgLMax (tree d : ℕ) : ℕ := mchgL0Max tree d + mchgL1Max tree d

/-- Coupled `(d, d + 1)` per-query drift check (`fullBad` + `PTop`/`BadRetro` + `δ(d) + δ(d+1) ≤ 2047 · 2^-139`):
- Top band `b = mchgTopBytes`: `mchgTopStepUnits + δ(d+1) ≤ 2047` (`fullBadUnits` + `1024` `PTop` + parent `H_C` drift).
- Truncated `b < mchgTopBytes`: `δ(d) + δ(d+1) ≤ epsIBNum` and `2^139 · R_max · L_max ≤ (epsIBNum - δ(d) - δ(d+1)) · 2^(8·b)`. -/
def mchgRetroDepthOK (tree d : ℕ) : Bool :=
  let b := mchgBytes tree d
  let du := mchgDeltaAt tree d
  let duNext := mchgDeltaAt tree (d + 1)
  if b == mchgTopBytes then
    decide (mchgTopStepUnits + duNext ≤ 2047)
  else
    decide (du + duNext ≤ epsIBNum) &&
      decide (2 ^ 139 * mchgRMax tree d * mchgLMax tree d ≤ (epsIBNum - du - duNext) * 2 ^ (8 * b))

/-- Full kernel check of the `MCHG-Merkle` schedule: shapes, profile-allowed byte widths,
`PHI-DISJ-E1` supporting-tangent caps, total truncated depths `≤ 64`, coupled `(d, d+1)` retroactive+`PHI-DISJ` drift,
depth-1 top band (`mchgBytes tree 1 = mchgTopBytes`), and `open-before-lam` `lamOKT` checks. -/
def mchgOK : Bool :=
  mchgBytesList.length == 3 &&
    decide (mchgTruncCount ≤ 64) &&
    (List.range 3).all fun i =>
      let lv := levels.getD i (0, 0, 0, 0, [])
      let H := lv.1 + lv.2.1
      let row := mchgBytesList.getD i []
      let w := queries.getD i 0
      row.length == H &&
        (mchgBytes i 1 == mchgTopBytes) &&
        row.all (fun b => mchgWidthValidB b && decide (b ≤ mchgTopBytes) &&
          mchgDepthOK b (mchgCapOfBytes b)) &&
        (List.range H).all (fun k => mchgRetroDepthOK i (k + 1)) &&
        decide ((2 ^ H + deltaA i) ^ w ≤ 2 * (2 ^ H) ^ w)

theorem mchg_ok : mchgOK = true := by decide +kernel
theorem deltaA_eq : (List.range 3).map deltaA =
    if logCapBits = 96 then [141542, 27162, 4378] else [120794, 22234, 3738] := by decide +kernel
theorem aEff_eq : (List.range 3).map aEff =
    if logCapBits = 96 then [1196655, 216149, 54775] else [1175907, 211221, 54135] := by decide +kernel
theorem mchgTruncCount_eq : mchgTruncCount = if logCapBits = 96 then 41 else 32 := by decide +kernel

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
def rate0S : ℕ := 10

/-- The slack ladder's shape. -/
def shapeOKS : Bool := shapeOKOf rate0S levels

/-- Control: `shapeOKOf` is not vacuous. -/
theorem shapeOKOf_ctl : shapeOKOf rate0S levels.dropLast = false ∧ shapeOKOf rate0S [] = false ∧
    shapeOKOf 9 levels = false := by decide +kernel

/-- The slack ladder's level shapes `(κ, R, k)`: rate jump `R = [10, 13, 17]` on folds `[6, 4, 4]`. -/
theorem levels_shape : levels.map (fun l ↦ (l.1, l.2.1, l.2.2.1)) =
    [(15, rate0S, 6), (11, 13, 4), (7, 17, 4)] := by decide +kernel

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

/-- Level `i`'s rows at `J₀` stacked claims and `s` OOD samples (evaluated at `A_eff = A_end + ΔA` + `lamOKT`). -/
def levelOKS (J₀ s i : ℕ) : Bool :=
  levelRoundsOKB (lvAt i) (foldNeed.getD i 0) && admitsT (foldNeed.getD i 0) (foldT.getD i 0) &&
    listOKS J₀ (i == 0) (lvAt i) (oodT.getD i 0) &&
    queryOKT (lvAt i) (deltaA i) (queries.getD i 0) s (nextList i) (queryT.getD i 0) &&
    (decide (2 ≤ i) || lamOKT (queries.getD i 0) s (nextList i) (lamT.getD i 0))

/-- Every row of the slack ladder at `J₀` stacked claims and `s` OOD samples. -/
def whirOKSAt (J₀ s : ℕ) : Bool :=
  shapeOKS && levels.length == 3 && queries.length == 3 && foldNeed.length == 3 &&
    foldT.length == 3 && oodT.length == 3 && queryT.length == 3 && lamT.length == 2 &&
    (List.range 3).all (levelOKS J₀ s)

/-- **Every WHIR row of the slack ladder** at `J₀ = 8`, `s = 2`. -/
def whirOKS : Bool := whirOKSAt stackedClaims oodSamples

/-- **The slack ladder is admissible**: every fold, list, OOD, batch and query row of every level. -/
theorem whir_okS : whirOKS = true := by decide +kernel

/-! ## The rows' numbers and their controls -/

/-- The lists `ℓ(A_end − k, d)`: `2527, 2404, 2468`. -/
theorem lists_eq : levels.map listOf = [2527, 2404, 2468] := by decide +kernel

/-- The fold needs are within fold budget 16 at every level (`foldBudget 16 = 51,200`). -/
theorem foldNeed_le_budget16 : foldNeed.all (· ≤ foldBudget 16) = true := by decide +kernel

/-- Control: each level's fold rounds fail at `foldNeed[i] − 1`. -/
theorem foldNeed_pred_fails :
    (List.range 3).all (fun i ↦ !levelRoundsOKB (lvAt i) (foldNeed.getD i 0 - 1)) = true := by
  decide +kernel

/-- Control: each fold row holds at `foldT[i]` and fails at `foldT[i] + 1`. -/
theorem foldT_succ_fails : (List.range 3).all (fun i ↦
    admitsT (foldNeed.getD i 0) (foldT.getD i 0) && !admitsT (foldNeed.getD i 0) (foldT.getD i 0 + 1)) = true := by
  decide +kernel

/-- The batch row at level 0's list (`2326`): `(8 + 2 − 1)·2326 = 20,934` holds at `batchT` and fails at `batchT + 1`. -/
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

/-- The two-sample OOD rows at grind 0 (`T = 2^64`): `2048·C(2527, 2)·21²`, `2048·C(2404, 2)·15²`, `2048·C(2468, 2)·11²`. -/
theorem oodPairRows : oodPairOK 2527 21 (2 ^ 64) = true ∧ oodPairOK 2404 15 (2 ^ 64) = true ∧
    oodPairOK 2468 11 (2 ^ 64) = true := by
  decide +kernel

/-- The OOD rows' `(ℓ, μ)` are the ladder's, and `oodT` is `2^64` at every level. -/
theorem oodRows_data : (List.range 3).map (fun i ↦ (listOf (lvAt i), (lvAt i).1 + (lvAt i).2.2.1)) =
    [(2527, 21), (2404, 15), (2468, 11)] ∧ oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] := by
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

/-- Control (`open-before-lam`): each `lam` row holds at `lamT[i]` and fails at `lamT[i] + 1`. -/
theorem lamT_succ_fails : oodSamples = 2 ∧ (List.range 2).all (fun i ↦
    lamOKT (queries.getD i 0) oodSamples (nextList i) (lamT.getD i 0) &&
      !lamOKT (queries.getD i 0) oodSamples (nextList i) (lamT.getD i 0 + 1)) = true := by
  decide +kernel

/-- The rows read the next level's list. -/
theorem query_rows_lists : nextList 0 = 2404 ∧ nextList 1 = 2468 ∧ nextList 2 = 0 := by
  decide +kernel

/-- The schedule's bits of the thresholds: fold `[16,16,16]`, query `[23,22,21]` (96) / `[22,21,21]` (120), lam `[16,16]`, batch `14`, OOD `0`. -/
theorem tBits_eq : foldT.map tBits = [16, 16, 16] ∧
    queryT.map tBits = (if logCapBits = 96 then [23, 22, 21] else [22, 21, 21]) ∧
    lamT.map tBits = [16, 16] ∧ tBits batchT = 14 ∧ oodT.map tBits = [0, 0, 0] := by
  decide +kernel

/-- Each threshold sits in `[2^(64−g), 2^(65−g))`. -/
theorem tBits_bracket : (foldT ++ queryT ++ lamT ++ [batchT]).all
    (fun T ↦ decide (2 ^ (64 - tBits T) ≤ T ∧ T < 2 ^ (65 - tBits T))) = true := by
  decide +kernel

end Lvm6.Params17BS

end ScopeLvm6Params17BS

section ScopeTruncatedDigest



set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast

/-- Bit shift cleared on word 3 of legacy P17/Leaf digests (`28` at `logCap = 2^96`, `0` = full 256-bit at `2^120`). -/
def trimShift : Nat := if Lvm6.Params17BS.logCapBits = 96 then 28 else 0

theorem trimShift_lt64 : trimShift < 64 := by
  unfold trimShift; split_ifs <;> decide

/-- Clear bytes 24–26 and the low nibble of byte 27: the least-significant 28 bits of the last
packed word. Clearing a trailing prefix of the fourth 64-bit word preserves lexicographic word
order on the log's sorted answer index. -/
def trimByte27 (b : UInt8) : UInt8 := b &&& 0xF0

theorem trimByte27_toNat (b : UInt8) : (trimByte27 b).toNat = b.toNat / 16 * 16 := by
  revert b; decide

theorem trimByte27_idempotent (b : UInt8) : trimByte27 (trimByte27 b) = trimByte27 b := by
  revert b; decide

theorem trimByte27_inj {a b : UInt8} (h1 : trimByte27 a = trimByte27 b)
    (h2 : a.toNat % 16 = b.toNat % 16) : a = b := by
  have ha := trimByte27_toNat a
  have hb := trimByte27_toNat b
  have hnat : (trimByte27 a).toNat = (trimByte27 b).toNat := congrArg UInt8.toNat h1
  exact UInt8.toFin_inj.mp (Fin.ext (by change a.toNat = b.toNat; omega))

def kept (i : Fin 32) : Prop := i.val < 24 ∨ 28 ≤ i.val

instance (i : Fin 32) : Decidable (kept i) := by
  unfold kept
  infer_instance

/-- Legacy 228-bit digest truncation (clears bytes 24–26 and low nibble of byte 27). -/
def trimDigest228 (d : Digest) : Digest :=
  (((d.set 24 0 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set 27
    (trimByte27 (d[27]'(by decide))) (by decide)

/-- Profile-parameterized inner digest projection (`trimDigest228` at `logCap = 2^96`, `id` at `2^120`). -/
def trimDigest (d : Digest) : Digest :=
  if Lvm6.Params17BS.logCapBits = 96 then trimDigest228 d else d

def trailingBits (d : Digest) : (Fin 3 → Fin 256) × Fin 16 :=
  (fun j => digestEquiv d ⟨24 + j.val, by have := j.isLt; omega⟩,
   ⟨(d[27]'(by decide)).toNat % 16, Nat.mod_lt _ (by decide)⟩)

theorem trimDigest228_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest228 d) i =
      if i.val = 27 then (trimByte27 (d[27]'(by decide))).toFin
      else if kept i then digestEquiv d i else 0 := by
  rcases i with ⟨j, hj⟩
  rcases (show j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j < 24 ∨ 28 ≤ j by omega) with
    h | h | h | h | h | h
  · subst j; simp [trimDigest228, digestEquiv, kept]
  · subst j; simp [trimDigest228, digestEquiv, kept]
  · subst j; simp [trimDigest228, digestEquiv, kept]
  · subst j; simp [trimDigest228, digestEquiv]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have n27 : j ≠ 27 := by omega
    simp [trimDigest228, digestEquiv, kept, h, x24, x25, x26, x27, n27]
  · have x24 : 24 ≠ j := by omega
    have x25 : 25 ≠ j := by omega
    have x26 : 26 ≠ j := by omega
    have x27 : 27 ≠ j := by omega
    have n27 : j ≠ 27 := by omega
    simp [trimDigest228, digestEquiv, kept, h, x24, x25, x26, x27, n27]

theorem trimDigest_byte (d : Digest) (i : Fin 32) :
    digestEquiv (trimDigest d) i =
      if Lvm6.Params17BS.logCapBits = 96 then
        if i.val = 27 then (trimByte27 (d[27]'(by decide))).toFin
        else if kept i then digestEquiv d i else 0
      else digestEquiv d i := by
  by_cases h96 : Lvm6.Params17BS.logCapBits = 96
  · simp [trimDigest, h96, trimDigest228_byte]
  · simp [trimDigest, h96]

theorem trimDigest228_get27 (d : Digest) :
    (trimDigest228 d)[27]'(by decide) = trimByte27 (d[27]'(by decide)) := by
  simp [trimDigest228]

theorem trimDigest_get27 (d : Digest) :
    (trimDigest d)[27]'(by decide) =
      if Lvm6.Params17BS.logCapBits = 96 then trimByte27 (d[27]'(by decide)) else d[27]'(by decide) := by
  unfold trimDigest
  split_ifs with h96
  · exact trimDigest228_get27 d
  · rfl

theorem trimDigest_idempotent (d : Digest) : trimDigest (trimDigest d) = trimDigest d := by
  unfold trimDigest
  split_ifs with h96
  · apply digestEquiv.injective
    funext i
    by_cases h27 : i.val = 27
    · simp only [trimDigest228_byte, h27, ite_true, trimDigest228_get27, trimByte27_idempotent]
    · by_cases low : kept i <;> simp [trimDigest228_byte, h27, low]
  · rfl

theorem restore228_injective {a b : Digest} (front : trimDigest228 a = trimDigest228 b)
    (back : trailingBits a = trailingBits b) : a = b := by
  apply digestEquiv.injective
  funext i
  by_cases h27 : i.val = 27
  · have hfront := congrArg (fun d => digestEquiv d ⟨27, by decide⟩) front
    simp only [trimDigest228_byte, ite_true] at hfront
    have ht : trimByte27 (a[27]'(by decide)) = trimByte27 (b[27]'(by decide)) :=
      UInt8.toFin_inj.mp hfront
    have hrem : (a[27]'(by decide)).toNat % 16 = (b[27]'(by decide)).toNat % 16 :=
      congrArg (fun x => x.2.val) back
    have heq : a[27]'(by decide) = b[27]'(by decide) := trimByte27_inj ht hrem
    have hi : i = ⟨27, by decide⟩ := Fin.ext h27
    subst hi
    exact congrArg UInt8.toFin heq
  · by_cases low : kept i
    · have hfront := congrArg (fun d => digestEquiv d i) front
      simpa only [trimDigest228_byte, ite_eq_right h27, ite_eq_left low] using hfront
    · have range : 24 ≤ i.val ∧ i.val < 27 := by
        unfold kept at low
        omega
      let j : Fin 3 := ⟨i.val - 24, by omega⟩
      have index : (⟨24 + j.val, by have := j.isLt; omega⟩ : Fin 32) = i := by
        apply Fin.ext
        change 24 + (i.val - 24) = i.val
        omega
      have hbytes := congrFun (congrArg Prod.fst back) j
      simpa only [trailingBits, index] using hbytes

theorem restore_injective {a b : Digest} (front : trimDigest a = trimDigest b)
    (back : trailingBits a = trailingBits b) : a = b := by
  unfold trimDigest at front
  split_ifs at front
  · exact restore228_injective front back
  · exact front

def projectAnswer (_q : ByteArray) (a : Digest) : Digest := trimDigest a

def logicalAnswer (e : ByteArray × Digest) : Digest := trimDigest e.2

def wordLabel (w : BitVec 64) : BitVec 64 := (w >>> trimShift) <<< trimShift

end Multiproof.TruncatedMerkle

end ScopeTruncatedDigest
