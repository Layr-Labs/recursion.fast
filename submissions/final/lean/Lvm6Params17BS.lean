import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Basic.ENNReal.Inv

-- Lvm6Params17B.lean
section
namespace Lvm6.Params17B
/-! ## leanVM's fold-round check (bodies as in leanVM's formal tree) -/
/-- Johnson list bound (leanVM `jl`). -/
def jl (n a r:ℕ):ℕ:=n * (a - r) / (a * a - n * r)
/-- `M = min(D, ⌊(mA − D − 1)/d⌋)` (leanVM `bigM`). -/
def bigM (d A m D:ℕ):ℕ:=min D ((m * A - D - 1) / d)
abbrev qE:ℕ:=2 ^ 128
def roundN (κ R:ℕ):ℕ:=2 ^ (κ + R)
def roundD (κ k:ℕ):ℕ:=2 ^ κ - 1 + k
def roundA (k Aend j:ℕ):ℕ:=Aend - (k - j)
def sixSum (c d e N:ℕ):ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)
/-- leanVM's `admissibleFast`. -/
def admissibleFast (n d A m D B:ℕ):Bool :=
  let M:=bigM d A m D
  decide (1≤d) && decide (A≤n) && decide (1≤m) && decide (1≤M) &&
    decide ((n:ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)
/-- leanVM's `foldRoundOK`: round `j` of a level `(κ, R, k, Aend)` with witness `(m, D, B)` has escape
count `q·ε_aff + 2 jl(A−1)` at most `budget` (out of `q`). -/
def foldRoundOK (κ R k Aend j m D B budget:ℕ):Bool :=
  let n:=roundN κ R
  let d:=roundD κ k
  let A:=roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2≤qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d≤budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)
def admits (c g:ℕ):Bool:=decide (32 * c≤25 * 2 ^ g)
def foldBudget (g:ℕ):ℕ:=25 * 2 ^ (g - 5)
def stackLog:ℕ:=22
def rate0:ℕ:=7
def residualLog:ℕ:=8
def leaf0Lanes:ℕ:=43
def stackedClaims:ℕ:=1024
def ringSwitchNumerator:ℕ:=0
def maxList0:ℕ:=944
def logCaps:List ℕ:=[0,0,0]
def qV:ℕ:=16384
def qS:ℕ:=1972
def groups:List (ℕ × ℕ) :=
  [(1,1),(9,4),(3,2),(3,2),(4,3),(2,2),(1,1),
    (1,1),(3,2),(2,2),(2,2),(1,1),(2,2),(1,1)]
def levelRoundsOK (lv:ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g:ℕ):Bool :=
  decide (5≤g) && lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget g)
def listOf (lv:ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)):ℕ :=
  jl (roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1) (roundD lv.1 lv.2.2.1)
def queryMsgOK (κ R Aend w ℓ' g:ℕ):Bool :=
  let n:=roundN κ R
  decide (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * n ^ w≤25 * 2 ^ g * n ^ w)
def groupsOK:Bool:=groups.all fun cg ↦ admits cg.1 cg.2
theorem groups_ok:groupsOK=true:=by decide +kernel
theorem qV_ok:qV≤2 ^ 16∧qS * 3 / 2≤qV:=by decide
open scoped NNReal
theorem group_le_εI {c g:ℕ} (h:admits c g=true) :
    (c:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ (128 + g)≤25 * (2:ℝ≥0)⁻¹ ^ 133:=by
  have h':32 * c≤25 * 2 ^ g:=of_decide_eq_true h
  have h2:((32 * c:ℕ):ℝ≥0)≤((25 * 2 ^ g:ℕ):ℝ≥0):=by exact_mod_cast h'
  push_cast at h2
  have hp:(0:ℝ≥0) < (2:ℝ≥0) ^ (133 + g):=pow_pos (by norm_num) _
  rw [← mul_le_mul_iff_of_pos_right hp]
  have hx : ∀ e:ℕ,(2:ℝ≥0)⁻¹ ^ e * 2 ^ e=1:=fun e ↦ by
    rw [← mul_pow,inv_mul_cancel₀ (by norm_num),one_pow]
  have h32:(2:ℝ≥0) ^ (133 + g)=32 * 2 ^ (128 + g):=by
    rw [show 133 + g=5 + (128 + g) by omega,pow_add]; norm_num
  have e1:(c:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (133 + g)=32 * c:=by
    rw [h32]
    calc (c:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ (128 + g) * (32 * 2 ^ (128 + g))
        = 32 * c * ((2:ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (128 + g)):=by ring
      _=32 * c:=by rw [hx,mul_one]
  have e2:25 * (2:ℝ≥0)⁻¹ ^ 133 * 2 ^ (133 + g)=25 * 2 ^ g:=by
    rw [pow_add]
    calc 25 * (2:ℝ≥0)⁻¹ ^ 133 * (2 ^ 133 * 2 ^ g)
        = 25 * 2 ^ g * ((2:ℝ≥0)⁻¹ ^ 133 * 2 ^ 133):=by ring
      _=25 * 2 ^ g:=by rw [hx,mul_one]
  rw [e1,e2]
  exact h2
theorem ledger_total :
    (0:ℝ≥0) + (25 * (2:ℝ≥0)⁻¹ ^ 133 + 0) + 7 * (2:ℝ≥0)⁻¹ ^ 133≤(2:ℝ≥0)⁻¹ ^ 128:=by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num
end Lvm6.Params17B
end

-- Lvm6Params17BS.lean
section
-- Shape B slack ledger at `M = 22` (`43L-ZeroQ-MCHG-262523-Nb`, logCap `2^120`: exact `εIB = 2023·2^-139`, MCHG-Merkle
-- nibble-granular `248 … 224`-bit labels):
-- `fold = [6, 4, 4]`, `R = [7, 10, 14]`, `ht = [23, 22, 22]`, `queries = [30, 21, 16]`, `J₀ = 7`, `RSN = 0`, `s = 2`.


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
def fullBadU:ℕ:=24
/-- **The interactive slack** in units of `2^-139`: every interactive group's escape is at most `εIBU·2^-139`. With
`fullBadU` units of full-digest charge and `1` unit for `BadOff` the per-query budget is exactly `2048·2^-139 = 2^-128`
(`εIBU_budget`). -/
abbrev εIBU:ℕ:=2023
/-- The slack ledger closes: `εIBU + fullBadU + 1 = 2048` (`2^-128` in units of `2^-139`). -/
theorem εIBU_budget:εIBU + fullBadU + 1=2048:=rfl
open scoped NNReal in
/-- Tight Shape-B per-group interactive escape bound (`2023·2^-139`; with `fullBadU = 24` units of full-digest charge
and `1·2^-139` for `BadOff`, `2023 + 24 + 1 = 2048` units `= 2^-128`). -/
noncomputable abbrev εIB:ℝ≥0:=(εIBU:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 139
open scoped ENNReal in
noncomputable abbrev εIB_enn:ℝ≥0∞ := (εIBU:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 139
open scoped ENNReal NNReal in
theorem εIB_coe:((εIB:ℝ≥0):ℝ≥0∞)=εIB_enn:=by
  simp [εIB,εIB_enn,ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.inv_pow]
open scoped ENNReal NNReal in
theorem εIB_lt_one:εIB_enn < 1:=by
  rw [← εIB_coe,← ENNReal.coe_one,ENNReal.coe_lt_coe,← NNReal.coe_lt_coe]
  push_cast [εIB]; norm_num
open scoped ENNReal NNReal in
theorem eps25_le_εIB:(25:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 133≤εIB_enn:=by
  rw [← εIB_coe]
  have h:(25:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 133≤εIB:=by
    rw [← NNReal.coe_le_coe]; push_cast [εIB]; norm_num
  have h':=ENNReal.coe_le_coe.mpr h
  simpa [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.inv_pow] using h'
/-- **A group admitted at threshold `T`**: admitted iff `(c/2^128)·(T/2^64) ≤ 2023·2^-139`,
i.e. `2048·c·T ≤ 2023·2^64`. -/
def admitsT (c T:ℕ):Bool:=decide (2048 * c * T≤εIBU * 2 ^ 64)
theorem two_pow_64_split {g:ℕ} (hg:g≤64):(2:ℕ) ^ 64=2 ^ g * 2 ^ (64 - g):=by
  rw [← pow_add,Nat.add_sub_cancel' hg]
open scoped NNReal in
/-- `a·2^-p ≤ 2023·2^-q` in `ℝ≥0` from `a·2^q ≤ 2023·2^p` in `ℕ`. -/
theorem nnreal_le_of {a p q:ℕ} (h:a * 2 ^ q≤εIBU * 2 ^ p) :
    (a:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ p≤εIBU * (2:ℝ≥0)⁻¹ ^ q:=by
  rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
  exact_mod_cast h
open scoped NNReal in
/-- **The meaning of `admitsT`**: an admitted group's escape `c·T/2^192` is at most `εIB = 2023·2^-139`. -/
theorem groupT_le_εI {c T:ℕ} (h:admitsT c T=true) :
    ((c * T:ℕ):ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 192≤εIB:=by
  refine nnreal_le_of ?_
  have h':2048 * c * T≤εIBU * 2 ^ 64:=of_decide_eq_true h
  calc c * T * 2 ^ 139=2048 * c * T * 2 ^ 128:=by ring
    _≤εIBU * 2 ^ 64 * 2 ^ 128:=Nat.mul_le_mul_right _ h'
    _=εIBU * 2 ^ 192:=by rw [mul_assoc,← pow_add]
/-- **The two-sample OOD row** (B_OOD2) at `εIB = 2023·2^-139`:
`2048·C(ℓ, 2)·μ²·T ≤ 2023·2^192`. -/
def oodPairOK (ℓ μ T:ℕ):Bool:=decide (2048 * (ℓ * (ℓ - 1) / 2) * μ ^ 2 * T≤εIBU * 2 ^ 192)
open scoped NNReal in
/-- **The meaning of `oodPairOK`**: the pair group's escape `C(ℓ, 2)·μ²·T/2^320` is at most `εIB = 2023·2^-139`. -/
theorem oodPair_le_εI {ℓ μ T:ℕ} (h:oodPairOK ℓ μ T=true) :
    ((ℓ.choose 2 * μ ^ 2 * T:ℕ):ℝ≥0) * (2:ℝ≥0)⁻¹ ^ 320≤εIB:=by
  refine nnreal_le_of ?_
  have h':2048 * ℓ.choose 2 * μ ^ 2 * T≤εIBU * 2 ^ 192:=by
    rw [Nat.choose_two_right]; exact of_decide_eq_true h
  calc ℓ.choose 2 * μ ^ 2 * T * 2 ^ 139=2048 * ℓ.choose 2 * μ ^ 2 * T * 2 ^ 128:=by ring
    _≤εIBU * 2 ^ 192 * 2 ^ 128:=Nat.mul_le_mul_right _ h'
    _=εIBU * 2 ^ 320:=by rw [mul_assoc,← pow_add]
/-- **The query message at multipliers** `m₁ = m1n/m1d` on the agreement term and `m₂ = m2n/m2d` on the row term:
`2048·T·[m₁·(Aeff − 1)^w·2^128 + m₂·(w + s)·ℓ'·n^w] ≤ εIBU·2^64·n^w`, i.e. the group's escape is at most
`εIBU·2^-139`. -/
def queryMsgOKG (m1n m1d m2n m2d κ R Aeff w s ℓ' T:ℕ):Bool :=
  let n:=roundN κ R
  decide (2048 * T * (m1n * m2d * (Aeff - 1) ^ w * qE + m2n * m1d * (w + s) * ℓ' * n ^ w) ≤
    εIBU * m1d * m2d * 2 ^ 64 * n ^ w)
def queryOKTG (lv:ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w s ℓ' T:ℕ):Bool :=
  queryMsgOKG 1 1 1 1 lv.1 lv.2.1 lv.2.2.2.1 w s ℓ' T && decide (w≤roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOKG 1 1 1 1 lv.1 lv.2.1 lv.2.2.2.1 (w - 1) s ℓ' T)
def levelRoundsOKB (lv:ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (b:ℕ):Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 b
theorem levelRoundsOK_eq_B (lv:ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) {g:ℕ} (hg:5≤g) :
    Params17B.levelRoundsOK lv g=levelRoundsOKB lv (foldBudget g):=by
  simp [Params17B.levelRoundsOK,levelRoundsOKB,hg]
def stackedClaims:ℕ:=7
def oodSamples:ℕ:=2
def levels:List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(16,7,6,745553,[(216,156759,744801),(216,156612,744803),(216,156465,744800),
      (216,156319,744812),(216,156173,744804),(216,156027,744804)]),
    (12,10,4,133114,[(205,148535,132990),(205,147952,132991),(205,147386,132992),
      (205,146836,132993)]),
    (8,14,4,35000,[(55,45589,34977),(55,45589,34978),(55,45589,34979),
      (55,45589,34980)])]
def queries:List ℕ:=[30,21,16]
def foldNeed:List ℕ:=[3193,3196,3200]
/-- **The fold thresholds**: largest `T` with `2048·b·T ≤ 2023·2^64`. -/
def foldT:List ℕ:=[5706722233742883,5701365485713713,5694238778856570]
def oodT:List ℕ:=[2 ^ 64,2 ^ 64,2 ^ 64]
def queryT:List ℕ:=[1835111359556,1567002504826,96920246394096]
def mchgQT:List ℕ:=[1835111359556,1567002504826,2 ^ 49]
def mchgAT:List ℕ:=[745553,133114,696]
def mchgWT:List ℕ:=[30,21,9]
/-- **The batch threshold**: largest `T` with `2048·(J₀ + RSN − 1)·ℓ₀·T ≤ 2023·2^64` (`6·944 = 5,664`). -/
def batchT:ℕ:=3217084055851169
def mchgBitsList:List (List ℕ) :=
  [[248,248,248,248,248,248,244,240,240,240,236,236,236,236,232,232,232,232,228,228,228,228,224],
   [248,248,248,248,248,248,248,244,240,240,240,236,236,236,236,232,232,232,232,228,228,228],
   [248,248,248,248,248,248,248,248,248,248,248,248,248,244,240,240,240,236,236,236,236,232]]
def mchgBits (tree d:ℕ):ℕ :=
  if d=0 then 256 else (mchgBitsList.getD tree []).getD (d - 1) 248
def mchgTruncCount:ℕ :=
  (mchgBitsList.map fun row => (row.filter fun b => decide (b < 248)).length).sum
def mchgDrawC:ℕ→ℕ
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | _ => 0
def mchgDrawKq:ℕ→ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 1
  | _ => 0
def mchgTailK:ℕ:=4440
def mchgPMax (tree:ℕ):ℕ :=
  33 * 2 ^ 51 * mchgQT.getD tree 0 + mchgTailK
def mchgL0Max (tree d:ℕ):ℕ :=
  let num:=33 * mchgDrawC tree * 2 ^ 56 * mchgQT.getD tree 0
  let den:=32 * 2 ^ d
  (num + den - 1) / den + mchgTailK
def mchgL1Max (tree d:ℕ):ℕ :=
  let num:=33 * mchgDrawKq tree * mchgDrawC tree * mchgPMax tree
  let den:=32 * 2 ^ d
  (num + den - 1) / den + mchgTailK
def mchgLMax (tree d:ℕ):ℕ:=mchgL0Max tree d + mchgL1Max tree d
def mchgCapNMax:ℕ:=124
theorem capN_deployed_le:32≤mchgCapNMax∧56≤mchgCapNMax:=by decide
theorem mchgTruncCount_eq:mchgTruncCount=41:=by decide +kernel
def tBits (T:ℕ):ℕ:=64 - Nat.log2 T
def shapeOKOf (r0:ℕ) (lvs:List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))):Bool :=
  match lvs with
  | [] => false
  | l0 :: _ =>
    decide (l0.1 + l0.2.2.1=stackLog) && decide (l0.2.1=r0) && decide (l0.2.2.1=6) &&
    (List.zip lvs lvs.tail).zipIdx.all (fun p ↦
      let a:=p.1.1; let b:=p.1.2
      decide (4≤b.2.2.1∧b.2.2.1≤6) && decide (a.1=b.1 + b.2.2.1) &&
        decide (a.2.1≤b.2.1)) &&
    decide ((lvs.getLast?.map (·.1))=some Params17B.residualLog) && decide (Params17B.residualLog≤8) &&
    decide (5 < (lvs.dropLast.getLast?.map (·.1)).getD 0)
def rate0S:ℕ:=7
def shapeOKS:Bool:=shapeOKOf rate0S levels
theorem shapeOKOf_ctl:shapeOKOf rate0S levels.dropLast=false∧shapeOKOf rate0S []=false ∧
    shapeOKOf 9 levels=false:=by decide +kernel
theorem levels_shape:levels.map (fun l ↦ (l.1,l.2.1,l.2.2.1)) =
    [(16,rate0S,6),(12,10,4),(8,14,4)]:=by decide +kernel
def listOKS (J₀:ℕ) (first:Bool) (lv:ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (Tood:ℕ):Bool :=
  let κ:=lv.1; let R:=lv.2.1; let k:=lv.2.2.1; let A0:=lv.2.2.2.1 - k
  let n:=roundN κ R; let d:=roundD κ k; let ℓ:=jl n A0 d
  decide (n * d < A0 * A0) && oodPairOK ℓ (κ + k) Tood &&
    (!first || admitsT ((J₀ + ringSwitchNumerator - 1) * ℓ) batchT)
def lvAt (i:ℕ):ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ):=levels.getD i (0,0,0,0,[])
def nextList (i:ℕ):ℕ:=if i + 1 < 3 then listOf (lvAt (i + 1)) else 0
def levelOKS (J₀ s i:ℕ):Bool :=
  levelRoundsOKB (lvAt i) (foldNeed.getD i 0) && admitsT (foldNeed.getD i 0) (foldT.getD i 0) &&
    listOKS J₀ (i == 0) (lvAt i) (oodT.getD i 0) &&
    queryOKTG (lvAt i) (queries.getD i 0) s (nextList i) (queryT.getD i 0)
def whirOKSAt (J₀ s:ℕ):Bool :=
  shapeOKS && levels.length == 3 && queries.length == 3 && foldNeed.length == 3 &&
    foldT.length == 3 && oodT.length == 3 && queryT.length == 3 &&
    (List.range 3).all (levelOKS J₀ s)
def whirOKS:Bool:=whirOKSAt stackedClaims oodSamples
theorem whir_okS:whirOKS=true:=by decide +kernel
theorem lists_eq:levels.map listOf=[944,1029,1052]:=by decide +kernel
theorem foldNeed_le_budget14:foldNeed.all (· ≤ foldBudget 14)=true:=by decide +kernel
theorem foldNeed_pred_fails :
    (List.range 3).all (fun i ↦ !levelRoundsOKB (lvAt i) (foldNeed.getD i 0 - 1))=true:=by
  decide +kernel
theorem foldT_succ_fails:(List.range 3).all (fun i ↦
    admitsT (foldNeed.getD i 0) (foldT.getD i 0) && !admitsT (foldNeed.getD i 0) (foldT.getD i 0 + 1))=true:=by
  decide +kernel
theorem batchRow :
    admitsT ((stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) batchT=true ∧
      admitsT ((stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) (batchT + 1)=false:=by
  decide +kernel
theorem batchRow_J0_1024_fails :
    admitsT ((Params17B.stackedClaims + ringSwitchNumerator - 1) * listOf (lvAt 0)) batchT=false ∧
      listOKS Params17B.stackedClaims true (lvAt 0) (oodT.getD 0 0)=false ∧
      whirOKSAt Params17B.stackedClaims oodSamples=false:=by
  decide +kernel
theorem listOKS_ood_ctl:listOKS stackedClaims false (lvAt 0) (oodT.getD 0 0)=true ∧
    listOKS stackedClaims false (lvAt 0) (2 ^ 170)=false:=by
  decide +kernel
/-- The two-sample OOD rows at grind 0 (`T = 2^64`): `2048·C(944, 2)·22²`, `2048·C(1029, 2)·16²`, `2048·C(1052, 2)·12²`. -/
theorem oodPairRows:oodPairOK 944 22 (2 ^ 64)=true∧oodPairOK 1029 16 (2 ^ 64)=true ∧
    oodPairOK 1052 12 (2 ^ 64)=true:=by
  decide +kernel
theorem oodRows_data:(List.range 3).map (fun i ↦ (listOf (lvAt i),(lvAt i).1 + (lvAt i).2.2.1)) =
    [(944,22),(1029,16),(1052,12)]∧oodT=[2 ^ 64,2 ^ 64,2 ^ 64]:=by
  decide +kernel
theorem oodSingle_grind0_fails:(List.range 3).all (fun i ↦
    !admits (listOf (lvAt i) * (listOf (lvAt i) - 1) / 2 * ((lvAt i).1 + (lvAt i).2.2.1)) 0)=true:=by
  decide +kernel
theorem oodPair_large_fails:oodPairOK (2 ^ 62) 22 (2 ^ 64)=false:=by decide +kernel
def qRowAt (i w s T A:ℕ):Bool:=queryMsgOKG 1 1 1 1 (lvAt i).1 (lvAt i).2.1 A w s (nextList i) T
theorem queryT_succ_fails:(List.range 3).all (fun i ↦
    qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1)=true:=by
  decide +kernel
theorem queryA_succ_fails:(List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0) ((lvAt i).2.2.2.1 + 1))=true:=by
  decide +kernel
theorem query_pred_fails:(List.range 3).all (fun i ↦
    !qRowAt i (queries.getD i 0 - 1) oodSamples (queryT.getD i 0) (lvAt i).2.2.2.1)=true:=by
  decide +kernel
theorem query_s1_s2_ctl:oodSamples=2∧(List.range 2).all (fun i ↦
    qRowAt i (queries.getD i 0) 1 (queryT.getD i 0 + 1) (lvAt i).2.2.2.1 &&
      !qRowAt i (queries.getD i 0) oodSamples (queryT.getD i 0 + 1) (lvAt i).2.2.2.1)=true:=by
  decide +kernel
theorem query_rows_lists:nextList 0=1029∧nextList 1=1052∧nextList 2=0:=by
  decide +kernel
theorem tBits_eq:foldT.map tBits=[12,12,12]∧queryT.map tBits=[24,24,18]∧tBits batchT=13 ∧
    oodT.map tBits=[0,0,0]:=by
  decide +kernel
theorem tBits_bracket:(foldT ++ queryT ++ [batchT]).all
    (fun T ↦ decide (2 ^ (64 - tBits T)≤T∧T < 2 ^ (65 - tBits T)))=true:=by
  decide +kernel
def mchgHitCap (b:ℕ):ℕ:=(3 * 2 ^ 240 + 2 ^ (b + 1) - 1) / 2 ^ (b + 1) + 185
theorem mchgHitCap_ctl :
    mchgHitCap 240=187∧mchgHitCap 232=569 ∧
    3 * 2 ^ 240≤2 * (mchgHitCap 240 - 185) * 2 ^ 240 ∧ ¬ 3 * 2 ^ 240≤2 * (mchgHitCap 240 - 186) * 2 ^ 240 ∧
    3 * 2 ^ 240≤2 * (mchgHitCap 232 - 185) * 2 ^ 232 ∧ ¬ 3 * 2 ^ 240≤2 * (mchgHitCap 232 - 186) * 2 ^ 232 ∧
    mchgHitCap 244=186∧mchgHitCap 236=209∧mchgHitCap 228=6329∧mchgHitCap 224=98489:=by
  decide +kernel
def queryRowMC (i T:ℕ):Bool :=
  let lv:=lvAt i
  queryMsgOKG 1 1 1 1 lv.1 lv.2.1 lv.2.2.2.1 (queries.getD i 0) oodSamples (nextList i) T
/-- **FS-row control (tight)**: each `queryT` clears its row and `T + 1` does not, so the FS class of the ledger is
exactly `εIBU + fullBadU = 2047` units and the per-query total with `BadOff` is `2048·2^-139 = 2^-128`. -/
theorem queryTMC_ctl :
    (List.range 3).all (fun i => queryRowMC i (queryT.getD i 0) && !queryRowMC i (queryT.getD i 0 + 1))=true ∧
      εIBU + fullBadU + 1=2048:=by
  decide +kernel
def whirH (i:ℕ):ℕ:=(lvAt i).1 + (lvAt i).2.1
def whirA (i:ℕ):ℕ:=mchgAT.getD i 0
def whirW (i:ℕ):ℕ:=mchgWT.getD i 0
def mchgSpan (i d:ℕ):ℕ:=2 ^ (whirH i - d)
def mchgCapAtMC (i k:ℕ):ℕ :=
  if mchgBits i k < 248 then mchgHitCap (mchgBits i k) else 0
def mchgRMaxMC (i d:ℕ):ℕ:=1 + ((List.range (d - 1)).map fun k => mchgCapAtMC i (k + 1)).sum
def mchgYMax (i:ℕ):ℕ:=((List.range (whirH i)).map fun k => mchgCapAtMC i (k + 1) * mchgSpan i (k + 1)).sum
def mchgBetaAt (i d b:ℕ):Bool :=
  let w:=whirW i; let a:=whirA i - 1; let n:=2 ^ whirH i; let s:=mchgSpan i d
  decide (((a + s) ^ w - a ^ w) * 2 ^ 240≤a ^ w * 2 ^ (b + 2)) &&
  decide (((n + s) ^ w - n ^ w) * 2 ^ 240≤n ^ w * 2 ^ (b + 2))
def mchgBankU (i d b:ℕ):ℕ :=
  let w:=whirW i; let a:=whirA i - 1; let n:=2 ^ whirH i; let s:=mchgSpan i d
  let T:=mchgQT.getD i 0; let l':=nextList i
  let c1n:=T * ((a + s) ^ w - a ^ w) * 2 ^ 240 * 2 ^ 139; let c1d:=2 ^ 64 * n ^ w * 2 ^ (b + 2)
  let c2n:=T * (w + oodSamples) * l' * ((n + s) ^ w - n ^ w) * 2 ^ 240 * 2 ^ 139
  let c2d:=2 ^ 192 * n ^ w * 2 ^ (b + 2)
  (c1n + c1d - 1) / c1d + (c2n + c2d - 1) / c2d
def mchgRiseAt (i d b R:ℕ):Bool :=
  let w:=whirW i; let a:=whirA i - 1; let n:=2 ^ whirH i; let s:=mchgSpan i d
  decide (2 ^ 139 * R * ((a + s) ^ w * (n + mchgYMax i) ^ w - a ^ w * n ^ w)≤a ^ w * n ^ w * 2 ^ b)
/-- **Node-query row of `(i, d)` at width `b` bits and reach `R`**: top band (`248`): `fullBadU + 1024 ≤ 2046`
(`PTop`); truncated: the β rows, the rise row, `fullBadU + bank + 1 ≤ 2046` and the retro row
`2^139·R·L_max ≤ (2046 − fullBadU − bank − 1)·2^b`. -/
def mchgNodeRowAt (i d b R:ℕ):Bool :=
  if 248≤b then decide (fullBadU + 1024≤2046)
  else
    mchgBetaAt i d b && mchgRiseAt i d b R &&
    decide (fullBadU + mchgBankU i d b + 1≤2046) &&
    decide (2 ^ 139 * R * mchgLMax i d≤(2046 - fullBadU - mchgBankU i d b - 1) * 2 ^ b)
def mchgNodeRowOK (i d:ℕ):Bool:=mchgNodeRowAt i d (mchgBits i d) (mchgRMaxMC i d)
/-- **The `d = 0` root row**: `fullBadU + 1024 + 8·N ≤ 2046` (`PTop`, and `BadRootCap` at `N` cap digests per
message; no `H_C` drift term, which mean charging deletes). -/
def mchgRootRowOKMC (N:ℕ):Bool:=decide (fullBadU + 1024 + 8 * N≤2046)
def mchgWidthOK (b:ℕ):Bool :=
  b == 248 || b == 244 || b == 240 || b == 236 || b == 232 || b == 228 || b == 224
def mchgOKMC:Bool :=
  mchgBitsList.length == 3 && decide (mchgTruncCount≤64) && mchgRootRowOKMC mchgCapNMax &&
    (List.range 3).all fun i =>
      let row:=mchgBitsList.getD i []
      row.length == whirH i && (mchgBits i 1 == 248) &&
        row.all mchgWidthOK &&
        (List.range (whirH i)).all fun k => mchgNodeRowOK i (k + 1)
theorem mchgOKMC_ok:mchgOKMC=true:=by decide +kernel
theorem mchgBetaAt_ctl:mchgBetaAt 0 8 240=true∧mchgBetaAt 0 8 236=false∧mchgBetaAt 0 7 240=false ∧
    mchgBetaAt 0 7 244=true:=by
  decide +kernel
def mchgOldCap (b:ℕ):ℕ:=(33 * 2 ^ (240 - b) + 31) / 32 + mchgTailK
def mchgRMaxOld (i d:ℕ):ℕ :=
  1 + ((List.range (d - 1)).map fun k =>
    if mchgBits i (k + 1) < 248 then mchgOldCap (mchgBits i (k + 1)) else 0).sum
theorem mchgNodeRowAt_ctl :
    mchgNodeRowOK 2 22=true∧mchgNodeRowAt 2 22 (mchgBits 2 22) (mchgRMaxOld 2 22)=false ∧
    mchgNodeRowOK 0 19=true∧mchgNodeRowAt 0 19 (mchgBits 0 19) (mchgRMaxOld 0 19)=false ∧
    mchgNodeRowAt 0 7 240 (mchgRMaxMC 0 7)=false:=by
  decide +kernel
theorem mchgRootRowOKMC_ctl:mchgRootRowOKMC 124=true∧mchgRootRowOKMC 125=false:=by decide
/-- Value pins: bank units at a `236`- and a `240`-bit band, reach at the leaves of tree `0`, the largest row excess
of each tree, and the bin-load cap at `(1, 16)` and `(2, 17)` (values of the rows' Python port, `rf-h21/pins451.py`;
`mchgLMax 2 17` re-evaluated by CN-FMT at H-PQ2's `mchgDrawKq 2 = 1`, the leader's was `104523726363880838445095985841`). -/
theorem mchgMC_pins :
    mchgBankU 2 17 236=4002∧mchgBankU 0 8 240=1329∧mchgRMaxMC 0 23=29176∧mchgRMaxMC 2 17=561 ∧
    mchgYMax 0=25079623∧mchgYMax 1=6242119∧mchgYMax 2=96343 ∧
    mchgLMax 1 16=45529968816764493433414322∧mchgLMax 2 17=3241432353841724474680943281:=by
  decide +kernel
theorem mchgRiseAt_ctl :
    mchgRiseAt 0 23 216 (mchgRMaxMC 0 23)=true∧mchgRiseAt 0 23 212 (mchgRMaxMC 0 23)=false:=by
  decide +kernel
theorem mchgNodeRowAt_retro_ctl :
    mchgNodeRowAt 1 16 (mchgBits 1 16) 154219=true∧mchgNodeRowAt 1 16 (mchgBits 1 16) 154220=false ∧
    mchgRMaxMC 1 16=1584:=by
  decide +kernel
/-- Bank-budget conjunct, isolated: `fullBadU + bank + 1 ≤ 2046` holds at `(2, 17, 240)` and fails at `(0, 7, 240)`
(`mchgBankU 0 7 240 = 5810`). The whole node row cannot fail through this conjunct alone: wherever the β rows pass,
`bank ≤ ⌈ε₁⌉ + ⌈ε₂⌉` stays below the budget, so the negative is stated on the conjunct. -/
theorem mchgBank_conj_ctl :
    decide (fullBadU + mchgBankU 2 17 240 + 1≤2046)=true∧mchgBankU 0 7 240=5810 ∧
    decide (fullBadU + mchgBankU 0 7 240 + 1≤2046)=false:=by
  decide +kernel
end Lvm6.Params17BS
end
