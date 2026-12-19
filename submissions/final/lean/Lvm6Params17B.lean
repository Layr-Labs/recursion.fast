-- Shape B ledger at `M = 22` (CONV-SIZE-25b, unified `εI = 25·2^-133` for 252-bit tag-0 Merkle):
-- stack `2^22` words, 58 occupied `2^16`-word lanes, zero-RMFE `D = 3, S = 8` sponge (`κ_s = 13`),
-- no Hotwire, no mini-bus, no relayout, no ring-switch map (`RSN = 0`: a logarithmic Frobenius switch, seven
-- single-draw groups), `J₀ = 6` stacked claims.
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum

namespace Lvm6.Params17B

/-! ## leanVM's fold-round check (bodies as in leanVM's formal tree) -/

/-- Johnson list bound (leanVM `jl`). -/
def jl (n a r : ℕ) : ℕ := n * (a - r) / (a * a - n * r)

/-- `M = min(D, ⌊(mA − D − 1)/d⌋)` (leanVM `bigM`). -/
def bigM (d A m D : ℕ) : ℕ := min D ((m * A - D - 1) / d)

/-- `|E| = 2^128`. -/
abbrev qE : ℕ := 2 ^ 128

def roundN (κ R : ℕ) : ℕ := 2 ^ (κ + R)
def roundD (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k
def roundA (k Aend j : ℕ) : ℕ := Aend - (k - j)

/-- Six times `Σ_{j ≤ N} (c − d j)(e − j)`, in closed form. -/
def sixSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)

/-- leanVM's `admissibleFast`. -/
def admissibleFast (n d A m D B : ℕ) : Bool :=
  let M := bigM d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)

/-- leanVM's `foldRoundOK`: round `j` of a level `(κ, R, k, Aend)` with witness `(m, D, B)` has escape
count `q·ε_aff + 2 jl(A−1)` at most `budget` (out of `q`). -/
def foldRoundOK (κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)

/-! ## The admission rule (unified `εI = 25·2^-133` for 252-bit tag-0 Merkle) -/

/-- A group of error `c/|E|` after a `g`-bit grind fits `εI = 25·2^-133`: `32 c ≤ 25·2^g`. -/
def admits (c g : ℕ) : Bool := decide (32 * c ≤ 25 * 2 ^ g)

/-- The fold budget at grind `g ≥ 5`: `25·2^(g−5)` escapes out of `q`. -/
def foldBudget (g : ℕ) : ℕ := 25 * 2 ^ (g - 5)

/-! ## The constants -/

/-- `M`: the stack `q : cube(22) → K` (shape B: 64 half-slots of `2^16`, 60 occupied). -/
def stackLog : ℕ := 22

/-- Level 0's inverse-rate exponent (rate 1/128, `ht = 16 + 7 = 23`). -/
def rate0 : ℕ := 7

/-- Variables left after the last level (the final polynomial has `2^8 + 4 = 260` coefficients). -/
def residualLog : ℕ := 8

/-- Occupied lanes of a level-0 leaf (60 contiguous committed `2^16`-word lanes). -/
def leaf0Lanes : ℕ := 43

/-- Legacy upper bound on stacked claims (control for `Params17BS.batchRow_J0_1024_fails`). -/
def stackedClaims : ℕ := 1024

/-- No ring-switch map (`rf6`): the sponge and plane bit claims go through the Frobenius bundle's merge and six
halvings (groups of numerator 1, row 13 of `groups`), so the batch draws `λ₀` alone and its numerator is `J₀ − 1`. -/
def ringSwitchNumerator : ℕ := 0

/-- Level 0's list bound (`944` on the `EV544-C5-232221` slack ladder). -/
def maxList0 : ℕ := 944

/-- Merkle cap per level, as `log₂` of its digests. -/
def logCaps : List ℕ := [0, 0, 0]

/-- The declared verifier query bound. -/
def qV : ℕ := 16384

/-- `qS` of `P17B`: `= Lvm6.qSOfB Lvm6.P17B` (`Lvm6FormatP17B.qS_eq_params17B`). -/
def qS : ℕ := 1892

/-- The non-WHIR round groups `(c, g)` of shape B, in transcript order (no tree batch; one unpacked
`D = 3, S = 8` sponge batch at `κ_s = 13`; the typed zerocheck and wiring over `Q2` ride the sponge's rounds (R7,
`Lvm6KMultiLayerB`), without Hotwire or mini-bus; direct 3-claim accumulator check, `no-fold`). A challenge that serves
two arguments is charged once per candidate, at the larger of the two escapes (the doomed predicate is a conjunction):
  0. sponge: instance coordinates (caller, h = 13) (×13)
  1. sponge: segment + lane point (r_seg ∈ E^3, r_lane ∈ E^5) (×1)
  2. sponge: row + segment rounds (eq × deg 2) (×48); layer 0's 16 are also the zerocheck's first coordinates
     (escape `1 ≤ 3`), layer 1's 16 run on host + `μ`·zerocheck (eq × deg 2 each)
  3. sponge: A-layer position rounds (deg 2) (×22: layer 0's nine, layer 1's last four, layer 2's nine; the last
     thirteen also carry the wiring, deg 2)
  4. sponge: A-layer pivot β (the next claim is quadratic in β) (×3)
  5. sponge: input-opening slot rounds (deg 2; they also carry the wiring's last eight rounds, deg 2) (×8)
  6. sponge: link coordinates rho, lambda (h + 5) (×18)
  7. riders: the zerocheck's last coordinates tau' (per coordinate) (×5)
  8. riders: the joins mu (host + zerocheck) and rho (host + wiring) (one bad value each) (×2)
  9. riders: layer 1's position rounds 1-5 (host deg 2 + eq(tau', ·) × zerocheck summand deg 2 = deg 3) (×5)
 10. riders: wiring gamma (deg 2) (×1)
 11. typed: accumulator kappa (per coordinate) (×2)
 12. whir: tail sumcheck rounds (deg 2) (×8)
 13. frobenius switch: the merge `μ` and the six halvings `λ_i` (one bad value each) (×7) -/
def groups : List (ℕ × ℕ) :=
  [(1, 1), (9, 4), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1),
    (1, 1), (1, 1), (3, 2), (2, 2), (1, 1), (2, 2), (1, 1)]

/-! ## Shared helper checks -/

/-- Round `j`'s check at its level's fold budget. -/
def levelRoundsOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g : ℕ) : Bool :=
  decide (5 ≤ g) && lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget g)

/-- The list `ℓ(Aend − k, d)` of a level. -/
def listOf (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : ℕ :=
  jl (roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1) (roundD lv.1 lv.2.2.1)

/-- The query message with `w` queries (bits form):
`32·(A−1)^w·2^128 + 32·(w+1)·ℓ'·n^w ≤ 25·2^g·n^w`. -/
def queryMsgOK (κ R Aend w ℓ' g : ℕ) : Bool :=
  let n := roundN κ R
  decide (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w)

/-- Every non-WHIR group fits `εI` after its grind. -/
def groupsOK : Bool := groups.all fun cg ↦ admits cg.1 cg.2

/-- **Every non-WHIR round group fits `εI`** after its grind. -/
theorem groups_ok : groupsOK = true := by decide +kernel

/-- **Pin of the riders' rows 7-10**: `τ′` and the joins at `(1, 1)`, layer 1's cubic position rounds at `(3, 2)`,
the wiring's `γ` at `(2, 2)`, each admitted. Editing a row breaks this theorem. Like `groups_ok` it is a statement
about the ledger, not a link from the ledger to the specs: `Lvm6KMultiLayerB`'s specs spend `errG gC1 1`,
`errG gC3 3` and `errG gC2 2` directly. -/
theorem groups_ride : (groups.drop 7).take 4 = [(1, 1), (1, 1), (3, 2), (2, 2)] ∧
    admits 1 1 = true ∧ admits 3 2 = true ∧ admits 2 2 = true := by decide

/-- Control of the riders' rows: a cubic round is not priced as a quadratic one (row 9 is not `(2, 2)`), and a
degree-4 round would not be admitted at two grinding bits (there is no slack for a third rider on those rounds). -/
theorem groups_ride_ctl : groups.getD 9 (0, 0) ≠ (2, 2) ∧ admits 4 2 = false := by decide

/-- `qV` is within the contract's cap `2^16`, and above `qS` with margin. -/
theorem qV_ok : qV ≤ 2 ^ 16 ∧ qS * 3 / 2 ≤ qV := by decide

/-! ## The ledger in `ℝ≥0` -/

open scoped NNReal

/-- An admitted group's error is at most `εI = 25·2^-133`. -/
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

/-- **The total**: `0 + (25·2^-133 + 0) + 7·2^-133 ≤ 2^-128` (`εFS_le_of` premise with 252-bit tag-0 Merkle). -/
theorem ledger_total :
    (0 : ℝ≥0) + (25 * (2 : ℝ≥0)⁻¹ ^ 133 + 0) + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

end Lvm6.Params17B
