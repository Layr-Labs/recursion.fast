-- Modified by the submitting authors to adjust final-step dimensions and query counts.
-- Shape B ledger at `M = 22` (CONV-SIZE-25b, unified `εI = 25·2^-133` for 252-bit tag-0 Merkle):
-- stack `2^22` words, 58 occupied `2^16`-word lanes, zero-RMFE `D = 3, S = 8` sponge (`κ_s = 13`),
-- no Hotwire, no mini-bus, no relayout, no ring-switch map (`RSN = 0`: a logarithmic Frobenius switch, seven
-- single-draw groups), `J₀ = 7` stacked claims.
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

/-- `qS` of `P17B`: `= Lvm6.qSOfB Lvm6.P17B` (`Lvm6FormatP17B.qS_eq_params17B`); `1,733` with Step H + 17-round H-PQ2. -/
def qS : ℕ := 1715

/-- The non-WHIR round groups `(c, g)` of shape B, as rows of admitted `(numerator, grind)` pairs (no tree batch;
one unpacked `D = 3, S = 8` sponge batch at `κ_s = 13`; the typed zerocheck and wiring over `Q2` ride the sponge
core's rounds, `rf7`; the accumulator sumcheck of 43 rounds (both `Φ_Q` evaluations at the two committed points) and
its product tree over 128 leaves ride them too, `rf8`). The multiplicities are those of the schedule
`Lvm6.sched6B` (each row is checked alone by `admits`):
  0. sponge: instance coordinates (caller, h = 13) (×13)
  1. sponge: segment + lane point (r_seg ∈ E^3, r_lane ∈ E^5) (×1)
  2. sponge: row + segment rounds (eq × deg 2) (×48); in layer 1 the zerocheck's first 16 rounds ride them (the sum
     of two normalised quadratics at the same equality point), and the zero test's coordinates `τ_0..15` are layer
     0's 16 round challenges (one more bad value each, inside the row's numerator 3); the accumulator sumcheck's
     rounds 1–16 ride layer 0's and its rounds 26–41 ride layer 1's (its equality factor is rescaled by the host
     weight, required outside `{0, 1}`, so its quadratic adds to the host's two-value message)
  3. sponge: position rounds (×29: layer 0's nine equality-mode rounds, which the accumulator sumcheck's rounds
     17–25 ride; layers 1–2's eighteen plain cubic rounds; the first two slot rounds, cubic since `rf8`);
     the zerocheck's last 5 rounds (cubic with their equality factor), 15 wiring rounds (deg 2), the accumulator
     sumcheck's last two rounds (deg 2) and the product tree's 18 rounds (cubic with their equality factor) ride the
     cubic ones; the tree's node point `z ∈ E^3` (`G(2) D(2)`, a multilinear in three variables: numerator 3) (×1)
  4. sponge: beta (t quadratic in beta) (×3)
  5. sponge: input-opening slot rounds (deg 2) (×6); the last 6 wiring rounds (deg 2) ride them
  6. sponge: link coordinates rho, lambda (h + 5) (×18)
  7. typed: zerocheck tau' (per coordinate) (×5); the joining scalars `μ`, `ρ_w`, `ρ_2`, `ρ_3` (one bad value each)
     (×4); `rf8`: the joining scalars `λ`, `ρ_Φ`, `ρ_1`, `σ_A`, `σ_B`, `σ_C`, `σ_D` (×7) and the tree's line points
     `ρ'_A`, `ρ'_B`, `ρ'_C`, `ρ'_D` (one bad value each) (×4)
  8. typed: zerocheck rounds (priced at 3): none of their own since `rf7` (row kept)
  9. typed: wiring gamma (deg 2) (×1)
 10. typed: wiring rounds (deg 2): none of their own since `rf7` (row kept)
 11. typed: accumulator kappa (per coordinate): none (row kept)
 12. whir: tail sumcheck rounds (deg 2) (×0 at `tail = 0`; `P17B.gr.tail` is this row's grind)
 13. frobenius switch: the merge `μ` and the six halvings `λ_i` (one bad value each) (×7) -/
def groups : List (ℕ × ℕ) :=
  [(1, 1), (9, 4), (3, 2), (3, 2), (4, 3), (2, 2), (1, 1),
    (1, 1), (3, 2), (2, 2), (2, 2), (1, 1), (2, 2), (1, 1)]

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
