-- New for H6 (shape B, the pure-node final proof): the ledger of shape B, a stack of `2^23` words, a 3-level rate-jump
-- WHIR with folds [6, 4, 5], R = [6, 9, 13], queries [36, 24, 17] and query grinds [21, 21, 20].
-- The C2 ladder uses OOD grinds [0, 0, 0], fold grinds [10, 11, 11] and batch grind 12.
-- The level-zero list bound is 230. The checks are `Params17H`'s except `shapeOK`'s ladder and the non-WHIR
-- groups (no tree batch; κ_s 14; Q2; three-claim check; C12: the one-hot lookup's link, α and row rows in place of the
-- doubled mini-bus's).
/-
  Lvm6Params: the frozen parameters of the lvm6 entry (WP-PARAM) and kernel checks of their ledger.

  Adapted from the original PARAM generator for paired shape B. Every number below is a constant: the
  prover and `V` read them, nothing is derived at run time (P1 §5).

  `jl`, `bigM`, `sixSum`, `admissibleFast`, `roundN`, `roundD`, `roundA`, `qE` and `foldRoundOK`
  have the bodies of leanVM's `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/{JohnsonCount,
  AffineCombinerParams, AffineCombinerDeployed}.lean` (leanVM fdb317982, MIT OR Apache-2.0), so the
  checks here are definitionally those of `foldRoundOK_sound` (WP-M1's `Lvm6AffDeployed`). The witnesses
  `(m, D, B)` come from an exact-arithmetic search: at leanVM's own target they can differ from leanVM's
  `foldTable` in `B` where leanVM's f64 steering sees a tie; each one passes `foldRoundOK` here.

  Ledger form (season 1): a group with error `c/|E|` after a `g`-bit grind is admitted iff
  `8 c ≤ 7 2^g` (`c 2^-g / 2^128 ≤ 7 2^-131 = εI`); `εFS ≤ 0 + (εI + 2^-132) + 2^-139 ≤ 2^-128`.
-/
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

/-! ## The admission rule -/

/-- A group of error `c/|E|` after a `g`-bit grind fits `εI = 7·2^-131`: `8 c ≤ 7·2^g`. -/
def admits (c g : ℕ) : Bool := decide (8 * c ≤ 7 * 2 ^ g)

/-- Both independently drawn points must fail to separate the list. -/
def pairAdmits (c g : ℕ) : Bool := decide (8 * c ^ 2 ≤ 7 * 2 ^ g * qE)

/-- The fold budget at grind `g ≥ 3`: `7·2^(g−3)` escapes out of `q`. -/
def foldBudget (g : ℕ) : ℕ := 7 * 2 ^ (g - 3)


/-! ## The constants -/

/-- `M`: the stack `q : cube(23) → K` (shape B: 32 slots of `2^18`, 22 occupied slots, w44). -/
def stackLog : ℕ := 23

/-- Level 0's inverse-rate exponent (rate 1/64). -/
def rate0 : ℕ := 6

/-- Variables left after the last level (the final polynomial has `2^8 + 5` coefficients). -/
def residualLog : ℕ := 8

/-- Occupied lanes of a level-0 leaf (44 contiguous committed `2^17`-word lanes = 22 slots of `2^18` words, w44). -/
def leaf0Lanes : ℕ := 44

/-- Bound on the stacked claims `λ₀` batches (`J₀`): `V_S` must reject a proof that would batch more. -/
def stackedClaims : ℕ := 12

/-- The two ring-switch maps' numerator (2 each, as `P17H`): shape B ring-switches the sponge's slices (map 1) and,
with C12's lookup, the pointer column's chunk bit-slices (map 0). -/
def ringSwitchNumerator : ℕ := 4

/-- The level-zero list bound of 230 is paid for by paired OOD separation and batch grind 12. -/
def maxList0 : ℕ := 230

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])`: message variables, rate exponent, fold rounds, final agreement, and Theorem 4.10's witness per round (leanVM's `foldTable` format). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(17, 6, 6, 1064712, [(33, 29576, 1064691), (33, 29576, 1064692), (33, 29576, 1064693), (33, 29576, 1064694), (33, 29576, 1064695), (33, 29576, 1064696)]),
    (13, 9, 4, 189679, [(34, 24332, 189675), (34, 24332, 189676), (34, 24332, 189677), (34, 24332, 189678)]),
    (8, 13, 5, 25457, [(14, 7443, 25452), (14, 7443, 25453), (14, 7443, 25454), (14, 7443, 25455), (14, 7443, 25456)])]

/-- Queries per level. -/
def queries : List ℕ := [36, 24, 17]

/-- Merkle cap per level, as `log₂` of its digests. -/
def logCaps : List ℕ := [0, 0, 0]

/-- Fold grind per level (every fold round of the level; budget `foldBudget g = 7·2^(g−3)` escapes out of `q`). -/
def foldGrind : List ℕ := [10, 11, 11]

/-- OOD grind per level (zero at every paired sample). -/
def oodGrind : List ℕ := [0, 0, 0]

/-- Query grind per level (the query message, with the next level's batching). -/
def queryGrind : List ℕ := [21, 21, 20]

/-- Level 0's batching grind (`λ₀` with the ring-switch map). -/
def batchGrind : ℕ := 12

/-- The declared verifier query bound. -/
def qV : ℕ := 16384

/-- `qS` of `P17B`: `= Lvm6.qSOfB Lvm6.P17B` (`Lvm6FormatP17B.qS_eq_params17B`). -/
def qS : ℕ := 2226

/-- The other round groups `(c, g)` of shape B, in transcript order (no tree batch; one multi-segment `D = 3, S = 8`
sponge batch at `κ_s = 14`; the typed phases over `Q2` (Φ in 45 variables), with C12's one-hot lookup (its link
group and `ρ` in the typed phases, its row side in the mini-bus's place), no `S_flat` relayout (Idea 024); three
accumulator claims checked directly, `no-fold`). Rows 0–9 are the sponge's, rows 10–12 the zerocheck's; each lookup row
is the prover's `(c, grind_for c)` (`fs6::params::G_HOT_LINK/ALPHA/ROW`):
  0. sponge: instance coordinates (caller, h = 14) (×14)
  1. sponge: segment + lane point (r_seg ∈ E^3, r_lane ∈ E^5) (×1)
  2. sponge: layer point s (pack product, degree 46) (×3)
  3. sponge: pack + segment rounds (eq x degree 2) (×39)
  4. sponge: position rounds (degree 3) (×33)
  5. sponge: beta (t quadratic in beta) (×3)
  6. sponge: output-opening slot rounds (degree 2) + word (×8)
  7. sponge: input-opening rounds: 4 low, 8 slot (degree 2) + 64 slices (×12)
  8. sponge: link coordinates rho, lambda (h + 5) (×19)
  9. sponge: link shift rounds (degree 2) (×14)
  10. typed: zerocheck tau (per coordinate) (×21)
  11. typed: zerocheck omega (×1)
  12. typed: zerocheck rounds (priced at 3) (×21)
  13. lookup: link group (tau_hot in E^12, gamma_h, gamma_2): degree hotM + 1 = 13 (×1)
  14. typed: wiring gamma and the batching coefficient rho (degree 2 in gamma, 1 in rho) (×1)
  15. typed: wiring rounds (degree 2; the lookup's index side in the first 12) (×22)
  16. typed: accumulator kappa (per coordinate) (×2)
  17. lookup: one-hot coefficients alpha_0 ... alpha_3 (degree 1) (×1)
  18. lookup: row rounds (eq x 4 chunks: degree 5) (×12)
  19. whir: tail sumcheck rounds (degree 2) (×8)
The multiplicities are informative (the admission rule is per group); the exact item list is
`Lvm6FormatP17B.subTB`'s.
-/
def groups : List (ℕ × ℕ) :=
  [(1, 1), (8, 4), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (2, 2),
    (1, 1), (2, 2), (3, 2), (13, 4), (2, 2), (2, 2), (1, 1),
    (1, 1), (5, 3), (2, 2)]

/-! ## The checks -/

/-- Round `j`'s check at its level's fold budget. -/
def levelRoundsOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g : ℕ) : Bool :=
  decide (3 ≤ g) && lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget g)

/-- The list terms of a level (leanVM `check_list_terms`): the start agreement `Aend − k` is above the
Johnson radius, the OOD probability `(C(ℓ, 2)·μ / |E|)²` fits its grind, and at level 0 the list is at most `maxList0`
and the batching row `(J₀ + 4 − 1)·ℓ` (two ring-switch maps) fits the batch grind. `μ = κ + k`. -/
def listOK (first : Bool) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (gOod : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
  decide (n * d < A0 * A0) && pairAdmits (ℓ * (ℓ - 1) / 2 * (κ + k)) gOod &&
    (!first || (decide (ℓ ≤ maxList0) && admits ((stackedClaims + ringSwitchNumerator - 1) * ℓ) batchGrind))

/-- The list `ℓ(Aend − k, d)` of a level. -/
def listOf (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : ℕ :=
  jl (roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1) (roundD lv.1 lv.2.2.1)

/-- The query message with `w` queries (leanVM `query_message_holds`, admission form):
`8·(A−1)^w·2^128 + 8·(w+2)·ℓ'·n^w ≤ 7·2^g·n^w`. -/
def queryMsgOK (κ R Aend w ℓ' g : ℕ) : Bool :=
  let n := roundN κ R
  decide (8 * (Aend - 1) ^ w * qE + 8 * (w + 2) * ℓ' * n ^ w ≤ 7 * 2 ^ g * n ^ w)

/-- Level `i`'s queries clear the message, and one fewer would not (the count is leanVM's least). -/
def queryOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w ℓ' g : ℕ) : Bool :=
  queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 w ℓ' g && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 (w - 1) ℓ' g)

/-- The ladder (leanVM `derive_ladder_shape`), for shape B's asymmetric 3-level rate-jump WHIR: folds `[6, 4, 5]` of
`M = 23` (residual `8`, rates `1/64, 1/512, 1/8192`). The soundness rows are `levelRoundsOK`, `listOK`, `queryOK`
per level, unchanged. -/
def shapeOK : Bool :=
  match levels with
  | [] => false
  | l0 :: _ =>
    decide (l0.1 + l0.2.2.1 = stackLog) && decide (l0.2.1 = rate0) && decide (l0.2.2.1 = 6) &&
    (List.zip levels levels.tail).zipIdx.all (fun p ↦
      let a := p.1.1; let b := p.1.2
      decide (4 ≤ b.2.2.1 ∧ b.2.2.1 ≤ 6) && decide (a.1 = b.1 + b.2.2.1) &&
        decide (a.2.1 ≤ b.2.1)) &&
    decide ((levels.getLast?.map (·.1)) = some residualLog) && decide (residualLog ≤ 8) &&
    decide (5 < (levels.dropLast.getLast?.map (·.1)).getD 0)

/-- Every WHIR check of the frozen row. -/
def whirOK : Bool :=
  shapeOK && levels.length == queries.length && levels.length == foldGrind.length &&
    levels.length == oodGrind.length && levels.length == queryGrind.length &&
    (List.range levels.length).all fun i ↦
      let lv := levels.getD i (0, 0, 0, 0, [])
      let ℓ' := if i + 1 < levels.length then listOf (levels.getD (i + 1) (0, 0, 0, 0, [])) else 0
      levelRoundsOK lv (foldGrind.getD i 0) && listOK (i == 0) lv (oodGrind.getD i 0) &&
        queryOK lv (queries.getD i 0) ℓ' (queryGrind.getD i 0)

/-- Every non-WHIR group fits `εI` after its grind. -/
def groupsOK : Bool := groups.all fun cg ↦ admits cg.1 cg.2

/-- **The WHIR row is admissible**: every fold round, list term and query message of every level. -/
theorem whir_ok : whirOK = true := by decide +kernel

/-- **Every other round group fits `εI`** after its grind. -/
theorem groups_ok : groupsOK = true := by decide +kernel

/-! ## The rows' numbers and their controls

Each row is decided from its formula at the frozen numbers (`whir_ok`); the theorems below name the values the rows
are decided at, and show that each end `A_end` is the greatest and each grind the least the row admits. -/

/-- The levels' lists `ℓ(A_end − k, d)`: `230, 474, 515` (level 0's is `P17B.L₀`). -/
theorem lists_eq : levels.map listOf = [230, 474, 515] := by decide +kernel

/-- Paired separation at zero work, and failure of each single-point bound there. -/
theorem oodRows : [230 * 229 / 2 * 23, 474 * 473 / 2 * 17, 515 * 514 / 2 * 13].all
    (fun c ↦ pairAdmits c 0 && !admits c 0) = true := by decide +kernel

theorem batchRow0 : admits ((stackedClaims + ringSwitchNumerator - 1) * 230) batchGrind = true ∧
    admits ((stackedClaims + ringSwitchNumerator - 1) * 230) 11 = false ∧
    admits ((13 + ringSwitchNumerator - 1) * 230) batchGrind = false := by decide +kernel

theorem queryEndControls : queryMsgOK 17 6 1064713 36 474 21 = false ∧
    queryMsgOK 13 9 189680 24 515 21 = false ∧ queryMsgOK 8 13 25458 17 0 20 = false := by decide +kernel

/-- Control: level 0's 36 queries (next list `ℓ₁`) do not clear the message at grind 20. -/
theorem queryGrind0_20_fails :
    queryMsgOK 17 6 1064712 36 (listOf (levels.getD 1 (0, 0, 0, 0, []))) 20 = false := by decide +kernel

/-- Control: level 1's 24 queries (next list `ℓ₂`) do not clear the message at grind 20. -/
theorem queryGrind1_20_fails :
    queryMsgOK 13 9 189679 24 (listOf (levels.getD 2 (0, 0, 0, 0, []))) 20 = false := by decide +kernel

/-- Control: level 2's 17 queries (final level, no next list) do not clear the message at grind 19. -/
theorem queryGrind2_19_fails : queryMsgOK 8 13 25457 17 0 19 = false := by decide +kernel

/-- Control: the fold witnesses fail at lower fold grinds (`L0` at 9, `L1` at 10, `L2` at 10). -/
theorem foldGrind_pred_fails :
    levelRoundsOK (levels.getD 0 (0, 0, 0, 0, [])) 9 = false ∧
      levelRoundsOK (levels.getD 1 (0, 0, 0, 0, [])) 10 = false ∧
      levelRoundsOK (levels.getD 2 (0, 0, 0, 0, [])) 10 = false := by
  decide +kernel

/-- `qV` is within the contract's cap `2^16`, and above `FORMAT6.md`'s exact `qS` with margin (F1 restates
it over the schedule's count, `Lvm6.qV_ok_P18`). -/
theorem qV_ok : qV ≤ 2 ^ 16 ∧ qS * 3 / 2 ≤ qV := by decide

/-! ## The ledger in `ℝ≥0` -/

open scoped NNReal

/-- An admitted group's error is at most `εI = 7·2^-131`. -/
theorem group_le_εI {c g : ℕ} (h : admits c g = true) :
    (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) ≤ 7 * (2 : ℝ≥0)⁻¹ ^ 131 := by
  have h' : 8 * c ≤ 7 * 2 ^ g := of_decide_eq_true h
  have h2 : ((8 * c : ℕ) : ℝ≥0) ≤ ((7 * 2 ^ g : ℕ) : ℝ≥0) := by exact_mod_cast h'
  push_cast at h2
  have hp : (0 : ℝ≥0) < (2 : ℝ≥0) ^ (131 + g) := pow_pos (by norm_num) _
  rw [← mul_le_mul_iff_of_pos_right hp]
  have hx : ∀ e : ℕ, (2 : ℝ≥0)⁻¹ ^ e * 2 ^ e = 1 := fun e ↦ by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have h8 : (2 : ℝ≥0) ^ (131 + g) = 8 * 2 ^ (128 + g) := by
    rw [show 131 + g = 3 + (128 + g) by omega, pow_add]; norm_num
  have e1 : (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (131 + g) = 8 * c := by
    rw [h8]
    calc (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) * (8 * 2 ^ (128 + g))
        = 8 * c * ((2 : ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (128 + g)) := by ring
      _ = 8 * c := by rw [hx, mul_one]
  have e2 : 7 * (2 : ℝ≥0)⁻¹ ^ 131 * 2 ^ (131 + g) = 7 * 2 ^ g := by
    rw [pow_add]
    calc 7 * (2 : ℝ≥0)⁻¹ ^ 131 * (2 ^ 131 * 2 ^ g)
        = 7 * 2 ^ g * ((2 : ℝ≥0)⁻¹ ^ 131 * 2 ^ 131) := by ring
      _ = 7 * 2 ^ g := by rw [hx, mul_one]
  rw [e1, e2]
  exact h2

/-- **The total**: `0 + (7·2^-131 + 2^-132) + 2^-139 ≤ 2^-128` (season 1's `εFS_le_of` premise). -/
theorem ledger_total :
    (0 : ℝ≥0) + (7 * (2 : ℝ≥0)⁻¹ ^ 131 + (2 : ℝ≥0)⁻¹ ^ 132) + (2 : ℝ≥0)⁻¹ ^ 139 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

end Lvm6.Params17B
