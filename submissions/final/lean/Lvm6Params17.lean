-- l59 P17S ledger. Levels have heights 20/18/17/15/12, log inverse rates 2/4/7/9/10,
-- folds 6/4/4/4/4 and queries 113/60/34/26/28. The fold grind stays at 10.
-- The OOD grinds are 15/14/15/16/13 and query grinds 17/13/14/16/13.
-- With 53 claims and first list bound 46 the batch grind is 12.
-- The same integer checks constrain the replacement interpolation witnesses, lists
-- and queries. The format still uses 4,284 queries and 248,168 proof bytes.
/-
  Lvm6Params: the frozen parameters of the lvm6 entry (WP-PARAM) and kernel checks of their ledger.

  Adapted from `docs/lvm6/wp/PARAM/param6.py`. Every number below is a constant: the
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

namespace Lvm6.Params17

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

/-- The fold budget at grind `g ≥ 3`: `7·2^(g−3)` escapes out of `q`. -/
def foldBudget (g : ℕ) : ℕ := 7 * 2 ^ (g - 3)


/-! ## The constants -/

/-- `M`: the stack `q : cube(24) → K`. -/
def stackLog : ℕ := 24

/-- Level 0's inverse-rate exponent (rate 1/4). -/
def rate0 : ℕ := 2

/-- Variables left after the last level (the final polynomial has `2^2 + 4` coefficients). -/
def residualLog : ℕ := 2

/-- Occupied lanes of a level-0 leaf. -/
def leaf0Lanes : ℕ := 46

/-- Bound on the stacked claims `λ₀` batches (`J₀`): `V_S` must reject a proof that would batch more. -/
def stackedClaims : ℕ := 53

/-- Two ring switches (tree, sponge), each leanVM's `RING_SWITCH_ERROR_NUMERATOR = 2`. -/
def ringSwitchNumerator : ℕ := 4

/-- Level 0's list cap (leanVM `MAX_LIST_0`). -/
def maxList0 : ℕ := 166

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])`: message variables, rate exponent, fold rounds, final agreement, and Theorem 4.10's witness per round (leanVM's `foldTable` format). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(18, 2, 6, 529972, [(44, 5376, 528093), (44, 5367, 528094), (44, 5359, 528095), (44, 5350, 528096), (44, 5342, 528097), (44, 5333, 528098)]), (14, 4, 4, 68479, [(36, 2486, 66783), (36, 2480, 66784), (36, 2474, 66785), (28, 4092, 66786)]), (10, 7, 4, 12670, [(7, 717, 12666), (7, 717, 12666), (7, 717, 12666), (7, 717, 12666)]), (6, 9, 4, 1646, [(808, 62696, 1632), (414, 31918, 1633), (414, 30146, 1634), (212, 16119, 1635)]), (2, 10, 4, 237, [(14694, 512599, 227), (108, 3792, 228), (56, 1962, 229), (56, 1828, 230)])]

/-- Queries per level. -/
def queries : List ℕ := [113, 60, 34, 26, 28]

/-- Merkle cap per level, as `log₂` of its digests. -/
def logCaps : List ℕ := [7, 6, 6, 6, 6]

/-- Fold grind per level (every fold round of the level). -/
def foldGrind : List ℕ := [10, 10, 10, 10, 10]

/-- OOD grind per level (before the level's commitment's OOD point). -/
def oodGrind : List ℕ := [15, 14, 15, 16, 13]

/-- Query grind per level (the query message, with the next level's batching). -/
def queryGrind : List ℕ := [17, 13, 14, 16, 13]

/-- Level 0's batching grind (`λ₀` with the ring-switch map). -/
def batchGrind : ℕ := 12

/-- The declared verifier query bound. -/
def qV : ℕ := 16384

/-- `qS` of P17S (C4″): `= Lvm6.qSOf Lvm6.P17` (`Lvm6FormatP17.qS_eq_params17`). -/
def qS : ℕ := 4284

/-- The other round groups `(c, g)`, in this order:
  0. tree: rho in E^17 (wiring identity, multilinear in rho) (×1)
  1. tree: u (fold of the 10 shifted-lane values) (×1)
  2. tree: segment + lane point (r_seg, r_lane) (×1)
  3. tree: layer point s (pack product, degree 46) (×12)
  4. tree: pack + segment rounds (eq x degree 2) (×180)
  5. tree: position rounds (degree 3) (×132)
  6. tree: beta (t quadratic in beta) (×12)
  7. tree: output-opening slot rounds (degree 2) + word (×6)
  8. tree: input-opening rounds: 4 low, top bit, 6 slot (degree 2) + 64 slices (×11)
  9. sponge: instance coordinates (caller, h = 13) (×13)
  10. sponge: segment + lane point (r_seg, r_lane) (×1)
  11. sponge: layer point s (pack product, degree 46) (×12)
  12. sponge: pack + segment rounds (eq x degree 2) (×120)
  13. sponge: position rounds (degree 3) (×132)
  14. sponge: beta (t quadratic in beta) (×12)
  15. sponge: output-opening slot rounds (degree 2) + word (×6)
  16. sponge: input-opening rounds: 4 low, 6 slot (degree 2) + 64 slices (×10)
  17. sponge: link coordinates rho, lambda (h + 5) (×18)
  18. sponge: link shift rounds (degree 2) (×13)
  19. typed: zerocheck tau (per coordinate) (×20)
  20. typed: zerocheck omega (×1)
  21. typed: zerocheck rounds (priced at 3) (×20)
  22. typed: wiring gamma (9 matrices) (×1)
  23. typed: wiring rounds (degree 2) (×21)
  24. typed: relayout rounds (degree 2) (×18)
  25. typed: accumulator kappa (per coordinate) (×4)
  26. typed: accumulator t (Phi_Q on a line, degree <= 45) (×1)
  27. mini-bus: fingerprint (alpha in E^4, beta): degree 4 x 2^13 tuples (×1)
  28. mini-bus: GKR combiner (3 trees, degree 2), per two-level step (×6)
  29. mini-bus: GKR rounds (eq x 4 lines: leanVM numerator 5), 0+2+...+10 (×30)
  30. mini-bus: GKR y (degree 2; children 3 x 4 scalars), steps 1-5 (×5)
  31. mini-bus: GKR y at the last step (2 step, read by the zerocheck) (×1)
  32. mini-bus: table sumcheck xi (B + 2, B = 0) (×1)
  33. mini-bus: table sumcheck rounds (degree <= 4, <= 13 rounds) (×13)
  34. whir: tail sumcheck rounds (degree 2) (×2)
-/
def groups : List (ℕ × ℕ) :=
  [(17, 5), (1, 1), (6, 3), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (6, 3), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (2, 2), (1, 1), (2, 2), (3, 2), (8, 4), (2, 2), (2, 2), (1, 1), (45, 6), (32768, 16), (2, 2), (5, 3), (2, 2), (4, 3), (2, 2), (4, 3), (2, 2)]

/-! ## The checks -/

/-- Round `j`'s check at its level's fold budget. -/
def levelRoundsOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g : ℕ) : Bool :=
  decide (3 ≤ g) && lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget g)

/-- The list terms of a level (leanVM `check_list_terms`): the start agreement `Aend − k` is above the
Johnson radius, the OOD row `C(ℓ, 2)·μ` fits its grind, and at level 0 the list is at most `maxList0`
and the batching row `(J₀ + 4 − 1)·ℓ` (two ring-switch maps) fits the batch grind. `μ = κ + k`. -/
def listOK (first : Bool) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (gOod : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
  decide (n * d < A0 * A0) && admits (ℓ * (ℓ - 1) / 2 * (κ + k)) gOod &&
    (!first || (decide (ℓ ≤ maxList0) && admits ((stackedClaims + ringSwitchNumerator - 1) * ℓ) batchGrind))

/-- The list `ℓ(Aend − k, d)` of a level. -/
def listOf (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : ℕ :=
  jl (roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1) (roundD lv.1 lv.2.2.1)

/-- The query message with `w` queries (leanVM `query_message_holds`, admission form):
`8·(A−1)^w·2^128 + 8·(w+1)·ℓ'·n^w ≤ 7·2^g·n^w`. -/
def queryMsgOK (κ R Aend w ℓ' g : ℕ) : Bool :=
  let n := roundN κ R
  decide (8 * (Aend - 1) ^ w * qE + 8 * (w + 1) * ℓ' * n ^ w ≤ 7 * 2 ^ g * n ^ w)

/-- Level `i`'s queries clear the message, and one fewer would not (the count is leanVM's least). -/
def queryOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w ℓ' g : ℕ) : Bool :=
  queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 w ℓ' g && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 (w - 1) ℓ' g)

/-- The ladder (leanVM `derive_ladder_shape`), relaxed for C4″: level 0 folds 6 of `M`, later levels 4, each level's
message variables are the previous level's less its folds; **the rate exponent increases** (leanVM: it rises by exactly
`k − 3` after level 0 and `k − 1` after; C4″'s rates are 2, 4, 8, 9, 10); at most 5 variables remain. Not a ledger
row. -/
def shapeOK : Bool :=
  match levels with
  | [] => false
  | l0 :: _ =>
    decide (l0.1 + l0.2.2.1 = stackLog) && decide (l0.2.1 = rate0) && decide (l0.2.2.1 = 6) &&
    (List.zip levels levels.tail).zipIdx.all (fun p ↦
      let a := p.1.1; let b := p.1.2
      decide (b.2.2.1 = 4) && decide (a.1 = b.1 + b.2.2.1) &&
        decide (a.2.1 < b.2.1)) &&
    decide ((levels.getLast?.map (·.1)) = some residualLog) && decide (residualLog ≤ 5) &&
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

/-- Tightness controls for the batch and third query group. -/
theorem m2a_tight :
    admits ((stackedClaims + ringSwitchNumerator - 1) * listOf (levels.getD 0 (0, 0, 0, 0, []))) (batchGrind - 1) = false ∧
    queryMsgOK 10 7 12670 33 (listOf (levels.getD 3 (0, 0, 0, 0, []))) 14 = false ∧
    queryMsgOK 10 7 12670 34 (listOf (levels.getD 3 (0, 0, 0, 0, []))) 13 = false := by decide +kernel

/-- **Every other round group fits `εI`** after its grind. -/
theorem groups_ok : groupsOK = true := by decide +kernel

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

end Lvm6.Params17
