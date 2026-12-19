-- New for lvm6 (PORT17 L1): PARAM's frozen row at `M = 24` (`P17`, P17-freeze §1), the generated
-- `Lvm6Params.lean` of `scratch-lvm6/P17/PARAM17` (`param6.py` at `STACK_LOG = 24`) with its namespace moved to
-- `Lvm6.Params17`, beside `P18`'s `Lvm6.Params` until the port's rename (C1). Nothing else is changed (so `qS`'s
-- docstring still names `P18`; at `P17` the tie is `Lvm6.qS_eq_params17`).
/-
  Lvm6Params: the frozen parameters of the lvm6 entry (WP-PARAM) and kernel checks of their ledger.

  Generated once by `docs/lvm6/wp/PARAM/param6.py` and maintained by hand since (the generator is not in this
  tree): every number is kernel-checked by `whir_ok` and `groups_ok` here and by `Lvm6.P17_params`. Every
  number below is a constant: the prover and `V` read them, nothing is derived at run time (P1 §5).

  `jl`, `bigM`, `sixSum`, `admissibleFast`, `roundN`, `roundD`, `roundA`, `qE` and `foldRoundOK`
  have the bodies of leanVM's `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/{JohnsonCount,
  AffineCombinerParams, AffineCombinerDeployed}.lean` (leanVM fdb317982, MIT OR Apache-2.0), so the
  checks here are definitionally those of `foldRoundOK_sound` (WP-M1's `Lvm6AffDeployed`). The witnesses
  `(m, D, B)` come from an exact-arithmetic search: at leanVM's own target they can differ from leanVM's
  `foldTable` in `B` where leanVM's f64 steering sees a tie; each one passes `foldRoundOK` here.

  Ledger form: a group with error `c/|E|` after a `g`-bit grind is admitted iff
  `32 c ≤ 25 2^g` (`c 2^-g / 2^128 ≤ 25 2^-133 = εI`, `admits`); `εFS ≤ 0 + (25 2^-133 + 0) + 7 2^-133 ≤ 2^-128`
  (`ledger_total`).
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

/-- A group of error `c/|E|` after a `g`-bit grind fits `εI = 25·2^-133`: `32 c ≤ 25·2^g`. -/
def admits (c g : ℕ) : Bool := decide (32 * c ≤ 25 * 2 ^ g)

/-- The fold budget at grind `g ≥ 5`: `25·2^(g−5)` escapes out of `q`. -/
def foldBudget (g : ℕ) : ℕ := 25 * 2 ^ (g - 5)


/-! ## The constants -/

/-- `M`: the stack `q : cube(22) → K`. -/
def stackLog : ℕ := 22

/-- Level 0's inverse-rate exponent (rate 1/8). -/
def rate0 : ℕ := 3

/-- Variables left after the last level (the final polynomial has `2^9 + 4` coefficients). -/
def residualLog : ℕ := 9

/-- Occupied lanes of a level-0 leaf (`Mask27`: 27 active half-slots, dropping `{9, 11, 13, 15, 31}`). -/
def leaf0Lanes : ℕ := 27

/-- Bound on the stacked claims `λ₀` batches (`J₀`): `V_S` must reject a proof that would batch more. -/
def stackedClaims : ℕ := 64

/-- Two ring switches (tree, sponge), each leanVM's `RING_SWITCH_ERROR_NUMERATOR = 2`. -/
def ringSwitchNumerator : ℕ := 4

/-- Level 0's list cap (leanVM `MAX_LIST_0`). -/
def maxList0 : ℕ := 166

/-- The WHIR levels `(κ, R, k, Aend, [(m, D, B)])`: message variables, rate exponent, fold rounds, final agreement, and Theorem 4.10's witness per round (leanVM's `foldTable` format). -/
def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(17, 3, 5, 374305, [(50, 8000, 374300), (50, 8000, 374301), (50, 8000, 374302), (50, 8000, 374303), (50, 8000, 374304)]),
    (13, 5, 4, 47749, [(20, 3000, 47745), (20, 3000, 47746), (20, 3000, 47747), (20, 3000, 47748)]),
    (9, 8, 4, 8935, [(12, 1000, 8931), (12, 1000, 8932), (12, 1000, 8933), (12, 1000, 8934)])]

/-- Queries per level. -/
def queries : List ℕ := [75, 46, 29]

/-- Merkle cap per level, as `log₂` of its digests. -/
def logCaps : List ℕ := [5, 4, 3]

/-- Fold grind per level (every fold round of the level). -/
def foldGrind : List ℕ := [9, 9, 9]

/-- OOD grind per level (before the level's commitment's OOD point). -/
def oodGrind : List ℕ := [17, 16, 16]

/-- Deployed fold grind at the level index. -/
def foldGrindAt (i : ℕ) : ℕ := if i ≤ 2 then 9 else 10

/-- OOD grind of the transition from level `i` to level `i + 1`. -/
def midOodGrind (i : ℕ) : ℕ := if i ≤ 1 then 16 else if i = 3 then 17 else 18

/-- Query grind per level (the query message, with the next level's batching). -/
def queryGrind : List ℕ := [17, 16, 16]

/-- Level 0's batching grind (`λ₀` with the ring-switch map). -/
def batchGrind : ℕ := 13

/-- The declared verifier query bound. -/
def qV : ℕ := 16384

/-- `qS`: `= Lvm6.qSOf Lvm6.P17` (`Lvm6.qS_eq_params17`). -/
def qS : ℕ := 3371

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
  10. sponge: segment + lane point (r_seg in E^3, r_lane in E^5) (×1)
  11. sponge: layer point s (pack product, degree 46) (×3)
  12. sponge: pack + segment rounds (eq x degree 2) (×36)
  13. sponge: position rounds (degree 3) (×33)
  14. sponge: beta (t quadratic in beta) (×3)
  15. sponge: output-opening slot rounds (degree 2) + word (×8)
  16. sponge: input-opening rounds: 4 low, 8 slot (degree 2) + 64 slices (×12)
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
  34. whir: tail sumcheck rounds (degree 2) (×9)
-/
def groups : List (ℕ × ℕ) :=
  [(17, 5), (1, 1), (6, 3), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (8, 4), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (2, 2), (1, 1), (2, 2), (3, 2), (8, 4), (2, 2), (2, 2), (1, 1), (45, 6), (32768, 16), (2, 2), (5, 3), (2, 2), (4, 3), (2, 2), (4, 3), (2, 2)]

/-! ## The checks -/

/-- Round `j`'s check at its level's fold budget. -/
def levelRoundsOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g : ℕ) : Bool :=
  decide (5 ≤ g) && lv.2.2.2.2.length == lv.2.2.1 &&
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
`32·(A−1)^w·2^128 + 32·(w+1)·ℓ'·n^w ≤ 25·2^g·n^w`. -/
def queryMsgOK (κ R Aend w ℓ' g : ℕ) : Bool :=
  let n := roundN κ R
  decide (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w)

/-- Level `i`'s queries clear the message, and one fewer would not (the count is leanVM's least). -/
def queryOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w ℓ' g : ℕ) : Bool :=
  queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 w ℓ' g && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 (w - 1) ℓ' g)

/-- The ladder (leanVM `derive_ladder_shape`): level 0 folds 6 of `M`, later levels 4/5; the rate exponent
rises by `k − 3` after level 0 and `k − 1` after; at most 9 variables remain. -/
def shapeOK : Bool :=
  match levels with
  | [] => false
  | l0 :: _ =>
    decide (l0.1 + l0.2.2.1 = stackLog) && decide (l0.2.1 = rate0) && decide (l0.2.2.1 = 5) &&
    (List.zip levels levels.tail).zipIdx.all (fun p ↦
      let a := p.1.1; let b := p.1.2
      decide (b.2.2.1 = 4) && decide (a.1 = b.1 + b.2.2.1) &&
        decide (b.2.1 = a.2.1 + a.2.2.1 - (if p.2 = 0 then 3 else 1))) &&
    decide ((levels.getLast?.map (·.1)) = some residualLog) && decide (residualLog ≤ 9) &&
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

/-- Control: the children's point is tight: one fewer query or one bit less grind fails at levels 0 and 1. -/
theorem children_min_ctl : (List.range 2).all (fun i ↦
    let lv := levels.getD i (0, 0, 0, 0, []); let ℓ' := listOf (levels.getD (i + 1) (0, 0, 0, 0, []))
    !queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 (queries.getD i 0 - 1) ℓ' (queryGrind.getD i 0) &&
      !queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 (queries.getD i 0) ℓ' (queryGrind.getD i 0 - 1)) = true := by
  decide +kernel

/-- **Every other round group fits `εI`** after its grind. -/
theorem groups_ok : groupsOK = true := by decide +kernel

/-- `qV` is within the contract's cap `2^16`, and above `FORMAT6.md`'s exact `qS` with margin (F1 restates
it over the schedule's count, `Lvm6.qV_ok_P18`). -/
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

end Lvm6.Params17
