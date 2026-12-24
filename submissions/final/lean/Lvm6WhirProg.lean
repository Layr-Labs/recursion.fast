import PackedBundle0176
import PackedBundle0116Part1
import PackedBundle0043
import PackedBundle0171Part1
import PackedBundle0145
import BipartiteMerkle
import PackedBundle0037
import LvmWhirParamsJ
import PackedBundle0172Part1
import LvmWhirPathR

section BroadPackedBundle0178
section ScopeLvmWhirSuffixR


-- The packed certificate uses the affine combiner. Keep the original module dependencies.

end ScopeLvmWhirSuffixR

section ScopeLvm6WhirNumT
-- New for L13 (the slack package on shape B, `fs6::params::B_SLACK`): the numeric bridges from the slack
-- ledger (`Lvm6Params17BS`) to the escapes of the WHIR groups it admits, at a PoW threshold `T` (B_FRAC) in place of
-- a grind `g`. The analogue of `Lvm6WhirNum`/`Lvm6WhirNum2` for the slack ladder: the fold rounds at budget `b`
-- (B_FOLDG), the pair OOD group (B_OOD2, composed with `card_ood2BadG_le`), the query message after two OOD claims
-- (composed with `card_qryBad2_le`), the final level's positions; and the deployed instances at the slack ladder,
-- where the OOD row's `μ = κ + k` is the code's `δ = ko + 1` (`tailE2`).




/-!
# The slack ladder's escapes (numeric bridges)

* `thrP T = T/2^64`, the probability that a uniform 64-bit lane is `< T`; `thrP_two_pow`: `2^-g` at `T = 2^(64−g)`.
* Rounds: `parOfB b` (`parOf` with numerator `b·2^128`), `eRoundT` (`eRound` with `thrP T` for `2^-g`,
  `eRoundT_two_pow`), `levelCheckB` (every round's witness at budget `b`), **`levelRounds_okOfB`** (the ladder's round
  hypotheses at `εI` from `levelCheckB` and `admitsT b T`).
* Pair OOD: `eOod2T`; **`ood2_escape_le`** (the bad groups' share times `thrP T` is at most `eOod2T`, from
  `card_ood2BadG_le`); **`eOod2T_tailE2_le`** (`≤ εI` from `oodPairOK` at `μ = δ = ko + 1`).
* Query after two OOD claims: `eQry2T`; **`qry2_escape_le`** (from `card_qryBad2_le`); **`eQry2T_tailE2_le`** (from
  the `queryMsgOKT` row with `s = 2`). Final level: `eFinT`, `eFinT_finE2_le`.
* Deployed (`Params17BS`): `slackRounds_ok`, **`slackOod2_le`**, **`slackQry2_le`**, `slackFin_le`: every slack
  ladder row, read from the ledger's data, bounds its group's escape by `εI = 7·2^-131`.
* Controls: `levelCheckB_pred_fails` (each level's rounds fail at need `b − 1`), `eRoundT_zero` /
  `eOod2T_two_pow_64` / `eQry2T_zero` (the threshold factor is read: `0` at `T = 0`, the bare pair bound at
  `T = 2^64`), `eQry2T_two_pow` (`eQry2T` is `eQry` plus one `2^-g·L'/|F|`: the second claim's term is read). The
  one-sample OOD row's failure at the slack lists is `Params17BS.oodSingle_grind0_fails`.
* The deployed bridges consume `slackChecks` (a kernel check of its own, through `Lvm6.Params.foldRoundOK`),
  `slackLists` and `slackQueries` (both derived from `Params17BS.whir_okS`).
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner Finset
open scoped ENNReal NNReal

/-! ## The threshold factor -/

/-- **The probability `T/2^64` that a uniform 64-bit PoW lane is `< T`** (`Lvm6FSGroupT.card_kToNat_ltT`). -/
noncomputable def thrP (T : ℕ) : ℝ≥0∞ := (T : ℝ≥0∞) / 2 ^ 64

/-- `thrP` as a product with `2^-64` (the form the bits case and the deployed bounds rewrite with). -/
theorem thrP_eq (T : ℕ) : thrP T = (T : ℝ≥0∞) * 2⁻¹ ^ 64 := by
  rw [thrP, div_eq_mul_inv, ENNReal.inv_pow]

/-- The bits case: `thrP (2^(64−g)) = 2^-g`. -/
theorem thrP_two_pow {g : ℕ} (hg : g ≤ 64) : thrP (2 ^ (64 - g)) = 2⁻¹ ^ g := by
  rw [thrP_eq, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞)⁻¹ ^ 64 = 2⁻¹ ^ g * 2⁻¹ ^ (64 - g) by rw [← pow_add, Nat.add_sub_cancel' hg],
    mul_comm ((2 : ℝ≥0∞)⁻¹ ^ g), ← mul_assoc, two_pow_mul_inv_pow, one_mul]

/-! ## The fold rounds at a budget and a threshold (B_FOLDG, B_FRAC) -/

/-- **PARAM's round `s` of level `i` at fold budget `b`**: `parOf` with numerator `b·2^128`. -/
def parOfB (b : ℕ) (pl : PLv) (i s : ℕ) : RoundPar :=
  ⟨roundA (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 s, (wOf pl i s).1, (wOf pl i s).2.1, (wOf pl i s).2.2,
    b * 2 ^ 128⟩

/-- `parOf` is `parOfB` at the level's fold grind budget. -/
theorem parOfB_ten (pl : PLv) (i s : ℕ) :
    parOfB (Lvm6.Params.foldBudget (Lvm6.Params17.foldGrindAt i)) pl i s = parOf pl i s := rfl

/-- **A round's escape at threshold `T`**: `T/2^64 · N/|F|²`. -/
noncomputable def eRoundT (F : Type) [Fintype F] (T : ℕ) (p : RoundPar) : ℝ≥0∞ :=
  thrP T * (p.N : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 2

/-- The bits case: `eRoundT` at `T = 2^(64−g)` is `eRound` at grind `g`. -/
theorem eRoundT_two_pow (F : Type) [Fintype F] {g : ℕ} (hg : g ≤ 64) (p : RoundPar) :
    eRoundT F (2 ^ (64 - g)) p = eRound F g p := by
  rw [eRoundT, eRound, thrP_two_pow hg]

/-- Control: at `T = 0` (no lane passes) the round's escape is `0`. -/
theorem eRoundT_zero (F : Type) [Fintype F] (p : RoundPar) : eRoundT F 0 p = 0 := by
  simp [eRoundT, thrP]

/-- **A round at budget `b` admitted at `T`** (`admitsT b T`) has escape at most `εIB = 2046·2^-139`. -/
theorem eRoundT_parOfB_le {F : Type} [Fintype F] (hF : Fintype.card F = 2 ^ 128) {b T : ℕ}
    (h : Params17BS.admitsT b T = true) (pl : PLv) (i s : ℕ) :
    eRoundT F T (parOfB b pl i s) ≤ Params17BS.εIB_enn := by
  have hn := Params17BS.groupT_le_εI h
  have hc : ((((b * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 192 : ℝ≥0) : ℝ≥0∞) ≤
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc
  refine le_of_eq_of_le ?_ hc
  simp only [eRoundT, parOfB, thrP_eq, hF, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  calc (T : ℝ≥0∞) * 2⁻¹ ^ 64 * ((b : ℝ≥0∞) * 2 ^ 128) * 2⁻¹ ^ (128 * 2)
      = (b : ℝ≥0∞) * T * ((2 : ℝ≥0∞) ^ 128 * 2⁻¹ ^ 128) * 2⁻¹ ^ 192 := by ring
    _ = (b : ℝ≥0∞) * T * 2⁻¹ ^ 192 := by rw [two_pow_mul_inv_pow, mul_one]

/-- **Level `i` passes at fold budget `b`**: `1 ≤ k ≤ Aend`, and every round's witness passes `foldRoundOK` at
budget `b` (`roundsCheckOf`'s level clause with `b` for `foldBudget 10`). -/
def levelCheckB (pl : PLv) (i b : ℕ) : Bool :=
  decide (1 ≤ (lvOf pl i).2.2.1) && decide ((lvOf pl i).2.2.1 ≤ (lvOf pl i).2.2.2.1) &&
    (List.range (lvOf pl i).2.2.1).all fun j ↦
      Lvm6.Params.foldRoundOK (lvOf pl i).1 (lvOf pl i).2.1 (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 (j + 1)
        (wOf pl i (j + 1)).1 (wOf pl i (j + 1)).2.1 (wOf pl i (j + 1)).2.2 b

/-- **The rounds of a level checked at budget `b` and admitted at `T`** meet the round hypotheses of the ladder
(`MidOK`, `FinOK`) at `εI` with `eRoundT F T` for the escape (`levelRounds_okOf` at a budget and a threshold). -/
theorem levelRounds_okOfB {F : Type} [Fintype F] (hF : Fintype.card F = 2 ^ 128) {pl : PLv} {i b T : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b T = true) :
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → RoundOK (Fintype.card F)
      (roundN (lvOf pl i).1 (lvOf pl i).2.1) (roundD (lvOf pl i).1 (lvOf pl i).2.2.1) (parOfB b pl i s)) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRoundT F T (parOfB b pl i s) < 1) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf pl i).2.2.1 → eRoundT F T (parOfB b pl i s) ≤ Params17BS.εIB_enn) ∧
    (∀ s, 1 ≤ s → s + 1 < 1 + (lvOf pl i).2.2.1 → (parOfB b pl i s).A ≤ (parOfB b pl i (s + 1)).A - 1) ∧
    (0 < (lvOf pl i).2.2.1 → (lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1 ≤ (parOfB b pl i 1).A - 1) ∧
    aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - (lvOf pl i).2.2.1) 1 (lvOf pl i).2.2.1 =
      (lvOf pl i).2.2.2.1 := by
  unfold levelCheckB at hpl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl
  obtain ⟨⟨hk1, hkA⟩, hall⟩ := hpl
  refine ⟨fun s h1 h2 ↦ hF ▸ ?_, fun s _ _ ↦ (eRoundT_parOfB_le hF hadm pl i s).trans_lt Params17BS.εIB_lt_one,
    fun s _ _ ↦ eRoundT_parOfB_le hF hadm pl i s, fun s _ h2 ↦ ?_, fun _ ↦ ?_, ?_⟩
  · have h' := List.all_eq_true.mp hall (s - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h1] at h'
    exact roundOK_of_foldRoundOK h'
  · simp only [parOfB, roundA]
    omega
  · simp only [parOfB, roundA]
    omega
  · rw [aOut_pos _ _ _ _ (by omega)]
    simp only [parOfB, roundA]
    omega

/-! ## The pair OOD group (B_OOD2) -/

section Tail

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n n' m' : ℕ} (L : TailIface F n n' m')

/-- **The pair OOD group's escape at threshold `T`**: `T/2^64 · C(L', 2)·δ²/|F|²`. -/
noncomputable def eOod2T (T Lst : ℕ) : ℝ≥0∞ :=
  thrP T * ((Lst.choose 2 * L.δ ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 2

/-- The field's size is a nonzero `ℝ≥0∞` (a finite field is nonempty); the divisor of every escape here. -/
theorem card_pos_ne (F : Type) [Field F] [Fintype F] : (Fintype.card F : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

open Classical in
/-- **The pair OOD group's escape** (`card_ood2BadG_le` as a probability): the share of the `2(ko + 1)` drawn
values that fail `OodOK2`, times the lane's `thrP T`, is at most `eOod2T` at the list `jl(n', A', d')`. -/
theorem ood2_escape_le (T : ℕ) (g : Wd F n' m') (A' : ℕ) (hgap : n' * L.d' < A' * A') :
    thrP T * (((univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → F ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g A').card : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1))) ≤ eOod2T L T (jl n' A' L.d') := by
  rw [eOod2T, mul_div_assoc]
  refine mul_le_mul' le_rfl ?_
  have hq := card_pos_ne F
  have hc := card_ood2BadG_le L g A' hgap
  set C := (jl n' A' L.d').choose 2
  have e : ((C * (L.δ * Fintype.card F ^ L.ko) ^ 2 : ℕ) : ℝ≥0∞) =
      (Fintype.card F : ℝ≥0∞) ^ (L.ko + L.ko) * ((C * L.δ ^ 2 : ℕ) : ℝ≥0∞) := by
    push_cast; ring
  have e2 : (Fintype.card F : ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)) =
      (Fintype.card F : ℝ≥0∞) ^ (L.ko + L.ko) * (Fintype.card F : ℝ≥0∞) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  calc _ ≤ ((C * (L.δ * Fintype.card F ^ L.ko) ^ 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1)) := by gcongr
    _ = _ := by
      rw [e, e2]
      exact ENNReal.mul_div_mul_left _ _ (pow_ne_zero _ hq) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

/-! ## The query message after two OOD claims -/

/-- **The query message's escape after two OOD claims at threshold `T`**:
`T/2^64 · ((t + 2)·L'/|F| + ((A − 1)/n)^t)`. -/
noncomputable def eQry2T (T Lst A : ℕ) : ℝ≥0∞ :=
  thrP T * ((((L.t + 2) * Lst : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)

/-- Control: `eQry2T` reads the second OOD claim: at `T = 2^(64−g)` it is the one-claim escape `eQry` at grind `g`
plus exactly one more `2^-g·L'/|F|` (the `(t + 2)` coefficient against `eQry`'s `(t + 1)`). -/
theorem eQry2T_two_pow {g : ℕ} (hg : g ≤ 64) (Lst A : ℕ) :
    eQry2T L (2 ^ (64 - g)) Lst A =
      eQry L g Lst A + (2 : ℝ≥0∞)⁻¹ ^ g * ((Lst : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  rw [eQry2T, eQry, thrP_two_pow hg]
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- Control: at `T = 0` (no lane passes) the query escape after two OOD claims is `0`. -/
theorem eQry2T_zero (Lst A : ℕ) : eQry2T L 0 Lst A = 0 := by
  rw [eQry2T, thrP, Nat.cast_zero, ENNReal.zero_div, zero_mul]

open Classical in
/-- **The query message's escape after two OOD claims** (`card_qryBad2_le` as a probability): the share of the
`kq + 2` drawn values (positions' challenges, `λ`) that are bad, times `thrP T`, is at most `eQry2T` at the list
`jl(n', A', d')`. -/
theorem qry2_escape_le (T : ℕ) (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ y y' : F) (A A' : ℕ) (B : Tup F 0 → Prop) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (hv : TViol L.dom f W σ A L.d B) (hood : OodOK2 L z z' g A')
    (hgap : n' * L.d' < A' * A') :
    thrP T * (((univ.filter fun u : Fin (L.kq + 2) → F ↦
        QBad2 L f g W σ y y' A A' B hi z z' (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) ^ (L.kq + 2)) ≤ eQry2T L T (jl n' A' L.d') A := by
  rw [eQry2T]
  refine mul_le_mul' le_rfl ?_
  have hq := card_pos_ne F
  have hq' : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc := card_qryBad2_le L f g W hWH σ y y' A A' B hi z z' hv hood hgap
  set q := (Fintype.card F : ℝ≥0∞)
  set X := (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞)
  set Y := (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t
  have hP : q ^ (L.kq + 2) = q ^ (L.kq + 1) * q := pow_succ _ _
  have hP0 : q ^ (L.kq + 1) ≠ 0 := pow_ne_zero _ hq
  have hPt : q ^ (L.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top hq'
  calc _ ≤ (q ^ (L.kq + 1) * X + q * (q ^ (L.kq + 1) * Y)) / q ^ (L.kq + 2) := by gcongr
    _ = q ^ (L.kq + 1) * X / (q ^ (L.kq + 1) * q) + (q ^ (L.kq + 1) * q) * Y / (q ^ (L.kq + 1) * q) := by
      rw [ENNReal.add_div, hP]; ring_nf
    _ = X / q + Y := by
      rw [ENNReal.mul_div_mul_left _ _ hP0 hPt, mul_comm (q ^ (L.kq + 1) * q) Y,
        ENNReal.mul_div_cancel_right (mul_ne_zero hP0 hq) (ENNReal.mul_ne_top hPt hq')]

end Tail

/-! ## The deployed code (`tailE2`, `finE2` at `|E2| = 2^128`) -/

/-- `2048·T·(B^w·2^128 + a·n^w) ≤ epsIBNum·2^64·n^w` bounds `T/2^64 · (a/2^128 + (B/n)^w)` by `εIB = epsIBNum·2^-139`
(`qry_le` at a threshold, any coefficient `a`). -/
theorem qryT_le {n w a B T : ℕ} (hn : 0 < n) (h : 2048 * T * (B ^ w * 2 ^ 128 + a * n ^ w) ≤ Params17BS.epsIBNum * 2 ^ 64 * n ^ w) :
    thrP T * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≤ Params17BS.εIB_enn := by
  have hcast : (2048 : ℝ) * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w) ≤ (Params17BS.epsIBNum : ℝ) * 2 ^ 64 * (n : ℝ) ^ w := by
    exact_mod_cast h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR0 : (n : ℝ) ≠ 0 := hnR.ne'
  have key : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) ≤ (Params17BS.epsIBNum : ℝ) * (2 : ℝ)⁻¹ ^ 139 := by
    have e : (T : ℝ) / 2 ^ 64 * ((a : ℝ) / 2 ^ 128 + ((B : ℝ) / n) ^ w) =
        (2048 * T * ((B : ℝ) ^ w * 2 ^ 128 + a * (n : ℝ) ^ w)) * ((2 : ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n : ℝ) ^ w)) := by
      rw [div_pow]
      field_simp
      ring
    have e' : (Params17BS.epsIBNum : ℝ) * 2 ^ 64 * (n : ℝ) ^ w * ((2 : ℝ)⁻¹ ^ 139 / (2 ^ 64 * (n : ℝ) ^ w)) = (Params17BS.epsIBNum : ℝ) * (2 : ℝ)⁻¹ ^ 139 := by
      field_simp
    rw [e, ← e']
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : thrP T * ((a : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + ((B : ℝ≥0∞) / n) ^ w) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.div_ne_top (by simp) (by simp)
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0)
  rw [← ENNReal.toReal_le_toReal hfin
    (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) hn0))]
  simp only [thrP, Params17BS.εIB_enn, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact key

/-- **The pair OOD group's escape at a deployed level** is at most `εIB` when the ledger's two-sample row
`oodPairOK L' μ T` holds at `μ = ko + 1`, the code's `δ` (`tailE2`: the OOD functional is the multilinear extension
on `ko + 1` variables). -/
theorem eOod2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst : ℕ)
    (hadm : Params17BS.oodPairOK Lst (ko + 1) T = true) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn := by
  have hn := Params17BS.oodPair_le_εI hadm
  have hc' : ((((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 : ℝ≥0) : ℝ≥0∞) ≤
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc'
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ 2 = _
  simp only [card_E2, thrP_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  ring

/-- **The query message's escape after two OOD claims at a deployed level** is at most `εIB` when the ledger's
`queryMsgOKT` row with `s = 2` holds (`n = 2^h`, `w = t`). -/
theorem eQry2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128 + (t + 2) * Lst * (2 ^ h) ^ t) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst A ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := (t + 2) * Lst) (by positivity) hq
  unfold eQry2T
  rw [card_E2]
  exact this

/-- **The final position group's escape at threshold `T`**: `T/2^64 · ((A − 1)/n)^t`. -/
noncomputable def eFinT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (Fv : FinIface F n)
    (T A : ℕ) : ℝ≥0∞ :=
  thrP T * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t

/-- The bits case: `eFinT` at `T = 2^(64−g)` is `eFin` at grind `g`. -/
theorem eFinT_two_pow {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (Fv : FinIface F n) {g : ℕ}
    (hg : g ≤ 64) (A : ℕ) : eFinT Fv (2 ^ (64 - g)) A = eFin Fv g A := by
  rw [eFinT, eFin, thrP_two_pow hg]

/-- **The final position group's escape** is at most `εIB` from the ledger's final query row (`ℓ' = 0`). -/
theorem eFinT_finE2_le {κ ℓ h kq t c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T A ≤ Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

/-- **MCHG-Merkle `open-before-lam` position escape** at effective agreement `Aeff = A + ΔA`:
`T/2^64 · ((Aeff − 1)/n)^t`. -/
noncomputable def ePosT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (T Aeff : ℕ) : ℝ≥0∞ :=
  thrP T * (((Aeff - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t

theorem ePosT_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Aeff : ℕ)
    (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    ePosT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Aeff ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

/-- **Post-opening `λ` batching escape** (`open-before-lam`): `T/2^64 · ((t + 2)·L'/|F|)`. -/
noncomputable def eLamT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (T Lst : ℕ) : ℝ≥0∞ :=
  thrP T * ((((L.t + 2) * Lst : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))

theorem eLamT_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst : ℕ)
    (hadm : Params17BS.lamOKT t 2 Lst T = true) :
    eLamT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn := by
  have h1 : 2048 * T * (0 ^ 1 * 2 ^ 128 + (t + 2) * Lst * 1 ^ 1) ≤ Params17BS.epsIBNum * 2 ^ 64 * 1 ^ 1 := by
    simp only [Params17BS.lamOKT, Params17BS.admitsT, decide_eq_true_eq] at hadm
    linarith
  have h2 := qryT_le (n := 1) (w := 1) (B := 0) (a := (t + 2) * Lst) (by decide) h1
  unfold eLamT
  simpa only [tailE2, card_E2, Nat.cast_zero, ENNReal.zero_div, zero_pow (by decide : 1 ≠ 0), add_zero] using h2

/-- Legacy MCHG-Merkle query escape alias (kept for compatibility). -/
noncomputable def eQry2TMchg {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (T Lst Aeff : ℕ) : ℝ≥0∞ :=
  thrP T * (((2 * (L.t + 2) * Lst : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + (((Aeff - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t)

theorem eQry2TMchg_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst Aeff : ℕ)
    (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128 + 2 * (t + 2) * Lst * (2 ^ h) ^ t) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2TMchg (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst Aeff ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 2 * (t + 2) * Lst) (by positivity) hq
  unfold eQry2TMchg
  rw [card_E2]
  exact this

/-! ## The deployed slack ladder (`Params17BS`) -/

section Deployed

open Params17BS

/-- **Every level of the slack ladder passes at its fold need** (`levelCheckB` at `foldNeed`), and every fold row
is admitted at its threshold. A check of its own, not derived from `whir_okS`: `levelCheckB` reads the rounds through
`Lvm6.Params.foldRoundOK` (with `lvOf`/`wOf`, as `levelRounds_okOfB` consumes them), `whirOKS` through `Params17B`'s
mirror in `levelRoundsOKB`. The soundness bridges below consume this, `slackLists` and `slackQueries`; the latter two
are derived from `whir_okS`. -/
theorem slackChecks : (List.range 3).all (fun i ↦ levelCheckB levels i (foldNeed.getD i 0) &&
    admitsT (foldNeed.getD i 0) (foldT.getD i 0)) = true := by
  decide +kernel

/-- Control: each level's rounds fail `levelCheckB` at need `b − 1`. -/
theorem levelCheckB_pred_fails : (List.range 3).all (fun i ↦
    !levelCheckB levels i (foldNeed.getD i 0 - 1)) = true := by
  decide +kernel

/-- **The slack ladder's rounds** (B_FOLDG at fold need `b`, B_FRAC at `foldT`): each level's rounds meet the
ladder's round hypotheses (`MidOK`, `FinOK`: `RoundOK`, escape `eRoundT F (foldT[i])` below `1` and at most `εI`, the
chain of agreements, the start, `aOut` at `Aend`), as the deployed `levelRounds_ok` gives them at grind 10. -/
theorem slackRounds_ok {F : Type} [Fintype F] (hF : Fintype.card F = 2 ^ 128) {i : ℕ} (hi : i < 3) :
    (∀ s, 1 ≤ s → s < 1 + (lvOf levels i).2.2.1 → RoundOK (Fintype.card F)
      (roundN (lvOf levels i).1 (lvOf levels i).2.1) (roundD (lvOf levels i).1 (lvOf levels i).2.2.1)
      (parOfB (foldNeed.getD i 0) levels i s)) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf levels i).2.2.1 →
      eRoundT F (foldT.getD i 0) (parOfB (foldNeed.getD i 0) levels i s) < 1) ∧
    (∀ s, 1 ≤ s → s < 1 + (lvOf levels i).2.2.1 →
      eRoundT F (foldT.getD i 0) (parOfB (foldNeed.getD i 0) levels i s) ≤ Params17BS.εIB_enn) ∧
    (∀ s, 1 ≤ s → s + 1 < 1 + (lvOf levels i).2.2.1 →
      (parOfB (foldNeed.getD i 0) levels i s).A ≤ (parOfB (foldNeed.getD i 0) levels i (s + 1)).A - 1) ∧
    (0 < (lvOf levels i).2.2.1 →
      (lvOf levels i).2.2.2.1 - (lvOf levels i).2.2.1 ≤ (parOfB (foldNeed.getD i 0) levels i 1).A - 1) ∧
    aOut (fun s ↦ (parOfB (foldNeed.getD i 0) levels i s).A) ((lvOf levels i).2.2.2.1 - (lvOf levels i).2.2.1) 1
      (lvOf levels i).2.2.1 = (lvOf levels i).2.2.2.1 := by
  have h := List.all_eq_true.mp slackChecks i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h
  exact levelRounds_okOfB hF h.1 h.2

/-- Level `i`'s rows from `whir_okS` (`levelOKS` at `stackedClaims`, `oodSamples`). -/
theorem levelOKS_of_whir {i : ℕ} (hi : i < 3) : levelOKS stackedClaims oodSamples i = true := by
  have h := whir_okS
  simp only [whirOKS, whirOKSAt, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)

/-- The slack ledger's list and OOD terms per level, read off `whir_okS` (`listOKS`'s first two conjuncts). -/
theorem slackLists : (List.range 3).all (fun i ↦
    decide (roundN (lvAt i).1 (lvAt i).2.1 * roundD (lvAt i).1 (lvAt i).2.2.1 <
      ((lvAt i).2.2.2.1 - (lvAt i).2.2.1) * ((lvAt i).2.2.2.1 - (lvAt i).2.2.1)) &&
    oodPairOK (Params17B.listOf (lvAt i)) ((lvAt i).1 + (lvAt i).2.2.1) (oodT.getD i 0)) = true := by
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  have h := levelOKS_of_whir (List.mem_range.mp hi)
  simp only [levelOKS, listOKS, Bool.and_eq_true] at h
  simp only [Bool.and_eq_true, Params17B.listOf]
  exact ⟨h.1.1.2.1.1, h.1.1.2.1.2⟩

open Classical in
/-- **The slack ladder's pair OOD groups at every level `j < 3`** (B_OOD2): at `j = 0` §6.1's group on the stacked
polynomial's code (its second claim joins the batch, `stackedClaims`), at `j = 1, 2` the group drawn after level
`j − 1`'s commitment; each for the code of level `j` (`κ' = κ_j`, `ℓ' = k_j`, `2^h'` positions with `h' = κ_j + R_j`, start
agreement `A' = Aend_j − k_j`), has escape at most `εI`: the share of bad draws times `thrP (oodT[j])`. The
ledger's `μ = κ_j + k_j` is the code's `δ = ko + 1` (`hκ`). -/
theorem slackOod2_le {j : ℕ} (hj : j < 3) {ko ℓ h kq t c : ℕ}
    {hκ : 0 + (lvAt j).2.2.1 + (lvAt j).1 = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : h ≤ 64} {hh' : (lvAt j).1 + (lvAt j).2.1 ≤ 64} {hc : 0 < c} {hch : c * h ≤ 128}
    {ht : t ≤ (kq + 1) * c}
    (g : Wd E2 (2 ^ ((lvAt j).1 + (lvAt j).2.1)) (0 + (lvAt j).2.2.1)) :
    let L := tailE2 ko ℓ h (lvAt j).1 (lvAt j).2.2.1 ((lvAt j).1 + (lvAt j).2.1) kq t c hκ hko hℓ hℓ' hh hh'
      hc hch ht
    thrP (oodT.getD j 0) * (((univ.filter fun u : Fin ((L.ko + 1) + (L.ko + 1)) → E2 ↦
        ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 g ((lvAt j).2.2.2.1 - (lvAt j).2.2.1)).card : ℝ≥0∞) /
        (Fintype.card E2 : ℝ≥0∞) ^ ((L.ko + 1) + (L.ko + 1))) ≤ Params17BS.εIB_enn := by
  intro L
  have h := List.all_eq_true.mp slackLists j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hgap, hood⟩ := h
  have hμ : (lvAt j).1 + (lvAt j).2.2.1 = ko + 1 := by omega
  rw [hμ] at hood
  refine (ood2_escape_le L _ g _ hgap).trans ?_
  exact eOod2T_tailE2_le _ _ hood

/-- The slack ledger's query rows per level (`s = oodSamples = 2`, at `A_eff = A_end + ΔA`), read off `whir_okS`. -/
theorem slackQueries : (List.range 3).all (fun i ↦
    queryMsgOKT (lvAt i).1 (lvAt i).2.1 (aEff i) (queries.getD i 0) oodSamples (nextList i)
      (queryT.getD i 0)) = true := by
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  have h := levelOKS_of_whir (List.mem_range.mp hi)
  simp only [levelOKS, queryOKT, Bool.and_eq_true] at h
  exact h.1.2.1.1

/-- The slack ledger's post-opening `λ` rows on levels 0 and 1, read off `whir_okS`. -/
theorem slackLams : (List.range 2).all (fun i ↦
    lamOKT (queries.getD i 0) oodSamples (nextList i) (lamT.getD i 0)) = true := by
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  have hi2 : i < 2 := List.mem_range.mp hi
  have h := levelOKS_of_whir (show i < 3 by omega)
  simp only [levelOKS, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with hge | hlam
  · omega
  · exact hlam

/-- **The slack ladder's position escape on levels 0 and 1** (`open-before-lam`, at `A_eff`). -/
theorem slackPosMchg_le {i : ℕ} (hi : i < 2) {ko ℓ kq c : ℕ}
    {hκ : 0 + (lvAt (i + 1)).2.2.1 + (lvAt (i + 1)).1 = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ}
    {hℓ' : ℓ ≤ 64} {hh : (lvAt i).1 + (lvAt i).2.1 ≤ 64} {hh' : (lvAt (i + 1)).1 + (lvAt (i + 1)).2.1 ≤ 64}
    {hc : 0 < c} {hch : c * ((lvAt i).1 + (lvAt i).2.1) ≤ 128} {ht : queries.getD i 0 ≤ (kq + 1) * c} :
    ePosT (tailE2 ko ℓ ((lvAt i).1 + (lvAt i).2.1) (lvAt (i + 1)).1 (lvAt (i + 1)).2.2.1
      ((lvAt (i + 1)).1 + (lvAt (i + 1)).2.1) kq (queries.getD i 0) c hκ hko hℓ hℓ' hh hh' hc hch ht)
      (queryT.getD i 0) (aEff i) ≤ Params17BS.εIB_enn := by
  have hq := List.all_eq_true.mp slackQueries i (List.mem_range.mpr (by omega))
  simp only [queryMsgOKT, Params17B.qE, Params17B.roundN] at hq
  exact ePosT_tailE2_le _ _ (of_decide_eq_true hq)

/-- **The slack ladder's `λ` batching escape on levels 0 and 1** (`open-before-lam`). -/
theorem slackLam_le {i : ℕ} (hi : i < 2) {ko ℓ kq c : ℕ}
    {hκ : 0 + (lvAt (i + 1)).2.2.1 + (lvAt (i + 1)).1 = ko + 1} {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ}
    {hℓ' : ℓ ≤ 64} {hh : (lvAt i).1 + (lvAt i).2.1 ≤ 64} {hh' : (lvAt (i + 1)).1 + (lvAt (i + 1)).2.1 ≤ 64}
    {hc : 0 < c} {hch : c * ((lvAt i).1 + (lvAt i).2.1) ≤ 128} {ht : queries.getD i 0 ≤ (kq + 1) * c} :
    eLamT (tailE2 ko ℓ ((lvAt i).1 + (lvAt i).2.1) (lvAt (i + 1)).1 (lvAt (i + 1)).2.2.1
      ((lvAt (i + 1)).1 + (lvAt (i + 1)).2.1) kq (queries.getD i 0) c hκ hko hℓ hℓ' hh hh' hc hch ht)
      (lamT.getD i 0) (Params17B.listOf (lvAt (i + 1))) ≤ Params17BS.εIB_enn := by
  have hlam := List.all_eq_true.mp slackLams i (List.mem_range.mpr hi)
  have hnext : nextList i = Params17B.listOf (lvAt (i + 1)) := by simp [nextList, show i + 1 < 3 by omega]
  rw [hnext] at hlam
  exact eLamT_tailE2_le _ _ hlam

/-- **The slack ladder's final positions** (level 2, `ℓ' = 0`, `queryT[2]`): at the final code (`2^h` positions,
`h = κ_2 + R_2`, `t = w_2`), the final group's escape `eFinT` is at most `εIB` even at `A_eff = A_end + ΔA`. -/
theorem slackFinMchg_le {κ ℓ kq c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : (lvAt 2).1 + (lvAt 2).2.1 ≤ 64} {hc : 0 < c} {hch : c * ((lvAt 2).1 + (lvAt 2).2.1) ≤ 128}
    {ht : queries.getD 2 0 ≤ (kq + 1) * c} :
    eFinT (finE2 κ ℓ ((lvAt 2).1 + (lvAt 2).2.1) kq (queries.getD 2 0) c hκ hℓ hℓ' hh hc hch ht)
      (queryT.getD 2 0) (aEff 2) ≤ Params17BS.εIB_enn := by
  have hq := List.all_eq_true.mp slackQueries 2 (List.mem_range.mpr (by omega))
  simp only [queryMsgOKT, Params17B.qE, Params17B.roundN] at hq
  exact eFinT_finE2_le _ _ (of_decide_eq_true hq)

theorem slackFin_le {κ ℓ kq c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64}
    {hh : (lvAt 2).1 + (lvAt 2).2.1 ≤ 64} {hc : 0 < c} {hch : c * ((lvAt 2).1 + (lvAt 2).2.1) ≤ 128}
    {ht : queries.getD 2 0 ≤ (kq + 1) * c} :
    eFinT (finE2 κ ℓ ((lvAt 2).1 + (lvAt 2).2.1) kq (queries.getD 2 0) c hκ hℓ hℓ' hh hc hch ht)
      (queryT.getD 2 0) (lvAt 2).2.2.2.1 ≤ Params17BS.εIB_enn := by
  refine (le_trans ?_ (@slackFinMchg_le κ ℓ kq c hκ hℓ hℓ' hh hc hch ht))
  unfold eFinT
  gcongr
  exact Nat.le_add_right _ _

end Deployed

/-- Control: at `T = 2^64` (grind 0, every lane passes) the pair OOD escape is the bare pair bound
`C(L', 2)·δ²/|F|²`. -/
theorem eOod2T_two_pow_64 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (Lst : ℕ) :
    eOod2T L (2 ^ 64) Lst = ((Lst.choose 2 * L.δ ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 2 := by
  rw [eOod2T, show (2 ^ 64 : ℕ) = 2 ^ (64 - 0) from rfl, thrP_two_pow (by norm_num), pow_zero, one_mul]

end Lvm6.Whir

end ScopeLvm6WhirNumT

section ScopeLvm6WhirWok
-- New for lvm6 (WP W1). The ladder's weight facts at the deployed levels (`MidOK.hWH`,
-- `MidOK.hglue`, `FinOK.hchk`) for the admitted weights `wokE`: a folded admitted weight ignores the
-- high part `Ŵ_κ·H` (the low part of a multiple of `W_κ` is zero, leanVM `lowMsg_msgPoly_add`); the
-- glue keeps tables affine in each variable; and the final level's terminal check `chkE` (the tail
-- sumcheck of `Lvm6WhirSum` on the folded table and the final message's multilinear extension)
-- rejects a final polynomial that violates the claim.




/-!
# The deployed weight facts (W1)

* `MA_wFolds`: folding keeps a table affine in each remaining variable.
* `hWH_E`: **`MidOK.hWH`** at `tailE2`; `hglue_E`: **`MidOK.hglue`** at `tailE2`.
* `cubeSum_eq_sum`, `mleL g`: the message's multilinear extension on lists, `mleL_bl`, `MA_mleL`.
* `chkE g κ w σ s`: the tail sumcheck; **`hchk_E`**: `FinOK.hchk` at `finE2` (escape `eSum`).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir Polynomial Finset
open scoped ENNReal

theorem MA_wFolds {m : ℕ} : ∀ (j n : ℕ) (rs : List (Rnd E2)) (w : WtE.Wt (m + j)),
    MA (j + n) w.2 → MA n (wFolds (m := m) WtE j rs w).2
  | 0, n, _, _, h => by rw [Nat.zero_add] at h; exact h
  | j + 1, n, rs, w, h => MA_wFolds (m := m) j n rs.tail _
      (MA.fold (by rwa [show j + 1 + n = j + n + 1 by omega] at h) _)

theorem vanNF_eq (κ : ℕ) :
    vanNF κ = C (algebraMap K E2 (vanishingAt κ (basisVec κ))⁻¹) * vanF κ := by
  simp [vanNF, normVanishing, vanF, Polynomial.map_mul]

theorem lowMsgF_highF {κ ℓ : ℕ} (hκ : κ ≤ 64) (hi : List E2) : lowMsgF κ (highF κ ℓ hi) = 0 := by
  rw [highF, vanNF_eq, mul_assoc, mul_left_comm, lowMsgF_vanF_mul hκ]

/-- **`MidOK.hWH`** at a deployed level: a folded admitted weight ignores the high part. -/
theorem hWH_E {ko ℓ : ℕ} (hko : ko + 1 ≤ 64) (w : WtE.Wt (0 + ℓ)) (hw : wokE (ko + 1) ℓ w)
    (rs : List (Rnd E2)) (hi : List E2) :
    WtE.den (wFolds WtE ℓ rs w) (fun _ ↦ highF (ko + 1) ℓ hi) = 0 := by
  show denE _ _ _ = 0
  rw [wFolds_fst, hw.1]
  simp [denE, lowMsgF_highF hko]

/-- **`MidOK.hglue`** at a deployed level. -/
theorem hglue_E {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOut E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 :=
    MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add (MA_add hΦ (MA_mul_const _ (MA_eqL o.z)))
    (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))

/-! ## The final level's terminal check -/

theorem cubeSum_eq_sum : ∀ (n : ℕ) (f : List E2 → E2), cubeSum n f = ∑ c : Fin n → Bool, f (bl c)
  | 0, f => by simp [cubeSum, bl_zero]
  | n + 1, f => by
    rw [cubeSum, cubeSum_eq_sum n, cubeSum_eq_sum n, sum_cube_succ]
    simp [bl_cons]

/-- The multilinear extension of a message on lists. -/
noncomputable def mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) (y : List E2) : E2 :=
  ∑ c, g c * prodL (fun i X ↦ if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) κ y

theorem mleL_bl {κ : ℕ} (g : (Fin κ → Bool) → E2) (c' : Fin κ → Bool) : mleL g (bl c') = g c' := by
  classical
  simp only [mleL, prodL_bl]
  rw [Finset.sum_eq_single c']
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    by_cases h : c' i <;> simp [h]
  · intro c _ hc
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ c' i := by
      by_contra hn
      exact hc (funext fun i ↦ not_not.mp ((not_exists.mp hn) i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    cases h1 : c i <;> cases h2 : c' i <;> simp_all
  · simp

theorem MA_mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) : MA κ (mleL g) :=
  MA_sum _ _ fun c _ ↦ MA_mul_const _ (MA_prodL κ _ fun i X ↦ by split_ifs <;> ring)

/-- The final polynomial's message. -/
def msgOf (κ : ℕ) (s : List E2) : (Fin κ → Bool) → E2 := fun u ↦ s.getD (bitsToNat u) 0

/-- **The terminal check** (`3 × R(2, g)` and `Φ(τ)·m̃(τ) = claim`). -/
noncomputable def chkE (g κ : ℕ) (w : WtE.Wt 0) (σ : E2) (s : List E2) : VerifierProgram Bool :=
  sumP chalE2 g w.2 (mleL (msgOf κ s)) κ [] σ

/-- The claim on the final polynomial is the cube sum of the table times the message. -/
theorem den_fpolyE {κ ℓ : ℕ} (hκ : κ ≤ 64) (w : WtE.Wt 0) (hw : w.1 = κ) (s : List E2) :
    WtE.den w (fpolyE κ ℓ s) = cubeSum κ fun x ↦ w.2 ([] ++ x) * mleL (msgOf κ s) ([] ++ x) := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  show denE _ _ _ = _
  rw [cubeSum_eq_sum]
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero, List.nil_append,
    fpolyE, map_add, lowMsgF_msgPolyF hκ, lowMsgF_highF hκ, add_zero, mleL_bl, msgOf]

theorem eSum_le_εI : eSum E2 2 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eSum
  rw [card_E2]
  have h2 : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by norm_num
  rw [h2, div_eq_mul_inv, ENNReal.inv_pow]
  have hx : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc (2 : ℝ≥0∞)⁻¹ ^ 2 * 2 * 2⁻¹ ^ 128 = ((2 : ℝ≥0∞)⁻¹ * 2) * 2⁻¹ ^ 129 := by ring
    _ = (2 : ℝ≥0∞)⁻¹ ^ 129 := by rw [hx, one_mul]
    _ = ((2 : ℝ≥0∞) ^ 4 * 2⁻¹ ^ 4) * 2⁻¹ ^ 129 := by rw [two_pow_mul_inv_pow, one_mul]
    _ = 16 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by ring
    _ ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by gcongr; norm_num

/-- **`FinOK.hchk`** at the final level: the terminal check rejects a violated claim. -/
theorem hchk_E {κ ℓ gT : ℕ} {εmax : ℝ≥0∞} (hκ : κ ≤ 64) (hg : gT ≤ 64) (he : eSum E2 gT < 1)
    (heT : eSum E2 gT ≤ εmax) (w : WtE.Wt (0 + ℓ)) (hw : wokE κ ℓ w) (σ : E2)
    (rs : List (Rnd E2)) (s : List E2) :
    Nonempty (Spec (chkE gT κ (wFolds WtE ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WtE.den (wFolds WtE ℓ rs w) (fpolyE κ ℓ s) ≠ foldsC ℓ rs σ)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(sumSpec chalE2 gT hg he heT _ _ κ [] _
      (MA_wFolds (m := 0) ℓ κ rs w hw.2) (MA_mleL _)).mono
    (fun _ h ↦ by rwa [den_fpolyE hκ _ (by rw [wFolds_fst]; exact hw.1)] at h)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩

end Lvm6.Whir

end ScopeLvm6WhirWok

section ScopeSubfield32Wok
-- New for lvm6 (WP W1). The ladder's weight facts at the deployed levels (`MidOK.hWH`,
-- `MidOK.hglue`, `FinOK.hchk`) for the admitted weights `wokE`: a folded admitted weight ignores the
-- high part `Ŵ_κ·H` (the low part of a multiple of `W_κ` is zero, leanVM `lowMsg_msgPoly_add`); the
-- glue keeps tables affine in each variable; and the final level's terminal check `chkE` (the tail
-- sumcheck of `Lvm6WhirSum` on the folded table and the final message's multilinear extension)
-- rejects a final polynomial that violates the claim.




/-!
# The deployed weight facts (W1)

* `MA_wFolds`: folding keeps a table affine in each remaining variable.
* `hWH_E`: **`MidOK.hWH`** at `tailE2`; `hglue_E`: **`MidOK.hglue`** at `tailE2`.
* `cubeSum_eq_sum`, `mleL g`: the message's multilinear extension on lists, `mleL_bl`, `MA_mleL`.
* `chkE g κ w σ s`: the tail sumcheck; **`hchk_E`**: `FinOK.hchk` at `finE2` (escape `eSum`).
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Subfield32.Whir Polynomial Finset
open scoped ENNReal

theorem MA_wFolds {m : ℕ} : ∀ (j n : ℕ) (rs : List (Rnd E2)) (w : WtE.Wt (m + j)),
    MA (j + n) w.2 → MA n (wFolds (m := m) WtE j rs w).2
  | 0, n, _, _, h => by rw [Nat.zero_add] at h; exact h
  | j + 1, n, rs, w, h => MA_wFolds (m := m) j n rs.tail _
      (MA.fold (by rwa [show j + 1 + n = j + n + 1 by omega] at h) _)

theorem vanNF_eq (κ : ℕ) :
    vanNF κ = C (algebraMap K E2 (vanishingAt κ (basisVec κ))⁻¹) * vanF κ := by
  simp [vanNF, normVanishing, vanF, Polynomial.map_mul]

theorem lowMsgF_highF {κ ℓ : ℕ} (hκ : κ ≤ 64) (hi : List E2) : lowMsgF κ (highF κ ℓ hi) = 0 := by
  rw [highF, vanNF_eq, mul_assoc, mul_left_comm, lowMsgF_vanF_mul hκ]

/-- **`MidOK.hWH`** at a deployed level: a folded admitted weight ignores the high part. -/
theorem hWH_E {ko ℓ : ℕ} (hko : ko + 1 ≤ 64) (w : WtE.Wt (0 + ℓ)) (hw : wokE (ko + 1) ℓ w)
    (rs : List (Rnd E2)) (hi : List E2) :
    WtE.den (wFolds WtE ℓ rs w) (fun _ ↦ highF (ko + 1) ℓ hi) = 0 := by
  show denE _ _ _ = 0
  rw [wFolds_fst, hw.1]
  simp [denE, lowMsgF_highF hko]

/-- **`MidOK.hglue`** at a deployed level. -/
theorem hglue_E {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOut E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 :=
    MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add (MA_add hΦ (MA_mul_const _ (MA_eqL o.z)))
    (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))

/-! ## The final level's terminal check -/

theorem cubeSum_eq_sum : ∀ (n : ℕ) (f : List E2 → E2), cubeSum n f = ∑ c : Fin n → Bool, f (bl c)
  | 0, f => by simp [cubeSum, bl_zero]
  | n + 1, f => by
    rw [cubeSum, cubeSum_eq_sum n, cubeSum_eq_sum n, sum_cube_succ]
    simp [bl_cons]

/-- The multilinear extension of a message on lists. -/
noncomputable def mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) (y : List E2) : E2 :=
  ∑ c, g c * prodL (fun i X ↦ if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) κ y

theorem mleL_bl {κ : ℕ} (g : (Fin κ → Bool) → E2) (c' : Fin κ → Bool) : mleL g (bl c') = g c' := by
  classical
  simp only [mleL, prodL_bl]
  rw [Finset.sum_eq_single c']
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    by_cases h : c' i <;> simp [h]
  · intro c _ hc
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ c' i := by
      by_contra hn
      exact hc (funext fun i ↦ not_not.mp ((not_exists.mp hn) i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    cases h1 : c i <;> cases h2 : c' i <;> simp_all
  · simp

theorem MA_mleL {κ : ℕ} (g : (Fin κ → Bool) → E2) : MA κ (mleL g) :=
  MA_sum _ _ fun c _ ↦ MA_mul_const _ (MA_prodL κ _ fun i X ↦ by split_ifs <;> ring)

/-- The final polynomial's message. -/
def msgOf (κ : ℕ) (s : List E2) : (Fin κ → Bool) → E2 := fun u ↦ s.getD (bitsToNat u) 0

/-- **The terminal check** (`3 × R(2, g)` and `Φ(τ)·m̃(τ) = claim`). -/
noncomputable def chkE (g κ : ℕ) (w : WtE.Wt 0) (σ : E2) (s : List E2) : VerifierProgram Bool :=
  sumP chalE2 g w.2 (mleL (msgOf κ s)) κ [] σ

/-- The claim on the final polynomial is the cube sum of the table times the message. -/
theorem den_fpolyE {κ ℓ : ℕ} (hκ : κ ≤ 64) (w : WtE.Wt 0) (hw : w.1 = κ) (s : List E2) :
    WtE.den w (fpolyE κ ℓ s) = cubeSum κ fun x ↦ w.2 ([] ++ x) * mleL (msgOf κ s) ([] ++ x) := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  show denE _ _ _ = _
  rw [cubeSum_eq_sum]
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero, List.nil_append,
    fpolyE, map_add, lowMsgF_msgPolyF hκ, lowMsgF_highF hκ, add_zero, mleL_bl, msgOf]

theorem eSum_le_εI : eSum E2 2 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  unfold eSum
  rw [card_E2]
  have h2 : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by norm_num
  rw [h2, div_eq_mul_inv, ENNReal.inv_pow]
  have hx : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc (2 : ℝ≥0∞)⁻¹ ^ 2 * 2 * 2⁻¹ ^ 128 = ((2 : ℝ≥0∞)⁻¹ * 2) * 2⁻¹ ^ 129 := by ring
    _ = (2 : ℝ≥0∞)⁻¹ ^ 129 := by rw [hx, one_mul]
    _ = ((2 : ℝ≥0∞) ^ 4 * 2⁻¹ ^ 4) * 2⁻¹ ^ 129 := by rw [two_pow_mul_inv_pow, one_mul]
    _ = 16 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by ring
    _ ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by gcongr; norm_num

/-- **`FinOK.hchk`** at the final level: the terminal check rejects a violated claim. -/
theorem hchk_E {κ ℓ gT : ℕ} {εmax : ℝ≥0∞} (hκ : κ ≤ 64) (hg : gT ≤ 64) (he : eSum E2 gT < 1)
    (heT : eSum E2 gT ≤ εmax) (w : WtE.Wt (0 + ℓ)) (hw : wokE κ ℓ w) (σ : E2)
    (rs : List (Rnd E2)) (s : List E2) :
    Nonempty (Spec (chkE gT κ (wFolds WtE ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WtE.den (wFolds WtE ℓ rs w) (fpolyE κ ℓ s) ≠ foldsC ℓ rs σ)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(sumSpec chalE2 gT hg he heT _ _ κ [] _
      (MA_wFolds (m := 0) ℓ κ rs w hw.2) (MA_mleL _)).mono
    (fun _ h ↦ by rwa [den_fpolyE hκ _ (by rw [wFolds_fst]; exact hw.1)] at h)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩

/-- **Direct terminal check (`tail = 0`, Rank 1)**: directly checks `⟨w, s⟩ = σ` over `{0, 1}^κ` with 0 rounds. -/
noncomputable def chkDirect (κ : ℕ) (w : WtE.Wt 0) (σ : E2) (s : List E2) : VerifierProgram Bool :=
  VerifierProgram.ret (decide (cubeSum κ (fun x ↦ w.2 ([] ++ x) * mleL (msgOf κ s) ([] ++ x)) = σ))

/-- **`FinOK.hchk`** for direct terminal check (`0` rounds, `0` error). -/
theorem hchk_direct {κ ℓ : ℕ} {εmax : ℝ≥0∞} (hκ : κ ≤ 64) (w : WtE.Wt (0 + ℓ)) (hw : wokE κ ℓ w) (σ : E2)
    (rs : List (Rnd E2)) (s : List E2) :
    Nonempty (Spec (chkDirect κ (wFolds WtE ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WtE.den (wFolds WtE ℓ rs w) (fpolyE κ ℓ s) ≠ foldsC ℓ rs σ)
      (fun b _ ↦ b = false) εmax 0 0) :=
  ⟨(Spec.ret (Post := fun b _ ↦ b = false) _).mono
    (fun _ h ↦ decide_eq_false (by rwa [den_fpolyE hκ _ (by rw [wFolds_fst]; exact hw.1)] at h))
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Wok

section ScopeLvm6TwoLevelIface
-- Frozen Day-0 Interface Contract (`Lvm6TwoLevelIface`) between Workstream A (shared 2L WHIR backend)
-- and Workstream B (`1-SP` circuit), calibrated to real-silicon `32 B` `rf-oracle` salt physics:
--   * `3` Keccak perms/leaf: `<= 370 B` (`368 B` = `46 u64` = `92 u32`, odd tag `373 B`),
--   * `4` Keccak perms/leaf: `<= 506 B` (`496 B` = `31 E2` via `L1Recover`, odd tag `501 B`),
--   * `5` Keccak perms/leaf: `<= 642 B` (`640 B` = `80 u64` = `160 u32`, odd tag `645 B`).
-- Supports BOTH `1SP-M19-[7,4]` (`ht = [26, 25]`, `368 B` L0 + `240/256 B` L1, `402.7M` perms)
-- AND `1SP-M21-[8,5]` (`ht = [26, 25]` `570.4M` perms / `ht = [26, 24]` `486.6M` perms, `640 B` L0 + `496 B` L1 `L1Recover`),
-- under BOTH `logCap = 2^96` (`PTop28`, `εIB = 2046·2^-139`) and `logCap = 2^120` (`PTop31`, `εIB = 1983·2^-139`).




set_option autoImplicit false

namespace Lvm6.TwoLevel

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile Lvm.Bip Lvm6.Subfield32.Deployed
open scoped NNReal ENNReal

/-! ## 1. Security profile (`logCap ∈ {2^96, 2^120}`) -/

/-- Frozen security profile parameterized over `logCapBits ∈ {96, 120}`. -/
structure LogCapProfile where
  /-- Exponent `b` in `logCap = 2^b` (`96` today, `120` under PR #417). -/
  logCapBits   : Nat
  /-- Top-band MCHG byte width (`28` for `PTop28` at `2^96`, `31` for `PTop31` at `2^120`, or `32`). -/
  topBytes     : Nat
  /-- Inner Steps `1..15` Merkle digest width in bytes (`28` legacy at `2^96`, `32` full 256-bit at `2^120`). -/
  innerBytes   : Nat
  /-- Per-query `FullMerkleLog` `refOffsets` target cap (`K_ref = 7` covers P17, Leaf, P17B, and 1-SP). -/
  kRefFull     : Nat
  /-- Units of `2^-139` charged to `fullBadCount / 2^256` (`1` at `2^96`, `64` at `2^120`). -/
  fullBadUnits : Nat
  /-- Interactive escape numerator `epsIBNum` in `εIB = epsIBNum · 2^-139` (`2046` at `2^96`, `1983` at `2^120`). -/
  epsIBNum     : Nat

namespace LogCapProfile

/-- Current `Contract/Security.lean` profile (`logCap = 2^96`, `PTop28`, `εIB = 2046·2^-139`). -/
def p96 : LogCapProfile where
  logCapBits   := 96
  topBytes     := 28
  innerBytes   := 28
  kRefFull     := 7
  fullBadUnits := 1
  epsIBNum     := 2046

/-- PR #417 profile (`logCap = 2^120`, `PTop31`, full `32 B` inner digests, `εIB = 1983·2^-139`). -/
def p120 : LogCapProfile where
  logCapBits   := 120
  topBytes     := 31
  innerBytes   := 32
  kRefFull     := 7
  fullBadUnits := 64
  epsIBNum     := 1983

/-- Interactive error ceiling `εIB = epsIBNum · 2^-139` in `ℝ≥0`. -/
noncomputable def εIB (p : LogCapProfile) : ℝ≥0 := (p.epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139

/-- Interactive error ceiling `εIB` lifted to `ℝ≥0∞`. -/
noncomputable def εIB_enn (p : LogCapProfile) : ℝ≥0∞ := (p.epsIBNum : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139

theorem εIB_coe (p : LogCapProfile) : ((p.εIB : ℝ≥0) : ℝ≥0∞) = p.εIB_enn := by
  simp [εIB, εIB_enn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.inv_pow]

/-- Exact total error-ledger check: `epsIBNum + fullBadUnits + 1 (BadOff) ≤ 2048 = 2^-128 / 2^-139`
and `kRefFull ≤ 256 = 2^8` (per-query `FullMerkleLog` target cap at `logCap = 2^120`). -/
def ledgerOK (p : LogCapProfile) : Bool :=
  decide (p.logCapBits = 96 ∨ p.logCapBits = 120) &&
  decide (p.epsIBNum + p.fullBadUnits + 1 ≤ 2048) &&
  decide (p.kRefFull ≤ 256)

theorem p96_ledger_ok : p96.ledgerOK = true := by decide
theorem p120_ledger_ok : p120.ledgerOK = true := by decide

theorem εIB_lt_one_of_ledger {p : LogCapProfile} (h : p.ledgerOK = true) : p.εIB_enn < 1 := by
  unfold ledgerOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← p.εIB_coe, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  unfold εIB
  have heNat : p.epsIBNum ≤ 2 ^ 11 := by omega
  have he : (p.epsIBNum : ℝ≥0) ≤ (2 : ℝ≥0) ^ 11 := by
    have hcast : ((p.epsIBNum : ℕ) : ℝ≥0) ≤ (((2 ^ 11 : ℕ) : ℝ≥0)) := Nat.cast_le.mpr heNat
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact hcast
  have h2ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have h1 : (2 : ℝ≥0)⁻¹ < 1 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  have h127 : (2 : ℝ≥0)⁻¹ ^ 127 ≤ 1 := pow_le_one₀ zero_le h1.le
  have hsplit : (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 11 * ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127) := by
    rw [← pow_succ', ← pow_add]
  calc (p.epsIBNum : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139
      ≤ (2 : ℝ≥0) ^ 11 * (2 : ℝ≥0)⁻¹ ^ 139 := mul_le_mul_of_nonneg_right he zero_le
    _ = ((2 : ℝ≥0) ^ 11 * (2 : ℝ≥0)⁻¹ ^ 11) * ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127) := by
          rw [hsplit, mul_assoc]
    _ = (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ 127 := by
          rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow, one_mul]
    _ ≤ (2 : ℝ≥0)⁻¹ * 1 := mul_le_mul_of_nonneg_left h127 zero_le
    _ = (2 : ℝ≥0)⁻¹ := mul_one _
    _ < 1 := h1

/-- `PHI-DISJ-E1` exponent multiplier `2 * logCapBits + 1` (`193` at `2^96`, `241` at `2^120`). -/
def expMul (p : LogCapProfile) : Nat := 2 * p.logCapBits + 1

/-- `PHI-DISJ-E1` drift shift `139 - logCapBits` (`43` at `2^96`, `19` at `2^120`). -/
def driftShift (p : LogCapProfile) : Nat := 139 - p.logCapBits

/-- Top-band base drift units `1024 + fullBadUnits` (`1025` at `2^96`, `1088` at `2^120`). -/
def topStepUnits (p : LogCapProfile) : Nat := 1024 + p.fullBadUnits

/-- Profile-specific compact MCHG width code `0..5` (`32/28/26/25/24/23` at `96`; `32/31/30/29` at `120`). -/
def widthCode (p : LogCapProfile) (bw : Nat) : Nat :=
  if p.logCapBits = 96 then
    match bw with | 32 => 0 | 28 => 1 | 26 => 2 | 25 => 3 | 24 => 4 | 23 => 5 | _ => 0
  else
    match bw with | 32 => 0 | 31 => 1 | 30 => 2 | 29 => 3 | _ => 0

/-- Profile-specific MCHG width validity predicate (`{32, 31, 30, 29}` ONLY at `2^120`). -/
def widthValidB (p : LogCapProfile) (bw : Nat) : Bool :=
  if p.logCapBits = 96 then
    bw == 32 || bw == 28 || bw == 26 || bw == 25 || bw == 24 || bw == 23
  else
    bw == 32 || bw == 31 || bw == 30 || bw == 29

end LogCapProfile

/-! ## 2. Real-silicon `32 B`-salt Keccak leaf-width physics -/

/-- Exact Keccak-f[1600] permutation count for an `rf-oracle` MCHG leaf query:
`32 B` salt + `payloadBytes` + `5 B` `hdr5` + `≥ 1 B` Keccak-256 domain/pad, rate `136 B`.
Max payload for `k` perms is `136 * k - 38` (`3p: ≤ 370 B`, `4p: ≤ 506 B`, `5p: ≤ 642 B`). -/
def keccakPermsSalted (payloadBytes : Nat) : Nat :=
  (32 + payloadBytes + 5 + 1 + 135) / 136

/-- Exact `32 B`-salt permutation counts and cliffs (verified by kernel `decide`). -/
theorem salted_perm_cliffs :
    keccakPermsSalted 240 = 3 ∧ keccakPermsSalted 256 = 3 ∧
    keccakPermsSalted 368 = 3 ∧ keccakPermsSalted 370 = 3 ∧ keccakPermsSalted 384 = 4 ∧
    keccakPermsSalted 496 = 4 ∧ keccakPermsSalted 504 = 4 ∧ keccakPermsSalted 506 = 4 ∧
    keccakPermsSalted 512 = 5 ∧ keccakPermsSalted 640 = 5 ∧ keccakPermsSalted 642 = 5 := by
  decide

/-- Leaf payload and recovery profile for a 2-level WHIR Merkle commitment (`tree < 2`). -/
structure LeafWidthProfile where
  /-- L0 leaf wire/hash payload bytes (`368 B` = `46 u64` = `92 u32` `3p`, or `640 B` = `80 u64` = `160 u32` `5p`). -/
  l0PayloadBytes : Nat
  /-- L1 leaf wire/hash payload bytes (`240 B` = `15 E2` / `256 B` = `16 E2`, or `496 B` = `31 E2` `4p`). -/
  l1PayloadBytes : Nat
  /-- Full recovered L1 row width in `E2` elements (`16` for `fold = 4`, `32` for `fold = 5`). -/
  l1FullE2       : Nat
  /-- Omitted L1 tail bytes recovered algebraically via `L1Recover` (`16` when recovering last lane, `0` if full). -/
  l1OmitBytes    : Nat

namespace LeafWidthProfile

def l0QueryTag (lp : LeafWidthProfile) : Nat := lp.l0PayloadBytes + 5
def l1QueryTag (lp : LeafWidthProfile) : Nat := lp.l1PayloadBytes + 5
def l0Perms (lp : LeafWidthProfile) : Nat := keccakPermsSalted lp.l0PayloadBytes
def l1Perms (lp : LeafWidthProfile) : Nat := keccakPermsSalted lp.l1PayloadBytes

/-- Leaf payload bytes indexed by `tree ∈ {0, 1}`. -/
def leafBytesAt (lp : LeafWidthProfile) : Nat → Nat
  | 0 => lp.l0PayloadBytes
  | _ => lp.l1PayloadBytes

/-- Total Merkle Keccak permutations across both trees `(h0, h1)` (`(perms + 1) * 2^h`, since every
`69 B` internal node `+ 32 B` salt `+ 1 B` pad = `102 B ≤ 136 B` costs `1` perm). -/
def merklePerms2L (lp : LeafWidthProfile) (h0 h1 : Nat) : Nat :=
  2 ^ h0 * (lp.l0Perms + 1) + 2 ^ h1 * (lp.l1Perms + 1)

/-- `1SP-M19-[7,4]` L0 `368 B` (`46 u64` = `92 u32`, `3p`, tag `373 B`) + L1 `240 B` (`15 E2` `L1Recover`, tag `245 B`). -/
def m19_368_240 : LeafWidthProfile where
  l0PayloadBytes := 368
  l1PayloadBytes := 240
  l1FullE2       := 16
  l1OmitBytes    := 16

/-- `1SP-M19-[7,4]` L0 `368 B` (`3p`, tag `373 B`) + L1 full `256 B` (`16 E2`, tag `261 B`). -/
def m19_368_256 : LeafWidthProfile where
  l0PayloadBytes := 368
  l1PayloadBytes := 256
  l1FullE2       := 16
  l1OmitBytes    := 0

/-- `1SP-M20-[7,4]` `Mask126`: L0 `504 B` (`63 u64` = `126 u32`, `4p`, tag `509 B`)
+ L1 `240 B` (`15 E2` `L1Recover`, `3p`, tag `245 B`). -/
def m20_504_240 : LeafWidthProfile where
  l0PayloadBytes := 504
  l1PayloadBytes := 240
  l1FullE2       := 16
  l1OmitBytes    := 16

/-- `1SP-M20-[7,4]` `Mask126`: L0 `504 B` (`63 u64` = `126 u32`, `4p`, tag `509 B`)
+ L1 full `256 B` (`16 E2`, `3p`, tag `261 B`). -/
def m20_504_256 : LeafWidthProfile where
  l0PayloadBytes := 504
  l1PayloadBytes := 256
  l1FullE2       := 16
  l1OmitBytes    := 0

/-- `1SP-M20-[7,5]` `Mask92`: L0 `368 B` (`46 u64` = `92 u32`, `3p`, tag `373 B`)
+ L1 `496 B` (`31 E2` `L1Recover`, `4p`, tag `501 B`, `residualLog = 8`). -/
def m20_368_496 : LeafWidthProfile where
  l0PayloadBytes := 368
  l1PayloadBytes := 496
  l1FullE2       := 32
  l1OmitBytes    := 16

/-- `1SP-M20-[7,5]` `Mask126`: L0 `504 B` (`63 u64` = `126 u32`, `4p`, tag `509 B`)
+ L1 `496 B` (`31 E2` `L1Recover`, `4p`, tag `501 B`, `residualLog = 8`). -/
def m20_504_496 : LeafWidthProfile where
  l0PayloadBytes := 504
  l1PayloadBytes := 496
  l1FullE2       := 32
  l1OmitBytes    := 16

/-- `1SP-M21-[8,5]` zero-leaf-rewrite: L0 `640 B` (`80 u64` = `160 u32` `Mask160`, `5p`, tag `645 B`)
+ L1 `496 B` (`31 E2` `L1Recover`, `4p`, tag `501 B`). -/
def m21_640_496 : LeafWidthProfile where
  l0PayloadBytes := 640
  l1PayloadBytes := 496
  l1FullE2       := 32
  l1OmitBytes    := 16

/-- Exact odd wire tags & `qTagLen = 1` compatibility across all real-EPYC 2L profiles. -/
theorem tags_mchg_valid :
    m19_368_240.l0QueryTag = 373 ∧ m19_368_240.l1QueryTag = 245 ∧
    m19_368_256.l0QueryTag = 373 ∧ m19_368_256.l1QueryTag = 261 ∧
    m20_504_240.l0QueryTag = 509 ∧ m20_504_240.l1QueryTag = 245 ∧
    m20_504_256.l0QueryTag = 509 ∧ m20_504_256.l1QueryTag = 261 ∧
    m20_368_496.l0QueryTag = 373 ∧ m20_368_496.l1QueryTag = 501 ∧
    m20_504_496.l0QueryTag = 509 ∧ m20_504_496.l1QueryTag = 501 ∧
    m21_640_496.l0QueryTag = 645 ∧ m21_640_496.l1QueryTag = 501 ∧
    qTagLen m19_368_240.l0QueryTag = 1 ∧ qTagLen m19_368_240.l1QueryTag = 1 ∧
    qTagLen m19_368_256.l1QueryTag = 1 ∧
    qTagLen m20_504_240.l0QueryTag = 1 ∧ qTagLen m20_504_240.l1QueryTag = 1 ∧
    qTagLen m20_504_256.l1QueryTag = 1 ∧
    qTagLen m20_368_496.l0QueryTag = 1 ∧ qTagLen m20_368_496.l1QueryTag = 1 ∧
    qTagLen m20_504_496.l0QueryTag = 1 ∧ qTagLen m20_504_496.l1QueryTag = 1 ∧
    qTagLen m21_640_496.l0QueryTag = 1 ∧ qTagLen m21_640_496.l1QueryTag = 1 := by
  decide

/-- Exact `32 B`-salt Merkle permutation totals on real 16c EPYC (`ht = [27, 26]` excluded as DOA):
  * `M20-[7,5] Mask92` `ht = [26, 24]`: `352,321,536` (`352.3M` perms, `PT-15` KING `0/100k`!),
  * `M20-[7,5] Mask92` `ht = [26, 25]`: `436,207,616` (`436.2M` perms, `PT-15` `0/100k`!),
  * `M20-[7,5] Mask126` `ht = [26, 24]`: `419,430,400` (`419.4M` perms, `1M`-cap `PT-15` KING `0/100k`!),
  * `M20-[7,5] Mask126` `ht = [25, 24]`: `251,658,240` (`251.7M` perms, ultra-safe `PT-15` fallback!),
  * `Mask92` `ht = [26, 25]`: `402,653,184`, `ht = [26, 26]`: `536,870,912`,
  * `Mask126` `ht = [26, 25]`: `469,762,048`, `ht = [26, 26]`: `603,979,776`,
  * `Mask160` `ht = [26, 25]`: `570,425,344`, `ht = [26, 24]`: `486,539,264`. -/
theorem merkle_perms_exact :
    m19_368_240.merklePerms2L 26 25 = 402653184 ∧
    m19_368_256.merklePerms2L 26 25 = 402653184 ∧
    m19_368_240.merklePerms2L 26 26 = 536870912 ∧
    m20_368_496.merklePerms2L 26 24 = 352321536 ∧
    m20_368_496.merklePerms2L 26 25 = 436207616 ∧
    m20_504_496.merklePerms2L 26 24 = 419430400 ∧
    m20_504_496.merklePerms2L 25 24 = 251658240 ∧
    m20_504_240.merklePerms2L 26 25 = 469762048 ∧
    m20_504_256.merklePerms2L 26 25 = 469762048 ∧
    m20_504_240.merklePerms2L 26 26 = 603979776 ∧
    m21_640_496.merklePerms2L 26 25 = 570425344 ∧
    m21_640_496.merklePerms2L 26 24 = 486539264 := by
  decide

theorem isMchgLeaf_m19_240 : isMchgLeafLen m19_368_240.l0QueryTag ∧ isMchgLeafLen m19_368_240.l1QueryTag := by
  unfold isMchgLeafLen m19_368_240 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m19_256 : isMchgLeafLen m19_368_256.l0QueryTag ∧ isMchgLeafLen m19_368_256.l1QueryTag := by
  unfold isMchgLeafLen m19_368_256 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_240 : isMchgLeafLen m20_504_240.l0QueryTag ∧ isMchgLeafLen m20_504_240.l1QueryTag := by
  unfold isMchgLeafLen m20_504_240 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_256 : isMchgLeafLen m20_504_256.l0QueryTag ∧ isMchgLeafLen m20_504_256.l1QueryTag := by
  unfold isMchgLeafLen m20_504_256 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_368_496 : isMchgLeafLen m20_368_496.l0QueryTag ∧ isMchgLeafLen m20_368_496.l1QueryTag := by
  unfold isMchgLeafLen m20_368_496 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m20_504_496 : isMchgLeafLen m20_504_496.l0QueryTag ∧ isMchgLeafLen m20_504_496.l1QueryTag := by
  unfold isMchgLeafLen m20_504_496 l0QueryTag l1QueryTag; decide

theorem isMchgLeaf_m21_496 : isMchgLeafLen m21_640_496.l0QueryTag ∧ isMchgLeafLen m21_640_496.l1QueryTag := by
  unfold isMchgLeafLen m21_640_496 l0QueryTag l1QueryTag; decide

/-- Exact `32 B`-salted Merkle permutation count for `1SP-M21-[8,5]-Mask160` at `ht = [25, 24]`:
`2^25 * (5 + 1) + 2^24 * (4 + 1) = 285,212,672` (`285.2M` perms = `11.4 s` `NoPoW @ 30.5M`, `0/100k` Floor-safe!). -/
theorem merkle_perms_m21_2524 : m21_640_496.merklePerms2L 25 24 = 285212672 := by decide

end LeafWidthProfile

/-! ## 3. Frozen `StackCommitIface` contract & verified dummy test instances -/

/-- Frozen Day-0 handoff contract from a `1-SP` circuit front (Workstream B) to the shared
2-level WHIR commitment & opening backend (Workstream A). -/
structure StackCommitIface where
  /-- Log2 of `u32` stack size (`M_32 = 19` for `1SP-M19-[7,4]`, `M_32 = 21` for `1SP-M21-[8,5]`). -/
  stackLog32  : Nat
  /-- Active occupied `u32` cells (`≤ l0WordsU64 * 2 * 2^(residualLog + l1Fold)`). -/
  activeU32   : Nat
  /-- Packed `u64` words per L0 leaf (`46` -> `368 B` = `92 u32` `3p`; `80` -> `640 B` = `160 u32` `5p`). -/
  l0WordsU64  : Nat
  /-- Level-0 fold exponent (`7` for `M_32 = 19`, `8` for `M_32 = 21`). -/
  l0Fold      : Nat
  /-- Level-1 fold exponent (`4` for `M_32 = 19`, `5` for `M_32 = 21`). -/
  l1Fold      : Nat
  /-- Final polynomial variable count after L1 (`8`, leaving `256 + l1Fold` coefficients). -/
  residualLog : Nat
  /-- Number of linear claims handed from Front to WHIR batching (`J₀`, e.g. `7`). -/
  stackedJ0   : Nat
  /-- Physical `shortFront` byte length. -/
  frontBytes  : Nat
  /-- Exact `32 B`-salted leaf payload & `L1Recover` profile. -/
  leafProfile : LeafWidthProfile
  /-- Ideal verifier front program returning `stackedJ0` linear claims `(weight, target)` on the L0 tuple. -/
  frontProg   : Digest → List UInt8 → VerifierProgram (List (WtE.Wt (0 + l0Fold) × E2))
  /-- Fast executable front verifier returning `(claimPoints, remainingBytes)`. -/
  frontFast   : Digest → ByteArray → Option (List (List (UInt64 × UInt64) × (UInt64 × UInt64)) × ByteArray)

namespace StackCommitIface

/-- Active L0 `u32` lanes (`2 * l0WordsU64`: `92` for `368 B`, `160` for `640 B`). -/
def activeL0Lanes (I : StackCommitIface) : Nat := 2 * I.l0WordsU64

/-- L0 polynomial log-degree `κ₀ = residualLog + l1Fold` (`12` for `M19`, `13` for `M21`). -/
def kappa0 (I : StackCommitIface) : Nat := I.residualLog + I.l1Fold

/-- Structural consistency check for a `StackCommitIface` (`residualLog ∈ {8, 9}`). -/
def validB (I : StackCommitIface) : Bool :=
  decide (I.stackLog32 = I.residualLog + I.l1Fold + I.l0Fold) &&
  decide (I.residualLog = 8 ∨ I.residualLog = 9) &&
  decide (I.l0WordsU64 * 8 = I.leafProfile.l0PayloadBytes) &&
  decide (I.activeL0Lanes ≤ 2 ^ I.l0Fold) &&
  decide (I.activeU32 ≤ I.activeL0Lanes * 2 ^ I.kappa0) &&
  decide (I.leafProfile.l1FullE2 = 2 ^ I.l1Fold) &&
  decide (I.leafProfile.l1PayloadBytes + I.leafProfile.l1OmitBytes = 16 * I.leafProfile.l1FullE2) &&
  decide (qTagLen I.leafProfile.l0QueryTag = 1) &&
  decide (qTagLen I.leafProfile.l1QueryTag = 1)

/-- Constant zero weight on `(κ₀, 0 + l0Fold)` used by the dummy test instances. -/
noncomputable def zeroClaim (κ₀ l0Fold : Nat) : WtE.Wt (0 + l0Fold) × E2 :=
  ((κ₀, fun _ => 0), 0)

/-- Dummy `StackCommitIface` for `1SP-M19-[7,4]` (`M_32 = 19`, `46 u64 = 368 B` `3p` L0 tag `373 B`,
`240 B` `15 E2` `L1Recover` L1 tag `245 B`, `J₀ = 7`, `activeU32 = 376,832 = 92 * 2^12`). -/
noncomputable def dummyM19 : StackCommitIface where
  stackLog32  := 19
  activeU32   := 376832
  l0WordsU64  := 46
  l0Fold      := 7
  l1Fold      := 4
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10637
  leafProfile := LeafWidthProfile.m19_368_240
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 12 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- Dummy `StackCommitIface` for `1SP-M20-[7,4]` `Mask92` (`residualLog = 9`, honest `frontBytes = 14,733 B`
including `516 E2 = 8,256 B` `final_poly`; dominated by `dummyM20_75_Mask92`). -/
noncomputable def dummyM20_Mask92 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 753664
  l0WordsU64  := 46
  l0Fold      := 7
  l1Fold      := 4
  residualLog := 9
  stackedJ0   := 7
  frontBytes  := 14733
  leafProfile := LeafWidthProfile.m19_368_240
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- Dummy `StackCommitIface` for `1SP-M20-[7,4]` `Mask126` (`residualLog = 9`, honest `frontBytes = 14,733 B`;
dominated by `dummyM20_75_Mask126`). -/
noncomputable def dummyM20_Mask126 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 1032192
  l0WordsU64  := 63
  l0Fold      := 7
  l1Fold      := 4
  residualLog := 9
  stackedJ0   := 7
  frontBytes  := 14733
  leafProfile := LeafWidthProfile.m20_504_240
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- **Pareto-dominant dummy `StackCommitIface` for `1SP-M20-[7,5]` `Mask92`** (`M_32 = 20`, `residualLog = 8`,
`46 u64 = 368 B` `3p` L0 tag `373 B` + `496 B` `31 E2` `L1Recover` L1 tag `501 B`, `frontBytes = 10,701 B`). -/
noncomputable def dummyM20_75_Mask92 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 753664
  l0WordsU64  := 46
  l0Fold      := 7
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10701
  leafProfile := LeafWidthProfile.m20_368_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- **Pareto-dominant dummy `StackCommitIface` for `1SP-M20-[7,5]` `Mask126`** (`M_32 = 20`, `residualLog = 8`,
`63 u64 = 504 B` `4p` L0 tag `509 B` + `496 B` `31 E2` `L1Recover` L1 tag `501 B`, `frontBytes = 10,701 B`). -/
noncomputable def dummyM20_75_Mask126 : StackCommitIface where
  stackLog32  := 20
  activeU32   := 1032192
  l0WordsU64  := 63
  l0Fold      := 7
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10701
  leafProfile := LeafWidthProfile.m20_504_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 7))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

/-- Dummy `StackCommitIface` for `1SP-M21-[8,5]` (`M_32 = 21`, `80 u64 = 640 B` `5p` `Mask160` L0 tag `645 B`,
`496 B` `31 E2` `4p` `L1Recover` L1 tag `501 B`, `J₀ = 7`, `activeU32 = 1,297,728 ≤ 160 * 2^13`). -/
noncomputable def dummyM21 : StackCommitIface where
  stackLog32  := 21
  activeU32   := 1297728
  l0WordsU64  := 80
  l0Fold      := 8
  l1Fold      := 5
  residualLog := 8
  stackedJ0   := 7
  frontBytes  := 10604
  leafProfile := LeafWidthProfile.m21_640_496
  frontProg   := fun _ _ => .ret (List.replicate 7 (zeroClaim 13 8))
  frontFast   := fun _ buf => some (List.replicate 7 ([], ⟨0, 0⟩), buf)

theorem dummyM19_valid : dummyM19.validB = true := by decide
theorem dummyM20_Mask92_valid : dummyM20_Mask92.validB = true := by decide
theorem dummyM20_Mask126_valid : dummyM20_Mask126.validB = true := by decide
theorem dummyM20_75_Mask92_valid : dummyM20_75_Mask92.validB = true := by decide
theorem dummyM20_75_Mask126_valid : dummyM20_75_Mask126.validB = true := by decide
theorem dummyM21_valid : dummyM21.validB = true := by decide

end StackCommitIface

end Lvm6.TwoLevel

end ScopeLvm6TwoLevelIface

section ScopeLvmWhirParamsJp



-- The packed certificate uses the affine combiner. Keep the original module dependencies.

end ScopeLvmWhirParamsJp
end BroadPackedBundle0178

section BroadLvm6WhirProg
-- New for lvm6 (WP W1). The deployed opening of FORMAT6 §6.6 as a ladder of the `Lvm6WhirLadder`
-- calculus: four levels with a next one (`midEOf`: `tailE2`, F1's group rule `chalE2`, the lanes
-- `valsE`/`wordE`, the glue `wGlueE`, the admitted weights `wokE`) and the final level (`finE2`, `fvE`,
-- the tail sumcheck `chkE`), with PARAM's numbers; its hypotheses `LadOK` are proved, so the opening
-- rejects from the descent invariant at level 0's start agreement (`whirSpecD`).
-- PORT17 W1: the ladder is generic over the shape (`midRow`, `finRow`, `ladAt`, `ladAt_ok`); the
-- deployed ladder is `ladAt P17` (`M = 24`), `P18`'s (`ladP18`, `ladP18_ok`) is a corollary (in `Lvm6P18Park` since INT11).





/-!
# The deployed opening (W1)

* `midEOf pl`, `finEOf pl`: a level's data at PARAM's list `pl`; `midOK_EOf`, `finOK_EOf`: its
  hypotheses from PARAM's numbers. `midE`, `finE`: at the deployed list (`Lvm6.Params17.levels`).
* **The rows from the shape**: `midRow sh pl i` (`midE`'s arguments: `ko + 1 = sh.nu (i + 1)`, folds,
  heights, `⌊128/ht⌋` positions a draw and `⌈t/per⌉` draws from `sh.lev`, the query grind, the next
  start agreement `Aend' − ℓ'`), `finRow sh i`; `MidRow.Ok`, `FinRow.Ok`, `RowsOK sh pl`: their side
  conditions and PARAM's numbers, decidable.
* **`ladAt sh pl hr`**: the five-level ladder of a shape; **`ladAt_ok`**: `LadOK chalE2 εI (ladAt …)
  (Aend₀ − ℓ₀)` for a checked PARAM list.
* `ladD = ladAt P17 Params17.levels`: levels `(κ, R, k) = (18,2,6), (14,5,4), (10,8,4), (6,11,4),
  (2,14,4)`, positions `2^20 … 2^16`, `t = 110, 45, 28, 21, 18` openings from `19, 8, 4, 3, 3` draws
  (`6, 6, 7, 7, 8` positions each), fold grinds `9, 10, 10, 10, 10`, OOD grinds `18, 18, 18, 18, 17`, query `19, 17, 18, 17, 18`, tail 2.
  **`ladD_ok`**: `LadOK chalE2 εI ladD (Aend₀ − 6)`; `midRow_P17`, `finRow_P17`: the rows, written out.
* `P18`: `ladP18`, `ladP18_ok`, `midRow_P18` (the rows of the pre-port `ladD`).
* `w₀ cl`: the batched claim's weight (lane bits first, as `Φ(y) = cl(y[6..] ++ y[..6])`);
  `whirP cl`; **`whirSpecD`**: from the descent invariant at `746,798`, rejection at `εI`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

/-- PARAM's per-group escape cap. -/
noncomputable abbrev εW : ℝ≥0∞ := 25 * (2 : ℝ≥0∞)⁻¹ ^ 133

/-! ## A deployed level and its hypotheses -/

/-- **A deployed level with a next one** (PARAM's list `pl`). -/
noncomputable def midEOf (pl : PLv) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLv E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  g := Lvm6.Params17.foldGrindAt i
  gO := Lvm6.Params17.midOodGrind i
  gQ := gQ
  ht := h'
  wd := 2 * 2 ^ ℓ'
  i := i
  t₀ := 1
  par := parOf pl i
  A' := A'
  vals := valsE z h ℓ (ko + 1) hh
  wGlue := wGlueE κ' ℓ' ko t h
  word := wordE z i (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- **The final level** (PARAM's list `pl`). -/
noncomputable def finEOf (pl : PLv) (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLv E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  g := 10
  gq := gq
  i := 4
  t₀ := 1
  par := parOf pl 4
  fv := fvE false h ℓ hh
  chk := chkE 2 κ
  word := wordE false 4 (0 + ℓ) h
  WOK := wokE κ ℓ

theorem εW_lt_one : εW < 1 := εI_lt_one

/-- **A deployed level's hypotheses** from PARAM's numbers. -/
theorem midOK_EOf {pl : PLv} (hpl : roundsCheckOf pl = true) (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ)
    (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hi5 : i < pl.length) (hgQ : gQ ≤ 64)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hadm : Lvm6.Params.admits ((jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')).choose 2 * (ko + 1)) (Lvm6.Params17.midOodGrind i) = true)
    (hq : 32 * ((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 +
      32 * (t + 1) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (2 ^ h) ^ t ≤ 25 * 2 ^ gQ * (2 ^ h) ^ t) :
    MidOK chalE2 εW (midEOf pl i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOf (F := E2) card_E2 hpl hi5
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOf pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heQ := eQry_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) gQ (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ'))
    (lvOf pl i).2.2.2.1 hq
  have heO := eOod_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) (Lvm6.Params17.midOodGrind i) (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hadm
  exact {
    hg := by change Lvm6.Params17.foldGrindAt i ≤ 64; unfold Lvm6.Params17.foldGrindAt; split <;> decide
    hgO := by change Lvm6.Params17.midOodGrind i ≤ 64; unfold Lvm6.Params17.midOodGrind; split <;> first | decide | split <;> decide
    hgQ := hgQ
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hstab := fun cs c hl ↦ wordE_append z i (0 + ℓ) h cs c hl
    hread := fun rs h₀ _ ps rows hans hi ↦ hread_valsE z i h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap := hgap
    heO := heO.trans_lt εW_lt_one
    heOT := heO
    heQ := by dsimp only [midEOf]; rw [hA]; exact heQ.trans_lt εW_lt_one
    heQT := by dsimp only [midEOf]; rw [hA]; exact heQ
    hi' := rfl
    hdom' := rfl
    hd' := rfl
    hWH := fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue := fun w hw rs o ↦ hglue_E hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

/-- **The final level's hypotheses** from PARAM's numbers. -/
theorem finOK_EOf {pl : PLv} (hpl : roundsCheckOf pl = true) (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (h4 : 4 < pl.length) (hgq : gq ≤ 64)
    (hN : roundN (lvOf pl 4).1 (lvOf pl 4).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 4).1 (lvOf pl 4).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl 4).2.2.1 = ℓ)
    (hq : 32 * ((lvOf pl 4).2.2.2.1 - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * 0 * (2 ^ h) ^ t ≤
      25 * 2 ^ gq * (2 ^ h) ^ t) :
    FinOK chalE2 εW (finEOf pl κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht) ((lvOf pl 4).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOf (F := E2) card_E2 hpl h4
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOf pl 4 s).A) ((lvOf pl 4).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl 4).2.2.2.1 := h6
  have heF := eFin_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) gq (lvOf pl 4).2.2.2.1 hq
  exact {
    hg := by show 10 ≤ 64; norm_num
    hgq := hgq
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE false 4 h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_E (le_of_lt hκ) (by norm_num) (eSum_le_εI.trans_lt εW_lt_one)
      eSum_le_εI w hw σ rs s
    heF := by dsimp only [finEOf]; rw [hA]; exact heF.trans_lt εW_lt_one
    heFT := by dsimp only [finEOf]; rw [hA]; exact heF }

/-- **A deployed level with a next one** at the deployed list (`Lvm6.Params17.levels`). -/
noncomputable abbrev midE (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLv E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' :=
  midEOf Lvm6.Params17.levels i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht

/-- **The final level** at the deployed list. -/
noncomputable abbrev finE (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLv E2 WtE (2 ^ h) ℓ :=
  finEOf Lvm6.Params17.levels κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht

/-! ## The rows, from the shape -/

/-- **A level with a next one, as a row** (`midEOf`'s numbers): commitment index `i`, message
variables `ko + 1`, folds `ℓ`, `2^h` positions; the next level's message variables `κ'`, folds `ℓ'`,
`2^h'` positions; `kq + 1` position draws of `c` positions each, `t` openings, the query grind `gQ`,
the next level's start agreement `A'`. -/
structure MidRow where
  i : ℕ
  ko : ℕ
  ℓ : ℕ
  h : ℕ
  κ' : ℕ
  ℓ' : ℕ
  h' : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ
  gQ : ℕ
  A' : ℕ
deriving DecidableEq, Repr

/-- **The final level, as a row** (`finEOf`'s numbers). -/
structure FinRow where
  κ : ℕ
  ℓ : ℕ
  h : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ
  gq : ℕ
deriving DecidableEq, Repr

/-- The message variables of level `i`, less one: `sh.nu (i + 1) − 1` (level `i`'s variables after
its folds). -/
def koOf (sh : Shape) (i : ℕ) : ℕ := sh.nu (i + 1) - 1

/-- **Level `i`'s row**, read from the shape (`sh.lvl`, `sh.lev`'s `per`/`draws`, `sh.nu`) and the next
level's final agreement in PARAM's list `pl`. -/
def midRow (sh : Shape) (pl : PLv) (i : ℕ) : MidRow where
  i := i
  ko := koOf sh i
  ℓ := (sh.lvl i).fold
  h := (sh.lvl i).ht
  -- `= sh.nu (i + 2)` (`hκ` checks it is positive); written as the next row's `ko + 1`, so that
  -- `ladAt`'s next degree matches by definition.
  κ' := koOf sh (i + 1) + 1
  ℓ' := (sh.lvl (i + 1)).fold
  h' := (sh.lvl (i + 1)).ht
  kq := (sh.lev i).draws - 1
  t := (sh.lvl i).nOpen
  c := (sh.lev i).per
  gQ := (sh.lvl i).gQuery
  A' := (lvOf pl (i + 1)).2.2.2.1 - (sh.lvl (i + 1)).fold

/-- **The final level `i`'s row**, read from the shape. -/
def finRow (sh : Shape) (i : ℕ) : FinRow where
  κ := koOf sh i + 1
  ℓ := (sh.lvl i).fold
  h := (sh.lvl i).ht
  kq := (sh.lev i).draws - 1
  t := (sh.lvl i).nOpen
  c := (sh.lev i).per
  gq := (sh.lvl i).gQuery

/-- **A row's conditions**: `midEOf`'s side conditions and `midOK_EOf`'s numbers at PARAM's list. -/
structure MidRow.Ok (pl : PLv) (r : MidRow) : Prop where
  hκ : 0 + r.ℓ' + r.κ' = r.ko + 1
  hko : r.ko + 1 < 64
  hℓ : 1 ≤ r.ℓ
  hℓ' : r.ℓ ≤ 64
  hh : r.h ≤ 64
  hh' : r.h' ≤ 64
  hc : 0 < r.c
  hch : r.c * r.h ≤ 128
  ht : r.t ≤ (r.kq + 1) * r.c
  hi : r.i < pl.length
  hgQ : r.gQ ≤ 64
  hN : roundN (lvOf pl r.i).1 (lvOf pl r.i).2.1 = 2 ^ r.h
  hD : roundD (lvOf pl r.i).1 (lvOf pl r.i).2.2.1 = 2 ^ (r.ko + 1) - 1 + r.ℓ
  hk : (lvOf pl r.i).2.2.1 = r.ℓ
  hgap : 2 ^ r.h' * (2 ^ r.κ' - 1 + r.ℓ') < r.A' * r.A'
  hadm : Lvm6.Params.admits ((jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ')).choose 2 * (r.ko + 1)) (Lvm6.Params17.midOodGrind r.i) = true
  hq : 32 * ((lvOf pl r.i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 +
    32 * (r.t + 1) * jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ') * (2 ^ r.h) ^ r.t ≤
      25 * 2 ^ r.gQ * (2 ^ r.h) ^ r.t

instance (pl : PLv) (r : MidRow) : Decidable (r.Ok pl) :=
  decidable_of_iff (0 + r.ℓ' + r.κ' = r.ko + 1 ∧ r.ko + 1 < 64 ∧ 1 ≤ r.ℓ ∧ r.ℓ ≤ 64 ∧ r.h ≤ 64 ∧
      r.h' ≤ 64 ∧ 0 < r.c ∧ r.c * r.h ≤ 128 ∧ r.t ≤ (r.kq + 1) * r.c ∧ r.i < pl.length ∧ r.gQ ≤ 64 ∧
      roundN (lvOf pl r.i).1 (lvOf pl r.i).2.1 = 2 ^ r.h ∧
      roundD (lvOf pl r.i).1 (lvOf pl r.i).2.2.1 = 2 ^ (r.ko + 1) - 1 + r.ℓ ∧
      (lvOf pl r.i).2.2.1 = r.ℓ ∧ 2 ^ r.h' * (2 ^ r.κ' - 1 + r.ℓ') < r.A' * r.A' ∧
      Lvm6.Params.admits ((jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ')).choose 2 * (r.ko + 1)) (Lvm6.Params17.midOodGrind r.i) = true ∧
      32 * ((lvOf pl r.i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 +
        32 * (r.t + 1) * jl (2 ^ r.h') r.A' (2 ^ r.κ' - 1 + r.ℓ') * (2 ^ r.h) ^ r.t ≤
          25 * 2 ^ r.gQ * (2 ^ r.h) ^ r.t)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩⟩

/-- **The final row's conditions** (level `4` of PARAM's list). -/
structure FinRow.Ok (pl : PLv) (r : FinRow) : Prop where
  hκ : r.κ < 64
  hℓ : 1 ≤ r.ℓ
  hℓ' : r.ℓ ≤ 64
  hh : r.h ≤ 64
  hc : 0 < r.c
  hch : r.c * r.h ≤ 128
  ht : r.t ≤ (r.kq + 1) * r.c
  h4 : 4 < pl.length
  hgq : r.gq ≤ 64
  hN : roundN (lvOf pl 4).1 (lvOf pl 4).2.1 = 2 ^ r.h
  hD : roundD (lvOf pl 4).1 (lvOf pl 4).2.2.1 = 2 ^ r.κ - 1 + r.ℓ
  hk : (lvOf pl 4).2.2.1 = r.ℓ
  hq : 32 * ((lvOf pl 4).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 32 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
    25 * 2 ^ r.gq * (2 ^ r.h) ^ r.t

instance (pl : PLv) (r : FinRow) : Decidable (r.Ok pl) :=
  decidable_of_iff (r.κ < 64 ∧ 1 ≤ r.ℓ ∧ r.ℓ ≤ 64 ∧ r.h ≤ 64 ∧ 0 < r.c ∧ r.c * r.h ≤ 128 ∧
      r.t ≤ (r.kq + 1) * r.c ∧ 4 < pl.length ∧ r.gq ≤ 64 ∧
      roundN (lvOf pl 4).1 (lvOf pl 4).2.1 = 2 ^ r.h ∧
      roundD (lvOf pl 4).1 (lvOf pl 4).2.2.1 = 2 ^ r.κ - 1 + r.ℓ ∧ (lvOf pl 4).2.2.1 = r.ℓ ∧
      32 * ((lvOf pl 4).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 32 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
        25 * 2 ^ r.gq * (2 ^ r.h) ^ r.t)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩⟩

/-- **A five-level shape's rows hold** at PARAM's list: the shape has five levels, their fold and OOD
grinds match the P17 schedule, and the five rows pass. -/
structure RowsOK (sh : Shape) (pl : PLv) : Prop where
  hlen : sh.levels.length = 5
  hgr : sh.levels.map (·.gFold) = Lvm6.Params17.foldGrind ∧
    sh.levels.map (·.gOod) = Lvm6.Params17.oodGrind
  h0 : (midRow sh pl 0).Ok pl
  h1 : (midRow sh pl 1).Ok pl
  h2 : (midRow sh pl 2).Ok pl
  h3 : (midRow sh pl 3).Ok pl
  hf : (finRow sh 4).Ok pl

/-! ## The ladder of a shape -/

/-- **Level `i` of a shape** (`midEOf` at its row; lane values at level 0). -/
noncomputable def midAt (sh : Shape) (pl : PLv) (i : ℕ) (hr : (midRow sh pl i).Ok pl) :
    MidLv E2 WtE (2 ^ (midRow sh pl i).h) (midRow sh pl i).ℓ (2 ^ (midRow sh pl i).h')
      (midRow sh pl i).ℓ' :=
  midEOf pl (midRow sh pl i).i (midRow sh pl i).ko (midRow sh pl i).ℓ (midRow sh pl i).h
    (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h' (midRow sh pl i).kq (midRow sh pl i).t
    (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A' (i == 0) hr.hκ hr.hko hr.hℓ hr.hℓ'
    hr.hh hr.hh' hr.hc hr.hch hr.ht

/-- **The final level of a shape** (level `4`). -/
noncomputable def finAt (sh : Shape) (pl : PLv) (hr : (finRow sh 4).Ok pl) :
    FinLv E2 WtE (2 ^ (finRow sh 4).h) (finRow sh 4).ℓ :=
  finEOf pl (finRow sh 4).κ (finRow sh 4).ℓ (finRow sh 4).h (finRow sh 4).kq (finRow sh 4).t
    (finRow sh 4).c (finRow sh 4).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht

/-- **The ladder of a five-level shape.** -/
noncomputable def ladAt (sh : Shape) (pl : PLv) (hr : RowsOK sh pl) :
    Lad E2 WtE (2 ^ (sh.lvl 0).ht) (sh.lvl 0).fold :=
  .mid (midAt sh pl 0 hr.h0) (.mid (midAt sh pl 1 hr.h1) (.mid (midAt sh pl 2 hr.h2)
    (.mid (midAt sh pl 3 hr.h3) (.fin (finAt sh pl hr.hf)))))

theorem midOK_At {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (i : ℕ)
    (hr : (midRow sh pl i).Ok pl) :
    MidOK chalE2 εW (midAt sh pl i hr) ((lvOf pl i).2.2.2.1 - (midRow sh pl i).ℓ) (i + 1)
      (domE (midRow sh pl i).h' hr.hh') (2 ^ (midRow sh pl i).κ' - 1 + (midRow sh pl i).ℓ')
      (wokE (midRow sh pl i).κ' (midRow sh pl i).ℓ') :=
  midOK_EOf hpl (midRow sh pl i).i (midRow sh pl i).ko (midRow sh pl i).ℓ (midRow sh pl i).h
    (midRow sh pl i).κ' (midRow sh pl i).ℓ' (midRow sh pl i).h' (midRow sh pl i).kq (midRow sh pl i).t
    (midRow sh pl i).c (midRow sh pl i).gQ (midRow sh pl i).A' (i == 0) hr.hκ hr.hko hr.hℓ hr.hℓ'
    hr.hh hr.hh' hr.hc hr.hch hr.ht hr.hi hr.hgQ hr.hN hr.hD hr.hk hr.hgap hr.hadm hr.hq

theorem finOK_At {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : (finRow sh 4).Ok pl) :
    FinOK chalE2 εW (finAt sh pl hr) ((lvOf pl 4).2.2.2.1 - (finRow sh 4).ℓ) :=
  finOK_EOf hpl (finRow sh 4).κ (finRow sh 4).ℓ (finRow sh 4).h (finRow sh 4).kq (finRow sh 4).t
    (finRow sh 4).c (finRow sh 4).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht hr.h4 hr.hgq hr.hN hr.hD
    hr.hk hr.hq

/-- **The ladder's hypotheses hold for a five-level shape** whose rows hold at a checked PARAM list,
from level 0's start agreement `Aend₀ − ℓ₀`. -/
theorem ladAt_ok {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : RowsOK sh pl) :
    LadOK chalE2 εW (ladAt sh pl hr) ((lvOf pl 0).2.2.2.1 - (sh.lvl 0).fold) :=
  ⟨midOK_At hpl 0 hr.h0, midOK_At hpl 1 hr.h1, midOK_At hpl 2 hr.h2, midOK_At hpl 3 hr.h3,
    finOK_At hpl hr.hf⟩

/-- **The final level at commitment index `i`** (PARAM's list `pl`): `finEOf` with its index `4` a parameter. -/
noncomputable def finEOfI (pl : PLv) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLv E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  g := Lvm6.Params17.foldGrindAt i
  gq := gq
  i := i
  t₀ := 1
  par := parOf pl i
  fv := fvE false h ℓ hh
  chk := chkE 2 κ
  word := wordE false i (0 + ℓ) h
  WOK := wokE κ ℓ

/-- `finEOf` is the final level at index `4`. -/
theorem finEOf_eq (pl : PLv) (κ ℓ h kq t c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    finEOf pl κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht = finEOfI pl 4 κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht := rfl

/-- **The final level's hypotheses at index `i`** from PARAM's numbers (`finOK_EOf` with `4 ↦ i`). -/
theorem finOK_EOfI {pl : PLv} (hpl : roundsCheckOf pl = true) (i κ ℓ h kq t c gq : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hi : i < pl.length) (hgq : gq ≤ 64)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 32 * ((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128 + 32 * (t + 1) * 0 * (2 ^ h) ^ t ≤
      25 * 2 ^ gq * (2 ^ h) ^ t) :
    FinOK chalE2 εW (finEOfI pl i κ ℓ h kq t c gq hκ hℓ hℓ' hh hc hch ht) ((lvOf pl i).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOf (F := E2) card_E2 hpl hi
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOf pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heF := eFin_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) gq (lvOf pl i).2.2.2.1 hq
  exact {
    hg := by simp only [finEOfI, Lvm6.Params17.foldGrindAt]; split <;> decide
    hgq := hgq
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE false i h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_E (le_of_lt hκ) (by norm_num) (eSum_le_εI.trans_lt εW_lt_one)
      eSum_le_εI w hw σ rs s
    heF := by dsimp only [finEOfI]; rw [hA]; exact heF.trans_lt εW_lt_one
    heFT := by dsimp only [finEOfI]; rw [hA]; exact heF }

/-- **The final row's conditions at level `i`** of PARAM's list (`FinRow.Ok` with `4 ↦ i`). -/
structure FinRowI.Ok (pl : PLv) (i : ℕ) (r : FinRow) : Prop where
  hκ : r.κ < 64
  hℓ : 1 ≤ r.ℓ
  hℓ' : r.ℓ ≤ 64
  hh : r.h ≤ 64
  hc : 0 < r.c
  hch : r.c * r.h ≤ 128
  ht : r.t ≤ (r.kq + 1) * r.c
  hi : i < pl.length
  hgq : r.gq ≤ 64
  hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ r.h
  hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ r.κ - 1 + r.ℓ
  hk : (lvOf pl i).2.2.1 = r.ℓ
  hq : 32 * ((lvOf pl i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 32 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
    25 * 2 ^ r.gq * (2 ^ r.h) ^ r.t

instance (pl : PLv) (i : ℕ) (r : FinRow) : Decidable (FinRowI.Ok pl i r) :=
  decidable_of_iff (r.κ < 64 ∧ 1 ≤ r.ℓ ∧ r.ℓ ≤ 64 ∧ r.h ≤ 64 ∧ 0 < r.c ∧ r.c * r.h ≤ 128 ∧
      r.t ≤ (r.kq + 1) * r.c ∧ i < pl.length ∧ r.gq ≤ 64 ∧
      roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ r.h ∧
      roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ r.κ - 1 + r.ℓ ∧ (lvOf pl i).2.2.1 = r.ℓ ∧
      32 * ((lvOf pl i).2.2.2.1 - 1) ^ r.t * 2 ^ 128 + 32 * (r.t + 1) * 0 * (2 ^ r.h) ^ r.t ≤
        25 * 2 ^ r.gq * (2 ^ r.h) ^ r.t)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ ↦ ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩⟩

/-- **A four-level shape's rows hold** at PARAM's list: four levels, fold grind 10 and OOD grind 18, rows 0–2 with
a next level, row 3 final at index 3. -/
structure RowsOK4 (sh : Shape) (pl : PLv) : Prop where
  hlen : sh.levels.length = 4
  hgr : sh.levels.map (·.gFold) = Lvm6.Params17.foldGrind.take 4 ∧
    sh.levels.map (·.gOod) = Lvm6.Params17.oodGrind.take 4
  h0 : (midRow sh pl 0).Ok pl
  h1 : (midRow sh pl 1).Ok pl
  h2 : (midRow sh pl 2).Ok pl
  hf : FinRowI.Ok pl 3 (finRow sh 3)

/-- **The final level of a four-level shape** (level `3`). -/
noncomputable def finAt4 (sh : Shape) (pl : PLv) (hr : FinRowI.Ok pl 3 (finRow sh 3)) :
    FinLv E2 WtE (2 ^ (finRow sh 3).h) (finRow sh 3).ℓ :=
  finEOfI pl 3 (finRow sh 3).κ (finRow sh 3).ℓ (finRow sh 3).h (finRow sh 3).kq (finRow sh 3).t
    (finRow sh 3).c (finRow sh 3).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht

/-- **The ladder of a four-level shape.** -/
noncomputable def ladAt4 (sh : Shape) (pl : PLv) (hr : RowsOK4 sh pl) :
    Lad E2 WtE (2 ^ (sh.lvl 0).ht) (sh.lvl 0).fold :=
  .mid (midAt sh pl 0 hr.h0) (.mid (midAt sh pl 1 hr.h1) (.mid (midAt sh pl 2 hr.h2)
    (.fin (finAt4 sh pl hr.hf))))

theorem finOK_At4 {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : FinRowI.Ok pl 3 (finRow sh 3)) :
    FinOK chalE2 εW (finAt4 sh pl hr) ((lvOf pl 3).2.2.2.1 - (finRow sh 3).ℓ) :=
  finOK_EOfI hpl 3 (finRow sh 3).κ (finRow sh 3).ℓ (finRow sh 3).h (finRow sh 3).kq (finRow sh 3).t
    (finRow sh 3).c (finRow sh 3).gq hr.hκ hr.hℓ hr.hℓ' hr.hh hr.hc hr.hch hr.ht hr.hi hr.hgq hr.hN hr.hD
    hr.hk hr.hq

/-- **The ladder's hypotheses hold for a four-level shape** whose rows hold at a checked PARAM list, from level
0's start agreement `Aend₀ − ℓ₀`. -/
theorem ladAt4_ok {sh : Shape} {pl : PLv} (hpl : roundsCheckOf pl = true) (hr : RowsOK4 sh pl) :
    LadOK chalE2 εW (ladAt4 sh pl hr) ((lvOf pl 0).2.2.2.1 - (sh.lvl 0).fold) :=
  ⟨midOK_At hpl 0 hr.h0, midOK_At hpl 1 hr.h1, midOK_At hpl 2 hr.h2, finOK_At4 hpl hr.hf⟩

/-! ## The deployed three-level ladder -/

theorem midRow_P17 : (List.range 2).map (midRow P17 Lvm6.Params17.levels) =
    [⟨0, 16, 5, 21, 13, 4, 19, 9, 56, 6, 18, 68539 - 4⟩,
     ⟨1, 12, 4, 19, 8, 5, 17, 6, 38, 6, 17, 6584 - 5⟩] := by decide +kernel

theorem finRow_P17 : finRow P17 2 = ⟨8, 5, 17, 3, 26, 7, 17⟩ := by decide +kernel

private theorem mid0_valid : (midRow P17 Lvm6.Params17.levels 0).Ok Lvm6.Params17.levels := by decide +kernel
private theorem mid1_valid : (midRow P17 Lvm6.Params17.levels 1).Ok Lvm6.Params17.levels := by decide +kernel
private theorem fin_valid : FinRowI.Ok Lvm6.Params17.levels 2 (finRow P17 2) := by decide +kernel

noncomputable def finD : FinLv E2 WtE (2 ^ 17) 5 :=
  finEOfI Lvm6.Params17.levels 2 8 5 17 3 26 7 17
    fin_valid.hκ fin_valid.hℓ fin_valid.hℓ' fin_valid.hh fin_valid.hc fin_valid.hch fin_valid.ht

noncomputable def mid1 : MidLv E2 WtE (2 ^ 19) 4 (2 ^ 17) 5 :=
  midAt P17 Lvm6.Params17.levels 1 mid1_valid

noncomputable def mid0 : MidLv E2 WtE (2 ^ 21) 5 (2 ^ 19) 4 :=
  midAt P17 Lvm6.Params17.levels 0 mid0_valid

noncomputable def ladD : Lad E2 WtE (2 ^ 21) 5 :=
  .mid mid0 (.mid mid1 (.fin finD))

theorem ladD_ok : LadOK chalE2 εW ladD (532601 - 5) := by
  have h : roundsCheckOf Lvm6.Params17.levels = true := by decide +kernel
  exact ⟨midOK_At h 0 mid0_valid, midOK_At h 1 mid1_valid,
    finOK_EOfI h 2 8 5 17 3 26 7 17 fin_valid.hκ fin_valid.hℓ fin_valid.hℓ' fin_valid.hh
      fin_valid.hc fin_valid.hch fin_valid.ht fin_valid.hi fin_valid.hgq fin_valid.hN
      fin_valid.hD fin_valid.hk fin_valid.hq⟩

/-! ### The deployed ladder's level 0, as consumers read it -/

theorem ladD_i : ladD.i = 0 := rfl

theorem ladD_dom : ladD.dom = domE 21 (by norm_num) := rfl

theorem ladD_d : ladD.d = 2 ^ 17 - 1 + 5 := rfl

theorem ladD_word : ladD.word = wordE true 0 (0 + 5) 21 := rfl

/-- The deployed levels as literal `midE`/`finE` applications (the rows of `midRow_P17`, `finRow_P17`). -/
theorem mid0_eq : mid0 = midE 0 16 5 21 13 4 19 9 56 6 18 (68539 - 4) true (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

theorem mid1_eq : mid1 = midE 1 12 4 19 8 5 17 6 38 6 17 (6584 - 5) false (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

theorem finD_eq : finD = finEOfI Lvm6.Params17.levels 2 8 5 17 3 26 7 17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) := rfl

/-! ## `P18` (before the port): a corollary of the same theorem -/

/-! ## The opening -/

/-- The first 22 entries of a list, padded with zeros (`M = 22`). -/
def padD (y : List E2) : List E2 := List.ofFn fun i : Fin 22 ↦ y.getD i 0

/-- **The batched claim's weight** at level 0: `Φ(y) = cl(y[5..22) ++ y[..5))` (the lane bits are the
stack index's top five bits, FORMAT6 §6.5 placement), read on the first 22 entries. -/
noncomputable def w₀ (cl : (List E2 → E2) × E2) : WtE.Wt (0 + 5) :=
  (17, fun y ↦ cl.1 ((padD y).drop 5 ++ (padD y).take 5))

/-- **The deployed opening program** of a batched claim (FORMAT6 §6.6 at `P17`). -/
noncomputable def whirP (cl : (List E2 → E2) × E2) : VerifierProgram Bool :=
  ladP chalE2 ladD (w₀ cl) cl.2

/-- **The deployed opening rejects from the descent invariant** at level 0's start agreement, for a
claim whose weight is affine in each of its 22 variables (in the rotated order of `w₀`). -/
noncomputable def whirSpecD (cl : (List E2 → E2) × E2)
    (hma : MA 22 (w₀ cl).2) :
    Spec (whirP cl) (fun h ↦ (commits h).length = 1 ∧
      TViol (domE 21 (by norm_num)) (wordE true 0 (0 + 5) 21 (commits h)) (WtE.den (w₀ cl)) cl.2
        (532601 - 5) (2 ^ 17 - 1 + 5) (fun _ ↦ True)) (fun b _ ↦ b = false) εW 0 0 :=
  ladSpec ladD (532601 - 5) ladD_ok (w₀ cl) cl.2 ⟨rfl, hma⟩

end Lvm6.Whir
end BroadLvm6WhirProg
