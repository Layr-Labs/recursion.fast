-- New for L13 (the slack package on shape B, `fs6::params::B_SLACK`): the numeric bridges from the slack
-- ledger (`Lvm6Params17BS`) to the escapes of the WHIR groups it admits, at a PoW threshold `T` (B_FRAC) in place of
-- a grind `g`. The analogue of `Lvm6WhirNum`/`Lvm6WhirNum2` for the slack ladder: the fold rounds at budget `b`
-- (B_FOLDG), the pair OOD group (B_OOD2, composed with `card_ood2BadG_le`), the query message after two OOD claims
-- (composed with `card_qryBad2_le`), the final level's positions; and the deployed instances at the slack ladder,
-- where the OOD row's `μ = κ + k` is the code's `δ = ko + 1` (`tailE2`).
import Lvm6WhirNum2
import Lvm6WhirOod2
import Lvm6Params17BS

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
