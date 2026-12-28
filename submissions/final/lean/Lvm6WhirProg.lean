import PackedBundle0176
import PackedBundle0116Part1
import PackedBundle0043
import PackedBundle0171Part1
import PackedBundle0145
import BipartiteMerkle
import PackedBundle0037
import PackedBundle0172Part1
import LvmWhirPathR

section BroadPackedBundle0178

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

/-! ## The fold rounds at a budget and a threshold (B_FOLDG, B_FRAC) -/

/-- **PARAM's round `s` of level `i` at fold budget `b`**: `parOf` with numerator `b·2^128`. -/
def parOfB (b : ℕ) (pl : PLv) (i s : ℕ) : RoundPar :=
  ⟨roundA (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 s, (wOf pl i s).1, (wOf pl i s).2.1, (wOf pl i s).2.2,
    b * 2 ^ 128⟩

/-- **A round's escape at threshold `T`**: `T/2^64 · N/|F|²`. -/
noncomputable def eRoundT (F : Type) [Fintype F] (T : ℕ) (p : RoundPar) : ℝ≥0∞ :=
  thrP T * (p.N : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 2

/-- **Level `i` passes at fold budget `b`**: `1 ≤ k ≤ Aend`, and every round's witness passes `foldRoundOK` at
budget `b` (`roundsCheckOf`'s level clause with `b` for `foldBudget 10`). -/
def levelCheckB (pl : PLv) (i b : ℕ) : Bool :=
  decide (1 ≤ (lvOf pl i).2.2.1) && decide ((lvOf pl i).2.2.1 ≤ (lvOf pl i).2.2.2.1) &&
    (List.range (lvOf pl i).2.2.1).all fun j ↦
      Lvm6.Params.foldRoundOK (lvOf pl i).1 (lvOf pl i).2.1 (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 (j + 1)
        (wOf pl i (j + 1)).1 (wOf pl i (j + 1)).2.1 (wOf pl i (j + 1)).2.2 b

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

end Tail

/-! ## The deployed code (`tailE2`, `finE2` at `|E2| = 2^128`) -/

/-- **The final position group's escape at threshold `T`**: `T/2^64 · ((A − 1)/n)^t`. -/
noncomputable def eFinT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (Fv : FinIface F n)
    (T A : ℕ) : ℝ≥0∞ :=
  thrP T * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t

/-- **MCHG-Merkle `open-before-lam` position escape** at effective agreement `Aeff = A + ΔA`:
`T/2^64 · ((Aeff − 1)/n)^t`. -/
noncomputable def ePosT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (T Aeff : ℕ) : ℝ≥0∞ :=
  thrP T * (((Aeff - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t

/-- **Post-opening `λ` batching escape** (`open-before-lam`): `T/2^64 · ((t + 2)·L'/|F|)`. -/
noncomputable def eLamT {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ}
    (L : TailIface F n n' m') (T Lst : ℕ) : ℝ≥0∞ :=
  thrP T * ((((L.t + 2) * Lst : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))

section Deployed

open Params17BS

end Deployed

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

end LogCapProfile

namespace LeafWidthProfile

end LeafWidthProfile

namespace StackCommitIface

end StackCommitIface

end Lvm6.TwoLevel

end ScopeLvm6TwoLevelIface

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

end Lvm6.Whir
end BroadLvm6WhirProg
