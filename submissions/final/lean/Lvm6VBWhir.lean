-- Shape B (3-level rate-jump WHIR): the per-level fold grind check (`levelCheckG`, `roundsCheckOfG`) and the base
-- ledger's controls. The deployed ladder at `P17B` is the slack ladder (`Lvm6VBWhirS`).
import Lvm6WhirProgH
import Lvm6WhirGW
import Lvm6FormatP17B

/-!
# The per-level fold grind check of shape B

* `Whir.parOfG`, `Whir.levelCheckG`, `Whir.roundsCheckOfG`: `parOf`, `roundsCheckOf` at a per-level fold grind `g ≥ 3`
  (budget `7·2^(g−3)`); the grind-10 instances are the old ones (`parOfG_ten`, `roundsCheckOf_eq_G`).
* At the base ledger `Params17B`: `roundsCheckG_P17B`; controls `roundsCheck_P17B_ten_fails`, `fold2_no_witness_10`,
  `levelCheckG_ctl`, `levelCheckG_guard_ctl`. The deployed ladder is `Lvm6VBWhirS`'s, at `Params17BS`.
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal

/-! ## A per-level fold grind (`parOf`, `roundsCheckOf` at grind `g`) -/

/-- **PARAM's round `s` of level `i` at fold grind `g`**: `parOf` with numerator `foldBudget g · 2^128`
(`parOfG_ten`: `parOf` is the grind-10 instance). -/
def parOfG (g : ℕ) (pl : PLv) (i s : ℕ) : RoundPar :=
  ⟨roundA (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 s, (wOf pl i s).1, (wOf pl i s).2.1, (wOf pl i s).2.2,
    Lvm6.Params.foldBudget g * 2 ^ 128⟩

theorem parOfG_ten (pl : PLv) (i s : ℕ) : parOfG 10 pl i s = parOf pl i s := rfl

/-- **Level `i` passes PARAM's check at fold grind `g`**: `3 ≤ g` (so the budget is `7·2^(g−3)` exactly),
`1 ≤ k ≤ Aend`, and every round's witness passes `foldRoundOK` at `foldBudget g`. -/
def levelCheckG (pl : PLv) (i g : ℕ) : Bool :=
  decide (3 ≤ g) && decide (1 ≤ (lvOf pl i).2.2.1) && decide ((lvOf pl i).2.2.1 ≤ (lvOf pl i).2.2.2.1) &&
    (List.range (lvOf pl i).2.2.1).all fun j ↦
      Lvm6.Params.foldRoundOK (lvOf pl i).1 (lvOf pl i).2.1 (lvOf pl i).2.2.1 (lvOf pl i).2.2.2.1 (j + 1)
        (wOf pl i (j + 1)).1 (wOf pl i (j + 1)).2.1 (wOf pl i (j + 1)).2.2 (Lvm6.Params.foldBudget g)

/-- **Every level `i` of PARAM's list passes at its own fold grind `gs[i]`.** -/
def roundsCheckOfG (pl : PLv) (gs : List ℕ) : Bool :=
  (List.range pl.length).all fun i ↦ levelCheckG pl i (gs.getD i 0)

/-- `roundsCheckOf` is `roundsCheckOfG` with fold grind 10 at every level. -/
theorem roundsCheckOf_eq_G (pl : PLv) : roundsCheckOf pl = roundsCheckOfG pl (List.replicate pl.length 10) := by
  unfold roundsCheckOf roundsCheckOfG levelCheckG
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  simp [List.getD_eq_getElem?_getD, hi]

end Lvm6.Whir

namespace Lvm6

/-- **The WHIR rounds check at `P17B`**, each level at its own fold grind `[10, 10, 12]`. -/
theorem roundsCheckG_P17B : Whir.roundsCheckOfG Params17B.levels Params17B.foldGrind = true := by decide +kernel

/-- Control: at fold grind 10 at every level (the check before L9) `P17B`'s rounds fail (level 2's witnesses need
grind 11 or more). -/
theorem roundsCheck_P17B_ten_fails : Whir.roundsCheckOf Params17B.levels = false := by decide +kernel

/-- What `foldRoundOK` needs of `B`: `B < A`, `n·(d + 1) < B²`, and `jl n B (d + 1) + 2·jl n (A − 1) d ≤ budget`. -/
theorem foldRoundOK_needs {κ R k Aend j m D B budget : ℕ}
    (h : Params.foldRoundOK κ R k Aend j m D B budget = true) :
    B < Params.roundA k Aend j ∧ Params.roundN κ R * (Params.roundD κ k + 1) < B * B ∧
      Params.jl (Params.roundN κ R) B (Params.roundD κ k + 1) +
        2 * Params.jl (Params.roundN κ R) (Params.roundA k Aend j - 1) (Params.roundD κ k) ≤ budget := by
  simp only [Params.foldRoundOK, Params.admissibleFast, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.2⟩

/-- **No witness at all** passes round `j` at `budget` when every `B ∈ [lo, A)` with `n·(d + 1) < B²` already
overshoots it through the list terms, and no `B < lo` clears `n·(d + 1) < B²`. -/
theorem foldRoundOK_none {κ R k Aend j budget lo : ℕ}
    (hlo : lo * lo ≤ Params.roundN κ R * (Params.roundD κ k + 1))
    (hall : (List.range' lo (Params.roundA k Aend j - lo)).all (fun B ↦
      decide (Params.roundN κ R * (Params.roundD κ k + 1) < B * B → budget <
        Params.jl (Params.roundN κ R) B (Params.roundD κ k + 1) +
          2 * Params.jl (Params.roundN κ R) (Params.roundA k Aend j - 1) (Params.roundD κ k))) = true)
    (m D B : ℕ) : Params.foldRoundOK κ R k Aend j m D B budget = false := by
  refine Bool.eq_false_iff.mpr fun hne ↦ ?_
  obtain ⟨hB, hsq, hjl⟩ := foldRoundOK_needs hne
  have hl : lo ≤ B := (Nat.mul_self_lt_mul_self_iff.mp (hlo.trans_lt hsq)).le
  have h := List.all_eq_true.mp hall B (List.mem_range'_1.mpr ⟨hl, by omega⟩)
  exact (of_decide_eq_true h hsq).not_ge hjl

/-- Control: **level 2 of `P17B` has no fold witness at grind 10**: whatever its witness list, round 1
(`A = 38,641`, `n = 2^22`, `d = 260`) fails `foldRoundOK` at `foldBudget 10 = 896`, so the level fails the check
(every `B` with `n·261 < B² `, `B < A` has `jl n B 261 + 2·jl n 38640 260 ≥ 404 + 798 > 896`). -/
theorem fold2_no_witness_10 (pl : Whir.PLv) (ws : List (ℕ × ℕ × ℕ))
    (h2 : Whir.lvOf pl 2 = (8, 13, 5, 25457, ws)) : Whir.levelCheckG pl 2 10 = false := by
  have h1 : ∀ m D B, Params.foldRoundOK 8 13 5 25457 1 m D B (Params.foldBudget 10) = false :=
    foldRoundOK_none (lo := 23395) (by decide +kernel) (by decide +kernel)
  refine Bool.eq_false_iff.mpr fun hc ↦ ?_
  simp only [Whir.levelCheckG, h2, Bool.and_eq_true] at hc
  have h0 := List.all_eq_true.mp hc.2 0 (by simp)
  rw [h1] at h0
  exact Bool.false_ne_true h0

/-- Controls of `levelCheckG` and `roundsCheckOfG` at `P17B`: level 2 passes at its grind 11 and fails at 10; level 0
fails at grind 2 (budget `foldBudget 2 = 7`, which its rounds miss as well, so this is not the guard's control: that is
`levelCheckG_guard_ctl`); the list fails at fold grinds `[10, 10, 10]`. -/
theorem levelCheckG_ctl :
    Whir.levelCheckG Params17B.levels 2 11 = true ∧ Whir.levelCheckG Params17B.levels 2 10 = false ∧
      Whir.levelCheckG Params17B.levels 0 2 = false ∧
      Whir.roundsCheckOfG Params17B.levels [10, 10, 10] = false := by
  decide +kernel

/-- A level fails `levelCheckG` at any fold grind below 3, whatever its rounds (the `3 ≤ g` guard). -/
theorem levelCheckG_lt_three (pl : Whir.PLv) (i : ℕ) {g : ℕ} (hg : g < 3) : Whir.levelCheckG pl i g = false := by
  simp [Whir.levelCheckG, show ¬ 3 ≤ g by omega]

/-- Control of the `3 ≤ g` guard alone: the one-round level `(κ 0, R 3, k 1, Aend 8)` with witness `(m 1, D 1, B 5)`
passes at grind 3 and fails at grind 2, and `foldBudget 2 = foldBudget 3 = 7`, so the two checks differ only in the
guard. -/
theorem levelCheckG_guard_ctl :
    Lvm6.Params.foldBudget 2 = Lvm6.Params.foldBudget 3 ∧
      Whir.levelCheckG [(0, 3, 1, 8, [(1, 1, 5)])] 0 3 = true ∧
      Whir.levelCheckG [(0, 3, 1, 8, [(1, 1, 5)])] 0 2 = false := by
  decide +kernel

end Lvm6
