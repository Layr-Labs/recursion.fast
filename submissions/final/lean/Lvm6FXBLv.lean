-- Shape B (`081-43L-23`, `ht = [26, 25, 23]`): the concrete 3-level descent layout inside `mem6B = 2^35`,
-- `wB6`, `bfD`, `tbD`, `tSD`, `BD`, `colBD`, `strD`, `grpD`, `gsD`, `LvD`, `dD_le`, `layoutD`, `glueLay`, `grpsOK`.
import Lvm6FXBDesc
import Lvm6XLv18

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-! ## Rows and layout inside `2^35` -/

/-- Level `i`'s committed rows at `081-43L-23`: `occ6 i · 2^ht6 i` words from `wB6 i`. -/
def wB6 : ℕ → ℕ
  | 0 => 134217728
  | 1 => 4026531840
  | _ => 6174015488

/-- Buffer `k` of level `i` (`bsz (ht6 i) 0 (rndD i) k` words; levels 1–2 buffer `0` is the rows). -/
def bfD : ℕ → ℕ → ℕ
  | 0, k => [4026531840, 12616466432, 16911433728, 19058917376, 20132659200, 20669530112, 20937965568].getD k 0
  | 1, k => [4026531840, 7800000000, 8873741824, 9410612736, 9679048192].getD k 0
  | _, k => [6174015488, 16000000000, 16268435456, 16402653184, 16469762048].getD k 0

/-- The loaders' table. -/
def tbD : ℕ → ℕ
  | 0 => 21072183296
  | 1 => 9813265920
  | _ => 16503316480

/-- The builder's table. -/
def tSD (i : ℕ) : ℕ := tbD i + 16

/-- The decoder's scratch. -/
def BD : ℕ → ℕ
  | 0 => 21072183376
  | 1 => 9813266000
  | _ => 16503316560

/-- The columns. -/
def colBD : ℕ → ℕ
  | 0 => 22500000000
  | 1 => 11000000000
  | _ => 17000000000

/-- The column stride (`2^ht6 i`). -/
def strD (i : ℕ) : ℕ := 2 ^ ht6 i

/-- A group of level `i`: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K, ldF (tbD i) (BD i) (ht6 i), nr, n,
    dD i + 3⟩

/-- Level `i`'s groups: level 0 has 4 groups (`[2×8, 2×32, 1×64, 1×86]`), levels 1–2 have `[2×8, 2×32]`. -/
def gsD : ℕ → List GroupX
  | 0 => [grpD 0 2 8 4, grpD 0 2 32 16, grpD 0 1 64 32, grpD 0 1 86 64]
  | 1 => [grpD 1 2 8 4, grpD 1 2 32 16]
  | _ => [grpD 2 2 8 4, grpD 2 2 32 16]

/-- **The levels**: level 1 (fold 4) glues level 2's 32 columns; level 2 (final, residual 8, fold 4) starts from `F.s`. -/
def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (kapD 1) 4 (colBD 1) (strD 1) (F.hi 0) (colBD 0) (strD 0) (ht6 0) (wB6 0) (bfD 0) (F.ch 0)
      (tbD 0) (tSD 0), gsD 0, BD 0, colBD 0, strD 0⟩
  | 1 => ⟨trM (kapD 2) 4 4 (colBD 2) (strD 2) (F.hi 1) (colBD 1) (strD 1) (ht6 1) (bfD 1)
      (F.ch 1) (tbD 1) (tSD 1), gsD 1, BD 1, colBD 1, strD 1⟩
  | _ => ⟨trF (kapD 2) 4 F.s (colBD 2) (strD 2) (ht6 2) (bfD 2) (F.ch 2) (tbD 2) (tSD 2), gsD 2, BD 2,
      colBD 2, strD 2⟩

theorem dD_le {i : ℕ} (hi : i < 3) : dD i + 3 ≤ 2 ^ ht6 i := by
  interval_cases i <;> decide +kernel

theorem cost_descX6 (L : ℕ → LevelX) (fin : XIR) (t : ℕ) : cost (descX6 L fin) t =
    cost (levelX 2 (L 2)) t + (cost (levelX 1 (L 1)) t + (cost (levelX 0 (L 0)) t + cost fin t + 1) + 1) + 1 := rfl

/-- **The layout facts** `levelX_cols` and `groupSem_L` need, at every level (inside `2^35`). -/
theorem layoutD {i : ℕ} (hi : i < 3) :
    ht6 i + 1 ≤ 64 ∧ regs ≤ BD i ∧ fdEnd (BD i) (ht6 i) < 2 ^ 64 ∧
      (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i ∧ dD i + 3 ≤ 2 ^ ht6 i ∧ fdEnd (BD i) (ht6 i) ≤ colBD i ∧
      2 ^ ht6 i ≤ strD i ∧ regs ≤ tbD i ∧ regs ≤ tSD i ∧ tbD i + 2 * rndD i ≤ tSD i ∧
      tSD i + 2 * rndD i + 1 < BD i ∧ colBD i + strD i * 64 ≤ 2 ^ 35 := by
  interval_cases i <;> decide +kernel

/-- **The glue's layout facts** at levels 0–1 (from level `i + 1`'s `2 * 2^(rndD (i+1))` columns): `κ_i = rndD(i+1) + κ_{i+1}`,
the start columns' two rows hold `2^κ + rndD i` coefficients, the regions are disjoint and inside `2^35`. -/
theorem glueLay {i : ℕ} (hi : i < 2) :
    kapD i = rndD (i + 1) + kapD (i + 1) ∧ regs ≤ colBD i ∧ regs ≤ colBD (i + 1) ∧
      2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i ≤ strD i ∧ 2 ^ kapD (i + 1) ≤ strD (i + 1) ∧
      colBD i + 3 * strD i < 2 ^ 64 ∧ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) < 2 ^ 64 ∧
      colBD i + 2 * strD i ≤ 2 ^ 35 ∧
      (colBD i + 2 * strD i ≤ colBD (i + 1) ∨ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) ≤ colBD i) := by
  interval_cases i <;> decide +kernel

/-- **`GrpsOK` at levels 1–2**, from `TabW`, a heap of `≥ 2^35` words, and agreement. -/
theorem grpsOK {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 35 ≤ sz)
    (hT : TabW M₀ (rndD i) 0 (tbD i) (tSD i) (bfD i) (rndD i))
    (hL : ∀ r < rndD i, (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) r
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ r)).length = dD i + 3) :
    GrpsOK M₀ (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tbD i) (tSD i) C₀ (ncD i) sz
      (gsD i) 0 := by
  have hbf : ∀ k ≤ rndD i, bfD i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < rndD i → (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) (r + j)
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ (r + j))).length = dD i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  all_goals
    simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel

end Lvm6.XGB
