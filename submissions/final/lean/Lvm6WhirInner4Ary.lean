-- Milestone B2 (part 2): Complete 2-level WHIR ladder soundness (`ladInner4_2220` for `b ∈ {0, 1}` `M = 22`
-- and `ladInner4_2220_pure` for `b = 2` tree-free pure-node `M = 20`) at BOTH `logCap = 2^96` and `logCap = 2^120`,
-- executable 3-mode 4-ary `lv = 6` verifier `VInner4Fast` (`b = 0` leaf `1,213` queries, `b = 1` comb node `1,440`
-- queries, `b = 2` tree-free pure node `907` queries; query bound `<= 1,440 <= qVlvm = 16,384`), and
-- knowledge-soundness theorems `ks_inner4_96`, `ks_inner4_120`, `ks_inner4_active` via `RecursionFast.KState.ks`.
import Lvm6FormatInner4Ary
import PackedBundle0078Part1
import LvmVerifier
import RecursionFast.Library.PaperTheorem

set_option autoImplicit false

namespace Lvm6.Inner4Ary

open LeanVM.Parameters LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
  Lvm6.TwoLevel Lvm6.Subfield32.Deployed Lvm6.Subfield32.Whir Lvm6.V
open LeanVM.Protocol.Compile hiding Proof
open RecursionFast hiding Word
open Lvm6.Params17B hiding roundN roundD roundA qE jl
open Lvm6.Whir hiding WtE domE tailE2 finE2 wokE lowMsgF hWH_E highF wFolds_fst
open scoped NNReal ENNReal

/-! ## 1. Certified 2-level WHIR ladders for `VInner4_2220` (`b ∈ {0, 1}` `M = 22` & `b = 2` `M = 20`) -/

/-- Exact fold budget at `gFold = 16` for `VInner4` (`epsIBNum4_120 = 1895`, valid for BOTH `2^120` and `2^96`). -/
def foldNeedInner4 : ℕ := 60640

/-- Level-0 mid ladder for `VInner4_2220` (`b ∈ {0, 1}`, `M = 22`, `κ = [15, 9]`, `fold = [7, 6]`,
`ht = [22, 20]`, `q = [30, 20]`, `c = [5, 6]`, `kq = [5, 3]`, `gFold = 16`, `gQuery = [24, 20]`, `gLam = 15`). -/
noncomputable def midInner4_2220 : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 6 :=
  midE2L 112 112 (2 ^ 48) (2 ^ 64) (2 ^ 40) (2 ^ 49) foldNeedInner4 128
    whir4_2220.levels 14 7 22 9 6 20 5 30 5 (24174 - 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Level-1 final ladder for `VInner4_2220` (`b ∈ {0, 1}`, `κ₁ = 9`, `fold₁ = 6`, `ht₁ = 20`, `q₁ = 20`). -/
noncomputable def finInner4_2220 : FinLvS E2 WtE (2 ^ 20) 6 :=
  finE2L 112 (2 ^ 48) (2 ^ 44) foldNeedInner4
    whir4_2220.levels 9 6 20 3 20 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Complete 2-level WHIR ladder for `VInner4_2220` (`b ∈ {0, 1}`, `M = 22`). -/
noncomputable def ladInner4_2220 : LadS E2 WtE (2 ^ 22) 7 :=
  .mid midInner4_2220 (.fin finInner4_2220)

private theorem ladInner4_2220_ok_of {p : LogCapProfile} (hpL : p.ledgerOK = true)
    (h1895 : 1895 ≤ p.epsIBNum) :
    LadOKS p.εIB_enn ladInner4_2220 (372940 - 7) := by
  have hcheck0 : levelCheckB whir4_2220.levels 0 foldNeedInner4 = true := by decide +kernel
  have hcheck1 : levelCheckB whir4_2220.levels 1 foldNeedInner4 = true := by decide +kernel
  have hadmF : 2048 * foldNeedInner4 * 2 ^ 48 ≤ p.epsIBNum * 2 ^ 64 := by
    have h0 : 2048 * foldNeedInner4 * 2 ^ 48 ≤ 1895 * 2 ^ 64 := by decide
    exact h0.trans (Nat.mul_le_mul_right _ h1895)
  have hgap1 : 2 ^ 20 * (2 ^ 9 - 1 + 6) < (24174 - 6) * (24174 - 6) := by decide
  have hood0 : 2048 * (jl (2 ^ 20) (24174 - 6) (2 ^ 9 - 1 + 6) *
      (jl (2 ^ 20) (24174 - 6) (2 ^ 9 - 1 + 6) - 1) / 2) * (14 + 1) ^ 2 * (2 ^ 64) ≤
      p.epsIBNum * 2 ^ 192 := by
    have h0 : 2048 * (jl (2 ^ 20) (24174 - 6) (2 ^ 9 - 1 + 6) *
        (jl (2 ^ 20) (24174 - 6) (2 ^ 9 - 1 + 6) - 1) / 2) * (14 + 1) ^ 2 * (2 ^ 64) ≤
        1895 * 2 ^ 192 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ h1895)
  have hq0 : 2048 * 2 ^ 40 * (((lvOf whir4_2220.levels 0).2.2.2.1 - 1) ^ 30 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 22) ^ 30 := by
    have h0 : 2048 * 2 ^ 40 * (((lvOf whir4_2220.levels 0).2.2.2.1 - 1) ^ 30 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 22) ^ 30 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hq1 : 2048 * 2 ^ 44 * (((lvOf whir4_2220.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 20) ^ 20 := by
    have h0 : 2048 * 2 ^ 44 * (((lvOf whir4_2220.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 20) ^ 20 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hlam0 : 2048 * ((30 + 2) * jl (2 ^ 20) (24174 - 6) (2 ^ 9 - 1 + 6)) * 2 ^ 49 ≤
      p.epsIBNum * 2 ^ 64 := by
    have h0 : 2048 * ((30 + 2) * jl (2 ^ 20) (24174 - 6) (2 ^ 9 - 1 + 6)) * 2 ^ 49 ≤
        1895 * 2 ^ 64 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ h1895)
  have hm0 : MidOKS p.εIB_enn midInner4_2220 (372940 - 7) 1 (domE 20 (by norm_num))
      (2 ^ 9 - 1 + 6) (wokE 9 6) :=
    midOKS_2L hpL (by decide) le_rfl (by decide) (by decide) 14 7 22 9 6 20 5 30 5 (24174 - 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcheck0 hadmF (by decide) (by decide) (by decide) hgap1 hood0 hq0 hlam0
  have hf1 : FinOKS p.εIB_enn finInner4_2220 (24174 - 6) :=
    finOKS_2L hpL (by decide) (by decide) 9 6 20 3 20 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hcheck1 hadmF (by decide) (by decide) (by decide) hq1
  exact ⟨hm0, hf1⟩

/-- `VInner4_2220` (`b ∈ {0, 1}`, `M = 22`) 2-level WHIR ladder soundness at `logCap = 2^96` (`2046·2^-139`). -/
theorem ladInner4_2220_ok_96 : LadOKS profile4_96.εIB_enn ladInner4_2220 (372940 - 7) :=
  ladInner4_2220_ok_of profile4_96_ledger_ok (by decide)

/-- `VInner4_2220` (`b ∈ {0, 1}`, `M = 22`) 2-level WHIR ladder soundness at `logCap = 2^120` (`1895·2^-139`). -/
theorem ladInner4_2220_ok_120 : LadOKS profile4_120.εIB_enn ladInner4_2220 (372940 - 7) :=
  ladInner4_2220_ok_of profile4_120_ledger_ok (by decide)

/-- Level-0 mid ladder for `b = 2` tree-free pure-node Step 15 (`M = 20`, `κ = [14, 9]`, `fold = [6, 5]`,
`ht = [22, 20]`, `q = [27, 20]`, `c = [5, 6]`, `kq = [5, 3]`, `L0 = 64 u64 = 512 B`, `L1 = 32 E2 = 512 B`). -/
noncomputable def midInner4_2220_pure : MidLvS E2 WtE (2 ^ 22) 6 (2 ^ 20) 5 :=
  midE2L 64 64 (2 ^ 48) (2 ^ 64) (2 ^ 40) (2 ^ 49) foldNeedInner4 64
    whir4_2220_pure.levels 13 6 22 9 5 20 5 27 5 (24151 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Level-1 final ladder for `b = 2` pure-node Step 15 (`κ₁ = 9`, `fold₁ = 5`, `ht₁ = 20`, `q₁ = 20`). -/
noncomputable def finInner4_2220_pure : FinLvS E2 WtE (2 ^ 20) 5 :=
  finE2L 64 (2 ^ 48) (2 ^ 44) foldNeedInner4
    whir4_2220_pure.levels 9 5 20 3 20 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Complete 2-level WHIR ladder for `b = 2` tree-free pure-node Step 15 (`M = 20`). -/
noncomputable def ladInner4_2220_pure : LadS E2 WtE (2 ^ 22) 6 :=
  .mid midInner4_2220_pure (.fin finInner4_2220_pure)

private theorem ladInner4_2220_pure_ok_of {p : LogCapProfile} (hpL : p.ledgerOK = true)
    (h1895 : 1895 ≤ p.epsIBNum) :
    LadOKS p.εIB_enn ladInner4_2220_pure (264227 - 6) := by
  have hcheck0 : levelCheckB whir4_2220_pure.levels 0 foldNeedInner4 = true := by decide +kernel
  have hcheck1 : levelCheckB whir4_2220_pure.levels 1 foldNeedInner4 = true := by decide +kernel
  have hadmF : 2048 * foldNeedInner4 * 2 ^ 48 ≤ p.epsIBNum * 2 ^ 64 := by
    have h0 : 2048 * foldNeedInner4 * 2 ^ 48 ≤ 1895 * 2 ^ 64 := by decide
    exact h0.trans (Nat.mul_le_mul_right _ h1895)
  have hgap1 : 2 ^ 20 * (2 ^ 9 - 1 + 5) < (24151 - 5) * (24151 - 5) := by decide
  have hood0 : 2048 * (jl (2 ^ 20) (24151 - 5) (2 ^ 9 - 1 + 5) *
      (jl (2 ^ 20) (24151 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
      p.epsIBNum * 2 ^ 192 := by
    have h0 : 2048 * (jl (2 ^ 20) (24151 - 5) (2 ^ 9 - 1 + 5) *
        (jl (2 ^ 20) (24151 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
        1895 * 2 ^ 192 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ h1895)
  have hq0 : 2048 * 2 ^ 40 * (((lvOf whir4_2220_pure.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 22) ^ 27 := by
    have h0 : 2048 * 2 ^ 40 * (((lvOf whir4_2220_pure.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 22) ^ 27 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hq1 : 2048 * 2 ^ 44 * (((lvOf whir4_2220_pure.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 20) ^ 20 := by
    have h0 : 2048 * 2 ^ 44 * (((lvOf whir4_2220_pure.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 20) ^ 20 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hlam0 : 2048 * ((27 + 2) * jl (2 ^ 20) (24151 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 49 ≤
      p.epsIBNum * 2 ^ 64 := by
    have h0 : 2048 * ((27 + 2) * jl (2 ^ 20) (24151 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 49 ≤
        1895 * 2 ^ 64 := by decide +kernel
    exact h0.trans (Nat.mul_le_mul_right _ h1895)
  have hm0 : MidOKS p.εIB_enn midInner4_2220_pure (264227 - 6) 1 (domE 20 (by norm_num))
      (2 ^ 9 - 1 + 5) (wokE 9 5) :=
    midOKS_2L hpL (by decide) le_rfl (by decide) (by decide) 13 6 22 9 5 20 5 27 5 (24151 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcheck0 hadmF (by decide) (by decide) (by decide) hgap1 hood0 hq0 hlam0
  have hf1 : FinOKS p.εIB_enn finInner4_2220_pure (24151 - 5) :=
    finOKS_2L hpL (by decide) (by decide) 9 5 20 3 20 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hcheck1 hadmF (by decide) (by decide) (by decide) hq1
  exact ⟨hm0, hf1⟩

/-- `b = 2` pure-node Step-15 (`M = 20`) 2-level WHIR ladder soundness at `logCap = 2^96`. -/
theorem ladInner4_2220_pure_ok_96 : LadOKS profile4_96.εIB_enn ladInner4_2220_pure (264227 - 6) :=
  ladInner4_2220_pure_ok_of profile4_96_ledger_ok (by decide)

/-- `b = 2` pure-node Step-15 (`M = 20`) 2-level WHIR ladder soundness at `logCap = 2^120`. -/
theorem ladInner4_2220_pure_ok_120 : LadOKS profile4_120.εIB_enn ladInner4_2220_pure (264227 - 6) :=
  ladInner4_2220_pure_ok_of profile4_120_ledger_ok (by decide)

/-! ### 1b. Honest 64-bit `K = GF(2^64)` 4-ary Lane Readers (`word4K`, `vals4K`, `fv4K`), `tailP2_4ary`, & `lad4P` -/

/-- Exact 96 active `TreeOkG 18` lanes out of `128` (`!(s_6 = 1 ∧ s_3 = 1)`):
keeps lanes `0..63` (slots `0..3`, all rows) and `{64..71, 80..87, 96..103, 112..119}`
(slots `4..7`, parent rows `0..2^17-1`, preserving ALL 4 Merkle root words `h[0..3]`!),
while masking ONLY the 32 unused leaf-row slots `4..7` (`{72..79, 88..95, 104..111, 120..127}`). -/
def leaf4LaneIdx (s : ℕ) : Option ℕ :=
  if s < 64 then some s
  else if s < 128 then
    let q := (s - 64) / 16
    let r := (s - 64) % 16
    if r < 8 then some (64 + 8 * q + r) else none
  else none

/-- Full 64-bit `K` level-0 lane reader for `Leaf4` (`768 B = 96 u64`, exact `TreeOkG 18` 96-lane mask). -/
noncomputable def lane4KTree96 (row : List K) (s : ℕ) : E2 :=
  match leaf4LaneIdx s with
  | some k => algebraMap K E2 (row.getD (95 - k) 0)
  | none   => 0

/-- Full 64-bit `K` level-0 lane reader for contiguous `nLanes`-lane stacks (`Pure4`: `nLanes = 98`, `784 B`). -/
noncomputable def lane4KContig (nLanes : ℕ) (row : List K) (s : ℕ) : E2 :=
  if s < nLanes then algebraMap K E2 (row.getD (nLanes - 1 - s) 0) else 0

/-- Level-`≥ 1` `E2`-pair lane reader (`512 B = 64 u64 = 32 E2`). -/
noncomputable def lane4E2 (row : List K) (s : ℕ) : E2 :=
  ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- Commitment `i`'s word over full 64-bit `K` (level 0) or `E2` (level 1), parameterized by `laneFn`. -/
noncomputable def word4K (laneFn : List K → ℕ → E2) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) : Wd E2 (2 ^ h) m :=
  fun u p => match cs[i]? with
    | some c => laneFn (c.2.2 ((p : ℕ) % 2 ^ c.1)) (bitsToNat u)
    | none => 0

theorem word4K_append (laneFn : List K → ℕ → E2) (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (c : ℕ × ℕ × Word)
    (hl : cs.length = i + 1) : word4K laneFn i m h (cs ++ [c]) = word4K laneFn i m h cs := by
  funext u p
  simp only [word4K, List.getElem?_append_left (by omega : i < cs.length)]

theorem word4KTree96_im_zero (i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (u : Fin m → Bool) (p : Fin (2 ^ h)) :
    (word4K lane4KTree96 i m h cs u p).im = 0 := by
  unfold word4K lane4KTree96
  cases cs[i]? with
  | none => rfl
  | some c =>
    cases leaf4LaneIdx (bitsToNat u) with
    | none => rfl
    | some k => exact QuadraticAlgebra.algebraMap_im _

theorem word4KContig_im_zero (nLanes i m h : ℕ) (cs : List (ℕ × ℕ × Word)) (u : Fin m → Bool) (p : Fin (2 ^ h)) :
    (word4K (lane4KContig nLanes) i m h cs u p).im = 0 := by
  unfold word4K lane4KContig
  cases cs[i]? with
  | none => rfl
  | some c =>
    split_ifs
    · exact QuadraticAlgebra.algebraMap_im _
    · rfl

/-- Mid-level folded opening values for full 64-bit `K` 4-ary leaves. -/
noncomputable def vals4K (laneFn : List K → ℕ → E2) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ}
    (rs : List (Rnd E2)) (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  Lvm6.Whir.foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool =>
    laneFn (Lvm6.Whir.rowAt rows k) (bitsToNat v)) lane0 - (highF κ ℓ hi).eval (domE h hh (ps k))

/-- Final-level folded opening values for `E2`-pair 4-ary leaves. -/
noncomputable def fv4K (laneFn : List K → ℕ → E2) (h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ}
    (rs : List (Rnd E2)) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  Lvm6.Whir.foldRowE (domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool =>
    laneFn (Lvm6.Whir.rowAt rows k) (bitsToNat v)) lane0

theorem hread_vals4K (laneFn : List K → ℕ → E2) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k => (ps k : ℕ)) = some rows) (hi : List E2) :
    vals4K laneFn h ℓ κ hh rs hi ps rows = fun k =>
      foldsQ (domE h hh) ℓ rs (word4K laneFn i (0 + ℓ) h (commits h₀)) lane0 (ps k) -
        (highF κ ℓ hi).eval (domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := Lvm6.Whir.rowAt_of_answer hans k
  rw [vals4K, Lvm6.Whir.foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [word4K, hc]

theorem hread_fv4K (laneFn : List K → ℕ → E2) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k => (ps k : ℕ)) = some rows) :
    fv4K laneFn h ℓ hh rs ps rows = fun k =>
      foldsQ (domE h hh) ℓ rs (word4K laneFn i (0 + ℓ) h (commits h₀)) lane0 (ps k) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := Lvm6.Whir.rowAt_of_answer hans k
  rw [fv4K, Lvm6.Whir.foldsQ_eq_foldRowE, hrow]
  congr 1
  funext v
  simp only [word4K, hc]

/-- Level-0 `MidLvS` over full 64-bit `K` leaves (zero `nBind`, zero `Subfield32` truncation). -/
noncomputable def mid4K (laneFn : List K → ℕ → E2) (TF TO TQ TLam b wd' : ℕ) (pl : PLv)
    (ko ℓ h κ' ℓ' h' kq t c A' : ℕ)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf := TF
  TO := TO
  TQ := TQ
  TLam := TLam
  nBind := 0
  rowBind := fun _ => []
  ht := h'
  wd := wd'
  i := 0
  t₀ := 1
  par := parOfB b pl 0
  A' := A'
  vals := vals4K laneFn h ℓ (ko + 1) hh
  wGlue := wGlueE2_2L κ' ℓ' ko t h
  word := word4K laneFn 0 (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- Level-1 `FinLvS` over `E2` pairs (`lane4E2`) with 9-round terminal sumcheck `chkE 2 κ` matching `finGen4`. -/
noncomputable def fin4K (TF TQ b : ℕ) (pl : PLv) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLvS E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  Tf := TF
  Tq := TQ
  i := 1
  t₀ := 1
  par := parOfB b pl 1
  fv := fv4K lane4E2 h ℓ hh
  chk := Lvm6.Subfield32.Deployed.chkE 2 κ
  word := word4K lane4E2 1 (0 + ℓ) h
  WOK := wokE κ ℓ

theorem eSum2_le_profile {p : LogCapProfile} (h1024 : 1024 ≤ p.epsIBNum) :
    Lvm6.Whir.eSum E2 2 ≤ p.εIB_enn := by
  unfold Lvm6.Whir.eSum LogCapProfile.εIB_enn
  rw [card_E2]
  have h2 : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by norm_num
  rw [h2, div_eq_mul_inv, ENNReal.inv_pow]
  have hx : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc (2 : ℝ≥0∞)⁻¹ ^ 2 * 2 * 2⁻¹ ^ 128
      = ((2 : ℝ≥0∞)⁻¹ * 2) * 2⁻¹ ^ 129 := by ring
    _ = (2 : ℝ≥0∞)⁻¹ ^ 129 := by rw [hx, one_mul]
    _ = ((2 : ℝ≥0∞) ^ 10 * 2⁻¹ ^ 10) * 2⁻¹ ^ 129 := by rw [two_pow_mul_inv_pow, one_mul]
    _ = (1024 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 139 := by norm_num; ring
    _ ≤ (p.epsIBNum : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 139 := by gcongr

theorem midOKS_4K {p : LogCapProfile} (hpL : p.ledgerOK = true)
    (laneFn : List K → ℕ → E2) {TF TO TQ TLam b wd' : ℕ}
    (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) (hTLam : TLam ≤ 2 ^ 64)
    {pl : PLv} (ko ℓ h κ' ℓ' h' kq t c A' : ℕ)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpl : levelCheckB pl 0 b = true)
    (hadm : 2048 * b * TF ≤ p.epsIBNum * 2 ^ 64)
    (hN : roundN (lvOf pl 0).1 (lvOf pl 0).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 0).1 (lvOf pl 0).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ)
    (hk : (lvOf pl 0).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : 2048 * (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') * (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ') - 1) / 2) *
      (ko + 1) ^ 2 * TO ≤ p.epsIBNum * 2 ^ 192)
    (hp : 2048 * TQ * (((lvOf pl 0).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t)
    (hlam : 2048 * ((t + 2) * jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) * TLam ≤ p.epsIBNum * 2 ^ 64) :
    MidOKS p.εIB_enn (mid4K laneFn TF TO TQ TLam b wd' pl ko ℓ h κ' ℓ' h' kq t c A'
      hκ hko hℓ hℓ' hh hh' hc hch ht) ((lvOf pl 0).2.2.2.1 - ℓ) 1 (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  have base := midOKS_2L (nLanes := 64) (nWords := 64) (wd' := wd') hpL hTF hTO hTQ hTLam
    ko ℓ h κ' ℓ' h' kq t c A' hκ hko hℓ hℓ' hh hh' hc hch ht
    hpl hadm hN hD hk hgap hood hp hlam
  exact {
    hTf := base.hTf, hTO := base.hTO, hTQ := base.hTQ, hTLam := base.hTLam
    hpar := base.hpar, he := base.he, heT := base.heT, hchain := base.hchain, ha := base.ha
    hstab := fun cs c hl => word4K_append laneFn 0 (0 + ℓ) h cs c hl
    hread := fun rs h₀ _ ps rows hans hi => hread_vals4K laneFn 0 h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap := base.hgap, heO := base.heO, heOT := base.heOT
    heP := base.heP, hePT := base.hePT, heL := base.heL, heLT := base.heLT
    hi' := rfl, hdom' := rfl, hd' := rfl
    hWH := base.hWH, hglue := base.hglue, den_wGlue := base.den_wGlue }

theorem finOKS_4K {p : LogCapProfile} (hpL : p.ledgerOK = true) (h1024 : 1024 ≤ p.epsIBNum)
    {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    {pl : PLv} (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpl : levelCheckB pl 1 b = true)
    (hadm : 2048 * b * TF ≤ p.epsIBNum * 2 ^ 64)
    (hN : roundN (lvOf pl 1).1 (lvOf pl 1).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl 1).1 (lvOf pl 1).2.2.1 = 2 ^ κ - 1 + ℓ)
    (hk : (lvOf pl 1).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl 1).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ p.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKS p.εIB_enn (fin4K TF TQ b pl κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) ((lvOf pl 1).2.2.2.1 - ℓ) := by
  have base := finOKS_2L (nLanes := 64) hpL hTF hTQ κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
    hpl hadm hN hD hk hq
  have heSum : Lvm6.Whir.eSum E2 2 ≤ p.εIB_enn := eSum2_le_profile h1024
  have heSumLt : Lvm6.Whir.eSum E2 2 < 1 := heSum.trans_lt (p.εIB_lt_one_of_ledger hpL)
  exact {
    hTf := base.hTf, hTq := base.hTq
    hpar := base.hpar, he := base.he, heT := base.heT, hchain := base.hchain, ha := base.ha
    hread := fun h₀ _ rs ps rows hans => hread_fv4K lane4E2 1 h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s => Lvm6.Subfield32.Deployed.hchk_E (le_of_lt hκ) (by decide) heSumLt heSum w hw σ rs s
    heF := base.heF, heFT := base.heFT }

/-! ### 1c. Exact 4-ary 2-OOD Transition (`tailP2_4ary`: `.B`, `.cap4 1`, `.D 28`, `.E 2`, `pos`, `G 16`, `open4 0`) & `lad4P` -/

/-- Pure unground `k + 1` `E2` draws (`draws6P (powOKT (2^64)) k`): ZERO PoW nonce read, exact match to `.D (k + 1)`! -/
def draws4E2 (k : ℕ) : VerifierProgram (List E2) :=
  Lvm6.draws6P (Lvm6.powOKT (2 ^ 64)) k

/-- Every `c : E` passes `powOKT (2 ^ 64)`, so `draws4E2 k` is definitionally `drawN (k + 1)` pure `.sample`s. -/
theorem draws4E2_eq_drawN (k : ℕ) :
    draws4E2 k = Lvm6.drawN (k + 1) (fun cs => VerifierProgram.ret (cs.map e2OfE)) := by
  unfold draws4E2 Lvm6.draws6P
  conv_rhs => unfold Lvm6.drawN
  congr 1; funext c
  have hok : Lvm6.powOKT (2 ^ 64) c := (c.limb 2).toBitVec.isLt
  rw [ite_eq_left hok]
  rfl

/-- Unground `k + 1` `E2` draws satisfy `grpTE E2 (2^64) k` escape bound (`= |Bad| / |E2|^(k+1)`),
with lead `e` absorbed by the preceding `Spec.commitP` move. -/
noncomputable def draws4E2Spec (k : ℕ) (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (k + 1) → E2) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞) (he : e < 1)
    (hesc : ∀ cs, Inv cs → grpTE E2 (2 ^ 64) k (fun u => ¬ Good u cs) ≤ e) :
    Spec (draws4E2 k) (fun h => Inv (commits h)) (fun v h => Good (gv v) (commits h)) e e 0 :=
  (Spec.exPre (Pre := fun cs₀ h => Doomed (cmap cs₀) (onTrue (¬ Inv cs₀)) h) fun cs₀ =>
    (Lvm6.doomDraws6P (Lvm6.powOKT (2 ^ 64)) (εmax := e) (T₀ := 0) (cmap_stable cs₀) (cmap_card cs₀)
      (onTrue (¬ Inv cs₀)) (fun ys => onTrue (¬ Good (gv ys) cs₀)) e (fun q hq => by
        cases q with
        | false => exact absurd trivial hq
        | true =>
          exact (Lvm6.grpEscT_le le_rfl k (fun u => ¬ Good u cs₀)).trans
            ((grpET_eq_grpTE (2 ^ 64) k _).le.trans (hesc cs₀ (not_not.mp hq)))) he (by simp)).mono
      (fun _ h => h)
      (fun ys h hp => by
        obtain ⟨hc, hG⟩ := doomed_onTrue.mp hp.2
        rw [hc]; exact not_not.mp hG) le_rfl le_rfl le_rfl).mono
    (fun h hI => ⟨commits h, doomed_onTrue.mpr ⟨rfl, not_not.mpr hI⟩⟩) (fun _ _ h => h) le_rfl (by simp) le_rfl

/-- **Exact 4-ary `lv = 6` mid-level WHIR transition program (`tailP2_4ary`)**:
matches `Shape4.openPart2` L0 event-for-event:
`[.E nh, .B, .cap4 1, .D (2 * (ko + 1)), .E 2, .pos 0 gQ, .G gLam, .open4 0]` (ZERO `nBind` reads!). -/
noncomputable def tailP2_4ary {n n' m' : ℕ} (L : TailIface E2 n n' m') (I : ChalIfaceT E2)
    (ht wd i TQ TLam : ℕ)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2) :
    VerifierProgram (TailOut2 E2 L.ko L.t n) :=
  readFs I.toChalIface L.nh >>= fun hi =>
  I.sep >>= fun _ =>
  VerifierProgram.readCommitment ht wd >>= fun _ =>
  draws4E2 ((L.ko + 1) + L.ko) >>= fun zv =>
  readF I.toChalIface >>= fun y =>
  readF I.toChalIface >>= fun y' =>
  I.grpT TQ L.kq >>= fun qv =>
  I.grpT TLam 0 >>= fun lv =>
  VerifierProgram.queryOpenings i (List.ofFn fun k => (qPos L qv k : ℕ)) >>= fun rows =>
  let lam := lv.getD 0 0
  let cSum := ∑ k : Fin L.t, lam ^ ((k : ℕ) + 3) * vals hi (qPos L qv) rows k
  VerifierProgram.ret ⟨hi, (ood2Split L (gv zv)).1, (ood2Split L (gv zv)).2, y, y', qPos L qv, lam, cSum⟩

/-- **Doom-calculus soundness of `tailP2_4ary`** (zero `nBind`, `pos -> G lam -> open4 0` via `posBadJ_escape_le` +
`lamBad_escape_le` from `Lvm6WhirST`, since commitment `i` already fixes `cur cs` before `pos` and `lam`!). -/
noncomputable def tailSpecJ2_4ary {n n' m' : ℕ} {εmax : ℝ≥0∞}
    (L : TailIface E2 n n' m') (ht wd i TQ TLam : ℕ)
    (hTQ : TQ ≤ 2 ^ 64) (hTLam : TLam ≤ 2 ^ 64)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (Rd : List (ℕ × ℕ × Word) → Prop) (cur : List (ℕ × ℕ × Word) → Wd E2 n 0)
    (nxt : List (ℕ × ℕ × Word) → Wd E2 n' m') (W : Tup E2 0 →ₗ[E2] E2)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ : E2) (A A' : ℕ)
    (B : List (ℕ × ℕ × Word) → Tup E2 0 → Prop)
    (hstab : ∀ cs c, cs.length = i + 1 → Rd cs →
      cur (cs ++ [c]) = cur cs ∧ B (cs ++ [c]) = B cs ∧ Rd (cs ++ [c]))
    (hread : ∀ h, (commits h).length = i + 2 → Rd (commits h) → ∀ ps rows,
      answer h i (List.ofFn fun k => (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k => cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod2T L (2 ^ 64) (jl n' A' L.d') < 1) (heOT : eOod2T L (2 ^ 64) (jl n' A' L.d') ≤ εmax)
    (heP : ePosT L TQ A < 1) (hePT : ePosT L TQ A ≤ εmax)
    (heL : eLamT L TLam (jl n' A' L.d') < 1) (heLT : eLamT L TLam (jl n' A' L.d') ≤ εmax) :
    Spec (tailP2_4ary L chalE2T ht wd i TQ TLam vals) (fun h => tailPre L i Rd cur W σ A B (commits h))
      (fun o h => ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
        tailPost2 L cur nxt W σ A A' B o (commits h)) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs =>
    cs.length = i + 2 ∧ Rd cs ∧ TViol L.dom (cur cs) W σ A L.d (B cs)
  unfold tailP2_4ary
  refine ((readFsSpec chalE2T.toChalIface (Inv := fun cs => tailPre L i Rd cur W σ A B cs) (T := 0) h0 h0 L.nh).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi => ?_
  refine (chalE2T.sepSpec (fun cs => tailPre L i Rd cur W σ A B cs) εmax 0).bind' fun _ => ?_
  refine (Spec.commitP (Post := fun _ h => D1 (commits h)) (T := eOod2T L (2 ^ 64) (jl n' A' L.d')) ht wd
    (fun h₀ word hP _ => ?_) heOT).bind' fun _ => ?_
  · rw [commits_append_commit]
    obtain ⟨hl, hR, hT⟩ := hP
    obtain ⟨hc, hb, hr⟩ := hstab _ (ht, wd, word) hl hR
    exact ⟨by simp [hl], hr, by rw [hc, hb]; exact hT⟩
  refine ((draws4E2Spec ((L.ko + 1) + L.ko) D1
    (fun u cs => D1 cs ∧ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
    (eOod2T L (2 ^ 64) (jl n' A' L.d')) heO fun cs hI => ?_).mono (fun _ h => h) (fun _ _ h => h) heOT le_rfl le_rfl).bind' fun zv => ?_
  · refine le_trans (grpTE_mono E2 (Q := fun u => ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
      fun u hu h => hu ⟨hI, h⟩) ?_
    rw [grpTE_eq]
    exact ood2_escape_le L (2 ^ 64) (nxt cs) A' hgap
  set zz := ood2Split L (gv (k := (L.ko + 1) + (L.ko + 1)) zv)
  refine ((readFSpec chalE2T.toChalIface (Inv := fun cs => D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun y => ?_
  refine ((readFSpec chalE2T.toChalIface (Inv := fun cs => D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun y' => ?_
  refine ((chalE2T.grpSpecT TQ L.kq hTQ (fun cs => D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A')
    (fun v cs => D1 cs ∧ ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d', nextB L A (cur cs) (B cs) hi U →
      coefQ2 L W σ y y' zz.1 zz.2 (L.pos v) (qVals L (cur cs) hi (L.pos v)) U ≠ 0)
    (ePosT L TQ A) heP fun cs hI => ?_).mono (fun _ h => h) (fun _ _ h => h) hePT le_rfl le_rfl).bind' fun qv => ?_
  · refine le_trans (grpTE_mono E2 (fun v hv h => hv ⟨hI.1, h⟩)) ?_
    exact posBadJ_escape_le L TQ (cur cs) (nxt cs) W hWH σ y y' A A' (B cs) hi zz.1 zz.2 hI.1.2.2 hI.2
  let InvQ : List (ℕ × ℕ × Word) → Prop := fun cs =>
    D1 cs ∧ ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d', nextB L A (cur cs) (B cs) hi U →
      coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur cs) hi (qPos L qv)) U ≠ 0
  refine ((chalE2T.grpSpecT TLam 0 hTLam InvQ
    (fun u cs => InvQ cs ∧ ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d',
      coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur cs) hi (qPos L qv)) U ≠ 0 →
      glued2 L W zz.1 zz.2 (u 0) (qPos L qv) U ≠ gluedC2 σ y y' (u 0) (qVals L (cur cs) hi (qPos L qv)))
    (eLamT L TLam (jl n' A' L.d')) heL fun cs hI =>
      (grpTE_mono E2 fun u hu h => hu ⟨hI, h⟩).trans
        (lamBad_escape_le L TLam (nxt cs) W σ y y' A' zz.1 zz.2 (qPos L qv) (qVals L (cur cs) hi (qPos L qv)) hgap)).mono
    (fun _ h => h) (fun _ _ h => h) heLT le_rfl le_rfl).bind' fun lv => ?_
  refine ((Spec.ofNoMove (p := VerifierProgram.queryOpenings i (List.ofFn fun k => (qPos L qv k : ℕ)))
    (Pre := fun h => InvQ (commits h) ∧ ∀ U ∈ tupleList L.dom' (nxt (commits h)) A' L.d',
      coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur (commits h)) hi (qPos L qv)) U ≠ 0 →
      glued2 L W zz.1 zz.2 (lv.getD 0 0) (qPos L qv) U ≠ gluedC2 σ y y' (lv.getD 0 0) (qVals L (cur (commits h)) hi (qPos L qv)))
    (Post := fun rows h => ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
      tailPost2 L cur nxt W σ A A' B
        ⟨hi, zz.1, zz.2, y, y', qPos L qv, lv.getD 0 0,
          ∑ k : Fin L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * vals hi (qPos L qv) rows k⟩ (commits h))
    (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP => ?_).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl).bind' fun rows => by
      dsimp only
      exact Spec.ret (Post := fun o h => ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
        tailPost2 L cur nxt W σ A A' B o (commits h)) _
  unfold VerifierProgram.escRet
  rw [retExp_queryP]
  split
  · rename_i rows hans
    rw [List.append_nil] at hans
    have hv := hread h₀ hP.1.1.1 hP.1.1.2.1 (qPos L qv) rows hans hi
    have hpost : ((commits (h₀ ++ [] ++ [Ev.query rows])).length = i + 2 ∧ Rd (commits (h₀ ++ [] ++ [Ev.query rows]))) ∧
        tailPost2 L cur nxt W σ A A' B
          ⟨hi, zz.1, zz.2, y, y', qPos L qv, lv.getD 0 0,
            ∑ k : Fin L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * vals hi (qPos L qv) rows k⟩
          (commits (h₀ ++ [] ++ [Ev.query rows])) := by
      rw [List.append_nil, commits_append_query]
      refine ⟨⟨hP.1.1.1, hP.1.1.2.1⟩, fun U hUdeg hUag hUB => ?_⟩
      have hUmem : U ∈ tupleList L.dom' (nxt (commits h₀)) A' L.d' :=
        (mem_tupleList _ _ _ _ U).mpr ⟨hUdeg, hUag⟩
      rw [hv, gluedCSum_eq]
      exact hP.2 U hUmem (hP.1.2 U hUmem hUB)
    simp only [List.append_nil] at hpost ⊢
    rw [ite_eq_left hpost]
  · exact le_rfl

/-- **Unconditional soundness of `tailP2_4ary`**: returns `TailFacts2` with escapes `eOod2T`, `ePosT`, `eLamT`. -/
noncomputable def tailSpecU2_4ary {n n' m' : ℕ} {εmax : ℝ≥0∞}
    (L : TailIface E2 n n' m') (ht wd i TQ TLam : ℕ)
    (hTQ : TQ ≤ 2 ^ 64) (hTLam : TLam ≤ 2 ^ 64)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (cur : List (ℕ × ℕ × Word) → Wd E2 n 0) (nxt : List (ℕ × ℕ × Word) → Wd E2 n' m')
    (W : Tup E2 0 →ₗ[E2] E2) (σ : E2) (A A' : ℕ)
    (hread : ∀ h, (commits h).length = i + 2 → ∀ ps rows,
      answer h i (List.ofFn fun k => (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k => cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod2T L (2 ^ 64) (jl n' A' L.d') < 1) (heOT : eOod2T L (2 ^ 64) (jl n' A' L.d') ≤ εmax)
    (heP : ePosT L TQ A < 1) (hePT : ePosT L TQ A ≤ εmax)
    (heL : eLamT L TLam (jl n' A' L.d') < 1) (heLT : eLamT L TLam (jl n' A' L.d') ≤ εmax) :
    Spec (tailP2_4ary L chalE2T ht wd i TQ TLam vals) (fun h => (commits h).length = i + 1)
      (fun o h => (commits h).length = i + 2 ∧
        TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' o) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs => cs.length = i + 2
  unfold tailP2_4ary
  refine ((readFsSpec chalE2T.toChalIface (Inv := fun cs => cs.length = i + 1) (T := 0) h0 h0 L.nh).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi => ?_
  refine (chalE2T.sepSpec (fun cs => cs.length = i + 1) εmax 0).bind' fun _ => ?_
  refine (Spec.commitP (Post := fun _ h => D1 (commits h)) (T := eOod2T L (2 ^ 64) (jl n' A' L.d')) ht wd
    (fun h₀ word hP _ => by rw [commits_append_commit]; simp [D1, hP]) heOT).bind' fun _ => ?_
  refine ((draws4E2Spec ((L.ko + 1) + L.ko) D1
    (fun u cs => D1 cs ∧ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
    (eOod2T L (2 ^ 64) (jl n' A' L.d')) heO fun cs hI => ?_).mono (fun _ h => h) (fun _ _ h => h) heOT le_rfl le_rfl).bind' fun zv => ?_
  · refine le_trans (grpTE_mono E2 (Q := fun u => ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
      fun u hu h => hu ⟨hI, h⟩) ?_
    rw [grpTE_eq]
    exact ood2_escape_le L (2 ^ 64) (nxt cs) A' hgap
  set zz := ood2Split L (gv (k := (L.ko + 1) + (L.ko + 1)) zv)
  refine ((readFSpec chalE2T.toChalIface (Inv := fun cs => D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun y => ?_
  refine ((readFSpec chalE2T.toChalIface (Inv := fun cs => D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun y' => ?_
  refine ((chalE2T.grpSpecT TQ L.kq hTQ (fun cs => D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A')
    (fun v cs => (D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') ∧
      ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d',
        coefQ2 L W σ y y' zz.1 zz.2 (L.pos v) (qVals L (cur cs) hi (L.pos v)) U = 0 →
        A ≤ (agree L.dom (L.cand hi U) (cur cs)).card)
    (ePosT L TQ A) heP fun cs hI => ?_).mono (fun _ h => h) (fun _ _ h => h) hePT le_rfl le_rfl).bind' fun qv => ?_
  · refine le_trans (grpTE_mono E2 (fun v hv h => hv ⟨hI, h⟩)) ?_
    exact posBadU_escape_le L TQ (cur cs) (nxt cs) W σ y y' A A' hi zz.1 zz.2 hI.2
  let InvQ : List (ℕ × ℕ × Word) → Prop := fun cs =>
    (D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') ∧
      ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d',
        coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur cs) hi (qPos L qv)) U = 0 →
        A ≤ (agree L.dom (L.cand hi U) (cur cs)).card
  refine ((chalE2T.grpSpecT TLam 0 hTLam InvQ
    (fun u cs => InvQ cs ∧ ∀ U ∈ tupleList L.dom' (nxt cs) A' L.d',
      coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur cs) hi (qPos L qv)) U ≠ 0 →
      glued2 L W zz.1 zz.2 (u 0) (qPos L qv) U ≠ gluedC2 σ y y' (u 0) (qVals L (cur cs) hi (qPos L qv)))
    (eLamT L TLam (jl n' A' L.d')) heL fun cs hI =>
      (grpTE_mono E2 fun u hu h => hu ⟨hI, h⟩).trans
        (lamBad_escape_le L TLam (nxt cs) W σ y y' A' zz.1 zz.2 (qPos L qv) (qVals L (cur cs) hi (qPos L qv)) hgap)).mono
    (fun _ h => h) (fun _ _ h => h) heLT le_rfl le_rfl).bind' fun lv => ?_
  refine ((Spec.ofNoMove (p := VerifierProgram.queryOpenings i (List.ofFn fun k => (qPos L qv k : ℕ)))
    (Pre := fun h => InvQ (commits h) ∧ ∀ U ∈ tupleList L.dom' (nxt (commits h)) A' L.d',
      coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur (commits h)) hi (qPos L qv)) U ≠ 0 →
      glued2 L W zz.1 zz.2 (lv.getD 0 0) (qPos L qv) U ≠ gluedC2 σ y y' (lv.getD 0 0) (qVals L (cur (commits h)) hi (qPos L qv)))
    (Post := fun rows h => (commits h).length = i + 2 ∧
      TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A'
        ⟨hi, zz.1, zz.2, y, y', qPos L qv, lv.getD 0 0,
          ∑ k : Fin L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * vals hi (qPos L qv) rows k⟩)
    (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP => ?_).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl).bind' fun rows => by
      dsimp only
      exact Spec.ret (Post := fun o h => (commits h).length = i + 2 ∧
        TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' o) _
  unfold VerifierProgram.escRet
  rw [retExp_queryP]
  split
  · rename_i rows hans
    rw [List.append_nil] at hans
    have hv := hread h₀ hP.1.1.1 (qPos L qv) rows hans hi
    have hpost : (commits (h₀ ++ [] ++ [Ev.query rows])).length = i + 2 ∧
        TailFacts2 L (cur (commits (h₀ ++ [] ++ [Ev.query rows]))) (nxt (commits (h₀ ++ [] ++ [Ev.query rows]))) W σ A A'
          ⟨hi, zz.1, zz.2, y, y', qPos L qv, lv.getD 0 0,
            ∑ k : Fin L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * vals hi (qPos L qv) rows k⟩ := by
      rw [List.append_nil, commits_append_query]
      refine ⟨hP.1.1.1, hP.1.1.2, fun U hU hgl => ?_⟩
      rw [hv, gluedCSum_eq] at hgl
      have hco0 : coefQ2 L W σ y y' zz.1 zz.2 (qPos L qv) (qVals L (cur (commits h₀)) hi (qPos L qv)) U = 0 := by
        by_contra hne
        exact hP.2 U hU hne hgl
      refine ⟨?_, hP.1.2 U hU hco0⟩
      simpa [coefQ2, sub_eq_zero] using congrFun hco0 0
    simp only [List.append_nil] at hpost ⊢
    rw [ite_eq_left hpost]
  · exact le_rfl

/-- **Exact 2-level 4-ary WHIR opening verifier program (`lad4P`)**:
matches `Shape4.openPart2` 100% event-for-event (`tailP2_4ary` at L0, `finPS` + `chkE 2 9` at L1)! -/
noncomputable def lad4P {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ')
    (w : WtE.Wt (0 + ℓ)) (σ : E2) : VerifierProgram Bool :=
  roundsPT chalE2T M.Tf ℓ >>= fun rs =>
  tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs) >>= fun o =>
  finPS WtE chalE2T V.Fv V.Tf V.Tq V.i ℓ' V.fv V.chk
    (M.wGlue (wFolds WtE ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)

/-- **Doom-calculus soundness of 2-level 4-ary `lad4P`**:
from level-0 descent invariant (`TViol`) at threshold `a`, `lad4P` rejects with per-group escape `≤ εmax`! -/
noncomputable def lad4Spec {n ℓ n' ℓ' : ℕ} {εmax : ℝ≥0∞}
    (M : MidLvS E2 WtE n ℓ n' ℓ') (V : FinLvS E2 WtE n' ℓ') (a : ℕ)
    (hM : MidOKS εmax M a V.i V.Fv.dom V.Fv.d V.WOK) (hV : FinOKS εmax V M.A')
    (hTO : M.TO = 2 ^ 64)
    (w : WtE.Wt (0 + ℓ)) (hw : M.WOK w) (σ : E2) :
    Spec (lad4P M V w σ)
      (fun h => (commits h).length = M.i + 1 ∧
        TViol M.L.dom (M.word (commits h)) (WtE.den w) σ a M.L.d (fun _ => True))
      (fun b _ => b = false) εmax 0 0 := by
  unfold lad4P
  refine ((roundsSpecJT (I := chalE2T) (dom := M.L.dom) (fun cs => cs.length = M.i + 1) M.Tf hM.hTf
    M.par ℓ M.t₀
    (fun s h1 h2 => hM.hpar s h1 h2) (fun s h1 h2 => hM.he s h1 h2) (fun s h1 h2 => hM.heT s h1 h2)
    (fun s h1 h2 => hM.hchain s h1 h2)
    M.word (WtE.den w) σ a hM.ha (fun _ _ => True)).mono (fun _ hp => hp) (fun _ _ hp => hp)
    le_rfl le_rfl le_rfl).bind' fun rs => ?_
  have heO : eOod2T M.L (2 ^ 64) (jl n' M.A' M.L.d') < 1 := hTO ▸ hM.heO
  have heOT : eOod2T M.L (2 ^ 64) (jl n' M.A' M.L.d') ≤ εmax := hTO ▸ hM.heOT
  refine ((tailSpecJ2_4ary M.L M.ht M.wd M.i M.TQ M.TLam hM.hTQ hM.hTLam (M.vals rs)
    (fun _ => True)
    (fun cs => foldsQ M.L.dom ℓ rs (M.word cs)) V.word
    (WtE.den (wFolds WtE ℓ rs w)) (fun hi => hM.hWH w hw rs hi)
    (foldsC ℓ rs σ) (aOut (fun s => (M.par s).A) a M.t₀ ℓ) M.A'
    (fun _ _ => True)
    (fun cs c hl _ => ⟨by rw [hM.hstab cs c hl], rfl, trivial⟩)
    (fun h hl _ ps rows hans hi => hM.hread rs h hl ps rows hans hi)
    hM.hgap heO heOT hM.heP hM.hePT hM.heL hM.heLT).mono
    (fun _ hp => ⟨hp.1, trivial, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ => pulls_true M.L.dom _ _ _ _ _ _ _ (fun _ => trivial) U⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun o => ?_
  have hw' := hM.hglue w hw rs o
  refine (finSpecS (I := chalE2T) (WI := WtE) V.Fv V.Tf V.Tq V.i ℓ' V.t₀ hV.hTf hV.hTq
    V.par hV.hpar hV.he hV.heT hV.hchain V.fv V.chk V.word hV.hread
    (M.wGlue (wFolds WtE ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) M.A' hV.ha
    (fun rs' s => hV.hchk _ _ hw' rs' s) hV.heF hV.heFT).mono
    (fun _ hp => by
      obtain ⟨⟨hl, -⟩, hT⟩ := hp
      refine ⟨by rw [hl, hM.hi'], ?_⟩
      rw [hM.den_wGlue w hw rs o, hM.hdom', hM.hd']
      exact hT.mono le_rfl le_rfl fun _ _ _ => trivial)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

/-! ### 1d. Deployed `Static-449` `Leaf4` (`L0 = 768 B Tree96`) & `Pure4` (`L0 = 784 B 98-lane`) 64-bit `K` Ladders -/

/-- Level-0 mid ladder for `Static-449` `Leaf4` (`M = 21, ht = [22, 20], q = [27, 20], gQ = [21, 20]`,
full 64-bit `K`, `L0 = 96 u64 = 768 B` exact `TreeOkG 18` 96-lane mask `lane4KTree96`, `L1 = 512 B`). -/
noncomputable def midLeaf4_t8 : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 5 :=
  mid4K lane4KTree96 (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64
    whir4_leaf_static449.levels 13 7 22 9 5 20 5 27 5 (24137 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Level-1 final ladder for `Static-449` `Leaf4` & `Pure4` (`κ₁ = 9`, `fold₁ = 5`, `ht₁ = 20`, `q₁ = 20`,
`L1 = 32 E2 = 64 u64 = 512 B`, terminal 9-round sumcheck `chkE 2 9` matching `finGen4`!). -/
noncomputable def finLeaf4_t8 : FinLvS E2 WtE (2 ^ 20) 5 :=
  fin4K (2 ^ 48) (2 ^ 44) foldNeedInner4
    whir4_leaf_static449.levels 9 5 20 3 20 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

noncomputable def ladLeaf4_t8 : LadS E2 WtE (2 ^ 22) 7 :=
  .mid midLeaf4_t8 (.fin finLeaf4_t8)

private theorem ladLeaf4_t8_ok_of {p : LogCapProfile} (hpL : p.ledgerOK = true)
    (h1895 : 1895 ≤ p.epsIBNum) :
    LadOKS p.εIB_enn ladLeaf4_t8 (264080 - 7) := by
  have hcheck0 : levelCheckB whir4_leaf_static449.levels 0 foldNeedInner4 = true := by decide +kernel
  have hcheck1 : levelCheckB whir4_leaf_static449.levels 1 foldNeedInner4 = true := by decide +kernel
  have hadmF : 2048 * foldNeedInner4 * 2 ^ 48 ≤ p.epsIBNum * 2 ^ 64 :=
    (show 2048 * foldNeedInner4 * 2 ^ 48 ≤ 1895 * 2 ^ 64 by decide).trans (Nat.mul_le_mul_right _ h1895)
  have hgap1 : 2 ^ 20 * (2 ^ 9 - 1 + 5) < (24137 - 5) * (24137 - 5) := by decide
  have hood0 : 2048 * (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) *
      (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
      p.epsIBNum * 2 ^ 192 :=
    (show 2048 * (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) *
        (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
        1895 * 2 ^ 192 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hq0 : 2048 * 2 ^ 43 * (((lvOf whir4_leaf_static449.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 22) ^ 27 :=
    (show 2048 * 2 ^ 43 * (((lvOf whir4_leaf_static449.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 22) ^ 27 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hq1 : 2048 * 2 ^ 44 * (((lvOf whir4_leaf_static449.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 20) ^ 20 :=
    (show 2048 * 2 ^ 44 * (((lvOf whir4_leaf_static449.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 20) ^ 20 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hlam0 : 2048 * ((27 + 2) * jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 48 ≤
      p.epsIBNum * 2 ^ 64 :=
    (show 2048 * ((27 + 2) * jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 48 ≤
        1895 * 2 ^ 64 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hm0 : MidOKS p.εIB_enn midLeaf4_t8 (264080 - 7) 1 (domE 20 (by norm_num))
      (2 ^ 9 - 1 + 5) (wokE 9 5) :=
    midOKS_4K hpL lane4KTree96 (by decide) le_rfl (by decide) (by decide) 13 7 22 9 5 20 5 27 5 (24137 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcheck0 hadmF (by decide) (by decide) (by decide) hgap1 hood0 hq0 hlam0
  have hf1 : FinOKS p.εIB_enn finLeaf4_t8 (24137 - 5) :=
    finOKS_4K hpL ((show 1024 ≤ 1895 by decide).trans h1895) (by decide) (by decide) 9 5 20 3 20 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hcheck1 hadmF (by decide) (by decide) (by decide) hq1
  exact ⟨hm0, hf1⟩

theorem ladLeaf4_t8_ok_96  : LadOKS profile4_96.εIB_enn  ladLeaf4_t8 (264080 - 7) :=
  ladLeaf4_t8_ok_of profile4_96_ledger_ok (by decide)
theorem ladLeaf4_t8_ok_120 : LadOKS profile4_120.εIB_enn ladLeaf4_t8 (264080 - 7) :=
  ladLeaf4_t8_ok_of profile4_120_ledger_ok (by decide)

/-- Level-0 mid ladder for `Static-449` 2-child `Pure4` (`M = 21, ht = [22, 20], q = [27, 20], gQ = [21, 20]`,
full 64-bit `K`, `L0 = 98 u64 = 784 B` contiguous `lane4KContig 98`, `L1 = 512 B`). -/
noncomputable def midPure4_t7 : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 5 :=
  mid4K (lane4KContig 98) (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64
    whir4_pure_static449.levels 13 7 22 9 5 20 5 27 5 (24137 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def ladPure4_t7 : LadS E2 WtE (2 ^ 22) 7 :=
  .mid midPure4_t7 (.fin finLeaf4_t8)

private theorem ladPure4_t7_ok_of {p : LogCapProfile} (hpL : p.ledgerOK = true)
    (h1895 : 1895 ≤ p.epsIBNum) :
    LadOKS p.εIB_enn ladPure4_t7 (264080 - 7) := by
  have hcheck0 : levelCheckB whir4_pure_static449.levels 0 foldNeedInner4 = true := by decide +kernel
  have hcheck1 : levelCheckB whir4_pure_static449.levels 1 foldNeedInner4 = true := by decide +kernel
  have hadmF : 2048 * foldNeedInner4 * 2 ^ 48 ≤ p.epsIBNum * 2 ^ 64 :=
    (show 2048 * foldNeedInner4 * 2 ^ 48 ≤ 1895 * 2 ^ 64 by decide).trans (Nat.mul_le_mul_right _ h1895)
  have hgap1 : 2 ^ 20 * (2 ^ 9 - 1 + 5) < (24137 - 5) * (24137 - 5) := by decide
  have hood0 : 2048 * (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) *
      (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
      p.epsIBNum * 2 ^ 192 :=
    (show 2048 * (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) *
        (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
        1895 * 2 ^ 192 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hq0 : 2048 * 2 ^ 43 * (((lvOf whir4_pure_static449.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 22) ^ 27 :=
    (show 2048 * 2 ^ 43 * (((lvOf whir4_pure_static449.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 22) ^ 27 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hq1 : 2048 * 2 ^ 44 * (((lvOf whir4_pure_static449.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 20) ^ 20 :=
    (show 2048 * 2 ^ 44 * (((lvOf whir4_pure_static449.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 20) ^ 20 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hlam0 : 2048 * ((27 + 2) * jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 48 ≤
      p.epsIBNum * 2 ^ 64 :=
    (show 2048 * ((27 + 2) * jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 48 ≤
        1895 * 2 ^ 64 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hm0 : MidOKS p.εIB_enn midPure4_t7 (264080 - 7) 1 (domE 20 (by norm_num))
      (2 ^ 9 - 1 + 5) (wokE 9 5) :=
    midOKS_4K hpL (lane4KContig 98) (by decide) le_rfl (by decide) (by decide) 13 7 22 9 5 20 5 27 5 (24137 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcheck0 hadmF (by decide) (by decide) (by decide) hgap1 hood0 hq0 hlam0
  have hf1 : FinOKS p.εIB_enn finLeaf4_t8 (24137 - 5) :=
    finOKS_4K hpL ((show 1024 ≤ 1895 by decide).trans h1895) (by decide) (by decide) 9 5 20 3 20 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hcheck1 hadmF (by decide) (by decide) (by decide) hq1
  exact ⟨hm0, hf1⟩

theorem ladPure4_t7_ok_96  : LadOKS profile4_96.εIB_enn  ladPure4_t7 (264080 - 7) :=
  ladPure4_t7_ok_of profile4_96_ledger_ok (by decide)
theorem ladPure4_t7_ok_120 : LadOKS profile4_120.εIB_enn ladPure4_t7 (264080 - 7) :=
  ladPure4_t7_ok_of profile4_120_ledger_ok (by decide)

/-- Deployed 4-ary 2-level WHIR doom soundness (`lad4Spec`) for BOTH `Leaf4` (`Tree96`) and `Pure4` (`98`-lane)
at BOTH `logCap = 2^96` and `logCap = 2^120`! -/
theorem lad4Spec_deployed_all :
    (∀ w, midLeaf4_t8.WOK w → ∀ σ, Nonempty (Spec (lad4P midLeaf4_t8 finLeaf4_t8 w σ)
      (fun h => (commits h).length = 1 ∧
        TViol midLeaf4_t8.L.dom (midLeaf4_t8.word (commits h)) (WtE.den w) σ (264080 - 7) midLeaf4_t8.L.d (fun _ => True))
      (fun b _ => b = false) profile4_96.εIB_enn 0 0)) ∧
    (∀ w, midLeaf4_t8.WOK w → ∀ σ, Nonempty (Spec (lad4P midLeaf4_t8 finLeaf4_t8 w σ)
      (fun h => (commits h).length = 1 ∧
        TViol midLeaf4_t8.L.dom (midLeaf4_t8.word (commits h)) (WtE.den w) σ (264080 - 7) midLeaf4_t8.L.d (fun _ => True))
      (fun b _ => b = false) profile4_120.εIB_enn 0 0)) ∧
    (∀ w, midPure4_t7.WOK w → ∀ σ, Nonempty (Spec (lad4P midPure4_t7 finLeaf4_t8 w σ)
      (fun h => (commits h).length = 1 ∧
        TViol midPure4_t7.L.dom (midPure4_t7.word (commits h)) (WtE.den w) σ (264080 - 7) midPure4_t7.L.d (fun _ => True))
      (fun b _ => b = false) profile4_96.εIB_enn 0 0)) ∧
    (∀ w, midPure4_t7.WOK w → ∀ σ, Nonempty (Spec (lad4P midPure4_t7 finLeaf4_t8 w σ)
      (fun h => (commits h).length = 1 ∧
        TViol midPure4_t7.L.dom (midPure4_t7.word (commits h)) (WtE.den w) σ (264080 - 7) midPure4_t7.L.d (fun _ => True))
      (fun b _ => b = false) profile4_120.εIB_enn 0 0)) :=
  ⟨fun w hw σ => ⟨lad4Spec midLeaf4_t8 finLeaf4_t8 (264080 - 7) ladLeaf4_t8_ok_96.1 ladLeaf4_t8_ok_96.2 rfl w hw σ⟩,
   fun w hw σ => ⟨lad4Spec midLeaf4_t8 finLeaf4_t8 (264080 - 7) ladLeaf4_t8_ok_120.1 ladLeaf4_t8_ok_120.2 rfl w hw σ⟩,
   fun w hw σ => ⟨lad4Spec midPure4_t7 finLeaf4_t8 (264080 - 7) ladPure4_t7_ok_96.1 ladPure4_t7_ok_96.2 rfl w hw σ⟩,
   fun w hw σ => ⟨lad4Spec midPure4_t7 finLeaf4_t8 (264080 - 7) ladPure4_t7_ok_120.1 ladPure4_t7_ok_120.2 rfl w hw σ⟩⟩

/-- Unconditional 2-level WHIR opening specifications (`ladSpecUS`) for BOTH `b ∈ {0, 1}` and `b = 2`
at BOTH `logCap = 2^96` and `logCap = 2^120`. -/
theorem uncondSpec_inner4_all :
    (∀ w σ N, Nonempty (Spec (ladPS WtE chalE2T ladInner4_2220 w σ)
      (fun h => (commits h).length = ladInner4_2220.i + 1 ∧ h.length = N)
      (fun b h => b = true → OpenSemS WtE chalE2T ladInner4_2220 w σ (372940 - 7) (commits h) (List.drop N h))
      profile4_96.εIB_enn 0 0)) ∧
    (∀ w σ N, Nonempty (Spec (ladPS WtE chalE2T ladInner4_2220 w σ)
      (fun h => (commits h).length = ladInner4_2220.i + 1 ∧ h.length = N)
      (fun b h => b = true → OpenSemS WtE chalE2T ladInner4_2220 w σ (372940 - 7) (commits h) (List.drop N h))
      profile4_120.εIB_enn 0 0)) ∧
    (∀ w σ N, Nonempty (Spec (ladPS WtE chalE2T ladInner4_2220_pure w σ)
      (fun h => (commits h).length = ladInner4_2220_pure.i + 1 ∧ h.length = N)
      (fun b h => b = true → OpenSemS WtE chalE2T ladInner4_2220_pure w σ (264227 - 6) (commits h) (List.drop N h))
      profile4_96.εIB_enn 0 0)) ∧
    (∀ w σ N, Nonempty (Spec (ladPS WtE chalE2T ladInner4_2220_pure w σ)
      (fun h => (commits h).length = ladInner4_2220_pure.i + 1 ∧ h.length = N)
      (fun b h => b = true → OpenSemS WtE chalE2T ladInner4_2220_pure w σ (264227 - 6) (commits h) (List.drop N h))
      profile4_120.εIB_enn 0 0)) :=
  ⟨fun w σ N => ⟨ladSpecUS (I := chalE2T) ladInner4_2220 (372940 - 7) ladInner4_2220_ok_96 w σ N⟩,
   fun w σ N => ⟨ladSpecUS (I := chalE2T) ladInner4_2220 (372940 - 7) ladInner4_2220_ok_120 w σ N⟩,
   fun w σ N => ⟨ladSpecUS (I := chalE2T) ladInner4_2220_pure (264227 - 6) ladInner4_2220_pure_ok_96 w σ N⟩,
   fun w σ N => ⟨ladSpecUS (I := chalE2T) ladInner4_2220_pure (264227 - 6) ladInner4_2220_pure_ok_120 w σ N⟩⟩

/-! ## 2. Executable 3-Mode 4-ary `lv = 6` Verifier `VInner4Fast` & Exact Query Bound (`<= 1,440 <= qVlvm`) -/

/-- Transcript entry of the 4-ary chunked-cap driver. -/
inductive NV4
  | rd (o w : ℕ)
  | draw (a : Digest)
  | cap4 (i co ht leafB : ℕ)
  | rows4 (i : ℕ) (ps : List ℕ) (leafB : ℕ) (os : List ℕ)

/-- Driver state of the 4-ary chunked-cap verifier. -/
structure NS4 where
  off  : ℕ
  buf  : ByteArray
  st   : Digest
  caps : List (ℕ × ℕ × ℕ × ℕ) -- (offset, ht, lv, leafB)
  ps   : List ℕ
  acc  : List NV4

abbrev NStep4 : Type := NS4 → (NS4 → OProg Bool) → OProg Bool

/-- Absorb `rem` sequential `512 B` (`16`-root) cap chunks via `capChunkQuery4` (`544 B` each),
updating `st` on each chunk and leaving `buf = ByteArray.empty`. -/
def absorbCapChunks4 (π : ByteArray) : ℕ → Digest → ℕ → (Digest → ℕ → OProg Bool) → OProg Bool
  | 0, st, off, k => k st off
  | rem + 1, st, off, k =>
    let chunkB := 32 * capChunkRoots4
    if π.size < off + chunkB then .ret false else
    .query (capChunkQuery4 st (π.extract off (off + chunkB))) fun a =>
      absorbCapChunks4 π rem a (off + chunkB) k

theorem absorbCapChunks4_queries_le (H : ByteArray → Digest) (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool) (B : ℕ),
      (∀ st' off', ((k st' off').queries H).length ≤ B) →
      ((absorbCapChunks4 π rem st off k).queries H).length ≤ rem + B
  | 0, st, off, k, B, hk => by simpa [absorbCapChunks4] using hk st off
  | rem + 1, st, off, k, B, hk => by
    unfold absorbCapChunks4
    dsimp only
    split
    · simp [OProg.queries]
    · simp only [OProg.queries, List.length_cons]
      have ih := absorbCapChunks4_queries_le H π rem
        (H (capChunkQuery4 st (π.extract off (off + 32 * capChunkRoots4))))
        (off + 32 * capChunkRoots4) k B hk
      omega

/-- Continuation draws for `Lev4` positions (clamped to `l.nOpen` positions). -/
def cnts4 (l : Lev4) : List ℕ :=
  (List.range l.draws).map fun j => min l.per (l.nOpen - j * l.per)

theorem cnts4_length (l : Lev4) : (cnts4 l).length = l.draws := by simp [cnts4]

def posRest4 (π : ByteArray) (ht : ℕ) : List ℕ → NStep4
  | [], ns, k => k ns
  | c :: cs, ns, k =>
    if 32 + ns.buf.size ≤ queryCap then
      .query (Lvm.digestBytes ns.st ++ ns.buf) fun a =>
        let N := Lvm.answerBits a
        posRest4 π ht cs { ns with st := a, buf := ByteArray.empty, ps := addPs ht c ns.ps N, acc := .draw a :: ns.acc } k
    else .ret false

theorem posRest4_queries_le (H : ByteArray → Digest) (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool) (B : ℕ),
      (∀ ns', ((k ns').queries H).length ≤ B) →
      ((posRest4 π ht cs ns k).queries H).length ≤ cs.length + B
  | [], ns, k, B, hk => by simpa [posRest4] using hk ns
  | c :: cs, ns, k, B, hk => by
    unfold posRest4
    split
    · simp only [OProg.queries, List.length_cons]
      have ih := posRest4_queries_le H π ht cs
        { ns with st := H (Lvm.digestBytes ns.st ++ ns.buf), buf := ByteArray.empty,
                  ps := addPs ht c ns.ps (Lvm.answerBits (H (Lvm.digestBytes ns.st ++ ns.buf))),
                  acc := .draw (H (Lvm.digestBytes ns.st ++ ns.buf)) :: ns.acc } k B hk
      omega
    · simp [OProg.queries]

/-- Repeat `f` `m` times sequentially on `NStep4`. -/
def repStep4 (f : NStep4) : ℕ → NStep4
  | 0, ns, k => k ns
  | m + 1, ns, k => f ns fun ns' => repStep4 f m ns' k

theorem repStep4_queries_le (H : ByteArray → Digest) (f : NStep4) (q : ℕ)
    (hf : ∀ ns k B, (∀ ns', ((k ns').queries H).length ≤ B) → ((f ns k).queries H).length ≤ q + B) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool) (B : ℕ),
      (∀ ns', ((k ns').queries H).length ≤ B) →
      ((repStep4 f m ns k).queries H).length ≤ m * q + B
  | 0, ns, k, B, hk => by simpa [repStep4] using hk ns
  | m + 1, ns, k, B, hk => by
    unfold repStep4
    have h1 := hf ns (fun ns' => repStep4 f m ns' k) (m * q + B)
      (fun ns' => repStep4_queries_le H f q hf m ns' k B hk)
    rw [Nat.succ_mul]; omega

/-- Single-read step (`w` bytes). -/
def rdStep4 (π : ByteArray) (w : ℕ) : NStep4 := fun ns k =>
  if π.size - ns.off < w then .ret false else
  k { ns with off := ns.off + w, buf := ns.buf ++ π.extract ns.off (ns.off + w), acc := .rd ns.off w :: ns.acc }

/-- Single-draw step (`chk` PoW test + `upd` position updater). -/
def drawStep4 (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) : NStep4 := fun ns k =>
  if 32 + ns.buf.size ≤ queryCap then
    .query (Lvm.digestBytes ns.st ++ ns.buf) fun a =>
      let N := Lvm.answerBits a
      if chk N then k { ns with st := a, buf := ByteArray.empty, ps := upd ns.ps N, acc := .draw a :: ns.acc }
      else .ret false
  else .ret false

theorem rdStep4_queries_le (H : ByteArray → Digest) (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (B : ℕ) (hk : ∀ ns', ((k ns').queries H).length ≤ B) :
    ((rdStep4 π w ns k).queries H).length ≤ 0 + B := by
  unfold rdStep4; split
  · simp [OProg.queries]
  · simpa using hk _

theorem drawStep4_queries_le (H : ByteArray → Digest) (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ)
    (ns : NS4) (k : NS4 → OProg Bool) (B : ℕ) (hk : ∀ ns', ((k ns').queries H).length ≤ B) :
    ((drawStep4 chk upd ns k).queries H).length ≤ 1 + B := by
  unfold drawStep4; split
  · simp only [OProg.queries, List.length_cons]
    split
    · have h := hk { ns with st := H (Lvm.digestBytes ns.st ++ ns.buf), buf := ByteArray.empty,
                             ps := upd ns.ps (Lvm.answerBits (H (Lvm.digestBytes ns.st ++ ns.buf))),
                             acc := .draw (H (Lvm.digestBytes ns.st ++ ns.buf)) :: ns.acc }
      omega
    · simp [OProg.queries]
  · simp [OProg.queries]

/-- Execute one 4-ary schedule item (`Item4`) over proof bytes `π` and level table `L`. -/
def stepItem4 (π : ByteArray) (L : List Lev4) : Item4 → NStep4
  | .E m => repStep4 (rdStep4 π 16) m
  | .K m => repStep4 (rdStep4 π 8) m
  | .cap4 i => fun ns k =>
    let l := L.getD i default
    if ns.buf.size ≠ 0 ∨ l.lv ≠ capLog4 then .ret false else
    let co := ns.off
    absorbCapChunks4 π capChunkCount4 ns.st ns.off fun st' off' =>
      k { ns with off := off', st := st', buf := ByteArray.empty,
                  caps := ns.caps ++ [(co, l.ht, l.lv, l.leafB)],
                  acc := .cap4 i co l.ht l.leafB :: ns.acc }
  | .G g => fun ns k => rdStep4 π 8 ns fun ns' => drawStep4 (pw g) keepPs ns' k
  | .D m => repStep4 (drawStep4 tt keepPs) m
  | .B => drawStep4 tt keepPs
  | .pos i g => fun ns k =>
    let l := L.getD i default
    let cs := cnts4 l
    rdStep4 π 8 { ns with ps := [] } fun ns' =>
      drawStep4 (pw g) (addPs l.ht (cs.headD 0)) ns' fun ns'' =>
        posRest4 π l.ht cs.tail ns'' k
  | .open4 i => fun ns k =>
    let l := L.getD i default
    match ns.caps[i]? with
    | none => .ret false
    | some (co, ht, lv, lb) =>
      if ns.ps.length ≤ l.nOpen ∧ ht = l.ht ∧ lv = l.lv ∧ lb = l.leafB then
        openN4W π co ht lv lb ns.ps ns.off fun off' os =>
          k { ns with off := off', acc := .rows4 i ns.ps lb os :: ns.acc }
      else .ret false

/-- Walk a full 4-ary schedule `List Item4`. -/
def walk4 (π : ByteArray) (L : List Lev4) : List Item4 → NStep4
  | [], ns, k => k ns
  | it :: r, ns, k => stepItem4 π L it ns fun ns' => walk4 π L r ns' k

theorem queries_stepItem4_le (H : ByteArray → Digest) (π : ByteArray) (L : List Lev4) (it : Item4)
    (ns : NS4) (k : NS4 → OProg Bool) (B : ℕ) (hk : ∀ ns', ((k ns').queries H).length ≤ B) :
    ((stepItem4 π L it ns k).queries H).length ≤ Shape4.queriesI4 L it + B := by
  cases it with
  | E m =>
    simpa [stepItem4, Shape4.queriesI4] using
      repStep4_queries_le H (rdStep4 π 16) 0 (rdStep4_queries_le H π 16) m ns k B hk
  | K m =>
    simpa [stepItem4, Shape4.queriesI4] using
      repStep4_queries_le H (rdStep4 π 8) 0 (rdStep4_queries_le H π 8) m ns k B hk
  | cap4 i =>
    simp only [stepItem4, Shape4.queriesI4]
    split
    · simp [OProg.queries]
    · exact absorbCapChunks4_queries_le H π capChunkCount4 ns.st ns.off _ B (fun _ _ => hk _)
  | G g =>
    simp only [stepItem4, Shape4.queriesI4]
    have h1 := rdStep4_queries_le H π 8 ns (fun ns' => drawStep4 (pw g) keepPs ns' k) (1 + B)
      (fun ns' => drawStep4_queries_le H (pw g) keepPs ns' k B hk)
    omega
  | D m =>
    simpa [stepItem4, Shape4.queriesI4] using
      repStep4_queries_le H (drawStep4 tt keepPs) 1 (drawStep4_queries_le H tt keepPs) m ns k B hk
  | B =>
    simpa [stepItem4, Shape4.queriesI4] using drawStep4_queries_le H tt keepPs ns k B hk
  | pos i g =>
    simp only [stepItem4, Shape4.queriesI4]
    set l := L.getD i default
    have hlen : 1 + (cnts4 l).tail.length = l.draws := by
      have hpos : 0 < l.draws := by unfold Lev4.draws; omega
      have hcl : (cnts4 l).length = l.draws := cnts4_length l
      cases h : cnts4 l with
      | nil => simp [h] at hcl; omega
      | cons hd tl => simp [h] at hcl; simp; omega
    have h1 := rdStep4_queries_le H π 8 { ns with ps := [] }
      (fun ns' => drawStep4 (pw g) (addPs l.ht ((cnts4 l).headD 0)) ns'
        (fun ns'' => posRest4 π l.ht (cnts4 l).tail ns'' k))
      (1 + ((cnts4 l).tail.length + B))
      (fun ns' => drawStep4_queries_le H (pw g) _ ns' _ _
        (fun ns'' => posRest4_queries_le H π l.ht (cnts4 l).tail ns'' k B hk))
    omega
  | open4 i =>
    simp only [stepItem4, Shape4.queriesI4]
    split
    · simp [OProg.queries]
    · split
      · rename_i _ co ht lv lb _ hok
        obtain ⟨hps, rfl, rfl, rfl⟩ := hok
        set l := L.getD i default
        have h1 := openN4W_queries_le H π co l.ht l.lv l.leafB ns.ps ns.off
          (fun off' os => k { ns with off := off', acc := .rows4 i ns.ps l.leafB os :: ns.acc }) B
          (fun off' os => hk { ns with off := off', acc := .rows4 i ns.ps l.leafB os :: ns.acc })
        have hmul : ns.ps.length * (1 + (l.ht - l.lv) / 2) ≤ l.nOpen * (1 + l.path4) :=
          Nat.mul_le_mul_right _ hps
        omega
      · simp [OProg.queries]

theorem queries_walk4_le (H : ByteArray → Digest) (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool) (B : ℕ),
      (∀ ns', ((k ns').queries H).length ≤ B) →
      ((walk4 π L s ns k).queries H).length ≤ (s.map (Shape4.queriesI4 L)).sum + B
  | [], ns, k, B, hk => by simpa [walk4] using hk ns
  | it :: r, ns, k, B, hk => by
    simp only [walk4, List.map_cons, List.sum_cons]
    have h1 := queries_stepItem4_le H π L it ns (fun ns' => walk4 π L r ns' k)
      ((r.map (Shape4.queriesI4 L)).sum + B) (fun ns' => queries_walk4_le H π L r ns' k B hk)
    omega

/-- **Executable 3-mode 4-ary `lv = 6` word-aligned (`128 B`) `Static-449` verifier `VInner4Fast`**
(`b = 0` `Leaf4` leaf with `hdrLen4 43 = 824 B`; `b = 1` `Pure4` Step-2 `Leaf4+Leaf4` binary node and
`b = 2` `Pure4` Steps-3..15 `Pure4+Leaf4` binary node, both with `hdrLen4 44 = 840 B` and `schedPure4_t7`).
Checks header (`hdrOkWith4`), asks `q0Inner4` and seed `a₀ ‖ HDR`, dispatches on mode `b`, runs the
word-aligned 4-ary chunked-cap schedule walk, and invokes decision `F`. -/
def VInner4Fast (F : ByteArray → List NV4 → Bool) (vk c : Digest) (π : Proof) : OProg Bool :=
  if π.size < 16 then .ret false else
  let b := Lvm.u64At π 8
  let hlen := if b == 0 then hdrLen4 43 else hdrLen4 44
  if π.size < hlen then .ret false else
  let hdr := π.extract 0 hlen
  if !hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c hdr then .ret false else
  .query ⟨q0Inner4.toArray⟩ fun a₀ =>
    .query (Lvm.digestBytes a₀ ++ hdr) fun st₀ =>
      let ns0 : NS4 := ⟨hlen, ByteArray.empty, st₀, [], [], []⟩
      let fin : NS4 → OProg Bool := fun ns => .ret (F π ns.acc && decide (π.size ≤ ns.off))
      if b == 0 then
        walk4 π PLeaf4_t8.levels schedLeaf4_t8 ns0 fin
      else if b == 1 || b == 2 then
        walk4 π levsPure4_t7 schedPure4_t7 ns0 fin
      else .ret false

/-- Exact query budget of `VInner4Fast` across all 3 `Static-449` modes: at most `1,226 <= 1,440` oracle queries. -/
theorem VInner4Fast_queries_le (F : ByteArray → List NV4 → Bool) (H : ByteArray → Digest)
    (vk c : Digest) (π : Proof) :
    ((VInner4Fast F vk c π).queries H).length ≤ 1440 := by
  unfold VInner4Fast
  dsimp only
  by_cases h16 : π.size < 16
  · simp [h16, OProg.queries]
  · simp only [h16, ↓reduceIte]
    set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
    by_cases hsz : π.size < hlen
    · simp [hsz, OProg.queries]
    · simp only [hsz, ↓reduceIte]
      cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
      · simp [OProg.queries]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OProg.queries, List.length_cons]
        have h0 : (schedLeaf4_t8.map (Shape4.queriesI4 PLeaf4_t8.levels)).sum = 1224 := by
          decide +kernel
        have h2 : (schedPure4_t7.map (Shape4.queriesI4 levsPure4_t7)).sum = 884 := by
          decide +kernel
        let st₀ := H (Lvm.digestBytes (H ⟨q0Inner4.toArray⟩) ++ π.extract 0 hlen)
        let ns0 : NS4 := ⟨hlen, ByteArray.empty, st₀, [], [], []⟩
        let fin : NS4 → OProg Bool := fun ns => .ret (F π ns.acc && decide (π.size ≤ ns.off))
        by_cases hb0 : (Lvm.u64At π 8 == 0) = true
        · simp only [ite_eq_left hb0]
          have hq := queries_walk4_le H π PLeaf4_t8.levels schedLeaf4_t8 ns0 fin 0
            (fun _ => by simp [fin, OProg.queries])
          dsimp only [ns0, fin, st₀] at hq
          omega
        · simp only [ite_eq_right hb0]
          by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
          · simp only [ite_eq_left hb12]
            have hq := queries_walk4_le H π levsPure4_t7 schedPure4_t7 ns0 fin 0
              (fun _ => by simp [fin, OProg.queries])
            dsimp only [ns0, fin, st₀] at hq
            omega
          · have hnb : ¬(Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) := by
              simpa [Bool.or_eq_true, beq_iff_eq] using hb12
            simp [hnb, OProg.queries]

/-- `VInner4Fast` stays more than `11x` below the contract verifier query cap `qVlvm = 16,384`. -/
theorem VInner4Fast_queries_le_qVlvm (F : ByteArray → List NV4 → Bool) (H : ByteArray → Digest)
    (vk c : Digest) (π : Proof) :
    ((VInner4Fast F vk c π).queries H).length ≤ Lvm.T.qVlvm :=
  (VInner4Fast_queries_le F H vk c π).trans (by unfold Lvm.T.qVlvm; decide)

/-! ## 3. Knowledge soundness `ks_inner4` (`2^96` & `2^120`) via `FullBad4` + `RecursionFast.KState.ks` -/

/-- Interactive-soundness interface for `VInner4Fast` on collision-free 4-ary `lv = 6` logs (`¬ FullBad4 L`):
an interactive potential `μI` (supplied by `ladInner4_2220_ok`, `ladInner4_2220_pure_ok`, GKR/typed phases,
and `climbN4_runLog_binds`) with per-query drift `εI` whose sub-1 logs make every accepted proof extractable. -/
structure Inner4InteractiveBound (R : Digest → Wit → Prop) (F : ByteArray → List NV4 → Bool)
    (E : Digest → Proof → Log → Option Wit) (vk : Digest) (εI : ℝ≥0) where
  μI    : Log → ℝ≥0
  empty : μI [] = 0
  step  : ∀ L q, L.length < logCap → ¬ FullBad4 L → μI L < 1 → q ∉ L.map Prod.fst →
    ∑ a : Digest, μI (L ++ [(q, a)]) ≤ (μI L + εI) * 2 ^ 256
  final : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
    (VInner4Fast F vk c π).runLog L = some true → ∃ w, E c π L = some w ∧ R c w

open Classical in
/-- Combined knowledge state merging interactive escape `μI` and 4-ary `lv = 6` `FullBad4` hash collisions. -/
noncomputable def kstateInner4 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (B : Inner4InteractiveBound R F E vk εI) :
    KState R (VInner4Fast F vk) E (εI + (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256) where
  μ L := if FullBad4 L then 1 else B.μI L
  empty := by simp [not_fullBad4_nil, B.empty]
  step L q hlen hlt hfresh := by
    have hnb : ¬ FullBad4 L := fun hb => by simp [hb] at hlt
    have hμ : B.μI L < 1 := by simpa [hnb] using hlt
    have hsplit : ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then (1 : ℝ≥0) else B.μI (L ++ [(q, a)])) ≤
        ∑ a : Digest, ((if FullBad4 (L ++ [(q, a)]) then (1 : ℝ≥0) else 0) + B.μI (L ++ [(q, a)])) :=
      Finset.sum_le_sum fun a _ => by split_ifs <;> simp
    have hbadSum : (∑ a : Digest, if FullBad4 (L ++ [(q, a)]) then (1 : ℝ≥0) else 0) ≤
        (fullBadCount4 logCap : ℝ≥0) := by
      rw [Finset.sum_boole]
      exact_mod_cast full_bad4_step_frac hnb hfresh hlen
    have hI := B.step L q hlen hnb hμ hfresh
    have h256 : ((2 : ℝ≥0) ^ 256) ≠ 0 := by positivity
    calc ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then (1 : ℝ≥0) else B.μI (L ++ [(q, a)]))
        ≤ (∑ a : Digest, if FullBad4 (L ++ [(q, a)]) then (1 : ℝ≥0) else 0) +
            ∑ a : Digest, B.μI (L ++ [(q, a)]) := by
              rw [← Finset.sum_add_distrib]; exact hsplit
      _ ≤ (fullBadCount4 logCap : ℝ≥0) + (B.μI L + εI) * 2 ^ 256 := add_le_add hbadSum hI
      _ = ((if FullBad4 L then 1 else B.μI L) + (εI + (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256)) * 2 ^ 256 := by
            simp only [hnb, ↓reduceIte]
            rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ h256]
            ring
  final L c π hlen hlt hacc := by
    have hnb : ¬ FullBad4 L := fun hb => by simp [hb] at hlt
    have hμ : B.μI L < 1 := by simpa [hnb] using hlt
    exact B.final L c π hlen hnb hμ hacc

/-- **Knowledge soundness of `VInner4Fast` at `logCap <= 2^96`**: any interactive bound
`εI <= (2046 + 1) * 2^-139` yields `KS R (VInner4Fast F vk) E errorCap 1440` (`errorCap = 2^-128`). -/
theorem ks_inner4_96 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 96)
    (hε : εI ≤ ((epsIBNum4_96 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R F E vk εI) :
    KS R (VInner4Fast F vk) E errorCap 1440 := by
  have hbad : (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
    have h1 : (fullBadCount4 logCap : ℝ≥0) ≤ fullBadCount4 (2 ^ 96) := by
      unfold fullBadCount4; exact_mod_cast Nat.mul_le_mul_left _ hcap
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans full_bad4_div_le_96
  have htot : εI + (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256 ≤ errorCap := by
    unfold errorCap
    calc εI + (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256
        ≤ ((epsIBNum4_96 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
            (fullBadUnits4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := add_le_add hε hbad
      _ = (epsIBNum4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
            (fullBadUnits4_96 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
            (1 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by push_cast; ring
      _ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := ledger_total4_96
  exact ((kstateInner4 B).mono htot).ks (VInner4Fast_queries_le F · vk)

/-- **Knowledge soundness of `VInner4Fast` at `logCap <= 2^120`**: any interactive bound
`εI <= (1895 + 1) * 2^-139` yields `KS R (VInner4Fast F vk) E errorCap 1440` (`errorCap = 2^-128`). -/
theorem ks_inner4_120 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 120)
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R F E vk εI) :
    KS R (VInner4Fast F vk) E errorCap 1440 := by
  have hbad : (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256 ≤ (fullBadUnits4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
    have h1 : (fullBadCount4 logCap : ℝ≥0) ≤ fullBadCount4 (2 ^ 120) := by
      unfold fullBadCount4; exact_mod_cast Nat.mul_le_mul_left _ hcap
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans full_bad4_div_le_120
  have htot : εI + (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256 ≤ errorCap := by
    unfold errorCap
    calc εI + (fullBadCount4 logCap : ℝ≥0) / 2 ^ 256
        ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
            (fullBadUnits4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := add_le_add hε hbad
      _ = (epsIBNum4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
            (fullBadUnits4_120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 +
            (1 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by push_cast; ring
      _ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := ledger_total4_120
  exact ((kstateInner4 B).mono htot).ks (VInner4Fast_queries_le F · vk)

/-- **Unconditional knowledge soundness `ks_inner4`** at the contract's active `logCap` (`2^96` or `2^120`)
and contract query cap `qVlvm = 16,384` (using `εI <= 1896 * 2^-139`, simultaneously valid at `2^96` & `2^120`). -/
theorem ks_inner4 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R F E vk εI) :
    KS R (VInner4Fast F vk) E errorCap Lvm.T.qVlvm := by
  have hcap : logCap ≤ 2 ^ 120 := by unfold logCap; decide
  have h1440 := ks_inner4_120 hcap hε B
  exact ⟨fun H c π => VInner4Fast_queries_le_qVlvm F H vk c π, fun A Q hA hQ => by
    have hle : Q + 1440 ≤ logCap := by unfold Lvm.T.qVlvm at hQ; omega
    have h1 := h1440.2 A Q hA hle
    refine h1.trans ?_
    gcongr
    unfold Lvm.T.qVlvm; decide⟩

/-- Top-level Milestone B2 gate target bundling B1 (`inner4ary_b1_all_verified`), B2.1 (`M20-[7,5]` `TwoLevelCert`s),
4-ary `lv = 6` `FullBad4` + `climbN4_runLog_binds`, 3-mode `VInner4_2220` closure (`3,848 <= 4,096` Step-16 rows!),
2-level WHIR ladder soundness (`b ∈ {0, 1}` & `b = 2`, both `2^96` & `2^120`), `VInner4Fast` query bound `<= 1,440 <= qVlvm`,
and `ks_inner4` knowledge soundness at both `2^96` and `2^120`. -/
theorem inner4ary_b2_all_verified :
    (whirOK4 whir4_2220_pure epsIBNum4_120 = true ∧ whirOK4 whir4_2220_pure epsIBNum4_96 = true ∧
     (nBlkPure2220 + sigRowsStatic) + (PInner4_2220.nBlk false + sigRowsStatic) ≤ 4096) ∧
    (LadOKS profile4_96.εIB_enn ladInner4_2220 (372940 - 7) ∧
     LadOKS profile4_120.εIB_enn ladInner4_2220 (372940 - 7) ∧
     LadOKS profile4_96.εIB_enn ladInner4_2220_pure (264227 - 6) ∧
     LadOKS profile4_120.εIB_enn ladInner4_2220_pure (264227 - 6)) ∧
    (∀ F H vk c π, ((VInner4Fast F vk c π).queries H).length ≤ 1440) ∧
    (∀ F H vk c π, ((VInner4Fast F vk c π).queries H).length ≤ Lvm.T.qVlvm) ∧
    (∀ (R : Digest → Wit → Prop) F E vk εI,
      εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 →
      Inner4InteractiveBound R F E vk εI →
      KS R (VInner4Fast F vk) E errorCap Lvm.T.qVlvm) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_96 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_120 26 24) :=
  ⟨⟨whir_ok_2220_pure_120, whir_ok_2220_pure_96, inner4_2220_3mode_closure.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨ladInner4_2220_ok_96, ladInner4_2220_ok_120, ladInner4_2220_pure_ok_96, ladInner4_2220_pure_ok_120⟩,
   VInner4Fast_queries_le, VInner4Fast_queries_le_qVlvm,
   fun _ _ _ _ _ hε B => ks_inner4 hε B,
   cert_1SP_M20_75_2624_Mask126_96, cert_1SP_M20_75_2624_Mask126_120⟩

end Lvm6.Inner4Ary
