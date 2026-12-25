import Lvm6FormatInner4Ary
import LvmWhirWeights
import PackedBundle0049
import RecursionFast.Library.PaperTheorem
import MultiproofStrides
import PackedBundle0154

section BroadLvm6WhirInner4Ary
-- Milestone B2 (part 2): Complete 2-level WHIR ladder soundness (`ladInner4_2220` for `b ∈ {0, 1}` `M = 22`
-- and `ladInner4_2220_pure` for `b = 2` tree-free pure-node `M = 20`) at BOTH `logCap = 2^96` and `logCap = 2^120`,
-- executable 3-mode 4-ary `lv = 6` verifier `VInner4Fast` (`b = 0` leaf `1,213` queries, `b = 1` comb node `1,440`
-- queries, `b = 2` tree-free pure node `907` queries; query bound `<= 1,440 <= qVlvm = 16,384`), and
-- knowledge-soundness theorems `ks_inner4_96`, `ks_inner4_120`, `ks_inner4_active` via `RecursionFast.KState.ks`.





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
end BroadLvm6WhirInner4Ary

section BroadLvm6Inner4Link
-- Milestone B3-1 (part 1): 4-ary `128 B` word-aligned Merkle `Q_link` gadgets (`nodeLoop4`, 4-indicator
-- fused `muladd` 4-to-1 MUX, `21` cells, zero `.readd`, zero `.tag228` projection, full 32 B digests),
-- `4 x 544 B` chunked `lv = 6` `64`-root cap lookup (`capLoop4`, ZERO-`.readd` 16x4 factored 64-way
-- inline MUX, `306` cells, exact 73-word chunk stride `lo + 4*(idx%16) + 73*(idx/16)`),
-- soundness proofs (`nodeLoop4_spec`, `capLoop4_spec`), and `linkProgram4` for `Leaf4_t8` & `Pure4_t7`.





set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q
open Lvm hiding dot gpow

/-! ## 0. Shared list/algebra helpers for zero-`.readd` 4-ary `Q_link` templates -/

private theorem dot_replicate_zero : ∀ (d : ℕ) (J : List ℕ), dot (List.replicate d 0) J = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | d + 1, _ :: js => by
    simp only [List.replicate_succ, dot, Nat.zero_mul, Nat.zero_add]
    exact dot_replicate_zero d js

private theorem getD_flatMap_const {α β : Type} [Inhabited α] [Inhabited β] (f : α → List β) (k : ℕ)
    (hflen : ∀ a, (f a).length = k) :
    ∀ (xs : List α) (i j : ℕ), i < xs.length → j < k →
      (xs.flatMap f).getD (i * k + j) default = (f (xs.getD i default)).getD j default
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: as, 0, j, _, hj => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [hflen]; exact hj)]
  | a :: as, i + 1, j, hi, hj => by
    simp only [List.flatMap_cons, List.getD_cons_succ]
    have hidx : (i + 1) * k + j = (f a).length + (i * k + j) := by rw [hflen]; ring
    rw [hidx, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact getD_flatMap_const f k hflen as i j (by simp at hi; omega) hj

private theorem getD_flatMap_range {β : Type} [Inhabited β] (f : ℕ → List β) (k : ℕ)
    (hflen : ∀ a, (f a).length = k) (n i j : ℕ) (hi : i < n) (hj : j < k) :
    ((List.range n).flatMap f).getD (i * k + j) default = (f i).getD j default := by
  have h := getD_flatMap_const f k hflen (List.range n) i j (by simpa using hi) hj
  have hr : (List.range n).getD i default = i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]; rfl
  rw [hr] at h
  exact h

private theorem getD_map_range {β : Type} [Inhabited β] (f : ℕ → β) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i default = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem mux4Ind_fk (b0 b1 x0 x1 x2 x3 p : FK) (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) :
    let w1 := b0 * b1 + b0
    let w3 := b0 + 1 * w1 + 0
    let w2 := b1 + 1 * w3 + 0
    let w0 := w1 + 1 * b1 + 1
    w3 * x3 + (w2 * x2 + (w1 * x1 + (w0 * x0 + p))) =
      (if b1 = 1 then (if b0 = 1 then x3 else x2) else (if b0 = 1 then x1 else x0)) + p := by
  have h01 : (0 : FK) ≠ 1 := by decide
  have h11 : (1 : FK) + 1 = 0 := by decide
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    simp [h01, h11]

/-! ## 1. 4-ary `128 B` internal Merkle node loop (`nodeLoop4`, 4-indicator fused `muladd` MUX, `21` cells) -/

/-- One 64-bit word lane (`l < 4`) of a 4-ary `128 B` internal Merkle node check using the shared
4 indicators at rows `5 (w0), 2 (w1), 4 (w2), 3 (w3)` and fusing `+ P_l` into the first `muladd`:
only `4` committed cells + `1` `assert0` per word (`21` cells total per node!). -/
def nodeLane4 (C0 P : ℕ) (s prior : List ℕ) (g : Opd) (l : ℕ) : List LRow :=
  let x0 : Opd := .abs ⟨.K, C0 + l, s⟩
  let x1 : Opd := .abs ⟨.K, C0 + 4 + l, s⟩
  let x2 : Opd := .abs ⟨.K, C0 + 8 + l, s⟩
  let x3 : Opd := .abs ⟨.K, C0 + 12 + l, s⟩
  let k := 6 + 5 * l
  [⟨.muladd, .K, [.cur 5, x0, .abs ⟨.K, P + l, prior⟩]⟩,
   ⟨.muladd, .K, [.cur 2, x1, .cur k]⟩,
   ⟨.muladd, .K, [.cur 4, x2, .cur (k + 1)]⟩,
   ⟨.muladd, .K, [.cur 3, x3, .cur (k + 2)]⟩,
   ⟨.assert0, .K, [.cur (k + 3), g]⟩]

/-- Complete `26`-row (`21`-cell) 4-ary internal node template: asserts query length `len = 128`,
computes the 4 Boolean child indicators `w0..w3` once, and checks all 4 words of `P` via fused `muladd`. -/
def nodeTpl4 (len C0 P : ℕ) (s prior : List ℕ) (bt : ℕ) (sb : List ℕ) (z : ℕ) (sz : List ℕ) : List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  let b0 : Opd := .abs ⟨.K, bt, sb⟩
  let b1 : Opd := .abs ⟨.K, bt + 1, sb⟩
  [⟨.lin 0 (kOf nodePayloadBytes4W), .K, [.abs ⟨.K, len, s⟩, .abs ⟨.K, len, s⟩]⟩,
   ⟨.assert0, .K, [.cur 0, g]⟩,
   ⟨.muladd, .K, [b0, b1, b0]⟩,
   ⟨.lin 1 0, .K, [b0, .cur 2]⟩,
   ⟨.lin 1 0, .K, [b1, .cur 3]⟩,
   ⟨.lin 1 1, .K, [.cur 2, b1]⟩] ++
    nodeLane4 C0 P s prior g 0 ++ nodeLane4 C0 P s prior g 1 ++
    nodeLane4 C0 P s prior g 2 ++ nodeLane4 C0 P s prior g 3

/-- Loop block checking a batch of 4-ary `128 B` Merkle internal nodes. -/
def nodeLoop4 (dims : List ℕ) (len C0 P : ℕ) (s prior : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz : List ℕ) : BM Unit := do
  let _ ← loop dims (nodeTpl4 len C0 P s prior bt sb z sz)
  pure ()

/-- **Soundness of `nodeLoop4`**: at every iteration `jf` with gate `1` and Boolean selector bits
`b0, b1 ∈ {0, 1}`, the node length word equals `128` and all 4 words of predecessor `P` equal the
4 words of child slot `bitSum 2 = b0 + 2 * b1` at `C0 + 4 * slot`. -/
theorem nodeLoop4_spec {c : Ctx} {M : Mem} {p : Ptr} {dims : List ℕ} {len C0 P bt z : ℕ}
    {s prior sb sz : List ℕ}
    (h : SegsHold c M p (nodeLoop4 dims len C0 P s prior bt sb z sz p).2)
    (hA : SegsAssert M p (nodeLoop4 dims len C0 P s prior bt sb z sz p).2)
    {jf : ℕ} (hjf : jf < 2 ^ dims.sum)
    (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hb0 : M.k (bt + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + dot sb (unflat dims jf)) = 1)
    (hb1 : M.k (bt + 1 + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + 1 + dot sb (unflat dims jf)) = 1) :
    M.k (len + dot s (unflat dims jf)) = kOf nodePayloadBytes4W ∧
    ∀ l < 4, M.k (P + l + dot prior (unflat dims jf)) =
      M.k (C0 + 4 * bitSum M bt sb (unflat dims jf) 2 + l + dot s (unflat dims jf)) := by
  simp only [nodeLoop4, hold_bind, assert_bind] at h hA
  have hlen : (nodeTpl4 len C0 P s prior bt sb z sz).length = 26 := rfl
  have hR := fun t (ht : t < 26) => loop_rel h.1 hjf (t := t) (by rw [hlen]; exact ht)
  have hS := fun t (ht : t < 26) => loop_assert hA.1 hjf (t := t) (by rw [hlen]; exact ht)
  generalize hJ : unflat dims jf = J at *
  have vK : ∀ (b : ℕ) (st : List ℕ),
      (Opd.abs ⟨.K, b, st⟩).val M (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1 jf =
        FE.ofK (M.k (b + dot st J)) := fun b st => by
    rw [Opd.val_absK]; show _ = FE.ofK (M.k (b + dot st J)); rw [← hJ]; rfl
  have vc : ∀ t, (Opd.cur t).val M (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1 jf =
      ((loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.cell t jf).val M := fun t =>
    Opd.val_cur _ _ hjf t
  have hzero : ∀ t, t + 1 < 26 →
      (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (t + 1) default =
        ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, ((loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of hr (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  have ew1 := lrel_muladd (t := 2) rfl (hR 2 (by decide))
  have ew3 := lrel_lin (t := 3) rfl (hR 3 (by decide))
  have ew2 := lrel_lin (t := 4) rfl (hR 4 (by decide))
  have ew0 := lrel_lin (t := 5) rfl (hR 5 (by decide))
  simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc] at ew1 ew3 ew2 ew0
  rw [ew1] at ew3 ew0; rw [ew3] at ew2
  simp only [← ofK_add, ← ofK_mul] at ew1 ew3 ew2 ew0
  refine ⟨?_, fun l hl => ?_⟩
  · have h0 := lrel_lin (t := 0) rfl (hR 0 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero] at h0
    rw [← ofK_add] at h0
    exact char2_eq (hzero 0 (by decide) rfl _ h0)
  · have key : ∀ lv, lv < 4 →
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (6 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 5, .abs ⟨.K, C0 + lv, s⟩, .abs ⟨.K, P + lv, prior⟩]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (7 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 2, .abs ⟨.K, C0 + 4 + lv, s⟩, .cur (6 + 5 * lv)]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (8 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 4, .abs ⟨.K, C0 + 8 + lv, s⟩, .cur (7 + 5 * lv)]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (9 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 3, .abs ⟨.K, C0 + 12 + lv, s⟩, .cur (8 + 5 * lv)]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (9 + 5 * lv + 1) default =
          ⟨.assert0, .K, [.cur (9 + 5 * lv), .abs ⟨.K, z, sz⟩]⟩ := by
      intro lv hlv; interval_cases lv <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨k0, k1, k2, k3, k4⟩ := key l hl
    have e0 := lrel_muladd k0 (hR _ (by omega))
    have e1 := lrel_muladd k1 (hR _ (by omega))
    have e2 := lrel_muladd k2 (hR _ (by omega))
    have e3 := lrel_muladd k3 (hR _ (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, ew0, ew1, ew2, ew3] at e0 e1 e2 e3
    rw [e0] at e1; rw [e1] at e2; rw [e2] at e3
    simp only [← ofK_add, ← ofK_mul] at e3
    have hmux := mux4Ind_fk _ _ (M.k (C0 + l + dot s J)) (M.k (C0 + 4 + l + dot s J))
      (M.k (C0 + 8 + l + dot s J)) (M.k (C0 + 12 + l + dot s J))
      (M.k (P + l + dot prior J)) hb0 hb1
    dsimp only at hmux
    have hsum0 : (if M.k (bt + 1 + dot sb J) = 1 then
        (if M.k (bt + dot sb J) = 1 then M.k (C0 + 12 + l + dot s J) else M.k (C0 + 8 + l + dot s J))
      else (if M.k (bt + dot sb J) = 1 then M.k (C0 + 4 + l + dot s J) else M.k (C0 + l + dot s J))) +
        M.k (P + l + dot prior J) = 0 := by
      rw [← hmux]
      exact hzero (9 + 5 * l) (by omega) k4 _ e3
    have hpeq := (char2_eq hsum0).symm
    rw [hpeq, bitSum_succ, bitSum_succ, show bitSum M bt sb J 0 = 0 from rfl]
    simp only [Nat.zero_add, Nat.add_zero, pow_zero, pow_one]
    have h01 : (0 : FK) ≠ 1 := by decide
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
      simp [h0, h1, h01]

/-! ## 2. ZERO-`.readd` `4 x 544 B` chunked `lv = 6` `64`-root cap lookup (`capLoop4`, `16 x 4` factored MUX) -/

/-- Word stride between consecutive `544 B` cap-chunk entries in `STREAM`:
`1` length word (`544`) + `4` prev-state words + `64` cap-root words (`16` roots) + `4` answer words = `73`. -/
def capChunkStride4 : ℕ := 73

/-- Word offset inside the 4-chunk cap table for 6-bit cap index `idx < 64`:
`4 * (idx % 16) + 73 * (idx / 16)`. -/
def capChunkOffset4 (idx : ℕ) : ℕ := 4 * (idx % 16) + capChunkStride4 * (idx / 16)

private def uRow4 (i : ℕ) : ℕ := match i with | 0 => 6 | 1 => 3 | 2 => 5 | _ => 4
private def vRow4 (j : ℕ) : ℕ := 7 + 2 * (j % 4) + j / 4
private def wRow4 (i : ℕ) : ℕ := 15 + 2 * (i % 8) + i / 8
private def cRow4 (k : ℕ) : ℕ := match k with | 0 => 34 | 1 => 31 | 2 => 33 | _ => 32

private def capChunkDot4 (lo : ℕ) (zs : List ℕ) (l c : ℕ) : List LRow :=
  let base := 35 + 69 * l + 16 * c
  (List.range 16).map fun i =>
    let prev : Opd := if i = 0 then .cur 2 else .cur (base + i - 1)
    ⟨.muladd, .K, [.cur (wRow4 i), .abs ⟨.K, lo + capChunkOffset4 (16 * c + i) + l, zs⟩, prev]⟩

private def capWord4 (A lo : ℕ) (answer zs : List ℕ) (g : Opd) (l : ℕ) : List LRow :=
  let base := 35 + 69 * l
  ((List.range 4).flatMap fun c => capChunkDot4 lo zs l c) ++
  [⟨.muladd, .K, [.cur (cRow4 0), .cur (base + 15), .abs ⟨.K, A + l, answer⟩]⟩,
   ⟨.muladd, .K, [.cur (cRow4 1), .cur (base + 31), .cur (base + 64)]⟩,
   ⟨.muladd, .K, [.cur (cRow4 2), .cur (base + 47), .cur (base + 65)]⟩,
   ⟨.muladd, .K, [.cur (cRow4 3), .cur (base + 63), .cur (base + 66)]⟩,
   ⟨.assert0, .K, [.cur (base + 67), g]⟩]

/-- Complete `311`-row (`306`-cell, **ZERO `.readd`**!) `lv = 6` `64`-root chunked cap template:
checks leaf length `row`, builds 16 within-chunk indicators `w0..w15` (`b0..b3`) and 4 chunk
indicators `c0..c3` (`b4..b5`), dots each of the 4 cap chunks (`capChunkOffset4`) for each word `l < 4`,
and checks the 4-way chunk MUX against `A..A+3` under gate `z`. -/
def capTpl4 (lenL row A lo : ℕ) (s answer : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz zs : List ℕ) : List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  let b (k : ℕ) : Opd := .abs ⟨.K, bt + k, sb⟩
  [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩,
   ⟨.assert0, .K, [.cur 0, g]⟩,
   ⟨.lin 1 0, .K, [b 0, b 0]⟩,
   ⟨.muladd, .K, [b 0, b 1, b 0]⟩,
   ⟨.lin 1 0, .K, [b 0, .cur 3]⟩,
   ⟨.lin 1 0, .K, [b 1, .cur 4]⟩,
   ⟨.lin 1 1, .K, [.cur 3, b 1]⟩] ++
  ((List.range 4).flatMap fun i =>
    [⟨.muladd, .K, [b 2, .cur (uRow4 i), .cur (uRow4 i)]⟩,
     ⟨.lin 1 0, .K, [.cur (uRow4 i), .cur (7 + 2 * i)]⟩]) ++
  ((List.range 8).flatMap fun j =>
    [⟨.muladd, .K, [b 3, .cur (vRow4 j), .cur (vRow4 j)]⟩,
     ⟨.lin 1 0, .K, [.cur (vRow4 j), .cur (15 + 2 * j)]⟩]) ++
  [⟨.muladd, .K, [b 4, b 5, b 4]⟩,
   ⟨.lin 1 0, .K, [b 4, .cur 31]⟩,
   ⟨.lin 1 0, .K, [b 5, .cur 32]⟩,
   ⟨.lin 1 1, .K, [.cur 31, b 5]⟩] ++
  ((List.range 4).flatMap fun l => capWord4 A lo answer zs g l)

/-- Loop block checking a batch of `lv = 6` (`64`-root, `4 x 544 B` chunked) Merkle caps with ZERO `.readd`s. -/
def capLoop4 (dims : List ℕ) (lenL row A lo : ℕ) (s answer : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz : List ℕ) : BM Unit := do
  let _ ← loop dims (capTpl4 lenL row A lo s answer bt sb z sz (List.replicate dims.length 0))
  pure ()

private theorem capChunkDot4_len (lo : ℕ) (zs : List ℕ) (l c : ℕ) :
    (capChunkDot4 lo zs l c).length = 16 := by
  simp [capChunkDot4]

private theorem capWord4_len (A lo : ℕ) (answer zs : List ℕ) (g : Opd) (l : ℕ) :
    (capWord4 A lo answer zs g l).length = 69 := by
  simp [capWord4, capChunkDot4_len, List.length_flatMap, List.map_const']

private theorem capTpl4_len (lenL row A lo : ℕ) (s answer : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz zs : List ℕ) :
    (capTpl4 lenL row A lo s answer bt sb z sz zs).length = 311 := by
  simp [capTpl4, capWord4_len, List.length_flatMap, List.map_const']

set_option maxHeartbeats 800000 in
/-- **Soundness of ZERO-`.readd` `capLoop4`**: with gate `1` and 6 Boolean cap bits `bt..bt+5`
(ZERO `GInj` needed!), the leaf length word equals `row` and the 4 top-of-climb answer words `A..A+3`
equal the 4 cap-root words at `lo + capChunkOffset4 (bitSum 6) + l` in the 4-chunk `544 B` cap table. -/
theorem capLoop4_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List ℕ} {lenL row A lo bt z : ℕ}
    {s answer sb sz : List ℕ}
    (h : SegsHold cx M p (capLoop4 dims lenL row A lo s answer bt sb z sz p).2)
    (hA : SegsAssert M p (capLoop4 dims lenL row A lo s answer bt sb z sz p).2)
    {jf : ℕ} (hjf : jf < 2 ^ dims.sum)
    (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hbits : ∀ y < 6, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨
      M.k (bt + y + dot sb (unflat dims jf)) = 1) :
    M.k (lenL + dot s (unflat dims jf)) = kOf row ∧
    ∀ l < 4, M.k (A + l + dot answer (unflat dims jf)) =
      M.k (lo + capChunkOffset4 (bitSum M bt sb (unflat dims jf) 6) + l) := by
  simp only [capLoop4, hold_bind, assert_bind] at h hA
  set zs := List.replicate dims.length 0
  set tpl := capTpl4 lenL row A lo s answer bt sb z sz zs
  have hlen : tpl.length = 311 := capTpl4_len lenL row A lo s answer bt sb z sz zs
  have hR := fun t (ht : t < 311) => loop_rel h.1 hjf (t := t) (by rw [hlen]; exact ht)
  have hS := fun t (ht : t < 311) => loop_assert hA.1 hjf (t := t) (by rw [hlen]; exact ht)
  set lo0 := (loop dims tpl p).1
  generalize hJ : unflat dims jf = J at *
  have hdotZ : dot zs J = 0 := dot_replicate_zero dims.length J
  have vK : ∀ (b : ℕ) (st : List ℕ),
      (Opd.abs ⟨.K, b, st⟩).val M lo0 jf = FE.ofK (M.k (b + dot st J)) := fun b st => by
    rw [Opd.val_absK]; show _ = FE.ofK (M.k (b + dot st J)); rw [← hJ]; rfl
  have vc : ∀ t, (Opd.cur t).val M lo0 jf = (lo0.cell t jf).val M := fun t => Opd.val_cur _ _ hjf t
  have htpl : lo0.tpl = tpl := rfl
  have hzero : ∀ t, t + 1 < 311 →
      tpl.getD (t + 1) default = ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, (lo0.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of (by rw [htpl]; exact hr) (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  have h01 : (0 : FK) ≠ 1 := by decide
  have h10 : (1 : FK) ≠ 0 := by decide
  have h11 : (1 : FK) + 1 = 0 := by decide
  -- Helper: split `tpl` into its 5 fixed-length sections `[0..7) ++ [7..15) ++ [15..31) ++ [31..35) ++ [35..311)`
  let gOp : Opd := .abs ⟨.K, z, sz⟩
  let bOp (k : ℕ) : Opd := .abs ⟨.K, bt + k, sb⟩
  let sec0 : List LRow :=
    [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩,
     ⟨.assert0, .K, [.cur 0, gOp]⟩,
     ⟨.lin 1 0, .K, [bOp 0, bOp 0]⟩,
     ⟨.muladd, .K, [bOp 0, bOp 1, bOp 0]⟩,
     ⟨.lin 1 0, .K, [bOp 0, .cur 3]⟩,
     ⟨.lin 1 0, .K, [bOp 1, .cur 4]⟩,
     ⟨.lin 1 1, .K, [.cur 3, bOp 1]⟩]
  let f1 : ℕ → List LRow := fun i =>
    [⟨.muladd, .K, [bOp 2, .cur (uRow4 i), .cur (uRow4 i)]⟩,
     ⟨.lin 1 0, .K, [.cur (uRow4 i), .cur (7 + 2 * i)]⟩]
  let f2 : ℕ → List LRow := fun j =>
    [⟨.muladd, .K, [bOp 3, .cur (vRow4 j), .cur (vRow4 j)]⟩,
     ⟨.lin 1 0, .K, [.cur (vRow4 j), .cur (15 + 2 * j)]⟩]
  let sec1 : List LRow := (List.range 4).flatMap f1
  let sec2 : List LRow := (List.range 8).flatMap f2
  let sec3 : List LRow :=
    [⟨.muladd, .K, [bOp 4, bOp 5, bOp 4]⟩,
     ⟨.lin 1 0, .K, [bOp 4, .cur 31]⟩,
     ⟨.lin 1 0, .K, [bOp 5, .cur 32]⟩,
     ⟨.lin 1 1, .K, [.cur 31, bOp 5]⟩]
  let sec4 : List LRow := (List.range 4).flatMap fun l => capWord4 A lo answer zs gOp l
  have htplEq : tpl = sec0 ++ (sec1 ++ (sec2 ++ (sec3 ++ sec4))) := rfl
  have hlen0 : sec0.length = 7 := rfl
  have hlen1 : sec1.length = 8 := by simp [sec1, f1, List.length_flatMap, List.map_const']
  have hlen2 : sec2.length = 16 := by simp [sec2, f2, List.length_flatMap, List.map_const']
  have hlen3 : sec3.length = 4 := rfl
  have hget0 : ∀ t < 7, tpl.getD t default = sec0.getD t default := fun t ht => by
    rw [htplEq, List.getD_append _ _ _ _ (by rw [hlen0]; omega)]
  have hget1 : ∀ t < 8, tpl.getD (7 + t) default = sec1.getD t default := fun t ht => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [hlen1]; omega)]
  have hget2 : ∀ t < 16, tpl.getD (15 + t) default = sec2.getD t default := fun t ht => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0,
      show 15 + t - 7 = 8 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [hlen2]; omega)]
  have hget3 : ∀ t < 4, tpl.getD (31 + t) default = sec3.getD t default := fun t ht => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0,
      show 31 + t - 7 = 24 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1,
      show 24 + t - 8 = 16 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen2]; omega), hlen2, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [hlen3]; omega)]
  have hget4 : ∀ t, tpl.getD (35 + t) default = sec4.getD t default := fun t => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0,
      show 35 + t - 7 = 28 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1,
      show 28 + t - 8 = 20 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen2]; omega), hlen2,
      show 20 + t - 16 = 4 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen3]; omega), hlen3, Nat.add_sub_cancel_left]
  have vb : ∀ k, (bOp k).val M lo0 jf = FE.ofK (M.k (bt + k + dot sb J)) := fun k => vK (bt + k) sb
  -- Row 2 = zero
  have eZero : (lo0.cell 2 jf).val M = FE.ofK 0 := by
    have h2 := lrel_lin (t := 2) (by rw [htpl, hget0 2 (by decide)]; rfl) (hR 2 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, ofK_one, one_mul, ofK_zero, add_zero, ← ofK_add,
      FK.add_self] at h2
    exact h2
  -- Bit values `bv k ∈ {0, 1}`
  let bv (k : ℕ) : ℕ := if M.k (bt + k + dot sb J) = 1 then 1 else 0
  have hbv_lt : ∀ k, bv k < 2 := fun k => by dsimp only [bv]; split_ifs <;> decide
  -- Indicators `u_0..u_3` (`bitSum2 = bv 0 + 2 * bv 1`)
  let idx2 := bv 0 + 2 * bv 1
  have hu : ∀ i < 4, (lo0.cell (uRow4 i) jf).val M = FE.ofK (if i = idx2 then 1 else 0) := by
    have e3 := lrel_muladd (t := 3) (by rw [htpl, hget0 3 (by decide)]; rfl) (hR 3 (by decide))
    have e4 := lrel_lin (t := 4) (by rw [htpl, hget0 4 (by decide)]; rfl) (hR 4 (by decide))
    have e5 := lrel_lin (t := 5) (by rw [htpl, hget0 5 (by decide)]; rfl) (hR 5 (by decide))
    have e6 := lrel_lin (t := 6) (by rw [htpl, hget0 6 (by decide)]; rfl) (hR 6 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc] at e3 e4 e5 e6
    rw [e3] at e4 e6; rw [e4] at e5
    simp only [← ofK_add, ← ofK_mul] at e3 e4 e5 e6
    intro i hi
    have hb0 := hbits 0 (by decide); have hb1 := hbits 1 (by decide)
    simp only [Nat.add_zero] at hb0
    interval_cases i <;>
      (simp only [uRow4, e3, e4, e5, e6, idx2, bv, Nat.add_zero]; rcases hb0 with h0' | h0' <;> rcases hb1 with h1' | h1' <;>
        simp [h0', h1', h01, h10, h11])
  -- Indicators `v_0..v_7` (`idx3 = idx2 + 4 * bv 2`)
  let idx3 := idx2 + 4 * bv 2
  have hv : ∀ j < 8, (lo0.cell (vRow4 j) jf).val M = FE.ofK (if j = idx3 then 1 else 0) := by
    intro j hj
    have hq : j % 4 < 4 := Nat.mod_lt j (by decide)
    have hr0 : tpl.getD (7 + 2 * (j % 4)) default =
        ⟨.muladd, .K, [bOp 2, .cur (uRow4 (j % 4)), .cur (uRow4 (j % 4))]⟩ := by
      have hg := hget1 (2 * (j % 4)) (by omega)
      rw [hg]
      have hf := getD_flatMap_range f1 2 (fun _ => rfl) 4 (j % 4) 0 hq (by decide)
      simpa [sec1, f1, Nat.mul_comm] using hf
    have hr1 : tpl.getD (7 + 2 * (j % 4) + 1) default =
        ⟨.lin 1 0, .K, [.cur (uRow4 (j % 4)), .cur (7 + 2 * (j % 4))]⟩ := by
      have hg := hget1 (2 * (j % 4) + 1) (by omega)
      rw [show 7 + 2 * (j % 4) + 1 = 7 + (2 * (j % 4) + 1) by omega, hg]
      have hf := getD_flatMap_range f1 2 (fun _ => rfl) 4 (j % 4) 1 hq (by decide)
      simpa [sec1, f1, Nat.mul_comm] using hf
    have em := lrel_muladd (by rw [htpl]; exact hr0) (hR _ (by omega))
    have el := lrel_lin (by rw [htpl]; exact hr1) (hR _ (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc, hu (j % 4) hq] at em el
    rw [em] at el
    simp only [ofK_one, one_mul, ofK_zero, add_zero, ← ofK_add, ← ofK_mul] at em el
    have hidx2_lt : idx2 < 4 := by have := hbv_lt 0; have := hbv_lt 1; omega
    have hdiv : j / 4 = 0 ∨ j / 4 = 1 := by omega
    rcases hdiv with hd | hd
    · rw [vRow4, hd, Nat.add_zero, em]
      congr 1
      rcases hbits 2 (by decide) with hb2 | hb2
      · have hbv2 : bv 2 = 0 := by simp [bv, hb2, h01]
        have heq : (j % 4 = idx2) ↔ (j = idx3) := by dsimp only [idx3]; omega
        rw [hb2, if_congr heq rfl rfl]; split_ifs <;> simp
      · have hbv2 : bv 2 = 1 := by simp [bv, hb2]
        have hne : j ≠ idx3 := by dsimp only [idx3]; omega
        rw [hb2, if_neg hne]; split_ifs <;> simp [h11]
    · rw [vRow4, hd, el]
      congr 1
      rcases hbits 2 (by decide) with hb2 | hb2
      · have hbv2 : bv 2 = 0 := by simp [bv, hb2, h01]
        have hne : j ≠ idx3 := by dsimp only [idx3]; omega
        rw [hb2, if_neg hne]; split_ifs <;> simp [h11]
      · have hbv2 : bv 2 = 1 := by simp [bv, hb2]
        have heq : (j % 4 = idx2) ↔ (j = idx3) := by dsimp only [idx3]; omega
        rw [hb2, if_congr heq rfl rfl]; split_ifs <;> simp [h11]
  -- Indicators `w_0..w_15` (`idx4 = idx3 + 8 * bv 3`)
  let idx4 := idx3 + 8 * bv 3
  have hidx4_lt : idx4 < 16 := by
    have := hbv_lt 0; have := hbv_lt 1; have := hbv_lt 2; have := hbv_lt 3; omega
  have hw : ∀ i < 16, (lo0.cell (wRow4 i) jf).val M = FE.ofK (if i = idx4 then 1 else 0) := by
    intro i hi
    have hq : i % 8 < 8 := Nat.mod_lt i (by decide)
    have hr0 : tpl.getD (15 + 2 * (i % 8)) default =
        ⟨.muladd, .K, [bOp 3, .cur (vRow4 (i % 8)), .cur (vRow4 (i % 8))]⟩ := by
      have hg := hget2 (2 * (i % 8)) (by omega)
      rw [hg]
      have hf := getD_flatMap_range f2 2 (fun _ => rfl) 8 (i % 8) 0 hq (by decide)
      simpa [sec2, f2, Nat.mul_comm] using hf
    have hr1 : tpl.getD (15 + 2 * (i % 8) + 1) default =
        ⟨.lin 1 0, .K, [.cur (vRow4 (i % 8)), .cur (15 + 2 * (i % 8))]⟩ := by
      have hg := hget2 (2 * (i % 8) + 1) (by omega)
      rw [show 15 + 2 * (i % 8) + 1 = 15 + (2 * (i % 8) + 1) by omega, hg]
      have hf := getD_flatMap_range f2 2 (fun _ => rfl) 8 (i % 8) 1 hq (by decide)
      simpa [sec2, f2, Nat.mul_comm] using hf
    have em := lrel_muladd (by rw [htpl]; exact hr0) (hR _ (by omega))
    have el := lrel_lin (by rw [htpl]; exact hr1) (hR _ (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc, hv (i % 8) hq] at em el
    rw [em] at el
    simp only [ofK_one, one_mul, ofK_zero, add_zero, ← ofK_add, ← ofK_mul] at em el
    have hidx3_lt : idx3 < 8 := by
      have := hbv_lt 0; have := hbv_lt 1; have := hbv_lt 2; omega
    have hdiv : i / 8 = 0 ∨ i / 8 = 1 := by omega
    rcases hdiv with hd | hd
    · rw [wRow4, hd, Nat.add_zero, em]
      congr 1
      rcases hbits 3 (by decide) with hb3 | hb3
      · have hbv3 : bv 3 = 0 := by simp [bv, hb3, h01]
        have heq : (i % 8 = idx3) ↔ (i = idx4) := by dsimp only [idx4]; omega
        rw [hb3, if_congr heq rfl rfl]; split_ifs <;> simp
      · have hbv3 : bv 3 = 1 := by simp [bv, hb3]
        have hne : i ≠ idx4 := by dsimp only [idx4]; omega
        rw [hb3, if_neg hne]; split_ifs <;> simp [h11]
    · rw [wRow4, hd, el]
      congr 1
      rcases hbits 3 (by decide) with hb3 | hb3
      · have hbv3 : bv 3 = 0 := by simp [bv, hb3, h01]
        have hne : i ≠ idx4 := by dsimp only [idx4]; omega
        rw [hb3, if_neg hne]; split_ifs <;> simp [h11]
      · have hbv3 : bv 3 = 1 := by simp [bv, hb3]
        have heq : (i % 8 = idx3) ↔ (i = idx4) := by dsimp only [idx4]; omega
        rw [hb3, if_congr heq rfl rfl]; split_ifs <;> simp [h11]
  -- Chunk indicators `c_0..c_3` (`chk = bv 4 + 2 * bv 5`)
  have ec1 := lrel_muladd (t := 31) (by rw [htpl, hget3 0 (by decide)]; rfl) (hR 31 (by decide))
  have ec3 := lrel_lin (t := 32) (by rw [htpl, hget3 1 (by decide)]; rfl) (hR 32 (by decide))
  have ec2 := lrel_lin (t := 33) (by rw [htpl, hget3 2 (by decide)]; rfl) (hR 33 (by decide))
  have ec0 := lrel_lin (t := 34) (by rw [htpl, hget3 3 (by decide)]; rfl) (hR 34 (by decide))
  simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc] at ec1 ec3 ec2 ec0
  rw [ec1] at ec3 ec0; rw [ec3] at ec2
  simp only [← ofK_add, ← ofK_mul] at ec1 ec3 ec2 ec0
  refine ⟨?_, fun l hl => ?_⟩
  · have h0 := lrel_lin (t := 0) (by rw [htpl, hget0 0 (by decide)]; rfl) (hR 0 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero, ← ofK_add] at h0
    exact char2_eq (hzero 0 (by decide) (by rw [hget0 1 (by decide)]; rfl) _ h0)
  · -- Per-word lookup inside `sec4`
    have hwordGet : ∀ r < 69, tpl.getD (35 + 69 * l + r) default = (capWord4 A lo answer zs gOp l).getD r default := by
      intro r hr
      rw [show 35 + 69 * l + r = 35 + (l * 69 + r) by ring, hget4]
      exact getD_flatMap_range (fun l' => capWord4 A lo answer zs gOp l') 69
        (capWord4_len A lo answer zs gOp) 4 l r hl hr
    -- Chunk dot product for any `c < 4` yields `M.k (lo + capChunkOffset4 (16 * c + idx4) + l)`
    have hdotChunk : ∀ c < 4,
        (lo0.cell (35 + 69 * l + 16 * c + 15) jf).val M =
          FE.ofK (M.k (lo + capChunkOffset4 (16 * c + idx4) + l)) := by
      intro c hc
      suffices hstep : ∀ n ≤ 16, ∀ (hn : 0 < n),
          (lo0.cell (35 + 69 * l + 16 * c + (n - 1)) jf).val M =
            FE.ofK (if idx4 < n then M.k (lo + capChunkOffset4 (16 * c + idx4) + l) else 0) by
        simpa [hidx4_lt] using hstep 16 le_rfl (by decide)
      intro n hle
      induction n with
      | zero => intro h0; omega
      | succ m ih =>
        intro _
        have hrm : tpl.getD (35 + 69 * l + (16 * c + m)) default =
            ⟨.muladd, .K, [.cur (wRow4 m), .abs ⟨.K, lo + capChunkOffset4 (16 * c + m) + l, zs⟩,
              if m = 0 then .cur 2 else .cur (35 + 69 * l + 16 * c + m - 1)]⟩ := by
          rw [hwordGet (16 * c + m) (by omega)]
          unfold capWord4
          rw [List.getD_append _ _ _ _ (by simp [capChunkDot4_len, List.length_flatMap, List.map_const']; omega)]
          have hf := getD_flatMap_range (fun c' => capChunkDot4 lo zs l c') 16
            (capChunkDot4_len lo zs l) 4 c m hc (by omega)
          conv_lhs => rw [show 16 * c + m = c * 16 + m by ring]; rw [hf]
          unfold capChunkDot4
          rw [getD_map_range _ 16 m (by omega)]
        have em := lrel_muladd (t := 35 + 69 * l + 16 * c + m)
          (by rw [htpl, show 35 + 69 * l + 16 * c + m = 35 + 69 * l + (16 * c + m) by omega]; exact hrm)
          (hR _ (by omega))
        simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hdotZ, Nat.add_zero, hw m (by omega)] at em
        rw [show m + 1 - 1 = m by omega, em]
        cases m with
        | zero =>
          simp only [↓reduceIte, vc, eZero, ← ofK_mul, ← ofK_add, add_zero]
          congr 1
          by_cases h0 : 0 = idx4
          · rw [← h0]; simp
          · have hlt : ¬ idx4 < 1 := by omega
            simp [h0, hlt]
        | succ k =>
          have hprev := ih (by omega) (by omega)
          simp only [Nat.add_one_ne_zero, ↓reduceIte, vc, show 35 + 69 * l + 16 * c + (k + 1) - 1 =
            35 + 69 * l + 16 * c + (k + 1 - 1) by omega, hprev, ← ofK_mul, ← ofK_add]
          congr 1
          by_cases heq : k + 1 = idx4
          · rw [if_pos heq, if_neg (by omega), if_pos (by omega), heq]; simp
          · rw [if_neg heq, zero_mul, zero_add]
            by_cases hlt : idx4 < k + 1
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)]
    -- Final 4-way chunk MUX + `assert0`
    have htail : ∀ k < 5, tpl.getD (35 + 69 * l + (64 + k)) default =
        ([⟨.muladd, .K, [.cur (cRow4 0), .cur (35 + 69 * l + 15), .abs ⟨.K, A + l, answer⟩]⟩,
          ⟨.muladd, .K, [.cur (cRow4 1), .cur (35 + 69 * l + 31), .cur (35 + 69 * l + 64)]⟩,
          ⟨.muladd, .K, [.cur (cRow4 2), .cur (35 + 69 * l + 47), .cur (35 + 69 * l + 65)]⟩,
          ⟨.muladd, .K, [.cur (cRow4 3), .cur (35 + 69 * l + 63), .cur (35 + 69 * l + 66)]⟩,
          ⟨.assert0, .K, [.cur (35 + 69 * l + 67), gOp]⟩] : List LRow).getD k default := by
      intro k hk
      rw [hwordGet (64 + k) (by omega)]
      unfold capWord4
      rw [List.getD_append_right _ _ _ _ (by simp [capChunkDot4_len, List.length_flatMap, List.map_const'])]
      simp [capChunkDot4_len, List.length_flatMap, List.map_const']
    have em0 := lrel_muladd (by rw [htpl]; exact htail 0 (by decide)) (hR _ (by omega))
    have em1 := lrel_muladd (by rw [htpl]; exact htail 1 (by decide)) (hR _ (by omega))
    have em2 := lrel_muladd (by rw [htpl]; exact htail 2 (by decide)) (hR _ (by omega))
    have em3 := lrel_muladd (by rw [htpl]; exact htail 3 (by decide)) (hR _ (by omega))
    have hd0 := hdotChunk 0 (by decide)
    have hd1 := hdotChunk 1 (by decide)
    have hd2 := hdotChunk 2 (by decide)
    have hd3 := hdotChunk 3 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero] at hd0 hd1 hd2 hd3
    have hd1' : (lo0.cell (35 + 69 * l + 31) jf).val M = FE.ofK (M.k (lo + capChunkOffset4 (16 + idx4) + l)) := by
      simpa [show 35 + 69 * l + 16 + 15 = 35 + 69 * l + 31 by omega] using hd1
    have hd2' : (lo0.cell (35 + 69 * l + 47) jf).val M = FE.ofK (M.k (lo + capChunkOffset4 (32 + idx4) + l)) := by
      simpa [show 35 + 69 * l + 32 + 15 = 35 + 69 * l + 47 by omega] using hd2
    have hd3' : (lo0.cell (35 + 69 * l + 63) jf).val M = FE.ofK (M.k (lo + capChunkOffset4 (48 + idx4) + l)) := by
      simpa [show 35 + 69 * l + 48 + 15 = 35 + 69 * l + 63 by omega] using hd3
    simp only [List.getD_cons_zero, List.getD_cons_succ, cRow4, vK, vc, ec0, ec1, ec2, ec3, hd0, hd1', hd2', hd3'] at em0 em1 em2 em3
    rw [em0] at em1; rw [em1] at em2; rw [em2] at em3
    simp only [← ofK_add, ← ofK_mul] at em3
    have hsum0 : _ = (0 : FK) := hzero (35 + 69 * l + 67) (by omega)
      (by simpa [show 35 + 69 * l + 67 + 1 = 35 + 69 * l + (64 + 4) by omega] using htail 4 (by decide)) _ em3
    have hmux := mux4Ind_fk _ _ (M.k (lo + capChunkOffset4 idx4 + l))
      (M.k (lo + capChunkOffset4 (16 + idx4) + l))
      (M.k (lo + capChunkOffset4 (32 + idx4) + l))
      (M.k (lo + capChunkOffset4 (48 + idx4) + l))
      (M.k (A + l + dot answer J)) (hbits 4 (by decide)) (hbits 5 (by decide))
    dsimp only at hmux
    rw [hmux] at hsum0
    have hAeq := (char2_eq hsum0).symm
    have hBS6 : bitSum M bt sb J 6 = idx4 + 16 * bv 4 + 32 * bv 5 := by
      simp only [bitSum, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, idx4, idx3, idx2, bv]
      have hite : ∀ (P : Prop) [Decidable P] (a : ℕ), (if P then a else 0) = a * (if P then 1 else 0) := by
        intro P _ a; split_ifs <;> simp
      rw [hite _ (2 ^ 0), hite _ (2 ^ 1), hite _ (2 ^ 2), hite _ (2 ^ 3), hite _ (2 ^ 4), hite _ (2 ^ 5)]
      ring
    rw [hAeq, hBS6]
    rcases hbits 4 (by decide) with h4 | h4 <;> rcases hbits 5 (by decide) with h5 | h5 <;>
      (simp only [bv, h4, h5, h01, ↓reduceIte]; exact congrArg (fun x => M.k (lo + capChunkOffset4 x + l)) (by omega))

/-! ## 3. Word-aligned 4-ary `Open4Q` descriptor & `linkProgram4` -/

/-- Opening descriptor for a 4-ary `lv = 6` (`4 x 544 B` chunked cap, `128 B` internal node) batch. -/
structure Open4Q where
  i0    : ℕ -- first entry index in `PE6` plan
  t     : ℕ -- number of opened positions
  row   : ℕ -- leaf payload bytes (`0 mod 8`)
  path4 : ℕ -- number of 4-ary internal climb steps (`(ht - 6) / 2`)
  h     : ℕ -- tree height (`2 * path4 + 6`)
  pd0   : ℕ -- first position-draw entry index in `PE6` plan
  per   : ℕ -- positions extracted per 128-bit draw (`128 / h`)
  ce    : ℕ -- entry index of cap chunk 0 in `PE6` plan (`ce, ce+1, ce+2, ce+3` are the 4 chunks)
  deriving DecidableEq, Repr, Inhabited

/-- Word stride of one 4-ary `128 B` internal node entry: `1` len + `16` children + `4` answer = `21` words. -/
def nodeStride4 : ℕ := 21

/-- Word stride of one full opened position: `(5 + row / 8)` leaf words + `21 * path4` node words. -/
def posStride4 (o : Open4Q) : ℕ := (5 + o.row / 8) + nodeStride4 * o.path4

/-- Stream word start of `(row, slot)` (`slot = 0` leaf, `1..path4` 4-ary nodes). -/
def entryStart4 (base : ℕ) (o : Open4Q) (row slot : ℕ) : ℕ :=
  let rowBase := base + row * posStride4 o
  if slot = 0 then rowBase else rowBase + (5 + o.row / 8) + nodeStride4 * (slot - 1)

/-- Stream word start of the 4-word answer of `(row, slot)`. -/
def entryAnswer4 (base : ℕ) (o : Open4Q) (row slot : ℕ) : ℕ :=
  entryStart4 base o row slot + if slot = 0 then 1 + o.row / 8 else 17

/-- Canonical 4-ary `lv = 6` opening loops for one batch `o : Open4Q` using exact power-of-2
`Lvm.Loop.Build.chunks o.t` (ZERO wasted padding iterations!), ZERO-`.readd` `capLoop4` (16x4 factored
64-way inline MUX), and 4-indicator fused `muladd` `nodeLoop4` (`21` cells/node, zero `.tag228`!). -/
def openingLoops4 (eLaneOf : ℕ → ℕ) (lay : Layout6) (bits : ℕ) (o : Open4Q) : BM Unit := do
  let base := lay.sb + eLaneOf o.i0
  let pStride := posStride4 o
  let firstNode := base + (5 + o.row / 8)
  -- Cap chunk 0 root 0 starts at `eLaneOf o.ce + 5` (after 1 len word + 4 prev-state words).
  let cap0 := lay.sb + eLaneOf o.ce + 5
  let _ ← seqAll ((Lvm.Loop.Build.chunks o.t).map fun chunk => do
    let b := bits + o.h * chunk.1
    let leaf := base + pStride * chunk.1
    let first := firstNode + pStride * chunk.1
    -- Top-of-climb answer is at `first + 21 * (path4 - 1) + 17`, checked against 6-bit chunked cap at `b + 2 * path4`.
    capLoop4 [chunk.2] leaf o.row
      (first + nodeStride4 * (o.path4 - 1) + 17) cap0 [pStride] [pStride]
      (b + 2 * o.path4) [o.h] lay.fg [0]
    -- First 4-ary internal node (`slot = 1`): children at `first + 1`, prior = leaf answer `leaf + 1 + o.row / 8`, bits `b, b+1`.
    nodeLoop4 [chunk.2] first (first + 1) (leaf + 1 + o.row / 8)
      [pStride] [pStride] b [o.h] lay.fg [0]
    -- Remaining `path4 - 1` 4-ary internal nodes (`slot = 2..path4`): 2 bits per level (`sb = [2, o.h]`).
    let _ ← seqAll ((Lvm.Loop.Build.chunks (o.path4 - 1)).map fun layers => do
      let previous := first + nodeStride4 * layers.1
      let curr := previous + nodeStride4
      nodeLoop4 [layers.2, chunk.2] curr (curr + 1) (previous + 17)
        [nodeStride4, pStride] [nodeStride4, pStride]
        (b + 2 * (layers.1 + 1)) [2, o.h] lay.fg [0, 0])
    pure ())
  pure ()

/-- Bit base for 4-ary opening batch `k` inside `lay.bb`. -/
def bitBase4 (os : List Open4Q) (lay : Layout6) (k : ℕ) : ℕ :=
  lay.bb + ((os.take k).map fun o => o.t * o.h).sum

/-- **Complete ZERO-dynamic-`.readd` 4-ary `lv = 6` `Q_link` circuit (`linkProgram4`)**:
`qltLoop` (chain/length/FS-state binding; its 9 `.readd`s are statically aliased by `qltAliasOf`),
exact-chunk `openingLoops4` for each 4-ary level (ZERO `.readd`s!), and `seedChk`! -/
def linkProgram4 (P : List PE6) (os : List Open4Q) (lay : Layout6) : BM Unit := do
  Lvm.Loop.Build.qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg)
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoops4 (eLane6 P) lay (bitBase4 os lay k) (os.getD k default))
  Lvm6.Q.seedChk P lay

/-! ## 4. Exact 4-ary `PE6` Plan & `Open4Q` Builder for `Leaf4_t8` and `Pure4_t7` -/

private structure WS4 where
  i    : ℕ
  st   : ℕ
  buf  : ℕ
  caps : List (ℕ × ℕ) -- (levelIndex, chunk0EntryIdx)
  pd0  : ℕ
  deriving Inhabited

/-- Single-return `K9` (`leanprover/lean4#16973`) plan walker: emits ONLY `List PE6` without building or
projecting a giant `(List PE6 × List Open4Q)` tuple! -/
private def walkPlanOnly4 (L : List Lev4) : WS4 → List Item4 → List PE6
  | _, [] => []
  | w, it :: r =>
    match it with
    | .E k => walkPlanOnly4 L { w with buf := w.buf + 16 * k } r
    | .K k => walkPlanOnly4 L { w with buf := w.buf + 8 * k } r
    | .cap4 idx =>
      let i0 := w.i
      let c0 : PE6 := ⟨.fs w.st 0, 32 + w.buf + 32 * capChunkRoots4⟩
      let c1 : PE6 := ⟨.fs (i0 + 0) 0, capChunkQueryBytes4⟩
      let c2 : PE6 := ⟨.fs (i0 + 1) 0, capChunkQueryBytes4⟩
      let c3 : PE6 := ⟨.fs (i0 + 2) 0, capChunkQueryBytes4⟩
      c0 :: c1 :: c2 :: c3 ::
        walkPlanOnly4 L { w with i := i0 + 4, st := i0 + 3, buf := 0, caps := (idx, i0) :: w.caps } r
    | .G g =>
      let e : PE6 := ⟨.fs w.st g, 32 + w.buf + 8⟩
      e :: walkPlanOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .D 0 => walkPlanOnly4 L w r
    | .D (k + 1) =>
      let i0 := w.i
      let e0 : PE6 := ⟨.fs w.st 0, 32 + w.buf⟩
      let rest : List PE6 := (List.range k).map fun j => ⟨.fs (i0 + j) 0, 32⟩
      e0 :: rest ++ walkPlanOnly4 L { w with i := i0 + k + 1, st := i0 + k, buf := 0 } r
    | .B =>
      let e : PE6 := ⟨.fs w.st 0, 32 + w.buf⟩
      e :: walkPlanOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .pos idx g =>
      let l := L.getD idx default
      let d := l.draws
      let i0 := w.i
      let e0 : PE6 := ⟨.fs w.st g, 32 + w.buf + 8⟩
      let rest : List PE6 := (List.range (d - 1)).map fun j => ⟨.fs (i0 + j) 0, 32⟩
      e0 :: rest ++ walkPlanOnly4 L { w with i := i0 + d, st := i0 + d - 1, buf := 0, pd0 := i0 } r
    | .open4 idx =>
      let l := L.getD idx default
      let p4 := l.path4
      let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
      let entries : List PE6 := (List.range l.nOpen).flatMap fun j =>
        ⟨.leaf, l.leafB⟩ :: (List.range p4).map fun lvl =>
          ⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
            (if lvl + 1 = p4 then some (ce, 32, 2 * p4) else none), nodePayloadBytes4W⟩
      entries ++ walkPlanOnly4 L { w with i := w.i + l.nOpen * (1 + p4) } r

/-- Single-return `K9` (`leanprover/lean4#16973`) openings walker: emits ONLY `List Open4Q` without building
or projecting `List PE6`! -/
private def walkOpensOnly4 (L : List Lev4) : WS4 → List Item4 → List Open4Q
  | _, [] => []
  | w, it :: r =>
    match it with
    | .E k => walkOpensOnly4 L { w with buf := w.buf + 16 * k } r
    | .K k => walkOpensOnly4 L { w with buf := w.buf + 8 * k } r
    | .cap4 idx =>
      let i0 := w.i
      walkOpensOnly4 L { w with i := i0 + 4, st := i0 + 3, buf := 0, caps := (idx, i0) :: w.caps } r
    | .G _ =>
      walkOpensOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .D 0 => walkOpensOnly4 L w r
    | .D (k + 1) =>
      let i0 := w.i
      walkOpensOnly4 L { w with i := i0 + k + 1, st := i0 + k, buf := 0 } r
    | .B =>
      walkOpensOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .pos idx _ =>
      let l := L.getD idx default
      let d := l.draws
      let i0 := w.i
      walkOpensOnly4 L { w with i := i0 + d, st := i0 + d - 1, buf := 0, pd0 := i0 } r
    | .open4 idx =>
      let l := L.getD idx default
      let p4 := l.path4
      let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
      let op : Open4Q := ⟨w.i, l.nOpen, l.leafB, p4, l.ht, w.pd0, l.per, ce⟩
      op :: walkOpensOnly4 L { w with i := w.i + l.nOpen * (1 + p4) } r

/-- Word-aligned `PE6` plan of any 4-ary schedule `s` over levels `L` (single-return, zero tuple projection). -/
def planOnly4 (L : List Lev4) (hdrB : ℕ) (s : List Item4) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, 32 + hdrB⟩ :: walkPlanOnly4 L ⟨2, 1, 0, [], 0⟩ s

/-- Word-aligned `Open4Q` descriptors of any 4-ary schedule `s` over levels `L` (single-return, zero tuple projection). -/
def opensOnly4 (L : List Lev4) (s : List Item4) : List Open4Q :=
  walkOpensOnly4 L ⟨2, 1, 0, [], 0⟩ s

/-- Canonical `PE6` plan of sound 2-OOD `Static-449` `Leaf4` (`b = 0`, `1,226` entries, `aQ = 10`). -/
def planLeaf4_t8 : List PE6 := planOnly4 PLeaf4_t8.levels PLeaf4_t8.hdrLen schedLeaf4_t8

/-- Canonical `Open4Q` descriptors of `Static-449` `Leaf4` (`2` levels: `27 x 8` + `20 x 7`). -/
def opensLeaf4_t8 : List Open4Q := opensOnly4 PLeaf4_t8.levels schedLeaf4_t8

/-- Canonical `PE6` plan of honest 2-child `Static-449` `Pure4` (`b ∈ {1, 2}`, `886` entries, `aQ = 9`). -/
def planPure4_t7 : List PE6 := planOnly4 levsPure4_t7 hdrLenPure4 schedPure4_t7

/-- Canonical `Open4Q` descriptors of `Static-449` `Pure4` (`2` levels: `27 x 8` + `20 x 7`). -/
def opensPure4_t7 : List Open4Q := opensOnly4 levsPure4_t7 schedPure4_t7

/-- Static stream well-formedness for 4-ary word-aligned plans (`0 mod 8` lengths after `q0`,
valid `fs` chain indices, valid `Open4Q` ranges, and `STREAM` fits in `2^16` words). -/
def plan4OkB (P : List PE6) (os : List Open4Q) : Bool :=
  decide (2 ≤ P.length) &&
  (P.getD 0 default == ⟨.q0, 7⟩) &&
  (P.tail.all fun e => e.len % 8 == 0 && decide (e.len ≤ RecursionFast.queryCap)) &&
  (P.zipIdx.all fun x => match x.1.k with
    | .fs st _ => decide (1 ≤ x.2 ∧ st < x.2 ∧ 32 ≤ x.1.len)
    | _ => true) &&
  (os.all fun o => decide (2 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length ∧
    0 < o.per ∧ 0 < o.path4 ∧ o.h = 2 * o.path4 + 6 ∧ o.ce + 4 ≤ o.i0)) &&
  decide (hashedLen6 P ≤ 8 * 2 ^ 16)

/-- Kernel-verified static plan & stream geometry for sound 2-OOD + L1-sc9 `Static-449`
(`M = 21, ht = [22, 20], q = [27, 20], gQ = [21, 20]`) `Leaf4` (`b = 0`) and honest 2-child `Pure4`
(`b ∈ {1, 2}`, `κs = 12`, `S = 3, D = 8`, explicit `Y`):
* `planLeaf4_t8`: `1,226` entries, `hashedLen = 216,192 B`, `nBlk = 1,590` (`+449 = 2,039 <= 2,048` rows), `qlt <= 1,024` (`aQ = 10`);
* `planPure4_t7`: `886` entries, `hashedLen = 158,064 B`, `nBlk = 1,163` (`+449 = 1,612 <= 2,048` rows), `qlt <= 512` (`aQ = 9`)! -/
theorem plans4_verified :
    planLeaf4_t8.length = 1226 ∧
    hashedLen6 planLeaf4_t8 = 216192 ∧
    Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = 1590 ∧
    (qltEntries6F planLeaf4_t8 ⟨0, 0, 0, 0, 16, 6, 10, 0⟩).length ≤ 2 ^ 10 ∧
    plan4OkB planLeaf4_t8 opensLeaf4_t8 = true ∧
    planPure4_t7.length = 886 ∧
    hashedLen6 planPure4_t7 = 158064 ∧
    Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = 1163 ∧
    (qltEntries6F planPure4_t7 ⟨0, 0, 0, 0, 16, 6, 9, 0⟩).length ≤ 2 ^ 9 ∧
    plan4OkB planPure4_t7 opensPure4_t7 = true := by
  decide +kernel

end Lvm6.Inner4Ary
end BroadLvm6Inner4Link
