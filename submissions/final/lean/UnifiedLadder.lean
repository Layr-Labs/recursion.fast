import Lvm6Inner4Link

set_option autoImplicit false
namespace Packed674.Unified
open Lvm6.Inner4Ary
open LeanVM.Parameters LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
  Lvm6.TwoLevel Lvm6.Subfield32.Deployed Lvm6.Subfield32.Whir Lvm6.V
open LeanVM.Protocol.Compile hiding Proof
open RecursionFast hiding Word
open Lvm6.Params17B hiding roundN roundD roundA qE jl
open Lvm6.Whir hiding WtE domE tailE2 finE2 wokE lowMsgF hWH_E highF wFolds_fst
open scoped NNReal ENNReal

/-- The extra high selector puts the node at 0 and the tree at 1.
    Both rows are committed together, in reverse active-lane order.
    The tree mask drops unused high slots only. -/
noncomputable def lane (row : List K) (s : ℕ) : E2 :=
  if s < 128 then lane4KContig 98 (row.drop 96) s
  else lane4KTree96 (row.take 96) (s - 128)

/-- The first fold takes eight variables. The second level is unchanged.
    Admission reserves up to 128 stacked claims and 8 ring-switch terms. -/
def params : Whir4Params where
  stackLog := 22
  residualLog := 9
  leaf0Lanes := 194
  stackedJ0 := 128
  ringSwNum := 8
  levels := [(14, 8, 8, 265000, List.replicate 8 (512, 366173, 263000)),
             (9, 11, 5, 24137, [(512, 203616, 23503), (512, 201188, 23503),
              (512, 199055, 23503), (512, 197137, 23503), (512, 195383, 23504)])]
  logCaps := [6, 6]
  queries := [27, 20]
  foldGrind := [16, 16]
  oodGrind := [0, 0]
  queryGrind := [21, 20]
  batchGrind := 17
  lamGrind := 16

theorem admitted : whirOK4 params epsIBNum4_120 = true := by decide +kernel

theorem list_bounds : listOf4 (params.levels.getD 0 default) = 708 ∧
    listOf4 (params.levels.getD 1 default) = 599 := by decide +kernel

noncomputable def mid : MidLvS E2 WtE (2 ^ 22) 8 (2 ^ 20) 5 :=
  mid4K lane (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64
    params.levels 13 8 22 9 5 20 5 27 5 (24137 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def lastLevel : FinLvS E2 WtE (2 ^ 20) 5 :=
  fin4K (2 ^ 48) (2 ^ 44) foldNeedInner4
    params.levels 9 5 20 3 20 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

noncomputable def ladder : LadS E2 WtE (2 ^ 22) 8 :=
  .mid mid (.fin lastLevel)

private theorem ladder_ok_of {p : LogCapProfile} (hpL : p.ledgerOK = true)
    (h1895 : 1895 ≤ p.epsIBNum) :
    LadOKS p.εIB_enn ladder (265000 - 8) := by
  have hcheck0 : levelCheckB params.levels 0 foldNeedInner4 = true := by decide +kernel
  have hcheck1 : levelCheckB params.levels 1 foldNeedInner4 = true := by decide +kernel
  have hadmF : 2048 * foldNeedInner4 * 2 ^ 48 ≤ p.epsIBNum * 2 ^ 64 :=
    (show 2048 * foldNeedInner4 * 2 ^ 48 ≤ 1895 * 2 ^ 64 by decide).trans (Nat.mul_le_mul_right _ h1895)
  have hgap1 : 2 ^ 20 * (2 ^ 9 - 1 + 5) < (24137 - 5) * (24137 - 5) := by decide
  have hood0 : 2048 * (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) *
      (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
      p.epsIBNum * 2 ^ 192 :=
    (show 2048 * (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) *
        (jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5) - 1) / 2) * (13 + 1) ^ 2 * (2 ^ 64) ≤
        1895 * 2 ^ 192 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hq0 : 2048 * 2 ^ 43 * (((lvOf params.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 22) ^ 27 :=
    (show 2048 * 2 ^ 43 * (((lvOf params.levels 0).2.2.2.1 - 1) ^ 27 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 22) ^ 27 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hq1 : 2048 * 2 ^ 44 * (((lvOf params.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 20) ^ 20 :=
    (show 2048 * 2 ^ 44 * (((lvOf params.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 20) ^ 20 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hlam0 : 2048 * ((27 + 2) * jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 48 ≤
      p.epsIBNum * 2 ^ 64 :=
    (show 2048 * ((27 + 2) * jl (2 ^ 20) (24137 - 5) (2 ^ 9 - 1 + 5)) * 2 ^ 48 ≤
        1895 * 2 ^ 64 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hm0 : MidOKS p.εIB_enn mid (265000 - 8) 1 (domE 20 (by norm_num))
      (2 ^ 9 - 1 + 5) (wokE 9 5) :=
    midOKS_4K hpL lane (by decide) le_rfl (by decide) (by decide) 13 8 22 9 5 20 5 27 5 (24137 - 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcheck0 hadmF (by decide) (by decide) (by decide) hgap1 hood0 hq0 hlam0
  have hf1 : FinOKS p.εIB_enn lastLevel (24137 - 5) :=
    finOKS_4K hpL ((show 1024 ≤ 1895 by decide).trans h1895) (by decide) (by decide) 9 5 20 3 20 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hcheck1 hadmF (by decide) (by decide) (by decide) hq1
  exact ⟨hm0, hf1⟩

theorem ladder_ok : LadOKS profile4_120.εIB_enn ladder (265000 - 8) :=
  ladder_ok_of profile4_120_ledger_ok (by decide)

end Packed674.Unified
