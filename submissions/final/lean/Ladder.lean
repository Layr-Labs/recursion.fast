import Lvm6Inner4Link
set_option autoImplicit false
namespace Trial.Ladder
open Lvm6.Inner4Ary
open LeanVM.Parameters LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
  Lvm6.TwoLevel Lvm6.Subfield32.Deployed Lvm6.Subfield32.Whir Lvm6.V
open LeanVM.Protocol.Compile hiding Proof
open RecursionFast hiding Word
open Lvm6.Params17B hiding roundN roundD roundA qE jl
open Lvm6.Whir hiding WtE domE tailE2 finE2 wokE lowMsgF hWH_E highF wFolds_fst
open scoped NNReal ENNReal
noncomputable def lane (row : List K) (s : ℕ) : E2 :=
  if s < 49 then lane4KContig 97 row s
  else if s < 64 then 0
  else if s < 96 then lane4KContig 48 row (s-64)
  else if s < 128 && s%8 < 4 then lane4KContig 16 row ((s-96)/8*4+s%8)
  else 0
def params : Whir4Params where
  stackLog := 22
  residualLog := 9
  leaf0Lanes := 97
  stackedJ0 := 128
  ringSwNum := 8
  levels := [(15, 7, 7, 373500, List.replicate 7 (1024, 717072, 370819)),
             (9, 11, 6, 24162, List.replicate 6 (512, 200125, 23322))]
  logCaps := [6, 6]
  queries := [31, 20]
  foldGrind := [16, 16]
  oodGrind := [0, 0]
  queryGrind := [20, 20]
  batchGrind := 17
  lamGrind := 16
noncomputable def mid : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 6 :=
  mid4K lane (2 ^ 48) (2 ^ 64) (2 ^ 44) (2 ^ 48) foldNeedInner4 128
    params.levels 14 7 22 9 6 20 6 31 5 (24162 - 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def lastLevel : FinLvS E2 WtE (2 ^ 20) 6 :=
  fin4K (2 ^ 48) (2 ^ 44) foldNeedInner4
    params.levels 9 6 20 3 20 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
noncomputable def ladder : LadS E2 WtE (2 ^ 22) 7 :=
  .mid mid (.fin lastLevel)
private theorem ladder_ok_of {p : LogCapProfile} (hpL : p.ledgerOK = true)
    (h1895 : 1895 ≤ p.epsIBNum) :
    LadOKS p.εIB_enn ladder (373500 - 7) := by
  have hcheck0 : levelCheckB params.levels 0 foldNeedInner4 = true := by decide +kernel
  have hcheck1 : levelCheckB params.levels 1 foldNeedInner4 = true := by decide +kernel
  have hadmF : 2048 * foldNeedInner4 * 2 ^ 48 ≤ p.epsIBNum * 2 ^ 64 :=
    (show 2048 * foldNeedInner4 * 2 ^ 48 ≤ 1895 * 2 ^ 64 by decide).trans (Nat.mul_le_mul_right _ h1895)
  have hgap1 : 2 ^ 20 * (2 ^ 9 - 1 + 6) < (24162 - 6) * (24162 - 6) := by decide
  have hood0 : 2048 * (jl (2 ^ 20) (24162 - 6) (2 ^ 9 - 1 + 6) *
      (jl (2 ^ 20) (24162 - 6) (2 ^ 9 - 1 + 6) - 1) / 2) * (14 + 1) ^ 2 * (2 ^ 64) ≤
      p.epsIBNum * 2 ^ 192 :=
    (show 2048 * (jl (2 ^ 20) (24162 - 6) (2 ^ 9 - 1 + 6) *
        (jl (2 ^ 20) (24162 - 6) (2 ^ 9 - 1 + 6) - 1) / 2) * (14 + 1) ^ 2 * (2 ^ 64) ≤
        1895 * 2 ^ 192 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hq0 : 2048 * 2 ^ 44 * (((lvOf params.levels 0).2.2.2.1 - 1) ^ 31 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 22) ^ 31 :=
    (show 2048 * 2 ^ 44 * (((lvOf params.levels 0).2.2.2.1 - 1) ^ 31 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 22) ^ 31 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hq1 : 2048 * 2 ^ 44 * (((lvOf params.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
      p.epsIBNum * 2 ^ 64 * (2 ^ 20) ^ 20 :=
    (show 2048 * 2 ^ 44 * (((lvOf params.levels 1).2.2.2.1 - 1) ^ 20 * 2 ^ 128) ≤
        1895 * 2 ^ 64 * (2 ^ 20) ^ 20 by decide +kernel).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1895))
  have hlam0 : 2048 * ((31 + 2) * jl (2 ^ 20) (24162 - 6) (2 ^ 9 - 1 + 6)) * 2 ^ 48 ≤
      p.epsIBNum * 2 ^ 64 :=
    (show 2048 * ((31 + 2) * jl (2 ^ 20) (24162 - 6) (2 ^ 9 - 1 + 6)) * 2 ^ 48 ≤
        1895 * 2 ^ 64 by decide +kernel).trans (Nat.mul_le_mul_right _ h1895)
  have hm0 : MidOKS p.εIB_enn mid (373500 - 7) 1 (domE 20 (by norm_num))
      (2 ^ 9 - 1 + 6) (wokE 9 6) :=
    midOKS_4K hpL lane (by decide) le_rfl (by decide) (by decide) 14 7 22 9 6 20 6 31 5 (24162 - 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcheck0 hadmF (by decide) (by decide) (by decide) hgap1 hood0 hq0 hlam0
  have hf1 : FinOKS p.εIB_enn lastLevel (24162 - 6) :=
    finOKS_4K hpL ((show 1024 ≤ 1895 by decide).trans h1895) (by decide) (by decide) 9 6 20 3 20 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hcheck1 hadmF (by decide) (by decide) (by decide) hq1
  exact ⟨hm0, hf1⟩
theorem ladder_ok : LadOKS profile4_120.εIB_enn ladder (373500 - 7) :=
  ladder_ok_of profile4_120_ledger_ok (by decide)
end Trial.Ladder
