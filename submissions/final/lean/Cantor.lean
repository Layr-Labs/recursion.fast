import UnifiedOpening
import Ladder
set_option autoImplicit false
namespace Trial.Ladder
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal
open Lvm6.Inner4Ary.Whir4Ext (ε4 ε4_lt_one mid4KStd fin4KStd
  vals4KStd fv4KStd hglue_E2Std_2L den_wGlueE2Std_2L lad4PStd lad4SpecStd)
noncomputable def initial : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 6 :=
  mid4KStd lane (2 ^ 48) (2 ^ 64) (2 ^ 44) (2 ^ 48) foldNeedInner4 128
    params.levels 14 7 22 9 6 20 6 31 5 (24162 - 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
open private Packed674.Unified.hread_vals4KStd Packed674.Unified.hread_fv4KStd
  Packed674.Unified.midOKS_transfer Packed674.Unified.finOKS_transfer from UnifiedOpening
noncomputable def lastStd : FinLvS E2 WtE (2 ^ 20) 6 :=
  fin4KStd (2 ^ 48) (2 ^ 44) foldNeedInner4
    params.levels 9 6 20 3 20 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private theorem initial_ok_120 :
    MidOKS ε4 initial (373500 - 7) 1 (domE 20 (by norm_num)) (2 ^ 9 - 1 + 6) (wokE 9 6) :=
  Packed674.Unified.midOKS_transfer ladder_ok.1 rfl rfl rfl rfl rfl rfl rfl
    (Eq.refl 32774) (Eq.refl 517) (Eq.refl 15) (Eq.refl 31) rfl rfl rfl
    (fun cs c hl => word4K_append lane 0 (0 + 7) 22 cs c hl)
    (fun rs h₀ _ ps rows hans hi => Packed674.Unified.hread_vals4KStd lane 0 22 7 15 (by norm_num) rs h₀ ps rows hans hi)
    (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
    (fun w hw rs o => hglue_E2Std_2L (by norm_num) w hw rs o)
    (fun w hw rs o =>
      den_wGlueE2Std_2L 14 7 22 9 6 20 6 31 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 7 rs w) (by rw [wFolds_fst]; exact hw.1) o)
private theorem lastStd_ok_120 :
    FinOKS ε4 lastStd (24162 - 6) :=
  have heSum : eSum E2 2 ≤ ε4 := eSum2_le_profile (p := profile4_120) (by decide)
  have heSumLt : eSum E2 2 < 1 := heSum.trans_lt ε4_lt_one
  Packed674.Unified.finOKS_transfer ladder_ok.2 rfl rfl rfl rfl (Eq.refl 517) (Eq.refl 20)
    (fun h₀ _ rs ps rows hans => Packed674.Unified.hread_fv4KStd lane4E2 1 20 6 (by norm_num) rs h₀ ps rows hans)
    (fun w σ hw rs s => hchk_E (by norm_num) (by decide) heSumLt heSum w hw σ rs s)
noncomputable def openingSpec (w : WtE.Wt (0 + 7)) (hw : initial.WOK w) (σ : E2) :=
  lad4SpecStd initial lastStd (373500 - 7) initial_ok_120 lastStd_ok_120 rfl w hw σ
end Trial.Ladder
