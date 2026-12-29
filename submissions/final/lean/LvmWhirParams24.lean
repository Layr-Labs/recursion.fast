import LvmWhirParams
/-
  LeanVM.Protocol.Whir.Sound (lvm2 S2 parameters)
  The configurations `cfgMain24`, `cfgMain23`, `cfgRec18`, their codes, the arithmetic
  `LadderArithUd`, the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), and the
  stacked-opening specifications at those parameters. `C_rec` at P20 stays v1's `cfgRec20`.
-/

namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
set_option exponentiation.threshold 512
section
def cfgMain24:UdConfig:=⟨24,[⟨6,1,311⟩,⟨4,2,191⟩,⟨4,3,156⟩],8,0,2,false,0⟩
def cfgMain23:UdConfig:=⟨23,[⟨6,1,49⟩,⟨4,2,30⟩,⟨4,3,25⟩],8,0,2,false,0⟩
def cfgRec18:UdConfig:=⟨18,[⟨6,2,30⟩],8,1,2,false,0⟩
noncomputable def codesMain24:ℕ→LevelCode
  | 0 => LevelCode.ud 18 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 14 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 10 3 (by norm_num) (by norm_num) (by norm_num)
noncomputable def codesMain23:ℕ→LevelCode
  | 0 => LevelCode.ud 17 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)
noncomputable def codesRec18:ℕ→LevelCode
  | 0 => LevelCode.ud 12 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 8 3 (by norm_num) (by norm_num) (by norm_num)
theorem eQuery_main24 :
    eQueryUd (codesMain24 0) (codesMain24 1) 311≤(2:ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain24 1) (codesMain24 2) 191≤(2:ENNReal)⁻¹ ^ 129 ∧
      eQueryFinal (codesMain24 2) 156≤(2:ENNReal)⁻¹ ^ 129:=by
  refine ⟨eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,eQueryFinal_ud_le _ _ ?_⟩ <;>
    simp only [udThr] <;> norm_num
theorem ladderArith_main24 :
    LadderArithUd cfgMain24.μ cfgMain24.per codesMain24 0 0 cfgMain24.levels:=by
  obtain ⟨q0,q1,q2⟩:=eQuery_main24
  have h:=inv_two_pow_lt_one (c:=129) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgMain24,codesMain24],le_rfl,
    rfl,rfl,q1.trans_lt h,by norm_num [cfgMain24,codesMain24],le_rfl,
    rfl,rfl,q2.trans_lt h,by norm_num [cfgMain24,codesMain24]⟩
theorem eQuery_P8s2 :
    eQueryUd (codesMain23 0) (codesMain23 1) 49≤(2:ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain23 1) (codesMain23 2) 30≤(2:ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesMain23 2) 25≤(2:ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesRec18 0) 30≤(2:ENNReal)⁻¹ ^ 20:=by
  refine ⟨eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num
theorem ladderArith_main23 :
    LadderArithUd cfgMain23.μ cfgMain23.per codesMain23 0 0 cfgMain23.levels:=by
  obtain ⟨q0,q1,q2,-⟩:=eQuery_P8s2
  have h:=inv_two_pow_lt_one (c:=20) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgMain23,codesMain23],le_rfl,
    rfl,rfl,q1.trans_lt h,by norm_num [cfgMain23,codesMain23],le_rfl,
    rfl,rfl,q2.trans_lt h,by norm_num [cfgMain23,codesMain23]⟩
theorem ladderArith_rec18 :
    LadderArithUd cfgRec18.μ cfgRec18.per codesRec18 0 0 cfgRec18.levels :=
  ⟨rfl,rfl,eQuery_P8s2.2.2.2.trans_lt (inv_two_pow_lt_one (by norm_num)),
    by norm_num [cfgRec18,codesRec18]⟩
end
end LeanVM.Protocol.Whir.Sound
