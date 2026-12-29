import LvmWhirParams24
/-
  LeanVM.Protocol.Whir.Sound (lvm2 S2 parameters with grinding)
  The configurations `cfgMain24G`, `cfgRec20G` (P20, g = 14) and `cfgMain23G`, `cfgRec18G` (P8,
  g = 4), the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), the arithmetic and
  the stacked-opening specifications. The codes are `LvmWhirParams24`'s and v1's: grinding changes
  only the query counts.
-/

namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
set_option exponentiation.threshold 512
section
theorem disc_le {x:ENNReal} {c:ℕ} (g:ℕ) (h:x≤(2:ENNReal)⁻¹ ^ c) :
    (2:ENNReal)⁻¹ ^ g * x≤(2:ENNReal)⁻¹ ^ (g + c):=by
  rw [pow_add]; gcongr
def cfgMain24G:UdConfig:=⟨24,[⟨6,1,278⟩,⟨4,2,170⟩,⟨4,3,139⟩],8,0,3,false,14⟩
def cfgRec20G:UdConfig:=⟨19,[⟨6,2,170⟩,⟨4,3,139⟩],8,1,2,false,14⟩
def cfgMain23G:UdConfig:=⟨23,[⟨6,1,39⟩,⟨4,2,24⟩,⟨4,3,20⟩],8,0,3,false,4⟩
def cfgRec18G:UdConfig:=⟨18,[⟨6,2,24⟩,⟨4,3,20⟩],8,1,2,false,4⟩
theorem eQuery_main24G :
    eQueryUd (codesMain24 0) (codesMain24 1) 278≤(2:ENNReal)⁻¹ ^ 115 ∧
      eQueryUd (codesMain24 1) (codesMain24 2) 170≤(2:ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesMain24 2) 139≤(2:ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesRec20 0) 170≤(2:ENNReal)⁻¹ ^ 115:=by
  refine ⟨eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num
theorem eQuery_rec20G :
    eQueryUd (codesRec20 0) (codesRec20 1) 170≤(2:ENNReal)⁻¹ ^ 115 ∧
      eQueryFinal (codesRec20 1) 139≤(2:ENNReal)⁻¹ ^ 115 :=
  ⟨eQueryUd_ud_le _ _ (by simp only [udThr]; norm_num),eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)⟩
theorem ladderArith_main24G :
    LadderArithUd cfgMain24G.μ cfgMain24G.per codesMain24 0 0 cfgMain24G.levels:=by
  obtain ⟨q0,q1,q2,-⟩:=eQuery_main24G
  have h:=inv_two_pow_lt_one (c:=115) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgMain24G,codesMain24],le_rfl,
    rfl,rfl,q1.trans_lt h,by norm_num [cfgMain24G,codesMain24],le_rfl,
    rfl,rfl,q2.trans_lt h,by norm_num [cfgMain24G,codesMain24]⟩
theorem ladderArith_rec20G :
    LadderArithUd cfgRec20G.μ cfgRec20G.per codesRec20 0 0 cfgRec20G.levels:=by
  obtain ⟨q0,q1⟩:=eQuery_rec20G
  have h:=inv_two_pow_lt_one (c:=115) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgRec20G,codesRec20],le_rfl,rfl,rfl,q1.trans_lt h,
    by norm_num [cfgRec20G,codesRec20]⟩
theorem eQuery_P8G :
    eQueryUd (codesMain23 0) (codesMain23 1) 39≤(2:ENNReal)⁻¹ ^ 16 ∧
      eQueryUd (codesMain23 1) (codesMain23 2) 24≤(2:ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesMain23 2) 20≤(2:ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesRec18 0) 24≤(2:ENNReal)⁻¹ ^ 16:=by
  refine ⟨eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,eQueryFinal_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num
theorem eQuery_rec18G :
    eQueryUd (codesRec18 0) (codesRec18 1) 24≤(2:ENNReal)⁻¹ ^ 16 ∧
      eQueryFinal (codesRec18 1) 20≤(2:ENNReal)⁻¹ ^ 16 :=
  ⟨eQueryUd_ud_le _ _ (by simp only [udThr]; norm_num),eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)⟩
theorem ladderArith_main23G :
    LadderArithUd cfgMain23G.μ cfgMain23G.per codesMain23 0 0 cfgMain23G.levels:=by
  obtain ⟨q0,q1,q2,-⟩:=eQuery_P8G
  have h:=inv_two_pow_lt_one (c:=16) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgMain23G,codesMain23],le_rfl,
    rfl,rfl,q1.trans_lt h,by norm_num [cfgMain23G,codesMain23],le_rfl,
    rfl,rfl,q2.trans_lt h,by norm_num [cfgMain23G,codesMain23]⟩
theorem ladderArith_rec18G :
    LadderArithUd cfgRec18G.μ cfgRec18G.per codesRec18 0 0 cfgRec18G.levels:=by
  obtain ⟨q0,q1⟩:=eQuery_rec18G
  have h:=inv_two_pow_lt_one (c:=16) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgRec18G,codesRec18],le_rfl,rfl,rfl,q1.trans_lt h,
    by norm_num [cfgRec18G,codesRec18]⟩
end
end LeanVM.Protocol.Whir.Sound
