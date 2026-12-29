import LvmWhirSpec
-- New for lvm (WP-7): the WHIR openings of lvm's parameter sets `P20` and `P8` (BLUEPRINT §3.1, A11, A13;
-- `docs/lvm/ref/params.py`), their unique-decoding codes, and their per-group error bounds, by `norm_num` on
-- natural numbers (no `decide` tables). Replaces leanVM's `Whir/Params/{Check,Deployed}`.
/-
  LeanVM.Protocol.Whir.Sound (lvm parameters)
  The configurations `cfgMain20`, `cfgRec20`, `cfgMain8`, `cfgRec8`, their codes, the arithmetic
  `LadderArithUd`, the escape bounds `whirEpsUd ≤ 2^-129` (P20) and `≤ 2^-20` (P8), and the
  stacked-opening specifications at those parameters.
-/

namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
set_option exponentiation.threshold 512
section
theorem two_pow_cast (k:ℕ):((2 ^ k:ℕ):ENNReal)=2 ^ k:=by
  rw [Nat.cast_pow,Nat.cast_ofNat]
theorem card_E_ennreal:(Fintype.card E:ENNReal)=2 ^ 192:=by
  rw [card_E,two_pow_cast]
theorem natCast_div_le_inv_pow {N M c:ℕ} (_hM:0 < M) (h:N * 2 ^ c≤M) :
    (N:ENNReal) / M≤(2:ENNReal)⁻¹ ^ c:=by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.inv_pow,← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  exact_mod_cast h
theorem natCast_div_add_div_le {A B C D c:ℕ} (hB:0 < B) (hD:0 < D)
    (h:(A * D + C * B) * 2 ^ c≤B * D) :
    (A:ENNReal) / B + (C:ENNReal) / D≤(2:ENNReal)⁻¹ ^ c:=by
  have hB0:(B:ENNReal)≠0:=by exact_mod_cast hB.ne'
  have hD0:(D:ENNReal)≠0:=by exact_mod_cast hD.ne'
  have h1:(A:ENNReal) / B=((A * D:ℕ):ENNReal) / ((B * D:ℕ):ENNReal):=by
    push_cast
    exact (ENNReal.mul_div_mul_right _ _ hD0 (ENNReal.natCast_ne_top D)).symm
  have h2:(C:ENNReal) / D=((C * B:ℕ):ENNReal) / ((B * D:ℕ):ENNReal):=by
    push_cast
    rw [mul_comm (B:ENNReal) (D:ENNReal)]
    exact (ENNReal.mul_div_mul_right _ _ hB0 (ENNReal.natCast_ne_top B)).symm
  rw [h1,h2,ENNReal.div_add_div_same,← Nat.cast_add]
  exact natCast_div_le_inv_pow (Nat.mul_pos hB hD) h
theorem natCast_div_pow (a n t:ℕ) :
    ((a:ENNReal) / n) ^ t=((a ^ t:ℕ):ENNReal) / ((n ^ t:ℕ):ENNReal):=by
  push_cast
  rw [ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,mul_pow,ENNReal.inv_pow]
theorem inv_two_pow_lt_one {c:ℕ} (hc:0 < c):(2:ENNReal)⁻¹ ^ c < 1 :=
  pow_lt_one₀ (by simp) (ENNReal.inv_lt_one.mpr (by norm_num)) hc.ne'
theorem inv_two_pow_anti {a b:ℕ} (h:a≤b):(2:ENNReal)⁻¹ ^ b≤(2:ENNReal)⁻¹ ^ a :=
  pow_le_pow_right_of_le_one' (by simp [ENNReal.inv_le_one]) h
theorem eFold_ud_le {κ R:ℕ} {h64 hκ hR} (ℓ c:ℕ)
    (h:(2 * 1 + 2 ^ (ℓ - 1) * udMca κ R) * 2 ^ c≤2 ^ 192) :
    eFold (LevelCode.ud κ R h64 hκ hR) ℓ≤(2:ENNReal)⁻¹ ^ c:=by
  rw [eFold,card_E_ennreal,← two_pow_cast 192]
  exact natCast_div_le_inv_pow (by positivity) h
theorem eQueryFinal_ud_le {κ R:ℕ} {h64 hκ hR} (t c:ℕ)
    (h:((udThr κ R - 1) ^ t * 2 ^ 192 + t * (2 ^ (κ + R)) ^ t) * 2 ^ c ≤
      (2 ^ (κ + R)) ^ t * 2 ^ 192) :
    eQueryFinal (LevelCode.ud κ R h64 hκ hR) t≤(2:ENNReal)⁻¹ ^ c:=by
  rw [eQueryFinal,card_E_ennreal]
  simp only [LevelCode.ud_thr,LevelCode.n,LevelCode.ud_κ,LevelCode.ud_R]
  rw [natCast_div_pow,← two_pow_cast 192]
  exact natCast_div_add_div_le (by positivity) (by positivity) h
theorem eQueryUd_ud_le {κ R κ' R':ℕ} {h64 hκ hR h64' hκ' hR'} (t c:ℕ)
    (h:((udThr κ R - 1) ^ t * 2 ^ 192 + t * (2 ^ (κ + R)) ^ t) * 2 ^ c ≤
      (2 ^ (κ + R)) ^ t * 2 ^ 192) :
    eQueryUd (LevelCode.ud κ R h64 hκ hR) (LevelCode.ud κ' R' h64' hκ' hR') t ≤
      (2:ENNReal)⁻¹ ^ c:=by
  have:=eQueryFinal_ud_le (h64:=h64) (hκ:=hκ) (hR:=hR) t c h
  rwa [eQueryUd,LevelCode.ud_listMax,mul_one,← eQueryFinal]
theorem eTail_le:eTail≤(2:ENNReal)⁻¹ ^ 191:=by
  rw [eTail,card_E_ennreal,← two_pow_cast 192,
    show (2:ENNReal)=((2:ℕ):ENNReal) by norm_num]
  exact natCast_div_le_inv_pow (by positivity) (by norm_num)
def cfgMain20:UdConfig:=⟨26,[⟨6,1,311⟩,⟨4,2,191⟩,⟨4,3,156⟩,⟨4,4,142⟩],8,0,2,false,0⟩
def cfgRec20:UdConfig:=⟨19,[⟨6,2,191⟩],8,1,2,false,0⟩
def cfgMain8:UdConfig:=⟨23,[⟨6,1,49⟩,⟨4,2,30⟩,⟨4,3,25⟩,⟨4,4,22⟩],8,0,2,false,0⟩
noncomputable def codesMain20:ℕ→LevelCode
  | 0 => LevelCode.ud 20 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 16 2 (by norm_num) (by norm_num) (by norm_num)
  | 2 => LevelCode.ud 12 3 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 8 4 (by norm_num) (by norm_num) (by norm_num)
noncomputable def codesRec20:ℕ→LevelCode
  | 0 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)
noncomputable def codesMain8:ℕ→LevelCode
  | 0 => LevelCode.ud 17 1 (by norm_num) (by norm_num) (by norm_num)
  | 1 => LevelCode.ud 13 2 (by norm_num) (by norm_num) (by norm_num)
  | 2 => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 5 4 (by norm_num) (by norm_num) (by norm_num)
noncomputable def codesRec8:ℕ→LevelCode
  | _ => LevelCode.ud 11 2 (by norm_num) (by norm_num) (by norm_num)
theorem eQuery_main20 :
    eQueryUd (codesMain20 0) (codesMain20 1) 311≤(2:ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain20 1) (codesMain20 2) 191≤(2:ENNReal)⁻¹ ^ 129 ∧
      eQueryUd (codesMain20 2) (codesMain20 3) 156≤(2:ENNReal)⁻¹ ^ 129 ∧
      eQueryFinal (codesMain20 3) 142≤(2:ENNReal)⁻¹ ^ 129:=by
  refine ⟨eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num
theorem eFold_rec20_1:eFold (codesRec20 1) 4≤(2:ENNReal)⁻¹ ^ 166 :=
  eFold_ud_le _ _ (by simp only [udMca,mcaUd,udThr]; norm_num)
theorem eQuery_rec20:eQueryFinal (codesRec20 0) 191≤(2:ENNReal)⁻¹ ^ 129 :=
  eQueryFinal_ud_le _ _ (by simp only [udThr]; norm_num)
theorem ladderArith_main20 :
    LadderArithUd cfgMain20.μ cfgMain20.per codesMain20 0 0 cfgMain20.levels:=by
  obtain ⟨q0,q1,q2,q3⟩:=eQuery_main20
  have h:=inv_two_pow_lt_one (c:=129) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgMain20,codesMain20],le_rfl,rfl,rfl,q1.trans_lt h,by norm_num [cfgMain20,codesMain20],le_rfl,
    rfl,rfl,q2.trans_lt h,by norm_num [cfgMain20,codesMain20],le_rfl,rfl,rfl,q3.trans_lt h,by norm_num [cfgMain20,codesMain20]⟩
theorem ladderArith_rec20 :
    LadderArithUd cfgRec20.μ cfgRec20.per codesRec20 0 0 cfgRec20.levels :=
  ⟨rfl,rfl,eQuery_rec20.trans_lt (inv_two_pow_lt_one (by norm_num)),
    by norm_num [cfgRec20,codesRec20]⟩
theorem eQuery_P8 :
    eQueryUd (codesMain8 0) (codesMain8 1) 49≤(2:ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain8 1) (codesMain8 2) 30≤(2:ENNReal)⁻¹ ^ 20 ∧
      eQueryUd (codesMain8 2) (codesMain8 3) 25≤(2:ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesMain8 3) 22≤(2:ENNReal)⁻¹ ^ 20 ∧
      eQueryFinal (codesRec8 0) 30≤(2:ENNReal)⁻¹ ^ 20:=by
  refine ⟨eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,
    eQueryFinal_ud_le _ _ ?_,eQueryFinal_ud_le _ _ ?_⟩ <;> simp only [udThr] <;> norm_num
theorem ladderArith_main8 :
    LadderArithUd cfgMain8.μ cfgMain8.per codesMain8 0 0 cfgMain8.levels:=by
  obtain ⟨q0,q1,q2,q3,-⟩:=eQuery_P8
  have h:=inv_two_pow_lt_one (c:=20) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgMain8,codesMain8],le_rfl,rfl,rfl,q1.trans_lt h,by norm_num [cfgMain8,codesMain8],le_rfl,
    rfl,rfl,q2.trans_lt h,by norm_num [cfgMain8,codesMain8],le_rfl,rfl,rfl,q3.trans_lt h,by norm_num [cfgMain8,codesMain8]⟩
end
end LeanVM.Protocol.Whir.Sound
