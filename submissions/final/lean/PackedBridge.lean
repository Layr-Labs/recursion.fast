import PackedField
import LvmFieldE2Correct
namespace Quad.Tasks.V15.Restore
open RecursionFast Lvm
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
def invX:FK:=⟨0x800000000000000d⟩
theorem invX_x:invX * FK.x=1:=by decide +kernel
def fromWire (lo hi:FK):FE2:=⟨lo,hi * invX⟩
end Quad.Tasks.V15.Restore
section SourceSuffixCheckBridge
namespace SuffixCheckBridge
open Lvm Quad.Tasks.Inner.Physical Quad.Tasks.OuterSetup.Geometry.EC Binary
open Quad.Tasks.V15.Restore Polynomial
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 4000000
set_option autoImplicit false
theorem factor_eq:factor=polynomial:=by
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le factor_monic _ factor_dvd
  · rw [factor_degree,polynomial_degree]
  · rw [polynomial,add_assoc,add_assoc,add_assoc]
    apply monic_X_pow_add
    compute_degree!
def primeMap:ZMod 2 →+* FK:=ZMod.castHom (dvd_refl 2) FK
theorem root_eq:eval₂ primeMap FK.x factor=0:=by
  rw [factor_eq,polynomial]
  simp only [eval₂_add,eval₂_one,eval₂_pow,eval₂_X]
  decide +kernel
def readBase:K →+* FK:=AdjoinRoot.lift primeMap FK.x root_eq
theorem readBase_x:readBase x=FK.x:=AdjoinRoot.lift_root root_eq
def base:FK ≃+* K:=(RingEquiv.ofBijective readBase
  ((Nat.bijective_iff_injective_and_card _).mpr ⟨readBase.injective,
    by rw [Nat.card_eq_fintype_card,card,FK.nat_card_FK]⟩)).symm
theorem base_x:base FK.x=x:=(base.symm_apply_eq.mp readBase_x).symm
theorem pow_bits (j:Fin 64):(FK.x ^ j.val).val.toNat=2^j.val:=by
  have step : ∀ k:Fin 63, FK.mulN (2^k.val) FK.x.val.toNat = 2^(k.val+1) := by
    decide +kernel
  obtain ⟨j,hj⟩ := j
  change (FK.x ^ j).val.toNat=2^j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, FK.mul_toNat, ih (Nat.lt_of_succ_lt hj)]
    exact step ⟨j,Nat.lt_of_succ_lt_succ hj⟩
theorem next_bits (n d:Nat) :
    n % 2^(d+1)=(n % 2^d) ^^^ (if n.testBit d then 2^d else 0):=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_mod_two_pow]
  by_cases hj:j < d
  · simp [hj,show j < d+1 by omega]
    split <;> simp [show d≠j by omega]
  by_cases he:j=d
  · subst j
    cases n.testBit d <;> simp
  simp [hj,show ¬j < d+1 by omega]
  split <;> simp [show d≠j by omega]
theorem bits (n d:Nat) (hd:d≤64) :
    (readBase (word x (n % 2^d))).val.toNat=n % 2^d:=by
  induction d with
  | zero => rw [pow_zero,Nat.mod_one,word_zero,map_zero]; rfl
  | succ d ih =>
    have hp:word x (2^d)=x^d:=by
      clear ih hd
      induction d with
      | zero => simp [word_one]
      | succ d h => rw [pow_succ',word_shift,h,pow_succ']
    rw [next_bits,word_xor,map_add,FK.add_toNat,ih (by omega)]
    cases n.testBit d
    · simp [word_zero,show (0:FK).val.toNat=0 by rfl]
    · simp only [ite_true,hp,map_pow,readBase_x]
      rw [pow_bits ⟨d,by omega⟩]
theorem base_word (u:FK):base u=word x u.val.toNat:=by
  apply readBase.injective
  have e:readBase (base u)=u:=base.symm_apply_apply u
  rw [e,FK.eq_iff_toNat]
  have h:=bits u.val.toNat 64 le_rfl
  rw [Nat.mod_eq_of_lt u.val.toNat_lt] at h
  exact h.symm
def translate (a:FE2):F :=
  inclusion (base a.re) + nativeRoot * inclusion (base a.im)
theorem translate_add (a b:FE2):translate (a+b)=translate a + translate b:=by
  change inclusion (base (a.re + b.re)) + nativeRoot * inclusion (base (a.im+b.im))=_
  simp only [translate,map_add]
  ring
theorem translate_mul (a b:FE2):translate (a*b)=translate a * translate b:=by
  change inclusion (base (a.re*b.re + a.im*b.im)) + nativeRoot *
    inclusion (base ((a.re+a.im)*(b.re+b.im)+a.re*b.re+a.im*b.im+FK.x*(a.im*b.im)))=_
  simp only [translate,map_mul,map_add,base_x]
  linear_combination
    -(inclusion (base a.im) * inclusion (base b.im)) * native_relation +
    (nativeRoot * (inclusion (base a.re) * inclusion (base b.re) +
      inclusion (base a.im) * inclusion (base b.im))) * (CharTwo.two_eq_zero (R:=F))
def lift:FE2 →+* F where
  toFun:=translate
  map_one':=by
    change inclusion (base 1) + nativeRoot * inclusion (base 0)=1
    simp
  map_zero':=by
    change inclusion (base 0) + nativeRoot * inclusion (base 0)=0
    simp
  map_add':=translate_add
  map_mul':=translate_mul
def coordinateBasis:FE2 ≃ FK × FK where
  toFun a:=(a.re,a.im)
  invFun p:=⟨p.1,p.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
def iso:FE2 ≃+* F:=RingEquiv.ofBijective lift
  ((Nat.bijective_iff_injective_and_card _).mpr ⟨lift.injective,by
    rw [Nat.card_congr coordinateBasis,Nat.card_prod,FK.nat_card_FK,Nat.card_eq_fintype_card,cardF]
    decide⟩)
theorem iso_eq (a:FE2) :
    iso a=inclusion (base a.re) + nativeRoot * inclusion (base a.im):=rfl
theorem iso_wire (lo hi:FK) :
    iso (fromWire lo hi)=pair (val lo.val.toFin,val hi.val.toFin):=by
  change inclusion (base lo) + nativeRoot * inclusion (base (hi*invX)) =
    inclusion (word x lo.val.toNat) + alpha * inclusion (word x hi.val.toNat)
  rw [← base_word,← base_word,nativeRoot,← base_x,map_mul,map_mul]
  have hx:inclusion (base invX) * inclusion (base FK.x)=1:=by
    rw [← map_mul,← map_mul,invX_x,map_one,map_one]
  linear_combination (alpha * inclusion (base hi)) * hx
end
end SuffixCheckBridge
end SourceSuffixCheckBridge
