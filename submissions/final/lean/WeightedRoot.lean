import LvmFieldE2
import LvmFieldE2Correct
set_option autoImplicit false
namespace WeightedFamily
open LeanVM.Parameters Lvm
def sqrtE2 (x:E2):E2:=x ^ 2 ^ 127
theorem sqrtE2_sq (x:E2):sqrtE2 x ^ 2=x:=by
  unfold sqrtE2
  rw [← pow_mul,← pow_succ]
  have h:=FiniteField.pow_card x
  rwa [card_E2] at h
def iterSqFE2:ℕ→FE2→FE2
  | 0,x => x
  | k + 1,x => iterSqFE2 k (FE2.sq x)
theorem toE2_iterSqFE2 : ∀ (k:ℕ) (x:FE2),FE2.toE2 (iterSqFE2 k x)=FE2.toE2 x ^ 2 ^ k
  | 0,x => by simp [iterSqFE2]
  | k + 1,x => by
    rw [iterSqFE2,toE2_iterSqFE2 k (FE2.sq x),FE2.toE2_sq,← sq,← pow_mul,mul_comm 2,← pow_succ]
def sqrtFE2 (x:FE2):FE2:=iterSqFE2 127 x
theorem toE2_sqrtFE2 (x:FE2):FE2.toE2 (sqrtFE2 x)=sqrtE2 (FE2.toE2 x) :=
  toE2_iterSqFE2 127 x
theorem sqrtE2_one:sqrtE2 1=1:=one_pow _
theorem sqrtE2_zero:sqrtE2 0=0:=zero_pow (by positivity)
end WeightedFamily
