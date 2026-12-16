import FocusDynamic
import ProjectedMachineLookup
import LvmXDecCost
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
lemma little_ofLE (xs : List UInt8) : ofLE xs = little xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change a.toNat + 256*ofLE xs = _;rw [ih,little]

lemma little_drop (xs : List UInt8) (k : ℕ) :
    little (xs.drop k) = little xs / 2^(8*k) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp [little]
    | cons a xs =>
      rw [List.drop_succ_cons,ih,little,Nat.mul_succ,pow_add,Nat.mul_comm (2^(8*k)),← Nat.div_div_eq_div_mul]
      have : (a.toNat + 256 * little xs) / 2^8 = little xs := by have := a.toNat_lt;omega
      rw [this]

lemma little_take (xs : List UInt8) (k : ℕ) :
    little (xs.take k) = little xs % 2^(8*k) := by
  have sum : little xs = little (xs.take k) + 2^(8*k) * little (xs.drop k) := by
    induction k generalizing xs with
    | zero => simp [little]
    | succ k ih =>
      cases xs with
      | nil => simp [little]
      | cons a xs =>
        rw [little,List.take_succ_cons,little,List.drop_succ_cons,Nat.mul_succ,pow_add]
        conv => lhs; rw [ih xs]
        ring
  have lt := (little_bound (xs.take k)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 8 (List.length_take_le _ _)))
  nth_rw 1 [show little xs % 2^(8*k) = little (xs.take k) % 2^(8*k) by
    conv => lhs;rw [sum,Nat.add_mul_mod_self_left]]
  exact (Nat.mod_eq_of_lt lt).symm

theorem packed_lane (x : Digest) (j : ℕ) (hj : j < 4) :
    ((packBytes x.toList).getD j 0).toNat = lane (asWord x).val (64*j) := by
  rw [cr_pk_getD,ite_eq_left (by simp;omega),little_ofLE,little_take,little_drop]
  simp only [lane,asWord,toWord,BitVec.toNat_ofNat,Nat.mod_mod,show 8*(8*j)=64*j by ring]

lemma mask_packed (x : Digest) (j : ℕ) (hj : j < 4) (b : ℕ) :
    (packBytes x.toList).getD j 0 &&& laneMask b (64*j) = (packBytes (masked b x).toList).getD j 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [laneMask,mask_low _ _ (min_le_left _ _),packed_lane x j hj,packed_lane _ j hj,lane_mask,mask_keep]
  rfl

theorem pack_masked (x : Digest) (b : ℕ) (hb : 128 ≤ b) :
    let z := packBytes x.toList
    z.take 2 ++ [z.getD 2 0 &&& laneMask b 128,z.getD 3 0 &&& laneMask b 192] =
      packBytes (masked b x).toList := by
  have four (d : Digest) : (packBytes d.toList).length = 4 := by simp [packBytes_length]
  have first : (packBytes x.toList).take 2 = (packBytes (masked b x).toList).take 2 := by
    apply List.ext_getElem
    · simp [four]
    intro i hi hi'
    rw [List.getElem_take,List.getElem_take]
    simp only [List.length_take,four] at hi
    have eq := mask_packed x i (by omega) b
    rw [laneMask,min_eq_left (show 64 ≤ b - 64*i by omega),
      show toWord (2^64-1) = BitVec.allOnes 64 from rfl,BitVec.and_allOnes,
      List.getD_eq_getElem _ _ (by rw [four];omega),List.getD_eq_getElem _ _ (by rw [four];omega)] at eq
    exact eq
  dsimp only
  rw [first,mask_packed x 2 (by decide),mask_packed x 3 (by decide)]
  generalize hz : packBytes (masked b x).toList = z
  have len := four (masked b x)
  rw [hz] at len
  match z,len with
  | [_,_,_,_], _ => rfl
#print axioms pack_masked
end Lvm6.FocusWire
