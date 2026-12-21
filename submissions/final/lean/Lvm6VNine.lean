-- A two-level Karatsuba decomposition of the low carry-less product.
import Lvm6VMulB

set_option autoImplicit false

namespace Lvm6.V.Nine

open Lvm Lvm.FK Polynomial

private theorem bComm (x y : UInt64) : bmul64 x y = bmul64 y x := by
  apply P_inj
  ext n
  by_cases hn : n < 64
  · rw [bmul64_eq_lo, bmul64_eq_lo, coeff_clmul64_lo _ _ hn, coeff_clmul64_lo _ _ hn, mul_comm]
  · rw [coeff_P_of_ge _ (by omega), coeff_P_of_ge _ (by omega)]

private theorem bXor (x y z : UInt64) : bmul64 (x ^^^ y) z = bmul64 x z ^^^ bmul64 y z := by
  apply P_inj
  ext n
  by_cases hn : n < 64
  · simp only [P_xor, coeff_add, bmul64_eq_lo, coeff_clmul64_lo _ _ hn, add_mul]
  · rw [coeff_P_of_ge _ (by omega), coeff_P_of_ge _ (by omega)]

private theorem bXorR (x y z : UInt64) : bmul64 x (y ^^^ z) = bmul64 x y ^^^ bmul64 x z := by
  rw [bComm, bXor, bComm y x, bComm z x]

private theorem bShift (k : ℕ) (hk : k ≤ 64) (s r : UInt64)
    (hs : ∀ x : UInt64, (x <<< s).toBitVec = x.toBitVec <<< k)
    (hr : ∀ x : UInt64, (x >>> r).toBitVec = x.toBitVec >>> (64 - k))
    (x y : UInt64) : bmul64 (x <<< s) y = bmul64 x y <<< s := by
  apply P_inj
  ext n
  by_cases hn : n < 64
  · rw [bmul64_eq_lo, coeff_clmul64_lo _ _ hn, P_shiftLeft x k hk (hs x) (hr x),
        P_shiftLeft _ k hk (hs _) (hr _), sub_mul, mul_assoc (X ^ 64), mul_right_comm (P x)]
    simp only [coeff_sub, coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_gt hn), sub_zero, coeff_mul_X_pow']
    split
    · rw [bmul64_eq_lo, coeff_clmul64_lo _ _ (by omega)]
    · rfl
  · rw [coeff_P_of_ge _ (by omega), coeff_P_of_ge _ (by omega)]

private theorem xorTrim (a b c d : UInt64) :
    a ^^^ b ^^^ (a ^^^ c ^^^ (d ^^^ b)) = c ^^^ d := by
  calc
    _ = a ^^^ a ^^^ (b ^^^ b) ^^^ (c ^^^ d) := by ac_rfl
    _ = _ := by simp

@[inline] def join (s a b m : UInt64) : UInt64 :=
  a ^^^ ((a ^^^ b ^^^ m ^^^ (b <<< s)) <<< s)

private theorem karatsuba (s x y u v : UInt64)
    (h : ∀ x y : UInt64, bmul64 (x <<< s) y = bmul64 x y <<< s) :
    join s (bmul64 x u) (bmul64 y v) (bmul64 (x ^^^ y) (u ^^^ v)) =
      bmul64 (x ^^^ (y <<< s)) (u ^^^ (v <<< s)) := by
  have hr (a b : UInt64) : bmul64 a (b <<< s) = bmul64 a b <<< s := by
    rw [bComm, h, bComm]
  simp only [join, bXor, bXorR]
  rw [xorTrim]
  simp only [h, hr, UInt64.shiftLeft_xor]
  ac_rfl

private theorem xorAnd (x y z : UInt64) : (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases z.toBitVec.getLsbD i <;> simp

private theorem splitMask (x m s : UInt64) :
    ((x >>> s) &&& m) <<< s = x &&& (m <<< s) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_and,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : i < (s.toBitVec % 64).toNat
  · rw [decide_eq_true h]
    simp
  · rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)]
    rw [decide_eq_false h]
    simp

private theorem splitWord (x m s : UInt64) :
    (x &&& m) ^^^ ((x >>> s) &&& m) <<< s = x &&& (m ^^^ (m <<< s)) := by
  rw [splitMask, UInt64.and_comm x m, UInt64.and_comm x (m <<< s), ← xorAnd, UInt64.and_comm]

@[inline] def lane (x : UInt64) : UInt64 := x &&& 0x1111111111111111

@[inline] def low (x y : UInt64) : UInt64 := lane (lane x * lane y)

private theorem low_eq (x y : UInt64) : low x y = bmul64 (lane x) (lane y) := by
  have ha : (0x1111111111111111 : UInt64) &&& 0x2222222222222222 = 0 := by decide
  have hb : (0x1111111111111111 : UInt64) &&& 0x4444444444444444 = 0 := by decide
  have hc : (0x1111111111111111 : UInt64) &&& 0x8888888888888888 = 0 := by decide
  simp [low, bmul64, lane, UInt64.and_assoc, ha, hb, hc]

@[inline] def two (x y : UInt64) : UInt64 :=
  let u := x >>> 1
  let v := y >>> 1
  join 1 (low x y) (low u v) (low (x ^^^ u) (y ^^^ v))

private theorem two_eq (x y : UInt64) :
    two x y = bmul64 (x &&& 0x3333333333333333) (y &&& 0x3333333333333333) := by
  have h := bShift 1 (by decide) 1 63 (fun _ => by simp) (fun _ => by simp)
  simp only [two, low_eq, lane, xorAnd]
  rw [karatsuba _ _ _ _ _ h, splitWord, splitWord]
  rfl

@[inline] def mul (x y : UInt64) : UInt64 :=
  let u := x >>> 2
  let v := y >>> 2
  join 2 (two x y) (two u v) (two (x ^^^ u) (y ^^^ v))

theorem mul_eq (x y : UInt64) : mul x y = bmul64 x y := by
  have h := bShift 2 (by decide) 2 62 (fun _ => by simp) (fun _ => by simp)
  have m : (0x3333333333333333 : UInt64) ^^^ ((0x3333333333333333 : UInt64) <<< 2) = -1 := by decide
  simp only [mul, two_eq, xorAnd]
  rw [karatsuba _ _ _ _ _ h, splitWord, splitWord, m, UInt64.and_neg_one, UInt64.and_neg_one]

/-- Collect equal shifts before applying the four masks. -/
@[inline] def pack (a b c d e f g h i : UInt64) : UInt64 :=
  let p := a ^^^ b ^^^ c
  let q := d ^^^ e ^^^ f
  let r := g ^^^ h ^^^ i
  let z0 := a ^^^ ((b ^^^ e ^^^ h ^^^ d) <<< 4)
  let z1 := p ^^^ (q <<< 4)
  let z2 := (b ^^^ a ^^^ d ^^^ g) ^^^ (e <<< 4)
  let z3 := p ^^^ q ^^^ r
  lane z0 ^^^ (lane z1 <<< 1) ^^^ (lane z2 <<< 2) ^^^ (lane z3 <<< 3)

private theorem lane4 (x : UInt64) : lane (x <<< 4) = lane x <<< 4 := by
  unfold lane
  rw [UInt64.shiftLeft_and]
  have h : (0x1111111111111111 : UInt64) <<< 4 =
      ((-1 : UInt64) <<< 4) &&& 0x1111111111111111 := by decide
  rw [h, ← UInt64.and_assoc, UInt64.and_comm (x <<< 4) ((-1 : UInt64) <<< 4), UInt64.neg_one_shiftLeft_and_shiftLeft]

private theorem laneXor (x y : UInt64) : lane (x ^^^ y) = lane x ^^^ lane y := xorAnd _ _ _

private theorem pack_eq (a b c d e f g h i : UInt64) :
    pack a b c d e f g h i =
      join 2 (join 1 (lane a) (lane b) (lane c)) (join 1 (lane d) (lane e) (lane f))
        (join 1 (lane g) (lane h) (lane i)) := by
  simp only [pack, laneXor, lane4, join, UInt64.shiftLeft_xor]
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', ← BitVec.shiftLeft_add]
  simp only [show (((1 : UInt64).toBitVec % 64).toNat) = 1 from rfl,
    show (((2 : UInt64).toBitVec % 64).toNat) = 2 from rfl,
    show (((3 : UInt64).toBitVec % 64).toNat) = 3 from rfl,
    show (((4 : UInt64).toBitVec % 64).toNat) = 4 from rfl, Nat.reduceAdd]
  ac_rfl

@[inline] def fast (x y : UInt64) : UInt64 :=
  let x0 := lane x
  let x1 := lane (x >>> 1)
  let x2 := lane (x >>> 2)
  let x3 := lane (x >>> 2 >>> 1)
  let y0 := lane y
  let y1 := lane (y >>> 1)
  let y2 := lane (y >>> 2)
  let y3 := lane (y >>> 2 >>> 1)
  pack (x0*y0) (x1*y1) ((x0 ^^^ x1)*(y0 ^^^ y1)) (x2*y2) (x3*y3) ((x2 ^^^ x3)*(y2 ^^^ y3))
    ((x0 ^^^ x2)*(y0 ^^^ y2)) ((x1 ^^^ x3)*(y1 ^^^ y3))
    (((x0 ^^^ x2) ^^^ (x1 ^^^ x3))*((y0 ^^^ y2) ^^^ (y1 ^^^ y3)))

theorem fast_eq (x y : UInt64) : fast x y = bmul64 x y := by
  rw [← mul_eq]
  simp only [fast, pack_eq, mul, two, low, UInt64.shiftRight_xor, laneXor]


/-- Two products in a dot product share a row correction and a column correction. -/
theorem pairProducts (a b x y : UInt64) :
    (fast (a ^^^ y) (b ^^^ x) ^^^ fast a b) ^^^ fast x y =
      fast a x ^^^ fast b y := by
  simp only [fast_eq, bXor, bXorR]
  rw [bComm y b, bComm y x]
  calc
    _ = ((bmul64 a b ^^^ bmul64 a b) ^^^ (bmul64 x y ^^^ bmul64 x y)) ^^^
        (bmul64 a x ^^^ bmul64 b y) := by ac_rfl
    _ = _ := by simp

end Lvm6.V.Nine
