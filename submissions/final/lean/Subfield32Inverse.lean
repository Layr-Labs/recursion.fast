import Subfield32Domain
import LvmXDec

set_option autoImplicit false
namespace Lvm6.Subfield32

theorem change_append (xs ys : List Shear) (n : Nat) :
    change (xs ++ ys) n = change ys (change xs n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => exact ih (x.run n)

theorem change_inverse (xs : List Shear) (h : ∀ s ∈ xs, s.Good) (n : Nat) :
    change xs.reverse (change xs n) = n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, change_append, change]
    rw [ih (fun a ha => h a (by simp [ha])), x.invol (h x (by simp))]

def decode (v : Nat) : Nat := change gates.reverse v

theorem decode_encode (v : Nat) : decode (encode v) = v :=
  change_inverse gates gates_good v

theorem encode_decode (v : Nat) : encode (decode v) = v := by
  have h := change_inverse gates.reverse (fun s hs => gates_good s (List.mem_reverse.mp hs)) v
  simpa only [List.reverse_reverse, encode, decode] using h

theorem decode_point {v : Nat} (h : v < 2^64) : decode (point v).toBitVec.toNat = v := by
  change decode ((BitVec.ofNat 64 (encode v)).toNat) = v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (encode_bounded h), decode_encode]

theorem point_injOn_N {n : Nat} (h : n ≤ 64) : Set.InjOn point (Set.Iio (2^n)) := by
  intro a ha b hb e
  apply point_injOn (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h))
    (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) h)) e

end Lvm6.Subfield32
