import PackedBundle0323

namespace Packed674.Layer
open RecursionFast Finset
open scoped Classical
set_option maxRecDepth 5000

private def addByte (b : ByteArray) (i x j : Nat) := x + b[i+j]!.toNat * 256^j

theorem little_fold (b : ByteArray) (i n : Nat) :
    little b i n = (List.range' 0 n).foldl (addByte b i) 0 := by
  rw [little_spec]
  simp only [littleRaw,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind]
  rw [show [:n].size = n by simp [Std.Legacy.Range.size]]
  rfl

theorem little_succ (b : ByteArray) (i n : Nat) :
    little b i (n+1) = little b i n + b[i+n]!.toNat * 256^n := by
  rw [little_fold,little_fold,List.range'_concat,List.foldl_append]
  simp [addByte]

theorem little_bound (b : ByteArray) (i n : Nat) : little b i n < 256^n := by
  induction n with
  | zero => simp [little_fold]
  | succ n ih =>
    rw [little_succ,pow_succ]
    have hb := UInt8.toNat_lt b[i+n]!
    have h := Nat.mul_le_mul_right (256^n) (show b[i+n]!.toNat ≤ 255 by omega)
    omega

theorem little_inj (a b : ByteArray) (i n : Nat) (he : little a i n = little b i n) :
    ∀ j < n, a[i+j]! = b[i+j]! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [little_succ,little_succ] at he
    have ha := little_bound a i n
    have hb := little_bound b i n
    have eq : a[i+n]!.toNat = b[i+n]!.toNat := by
      rcases lt_trichotomy a[i+n]!.toNat b[i+n]!.toNat with h|h|h
      · have := Nat.mul_le_mul_right (256^n) h
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right (256^n) h
        rw [Nat.succ_mul] at this
        omega
    rw [eq] at he
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact UInt8.toNat_inj.mp eq
    · exact ih (Nat.add_right_cancel he) j lt

def digit40 (a : ByteArray) (j : Nat) := little a (5*j) 5 % 2^40

theorem digits_inj {a b : ByteArray} {n : Nat} (h : ∀ j < n, digit40 a j = digit40 b j)
    (k : Nat) (hk : k < 5*n) : a[k]! = b[k]! := by
  have eq := h (k/5) (by omega)
  unfold digit40 at eq
  rw [Nat.mod_eq_of_lt (show little a (5*(k/5)) 5 < 2^40 from little_bound ..),
    Nat.mod_eq_of_lt (show little b (5*(k/5)) 5 < 2^40 from little_bound ..)] at eq
  have v := little_inj _ _ _ _ eq (k%5) (by omega)
  rwa [Nat.div_add_mod] at v

end Packed674.Layer
