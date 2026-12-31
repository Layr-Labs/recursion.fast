-- GF(2^32) direct 4x8 ring-switching map, target, weight, 4-limb injectivity, and tower decomposition
-- over `Subfield32.low ⊂ K = GF(2^64) ⊂ E2 = GF(2^128)`.
import Lvm6RingMap
import Subfield32Wire

set_option autoImplicit false

namespace Lvm6.Ring32

open LeanVM.Parameters Lvm Lvm.E2V Lvm6.Ring Finset
open Lvm6.Subfield32 (low encode decode point coordinates coord coordinates_exact
  encode_bounded decode_encode encode_decode decode_point point_xor point_mem decode_low
  gen_fixed gen_low coord_recur coord_low)

section Generic

variable {F : Type} [Field F]

end Generic

section GenericLemmas

variable {F : Type} [Field F]

variable [CharP F 2]

end GenericLemmas

/-! ## `Subfield32.low` basis and tower decomposition `K = low ⊕ g · low` -/

section Subfield32Alg

/-- Generator `u = N(x) = 0xb8c446ceee050a0a` of `GF(2^32) = Subfield32.low` as an `FK` word. -/
def u32FK : FK := coord 1

/-- Generator `u` in `K = BF64`. -/
def u32K : K := FK.toBF64 u32FK

/-- The packing weights `u^i`, `i < 32`, in `E2`. -/
def ringW32 (i : Fin 32) : E2 := ofK2 (u32K ^ i.val)

/-- Bit `i` (`< 32`) of a `Subfield32` element `a`, in `E2`. -/
def bitOf32 (a : K) (i : Fin 32) : E2 :=
  if (decode a.toBitVec.toNat).testBit i.val then 1 else 0

theorem mem_low_iff (a : K) : a ∈ low ↔ a ^ 2 ^ 32 = a := by
  simp only [low, RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply]

theorem coord_toBF64_eq_pow : ∀ i < 32, FK.toBF64 (coord i) = u32K ^ i
  | 0, _ => by decide
  | i + 1, hi => by
    have e : coord (i + 1) = coord i * coord 1 := by
      rw [FK.eq_iff_toNat, FK.mul_toNat]
      exact (coord_recur ⟨i, by omega⟩).symm
    rw [e, FK.toBF64_mul, coord_toBF64_eq_pow i (by omega), pow_succ]
    rfl

theorem point_two_pow_eq_u32K_pow {i : ℕ} (hi : i < 32) : point (2 ^ i) = u32K ^ i := by
  have he := coordinates_exact ⟨i, by omega⟩
  have hp : point (2 ^ i) = FK.toBF64 (coord i) := by
    change K.ofBits (encode (2 ^ i)) = FK.toBF64 ⟨coordinates[i]!.toUInt64⟩
    rw [he]
    rfl
  rw [hp, coord_toBF64_eq_pow i hi]

theorem coord_hi_eq_x_mul : ∀ i : Fin 32,
    FK.mulN FK.x.val.toNat (coord i.val).val.toNat = (coord (32 + i.val)).val.toNat := by decide

theorem FK_x_toBF64 : FK.toBF64 FK.x = g := by decide

theorem point_two_pow_hi {i : ℕ} (hi : i < 32) : point (2 ^ (32 + i)) = g * u32K ^ i := by
  have he := coordinates_exact ⟨32 + i, by omega⟩
  have hp : point (2 ^ (32 + i)) = FK.toBF64 (coord (32 + i)) := by
    change K.ofBits (encode (2 ^ (32 + i))) = FK.toBF64 ⟨coordinates[32 + i]!.toUInt64⟩
    rw [he]
    rfl
  have hm : coord (32 + i) = FK.x * coord i := by
    rw [FK.eq_iff_toNat, FK.mul_toNat]
    exact (coord_hi_eq_x_mul ⟨i, hi⟩).symm
  rw [hp, hm, FK.toBF64_mul, FK_x_toBF64, coord_toBF64_eq_pow i hi]

private def prefixMask (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixMask v n ^^^ (if v.testBit n then 2 ^ n else 0)

private theorem prefixMask_testBit (v : ℕ) : ∀ (n i : ℕ),
    (prefixMask v n).testBit i = (decide (i < n) && v.testBit i)
  | 0, i => by simp [prefixMask]
  | n + 1, i => by
    simp only [prefixMask, Nat.testBit_xor, prefixMask_testBit v n i]
    by_cases h : v.testBit n = true
    · rw [ite_eq_left h, Nat.testBit_two_pow]
      by_cases hi : i < n
      · have hne : n ≠ i := by omega
        simp [hi, hne, show i < n + 1 by omega]
      · by_cases heq : n = i
        · subst heq; simp [h]
        · simp [hi, heq, show ¬ (i < n + 1) by omega]
    · rw [ite_eq_right h, Nat.zero_testBit, Bool.xor_false]
      by_cases hi : i < n
      · simp [hi, show i < n + 1 by omega]
      · by_cases heq : i = n
        · subst heq; simp [Bool.eq_false_iff.mpr h]
        · simp [hi, show ¬ (i < n + 1) by omega]

private theorem prefixMask_eq {v n : ℕ} (hv : v < 2 ^ n) : prefixMask v n = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [prefixMask_testBit]
  by_cases hi : i < n
  · simp [hi]
  · simp only [decide_eq_false hi, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem point_prefixMask_low (v : ℕ) : ∀ n ≤ 32,
    point (prefixMask v n) = ∑ i ∈ range n, if v.testBit i then u32K ^ i else 0
  | 0, _ => by simp [prefixMask, Lvm6.Subfield32.point_zero]
  | n + 1, hn => by
    rw [prefixMask, point_xor, point_prefixMask_low v n (by omega), Finset.sum_range_succ]
    congr 1
    by_cases h : v.testBit n = true
    · rw [ite_eq_left h, ite_eq_left h, point_two_pow_eq_u32K_pow (by omega)]
    · rw [ite_eq_right h, ite_eq_right h, Lvm6.Subfield32.point_zero]

/-- Any `v < 2^32` maps under `Subfield32.point` to `Σ_{i < 32} v_i · u^i`. -/
theorem point_eq_sum_u32K {v : ℕ} (hv : v < 2 ^ 32) :
    point v = ∑ i : Fin 32, if v.testBit i.val then u32K ^ i.val else 0 := by
  conv_lhs => rw [← prefixMask_eq hv]
  rw [point_prefixMask_low v 32 le_rfl, ← Fin.sum_univ_eq_sum_range]

/-- Any `a ∈ Subfield32.low` is its `decode`-bits packed by the powers of `u`. -/
theorem low_eq_sum_bits {a : K} (ha : a ∈ low) :
    a = ∑ i : Fin 32, if (decode a.toBitVec.toNat).testBit i.val then u32K ^ i.val else 0 := by
  obtain ⟨hlt, hpt⟩ := decode_low ha
  conv_lhs => rw [← hpt]
  exact point_eq_sum_u32K hlt

/-- Any `a ∈ Subfield32.low` lifted to `E2` is `Σ_{i < 32} ringW32 i * bitOf32 a i`. -/
theorem ofK2_eq_sum_bitOf32 {a : K} (ha : a ∈ low) :
    ofK2 a = ∑ i : Fin 32, ringW32 i * bitOf32 a i := by
  conv_lhs => rw [low_eq_sum_bits ha]
  rw [ofK2_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold ringW32 bitOf32
  split <;> simp

private theorem point_prefixMask_hi (b : ℕ) : ∀ n ≤ 32,
    point (prefixMask (b * 2 ^ 32) (32 + n)) = g * ∑ i ∈ range n, if b.testBit i then u32K ^ i else 0
  | 0, _ => by
    have hz : prefixMask (b * 2 ^ 32) 32 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [prefixMask_testBit, Nat.zero_testBit]
      by_cases hi : i < 32
      · rw [decide_eq_true hi, Bool.true_and, Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp [show ¬ (32 ≤ i) by omega]
      · simp [hi]
    rw [Nat.add_zero, hz, Lvm6.Subfield32.point_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
  | n + 1, hn => by
    rw [show 32 + (n + 1) = (32 + n) + 1 by omega, prefixMask, point_xor,
      point_prefixMask_hi b n (by omega), Finset.sum_range_succ, mul_add]
    congr 1
    have htb : (b * 2 ^ 32).testBit (32 + n) = b.testBit n := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show 32 ≤ 32 + n by omega, show 32 + n - 32 = n by omega]
    rw [htb]
    by_cases h : b.testBit n = true
    · rw [ite_eq_left h, ite_eq_left h, point_two_pow_hi (by omega)]
    · rw [ite_eq_right h, ite_eq_right h, Lvm6.Subfield32.point_zero, mul_zero]

private theorem xor_add_mul_two_pow32 {a b : ℕ} (ha : a < 2 ^ 32) :
    a ^^^ (b * 2 ^ 32) = a + b * 2 ^ 32 := by
  have htest : ∀ i, (a + b * 2 ^ 32).testBit i =
      if i < 32 then a.testBit i else b.testBit (i - 32) := by
    intro i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hi : i < 32
    · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq]
      have hsplit : b * 2 ^ 32 = (b * 2 ^ (32 - i)) * 2 ^ i := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : (a + b * 2 ^ 32) / 2 ^ i = a / 2 ^ i + b * 2 ^ (32 - i) := by
        rw [hsplit, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv]
      have h2 : 2 ∣ b * 2 ^ (32 - i) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) b
      obtain ⟨k, hk⟩ := h2
      rw [hk, Nat.add_mul_mod_self_left]
    · rw [ite_eq_right hi, Nat.testBit_eq_decide_div_mod_eq]
      have hsplit : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a + b * 2 ^ 32) / 2 ^ i = b / 2 ^ (i - 32) := by
        rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt ha, zero_add]
      rw [hdiv]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, htest i]
  by_cases hi : i < 32
  · have hb0 : (b * 2 ^ 32).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ (32 ≤ i) by omega]
    rw [ite_eq_left hi, hb0, Bool.xor_false]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hb1 : (b * 2 ^ 32).testBit i = b.testBit (i - 32) := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show 32 ≤ i by omega]
    rw [ite_eq_right hi, ha0, hb1, Bool.false_xor]

/-- Tower split of `Subfield32.point`: `point (a + b * 2^32) = point a + g * point b` for `a, b < 2^32`. -/
theorem point_split32 {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    point (a + b * 2 ^ 32) = point a + g * point b := by
  have hxor := xor_add_mul_two_pow32 (b := b) ha
  rw [← hxor, point_xor]
  congr 1
  have hlt : b * 2 ^ 32 < 2 ^ 64 := by
    have : b * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hb (by positivity)
    simpa [← pow_add] using this
  rw [← prefixMask_eq (n := 64) hlt, show (64 : ℕ) = 32 + 32 by rfl, point_prefixMask_hi b 32 le_rfl,
    point_eq_sum_u32K hb, ← Fin.sum_univ_eq_sum_range]

/-- Low `GF(2^32)` limb of `a : K` in the `{1, g}` tower basis. -/
def lo32K (a : K) : K := point (decode a.toBitVec.toNat % 2 ^ 32)

/-- High `GF(2^32)` limb of `a : K` in the `{1, g}` tower basis. -/
def hi32K (a : K) : K := point (decode a.toBitVec.toNat / 2 ^ 32)

theorem lo32K_mem_low (a : K) : lo32K a ∈ low :=
  point_mem (Nat.mod_lt _ (by positivity))

theorem hi32K_mem_low (a : K) : hi32K a ∈ low := by
  apply point_mem
  have hd : decode a.toBitVec.toNat < 2 ^ 64 :=
    Lvm6.Subfield32.change_bounded (fun s hs ↦ Lvm6.Subfield32.gates_good s (List.mem_reverse.mp hs)) a.toBitVec.isLt
  omega

/-- Every `a : K` decomposes as `lo32K a + g * hi32K a` with both limbs in `Subfield32.low`. -/
theorem eq_lo32K_add_hi32K (a : K) : a = lo32K a + g * hi32K a := by
  set d := decode a.toBitVec.toNat with hd_def
  have hd : d < 2 ^ 64 :=
    Lvm6.Subfield32.change_bounded (fun s hs ↦ Lvm6.Subfield32.gates_good s (List.mem_reverse.mp hs)) a.toBitVec.isLt
  have h1 : point (d % 2 ^ 32 + d / 2 ^ 32 * 2 ^ 32) = point (d % 2 ^ 32) + g * point (d / 2 ^ 32) :=
    point_split32 (Nat.mod_lt d (by positivity)) (by omega)
  have hdiv : d % 2 ^ 32 + d / 2 ^ 32 * 2 ^ 32 = d := by omega
  rw [hdiv] at h1
  have hpt : point d = a := by
    rw [hd_def, point, encode_decode]
    exact BF64.toBitVec_injective (by
      show (BF64.ofBitVec (BitVec.ofNat 64 a.toBitVec.toNat)).toBitVec = a.toBitVec
      rw [BF64.toBitVec_ofBitVec, BitVec.ofNat_toNat]
      exact BitVec.setWidth_eq _)
  unfold lo32K hi32K
  rw [← hd_def, ← hpt]
  exact h1

/-- `g ∉ Subfield32.low`: `g^(2^32) ≠ g`. -/
theorem g_not_mem_low : g ∉ low := by
  rw [mem_low_iff]
  have hne : FK.frob 32 FK.x ≠ FK.x := by decide +kernel
  intro h
  apply hne
  apply FK.toBF64_injective
  rw [FK.frob_eq_pow, FK.toBF64_npow, FK_x_toBF64]
  exact h

end Subfield32Alg

section Twin

variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')

end Twin

end Lvm6.Ring32
