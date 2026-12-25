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

/-! ## Generic 4x8 ring-switching verifier operations -/

section Generic

variable {F : Type} [Field F]

/-- Outer stage width (`4` outer draws `f_0..f_3`, `8` inner draws `g_0..g_7`, `4 * 8 = 32`). -/
def ringMapWidth32 : ℕ := 4

/-- `ring_target32(s, f, g)` with generator `u ∈ GF(2^32)`: `p` from `3` down, `z` squared `8` times before each. -/
def ringTarget32 (u : F) (s f g : List F) : F :=
  let images := s.map (ringPsi · g)
  ((List.range ringMapWidth32).reverse.foldl (fun (acc : F × F) p ↦
    let z := frobenius8 acc.2 1
    (acc.1 + f.getD p 0 * frobenius8 (polyEvalF images z) p, z)) (0, u)).1

end Generic

section GenericLemmas

variable {F : Type} [Field F]

/-- The 4x8 coefficients are `c_{8p+b} = f_p g_b^(2^(8p))` (`32` entries, reusing `Lvm6.Ring.ringCoefficients`). -/
private def blockSum32 : List F → List F → (ℕ → F) → F
  | [], _, _ => 0
  | fp :: fl, pw, G => fp * idxSum pw G +
      blockSum32 fl (pw.map (frobenius8 · 1)) fun k ↦ G (pw.length + k)

private theorem idxSum_foldl_coeff32 (G : ℕ → F) :
    ∀ (fl acc pw : List F),
      idxSum (fl.foldl (fun (acc : List F × List F) fp ↦
        (acc.1 ++ acc.2.map (fp * ·), acc.2.map (frobenius8 · 1))) (acc, pw)).1 G =
      idxSum acc G + blockSum32 fl pw fun k ↦ G (acc.length + k)
  | [], acc, pw => by simp [blockSum32]
  | fp :: fl, acc, pw => by
    rw [List.foldl_cons]
    dsimp only
    rw [idxSum_foldl_coeff32 G fl, idxSum_append, idxSum_map_mul, blockSum32, List.length_append,
      List.length_map, add_assoc]
    simp only [Nat.add_assoc]

private theorem blockSum32_ofFn {m : ℕ} (g : Fin m → F) :
    ∀ (n : ℕ) (f : Fin n → F) (t : ℕ) (G : ℕ → F),
      blockSum32 (List.ofFn f) (List.ofFn fun b ↦ g b ^ 2 ^ (8 * t)) G =
        ∑ p : Fin n, ∑ b : Fin m, f p * g b ^ 2 ^ (8 * (t + p)) * G (m * p + b)
  | 0, _, _, _ => by simp [blockSum32]
  | n + 1, f, t, G => by
    rw [List.ofFn_succ, blockSum32, idxSum_ofFn, List.map_ofFn, List.length_ofFn]
    have hrow : ((fun x ↦ frobenius8 x 1) ∘ fun b ↦ g b ^ 2 ^ (8 * t)) =
        fun b ↦ g b ^ 2 ^ (8 * (t + 1)) := by
      funext b
      simp only [Function.comp, frobenius8_eq, ← pow_mul, ← pow_add]
      congr 2
    rw [hrow, blockSum32_ofFn g n (fun p ↦ f p.succ) (t + 1), Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, add_zero, mul_zero, zero_add, Fin.val_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring) ?_
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show t + 1 + (p : ℕ) = t + ((p : ℕ) + 1) by ring,
      show m + (m * (p : ℕ) + b) = m * ((p : ℕ) + 1) + b by ring]

/-- **The 4x8 coefficients match `frobPhi 8 f g`**. -/
theorem ringCoefficients32_idxSum (f : Fin 4 → F) (g : Fin 8 → F) (G : ℕ → F) :
    idxSum (ringCoefficients (List.ofFn f) (List.ofFn g)) G =
      ∑ p : Fin 4, ∑ b : Fin 8, f p * g b ^ 2 ^ (8 * (p : ℕ)) * G (8 * p + b) := by
  rw [ringCoefficients, idxSum_foldl_coeff32]
  have hg : List.ofFn g = List.ofFn fun b ↦ g b ^ 2 ^ (8 * 0) := by simp
  rw [hg, blockSum32_ofFn g 4 f 0]
  simp [idxSum]

theorem length_ringCoefficients32 (f : Fin 4 → F) (g : Fin 8 → F) :
    (ringCoefficients (List.ofFn f) (List.ofFn g)).length = 32 := by
  have h : ∀ (fl acc pw : List F), (fl.foldl (fun (acc : List F × List F) fp ↦
      (acc.1 ++ acc.2.map (fp * ·), acc.2.map (frobenius8 · 1))) (acc, pw)).1.length =
      acc.length + fl.length * pw.length := by
    intro fl
    induction fl with
    | nil => simp
    | cons fp fl ih =>
      intro acc pw
      rw [List.foldl_cons, ih, List.length_append, List.length_map, List.length_map,
        List.length_cons]
      ring
  rw [ringCoefficients, h]
  simp

variable [CharP F 2]

theorem frobPhi32_eq_idxSum (f : Fin 4 → F) (g : Fin 8 → F) (a : F) :
    frobPhi 8 f g a =
      idxSum (ringCoefficients (List.ofFn f) (List.ofFn g)) fun k ↦ a ^ 2 ^ k := by
  rw [ringCoefficients32_idxSum, frobPhi_eq_sum]

theorem frobPhi32_eqP {μ : ℕ} (f : Fin 4 → F) (g : Fin 8 → F) (r : Fin μ → F) (u : Fin μ → Bool) :
    frobPhi 8 f g (eqP r (bitV u)) =
      idxSum (ringCoefficients (List.ofFn f) (List.ofFn g)) fun k ↦ eqP (frobPt r k) (bitV u) := by
  rw [frobPhi32_eq_idxSum]
  simp only [eqP_frob]

/-- **The 4x8 ring weight is the multilinear extension of `u ↦ Φ_32(eq(r, u))`**. -/
theorem ringWeight32_mle {μ : ℕ} (f : Fin 4 → F) (g : Fin 8 → F) (r r' : Fin μ → F) :
    ∑ u : Fin μ → Bool, frobPhi 8 f g (eqP r (bitV u)) * eqP (bitV u) r' =
      ringWeight (List.ofFn r) (List.ofFn r') (ringCoefficients (List.ofFn f) (List.ofFn g)) := by
  rw [ringWeight_ofFn]
  simp only [frobPhi32_eqP, idxSum_eq_sum_range, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, sum_eqP_mul_eqP]

end GenericLemmas

/-! ## `Subfield32.low` basis and tower decomposition `K = low ⊕ g · low` -/

section Subfield32Alg

/-- Generator `u = N(x) = 0xb8c446ceee050a0a` of `GF(2^32) = Subfield32.low` as an `FK` word. -/
def u32FK : FK := coord 1

/-- Generator `u` in `K = BF64`. -/
def u32K : K := FK.toBF64 u32FK

/-- Generator `u` in `E2`. -/
def u32E2 : E2 := ofK2 u32K

/-- Generator `u` in `FE2`. -/
def u32FE2 : FE2 := FE2.ofK u32FK

/-- The packing weights `u^i`, `i < 32`, in `E2`. -/
def ringW32 (i : Fin 32) : E2 := ofK2 (u32K ^ i.val)

/-- Bit `i` (`< 32`) of a `Subfield32` element `a`, in `E2`. -/
def bitOf32 (a : K) (i : Fin 32) : E2 :=
  if (decode a.toBitVec.toNat).testBit i.val then 1 else 0

/-- Slice `i` (`< 32`) of a `Subfield32.low`-valued column `q`, extended at `r`. -/
def sliceExt32 {μ : ℕ} (q : (Fin μ → Bool) → K) (r : Fin μ → E2) (i : Fin 32) : E2 :=
  ∑ u : Fin μ → Bool, eqP r (bitV u) * bitOf32 (q u) i

theorem u32K_mem_low : u32K ∈ low := gen_low

theorem mem_low_iff (a : K) : a ∈ low ↔ a ^ 2 ^ 32 = a := by
  simp only [low, RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply]

theorem u32K_pow_two_pow_32 : u32K ^ 2 ^ 32 = u32K := (mem_low_iff u32K).mp u32K_mem_low

theorem u32E2_pow_two_pow_32 : u32E2 ^ 2 ^ 32 = u32E2 := by
  rw [u32E2, ← ofK2_pow, u32K_pow_two_pow_32]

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

/-- `g^(2^k) ∉ Subfield32.low` for all `k`. -/
theorem g_frob_not_mem_low (k : ℕ) : g ^ 2 ^ k ∉ low := by
  intro h
  have hinj : Function.Injective (fun x : low ↦ (⟨x.1 ^ 2 ^ k, low.pow_mem x.2 _⟩ : low)) := by
    intro x y hxy
    apply Subtype.ext
    have hxy' : x.1 ^ 2 ^ k = y.1 ^ 2 ^ k := congrArg Subtype.val hxy
    exact iterateFrobenius_inj K 2 k (by simpa only [iterateFrobenius_def] using hxy')
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨g ^ 2 ^ k, h⟩
  have hceq : c.1 ^ 2 ^ k = g ^ 2 ^ k := congrArg Subtype.val hc
  have hcg : c.1 = g := iterateFrobenius_inj K 2 k (by simpa only [iterateFrobenius_def] using hceq)
  exact g_not_mem_low (hcg ▸ c.2)

/-- `1, g^(2^k)` are `Subfield32.low`-linearly independent in `K`. -/
theorem limbs_low_eq_zero_of_frob (k : ℕ) {a b : K} (ha : a ∈ low) (hb : b ∈ low)
    (h : a + b * g ^ 2 ^ k = 0) : a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0; exact ⟨by simpa using h, rfl⟩
  · exfalso
    apply g_frob_not_mem_low k
    have heq : g ^ 2 ^ k = (-a) * b⁻¹ := by
      have : b * g ^ 2 ^ k = -a := eq_neg_of_add_eq_zero_right h
      rw [← this, mul_comm b, mul_inv_cancel_right₀ hb0]
    rw [heq]
    exact low.mul_mem (low.neg_mem ha) (low.inv_mem hb)

/-! ## 32 conjugates of `u32K` and 4-limb ring-switching injectivity -/

private def sqChain32 {R : Type} [Mul R] [DecidableEq R] (t : R) : ℕ → R → Bool
  | 0, _ => true
  | n + 1, x => !decide (x * x = t) && sqChain32 t n (x * x)

private theorem sqChain32_spec {R : Type} [Mul R] [DecidableEq R] (t : R) : ∀ (n : ℕ) (x : R),
    sqChain32 t n x = true → ∀ e < n, (fun a : R ↦ a * a)^[e + 1] x ≠ t
  | 0, _, _, e, he => absurd he (Nat.not_lt_zero e)
  | n + 1, x, h, e, he => by
    simp only [sqChain32, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    cases e with
    | zero => exact h.1
    | succ e =>
      rw [Function.iterate_succ_apply]
      exact sqChain32_spec t n (x * x) h.2 e (by omega)

private theorem toBF64_sq_iterate32 (n : ℕ) (a : FK) :
    FK.toBF64 ((fun b : FK ↦ b * b)^[n] a) = (fun b : K ↦ b * b)^[n] (FK.toBF64 a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', FK.toBF64_mul, ih]

private theorem frob_cancel32 {R : Type*} [CommRing R] [IsReduced R] [ExpChar R 2] (x : R)
    {a b : ℕ} (hab : a ≤ b) (h : x ^ 2 ^ a = x ^ 2 ^ b) : x ^ 2 ^ (b - a) = x := by
  apply iterateFrobenius_inj R 2 a
  simp only [iterateFrobenius_def]
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab]
  exact h.symm

private theorem frob_sum32 {R : Type*} [CommRing R] [ExpChar R 2] {n : ℕ} (x : R) (v : Fin n → R)
    (m : ℕ) :
    (∑ i : Fin n, x ^ i.val * v i) ^ 2 ^ m = ∑ i : Fin n, (x ^ 2 ^ m) ^ i.val * v i ^ 2 ^ m := by
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, pow_right_comm x i.val (2 ^ m)]

/-- Kernel check: `u^(2^d) ≠ u` for `0 < d < 32` along 31 squarings on `FK`. -/
private theorem u32_frob_ne : ∀ d : Fin 32, d.val ≠ 0 → u32K ^ 2 ^ d.val ≠ u32K := by
  have h : ∀ n : ℕ, u32K ^ 2 ^ n = (fun a : K ↦ a * a)^[n] u32K := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, pow_mul, sq]
  have hc : sqChain32 u32FK 31 u32FK = true := by decide +kernel
  intro d hd
  obtain ⟨e, he⟩ : ∃ e, d.val = e + 1 := ⟨d.val - 1, by omega⟩
  rw [h, he, u32K, ← toBF64_sq_iterate32]
  exact fun hq ↦ sqChain32_spec _ 31 _ hc e (by omega) (FK.toBF64_injective hq)

/-- The 32 conjugates `u^(2^m)`, `m < 32`, of `u = u32K` are distinct. -/
theorem u32_conj_injective : Function.Injective fun m : Fin 32 ↦ u32K ^ 2 ^ m.val := by
  intro a b hab
  simp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
  · exact u32_frob_ne ⟨b.val - a.val, by omega⟩ (Nat.sub_ne_zero_of_lt hlt)
      (frob_cancel32 u32K hlt.le hab)
  · exact u32_frob_ne ⟨a.val - b.val, by omega⟩ (Nat.sub_ne_zero_of_lt hlt)
      (frob_cancel32 u32K hlt.le hab.symm)

/-- A family in `Subfield32.low` whose sums `Σ_{i < 32} u^i · d_i^(2^k)` vanish for all `k < 32` is zero. -/
theorem eq_zero_of_frob_sums_low (d : Fin 32 → K) (hd : ∀ i, d i ∈ low)
    (h : ∀ k < 32, ∑ i : Fin 32, u32K ^ i.val * d i ^ 2 ^ k = 0) : ∀ i, d i = 0 := by
  have hroot : ∀ m : Fin 32, ∑ i : Fin 32, (u32K ^ 2 ^ m.val) ^ i.val * d i = 0 := by
    intro m
    by_cases hm : m.val = 0
    · simpa [hm] using h 0 (by norm_num)
    · have hk : (∑ i : Fin 32, u32K ^ i.val * d i ^ 2 ^ (32 - m.val)) ^ 2 ^ m.val = 0 := by
        rw [h _ (by omega), zero_pow (pow_ne_zero _ two_ne_zero)]
      rw [frob_sum32] at hk
      rw [← hk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul (d i), ← pow_add, Nat.sub_add_cancel (by omega), (mem_low_iff _).mp (hd i)]
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero u32_conj_injective hroot)

/-- A family in `K` whose sums `Σ_{i < 32} u^i · d_i^(2^k)` vanish for all `k < 32` is zero (splits into `low ⊕ g · low`). -/
theorem eq_zero_of_frob_sums_K32 (d : Fin 32 → K)
    (h : ∀ k < 32, ∑ i : Fin 32, u32K ^ i.val * d i ^ 2 ^ k = 0) : ∀ i, d i = 0 := by
  have hsplit : ∀ k < 32,
      (∑ i : Fin 32, u32K ^ i.val * lo32K (d i) ^ 2 ^ k) = 0 ∧
      (∑ i : Fin 32, u32K ^ i.val * hi32K (d i) ^ 2 ^ k) = 0 := by
    intro k hk
    apply limbs_low_eq_zero_of_frob k
      (low.sum_mem fun i _ ↦ low.mul_mem (low.pow_mem u32K_mem_low _) (low.pow_mem (lo32K_mem_low _) _))
      (low.sum_mem fun i _ ↦ low.mul_mem (low.pow_mem u32K_mem_low _) (low.pow_mem (hi32K_mem_low _) _))
    have e : ∀ i : Fin 32, u32K ^ i.val * d i ^ 2 ^ k =
        u32K ^ i.val * lo32K (d i) ^ 2 ^ k + u32K ^ i.val * hi32K (d i) ^ 2 ^ k * g ^ 2 ^ k := by
      intro i
      conv_lhs => rw [eq_lo32K_add_hi32K (d i)]
      rw [add_pow_char_pow, mul_pow, mul_add]
      ring
    rw [← h k hk, Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hlo := eq_zero_of_frob_sums_low (fun i ↦ lo32K (d i)) (fun i ↦ lo32K_mem_low (d i))
    fun k hk ↦ (hsplit k hk).1
  have hhi := eq_zero_of_frob_sums_low (fun i ↦ hi32K (d i)) (fun i ↦ hi32K_mem_low (d i))
    fun k hk ↦ (hsplit k hk).2
  intro i
  rw [eq_lo32K_add_hi32K (d i), hlo i, hhi i, mul_zero, add_zero]

/-- **4-limb `{1, g, ω, gω}` ring-switching injectivity over `GF(2^32)`**: a family of `32` `E2` scalars
whose sums `Σ_{i < 32} u^i · δ_i^(2^k)` vanish for every `k < 32` is identically zero. -/
theorem ringSwitch_injective32 (δ : Fin 32 → E2)
    (h : ∀ k < 32, ∑ i : Fin 32, ringW32 i * δ i ^ 2 ^ k = 0) : ∀ i, δ i = 0 := by
  have hsplit : ∀ k < 32, (∑ i : Fin 32, u32K ^ i.val * (δ i).re ^ 2 ^ k) = 0 ∧
      (∑ i : Fin 32, u32K ^ i.val * (δ i).im ^ 2 ^ k) = 0 := by
    intro k hk
    apply limbs_eq_zero_of_frob k
    have e : ∀ i : Fin 32, ringW32 i * δ i ^ 2 ^ k =
        ofK2 (u32K ^ i.val * (δ i).re ^ 2 ^ k) + ofK2 (u32K ^ i.val * (δ i).im ^ 2 ^ k) * omegaE2 ^ 2 ^ k := by
      intro i
      rw [frob_limbs (δ i) k, ofK2_mul, ofK2_mul, ringW32, ofK2_pow]
      ring
    rw [← h k hk, Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_add_distrib,
      ← Finset.sum_mul, ofK2_sum, ofK2_sum]
  have ha := eq_zero_of_frob_sums_K32 (fun i ↦ (δ i).re) fun k hk ↦ (hsplit k hk).1
  have hb := eq_zero_of_frob_sums_K32 (fun i ↦ (δ i).im) fun k hk ↦ (hsplit k hk).2
  intro i
  exact QuadraticAlgebra.ext (ha i) (hb i)

theorem exists_frobPair32_ne {δ : Fin 32 → E2} (hδ : δ ≠ 0) :
    ∃ p : Fin 4, ∃ b : Fin 8, frobPair univ ringW32 δ (8 * p + b) ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine hδ (funext (ringSwitch_injective32 δ fun k hk ↦ ?_))
  have h := hall ⟨k / 8, by omega⟩ ⟨k % 8, by omega⟩
  rwa [frobPair, show 8 * (k / 8) + k % 8 = k from Nat.div_add_mod k 8] at h

/-- **4x8 `GF(2^32)` ring-switching soundness (`RSN = 2` unchanged)**: at most `2·|E2|^11` bad `(f, g)`. -/
theorem card_ringSwitch32_zero_le {δ : Fin 32 → E2} (hδ : δ ≠ 0) :
    (univ.filter fun fg : (Fin 4 → E2) × (Fin 8 → E2) ↦
      ∑ i, ringW32 i * frobPhi 8 fg.1 fg.2 (δ i) = 0).card ≤ 2 * (2 ^ 128) ^ 11 := by
  have h := card_frobPhi_zero_le univ ringW32 δ 8 (exists_frobPair32_ne hδ)
  rwa [card_E2] at h

/-! ## Target, completeness, and soundness -/

private theorem foldl_target32 (images f : List E2) :
    ∀ k ≤ 4, ∀ acc : E2,
      ((List.range k).reverse.foldl (fun (acc : E2 × E2) p ↦
        let z := frobenius8 acc.2 1
        (acc.1 + f.getD p 0 * frobenius8 (polyEvalF images z) p, z))
        (acc, u32E2 ^ 2 ^ (8 * (4 - k)))).1 =
      acc + ∑ p ∈ range k, f.getD p 0 * polyEvalF images (u32E2 ^ 2 ^ (8 * (4 - p))) ^ 2 ^ (8 * p)
  | 0, _, acc => by simp
  | k + 1, hk, acc => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have hz : frobenius8 (u32E2 ^ 2 ^ (8 * (4 - (k + 1)))) 1 = u32E2 ^ 2 ^ (8 * (4 - k)) := by
      rw [frobenius8_eq, ← pow_mul, ← pow_add]
      congr 2
      omega
    simp only [hz]
    rw [foldl_target32 images f k (by omega), Finset.sum_range_succ, frobenius8_eq]
    ring

private theorem horner_frob32 (ψ : Fin 32 → E2) {p : ℕ} (hp : p < 4) :
    polyEvalF (List.ofFn ψ) (u32E2 ^ 2 ^ (8 * (4 - p))) ^ 2 ^ (8 * p) =
      ∑ i : Fin 32, ringW32 i * ψ i ^ 2 ^ (8 * p) := by
  rw [polyEvalF_ofFn, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : 2 ^ (8 * (4 - p)) * ((i : ℕ) * 2 ^ (8 * p)) = 2 ^ 32 * (i : ℕ) := by
    rw [mul_comm (i : ℕ), ← mul_assoc, ← pow_add, show 8 * (4 - p) + 8 * p = 32 by omega]
  rw [mul_pow, ← pow_mul (u32E2 ^ 2 ^ (8 * (4 - p))) (i : ℕ) (2 ^ (8 * p)),
    ← pow_mul u32E2 (2 ^ (8 * (4 - p))) ((i : ℕ) * 2 ^ (8 * p)), hexp, pow_mul u32E2 (2 ^ 32) (i : ℕ),
    u32E2_pow_two_pow_32, mul_comm, ringW32, ofK2_pow]
  rfl

/-- **`ringTarget32` equals `Σ_{i < 32} u^i · Φ_32(s_i)`**. -/
theorem ringTarget32_eq (s : Fin 32 → E2) (f : Fin 4 → E2) (g : Fin 8 → E2) :
    ringTarget32 u32E2 (List.ofFn s) (List.ofFn f) (List.ofFn g) =
      ∑ i : Fin 32, ringW32 i * frobPhi 8 f g (s i) := by
  have h := foldl_target32 ((List.ofFn s).map (ringPsi · (List.ofFn g))) (List.ofFn f) 4 le_rfl 0
  rw [show 8 * (4 - 4) = 0 from rfl, pow_zero, pow_one] at h
  rw [ringTarget32, ringMapWidth32, h, zero_add, List.map_ofFn, Finset.sum_range]
  simp only [frobPhi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hf : (List.ofFn f).getD p 0 = f p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [p.isLt]
  rw [horner_frob32 _ p.isLt, Finset.mul_sum, hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, ringPsi_ofFn]
  ring

private theorem frobPhi32_mul_bit (f : Fin 4 → E2) (g : Fin 8 → E2) (e : E2) (b : Bool) :
    frobPhi 8 f g (e * if b then 1 else 0) = (if b then 1 else 0) * frobPhi 8 f g e := by
  cases b <;> simp [frobPhi_zero]

/-- **Completeness over `Subfield32.low`**: for any `low`-valued column `q`,
`Σ_u Φ_32(eq(r, u)) · q(u) = Σ_{i < 32} u^i · Φ_32(Q̂_i(r))`. -/
theorem ring_complete32 {μ : ℕ} (f : Fin 4 → E2) (g : Fin 8 → E2) (q : (Fin μ → Bool) → K)
    (hq : ∀ u, q u ∈ low) (r : Fin μ → E2) :
    ∑ u : Fin μ → Bool, frobPhi 8 f g (eqP r (bitV u)) * ofK2 (q u) =
      ∑ i : Fin 32, ringW32 i * frobPhi 8 f g (sliceExt32 q r i) := by
  have hq' : ∀ u, ofK2 (q u) = ∑ i : Fin 32, ringW32 i * bitOf32 (q u) i := fun u ↦ ofK2_eq_sum_bitOf32 (hq u)
  simp only [hq', Finset.mul_sum, sliceExt32, frobPhi_sum, bitOf32, frobPhi32_mul_bit]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

theorem ringTarget32_sub (s z : Fin 32 → E2) (f : Fin 4 → E2) (g : Fin 8 → E2) :
    ringTarget32 u32E2 (List.ofFn s) (List.ofFn f) (List.ofFn g) -
        ∑ i : Fin 32, ringW32 i * frobPhi 8 f g (z i) =
      ∑ i : Fin 32, ringW32 i * frobPhi 8 f g (s i - z i) := by
  rw [ringTarget32_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [frobPhi_sub]; ring

/-- **Soundness of 4x8 `GF(2^32)` ring-switching**: bad `(f, g)` count is `≤ 2·|E2|^11`. -/
theorem card_ringBad32_le {s z : Fin 32 → E2} (h : s ≠ z) :
    (Finset.univ.filter fun fg : (Fin 4 → E2) × (Fin 8 → E2) ↦
      ringTarget32 u32E2 (List.ofFn s) (List.ofFn fg.1) (List.ofFn fg.2) =
        ∑ i, ringW32 i * frobPhi 8 fg.1 fg.2 (z i)).card ≤ 2 * (2 ^ 128) ^ 11 := by
  have hδ : (fun i ↦ s i - z i) ≠ 0 := fun h0 ↦
    h (funext fun i ↦ sub_eq_zero.mp (congrFun h0 i))
  refine le_trans (Finset.card_le_card fun fg hfg ↦ ?_) (card_ringSwitch32_zero_le hδ)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
  rw [← ringTarget32_sub, hfg, sub_self]

end Subfield32Alg

/-! ## Executable `FE2` twin for `ringTarget32` -/

section Twin

variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')

private theorem map_frobenius8' (v : F) (p : ℕ) : φ (frobenius8 v p) = frobenius8 (φ v) p := by
  rw [frobenius8_eq, frobenius8_eq, map_pow]

private theorem map_ringPsi' (v : F) (g : List F) : φ (ringPsi v g) = ringPsi (φ v) (g.map φ) := by
  have h : ∀ (g : List F) (a w : F),
      (fun p : F × F ↦ (φ p.1, φ p.2))
        (g.foldl (fun (acc : F × F) gb ↦ (acc.1 + gb * acc.2, acc.2 * acc.2)) (a, w)) =
      (g.map φ).foldl (fun (acc : F' × F') gb ↦ (acc.1 + gb * acc.2, acc.2 * acc.2)) (φ a, φ w) := by
    intro g
    induction g with
    | nil => intro a w; rfl
    | cons c g ih =>
      intro a w
      rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons, map_add, map_mul, map_mul]
  have := congrArg Prod.fst (h g 0 v)
  simpa [ringPsi] using this

private theorem map_polyEvalF' (l : List F) (z : F) :
    φ (polyEvalF l z) = polyEvalF (l.map φ) (φ z) := by
  induction l with
  | nil => simp [polyEvalF]
  | cons c l ih => rw [polyEvalF_cons, List.map_cons, polyEvalF_cons, map_add, map_mul, ih]

theorem map_ringTarget32 (x : F) (s f g : List F) :
    φ (ringTarget32 x s f g) = ringTarget32 (φ x) (s.map φ) (f.map φ) (g.map φ) := by
  have h : ∀ (ps : List ℕ) (a z : F),
      (fun p : F × F ↦ (φ p.1, φ p.2)) (ps.foldl (fun (acc : F × F) p ↦
        let z := frobenius8 acc.2 1
        (acc.1 + f.getD p 0 * frobenius8 (polyEvalF (s.map (ringPsi · g)) z) p, z)) (a, z)) =
      ps.foldl (fun (acc : F' × F') p ↦
        let z := frobenius8 acc.2 1
        (acc.1 + (f.map φ).getD p 0 *
          frobenius8 (polyEvalF ((s.map φ).map (ringPsi · (g.map φ))) z) p, z)) (φ a, φ z) := by
    intro ps
    induction ps with
    | nil => intro a z; rfl
    | cons p ps ih =>
      intro a z
      rw [List.foldl_cons, ih, List.foldl_cons]
      congr 2
      · have hgd : (f.map φ).getD p 0 = φ (f.getD p 0) := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases f[p]? <;> simp
        rw [map_add, map_mul, map_frobenius8', map_polyEvalF', map_frobenius8', List.map_map,
          List.map_map, hgd]
        congr 4
        exact List.map_congr_left fun v _ ↦ by simp [map_ringPsi']
      · exact map_frobenius8' φ z 1
  have := congrArg Prod.fst (h (List.range ringMapWidth32).reverse 0 x)
  simpa [ringTarget32] using this

theorem toE2_ringTarget32 (s f g : List FE2) :
    FE2.toE2 (ringTarget32 u32FE2 s f g) =
      ringTarget32 u32E2 (s.map FE2.toE2) (f.map FE2.toE2) (g.map FE2.toE2) := by
  rw [show (FE2.toE2 : FE2 → E2) = ⇑FE2.ringEquivE2 from rfl]
  have := map_ringTarget32 FE2.ringEquivE2.toRingHom u32FE2 s f g
  have hx : FE2.toE2 u32FE2 = u32E2 := by
    rw [u32FE2, FE2.toE2_ofK]
    rfl
  simpa [hx] using this

end Twin

end Lvm6.Ring32
