-- Stage 1B: Exact GF(2^32) tower bridge (`β = x / (1 + x)`), `encode^T` sponge-end transform,
-- 32-slice `SliceClaim32` / `ringOf32` / `ringOf32F` bridge, and `Subfield32.low` polynomial/message lifting.
import Lvm6RingMap32
import PackedBundle0202
import PackedBundle0204
import PackedBundle0187Part1

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm6.Tower32

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner
open Lvm Lvm.E2V Lvm6 Lvm6.Ring Lvm6.Ring32 Lvm6.Subfield32 Lvm6.Subfield32.Whir Lvm6.Subfield32.Deployed Lvm6.V
open Polynomial Finset

/-! ## Exact tower bridge constants: `β = x / (1 + x)`, `invOnePlusG = (1 + x)⁻¹` -/

/-- `(1 + x)⁻¹ ∈ FK`. -/
def invOnePlusGFK : FK := (1 + FK.x)⁻¹

/-- `β = x / (1 + x) ∈ FK`. -/
def betaFK : FK := FK.x * invOnePlusGFK

/-- `(1 + x)⁻¹` in `FE2`. -/
def invOnePlusGFE2 : FE2 := FE2.ofK invOnePlusGFK

/-- `β = x / (1 + x)` in `FE2`. -/
def betaFE2 : FE2 := FE2.ofK betaFK

/-- `(1 + x)⁻¹` in `E2`. -/
noncomputable def invOnePlusG : E2 := ofK2 invOnePlusGFK.toBF64

/-- `β = x / (1 + x)` in `E2`. -/
noncomputable def betaE2 : E2 := ofK2 betaFK.toBF64

theorem toE2_invOnePlusGFE2 : FE2.toE2 invOnePlusGFE2 = invOnePlusG := rfl

theorem toE2_betaFE2 : FE2.toE2 betaFE2 = betaE2 := rfl

private theorem invOnePlusGFK_mul : (1 + FK.x) * invOnePlusGFK = 1 := by decide +kernel
private theorem one_add_betaFK : 1 + betaFK = invOnePlusGFK := by decide +kernel
private theorem betaFK_def : betaFK = FK.x * invOnePlusGFK := rfl

theorem one_add_g_mul_invOnePlusG : (1 + ofK2 g) * invOnePlusG = 1 := by
  have hK : (1 + g) * invOnePlusGFK.toBF64 = 1 := by
    have h := congrArg FK.toBF64 invOnePlusGFK_mul
    rw [FK.toBF64_mul, FK.toBF64_add, FK.toBF64_one, FK_x_toBF64] at h
    exact h
  calc (1 + ofK2 g) * invOnePlusG
      = ofK2 ((1 + g) * invOnePlusGFK.toBF64) := by simp [invOnePlusG, ofK2, map_add, map_mul]
    _ = ofK2 1 := by rw [hK]
    _ = 1 := by simp [ofK2]

theorem invOnePlusG_ne_zero : invOnePlusG ≠ 0 := by
  intro h
  have := one_add_g_mul_invOnePlusG
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem one_add_betaE2 : 1 + betaE2 = invOnePlusG := by
  have h := congrArg (fun a : FK ↦ ofK2 a.toBF64) one_add_betaFK
  simpa only [FK.toBF64_add, FK.toBF64_one, ofK2, map_add, map_one, betaE2, invOnePlusG] using h

theorem betaE2_eq : betaE2 = invOnePlusG * ofK2 g := by
  have h := congrArg (fun a : FK ↦ ofK2 a.toBF64) betaFK_def
  rw [FK.toBF64_mul, FK_x_toBF64] at h
  simp only [ofK2, map_mul, betaE2, invOnePlusG] at h ⊢
  rw [h, mul_comm]

/-! ## Packing and unpacking a `K`-stack into a `GF(2^32)`-stack (limb bit at bit 0) -/

/-- Reconstruct a `K`-valued stack from a `GF(2^32)`-valued stack (limb bit `c ∈ {0, 1}` at LSB). -/
def unpackStack32 (q32 : Stack) : Stack :=
  fun w ↦ q32 (2 * w) + g * q32 (2 * w + 1)

/-- Split a `K`-valued stack into its `GF(2^32)`-valued `{1, g}` tower limbs (limb bit at LSB). -/
def packStack32 (q : Stack) : Stack :=
  fun n ↦ if n % 2 = 0 then lo32K (q (n / 2)) else hi32K (q (n / 2))

theorem packStack32_mem_low (q : Stack) (n : ℕ) : packStack32 q n ∈ low := by
  unfold packStack32
  split_ifs
  · exact lo32K_mem_low _
  · exact hi32K_mem_low _

theorem unpack_packStack32 (q : Stack) (w : ℕ) : unpackStack32 (packStack32 q) w = q w := by
  unfold unpackStack32 packStack32
  have h0 : (2 * w) % 2 = 0 := by omega
  have h1 : (2 * w + 1) % 2 ≠ 0 := by omega
  have d0 : (2 * w) / 2 = w := by omega
  have d1 : (2 * w + 1) / 2 = w := by omega
  rw [ite_eq_left h0, ite_eq_right h1, d0, d1]
  exact (eq_lo32K_add_hi32K (q w)).symm

/-! ## Lifting any `StackClaim6` on `M` vars to `M + 1` vars via `β = x / (1 + x)` -/

/-- Lift a `K`-word stack claim on `M` vars to a `GF(2^32)`-word stack claim on `M + 1` vars
(limb bit at index `0`): `W'(x₀ :: x') = (1 + β + x₀) · W(x')`, target `(1 + g)⁻¹ · v`. -/
noncomputable def liftTower (c : StackClaim6) : StackClaim6 :=
  (fun pt ↦ (1 + betaE2 + pt.headD 0) * c.1 pt.tail, invOnePlusG * c.2)

/-- Computable `FE2` twin of `liftTower`. -/
def liftTowerF (c : FClaim) : FClaim :=
  ⟨fun pt ↦ (1 + betaFE2 + pt.headD 0) * c.f pt.tail, invOnePlusGFE2 * c.v⟩

theorem liftTowerF_dec (c : FClaim) : (liftTowerF c).dec = liftTower c.dec := by
  simp only [FClaim.dec, liftTowerF, liftTower]
  refine Prod.ext (funext fun x ↦ ?_) ?_
  · dsimp only
    rw [toE2_mul', toE2_add', toE2_add', toE2_one', toE2_betaFE2]
    have hhd : FE2.toE2 ((x.map FE2.ofE2).headD 0) = x.headD 0 := by
      cases x with
      | nil => simp
      | cons a xs => simp [FE2.toE2_ofE2]
    have htl : (x.map FE2.ofE2).tail = x.tail.map FE2.ofE2 := by
      cases x <;> rfl
    rw [hhd, htl]
  · rw [toE2_mul', toE2_invOnePlusGFE2]

theorem boolPt_succ_two_mul (M w : ℕ) :
    boolPt (M + 1) (2 * w) = (0 : E2) :: boolPt M w := by
  unfold boolPt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [Nat.testBit_zero]
  · refine List.map_congr_left fun i _ ↦ ?_
    simp [Function.comp_apply, Nat.testBit_succ, show 2 * w / 2 = w by omega]

theorem boolPt_succ_two_mul_add_one (M w : ℕ) :
    boolPt (M + 1) (2 * w + 1) = (1 : E2) :: boolPt M w := by
  unfold boolPt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [Nat.testBit_zero]
  · refine List.map_congr_left fun i _ ↦ ?_
    simp [Function.comp_apply, Nat.testBit_succ, show (2 * w + 1) / 2 = w by omega]

/-- **Exact tower bridge soundness & completeness (unconditional on `q32`!)**:
`(liftTower c).Holds (M + 1) q32 ↔ c.Holds M (unpackStack32 q32)`. -/
theorem liftTower_holds_iff (M : ℕ) (c : StackClaim6) (q32 : Stack) :
    (liftTower c).Holds (M + 1) q32 ↔ c.Holds M (unpackStack32 q32) := by
  unfold StackClaim6.Holds liftTower
  dsimp only
  have hsum : ∑ x : Fin (2 ^ (M + 1)),
        (1 + betaE2 + (boolPt (M + 1) x).headD 0) * c.1 (boolPt (M + 1) x).tail * algebraMap K E2 (q32 x) =
      invOnePlusG * ∑ w : Fin (2 ^ M), c.1 (boolPt M w) * algebraMap K E2 (unpackStack32 q32 w) := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ (1 + betaE2 + (boolPt (M + 1) x).headD 0) *
      c.1 (boolPt (M + 1) x).tail * algebraMap K E2 (q32 x)),
      Fin.sum_univ_eq_sum_range (fun w ↦ c.1 (boolPt M w) * algebraMap K E2 (unpackStack32 q32 w)),
      pow_succ', sum_range_two_mulW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [boolPt_succ_two_mul, boolPt_succ_two_mul_add_one]
    simp only [List.headD_cons, List.tail_cons, add_zero]
    have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
    have hb1 : 1 + betaE2 + (1 : E2) = betaE2 := by linear_combination h2
    rw [hb1, one_add_betaE2, betaE2_eq]
    unfold unpackStack32
    simp only [map_add, map_mul]
    change invOnePlusG * c.1 (boolPt M w) * ofK2 (q32 (2 * w)) +
        invOnePlusG * ofK2 g * c.1 (boolPt M w) * ofK2 (q32 (2 * w + 1)) =
      invOnePlusG * (c.1 (boolPt M w) * (ofK2 (q32 (2 * w)) + ofK2 g * ofK2 (q32 (2 * w + 1))))
    ring
  rw [hsum]
  constructor
  · intro h
    exact mul_left_cancel₀ invOnePlusG_ne_zero h
  · intro h
    rw [h]

/-- `liftTower` preserves `Multiaffine`: `M` vars -> `M + 1` vars. -/
theorem liftTower_multiaffine (M : ℕ) (c : StackClaim6) (hc : c.Multiaffine M) :
    (liftTower c).Multiaffine (M + 1) := by
  intro pt hpt
  cases pt with
  | nil => simp at hpt
  | cons a xs =>
    have hxs : xs.length = M := by simpa using hpt
    dsimp only [liftTower]
    simp only [List.headD_cons, List.tail_cons]
    rw [hc xs hxs, Fin.sum_univ_eq_sum_range (fun w ↦ c.1 (boolPt M w) * eqPt (boolPt M w) xs),
      Fin.sum_univ_eq_sum_range (fun x ↦ ((1 + betaE2 + (boolPt (M + 1) x).headD 0) *
        c.1 (boolPt (M + 1) x).tail) * eqPt (boolPt (M + 1) x) (a :: xs)),
      pow_succ', sum_range_two_mulW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [boolPt_succ_two_mul, boolPt_succ_two_mul_add_one]
    simp only [List.headD_cons, List.tail_cons, add_zero]
    have he0 : eqPt ((0 : E2) :: boolPt M w) (a :: xs) = (1 + a) * eqPt (boolPt M w) xs := by
      simp [eqPt]
    have he1 : eqPt ((1 : E2) :: boolPt M w) (a :: xs) = a * eqPt (boolPt M w) xs := by
      have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
      simp only [eqPt, List.zipWith_cons_cons, List.prod_cons, one_mul]
      have h11 : (1 : E2) + 1 = 0 := by linear_combination h2
      rw [h11, zero_mul, add_zero]
    have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
    rw [he0, he1]
    linear_combination -(a * c.1 (boolPt M w) * eqPt (boolPt M w) xs) * h2 -
      (betaE2 * a * c.1 (boolPt M w) * eqPt (boolPt M w) xs) * h2

/-! ## `encode^T` basis transform for `spongeEnd6Multi` -/

/-- Transpose of `Subfield32.encode` applied to a 64-entry polynomial-basis weight vector `W`:
`encodeTW W c b = Σ_{z < 64} (coordinates[32*c + b]).testBit z · W(z)` for `c ∈ {0, 1}`, `b < 32`. -/
def encodeTW {F : Type} [Field F] (W : ℕ → F) (c b : ℕ) : F :=
  ∑ z ∈ range 64, if (Subfield32.coordinates.getD (32 * c + b) 0).testBit z then W z else 0

theorem toE2_encodeTW (W : ℕ → FE2) (c b : ℕ) :
    FE2.toE2 (encodeTW W c b) = encodeTW (fun z ↦ FE2.toE2 (W z)) c b := by
  unfold encodeTW
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp [coe_tE]

private theorem xor_bitF (a b : Bool) : (bitF (xor a b) : E2) = bitF a + bitF b := by
  cases a <;> cases b <;> simp [bitF, CharTwo.add_self_eq_zero]

private def maskLowBits (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => maskLowBits v n ^^^ (if v.testBit n then 2 ^ n else 0)

private theorem maskLowBits_testBit (v : ℕ) : ∀ (n i : ℕ),
    (maskLowBits v n).testBit i = (decide (i < n) && v.testBit i)
  | 0, i => by simp [maskLowBits]
  | n + 1, i => by
    simp only [maskLowBits, Nat.testBit_xor, maskLowBits_testBit v n i]
    by_cases h : v.testBit n = true
    · rw [ite_eq_left h, Nat.testBit_two_pow]
      by_cases hi : i < n
      · simp [hi, show n ≠ i by omega, show i < n + 1 by omega]
      · by_cases heq : n = i
        · subst heq; simp [h]
        · simp [hi, heq, show ¬ (i < n + 1) by omega]
    · rw [ite_eq_right h, Nat.zero_testBit, Bool.xor_false]
      by_cases hi : i < n
      · simp [hi, show i < n + 1 by omega]
      · by_cases heq : i = n
        · subst heq; simp [Bool.eq_false_iff.mpr h]
        · simp [hi, show ¬ (i < n + 1) by omega]

private theorem maskLowBits_eq {v n : ℕ} (hv : v < 2 ^ n) : maskLowBits v n = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [maskLowBits_testBit]
  by_cases hi : i < n
  · simp [hi]
  · simp only [decide_eq_false hi, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem encode_zero' : Subfield32.encode 0 = 0 := by
  have h := Subfield32.change_xor Subfield32.gates 0 0
  rw [Nat.xor_self, Nat.xor_self] at h
  exact h

private theorem encode_maskLowBits_bitF (v z : ℕ) : ∀ n ≤ 64,
    (bitF ((Subfield32.encode (maskLowBits v n)).testBit z) : E2) =
      ∑ k ∈ range n, (if (Subfield32.coordinates.getD k 0).testBit z then (1 : E2) else 0) *
        bitF (v.testBit k)
  | 0, _ => by simp [maskLowBits, encode_zero', bitF]
  | n + 1, hn => by
    rw [maskLowBits, Subfield32.encode, Subfield32.change_xor, Nat.testBit_xor, xor_bitF,
      ← Subfield32.encode, ← Subfield32.encode, encode_maskLowBits_bitF v z n (by omega),
      Finset.sum_range_succ]
    congr 1
    have hcoord : Subfield32.encode (2 ^ n) = Subfield32.coordinates.getD n 0 := by
      have hlen : n < Subfield32.coordinates.size := by
        have hs : Subfield32.coordinates.size = 64 := by decide
        omega
      have hex := Subfield32.coordinates_exact ⟨n, by omega⟩
      rw [hex, getElem!_pos Subfield32.coordinates n hlen, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlen, Option.getD_some]
    cases h : v.testBit n with
    | false => simp [bitF, encode_zero']
    | true => simp [bitF, hcoord]

private theorem encode_testBit_eq_sum_bitF {v : ℕ} (hv : v < 2 ^ 64) (z : ℕ) :
    (bitF ((Subfield32.encode v).testBit z) : E2) =
      ∑ k ∈ range 64, (if (Subfield32.coordinates.getD k 0).testBit z then (1 : E2) else 0) *
        bitF (v.testBit k) := by
  conv_lhs => rw [← maskLowBits_eq hv]
  exact encode_maskLowBits_bitF v z 64 le_rfl

/-- **Exact `encode^T` identity**: for `a0, a1 ∈ Subfield32.low`, weighting the 64 polynomial-basis
bits of `a0 + g * a1` by `W` equals weighting the 32+32 `Subfield32` basis bits of `a0` and `a1` by `encodeTW W`. -/
theorem sum_bitF_unpack_eq_encodeTW (W : ℕ → E2) {a0 a1 : K} (h0 : a0 ∈ low) (h1 : a1 ∈ low) :
    ∑ z ∈ range 64, W z * bitF ((a0 + g * a1).toBitVec.getLsbD z) =
      ∑ c ∈ range 2, ∑ b : Fin 32, encodeTW W c b.val * bitOf32 (if c = 0 then a0 else a1) b := by
  obtain ⟨h0lt, h0pt⟩ := decode_low h0
  obtain ⟨h1lt, h1pt⟩ := decode_low h1
  set d0 := decode a0.toBitVec.toNat
  set d1 := decode a1.toBitVec.toNat
  set v := d0 + d1 * 2 ^ 32
  have hv_lt : v < 2 ^ 64 := by
    have : d0 + d1 * 2 ^ 32 < 2 ^ 32 + 2 ^ 32 * 2 ^ 32 := by nlinarith
    omega
  have hsum_eq : a0 + g * a1 = point v := by
    rw [← h0pt, ← h1pt, ← point_split32 h0lt h1lt]
  have hbit : ∀ z ∈ range 64,
      (bitF ((a0 + g * a1).toBitVec.getLsbD z) : E2) =
        ∑ c ∈ range 2, ∑ b : Fin 32,
          (if (Subfield32.coordinates.getD (32 * c + b.val) 0).testBit z then (1 : E2) else 0) *
            bitOf32 (if c = 0 then a0 else a1) b := by
    intro z hz
    have hz64 : z < 64 := Finset.mem_range.mp hz
    have hlsb : (a0 + g * a1).toBitVec.getLsbD z = (Subfield32.encode v).testBit z := by
      rw [hsum_eq, point]
      change (BF64.ofBitVec (BitVec.ofNat 64 (Subfield32.encode v))).toBitVec.getLsbD z = _
      rw [BF64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat]
      simp [hz64]
    rw [hlsb, encode_testBit_eq_sum_bitF hv_lt z]
    have hsplit : ∀ f : ℕ → E2, ∑ k ∈ range 64, f k = ∑ c ∈ range 2, ∑ b : Fin 32, f (32 * c + b.val) := by
      intro f
      rw [show (64 : ℕ) = 32 + 32 by rfl, Finset.sum_range_add]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, ← Fin.sum_univ_eq_sum_range]
    rw [hsplit]
    refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hc2 : c < 2 := Finset.mem_range.mp hc
    have hb32 : b.val < 32 := b.isLt
    have htv : v.testBit (32 * c + b.val) = if c = 0 then d0.testBit b.val else d1.testBit b.val := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hsp : d1 * 2 ^ 32 = (d1 * 2 ^ (32 - b.val)) * 2 ^ b.val := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        have hd : v / 2 ^ b.val = d0 / 2 ^ b.val + d1 * 2 ^ (32 - b.val) := by
          show (d0 + d1 * 2 ^ 32) / 2 ^ b.val = _
          rw [hsp, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hd]
        obtain ⟨k, hk⟩ : 2 ∣ d1 * 2 ^ (32 - b.val) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) d1
        rw [hk, Nat.add_mul_mod_self_left]
      · simp only [Nat.mul_one, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hd : v / 2 ^ (32 + b.val) = d1 / 2 ^ b.val := by
          show (d0 + d1 * 2 ^ 32) / 2 ^ (32 + b.val) = _
          rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt h0lt, zero_add]
        rw [hd]
    rw [htv]
    congr 1
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
      simp [bitOf32, bitF, d0, d1]
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [hbit z hz, Finset.mul_sum]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_congr rfl fun z _ ↦ Finset.mul_sum .., Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  unfold encodeTW
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> ring

/-! ## 32-slice claims (`SliceClaim32`) and `ringOf32` bridge -/

/-- A 32-slice claim on `GF(2^32)` basis bits (`Subfield32.decode` bits `0..31`) at point `pt`. -/
structure SliceClaim32 where
  pt : List E2
  s : Fin 32 → E2

/-- `c : SliceClaim32` holds of `q : Stack` on `M` vars when each bit-slice `b < 32` evaluates to `c.s b`. -/
def SliceClaim32.Holds (M : ℕ) (c : SliceClaim32) (q : Stack) : Prop :=
  ∀ i : Fin 32, ∑ x : Fin (2 ^ M), eqPt c.pt (boolPt M x) * bitOf32 (q x) i = c.s i

/-- True 32-slice evaluations of `q` at `c.pt`. -/
def zS32 (M : ℕ) (c : SliceClaim32) (q : Stack) (i : Fin 32) : E2 :=
  ∑ x : Fin (2 ^ M), eqPt c.pt (boolPt M x) * bitOf32 (q x) i

theorem sliceHolds32_iff (M : ℕ) (c : SliceClaim32) (q : Stack) :
    c.Holds M q ↔ c.s = zS32 M c q := by
  constructor
  · intro h; funext i; exact (h i).symm
  · intro h i; rw [h]; rfl

/-- `Ring32` claim of a 32-slice claim (`f` of length 4, `g` of length 8). -/
def ringOf32 (c : SliceClaim32) (f g : List E2) : StackClaim6 :=
  (fun x ↦ ringWeight c.pt (x.take c.pt.length) (ringCoefficients f g),
    ringTarget32 u32E2 (List.ofFn c.s) f g)

/-- Multiaffinity of `ringOf32` (for any `f, g : List E2`). -/
theorem ringOf32_mle (M : ℕ) (c : SliceClaim32) (hc : c.pt.length = M) (f g : List E2) :
    Claim.Mle M (ringOf32 c f g) := by
  intro x
  show ringWeight c.pt ((List.ofFn x).take c.pt.length) (ringCoefficients f g) =
    ∑ u : Fin M → Bool, ringWeight c.pt ((List.ofFn (bitV u)).take c.pt.length)
      (ringCoefficients f g) * eqP (bitV u) x
  rw [hc, List.take_of_length_le (by simp)]
  have htake : ∀ u : Fin M → Bool, (List.ofFn (bitV u : Fin M → E2)).take M = List.ofFn (bitV u) := fun u ↦
    List.take_of_length_le (by simp)
  simp_rw [htake]
  obtain ⟨r, hr⟩ : ∃ r : Fin M → E2, c.pt = List.ofFn r :=
    ⟨fun i ↦ c.pt[i.val]'(by rw [hc]; exact i.2), List.ext_getElem (by simp [hc]) fun _ _ _ ↦ by simp⟩
  rw [hr, ringWeight_ofFn]
  simp_rw [ringWeight_ofFn, idxSum_eq_sum_range, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, sum_eqP_mul_eqP]

/-- **Defect of `ringOf32` on any `Subfield32.low`-valued stack `q`**. -/
theorem sdef_ringOf32 (M : ℕ) (c : SliceClaim32) (hc : c.pt.length = M)
    (f : Fin 4 → E2) (g : Fin 8 → E2) (q : Stack) (hlow : ∀ x : Fin (2 ^ M), q x ∈ low) :
    sdef M (ringOf32 c (List.ofFn f) (List.ofFn g)) q =
      ∑ i : Fin 32, ringW32 i * frobPhi 8 f g (zS32 M c q i) -
        ringTarget32 u32E2 (List.ofFn c.s) (List.ofFn f) (List.ofFn g) := by
  obtain ⟨r, hpt⟩ : ∃ r : Fin M → E2, c.pt = List.ofFn r :=
    ⟨fun i ↦ c.pt[i.val]'(by rw [hc]; exact i.2), List.ext_getElem (by simp [hc]) fun _ _ _ ↦ by simp⟩
  have hw : ∀ u : Fin M → Bool, (ringOf32 c (List.ofFn f) (List.ofFn g)).1
      (List.ofFn (bitV u : Fin M → E2)) = frobPhi 8 f g (eqP r (bitV u)) := by
    intro u
    change ringWeight c.pt ((List.ofFn (bitV u : Fin M → E2)).take c.pt.length)
      (ringCoefficients (List.ofFn f) (List.ofFn g)) = _
    rw [hpt, List.length_ofFn, List.take_of_length_le (by simp), ringWeight_ofFn, frobPhi32_eqP]
  have hs : ∀ i, sliceExt32 (qb M q) r i = zS32 M c q i := by
    intro i
    simp only [sliceExt32, zS32]
    rw [← (bitsOf_bijective M).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [qb_bitsOf, boolPt_eq, hpt, eqPt_ofFn]
  have hlowb : ∀ u : Fin M → Bool, qb M q u ∈ low := fun u ↦ hlow _
  have hsum : ∑ x : Fin (2 ^ M), (ringOf32 c (List.ofFn f) (List.ofFn g)).1 (boolPt M x) *
      algebraMap K E2 (q x) = ∑ u, frobPhi 8 f g (eqP r (bitV u)) * ofK2 (qb M q u) := by
    rw [← (bitsOf_bijective M).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [boolPt_eq, hw, qb_bitsOf]
  have hrc := ring_complete32 f g (qb M q) hlowb r
  unfold sdef
  rw [hsum, hrc]
  have h2 : (ringOf32 c (List.ofFn f) (List.ofFn g)).2 =
      ringTarget32 u32E2 (List.ofFn c.s) (List.ofFn f) (List.ofFn g) := rfl
  rw [h2]
  exact congrArg (· - ringTarget32 u32E2 (List.ofFn c.s) (List.ofFn f) (List.ofFn g))
    (Finset.sum_congr rfl fun i _ ↦ by rw [hs i])

/-- **Soundness count for `ringOf32`**: for a `low`-valued stack whose 32-slice claim is false,
at most `2 * |E2|^11` pairs `(f, g) ∈ E2^4 × E2^8` make `ringOf32` hold. -/
theorem card_ringOf32Bad_le (M : ℕ) (c : SliceClaim32) (hc : c.pt.length = M) (q : Stack)
    (hlow : ∀ x : Fin (2 ^ M), q x ∈ low) (hbad : ¬ c.Holds M q) :
    (univ.filter fun x : (Fin 4 → E2) × (Fin 8 → E2) ↦
        sdef M (ringOf32 c (List.ofFn x.1) (List.ofFn x.2)) q = 0).card ≤
      2 * (2 ^ 128) ^ 11 := by
  classical
  have hne : c.s ≠ zS32 M c q := fun h ↦ hbad ((sliceHolds32_iff M c q).mpr h)
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (card_ringBad32_le hne)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [sdef_ringOf32 M c hc x.1 x.2 q hlow, sub_eq_zero] at hx
  exact hx.symm

/-- Computable 32-slice claim in `FE2`. -/
structure SliceF32 where
  pt : List FE2
  s : List FE2

def SliceF32.dec (c : SliceF32) : SliceClaim32 :=
  ⟨c.pt.map FE2.toE2, fun z ↦ (c.s.map FE2.toE2).getD z 0⟩

/-- Computable `ringOf32` in `FE2`. -/
def ringOf32F (c : SliceF32) (f g : List FE2) : FClaim :=
  ⟨fun x ↦ ringWeight c.pt (x.take c.pt.length) (ringCoefficients f g),
    ringTarget32 u32FE2 (List.ofFn fun z : Fin 32 ↦ c.s.getD z 0) f g⟩

theorem ringOf32F_dec (c : SliceF32) (f g : List FE2) :
    (ringOf32F c f g).dec = ringOf32 c.dec (f.map FE2.toE2) (g.map FE2.toE2) := by
  simp only [FClaim.dec, ringOf32F, ringOf32, SliceF32.dec, List.length_map]
  congr 1
  · funext x
    rw [toE2_ringWeight, ← toE2_ringCoefficients]
    simp only [List.map_take, map_toE2_ofE2]
  · rw [toE2_ringTarget32, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun z ↦ ?_)
    simp only [Function.comp_apply, toE2_getD]

/-! ## `Subfield32.low` polynomial coefficient & `lowMsgF` lifting -/

private noncomputable def frob32Hom : K →+* K := iterateFrobenius K 2 32

private theorem mem_low_iff_frob32 (a : K) : a ∈ low ↔ frob32Hom a = a := by
  rfl

/-- **`Subfield32.low` values at more points of `low` than the degree force `low` coefficients.** -/
theorem coeff_mem_low_of_agree {n d : ℕ} (P : K[X]) (hP : P.natDegree ≤ d) (pts : Fin n → K)
    (hinj : Function.Injective pts) (hpts : ∀ x, pts x ∈ low) (S : Finset (Fin n)) (hS : d < S.card)
    (hval : ∀ x ∈ S, P.eval (pts x) ∈ low) : P.map frob32Hom = P := by
  set Q : K[X] := P.map frob32Hom - P
  have hQdeg : Q.natDegree ≤ d := by
    calc Q.natDegree ≤ max (P.map frob32Hom).natDegree P.natDegree := natDegree_sub_le _ _
      _ ≤ max P.natDegree P.natDegree := max_le_max natDegree_map_le le_rfl
      _ = P.natDegree := max_self _
      _ ≤ d := hP
  have hQ0 : Q = 0 := by
    by_contra hne
    have hroots : S.card ≤ Q.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn pts (fun x hx ↦ ?_) hinj.injOn
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub]
      have hpx : frob32Hom (pts x) = pts x := (mem_low_iff_frob32 _).mp (hpts x)
      have hfx : frob32Hom (P.eval (pts x)) = P.eval (pts x) := (mem_low_iff_frob32 _).mp (hval x hx)
      conv_lhs => arg 1; rw [← hpx, Polynomial.eval_map_apply]
      rw [hfx, sub_self]
    have := (hroots.trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
    have := this.trans hQdeg
    omega
  exact sub_eq_zero.mp hQ0

private theorem vanishing_map_frob32 {i : ℕ} (hi : i ≤ 32) :
    (vanishing i).map frob32Hom = vanishing i := by
  unfold vanishing
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv32 : v < 2 ^ 32 :=
    lt_of_lt_of_le (Finset.mem_range.mp hv) (Nat.pow_le_pow_right (by norm_num) hi)
  have hpt : frob32Hom (point v) = point v := (mem_low_iff_frob32 _).mp (point_mem hv32)
  simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hpt]

private theorem normVanishing_map_frob32 {i : ℕ} (hi : i < 32) :
    (normVanishing i).map frob32Hom = normVanishing i := by
  unfold normVanishing
  have hv : vanishingAt i (basisVec i) ∈ low :=
    vanishingAt_mem (by omega) (point_pow_mem hi)
  have hinv : frob32Hom (vanishingAt i (basisVec i))⁻¹ = (vanishingAt i (basisVec i))⁻¹ :=
    (mem_low_iff_frob32 _).mp (low.inv_mem hv)
  rw [Polynomial.map_mul, Polynomial.map_C, hinv, vanishing_map_frob32 (by omega)]

private theorem novel_map_frob32 {j : ℕ} (hj : j < 2 ^ 32) :
    (novel j).map frob32Hom = novel j := by
  unfold novel
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i < 32
  · split_ifs
    · exact normVanishing_map_frob32 hi
    · exact Polynomial.map_one _
  · have htb : j.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [htb]

/-- **Any `low`-coefficient polynomial decodes via `lowMsgF` (`κ ≤ 32`) into `Subfield32.low` values.** -/
theorem lowMsgF_mem_low {κ : ℕ} (hκ : κ ≤ 32) {P : K[X]} (hP : P.map frob32Hom = P)
    (c : Fin κ → Bool) : lowMsgF (F := K) κ P c ∈ low := by
  have hmsg : msgPolyF (F := K) κ (fun u ↦ frob32Hom (lowMsgF (F := K) κ P u)) =
      (msgPolyF (F := K) κ (lowMsgF (F := K) κ P)).map frob32Hom := by
    simp only [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
      Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hlt : bitsToNat u < 2 ^ 32 :=
      lt_of_lt_of_le (bitsToNat_lt u) (Nat.pow_le_pow_right (by norm_num) hκ)
    simp only [novelF, Algebra.algebraMap_self, Polynomial.map_id, novel_map_frob32 hlt]
  have hmod : (msgPolyF (F := K) κ (lowMsgF (F := K) κ P)).map frob32Hom =
      msgPolyF (F := K) κ (lowMsgF (F := K) κ P) := by
    rw [msgPolyF_lowMsgF (by omega), vanF, Algebra.algebraMap_self, Polynomial.map_id]
    have hmon : (vanishing κ).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _
    rw [map_modByMonic frob32Hom hmon, hP, vanishing_map_frob32 hκ]
  have hinj := msgPolyF_injective (F := K) (by omega : κ ≤ 64) (hmsg.trans hmod)
  exact (mem_low_iff_frob32 _).mpr (congrFun hinj c)

/-- **Combined `E2`-polynomial lifting into `Subfield32.low`**: if `P : E2[X]` of degree `≤ d` takes
`Subfield32.low` values at `> d` injective points of `Subfield32.low`, then `lowMsgF κ P` (`κ ≤ 32`)
takes `Subfield32.low` values in `K`. -/
theorem lowMsgF_re_mem_low_of_agree {n d κ : ℕ} (hκ : κ ≤ 32) (P : E2[X]) (hP : P.natDegree ≤ d)
    (pts : Fin n → K) (hinj : Function.Injective pts) (hpts : ∀ x, pts x ∈ low)
    (S : Finset (Fin n)) (hS : d < S.card)
    (hval : ∀ x ∈ S, ∃ a : K, a ∈ low ∧ P.eval (algebraMap K E2 (pts x)) = algebraMap K E2 a)
    (c : Fin κ → Bool) : (lowMsgF κ P c).re ∈ low := by
  have him : ∀ x ∈ S, (P.eval (algebraMap K E2 (pts x))).im = 0 := fun x hx ↦ by
    obtain ⟨a, _, ha⟩ := hval x hx
    rw [ha, QuadraticAlgebra.algebraMap_im]
  have hlifts : P ∈ Polynomial.lifts (algebraMap K E2) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    exact Lvm6.Subfield32.Deployed.coeff_mem_range_of_agree P hP pts hinj S hS him j
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).mp hlifts
  have hQdeg : Q.natDegree ≤ d := by
    have hinjK : Function.Injective (algebraMap K E2) := RingHom.injective _
    rw [← Polynomial.natDegree_map_eq_of_injective hinjK, hQ]
    exact hP
  have hQval : ∀ x ∈ S, Q.eval (pts x) ∈ low := fun x hx ↦ by
    obtain ⟨a, ha, hPe⟩ := hval x hx
    have hev : algebraMap K E2 (Q.eval (pts x)) = algebraMap K E2 a := by
      rw [← Polynomial.eval_map_apply, hQ, hPe]
    rw [RingHom.injective (algebraMap K E2) hev]
    exact ha
  have hQfrob := coeff_mem_low_of_agree Q hQdeg pts hinj hpts S hS hQval
  have hlm : lowMsgF κ P c = algebraMap K E2 (lowMsgF (F := K) κ Q c) := by
    rw [← hQ, Lvm6.Subfield32.Deployed.lowMsgF_map (by omega)]
  rw [hlm]
  exact lowMsgF_mem_low hκ hQfrob c

/-! ## Dual-trace basis `tau32`, Frobenius automorphisms, and `FrobBundle32` (`Direct-Frobenius-SP` + `Merged-W-Frob`) -/

/-- Dual-trace basis of `{1, u, ..., u^31}` in `Subfield32.low`: `Tr_32(tau32FK[b] * u^{b'}) = δ_{b, b'}`. -/
def tau32FK : Array FK := #[
  ⟨0x09e56ef68ebac549⟩, ⟨0x415022a1eb751cbc⟩, ⟨0xb2ad74fdced76ffc⟩, ⟨0xf46eca7f40428701⟩,
  ⟨0x06eb6a6144088155⟩, ⟨0xb594ab8d7b8a3ae2⟩, ⟨0xa4f48fa0a19736ce⟩, ⟨0x5f9d1276d85605fe⟩,
  ⟨0x4628a7cd424a664a⟩, ⟨0x4c94738792cadb23⟩, ⟨0x55309073be36f8d3⟩, ⟨0x0c033cfde7f381c4⟩,
  ⟨0xffb91df88a275446⟩, ⟨0xb42ca1cd7ad83b77⟩, ⟨0x45c4196426411548⟩, ⟨0xb0be6180df3645b7⟩,
  ⟨0x1c1e25f9042fcbcc⟩, ⟨0xfd8c61c21c9113e1⟩, ⟨0x0cff114c36af785f⟩, ⟨0x490a2338a68c259a⟩,
  ⟨0xb2258ae21504a22a⟩, ⟨0x05bfc59216a8708b⟩, ⟨0xe9ce20fa1a892f5c⟩, ⟨0x4a845437351869cc⟩,
  ⟨0x47e8a3c7c45bbb45⟩, ⟨0x0bd14717c161f1ed⟩, ⟨0x43a0e999990b8d88⟩, ⟨0x1f448c716eb810d1⟩,
  ⟨0xbfad75b9e902f77b⟩, ⟨0xbc35b5c760726638⟩, ⟨0x5d22e063f2cf20c2⟩, ⟨0xbddbb22627f39c5a⟩
]

/-- Polynomial-basis trace dual for limb `c = 0`: `sigma32FK0[z] = Σ_{b < 32} (coords[b].testBit z) · tau32FK[b]`. -/
def sigma32FK0 : Array FK := #[
  ⟨0x49644ef650b5eb6d⟩, ⟨0x4684470983c5e9bc⟩, ⟨0x4056f58082cd62cb⟩, ⟨0xf70d2329e48ec8e7⟩,
  ⟨0x023cfc26b3ccb662⟩, ⟨0x0534258545ebeedb⟩, ⟨0xa27a88ef3be32e3d⟩, ⟨0x5da37b0a7211ee2e⟩,
  ⟨0xe5d460acb0327603⟩, ⟨0xfd1e3b818747e1f5⟩, ⟨0x1e8bdf66443461f0⟩, ⟨0xf22fc612fa8a10eb⟩,
  ⟨0x5a766af816aec910⟩, ⟨0x017139452eb7c7f7⟩, ⟨0x0f88bf9ee9f6b7af⟩, ⟨0xb7902bac52a272bb⟩,
  ⟨0x5ac1d9c5f2a022e7⟩, ⟨0xb5fd9ddc6910fb68⟩, ⟨0x5ef7e7e689e0761f⟩, ⟨0xab747633c540183c⟩,
  ⟨0xfed98250fc426581⟩, ⟨0x59a737c34105f561⟩, ⟨0xf1a11fca739c4276⟩, ⟨0xfa2e034d4245f87f⟩,
  ⟨0x13b0982e386e4272⟩, ⟨0x452719eaf0c1bad6⟩, ⟨0xb79b8c8720183628⟩, ⟨0xf6f21763f1166840⟩,
  ⟨0x42d9f7ad8b5199d1⟩, ⟨0xe76b731c8f5369d8⟩, ⟨0x14b947f08afbcca9⟩, ⟨0x5417abe87a1d4b1e⟩,
  ⟨0x157b51341ca9226a⟩, ⟨0xb9c3cec00f6c4cd1⟩, ⟨0xba0434693587e571⟩, ⟨0xa12afbc4b3c2d1ca⟩,
  ⟨0xfffd7481601a5801⟩, ⟨0xb28ddd85db0c9559⟩, ⟨0xb152090ecaf73441⟩, ⟨0xf978023ad667d365⟩,
  ⟨0x431e2269fae7e6ae⟩, ⟨0xef2d5d8af8fcde8b⟩, ⟨0x0be5a2365c6e4c37⟩, ⟨0x5914526a8743f6d1⟩,
  ⟨0x5a0eea3d3b6b6694⟩, ⟨0x1102551cb02cf3bc⟩, ⟨0xa3cc3a3b700d1d97⟩, ⟨0xa366142a95174c54⟩,
  ⟨0x040e0633f6772c88⟩, ⟨0xb959b14baea41ec4⟩, ⟨0xf0c1df3482ae1b3f⟩, ⟨0xad3353b974924e58⟩,
  ⟨0xff2a09d1dd1eb374⟩, ⟨0xe0d886996bee38f1⟩, ⟨0xe026c4d3381f3145⟩, ⟨0x532444325d77c582⟩,
  ⟨0xf29aefdb276ae3a9⟩, ⟨0x5190d7343d9ddc5a⟩, ⟨0xe8190211ee16c7aa⟩, ⟨0xe41a1e9600bd5681⟩,
  ⟨0xe39638f7cdf79e88⟩, ⟨0x5d7ec2fe2cda8b48⟩, ⟨0xbff41b90baf51b8f⟩, ⟨0x5d7ec2fe2cda8b48⟩
]

/-- Polynomial-basis trace dual for limb `c = 1`: `sigma32FK1[z] = Σ_{b < 32} (coords[32+b].testBit z) · tau32FK[b]`. -/
def sigma32FK1 : Array FK := #[
  ⟨0x5d7ec2fe2cda8b48⟩, ⟨0x141a8c087c6f6025⟩, ⟨0x4684470983c5e9bc⟩, ⟨0x1d28377eae17e983⟩,
  ⟨0xaa73e1d7c85443af⟩, ⟨0x023cfc26b3ccb662⟩, ⟨0x0534258545ebeedb⟩, ⟨0xa27a88ef3be32e3d⟩,
  ⟨0x5da37b0a7211ee2e⟩, ⟨0xe5d460acb0327603⟩, ⟨0xfd1e3b818747e1f5⟩, ⟨0x1e8bdf66443461f0⟩,
  ⟨0xf22fc612fa8a10eb⟩, ⟨0x5a766af816aec910⟩, ⟨0x017139452eb7c7f7⟩, ⟨0x0f88bf9ee9f6b7af⟩,
  ⟨0xb7902bac52a272bb⟩, ⟨0x5ac1d9c5f2a022e7⟩, ⟨0xb5fd9ddc6910fb68⟩, ⟨0x5ef7e7e689e0761f⟩,
  ⟨0xab747633c540183c⟩, ⟨0xfed98250fc426581⟩, ⟨0x59a737c34105f561⟩, ⟨0xf1a11fca739c4276⟩,
  ⟨0xfa2e034d4245f87f⟩, ⟨0x13b0982e386e4272⟩, ⟨0x452719eaf0c1bad6⟩, ⟨0xb79b8c8720183628⟩,
  ⟨0xf6f21763f1166840⟩, ⟨0x42d9f7ad8b5199d1⟩, ⟨0xe76b731c8f5369d8⟩, ⟨0x14b947f08afbcca9⟩,
  ⟨0x5417abe87a1d4b1e⟩, ⟨0x157b51341ca9226a⟩, ⟨0xb9c3cec00f6c4cd1⟩, ⟨0xba0434693587e571⟩,
  ⟨0xa12afbc4b3c2d1ca⟩, ⟨0xfffd7481601a5801⟩, ⟨0xb28ddd85db0c9559⟩, ⟨0xb152090ecaf73441⟩,
  ⟨0xf978023ad667d365⟩, ⟨0x431e2269fae7e6ae⟩, ⟨0xef2d5d8af8fcde8b⟩, ⟨0x0be5a2365c6e4c37⟩,
  ⟨0x5914526a8743f6d1⟩, ⟨0x5a0eea3d3b6b6694⟩, ⟨0x1102551cb02cf3bc⟩, ⟨0xa3cc3a3b700d1d97⟩,
  ⟨0xa366142a95174c54⟩, ⟨0x040e0633f6772c88⟩, ⟨0xb959b14baea41ec4⟩, ⟨0xf0c1df3482ae1b3f⟩,
  ⟨0xad3353b974924e58⟩, ⟨0xff2a09d1dd1eb374⟩, ⟨0xe0d886996bee38f1⟩, ⟨0xe026c4d3381f3145⟩,
  ⟨0x532444325d77c582⟩, ⟨0xf29aefdb276ae3a9⟩, ⟨0x5190d7343d9ddc5a⟩, ⟨0xe8190211ee16c7aa⟩,
  ⟨0xe41a1e9600bd5681⟩, ⟨0xe39638f7cdf79e88⟩, ⟨0x5d7ec2fe2cda8b48⟩, ⟨0xbff41b90baf51b8f⟩
]

@[inline] def sigma32FK (c z : ℕ) : FK :=
  if c = 0 then sigma32FK0.getD z 0 else sigma32FK1.getD z 0

@[inline] def tau32FE2 (b : Fin 32) : FE2 := FE2.ofK (tau32FK.getD b.1 0)

noncomputable def tau32E2 (b : Fin 32) : E2 := FE2.toE2 (tau32FE2 b)

theorem toE2_tau32FE2 (b : Fin 32) : FE2.toE2 (tau32FE2 b) = tau32E2 b := rfl

/-- Repeated squaring `x^(2^k)` in `FE2`. -/
def frobFE2 : ℕ → FE2 → FE2
  | 0, x => x
  | k + 1, x => frobFE2 k (FE2.sq x)

/-- Inverse Frobenius `x^(2^((128 - k % 128) % 128))` in `FE2`. -/
@[inline] def invFrobFE2 (k : ℕ) (x : FE2) : FE2 :=
  frobFE2 ((128 - k % 128) % 128) x

/-- Frobenius `x^(2^k)` in `E2`. -/
def frobE2 (k : ℕ) (x : E2) : E2 := x ^ 2 ^ k

/-- Inverse Frobenius `x^(2^((128 - k % 128) % 128))` in `E2`. -/
def invFrobE2 (k : ℕ) (x : E2) : E2 := x ^ 2 ^ ((128 - k % 128) % 128)

theorem toE2_frobFE2 : ∀ (k : ℕ) (x : FE2), FE2.toE2 (frobFE2 k x) = frobE2 k (FE2.toE2 x)
  | 0, x => by simp [frobFE2, frobE2]
  | k + 1, x => by
    rw [frobFE2, toE2_frobFE2 k (FE2.sq x), FE2.toE2_sq, frobE2, frobE2, ← sq, ← pow_mul, mul_comm 2, ← pow_succ]

theorem toE2_invFrobFE2 (k : ℕ) (x : FE2) : FE2.toE2 (invFrobFE2 k x) = invFrobE2 k (FE2.toE2 x) :=
  toE2_frobFE2 _ x

theorem frobE2_zero (k : ℕ) : frobE2 k 0 = 0 := zero_pow (Nat.ne_of_gt (Nat.two_pow_pos k))
theorem frobE2_one (k : ℕ) : frobE2 k 1 = 1 := one_pow _
theorem frobE2_add (k : ℕ) (a b : E2) : frobE2 k (a + b) = frobE2 k a + frobE2 k b := by
  unfold frobE2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sq, sq, sq]
    have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
    linear_combination (a ^ 2 ^ k * b ^ 2 ^ k) * h2
theorem frobE2_mul (k : ℕ) (a b : E2) : frobE2 k (a * b) = frobE2 k a * frobE2 k b := mul_pow _ _ _
theorem frobE2_sum {ι : Type*} (s : Finset ι) (f : ι → E2) (k : ℕ) :
    frobE2 k (∑ i ∈ s, f i) = ∑ i ∈ s, frobE2 k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobE2_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, frobE2_add, ih, Finset.sum_insert ha]

theorem invFrobE2_zero (k : ℕ) : invFrobE2 k 0 = 0 := frobE2_zero _
theorem invFrobE2_one (k : ℕ) : invFrobE2 k 1 = 1 := frobE2_one _
theorem invFrobE2_add (k : ℕ) (a b : E2) : invFrobE2 k (a + b) = invFrobE2 k a + invFrobE2 k b := frobE2_add _ _ _
theorem invFrobE2_mul (k : ℕ) (a b : E2) : invFrobE2 k (a * b) = invFrobE2 k a * invFrobE2 k b := frobE2_mul _ _ _
theorem invFrobE2_sum {ι : Type*} (s : Finset ι) (f : ι → E2) (k : ℕ) :
    invFrobE2 k (∑ i ∈ s, f i) = ∑ i ∈ s, invFrobE2 k (f i) := frobE2_sum s f _

theorem frobE2_128 (x : E2) : x ^ 2 ^ 128 = x := by
  have h := FiniteField.pow_card x
  rwa [card_E2] at h

private theorem pow_two_pow_128_mul (m : ℕ) (x : E2) : x ^ 2 ^ (128 * m) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, frobE2_128]

theorem frobE2_invFrobE2 (k : ℕ) (x : E2) : frobE2 k (invFrobE2 k x) = x := by
  unfold frobE2 invFrobE2
  rw [← pow_mul, ← pow_add]
  have hd : 128 ∣ ((128 - k % 128) % 128 + k) := by omega
  obtain ⟨m, hm⟩ := hd
  rw [hm]
  exact pow_two_pow_128_mul m x

theorem invFrobE2_frobE2 (k : ℕ) (x : E2) : invFrobE2 k (frobE2 k x) = x := by
  unfold frobE2 invFrobE2
  rw [← pow_mul, ← pow_add, add_comm]
  have hd : 128 ∣ ((128 - k % 128) % 128 + k) := by omega
  obtain ⟨m, hm⟩ := hd
  rw [hm]
  exact pow_two_pow_128_mul m x

theorem invFrobE2_eqAtF (k : ℕ) : ∀ (pt : List E2) (idx : ℕ),
    invFrobE2 k (E2V.eqAtF pt idx) = E2V.eqAtF (pt.map (invFrobE2 k)) idx
  | [], _ => invFrobE2_one k
  | r :: rs, idx => by
    simp only [E2V.eqAtF, List.map_cons, invFrobE2_mul]
    congr 1
    · split_ifs
      · rfl
      · rw [invFrobE2_add, invFrobE2_one]
    · exact invFrobE2_eqAtF k rs (idx / 2)

theorem invFrobE2_bitF (k : ℕ) (b : Bool) : invFrobE2 k (bitF b) = bitF b := by
  cases b <;> simp [bitF, invFrobE2_zero, invFrobE2_one]

theorem frobE2_bitOf32 (k : ℕ) (a : K) (b : Fin 32) : frobE2 k (bitOf32 a b) = bitOf32 a b := by
  unfold bitOf32
  split_ifs <;> simp [frobE2_zero, frobE2_one]

private def tr32Pair (x : FK) : FK × FK :=
  (List.range 32).foldl (fun (acc : FK × FK) _ ↦ (acc.1 + acc.2, FK.sq acc.2)) (0, x)

private def uPows32FK : Array FK :=
  (Array.range 32).map fun j ↦ ⟨(Subfield32.coordinates.getD j 0).toUInt64⟩

private def uPows32Check : Bool :=
  (uPows32FK.getD 0 0 == 1) &&
  (List.range 31).all fun j ↦ uPows32FK.getD (j + 1) 0 == uPows32FK.getD j 0 * u32FK

private theorem uPows32Check_ok : uPows32Check = true := by decide +kernel

private theorem uPows32FK_toBF64 : ∀ j < 32, (uPows32FK.getD j 0).toBF64 = u32K ^ j
  | 0, _ => by
    have h0 := (Bool.and_eq_true _ _).mp uPows32Check_ok |>.1
    rw [beq_iff_eq.mp h0, FK.toBF64_one, pow_zero]
  | j + 1, hj => by
    have hrec := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp uPows32Check_ok).2 j (List.mem_range.mpr (by omega))
    rw [beq_iff_eq.mp hrec, FK.toBF64_mul, uPows32FK_toBF64 j (by omega), pow_succ]
    rfl

private def tr63Mask : ℕ := 0x55fea689fe21e196
private def p32LoMask : ℕ := 0xa7bf2cb9

private def w32Coords : Array ℕ := #[
  0x292cbafa, 0x0, 0x2, 0x59ada25e, 0x6, 0x621526ce, 0x59ada256, 0xf6738998,
  0x16, 0x586a1026, 0x621526ee, 0x31567df2, 0x59ada216, 0x4a226d4a, 0xf6738918, 0x57cf3f86,
  0x116, 0x472c6c06, 0x586a1226, 0xcb88d060, 0x621522ee, 0x102a6048, 0x315675f2, 0x365558be,
  0x59adb216, 0x5892671e, 0x4a224d4a, 0xee1a23de, 0xf673c918, 0x9ca80f12, 0x57cfbf86, 0xba96a2aa
]

private def tau32Coords : Array ℕ := #[
  0x37669e63, 0xc86cd96d, 0xb7e9faea, 0x6c926316, 0x12fafe8, 0x37f14997, 0xc8273297, 0x80aa9174,
  0x405548ba, 0x202aa45d, 0xf4ac5a11, 0x9eef2537, 0x9ca804c7, 0xaaed0a5c, 0x5576852e, 0x2abb4297,
  0xf1e4a974, 0x4f94cad9, 0xc3736d53, 0x8500be96, 0x75e6c128, 0xd95fef7, 0xd5156927, 0x8e33bcac,
  0x707f4035, 0xdc86a825, 0x8afa5c2d, 0x96a2b84a, 0x4b515c25, 0xc111a62d, 0xb357454a, 0x6ecd3cc6
]

private def lin32FK (c : ℕ) : FK :=
  (List.range 32).foldl (fun acc m ↦ if c.testBit m then acc + uPows32FK.getD m 0 else acc) 0

private def parity32Mask (a b : ℕ) : Bool :=
  (List.range 32).foldl (fun acc m ↦ if a.testBit m && b.testBit m then !acc else acc) false

private theorem tr32Pair_u32_ok : tr32Pair u32FK = (1, u32FK) := by decide +kernel

private def w32Check : Bool :=
  (List.range 32).all fun m ↦
    let w := lin32FK (w32Coords.getD m 0)
    FK.sq w + w == uPows32FK.getD m 0 + (if tr63Mask.testBit m then u32FK else 0)

private theorem w32Check_ok : w32Check = true := by decide +kernel

private theorem u32Pow32_ok : uPows32FK.getD 31 0 * u32FK = lin32FK p32LoMask := by decide +kernel

private def tr63RecCheck : Bool :=
  (List.range 31).all fun k ↦
    parity32Mask p32LoMask (tr63Mask >>> k) == tr63Mask.testBit (32 + k)

private theorem tr63RecCheck_ok : tr63RecCheck = true := by decide +kernel

private def tau32CoordsCheck : Bool :=
  (List.range 32).all fun b ↦ tau32FK.getD b 0 == lin32FK (tau32Coords.getD b 0)

private theorem tau32CoordsCheck_ok : tau32CoordsCheck = true := by decide +kernel

private def tau32BitDualCheck : Bool :=
  (List.range 32).all fun b ↦
    (List.range 32).all fun j ↦
      parity32Mask (tau32Coords.getD b 0) (tr63Mask >>> j) == (b == j)

private theorem tau32BitDualCheck_ok : tau32BitDualCheck = true := by decide +kernel

private theorem tr32Pair_toBF64 (x : FK) :
    (tr32Pair x).1.toBF64 = ∑ k : Fin 32, x.toBF64 ^ 2 ^ k.1 ∧
    (tr32Pair x).2.toBF64 = x.toBF64 ^ 2 ^ 32 := by
  have hgo : ∀ (n : ℕ) (a w : FK),
      let r := (List.range n).foldl (fun (acc : FK × FK) _ ↦ (acc.1 + acc.2, FK.sq acc.2)) (a, w)
      r.1.toBF64 = a.toBF64 + ∑ k ∈ range n, w.toBF64 ^ 2 ^ k ∧
      r.2.toBF64 = w.toBF64 ^ 2 ^ n := by
    intro n
    induction n with
    | zero => intro a w; simp
    | succ n ih =>
      intro a w
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      obtain ⟨h1, h2⟩ := ih (a + w) (FK.sq w)
      refine ⟨?_, ?_⟩
      · rw [h1, FK.toBF64_add, FK.toBF64_sq, Finset.sum_range_succ']
        simp only [pow_zero, pow_one, ← sq, ← pow_mul, mul_comm 2, ← pow_succ]
        ring
      · rw [h2, FK.toBF64_sq, ← sq, ← pow_mul, mul_comm 2, ← pow_succ]
  obtain ⟨h1, h2⟩ := hgo 32 0 x
  rw [FK.toBF64_zero, zero_add, ← Fin.sum_univ_eq_sum_range] at h1
  exact ⟨h1, h2⟩

private theorem lin32FK_toE2 (c : ℕ) :
    ofK2 (lin32FK c).toBF64 = ∑ m ∈ range 32, if c.testBit m then ofK2 (u32K ^ m) else 0 := by
  have hgo : ∀ (n : ℕ) (hn : n ≤ 32) (a : FK),
      ofK2 ((List.range n).foldl (fun acc m ↦ if c.testBit m then acc + uPows32FK.getD m 0 else acc) a).toBF64 =
        ofK2 a.toBF64 + ∑ m ∈ range n, if c.testBit m then ofK2 (u32K ^ m) else 0 := by
    intro n
    induction n with
    | zero => intro _ a; simp
    | succ n ih =>
      intro hn a
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      split_ifs with hbit
      · rw [FK.toBF64_add, ofK2, map_add, ← ofK2, ← ofK2, ih (by omega) a, uPows32FK_toBF64 n (by omega), add_assoc]
      · rw [ih (by omega) a, add_zero]
  have h := hgo 32 (le_refl 32) 0
  simpa only [lin32FK, FK.toBF64_zero, ofK2, map_zero, zero_add] using h

private theorem parity32Mask_toE2 (a b : ℕ) :
    (if parity32Mask a b then (1 : E2) else 0) =
      ∑ m ∈ range 32, if a.testBit m then (if b.testBit m then (1 : E2) else 0) else 0 := by
  have hgo : ∀ (n : ℕ) (acc : Bool),
      (if (List.range n).foldl (fun s m ↦ if a.testBit m && b.testBit m then !s else s) acc then (1 : E2) else 0) =
        (if acc then (1 : E2) else 0) +
          ∑ m ∈ range n, if a.testBit m then (if b.testBit m then (1 : E2) else 0) else 0 := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
        ← add_assoc, ← ih acc]
      cases (List.range n).foldl (fun s m ↦ if a.testBit m && b.testBit m then !s else s) acc <;>
        cases a.testBit n <;> cases b.testBit n <;>
        simp [CharTwo.add_self_eq_zero]
  have h := hgo 32 false
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
  exact h

private theorem tr32_u32_eq_one : ∑ k : Fin 32, frobE2 k.1 (ofK2 u32K) = 1 := by
  have h1 := congrArg (fun p : FK × FK ↦ ofK2 p.1.toBF64) tr32Pair_u32_ok
  dsimp only at h1
  rw [(tr32Pair_toBF64 u32FK).1, FK.toBF64_one] at h1
  simp only [ofK2, map_one, map_sum, map_pow] at h1
  simpa only [frobE2, u32K, ofK2] using h1

private theorem frobE2_32_u32 : frobE2 32 (ofK2 u32K) = ofK2 u32K := by
  have h2 := congrArg (fun p : FK × FK ↦ ofK2 p.2.toBF64) tr32Pair_u32_ok
  dsimp only at h2
  rw [(tr32Pair_toBF64 u32FK).2, ofK2, map_pow] at h2
  exact h2

private theorem frobE2_32_u32_pow (m : ℕ) : frobE2 32 (ofK2 (u32K ^ m)) = ofK2 (u32K ^ m) := by
  induction m with
  | zero => simp [ofK2, frobE2_one]
  | succ m ih => rw [pow_succ, ofK2, map_mul, frobE2_mul, ← ofK2, ← ofK2, ih, frobE2_32_u32]

private theorem frobE2_32_lin32 (c : ℕ) :
    frobE2 32 (ofK2 (lin32FK c).toBF64) = ofK2 (lin32FK c).toBF64 := by
  rw [lin32FK_toE2, frobE2_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · exact frobE2_32_u32_pow m
  · exact frobE2_zero 32

private theorem tr32_sq_add_self {w : E2} (hw : frobE2 32 w = w) :
    ∑ k : Fin 32, frobE2 k.1 (w ^ 2 + w) = 0 := by
  have hterm : ∀ k : ℕ, frobE2 k (w ^ 2 + w) = frobE2 (k + 1) w + frobE2 k w := by
    intro k
    rw [frobE2_add]
    congr 1
    unfold frobE2
    rw [← pow_mul, mul_comm 2, ← pow_succ]
  have hsum : ∀ n : ℕ, ∑ k ∈ range n, frobE2 k (w ^ 2 + w) = frobE2 n w + w := by
    intro n
    induction n with
    | zero => simp [frobE2, CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hterm n]
      have h2 : frobE2 n w + frobE2 n w = 0 := CharTwo.add_self_eq_zero _
      linear_combination h2
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ frobE2 k (w ^ 2 + w)), hsum 32, hw, CharTwo.add_self_eq_zero]

private theorem tr32_u32_pow_lt32 {m : ℕ} (hm : m < 32) :
    ∑ k : Fin 32, frobE2 k.1 (ofK2 (u32K ^ m)) = if tr63Mask.testBit m then 1 else 0 := by
  have hck := beq_iff_eq.mp (List.all_eq_true.mp w32Check_ok m (List.mem_range.mpr hm))
  set wFK := lin32FK (w32Coords.getD m 0)
  have hE := congrArg (fun a : FK ↦ ofK2 a.toBF64) hck
  rw [FK.toBF64_add, FK.toBF64_sq, ← sq, FK.toBF64_add, uPows32FK_toBF64 m hm] at hE
  simp only [ofK2, map_add] at hE
  rw [map_pow (algebraMap K E2) wFK.toBF64 2] at hE
  have hbit : (algebraMap K E2) (if tr63Mask.testBit m then u32FK else 0).toBF64 =
      if tr63Mask.testBit m then ofK2 u32K else 0 := by
    split_ifs <;> simp [u32K, FK.toBF64_zero, ofK2]
  rw [hbit] at hE
  change ofK2 wFK.toBF64 ^ 2 + ofK2 wFK.toBF64 =
      ofK2 (u32K ^ m) + (if tr63Mask.testBit m then ofK2 u32K else 0) at hE
  have hzero : ∑ k : Fin 32, frobE2 k.1 (ofK2 wFK.toBF64 ^ 2 + ofK2 wFK.toBF64) = 0 :=
    tr32_sq_add_self (frobE2_32_lin32 _)
  rw [hE] at hzero
  simp only [frobE2_add, Finset.sum_add_distrib] at hzero
  have hrhs : ∑ k : Fin 32, frobE2 k.1 (if tr63Mask.testBit m then ofK2 u32K else 0) =
      if tr63Mask.testBit m then 1 else 0 := by
    split_ifs
    · exact tr32_u32_eq_one
    · simp [frobE2_zero]
  rw [hrhs] at hzero
  have h2 : (if tr63Mask.testBit m then (1 : E2) else 0) + (if tr63Mask.testBit m then (1 : E2) else 0) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination hzero - h2

private theorem u32_pow32_eq :
    ofK2 (u32K ^ 32) = ∑ r ∈ range 32, if p32LoMask.testBit r then ofK2 (u32K ^ r) else 0 := by
  have h := congrArg (fun a : FK ↦ ofK2 a.toBF64) u32Pow32_ok
  rw [FK.toBF64_mul, uPows32FK_toBF64 31 (by omega), lin32FK_toE2] at h
  simpa only [u32K, ← pow_succ] using h

private theorem tr32_u32_pow : ∀ n < 63,
    ∑ k : Fin 32, frobE2 k.1 (ofK2 (u32K ^ n)) = if tr63Mask.testBit n then 1 else 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h32 : n < 32
    · exact tr32_u32_pow_lt32 h32
    · set t := n - 32
      have ht : t < 31 := by omega
      have hn_eq : n = 32 + t := by omega
      have hpow : ofK2 (u32K ^ n) =
          ∑ r ∈ range 32, if p32LoMask.testBit r then ofK2 (u32K ^ (r + t)) else 0 := by
        rw [hn_eq, pow_add, ofK2, map_mul, ← ofK2, ← ofK2, u32_pow32_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs
        · rw [ofK2, ← map_mul, ← pow_add]
        · rw [zero_mul]
      rw [hpow]
      simp only [frobE2_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ r ∈ range 32,
          ∑ k : Fin 32, frobE2 k.1 (if p32LoMask.testBit r then ofK2 (u32K ^ (r + t)) else 0) =
            if p32LoMask.testBit r then (if (tr63Mask >>> t).testBit r then (1 : E2) else 0) else 0 := by
        intro r hr
        have hr32 : r < 32 := Finset.mem_range.mp hr
        by_cases hp : p32LoMask.testBit r
        · rw [ite_eq_left hp, ite_eq_left hp, ih (r + t) (by omega) (by omega),
            Nat.testBit_shiftRight, Nat.add_comm t r]
        · rw [ite_eq_right hp, ite_eq_right hp]; simp [frobE2_zero]
      rw [Finset.sum_congr rfl hterm, ← parity32Mask_toE2]
      have hrec := beq_iff_eq.mp (List.all_eq_true.mp tr63RecCheck_ok t (List.mem_range.mpr ht))
      rw [hrec, ← hn_eq]

theorem tr32_tau32_ringW32 (b j : Fin 32) :
    ∑ k : Fin 32, frobE2 k.1 (tau32E2 b * ringW32 j) = if b = j then 1 else 0 := by
  have htc := beq_iff_eq.mp (List.all_eq_true.mp tau32CoordsCheck_ok b.1 (List.mem_range.mpr b.2))
  have htau : tau32E2 b = ∑ m ∈ range 32, if (tau32Coords.getD b.1 0).testBit m then ofK2 (u32K ^ m) else 0 := by
    have hE := congrArg (fun a : FK ↦ ofK2 a.toBF64) htc
    rw [lin32FK_toE2] at hE
    change ofK2 (tau32FK.getD b.1 0).toBF64 = _
    exact hE
  have hmul : tau32E2 b * ringW32 j =
      ∑ m ∈ range 32, if (tau32Coords.getD b.1 0).testBit m then ofK2 (u32K ^ (m + j.1)) else 0 := by
    rw [htau, ringW32, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · rw [← map_mul, ← pow_add]
    · rw [zero_mul]
  rw [hmul]
  simp only [frobE2_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ range 32,
      ∑ k : Fin 32, frobE2 k.1 (if (tau32Coords.getD b.1 0).testBit m then ofK2 (u32K ^ (m + j.1)) else 0) =
        if (tau32Coords.getD b.1 0).testBit m then (if (tr63Mask >>> j.1).testBit m then (1 : E2) else 0) else 0 := by
    intro m hm
    have hm32 : m < 32 := Finset.mem_range.mp hm
    by_cases hbit : (tau32Coords.getD b.1 0).testBit m
    · rw [ite_eq_left hbit, ite_eq_left hbit, tr32_u32_pow (m + j.1) (by omega),
        Nat.testBit_shiftRight, Nat.add_comm j.1 m]
    · rw [ite_eq_right hbit, ite_eq_right hbit]; simp [frobE2_zero]
  rw [Finset.sum_congr rfl hterm, ← parity32Mask_toE2]
  have hck := List.all_eq_true.mp tau32BitDualCheck_ok b.1 (List.mem_range.mpr b.2)
  have hck' := beq_iff_eq.mp (List.all_eq_true.mp hck j.1 (List.mem_range.mpr j.2))
  rw [hck']
  by_cases hbj : b = j
  · subst hbj; simp
  · have hne : b.1 ≠ j.1 := fun h ↦ hbj (Fin.ext h)
    simp [hbj, hne]

/-- **Exact dual-trace bit extraction** on `Subfield32.low`: `bitOf32 a b = Tr_32(tau32E2 b · a)`. -/
theorem bitOf32_eq_tr32 {a : K} (ha : a ∈ low) (b : Fin 32) :
    bitOf32 a b = ∑ k : Fin 32, frobE2 k.1 (tau32E2 b * ofK2 a) := by
  rw [ofK2_eq_sum_bitOf32 ha]
  simp only [Finset.mul_sum, frobE2_sum, frobE2_mul, frobE2_bitOf32]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b]
  · simp_rw [← mul_assoc, ← frobE2_mul]
    rw [← Finset.sum_mul, tr32_tau32_ringW32 b b, ite_eq_left rfl, one_mul]
  · intro j _ hj
    simp_rw [← mul_assoc, ← frobE2_mul]
    rw [← Finset.sum_mul, tr32_tau32_ringW32 b j, ite_eq_right hj.symm, zero_mul]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- **Master Direct-Frobenius identity**: any linear bit-slice functional over a `Subfield32.low`-valued
stack equals `Σ_{k < 32} (⟨C_k, q32⟩)^{2^k}` with `C_k(x) = Σ_b tau32E2 b · invFrobE2 k (W b x)`. -/
theorem sum_bitOf32_eq_frob32 (M : ℕ) (q32 : Stack) (hlow : ∀ x : Fin (2 ^ M), q32 x ∈ low)
    (W : Fin 32 → ℕ → E2) :
    ∑ x : Fin (2 ^ M), ∑ b : Fin 32, W b x.1 * bitOf32 (q32 x.1) b =
      ∑ k : Fin 32, frobE2 k.1
        (∑ x : Fin (2 ^ M), (∑ b : Fin 32, tau32E2 b * invFrobE2 k.1 (W b x.1)) * ofK2 (q32 x.1)) := by
  simp only [frobE2_sum, frobE2_mul, Finset.sum_mul, frobE2_invFrobE2]
  rw [Finset.sum_comm (s := (univ : Finset (Fin 32))) (t := (univ : Finset (Fin (2 ^ M))))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm (s := (univ : Finset (Fin 32))) (t := (univ : Finset (Fin 32)))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitOf32_eq_tr32 (hlow x) b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frobE2_mul]
  ring

private def sigmaCheck : Bool :=
  (List.range 64).all fun z ↦
    let s0 := (List.range 32).foldl (fun acc b ↦
      if (Subfield32.coordinates.getD b 0).testBit z then acc + tau32FK.getD b 0 else acc) (0 : FK)
    let s1 := (List.range 32).foldl (fun acc b ↦
      if (Subfield32.coordinates.getD (32 + b) 0).testBit z then acc + tau32FK.getD b 0 else acc) (0 : FK)
    sigma32FK0.getD z 0 == s0 && sigma32FK1.getD z 0 == s1

private theorem sigmaCheck_ok : sigmaCheck = true := by decide +kernel

private theorem foldl_range_addFK (f : ℕ → FK) : ∀ n (a : FK),
    (List.range n).foldl (fun acc b ↦ acc + f b) a = a + ∑ b ∈ range n, f b
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_range_addFK f n a,
      Finset.sum_range_succ, add_assoc]

private theorem foldl_ite_addFK (p : ℕ → Bool) (g : ℕ → FK) : ∀ (xs : List ℕ) (a : FK),
    xs.foldl (fun acc b ↦ if p b then acc + g b else acc) a =
      xs.foldl (fun acc b ↦ acc + if p b then g b else 0) a
  | [], _ => rfl
  | x :: xs, a => by
    simp only [List.foldl_cons]
    split_ifs <;> simp [foldl_ite_addFK]

/-- Exact `encodeTW` dual-trace collapse: `Σ_b tau32 b · encodeTW W c b = Σ_{z < 64} sigma32 c z · W z`. -/
theorem sum_tau32_encodeTW_FE2 (W : ℕ → FE2) (c : ℕ) (hc : c < 2) :
    ∑ b : Fin 32, tau32FE2 b * encodeTW W c b.1 =
      ∑ z ∈ range 64, FE2.mulK (W z) (sigma32FK c z) := by
  have hsig : ∀ z < 64, FE2.ofK (sigma32FK c z) =
      ∑ b : Fin 32, if (Subfield32.coordinates.getD (32 * c + b.1) 0).testBit z then tau32FE2 b else 0 := by
    intro z hz
    have hck := List.all_eq_true.mp sigmaCheck_ok z (List.mem_range.mpr hz)
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    have hfk : sigma32FK c z = ∑ b ∈ range 32,
        if (Subfield32.coordinates.getD (32 * c + b) 0).testBit z then tau32FK.getD b 0 else 0 := by
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · simp only [sigma32FK, ↓reduceIte, hck.1, Nat.mul_zero, Nat.zero_add]
        rw [foldl_ite_addFK (fun b ↦ (Subfield32.coordinates.getD b 0).testBit z), foldl_range_addFK, zero_add]
      · simp only [sigma32FK, one_ne_zero, ↓reduceIte, hck.2, Nat.mul_one]
        rw [foldl_ite_addFK (fun b ↦ (Subfield32.coordinates.getD (32 + b) 0).testBit z), foldl_range_addFK, zero_add]
    rw [hfk]
    apply FE2.toE2_injective
    rw [← coe_tE, map_sum, coe_tE, FE2.toE2_ofK]
    have hKsum : (∑ b ∈ range 32, if (Subfield32.coordinates.getD (32 * c + b) 0).testBit z
        then tau32FK.getD b 0 else 0).toBF64 =
        ∑ b ∈ range 32, (if (Subfield32.coordinates.getD (32 * c + b) 0).testBit z
          then tau32FK.getD b 0 else 0).toBF64 := by
      induction (range 32) using Finset.induction_on with
      | empty => simp [FK.toBF64_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, FK.toBF64_add, ih, Finset.sum_insert ha]
    change (algebraMap K E2) (∑ b ∈ range 32,
        if (Subfield32.coordinates.getD (32 * c + b) 0).testBit z then tau32FK.getD b 0 else 0).toBF64 = _
    rw [hKsum, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp [tau32FE2, FK.toBF64_zero, FE2.toE2_ofK]
    rfl
  unfold encodeTW
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.mp hz
  have hmk : FE2.mulK (W z) (sigma32FK c z) = FE2.ofK (sigma32FK c z) * W z := by
    apply FE2.toE2_injective
    rw [FE2.toE2_mulK, toE2_mul', FE2.toE2_ofK, mul_comm]
  rw [hmk, hsig z hz', Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

/-! ## `FrobBundle32` (32 conjugate stack claims) and 4x8 linear combination `frobCombine` -/

/-- A 32-element bundle of conjugate stack claims (for Direct-Frobenius opening). -/
structure FrobBundle32 where
  claims : Fin 32 → StackClaim6

/-- Every conjugate claim in `fb` holds on `q` (`M` vars). -/
def FrobBundle32.Holds (M : ℕ) (fb : FrobBundle32) (q : Stack) : Prop :=
  ∀ k : Fin 32, (fb.claims k).Holds M q

/-- Every conjugate claim in `fb` is multiaffine on `M` vars. -/
def FrobBundle32.Multiaffine (M : ℕ) (fb : FrobBundle32) : Prop :=
  ∀ k : Fin 32, Claim.Mle M (fb.claims k)

/-- Combine a `FrobBundle32` using `(f[4], g[8])` via `c_{8p+q} = f_p · g_q`. -/
def frobCombine (fb : FrobBundle32) (f g : List E2) : StackClaim6 :=
  (fun x ↦ ∑ p : Fin 4, ∑ q : Fin 8, f.getD p.1 0 * g.getD q.1 0 * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).1 x,
   ∑ p : Fin 4, ∑ q : Fin 8, f.getD p.1 0 * g.getD q.1 0 * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).2)

theorem frobCombine_mle (M : ℕ) (fb : FrobBundle32) (hfb : fb.Multiaffine M) (f g : List E2) :
    Claim.Mle M (frobCombine fb f g) := by
  intro x
  show ∑ p : Fin 4, ∑ q : Fin 8, f.getD p.1 0 * g.getD q.1 0 * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).1 (List.ofFn x) =
    ∑ u : Fin M → Bool,
      (∑ p : Fin 4, ∑ q : Fin 8, f.getD p.1 0 * g.getD q.1 0 *
        (fb.claims ⟨8 * p.1 + q.1, by omega⟩).1 (List.ofFn (bitV u))) * eqP (bitV u) x
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Fin M → Bool))) (t := (univ : Finset (Fin 4)))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm (s := (univ : Finset (Fin M → Bool))) (t := (univ : Finset (Fin 8)))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hfb ⟨8 * p.1 + q.1, by omega⟩ x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ by ring

theorem sdef_frobCombine (M : ℕ) (fb : FrobBundle32) (f : Fin 4 → E2) (g : Fin 8 → E2) (stk : Stack) :
    sdef M (frobCombine fb (List.ofFn f) (List.ofFn g)) stk =
      ∑ p : Fin 4, f p * ∑ q : Fin 8, g q * sdef M (fb.claims ⟨8 * p.1 + q.1, by omega⟩) stk := by
  have hf : ∀ p : Fin 4, (List.ofFn f).getD p.1 0 = f p := fun p ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact p.2), List.getElem_ofFn]
  have hg : ∀ q : Fin 8, (List.ofFn g).getD q.1 0 = g q := fun q ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact q.2), List.getElem_ofFn]
  unfold sdef frobCombine
  dsimp only
  simp_rw [hf, hg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ p : Fin 4, ∑ x : Fin (2 ^ M), ∑ q : Fin 8,
        f p * g q * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).1 (boolPt M x) * algebraMap K E2 (stk x)) -
      ∑ p : Fin 4, ∑ q : Fin 8, f p * g q * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).2 =
      ∑ p : Fin 4, ((∑ q : Fin 8, ∑ x : Fin (2 ^ M),
        f p * g q * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).1 (boolPt M x) * algebraMap K E2 (stk x)) -
        ∑ q : Fin 8, f p * g q * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    exact Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun x _ ↦ by ring) (by ring)

private theorem card_linForm_zero_le {n : ℕ} (v : Fin n → E2) {i₀ : Fin n} (hi₀ : v i₀ ≠ 0) :
    (univ.filter fun u : Fin n → E2 ↦ ∑ i : Fin n, u i * v i = 0).card ≤ (2 ^ 128) ^ (n - 1) := by
  classical
  let proj : (Fin n → E2) → ({i : Fin n // i ≠ i₀} → E2) := fun u j ↦ u j.1
  have hinj : Set.InjOn proj (univ.filter fun u : Fin n → E2 ↦ ∑ i : Fin n, u i * v i = 0) := by
    intro u hu u' hu' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
    funext i
    by_cases hi : i = i₀
    · rw [hi]
      have hsum : ∀ w : Fin n → E2, ∑ j : Fin n, w j * v j =
          w i₀ * v i₀ + ∑ j ∈ univ.erase i₀, w j * v j := fun w ↦
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      rw [hsum] at hu hu'
      have her : ∑ j ∈ univ.erase i₀, u j * v j = ∑ j ∈ univ.erase i₀, u' j * v j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have huj : u j = u' j := congrFun heq ⟨j, hne⟩
          rw [huj]
      have hmul : u i₀ * v i₀ = u' i₀ * v i₀ := by
        have := hu.trans hu'.symm
        rw [her] at this
        exact add_right_cancel this
      exact mul_right_cancel₀ hi₀ hmul
    · exact congrFun heq ⟨i, hi⟩
  have hcard := Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [Finset.card_univ, Fintype.card_fun, card_E2, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique] at hcard
  exact hcard

/-- **Soundness count for `frobCombine`**: if any conjugate claim fails on `stk`, at most
`2 * |E2|^11` pairs `(f, g) ∈ E2^4 × E2^8` make `frobCombine fb f g` hold. -/
theorem card_frobCombineBad_le (M : ℕ) (fb : FrobBundle32) (stk : Stack) (hbad : ¬ fb.Holds M stk) :
    (univ.filter fun x : (Fin 4 → E2) × (Fin 8 → E2) ↦
        sdef M (frobCombine fb (List.ofFn x.1) (List.ofFn x.2)) stk = 0).card ≤
      2 * (2 ^ 128) ^ 11 := by
  classical
  have hex : ∃ k : Fin 32, sdef M (fb.claims k) stk ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hbad fun k ↦ (holds_iff_sdef M (fb.claims k) stk).mpr (hall k)
  obtain ⟨k₀, hk₀⟩ := hex
  let p₀ : Fin 4 := ⟨k₀.1 / 8, by omega⟩
  let q₀ : Fin 8 := ⟨k₀.1 % 8, by omega⟩
  have hk₀_eq : (⟨8 * p₀.1 + q₀.1, by omega⟩ : Fin 32) = k₀ := Fin.ext (by simp [p₀, q₀]; omega)
  let B : (Fin 8 → E2) → Fin 4 → E2 := fun g p ↦
    ∑ q : Fin 8, g q * sdef M (fb.claims ⟨8 * p.1 + q.1, by omega⟩) stk
  have hcard : (univ.filter fun x : (Fin 4 → E2) × (Fin 8 → E2) ↦
        sdef M (frobCombine fb (List.ofFn x.1) (List.ofFn x.2)) stk = 0).card =
      ∑ g : Fin 8 → E2, (univ.filter fun f : Fin 4 → E2 ↦ ∑ p : Fin 4, f p * B g p = 0).card := by
    have h1 : (univ.filter fun x : (Fin 4 → E2) × (Fin 8 → E2) ↦
          sdef M (frobCombine fb (List.ofFn x.1) (List.ofFn x.2)) stk = 0) =
        univ.filter fun x : (Fin 4 → E2) × (Fin 8 → E2) ↦ ∑ p : Fin 4, x.1 p * B x.2 p = 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdef_frobCombine, B]
    rw [h1]
    have hsw := Finset.card_filter (p := fun x : (Fin 4 → E2) × (Fin 8 → E2) ↦ ∑ p : Fin 4, x.1 p * B x.2 p = 0)
      (s := univ)
    rw [hsw, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.card_filter]
  rw [hcard]
  have hG : (univ.filter fun g : Fin 8 → E2 ↦ B g p₀ = 0).card ≤ (2 ^ 128) ^ 7 := by
    have hne : sdef M (fb.claims ⟨8 * p₀.1 + q₀.1, by omega⟩) stk ≠ 0 := by rwa [hk₀_eq]
    exact card_linForm_zero_le (fun q : Fin 8 ↦ sdef M (fb.claims ⟨8 * p₀.1 + q.1, by omega⟩) stk) hne
  have hg_le : ∀ g : Fin 8 → E2,
      (univ.filter fun f : Fin 4 → E2 ↦ ∑ p : Fin 4, f p * B g p = 0).card ≤
        (2 ^ 128) ^ 3 + if B g p₀ = 0 then (2 ^ 128) ^ 4 else 0 := by
    intro g
    split_ifs with h0
    · have hu := Finset.card_le_univ (univ.filter fun f : Fin 4 → E2 ↦ ∑ p : Fin 4, f p * B g p = 0)
      rw [Fintype.card_fun, Fintype.card_fin, card_E2] at hu
      omega
    · have hle := card_linForm_zero_le (B g) h0
      simpa using hle
  have huniv8 : Fintype.card (Fin 8 → E2) = (2 ^ 128) ^ 8 := by
    rw [Fintype.card_fun, Fintype.card_fin, card_E2]
  calc ∑ g : Fin 8 → E2, (univ.filter fun f : Fin 4 → E2 ↦ ∑ p : Fin 4, f p * B g p = 0).card
      ≤ ∑ g : Fin 8 → E2, ((2 ^ 128) ^ 3 + if B g p₀ = 0 then (2 ^ 128) ^ 4 else 0) :=
        Finset.sum_le_sum fun g _ ↦ hg_le g
    _ = (2 ^ 128) ^ 8 * (2 ^ 128) ^ 3 + (univ.filter fun g : Fin 8 → E2 ↦ B g p₀ = 0).card * (2 ^ 128) ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv8, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 8 * (2 ^ 128) ^ 3 + (2 ^ 128) ^ 7 * (2 ^ 128) ^ 4 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hG) _
    _ = 2 * (2 ^ 128) ^ 11 := by ring

/-- Computable 32-conjugate bundle in `FE2`. -/
structure FrobBundleF32 where
  claims : Fin 32 → FClaim

def FrobBundleF32.dec (fb : FrobBundleF32) : FrobBundle32 :=
  ⟨fun k ↦ (fb.claims k).dec⟩

/-- Computable `frobCombine` in `FE2`. -/
def frobCombineF (fb : FrobBundleF32) (f g : List FE2) : FClaim :=
  ⟨fun x ↦ ∑ p : Fin 4, ∑ q : Fin 8, f.getD p.1 0 * g.getD q.1 0 * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).f x,
   ∑ p : Fin 4, ∑ q : Fin 8, f.getD p.1 0 * g.getD q.1 0 * (fb.claims ⟨8 * p.1 + q.1, by omega⟩).v⟩

theorem frobCombineF_dec (fb : FrobBundleF32) (f g : List FE2) :
    (frobCombineF fb f g).dec = frobCombine fb.dec (f.map FE2.toE2) (g.map FE2.toE2) := by
  simp only [FClaim.dec, frobCombineF, frobCombine, FrobBundleF32.dec]
  refine Prod.ext (funext fun x ↦ ?_) ?_
  · dsimp only
    rw [← coe_tE, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, map_mul, coe_tE, toE2_getD, toE2_getD]
  · dsimp only
    rw [← coe_tE, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, map_mul, coe_tE, toE2_getD, toE2_getD]

end Lvm6.Tower32
