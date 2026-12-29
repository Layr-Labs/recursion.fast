import Lvm6VMulB
import LvmBits
import Mathlib.Algebra.Ring.MinimalAxioms
import LvmWiringKC
import PackedBundle0136Part1

section BroadLvmE2VRingA
-- New for lvm2 S2GT (GT-W, STMT 6 `PhiQGC_eq`): `E3 ⊗_K E2` as a value ring of the compiled evaluator
-- (`K.KRing`), `E2` inside it, and the leaf map back to `E2`.

/-!
# `E3 ⊗ E2` and the leaf map

`FEA = E3[X]/(X² + xX + 1)`, written `u + v·X` with `u, v ∈ E3 = FE` (`x ∈ K`). It is a commutative ring of
characteristic two (`CommRing.ofMinimalAxioms`), `E3` maps in by `ofE w = w` (`K.KRing`), and `E2 = K[X]/(X² + xX + 1)`
maps in by `emb (a₀ + a₁X) = a₀ + a₁X` (`emb`, a ring map).

**The leaf map** `lam L : FEA → FE2` (for `L = (ρ₁, ρ₂)`): `lam (u + vX) = λ(u) + X·λ(v)` with
`λ(c₀ + c₁y + c₂y²) = c₀ + c₁ρ₁ + c₂ρ₂`. It is additive and `E2`-linear: `lam (emb a * z) = a * lam z`
(`lam_emb_mul`). It is not multiplicative; the fast evaluator multiplies under it only when one factor is in `E2`
(`linOk`).
-/

set_option autoImplicit false

namespace Lvm.Typed.KT

open Lvm Lvm.Typed.K

namespace FEA

end FEA

/-! ## `E2` inside `FEA` -/

instance kt_charP_FE2 : CharP FE2 2 := charP_of_injective_algebraMap (algebraMap FK FE2).injective 2

/-! ## `E2`'s word product (`m2`) is `FE2`'s -/

section M2

open Polynomial BinaryField

/-- Words' classes are additive. -/
theorem kt_Q_xor (x y : UInt64) : FK.Q (x ^^^ y) = FK.Q x + FK.Q y := by
  simp only [FK.Q, FK.P_xor, map_add]

/-- Two `K` elements are equal when their classes are. -/
theorem kt_FK_eq {a b : FK} (h : FK.Q a.val = FK.Q b.val) : a = b := by
  apply FK.toBF64_injective
  apply BF64.toQuot_injective
  rwa [FK.toQuot_toBF64, FK.toQuot_toBF64]

/-- A word's top bit as a word. -/
theorem kt_shr63 (v : UInt64) : v >>> 63 = 0 ∨ v >>> 63 = 1 := by
  have h : (v >>> 63).toNat < 2 := by
    rw [UInt64.toNat_shiftRight]
    have := v.toNat_lt
    norm_num [Nat.shiftRight_eq_div_pow]
    omega
  have h' : (v >>> 63).toNat = 0 ∨ (v >>> 63).toNat = 1 := by omega
  rcases h' with h' | h'
  · exact Or.inl (UInt64.toNat_inj.1 (by simpa using h'))
  · exact Or.inr (UInt64.toNat_inj.1 (by simpa using h'))

/-- The high word of a carry-less product has its top bit clear (the product has degree `≤ 126`). -/
theorem kt_clmul_hi (a b : UInt64) : (FK.clmul64 a b).hi >>> 63 = 0 := by
  have h := FK.P_clmul64 a b
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 127) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', FK.P, toPoly_coeff] at hc
  have hab : (toPoly a.toBitVec * toPoly b.toBitVec).coeff 127 = 0 := by
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    simp only [toPoly_coeff]
    split_ifs <;> first | (exfalso; omega) | simp
  rw [hab] at hc
  simp only [show ¬ (127 < 64) by norm_num, dite_false, zero_add, show 64 ≤ 127 by norm_num, ite_true,
    show 127 - 64 = 63 by norm_num, show (63 < 64) by norm_num, dite_true] at hc
  have hbit : (FK.clmul64 a b).hi.toBitVec.getLsbD 63 = false := by
    by_contra hb
    simp only [Bool.not_eq_false] at hb
    simp [BitVec.getLsb_eq_getElem, ← BitVec.getLsbD_eq_getElem, hb] at hc
  rcases kt_shr63 (FK.clmul64 a b).hi with h | h
  · exact h
  · exfalso
    have h2 := congrArg (fun x : UInt64 ↦ x.toBitVec.getLsbD 0) h
    simp only [UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight] at h2
    simp_all

/-- `x·(lo + x^64 hi)` as the shifted pair, when `hi`'s top bit is clear. -/
theorem kt_or_xor (lo hi : UInt64) : (hi <<< 1) ||| (lo >>> 63) = (hi <<< 1) ^^^ (lo >>> 63) := by
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_xor, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have : ¬ (63 + i < 64) := by omega
    simp_all

/-- `x·(lo + x^64 hi)` as the shifted pair, when `hi`'s top bit is clear. -/
theorem kt_shift128 (lo hi : UInt64) (h : hi >>> 63 = 0) :
    FK.P (lo <<< 1) + X ^ 64 * FK.P ((hi <<< 1) ||| (lo >>> 63)) = X * (FK.P lo + X ^ 64 * FK.P hi) := by
  have e1 := FK.P_shiftLeft lo 1 (by norm_num) (s := 1) (r := 63) (by simp) (by simp)
  have e2 := FK.P_shiftLeft hi 1 (by norm_num) (s := 1) (r := 63) (by simp) (by simp)
  have hP0 : FK.P 0 = 0 := toPoly_zero_eq_zero
  rw [kt_or_xor, FK.P_xor, e1, e2, h, hP0]
  ring

/-- `x`'s word is the polynomial `X`. -/
theorem kt_P_x : FK.P FK.x.val = X := by
  have h : FK.x.val.toBitVec = (((1 <<< 1 : ℕ)) : BitVec 64) := by decide
  rw [FK.P, h, toPoly_one_shiftLeft (w := 64) 1 (by norm_num), pow_one]

/-- The word of `x^4 + x^3 + x + 1` (`0x1B`). -/
theorem kt_P_1B : FK.P 0x1B = X ^ 4 + X ^ 3 + X + 1 := by
  have h : (0x1B : UInt64).toBitVec = (((1 <<< 4 : ℕ)) : BitVec 64) ^^^ (((1 <<< 3 : ℕ)) : BitVec 64) ^^^
      (((1 <<< 1 : ℕ)) : BitVec 64) ^^^ (((1 <<< 0 : ℕ)) : BitVec 64) := by
    decide
  rw [FK.P, h, toPoly_xor, toPoly_xor, toPoly_xor, toPoly_one_shiftLeft (w := 64) 4 (by norm_num),
    toPoly_one_shiftLeft (w := 64) 3 (by norm_num), toPoly_one_shiftLeft (w := 64) 1 (by norm_num),
    toPoly_one_shiftLeft (w := 64) 0 (by norm_num), pow_one, pow_zero]

/-- **`mulXw` is `x·`** in `K`. -/
theorem mulXw_eq (v : UInt64) : FK.Q (mulXw v) = FK.Q FK.x.val * FK.Q v := by
  have e1 := FK.P_shiftLeft v 1 (by norm_num) (s := 1) (r := 63) (by simp) (by simp)
  have hb : v >>> 63 = 0 ∨ v >>> 63 = 1 := kt_shr63 v
  have hP0 : FK.P 0 = 0 := toPoly_zero_eq_zero
  have hP1 : FK.P 1 = 1 := toPoly_one_eq_one (by norm_num)
  simp only [FK.Q, mulXw, FK.P_xor, e1, kt_P_x, ← map_mul]
  rcases hb with hb | hb
  · rw [hb, show (0 : UInt64) * 27 = 0 by simp, hP0]
    exact congrArg (AdjoinRoot.mk BF64.basePoly) (by ring)
  · rw [hb, show (1 : UInt64) * 27 = 27 by simp, hP1, kt_P_1B, AdjoinRoot.mk_eq_mk, BF64.basePoly_eq]
    refine ⟨-1, ?_⟩
    linear_combination (X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) * ZMod2Poly.two_eq_zero

/-- **`mX` is `X·`** in `E2`. -/
theorem mX_eq (a : FE2) : mX a = ⟨0, 1⟩ * a := by
  rw [FE2.mul_def]
  show (⟨a.im, ⟨a.re.val ^^^ mulXw a.im.val⟩⟩ : FE2) = ⟨0 * a.re + 1 * a.im, 0 * a.im + 1 * a.re + FK.x * (1 * a.im)⟩
  congr 1
  · ring
  · apply kt_FK_eq
    rw [show (0 * a.im + 1 * a.re + FK.x * (1 * a.im)) = a.re + FK.x * a.im by ring]
    show FK.Q (a.re.val ^^^ mulXw a.im.val) = FK.Q (a.re + FK.x * a.im).val
    rw [kt_Q_xor, mulXw_eq, show (a.re + FK.x * a.im).val = a.re.val ^^^ (FK.x * a.im).val from rfl, kt_Q_xor,
      FK.Q_mul]

theorem m2_re_def (a b : FE2) : (m2 a b).re.val = FK.reduce
    ((FK.clmul64 a.re.val b.re.val).lo ^^^ (FK.clmul64 a.im.val b.im.val).lo)
    ((FK.clmul64 a.re.val b.re.val).hi ^^^ (FK.clmul64 a.im.val b.im.val).hi) := rfl

theorem m2_im_def (a b : FE2) : (m2 a b).im.val = FK.reduce
    ((FK.clmul64 (a.re.val ^^^ a.im.val) (b.re.val ^^^ b.im.val)).lo ^^^
      ((FK.clmul64 a.re.val b.re.val).lo ^^^ (FK.clmul64 a.im.val b.im.val).lo) ^^^
      ((FK.clmul64 a.im.val b.im.val).lo <<< 1))
    ((FK.clmul64 (a.re.val ^^^ a.im.val) (b.re.val ^^^ b.im.val)).hi ^^^
      ((FK.clmul64 a.re.val b.re.val).hi ^^^ (FK.clmul64 a.im.val b.im.val).hi) ^^^
      (((FK.clmul64 a.im.val b.im.val).hi <<< 1) ||| ((FK.clmul64 a.im.val b.im.val).lo >>> 63))) := rfl

/-- `m2_re`'s class step on variables (GOLF3: on the words' polynomials the kernel unfolded them, 1.6 M
heartbeats). -/
private theorem m2re_mk : ∀ x L0 L1 H0 H1 A B C D : (ZMod 2)[X], L0 + x * H0 = A * B → L1 + x * H1 = C * D →
    AdjoinRoot.mk BF64.basePoly (L0 + L1 + x * (H0 + H1)) =
      AdjoinRoot.mk BF64.basePoly A * AdjoinRoot.mk BF64.basePoly B +
        AdjoinRoot.mk BF64.basePoly C * AdjoinRoot.mk BF64.basePoly D := by
  intro x L0 L1 H0 H1 A B C D h0 h1
  rw [← map_mul, ← map_mul, ← map_add, ← h0, ← h1, mul_add, add_add_add_comm]

/-- `m2`'s constant coordinate is `E2`'s. -/
theorem m2_re (a b : FE2) : (m2 a b).re = a.re * b.re + a.im * b.im := by
  have h0 := FK.P_clmul64 a.re.val b.re.val
  have h1 := FK.P_clmul64 a.im.val b.im.val
  apply kt_FK_eq
  rw [show (a.re * b.re + a.im * b.im).val = (a.re * b.re).val ^^^ (a.im * b.im).val from rfl, kt_Q_xor, FK.Q_mul,
    FK.Q_mul]
  rw [m2_re_def, FK.mk_reduce, FK.P_xor, FK.P_xor]
  simp only [FK.Q]
  -- the class step on variables (GOLF3: on the words' polynomials the kernel unfolded them, 1.6 M heartbeats)
  generalize FK.P (FK.clmul64 a.re.val b.re.val).lo = L0 at h0 ⊢
  generalize FK.P (FK.clmul64 a.re.val b.re.val).hi = H0 at h0 ⊢
  generalize FK.P (FK.clmul64 a.im.val b.im.val).lo = L1 at h1 ⊢
  generalize FK.P (FK.clmul64 a.im.val b.im.val).hi = H1 at h1 ⊢
  generalize FK.P a.re.val = A at h0 ⊢
  generalize FK.P b.re.val = B at h0 ⊢
  generalize FK.P a.im.val = C at h1 ⊢
  generalize FK.P b.im.val = D at h1 ⊢
  generalize (X ^ 64 : (ZMod 2)[X]) = x at h0 h1 ⊢
  exact m2re_mk x L0 L1 H0 H1 A B C D h0 h1

/-- `m2`'s `X` coordinate is `E2`'s. -/
theorem m2_im (a b : FE2) : (m2 a b).im = a.re * b.im + a.im * b.re + FK.x * (a.im * b.im) := by
  have h0 := FK.P_clmul64 a.re.val b.re.val
  have h1 := FK.P_clmul64 a.im.val b.im.val
  have hm := FK.P_clmul64 (a.re.val ^^^ a.im.val) (b.re.val ^^^ b.im.val)
  rw [FK.P_xor, FK.P_xor] at hm
  have hs := kt_shift128 (FK.clmul64 a.im.val b.im.val).lo (FK.clmul64 a.im.val b.im.val).hi
    (kt_clmul_hi a.im.val b.im.val)
  apply kt_FK_eq
  rw [show (a.re * b.im + a.im * b.re + FK.x * (a.im * b.im)).val =
      (a.re * b.im).val ^^^ (a.im * b.re).val ^^^ (FK.x * (a.im * b.im)).val from rfl, kt_Q_xor, kt_Q_xor,
    FK.Q_mul, FK.Q_mul, FK.Q_mul, FK.Q_mul]
  rw [m2_im_def, FK.mk_reduce]
  simp only [FK.Q, ← map_mul, ← map_add, FK.P_xor, kt_P_x]
  refine congrArg (AdjoinRoot.mk BF64.basePoly) ?_
  -- regroup into the four products' sides and rewrite them (one `linear_combination` over everything: 2.7 M hb)
  have key : ∀ u0 u1 u2 u3 w0 w1 w2 w3 : (ZMod 2)[X], u0 + (u1 + u2) + u3 + X ^ 64 * (w0 + (w1 + w2) + w3) =
      (u0 + X ^ 64 * w0) + (u1 + X ^ 64 * w1) + (u2 + X ^ 64 * w2) + (u3 + X ^ 64 * w3) := by
    intro u0 u1 u2 u3 w0 w1 w2 w3; ring
  rw [key, hm, h0, h1, hs, h1]
  linear_combination (FK.P a.re.val * FK.P b.re.val + FK.P a.im.val * FK.P b.im.val) * ZMod2Poly.two_eq_zero

/-- **`m2` is `E2`'s product.** -/
theorem m2_eq (a b : FE2) : m2 a b = a * b := by
  rw [FE2.mul_def, ← m2_re, ← m2_im]

end M2

end Lvm.Typed.KT
end BroadLvmE2VRingA

section BroadPackedBundle0169
section ScopeLvmE2VPhiTEq
-- New for lvm2 S2GT (GT-W, STMT 6 `PhiQGC_eq`): the fast evaluator at `E2` under the leaf map is the leaf map of
-- the generic evaluator over `E3 ⊗ E2` (a simulation under `linOk`).

/-!
# The fast `Φ_Q` at `E2` simulates the evaluator over `E3 ⊗ E2`

* **Twins**: GT-V's `E2` kernels without the leaf map (`eqTabB2`, `eqLevels2`, `margTab2`, `subTab2`, `succVal2`,
  `kapTab2`, `autoStepP2`, `runAuto2`, `finVal2`, `finSum2`, `flatTabs2`, `prodKeys2`) are `LvmWiringK`'s generic
  twins at `𝔽 = FE2` (`m2_eq`).
* **Naturality**: the value-only kernels commute with a ring map (`emb : FE2 →+* FEA`).
* **The simulation** (`evalC2_sim`): on a linear compiled evaluator (`linOk`), `evalC2 L c pt = lam L (evalCG c
  (pt.map emb))`. Every value of the `E2` run is the leaf map of the `FEA` run's, and equal to it (under `emb`)
  where `linCode`'s flag says it carries no `E3` content.
-/

set_option autoImplicit false

namespace Lvm.Typed.KT

open Lvm Lvm.Typed.K

/-! ## Twins -/

theorem m2_fun : m2 = fun a b : FE2 ↦ a * b := funext fun a ↦ funext fun b ↦ m2_eq a b

theorem a2_fun : a2 = fun a b : FE2 ↦ a + b := rfl

theorem kt_sub2 (a b : FE2) : a - b = a + b := rfl

theorem autoStepP2_eqG (R : ℕ) (rxk ryk : FE2) (cs : Array ℕ) (vs : Array FE2) :
    autoStepP2 R rxk ryk cs vs = autoStepPG R rxk ryk cs vs := by
  unfold autoStepP2 autoStepPG; simp only [m2_fun, a2_fun, kt_sub2]

theorem runAuto2_eqG (P : Pt2) (xs : Array ℕ) (R : ℕ) (st : Array (ℕ × FE2)) :
    runAuto2 P xs R st = runAutoG (⟨P.kap, P.rx, P.ry⟩ : PtG FE2) xs R st := by
  unfold runAuto2 runAutoG; simp only [autoStepP2_eqG]

section Nat

variable {R S : Type} [CommRing R] [CharP R 2] [CommRing S] [CharP S 2] (f : R →+* S)

end Nat

/-! ## Weights under the leaf map -/

/-- `mK v c = v·c` (`c ∈ K`). -/
theorem mK_eq (v : FE2) (c : FK) : mK v c = v * FE2.ofK c := by
  rw [FE2.mul_def]
  show (⟨v.re * c, v.im * c⟩ : FE2) = ⟨v.re * c + v.im * 0, v.re * 0 + v.im * c + FK.x * (v.im * 0)⟩
  congr 1 <;> ring

end Lvm.Typed.KT

end ScopeLvmE2VPhiTEq

section ScopeLvmE2VPhiTEqC
-- New for lvm2 S2GT (GT-W, STMT 6): `PhiQGC_eq` — the fast `Φ_Q` at `E2` on the coordinate-split cache is `Φ_Q`.

/-!
# STMT 6: `PhiQGC = PhiQFT`

* The terms of coordinate `s` are its entries (`PhiCache.okBX`): a sum over the terms' iterations of any
  function of the entry is the sum over `S1`'s entries of coordinate `s` (`w_terms_ents`).
* Both paths of `PhiQGCK` are `Σ_{s, j} X^s·sel_j·PhiPieceFT s j p'`: the slow path term by term
  (`termsSum2_eq`), the fast path by the simulation (`evalC2_cache`) with `ρ_j = sel_j / sel₀`.
* `PhiQCT_eq` closes.
-/

set_option autoImplicit false

namespace Lvm.Typed.KT

open Lvm Lvm.Typed Lvm.Typed.K Lvm.Loop

/-! ## Terms and entries (any summand) -/

section Rows

variable {M : Type} [AddCommMonoid M]

theorem w_sum_comm (m n : ℕ) (f : ℕ → ℕ → M) :
    ((List.range m).map fun a ↦ ((List.range n).map fun b ↦ f a b).sum).sum =
      ((List.range n).map fun b ↦ ((List.range m).map fun a ↦ f a b).sum).sum := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.sum_range_succ, ih, List.sum_map_add]

/-- `entsX` row by row (as `phiX_rows`, any summand). -/
theorem w_ents_rows (Q : Program) (lay : Lay) (H : Ent → M) :
    ((entsX Q lay).map H).sum = ((rowsOf Q lay).map fun src ↦ ((List.range (2 ^ srcL Q lay src)).map fun jf ↦
      ((rawX Q lay src jf).map H).sum).sum).sum := by
  unfold entsX rowsOf auxEnts
  simp only [List.map_append, List.sum_append, tw_sum_flatMap, phi_insts, List.map_map, Function.comp_def, srcL,
    rawX]
  congr 1
  · apply congrArg
    apply List.map_congr_left
    intro b _
    exact w_sum_comm _ _ _
  · apply congrArg
    apply List.map_congr_left
    intro k _
    exact w_sum_comm _ _ _

end Rows

end Lvm.Typed.KT

end ScopeLvmE2VPhiTEqC
end BroadPackedBundle0169
